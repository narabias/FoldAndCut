import WeakFold.Compression.Link

/-!
# From finitely many isometric labels to convex cells
-/

/-! ## Rigid Cover -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

open FiniteDimensional

def matchSet (A : Set (E n)) (f g : E n → E n) :=
  {v : E n × ℝ | ∃ x ∈ A, f x = g x ∧ v = (f x,1)}

lemma span_match (iso : WholeIso g)
    (d : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y)
    (m : x ∈ A) (h : (f x,(1:ℝ)) ∈ Submodule.span ℝ (matchSet A f g)) :
    f x = g x := by
  let P (v : E n × ℝ) := (‖f x‖^2 - ‖g x‖^2)*v.2 =
    2 * ⟪f x,v.1⟫ - 2 * ⟪g x,v.1⟫
  have a : P (f x,1) := by
    refine Submodule.span_induction (p:=P) h ?_ ?_ ?_ ?_
    · rintro _ ⟨y,b,e,rfl⟩
      have w := (d _ m _ b).trans (iso x y).symm
      rw [← e,dist_eq_norm,dist_eq_norm] at w
      have q := congrArg (fun r : ℝ => r^2) w
      dsimp only at q
      rw [norm_sub_sq_real,norm_sub_sq_real] at q
      dsimp only [P]
      linarith
    · simp [P]
    · intro a b ha hb
      simp only [P,Prod.fst_add,Prod.snd_add,inner_add_right] at *
      linarith
    · intro r a ha
      simp only [P,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right] at *
      rw [← mul_assoc, mul_comm _ r, mul_assoc, ha];ring
  dsimp only [P] at a
  have e : ‖g x - f x‖ ^ 2 = ‖f x - f x‖ ^ 2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real]
    linarith
  rw [sub_self,norm_zero] at e
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g x - f x)] :
    ‖g x - f x‖ = 0))).symm

/-- Extend even an infinite distance-preserving set by reflecting an
    ambient isometry. A missed point increases the rank of the lifted span. -/
theorem extend_rigid (d : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) :
    ∃ g, WholeIso g ∧ EqOn f g A := by
  let V (g : E n → E n) := Submodule.span ℝ (matchSet A f g)
  let Q (k : ℕ) := ∃ g, WholeIso g ∧ finrank ℝ (V g) = k
  have start : Q (finrank ℝ (V id)) := ⟨id,fun _ _ => rfl,rfl⟩
  obtain ⟨g,iso,max⟩ := Nat.findGreatest_spec (P:=Q) (V id).finrank_le start
  refine ⟨g,iso,?_⟩
  intro x m
  by_contra ne
  let H := fun y => reflect (g x) (f x) (g y)
  have hi : WholeIso H := fun a b => (ref_dist _ _ _ _).trans (iso a b)
  have sub : V g ≤ V H := by
    apply Submodule.span_mono
    rintro _ ⟨y,b,e,rfl⟩
    have z : dist (g x) (g y) = dist (f x) (g y) := by rw [iso,← e,d _ m _ b]
    exact ⟨y,b,e.trans (ref_fixed z).symm,rfl⟩
  have strict : V g < V H := by
    apply lt_of_le_not_le sub
    intro le
    have hx : (f x,(1:ℝ)) ∈ V H := Submodule.subset_span ⟨x,m,by simp [H,reflect],rfl⟩
    exact ne (span_match iso d m (le hx))
  have e := Submodule.finrank_lt_finrank_of_lt strict
  rw [max] at e
  exact Nat.findGreatest_is_greatest e (V H).finrank_le ⟨H,hi,rfl⟩

def SheetsOn (A : Set (E n)) (f : E n → E n) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L : I → E n → E n), (∀ i, WholeIso (L i)) ∧
    ∀ x ∈ A, ∃ i, f x = L i x

theorem PiecesOn.sheets (h : PiecesOn A f) : SheetsOn A f := by
  obtain ⟨I,fi,tag,b⟩ := h
  let U := fun i => {x | ∃ m : x ∈ A, tag ⟨x,m⟩ = i}
  have a : ∀ i : I, ∃ g, WholeIso g ∧ EqOn f g (U i) := by
    intro i
    apply extend_rigid
    rintro x ⟨m,e⟩ y ⟨l,q⟩
    exact b ⟨x,m⟩ ⟨y,l⟩ (e.trans q.symm)
  choose L iso eq using a
  exact ⟨I,Fintype.ofFinite I,L,iso,fun x m => ⟨_,eq (tag ⟨x,m⟩) ⟨m,rfl⟩⟩⟩

end WeakFold.Euclid
end

/-! ## Polyhedral refinement -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

lemma short_cont (h : ShortOn A f) : ContinuousOn f A := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  exact fun ε he => ⟨ε,he,fun {y} hy d => lt_of_le_of_lt (h y hy x hx) d⟩

theorem convex_sheets (cv : Convex ℝ A) (cf : ContinuousOn f A) (S : SheetsOn A f) :
    ∃ (D : Type) (_ : Finite D) (q : D → E n → ℝ), (∀ i, LinearOnCell A (q i)) ∧
      ∀ x ∈ A, ∃ L : E n → E n, WholeIso L ∧
        ∀ y ∈ A, (∀ i, q i x ≤ 0 → q i y ≤ 0) → f y = L y := by
  obtain ⟨D,fd,L,iso,sel⟩ := S
  letI : Fintype D := fd
  refine ⟨D × D × Fin n,inferInstance,cmp L,fun i x _ y _ => (cmp_aff iso i).2 x y,?_⟩
  intro x hx
  obtain ⟨i,ix⟩ := sel x hx
  refine ⟨L i,iso i,?_⟩
  intro y hy cell
  exact selected_on_cell cv cf iso sel hx hy ix cell

/-- Refine a finite hull into convex pieces on which the selection preserves distance. -/
theorem pieces_cells {V : Set (E n)} (hv : V.Finite)
    (cf : ContinuousOn f (convexHull ℝ V)) (d : PiecesOn (convexHull ℝ V) f) :
    Cells (convexHull ℝ V) f := by
  obtain ⟨D,fd,q,a,cell⟩ := convex_sheets (convex_convexHull ℝ _) cf d.sheets
  letI : Fintype D := Fintype.ofFinite D
  apply cuts _ a (Finset.univ.toList) _ V hv Subset.rfl
  intro W hw sw side
  have same : ∀ x ∈ convexHull ℝ W, ∀ y ∈ convexHull ℝ W,
      dist (f x) (f y) = dist x y := by
    intro x hx y hy
    let m := mix x y (1/2)
    obtain ⟨L,hL,h⟩ := cell m (sw (show m ∈ convexHull ℝ W from (convex_convexHull ℝ W) hx hy (by norm_num) (by norm_num) (by norm_num)))
    have both : ∀ i, q i m ≤ 0 → q i x ≤ 0 ∧ q i y ≤ 0 := by
      intro i e
      rcases side i (by simp) with u|u
      · exact ⟨u _ hx,u _ hy⟩
      · have ha : 0 ≤ q i x := u _ hx
        have hb : 0 ≤ q i y := u _ hy
        have avg := a i x (sw hx) y (sw hy) (1/2) (by constructor <;> norm_num)
        change q i m = _ at avg
        constructor <;> linarith
    rw [h _ (sw hx) (fun i e => (both i e).1),h _ (sw hy) (fun i e => (both i e).2),hL _ _]
  refine ⟨hw.toFinset,?_,fun x hx => ⟨W,?_,hx,Subset.rfl,same⟩⟩
  · simpa only [hw.coe_toFinset] using subset_convexHull ℝ W
  · rw [hw.coe_toFinset]

end WeakFold.Euclid
end
