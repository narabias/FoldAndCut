import WeakFold.Extension.Construction

/-!
# Finite convex covers and rigidity on arrangement cells
-/

/-! ## Finite convex covers -/

noncomputable section
namespace WeakFold.Euclid
open Set
variable {n : ℕ} {A : Set (E n)} {g : E n → E n}

/-- Finitely many vertices generate the prescribed cells. A cell can be
    any convex hull of a subset on which the map preserves all distances. -/
def Cells (A : Set (E n)) (g : E n → E n) : Prop :=
  ∃ V : Finset (E n), (V : Set (E n)) ⊆ A ∧ ∀ p ∈ A, ∃ W : Set (E n),
    W ⊆ ↑V ∧ p ∈ convexHull ℝ W ∧ convexHull ℝ W ⊆ A ∧
    ∀ x ∈ convexHull ℝ W, ∀ y ∈ convexHull ℝ W, dist (g x) (g y) = dist x y

lemma hull_cover (cells : Cells A g) (M : ℝ) :
    ∃ l : List (E n), (∀ x, x ∈ l → x ∈ A) ∧
      ∀ x ∈ A, Model.Hull (geo A g M) l x := by
  obtain ⟨V,sub,cover⟩ := cells
  refine ⟨V.toList, fun _ h => sub (Finset.mem_toList.mp h), ?_⟩
  intro p hp
  obtain ⟨W,wv,pw,wa,iso⟩ := cover p hp
  let B := {x | x ∈ convexHull ℝ W ∧ Model.Hull (geo A g M) V.toList x}
  have seed : W ⊆ B := fun x hx =>
    ⟨subset_convexHull ℝ W hx, .anchor (Finset.mem_toList.mpr (wv hx))⟩
  have cv : Convex ℝ B := by
    apply convex_iff_openSegment_subset.mpr
    intro x hx y hy z hz
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    have he : a = 1-b := by linarith
    subst a
    have hxy := convex_convexHull ℝ W hx.1 hy.1 ha.le hb.le hab
    refine ⟨hxy, ?_⟩
    exact Model.Hull.join (m:=geo A g M) (⟨b,hb,by linarith⟩ : OpenT) hx.2 hy.2 (wa hx.1) (wa hy.1)
      (wa hxy) (iso _ hx.1 _ hy.1)
  exact (convexHull_min seed cv pw).2

lemma estimate_mix (x y a b t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    |(1-t)*x+t*y| + |1-((1-t)*a+t*b)| + 1 ≤
    (1-t)*(|x|+|1-a|+1)+t*(|y|+|1-b|+1) := by
  have h1 := abs_add ((1-t)*x) (t*y)
  have h2 := abs_add ((1-t)*(1-a)) (t*(1-b))
  rw [abs_mul, abs_mul t, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1] at h1 h2
  rw [show 1-((1-t)*a+t*b) = (1-t)*(1-a)+t*(1-b) by ring]
  linarith only [h1,h2]

lemma bounded (cells : Cells A g) (short : ShortOn A g) : ∃ M, Bound A g M := by
  classical
  obtain ⟨l, _, cover⟩ := hull_cover cells 0
  let u := fun x : E n => fun i : Fin n => |x i| + |1-g x i| + 1
  obtain ⟨M,hM⟩ := (Set.Finite.biUnion (s := (l.toFinset : Set (E n)))
    (t:=fun x => range (u x)) (Finset.finite_toSet _) (fun x _ => finite_range _)).bddAbove
  have aux : ∀ p, Model.Hull (geo A g 0) l p → ∀ i, u p i ≤ M := by
    intro p hp
    induction hp with
    | anchor hx =>
      intro i
      exact hM (mem_iUnion₂.mpr ⟨_, List.mem_toFinset.mpr hx, mem_range_self i⟩)
    | @join x y t _ _ hx hy hp tight ix iy =>
      intro i
      change u (mix x y t.val) i ≤ M
      have rg := rigid (f:=g) (Ioo_subset_Icc_self t.property) tight
        (short x hx _ hp) (short y hy _ hp)
      dsimp only [u]
      rw [rg,mix_apply,mix_apply]
      apply (estimate_mix _ _ _ _ _ t.property).trans
      have h := add_le_add (mul_le_mul_of_nonneg_left (ix i) (sub_nonneg.mpr t.property.2.le))
        (mul_le_mul_of_nonneg_left (iy i) t.property.1.le)
      exact h.trans (by linarith)
  exact ⟨M,fun x hx => aux x (cover x hx)⟩

theorem euclidean_extension (cells : Cells A g) (short : ShortOn A g)
    (pos : PosOn A g) (cz : ClosedZeros A g) :
    ∃ f : E n → E n, Continuous f ∧ Short f ∧ Sheets f ∧ Nonneg f ∧
      (∀ x ∈ A, f x = g x) ∧ ∀ i x, f x i = 0 ↔ x ∈ A ∧ g x i = 0 := by
  obtain ⟨M,hm⟩ := bounded cells short
  obtain ⟨l, valid, cover⟩ := hull_cover cells M
  obtain ⟨f,hf,matchA,zero⟩ := (geo A g M).extension (laws pos short cz)
    (construction hm pos) l valid cover
  have s : Short f := fun x y => hf.2 x y trivial trivial
  exact ⟨f,s.cont,s,hf.1.1,hf.1.2.1,matchA,zero⟩

end WeakFold.Euclid
end

/-! ## Comparison cells -/

noncomputable section
namespace WeakFold.Euclid
open Set
variable {n : ℕ} {C : Type} [Fintype C]

def WholeIso (q : E n → E n) := ∀ x y, dist (q x) (q y) = dist x y
def Aff (q : E n → ℝ) := Continuous q ∧
  ∀ x y t, t ∈ Icc (0:ℝ) 1 → q (mix x y t) = (1-t)*q x + t*q y

/-- Finitely many closed polyhedra, all from the same affine arrangement.
    The same global distance-preserving map is used on each whole cell. -/
def PolyFold (f : E n → E n) : Prop :=
  Continuous f ∧ ∃ (D : Type) (_ : Finite D) (q : D → E n → ℝ),
    (∀ i, Aff (q i)) ∧ ∀ x : E n, ∃ L : E n → E n, WholeIso L ∧
      ∀ y : E n, (∀ i, q i x ≤ 0 → q i y ≤ 0) → f y = L y

lemma WholeIso.cont {q : E n → E n} (h : WholeIso q) : Continuous q :=
  Short.cont (fun x y => (h x y).le)
lemma WholeIso.line {q : E n → E n} (h : WholeIso q) (x y : E n) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : q (mix x y t) = mix (q x) (q y) t :=
  rigid ht (h x y) (h x _).le (h y _).le

def cmp (L : C → E n → E n) (i : C × C × Fin n) (x : E n) :=
  L i.1 x i.2.2 - L i.2.1 x i.2.2

lemma cmp_aff {L : C → E n → E n} (iso : ∀ i, WholeIso (L i))
    (i : C × C × Fin n) : Aff (cmp L i) := by
  constructor
  · exact (((EuclideanSpace.proj i.2.2).continuous).comp (iso i.1).cont).sub
      (((EuclideanSpace.proj i.2.2).continuous).comp (iso i.2.1).cont)
  · intro x y t ht
    unfold cmp
    rw [(iso _).line x y ht, (iso _).line x y ht,mix_apply,mix_apply]
    ring

lemma no_switch {L : C → E n → E n} (iso : ∀ i, WholeIso (L i))
    {x y : E n} (cell : ∀ i, cmp L i x ≤ 0 → cmp L i y ≤ 0)
    (i j : C) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    L i (mix x y t) = L j (mix x y t) ↔ L i x = L j x := by
  have order : ∀ i j k, L i x k ≤ L j x k → L i y k ≤ L j y k := by
    intro r s k h
    exact sub_nonpos.mp (cell (r,s,k) (sub_nonpos.mpr h))
  rw [(iso _).line x y ⟨ht.1,ht.2.le⟩,(iso _).line x y ⟨ht.1,ht.2.le⟩]
  constructor
  · intro h
    apply PiLp.ext
    intro k
    have e := congrArg (fun q : E n => q k) h
    change (1-t) * L i x k + t * L i y k = (1-t) * L j x k + t * L j y k at e
    rcases lt_trichotomy (L i x k) (L j x k) with lt|eq|gt
    · exact False.elim ((add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left lt (sub_pos.mpr ht.2))
        (mul_le_mul_of_nonneg_left (order i j k lt.le) ht.1)).ne e)
    · exact eq
    · exact False.elim ((add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left gt (sub_pos.mpr ht.2))
        (mul_le_mul_of_nonneg_left (order j i k gt.le) ht.1)).ne e.symm)
  · intro h
    have hy : L i y = L j y := PiLp.ext fun k =>
      le_antisymm (order i j k (by rw [h])) (order j i k (by rw [h]))
    rw [h,hy]

/-- A continuous selection agrees on a closed comparison cell with any branch
selected at its base point. Clamping keeps the path in the convex domain. -/
theorem selected_on_cell {A : Set (E n)} {f : E n → E n} {L : C → E n → E n}
    (cv : Convex ℝ A) (cf : ContinuousOn f A) (iso : ∀ i, WholeIso (L i))
    (sel : ∀ z ∈ A, ∃ j, f z = L j z) {x y : E n} (hx : x ∈ A) (hy : y ∈ A)
    {i : C} (ix : f x = L i x) (cell : ∀ j, cmp L j x ≤ 0 → cmp L j y ≤ 0) :
    f y = L i y := by
  classical
  let path := fun t : ℝ => mix x y (max 0 (min 1 t))
  have m (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : mix x y t ∈ A :=
    cv hx hy (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)
  have same (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : path t = mix x y t := by
    simp [path,min_eq_right h.2,max_eq_right h.1]
  let U := fun j => {t : ℝ | f (path t) = L j (path t)}
  have cm : Continuous (mix x y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have cp : Continuous path := cm.comp (continuous_const.max (continuous_const.min continuous_id))
  have cf' : Continuous (f ∘ path) := cf.comp_continuous cp (fun t =>
    m _ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have closed : ∀ j, IsClosed (U j) := fun j => isClosed_eq cf' ((iso j).cont.comp cp)
  let V := ⋃ j : {j // L i x ≠ L j x}, U j.val
  have cv : IsClosed V := isClosed_iUnion_of_finite (fun j => closed j.val)
  have cover : Ico (0:ℝ) 1 ⊆ U i ∪ V := by
    intro t ht
    obtain ⟨j,hj⟩ := sel (mix x y t) (m t ⟨ht.1,ht.2.le⟩)
    rw [← same t ⟨ht.1,ht.2.le⟩] at hj
    by_cases e : L i x = L j x
    · exact Or.inl (hj.trans (show L i (path t) = L j (path t) by rw [same t ⟨ht.1,ht.2.le⟩]; exact (no_switch iso cell i j t ht).mpr e).symm)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  have dis : Ico (0:ℝ) 1 ∩ (U i ∩ V) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro t ⟨ht,hu,hv⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    have r : L i (path t) = L j.val (path t) := Eq.trans (Eq.symm hu) hj
    rw [same t ⟨ht.1,ht.2.le⟩] at r
    exact j.property ((no_switch iso cell i j.val t ht).mp r)
  have sub : Ico (0:ℝ) 1 ⊆ U i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ico
        (U i) V (closed i) cv cover dis with h|h
    · exact h
    · have h0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
      have u0 : (0:ℝ) ∈ U i := by simpa [U,path,mix] using ix
      exact False.elim (Set.not_mem_empty (0:ℝ) (dis ▸
        (show (0:ℝ) ∈ Ico (0:ℝ) 1 ∩ (U i ∩ V) from ⟨h0,u0,h h0⟩)))
  have endpt := closure_minimal sub (closed i)
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at endpt
  have e := endpt (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  simpa [U,path,mix] using e

lemma selected_global {f : E n → E n} {L : C → E n → E n}
    (cf : Continuous f) (iso : ∀ i, WholeIso (L i)) (sel : ∀ z, ∃ j, f z = L j z)
    {x y : E n} {i : C} (ix : f x = L i x)
    (cell : ∀ j, cmp L j x ≤ 0 → cmp L j y ≤ 0) : f y = L i y :=
  selected_on_cell (convex_univ : Convex ℝ (Set.univ : Set (E n))) cf.continuousOn
    iso (fun z _ => sel z) (mem_univ x) (mem_univ y) ix cell

lemma poly_of_sheets {f : E n → E n} (cf : Continuous f) (S : Sheets f) : PolyFold f := by
  classical
  obtain ⟨D,fd,L,hi,sel⟩ := S
  letI : Fintype D := fd
  have iso : ∀ i, WholeIso (L i) := hi
  refine ⟨cf, D × D × Fin n,inferInstance,cmp L,cmp_aff iso,?_⟩
  intro x
  obtain ⟨i,ix⟩ := sel x
  refine ⟨L i,iso i,?_⟩
  intro y cell
  exact selected_global cf iso sel ix cell

end WeakFold.Euclid
end
