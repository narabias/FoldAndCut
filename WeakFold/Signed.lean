import WeakFold.Main

/-!
# Independent signs on components of the complement
-/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def flipLast (i : Fin n) (b : Bool) (x : E n) : E n :=
  fun j => if j = i then signFold b (x i) else x j

lemma flip_iso (i : Fin n) (b : Bool) : WholeIso (flipLast i b) := by
  intro x y
  have e : dist (flipLast i b x) (flipLast i b y)^2 = dist x y^2 := by
    rw [d2,d2]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : j = i
    · subst j
      simp only [flipLast,if_true,signFold]
      split <;> ring
    · simp [flipLast,eq]
  exact le_antisymm (by_sq e.le dist_nonneg) (by_sq e.ge dist_nonneg)

lemma flip_fix {i : Fin n} (z : x i = 0) (b : Bool) : flipLast i b x = x := by
  ext j
  by_cases eq : j = i
  · subst j
    cases b <;> simp [flipLast,signFold,z]
  · simp [flipLast,eq]

lemma flip_sheets (d : Sheets f) (i : Fin n) (p : E n → Bool) :
    Sheets (fun x => flipLast i (p x) (f x)) := by
  obtain ⟨C,fc,L,iso,e⟩ := d
  letI : Fintype C := fc
  refine ⟨Bool × C,inferInstance,fun j x => flipLast i j.1 (L j.2 x),?_,?_⟩
  · intro j x y
    exact (flip_iso _ _ _ _).trans (iso _ _ _)
  · intro x
    obtain ⟨j,h⟩ := e x
    exact ⟨(p x,j),congrArg (flipLast i (p x)) h⟩

def sideAt (K : Complex n) (side : Set (E n) → Bool) (x : E n) :=
  side (connectedComponentIn K.spaceᶜ x)

lemma flip_short (h : Short f) (i : Fin n) (fix : ∀ x ∈ K.space, f x i = 0)
    (side : Set (E n) → Bool) :
    Short (fun x => flipLast i (sideAt K side x) (f x)) := by
  intro x y
  by_cases m : ∃ z ∈ segment ℝ x y, z ∈ K.space
  · obtain ⟨z,a,b⟩ := m
    have v (p : E n) (q : Bool) :
        dist (flipLast i q (f p)) (f z) ≤ dist p z := by
      have d := flip_iso i q (f p) (f z)
      rw [flip_fix (fix _ b)] at d
      exact d.le.trans (h p z)
    apply (dist_triangle _ (f z) _).trans
    have e := v y (sideAt K side y)
    rw [dist_comm,dist_comm y z] at e
    exact (add_le_add (v x _) e).trans (dist_add_dist_of_mem_segment a).le
  · have sub : segment ℝ x y ⊆ K.spaceᶜ := fun z hz w => m ⟨z,hz,w⟩
    have eq := connectedComponentIn_eq ((convex_segment x y (𝕜:=ℝ)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment _ _ _) sub (right_mem_segment _ _ _))
    have e : sideAt K side x = sideAt K side y := congrArg side eq
    dsimp only
    rw [e,flip_iso i _ _ _]
    exact h x y

lemma ExactZeros.last (h : ExactZeros K f) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (i : Fin n) (last : i.val + 1 = n) (x : E n) : f x i = 0 ↔ x ∈ K.space := by
  rw [h]
  constructor
  · rintro ⟨s,m,_,b⟩
    exact body_space m b
  · intro m
    obtain ⟨s,c⟩ := carries_exists m
    exact ⟨s,c.1,last.symm ▸ bound _ c.1,c.2.1⟩

/-- Choose the sign of the last coordinate independently on each
    connected component of the complement. True means positive. -/
theorem signed_fold (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (i : Fin n) (last : i.val + 1 = n) (side : Set (E n) → Bool) :
    ∃ F, PolyFold F ∧ Short F ∧ ExactZeros K F ∧
      (∀ j < n, ∀ x, Flag j (F x) ↔ Skel K j x) ∧
      (∀ j : Fin n, j ≠ i → ∀ x, 0 ≤ F x j) ∧
      (∀ x, F x i = 0 ↔ x ∈ K.space) ∧
      (∀ x ∉ K.space, if sideAt K side x then 0 < F x i else F x i < 0) := by
  obtain ⟨f,_,sh,nn,d,z⟩ := exact_fold fin bound
  let F := fun x => flipLast i (sideAt K side x) (f x)
  have h : Short F := flip_short sh i (fun x m => (z.last bound i last x).mpr m) side
  have same (x) (j) (ne : j ≠ i) : F x j = f x j := if_neg ne
  have zero : ExactZeros K F := by
    intro j x
    rw [← z]
    by_cases e : j = i
    · subst j
      cases b : sideAt K side x <;> simp [F,flipLast,signFold,b]
    · rw [same _ _ e]
  refine ⟨F,poly_of_sheets h.cont (flip_sheets d i _),h,zero,zero.flags,?_,zero.last bound i last,?_⟩
  · intro j ne x
    rw [same _ _ ne]
    exact nn _ _
  · intro x m
    have a := z.outside nn m i
    cases b : sideAt K side x <;> simp [F,flipLast,signFold,b,a]

end WeakFold.Euclid
end
