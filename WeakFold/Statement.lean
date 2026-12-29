import WeakFold.Extension.Cells

/-!
# Skeleton flags and the packaged existence statement
-/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry
variable {n : ℕ}

theorem extension_poly {A : Set (E n)} {g : E n → E n}
    (cells : Cells A g) (short : ShortOn A g)
    (pos : PosOn A g) (cz : ClosedZeros A g) :
    ∃ f : E n → E n, PolyFold f ∧ Short f ∧ Nonneg f ∧
      (∀ x ∈ A, f x = g x) ∧ ∀ i x, f x i = 0 ↔ x ∈ A ∧ g x i = 0 := by
  obtain ⟨f,cf,s,sh,hp,hg,hz⟩ := euclidean_extension cells short pos cz
  exact ⟨f,poly_of_sheets cf sh,s,hp,hg,hz⟩

theorem finite_points {A : Set (E n)} (h : A.Finite) :
    ∃ f : E n → E n, PolyFold f ∧ Short f ∧ Nonneg f ∧
      ∀ i x, f x i = 0 ↔ x ∈ A := by
  classical
  let g : E n → E n := fun _ => 0
  have c : Cells A g := by
    refine ⟨h.toFinset, fun _ he => h.mem_toFinset.mp he, ?_⟩
    intro x hx
    refine ⟨{x}, singleton_subset_iff.mpr (h.mem_toFinset.mpr hx), ?_⟩
    simp [hx,singleton_subset_iff]
  have s : ShortOn A g := by
    intro x _ y _
    simpa [g] using (dist_nonneg : 0 ≤ dist x y)
  have p : PosOn A g := fun _ _ _ => le_rfl
  have z : ClosedZeros A g := by
    intro i x y t hx _ _ _ e
    have eq : x = y := dist_eq_zero.mp (e.symm.trans (dist_self _))
    subst y
    simpa [mix,← add_smul] using hx
  obtain ⟨f,pf,sh,nn,_,hz⟩ := extension_poly c s p z
  exact ⟨f,pf,sh,nn,fun i x => (hz i x).trans ⟨And.left, fun hx => ⟨hx,rfl⟩⟩⟩

abbrev Complex (n : ℕ) := SimplicialComplex ℝ (E n)

def Skel (K : Complex n) (j : ℕ) (x : E n) : Prop :=
  ∃ σ ∈ K.faces, σ.card ≤ j+1 ∧ x ∈ convexHull ℝ (σ : Set (E n))

def Flag (j : ℕ) (x : E n) : Prop := ∀ i : Fin n, j ≤ i.val → x i = 0

def Conclusion (K : Complex n) : Prop :=
  ∃ f : E n → E n, PolyFold f ∧ Short f ∧ Nonneg f ∧
    ∀ j < n, ∀ x, Flag j (f x) ↔ Skel K j x

/-- Interface for the remaining surface construction. The cell hypothesis allows
    arbitrary finite refinements without changing the original skeleton. -/
def Assembled (K : Complex n) : Prop :=
  ∃ g : E n → E n, Cells K.space g ∧ ShortOn K.space g ∧ PosOn K.space g ∧
    (∀ x ∈ K.space, ∀ i : Fin n, g x i = 0 ↔ Skel K i.val x) ∧
    ∀ (j : ℕ) (x y : E n), Skel K j x → Skel K j y →
      dist (g x) (g y) = dist x y →
      ∃ σ ∈ K.faces, σ.card ≤ j+1 ∧ x ∈ convexHull ℝ (σ : Set (E n)) ∧
        y ∈ convexHull ℝ (σ : Set (E n))

theorem finish {K : Complex n} (H : Assembled K) : Conclusion K := by
  obtain ⟨g,c,s,p,zeros,tight⟩ := H
  have z : ClosedZeros K.space g := by
    intro i x y t hx hy zx zy eq
    obtain ⟨σ,hσ,_,ux,uy⟩ := tight i.val x y ((zeros x hx i).mp zx)
      ((zeros y hy i).mp zy) eq
    exact SimplicialComplex.convexHull_subset_space hσ
      (convex_convexHull ℝ _ ux uy (sub_nonneg.mpr t.property.2.le) t.property.1.le
        (sub_add_cancel _ _))
  obtain ⟨f,pf,sh,nn,_,hz⟩ := extension_poly c s p z
  refine ⟨f,pf,sh,nn,?_⟩
  intro j hj x
  constructor
  · intro h
    obtain ⟨hx,zx⟩ := (hz ⟨j,hj⟩ x).mp (h ⟨j,hj⟩ le_rfl)
    exact (zeros x hx ⟨j,hj⟩).mp zx
  · rintro ⟨σ,hσ,hj',hx⟩ i hi
    have mem := SimplicialComplex.convexHull_subset_space hσ hx
    exact (hz i x).mpr ⟨mem,(zeros x mem i).mpr ⟨σ,hσ,hj'.trans (Nat.add_le_add_right hi 1),hx⟩⟩

def FullStatement : Prop :=
  ∀ (m : ℕ) (K : Complex m), K.faces.Finite →
    (∀ σ ∈ K.faces, σ.card ≤ m) → Conclusion K

end WeakFold.Euclid
end
