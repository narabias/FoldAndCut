import WeakFold

/- Reviewer checks for WeakFold, Lean 4.8.0.
   From the built project root run: lake env lean /path/to/Review.lean
   No modifications to the library are needed. -/
open Set Geometry WeakFold.Euclid
namespace Review
noncomputable section
variable {n : ℕ}
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- An explicit finite cover by closed polyhedra with rigid motions. -/
def Cover (f : V n → V n) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
    (q : J → V n →ᵃ[ℝ] ℝ) (S : I → Set J) (R : I → V n ≃ᵃⁱ[ℝ] V n),
    (∀ x, ∃ i, ∀ j ∈ S i, q j x ≤ 0) ∧
    ∀ i x, (∀ j ∈ S i, q j x ≤ 0) → f x = R i x

/-- Theorem 2.2 with a finite union of finite convex hulls and an
    explicit choice of ambient affine isometries. No Cells assumption. -/
theorem exactExtension {A : Set (V n)} {g : V n → V n}
    {I J : Type} [Finite I] [Finite J] (P : I → Finset (V n))
    (domain : A = ⋃ i, convexHull ℝ (P i : Set (V n)))
    (L : J → V n ≃ᵃⁱ[ℝ] V n) (sel : ∀ x ∈ A, ∃ j, g x = L j x)
    (sh : ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y) ≤ dist x y)
    (nn : ∀ x ∈ A, ∀ i, 0 ≤ g x i) :
    (∃ f : V n → V n, Continuous f ∧ Cover f ∧
      (∀ x y, dist (f x) (f y) ≤ dist x y) ∧ (∀ x i, 0 ≤ f x i) ∧
      (∀ x ∈ A, f x = g x) ∧
      ∀ i x, f x i = 0 ↔ x ∈ A ∧ g x i = 0) ↔
    ∀ (i : Fin n) (x y : V n), x ∈ A → y ∈ A → g x i = 0 → g y i = 0 →
      dist (g x) (g y) = dist x y → ∀ t ∈ Icc (0 : ℝ) 1,
        (1-t) • x + t • y ∈ A ∧ g ((1-t) • x + t • y) i = 0 := by
  classical
  constructor
  · rintro ⟨f,_,_,s,_,agree,zero⟩ i x y hx hy zx zy tight t ht
    have eq : dist (f x) (f y) = dist x y := by rw [agree x hx, agree y hy, tight]
    apply (zero i (mix x y t)).mp
    rw [rigid ht eq (s x _) (s y _), mix_apply, agree x hx, agree y hy, zx, zy]
    simp
  · intro closure
    let U := fun i => convexHull ℝ (P i : Set (V n))
    have sub : ∀ i, U i ⊆ A := by
      intro i
      rw [domain]
      exact subset_iUnion U i
    have cells : Cells A g := by
      apply cells_glue U sub (fun x hx => mem_iUnion.mp (domain ▸ hx : x ∈ ⋃ i, U i))
      intro i
      apply pieces_cells (P i).finite_toSet ((short_cont sh).mono (sub i))
      have tags : ∀ x : U i, ∃ j, g x = L j x := fun x => sel x (sub i x.property)
      choose tag useTag using tags
      refine ⟨J,inferInstance,tag,?_⟩
      intro x y same
      change dist (g x.val) (g y.val) = dist x.val y.val
      rw [useTag x, useTag y, same]
      exact (L (tag y)).isometry.dist_eq _ _
    have cz : ClosedZeros A g := fun i x y t hx hy zx zy eq =>
      (closure i x y hx hy zx zy eq t.val ⟨t.property.1.le,t.property.2.le⟩).1
    obtain ⟨f,cf,s,sheets,pos,agree,zero⟩ := euclidean_extension cells sh nn cz
    exact ⟨f,cf,rigid_cover cf sheets,s,pos,agree,zero⟩

/-- Theorem 1.1 as literal preimage equalities, including the nested flats. -/
theorem simultaneous (K : SimplicialComplex ℝ (V n)) (fin : K.faces.Finite)
    (bd : ∀ t ∈ K.faces, t.card ≤ n) :
    ∃ f : V n → V n, Continuous f ∧ Cover f ∧
      (∀ x y, dist (f x) (f y) ≤ dist x y) ∧ (∀ x i, 0 ≤ f x i) ∧
      ∀ i : Fin n,
        let A := {x : V n | ∃ t ∈ K.faces, t.card ≤ i.val + 1 ∧
          x ∈ convexHull ℝ (t : Set (V n))}
        f ⁻¹' {v | v i = 0} = A ∧ f ⁻¹' {v | ∀ j : Fin n, i ≤ j → v j = 0} = A := by
  obtain ⟨f,c,s,p,z,cover⟩ := fold_cut_explicit K fin bd
  refine ⟨f,c,cover,s,p,?_⟩
  intro i
  refine ⟨Set.ext (z i), Set.ext ?_⟩
  intro x
  constructor
  · exact fun h => (z i x).mp (h i le_rfl)
  · rintro ⟨t,m,b,h⟩ j ij
    exact (z j x).mpr ⟨t,m,b.trans (Nat.add_le_add_right ij 1),h⟩

#print axioms exactExtension
#print axioms simultaneous
#print axioms radial_extension
#print axioms signed_fold
end
end Review
