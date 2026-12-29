import WeakFold.Main

/-!
# Finite closed polyhedra and the statement in Mathlib vocabulary
-/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry
open scoped Classical
variable {n : ℕ}

/-- A finite closed polyhedral cover carrying actual affine isometry
    equivalences. Each cell uses a subset of one fixed list of tests. -/
theorem rigid_cover {f : E n → E n} (cf : Continuous f) (S : Sheets f) :
    ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
      (q : J → E n →ᵃ[ℝ] ℝ) (C : I → Set J) (R : I → E n ≃ᵃⁱ[ℝ] E n),
      (∀ x, ∃ i, ∀ j ∈ C i, q j x ≤ 0) ∧
      ∀ i x, (∀ j ∈ C i, q j x ≤ 0) → f x = R i x := by
  obtain ⟨D,fd,L,hi,sel⟩ := S
  letI : Fintype D := fd
  have iso : ∀ i, WholeIso (L i) := hi
  let T : D → E n →ᵃⁱ[ℝ] E n := fun i =>
    (Isometry.of_dist_eq (hi i)).affineIsometryOfStrictConvexSpace
  let J := D × D × Fin n
  let q : J → E n →ᵃ[ℝ] ℝ := fun j =>
    (EuclideanSpace.proj j.2.2).toLinearMap.toAffineMap.comp
      ((T j.1).toAffineMap - (T j.2.1).toAffineMap)
  let cellAt := fun x : E n => {j : J | q j x ≤ 0}
  let I := {a : Set J × D // ∃ x, a.1 = cellAt x ∧ f x = L a.2 x}
  refine ⟨I,J,inferInstance,inferInstance,q,fun a => a.val.1,
    fun a => (T a.val.2).toAffineIsometryEquiv rfl,?_,?_⟩
  · intro x
    obtain ⟨i,h⟩ := sel x
    exact ⟨⟨(cellAt x,i),x,rfl,h⟩,fun _ m => m⟩
  rintro ⟨⟨c,i⟩,x,e,ix⟩ y h
  change c = cellAt x at e
  subst c
  change f x = L i x at ix
  change f y = L i y
  have cell : ∀ j, cmp L j x ≤ 0 → cmp L j y ≤ 0 := fun j m => h j m
  exact selected_global cf iso sel ix cell

/-- Expanded statement in Mathlib vocabulary, with no auxiliary
    geometric assumptions or project predicates in the type. -/
theorem fold_cut_explicit {m : ℕ}
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) (fin : K.faces.Finite)
    (bound : ∀ u ∈ K.faces, u.card ≤ m) :
    ∃ f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      Continuous f ∧ (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      (∀ x i, 0 ≤ f x i) ∧
      (∀ (i : Fin m) x, f x i = 0 ↔ ∃ t ∈ K.faces, t.card ≤ i.val + 1 ∧
        x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin m)))) ∧
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
        (q : J → EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ) (C : I → Set J)
        (R : I → EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ x, ∃ i, ∀ j ∈ C i, q j x ≤ 0) ∧
        ∀ i x, (∀ j ∈ C i, q j x ≤ 0) → f x = R i x := by
  obtain ⟨f,poly,sh,nn,d,z⟩ := exact_fold fin bound
  exact ⟨f,poly.1,sh,nn,z,rigid_cover poly.1 d⟩

end WeakFold.Euclid
end
