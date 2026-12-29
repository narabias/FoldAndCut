import WeakFold.Statement

/-!
# Exact extension criterion

The extension construction uses only membership of the open segment in the
domain. Here we recover the full zero-set condition, including the endpoints,
and show that it is also necessary.
-/

namespace WeakFold.Euclid
open Set
variable {n : ℕ} {A : Set (E n)} {g : E n → E n}

/-- A tight chord of two points in the same coordinate zero set lies in that zero set. -/
def TightZeros (A : Set (E n)) (g : E n → E n) : Prop :=
  ∀ (i : Fin n) (x y : E n), x ∈ A → y ∈ A → g x i = 0 → g y i = 0 →
    dist (g x) (g y) = dist x y → ∀ t ∈ Icc (0 : ℝ) 1,
      mix x y t ∈ A ∧ g (mix x y t) i = 0

/-- Necessary and sufficient condition for nonnegative extension without new zeros. -/
theorem exact_extension_iff (cells : Cells A g) (short : ShortOn A g) (pos : PosOn A g) :
    (∃ f : E n → E n, PolyFold f ∧ Short f ∧ Nonneg f ∧
      (∀ x ∈ A, f x = g x) ∧ ∀ i x, f x i = 0 ↔ x ∈ A ∧ g x i = 0) ↔ TightZeros A g := by
  constructor
  · rintro ⟨f, _, sh, _, agree, zeros⟩ i x y hx hy zx zy tight t ht
    have eq : dist (f x) (f y) = dist x y := by
      rw [agree x hx, agree y hy, tight]
    apply (zeros i _).mp
    rw [rigid ht eq (sh x _) (sh y _), mix_apply, agree x hx, agree y hy, zx, zy]
    simp
  · intro h
    apply extension_poly cells short pos
    intro i x y t hx hy zx zy tight
    exact (h i x y hx hy zx zy tight t.val ⟨t.property.1.le, t.property.2.le⟩).1

end WeakFold.Euclid
