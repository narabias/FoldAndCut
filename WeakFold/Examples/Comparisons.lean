import Init

/-!
# Abstract distance comparisons for product charts
-/

/- Two distance comparisons in the assembly argument, independent of
   how the required charts and the compression are constructed. -/

namespace WeakFold

/-- An ordered cancellative addition law for distance values. -/
structure Scale (R : Type) where
  le : R → R → Prop
  add : R → R → R
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  monoL : ∀ {a b} c, le a b → le (add c a) (add c b)
  monoR : ∀ {a b} c, le a b → le (add a c) (add b c)
  cancelL : ∀ {a b c}, le (add c a) (add c b) → le a b

namespace Scale
variable {R : Type} (s : Scale R)

/-- Apply to squared distances in a product chart. Lower-case variables
    are output squared distances, upper-case variables are inputs.
    Equal total distance forces equal normal distance. -/
theorem product_chart {t n T N : R} (ht : s.le t T) (hn : s.le n N)
    (Comparable : Prop) (normal : n = N → Comparable) :
    s.le (s.add t n) (s.add T N) ∧ (s.add t n = s.add T N → Comparable) := by
  have h := s.monoR n ht
  refine ⟨s.trans h (s.monoL T hn), ?_⟩
  intro eq
  rw [eq] at h
  exact normal (s.anti hn (s.cancelL h))

/-- Local shortness on near pairs plus compression of all distant pairs.
    The preserved relation depends only on the source pair. -/
theorem compress {X Y : Type} (dx : X → X → R) (dy : Y → Y → R)
    (f P : X → Y) (near rel : X → X → Prop)
    (split : ∀ x y, near x y ∨ ¬ near x y)
    (small : ∀ x y, near x y →
      s.le (dy (f x) (f y)) (dx x y) ∧ (dy (f x) (f y) = dx x y → rel x y))
    (reduce : ∀ x y, s.le (dy (P x) (P y)) (dy (f x) (f y)))
    (delta : R)
    (far : ∀ x y, ¬ near x y → s.le delta (dx x y))
    (diam : ∀ x y, s.le (dy (P x) (P y)) delta ∧ ¬ s.le delta (dy (P x) (P y))) :
    ∀ x y, s.le (dy (P x) (P y)) (dx x y) ∧
      (dy (P x) (P y) = dx x y → rel x y) := by
  intro x y
  rcases split x y with h | h
  · obtain ⟨short, same⟩ := small x y h
    have r := reduce x y
    refine ⟨s.trans r short, ?_⟩
    intro eq
    rw [eq] at r
    exact same (s.anti short r)
  · have lower := far x y h
    obtain ⟨upper, ne⟩ := diam x y
    refine ⟨s.trans upper lower, ?_⟩
    intro eq
    rw [eq] at ne
    exact False.elim (ne lower)

end Scale
end WeakFold
