import Init

/-!
# Zero-set invariant for one-point extensions
-/

/- Weak fold-and-cut: the zero-set argument, relative to geometric inputs.
   Lean 4.8.0, standard library only. All assumptions are explicit parameters.
   Index types: X = points, R = distances, I = coordinates, T = open segment parameters.
   On is the prescribed set A. Values of g away from On are immaterial. -/

namespace WeakFold

structure Model (X R I T : Type) where
  dist : X → X → R
  le : R → R → Prop
  seg : X → X → T → X
  zero : I → X → Prop
  On : X → Prop
  g : X → X
  /-- Intended to encode finite piecewise isometry and the orthant restriction. -/
  admissible : (X → X) → Prop

namespace Model
variable {X R I T : Type} (m : Model X R I T)

def ShortOn (A : X → Prop) (f : X → X) : Prop :=
  ∀ x y, A x → A y → m.le (m.dist (f x) (f y)) (m.dist x y)

def Good (f : X → X) : Prop :=
  m.admissible f ∧ m.ShortOn (fun _ => True) f

def Tight (f : X → X) (x y : X) : Prop :=
  m.dist (f x) (f y) = m.dist x y

def Safe (f : X → X) : Prop :=
  ∀ i x, m.zero i (f x) → m.On x ∧ f x = m.g x

/-- Faces are predicates on points. If a coordinate vanishes at x, all
    of its carrier must be in its zero set. The carrier is segment-convex. -/
structure Carriers where
  face : X → X → Prop
  self : ∀ x, m.On x → face x x
  convex : ∀ p x y t, m.On p → face p x → face p y → face p (m.seg x y t)
  vanishes : ∀ i p x, m.On p → m.zero i (m.g p) → face p x →
    m.On x ∧ m.zero i (m.g x)
  comparable : ∀ x y, m.On x → m.On y → m.Tight m.g x y →
    (∀ z, face x z → face y z) ∨ (∀ z, face y z → face x z)

/-- Derive condition (1) from the comparable-carriers hypothesis (2). -/
theorem closed_from_faces (F : m.Carriers) (i : I) (x y : X) (t : T)
    (hx : m.On x) (hy : m.On y) (zx : m.zero i (m.g x)) (zy : m.zero i (m.g y))
    (tight : m.Tight m.g x y) :
    m.On (m.seg x y t) ∧ m.zero i (m.g (m.seg x y t)) := by
  rcases F.comparable x y hx hy tight with xy | yx
  · exact F.vanishes i y _ hy zy
      (F.convex y x y t hy (xy x (F.self x hx)) (F.self y hy))
  · exact F.vanishes i x _ hx zx
      (F.convex x x y t hx (F.self x hx) (yx y (F.self y hy)))

/-- The geometric laws used by the proof. For spherical geometry apply
    these to the allowed short arcs only. -/
structure Laws : Prop where
  shortG : m.ShortOn m.On m.g
  /-- Condition (1) in the manuscript. -/
  closedZero : ∀ i x y t, m.On x → m.On y →
    m.zero i (m.g x) → m.zero i (m.g y) → m.Tight m.g x y →
    m.On (m.seg x y t) ∧ m.zero i (m.g (m.seg x y t))
  /-- For endpoints in the target orthant, an interior zero forces two zeros.
      The endpoint distance is tied to a source radius. -/
  zeroEnds : ∀ (f : X → X) (a y : X) (t : T) (i : I), m.Good f → m.On a →
    m.dist (m.g a) (f y) = m.dist a y →
    m.zero i (m.seg (m.g a) (f y) t) →
    m.zero i (m.g a) ∧ m.zero i (f y)
  /-- Equality case of the short-map inequality on a unique shortest segment. -/
  rigid : ∀ (A : X → Prop) (f : X → X) x y t,
    m.Tight m.g x y → m.On x → m.On y →
    m.ShortOn A f → A x → A y → A (m.seg x y t) → m.Tight f x y →
    f (m.seg x y t) = m.seg (f x) (f y) t

/-- A single cone update. No zero-set or prior-anchor invariant is assumed.
    'fixed' says that points outside the strict modification region stay put. -/
structure Step (a : X) (f h : X → X) : Prop where
  hit : h a = m.g a
  fixed : ∀ x, m.le (m.dist (m.g a) (f x)) (m.dist a x) → h x = f x
  shape : ∀ x, h x = f x ∨ x = a ∨
    ∃ y t, m.dist (m.g a) (f y) = m.dist a y ∧
      x = m.seg a y t ∧ h x = m.seg (m.g a) (f y) t

theorem safe_step (L : m.Laws) {a : X} {f h : X → X}
    (ha : m.On a) (good : m.Good f) (s : m.Step a f h)
    (prev : m.Safe f) : m.Safe h := by
  intro i x hx
  rcases s.shape x with unchanged | rfl | ⟨y, t, boundary, rfl, interp⟩
  · rw [unchanged] at hx
    rw [unchanged]
    exact prev i x hx
  · exact ⟨ha, s.hit⟩
  · rw [interp] at hx
    obtain ⟨za, zy⟩ := L.zeroEnds f a y t i good ha boundary hx
    obtain ⟨hy, matchY⟩ := prev i y zy
    rw [matchY] at zy boundary interp
    have tight : m.Tight m.g a y := boundary
    have inside := (L.closedZero i a y t ha hy za zy tight).1
    exact ⟨inside, interp.trans (L.rigid m.On m.g a y t tight ha hy L.shortG ha hy inside tight).symm⟩

theorem keep_anchor (L : m.Laws) {a x : X} {f h : X → X}
    (ha : m.On a) (hx : m.On x) (s : m.Step a f h)
    (eq : f x = m.g x) : h x = m.g x := by
  have outside : m.le (m.dist (m.g a) (f x)) (m.dist a x) := by
    rw [eq]
    exact L.shortG a x ha hx
  exact (s.fixed x outside).trans eq

/-- Geometry still to be supplied: a positive initial folding, and a
    realizable cone operation on admissible short maps. -/
structure Construction : Prop where
  start : ∃ f, m.Good f ∧ ∀ i x, ¬ m.zero i (f x)
  update : ∀ a f, m.On a → m.Good f → ∃ h, m.Good h ∧ m.Step a f h

theorem finite_anchors (L : m.Laws) (C : m.Construction) (as_ : List X)
    (valid : ∀ x, x ∈ as_ → m.On x) :
    ∃ f, m.Good f ∧ m.Safe f ∧ ∀ x, x ∈ as_ → f x = m.g x := by
  induction as_ with
  | nil =>
    obtain ⟨f, good, pos⟩ := C.start
    exact ⟨f, good, fun i x z => False.elim (pos i x z), fun _ hx => nomatch hx⟩
  | cons a rest ih =>
    have ha : m.On a := valid a (.head _)
    have tailOn : ∀ x, x ∈ rest → m.On x := by
      intro x hx
      exact valid x (.tail a hx)
    obtain ⟨f, good, safe, matched⟩ := ih tailOn
    obtain ⟨h, goodH, stepH⟩ := C.update a f ha good
    refine ⟨h, goodH, m.safe_step L ha good stepH safe, ?_⟩
    intro x hx
    cases hx with
    | head => exact stepH.hit
    | tail _ hx => exact m.keep_anchor L ha (tailOn x hx) stepH (matched x hx)

/-- The tight-segment hull uses only points of A. It does not mention the extension. -/
inductive Hull (m : Model X R I T) (anchors : List X) : X → Prop where
  | anchor {x} : x ∈ anchors → Hull m anchors x
  | join {x y} (t : T) : Hull m anchors x → Hull m anchors y →
      m.On x → m.On y → m.On (m.seg x y t) →
      m.Tight m.g x y → Hull m anchors (m.seg x y t)

theorem match_hull (L : m.Laws) {anchors : List X} {f : X → X}
    (good : m.Good f) (matchA : ∀ x, x ∈ anchors → f x = m.g x)
    {p : X} (hp : Hull m anchors p) : f p = m.g p := by
  induction hp with
  | anchor hx => exact matchA _ hx
  | @join x y t _ _ hx hy hp tight ihx ihy =>
    have tightF : m.Tight f x y := by
      unfold Tight
      rw [ihx, ihy]
      exact tight
    have eqF := L.rigid (fun _ => True) f x y t tight hx hy good.2
      trivial trivial trivial tightF
    have eqG := L.rigid m.On m.g x y t tight hx hy L.shortG hx hy hp tight
    rw [eqF, eqG, ihx, ihy]

/-- Conditional zero-preserving extension theorem.
    The witness on A is generated from finitely many anchors by tight joins. -/
theorem extension (L : m.Laws) (C : m.Construction) (anchors : List X)
    (valid : ∀ x, x ∈ anchors → m.On x)
    (cover : ∀ x, m.On x → Hull m anchors x) :
    ∃ f, m.Good f ∧ (∀ x, m.On x → f x = m.g x) ∧
      ∀ i x, m.zero i (f x) ↔ m.On x ∧ m.zero i (m.g x) := by
  obtain ⟨f, good, safe, matchA⟩ := m.finite_anchors L C anchors valid
  have agrees : ∀ x, m.On x → f x = m.g x :=
    fun x hx => m.match_hull L good matchA (cover x hx)
  refine ⟨f, good, agrees, ?_⟩
  intro i x
  constructor
  · intro h
    obtain ⟨hx, eq⟩ := safe i x h
    exact ⟨hx, eq ▸ h⟩
  · rintro ⟨hx, z⟩
    rw [agrees x hx]
    exact z

/-- Every nonempty family of coordinate equations is preserved simultaneously.
    For a flag take J to be the suffix of coordinates i > j. -/
theorem flag_preimages (L : m.Laws) (C : m.Construction) (anchors : List X)
    (valid : ∀ x, x ∈ anchors → m.On x)
    (cover : ∀ x, m.On x → Hull m anchors x) :
    ∃ f, m.Good f ∧ (∀ x, m.On x → f x = m.g x) ∧
      ∀ J : I → Prop, (∃ i, J i) → ∀ x,
       (∀ i, J i → m.zero i (f x)) ↔ m.On x ∧ ∀ i, J i → m.zero i (m.g x) := by
  obtain ⟨f, good, agrees, eq⟩ := m.extension L C anchors valid cover
  refine ⟨f, good, agrees, ?_⟩
  rintro J ⟨i, hi⟩ x
  constructor
  · intro h
    exact ⟨((eq i x).mp (h i hi)).1, fun j hj => ((eq j x).mp (h j hj)).2⟩
  · rintro ⟨hx, h⟩ j hj
    exact (eq j x).mpr ⟨hx, h j hj⟩

end Model

end WeakFold
