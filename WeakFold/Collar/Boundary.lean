import WeakFold.Collar.Thickening

/-!
# A single short map near the old faces
-/

/-! ## Boundary -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def raw (s : Finset (E n)) (p : E n) (N : FieldN n) (f : E n → E n) (x : E n) :=
  f (foot s p x) + N s (normal s (x-p))

lemma raw_body (sys : NormalSystem K N) (c : Carries K s p) (mx : x ∈ body s) :
    raw s p N f x = f x := by
  rw [raw,foot_fixed c.2.1 mx,normal_kill (body_sub mx c.2.1),(sys _ c.1).1.origin,add_zero]

lemma raw_product (sys : NormalSystem K N) (fin : K.faces.Finite) (c : Carries K s p) :
    ProductAt K s p (raw s p N f) (N s) := by
  filter_upwards [foot_chart fin c] with x a
  intro _
  rw [raw_body sys c a.2.1]
  rfl

lemma old_carrier (m : x ∈ (level K k).space) (h : Carries K s x) :
    Carries (level K k) s x := by
  obtain ⟨u,c⟩ := carries_exists m
  rwa [h.unique (level_carrier.mp c).1]

lemma raw_compatible (fin : K.faces.Finite) (sys : NormalSystem K N) (old : Stage K N k f)
    (c : Carries (level K k) s p) :
    ∀ᶠ q in 𝓝 p, ∀ u, Carries (level K k) u q →
      GermEq K.space q (raw s p N f) (raw u q N f) := by
  have a := (level_carrier.mp c).1
  have prev := (old _ c.1).germ p c
  have eq : ∀ᶠ y in 𝓝 p, y ∈ (level K k).space → raw s p N f y = f y := by
    filter_upwards [prev] with y h using fun m => (h m).symm
  have next := inherit_product (f:=raw s p N f) (N:=N) fin a
    (raw_product sys fin a) (sys _ a.1).2
  filter_upwards [next,eq.eventually_nhds] with q m e
  intro u d
  have b := (level_carrier.mp d).1
  have lim := foot_lim b.2.1 b.2.1
  filter_upwards [m u b,lim.eventually e,foot_chart fin b] with x w z l
  intro hx
  rw [w hx,z (body_space d.1 l.2.1)]
  rfl

def Boundary (K : Complex n) (t : Finset (E n)) (k : ℕ) :=
  body t ∩ (level K k).space

lemma boundary_compact (fin : K.faces.Finite) (t : Finset (E n)) (k : ℕ) :
    IsCompact (Boundary K t k) :=
  (compact_space (level_fin fin k)).inter_left (body_closed t)

def BoundaryLaw (K : Complex n) (t : Finset (E n)) (k : ℕ) (N : FieldN n)
    (f g : E n → E n) :=
  ∀ p ∈ Boundary K t k, ∀ s, Carries K s p → GermEq K.space p g (raw s p N f)

/-- Choose a representative agreeing locally with each boundary product. -/
theorem boundary_germs (fin : K.faces.Finite) (sys : NormalSystem K N)
    (old : Stage K N k f) (t : Finset (E n)) : ∃ g, BoundaryLaw K t k N f g := by
  have aux : ∀ p, ∃ s, p ∈ (level K k).space → Carries (level K k) s p := by
    intro p
    by_cases m : p ∈ (level K k).space
    · obtain ⟨s,h⟩ := carries_exists m
      exact ⟨s,fun _ => h⟩
    · exact ⟨∅,fun a => False.elim (m a)⟩
  choose S c using aux
  let G := fun p => raw (S p) p N f
  have a : ∀ p ∈ Boundary K t k, ∀ᶠ q in 𝓝 p, q ∈ Boundary K t k → GermEq K.space q (G p) (G q) := by
    intro p m
    filter_upwards [raw_compatible fin sys old (c p m.2)] with q b using fun h => b _ (c q h.2)
  obtain ⟨g,h⟩ := glue_germs (boundary_compact fin t k) G a
  refine ⟨g,?_⟩
  intro p m s d
  rw [d.unique (level_carrier.mp (c _ m.2)).1]
  exact h p m

lemma BoundaryLaw.agree (law : BoundaryLaw K t k N f g) (sys : NormalSystem K N) :
    EqOn g f (Boundary K t k) := by
  intro p m
  obtain ⟨s,c⟩ := carries_exists m.2
  have a := (level_carrier.mp c).1
  exact ((law p m s a).self_of_nhds (body_space a.1 a.2.1)).trans (raw_body sys a a.2.1)

lemma boundary_tight (a : Prepared K N k f) (hx : x ∈ Boundary K t k) (hy : y ∈ Boundary K t k)
    (e : dist (f x) (f y) = dist x y) : segment ℝ x y ⊆ Boundary K t k := by
  obtain ⟨s,c⟩ := carries_exists hx.2
  obtain ⟨u,d⟩ := carries_exists hy.2
  have inside := (convex_convexHull ℝ (t : Set (E n))).segment_subset hx.1 hy.1
  apply subset_inter inside
  rcases a.2.2 _ hx.2 _ hy.2 e s u c d with l|l
  · exact ((convex_convexHull ℝ (u : Set (E n))).segment_subset
      (body_mono l c.2.1) d.2.1).trans (body_space d.1)
  · exact ((convex_convexHull ℝ (s : Set (E n))).segment_subset
      c.2.1 (body_mono l d.2.1)).trans (body_space c.1)

end WeakFold.Euclid
end

/-! ## Uniform shortness near the boundary -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

lemma product_pieces {T Z : E n → E n} {h : E n → E n}
    (l : PiecesOn A f) (r : PiecesOn B g) (a : MapsTo T D A) (b : MapsTo Z D B)
    (e : ∀ x ∈ D, ∀ y ∈ D, dist (f (T x)) (f (T y)) = dist (T x) (T y) →
      dist (g (Z x)) (g (Z y)) = dist (Z x) (Z y) → dist (h x) (h y) = dist x y) :
    PiecesOn D h := by
  obtain ⟨I,fi,c,u⟩ := l
  obtain ⟨J,fj,d,v⟩ := r
  let X (x : D) : A := ⟨T x.val,a x.property⟩
  let Y (x : D) : B := ⟨Z x.val,b x.property⟩
  refine ⟨I × J,inferInstance,fun x => (c (X x),d (Y x)),?_⟩
  intro x y eq
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  exact e _ x.property _ y.property (u (X x) (X y) l) (v (Y x) (Y y) r)

structure BandPatch (D : Set (E n)) (K : Complex n) (s : Finset (E n)) (p : E n)
    (f g : E n → E n) (N : FieldN n) : Prop where
  footIn : ∀ x ∈ D, Carries K s (foot s p x)
  slot : ∀ x ∈ D, ∀ u, Carries K u x → Slot K s u (normal s (x-p))
  prod : EqOn g (raw s p N f) D

lemma BandPatch.sound (a : BandPatch D K s p f g N) (sub : D ⊆ K.space)
    (d : NormalData K s (N s))
    (col : ∀ x, Carries K s x → Band ∅ s (f x))
    (short : ShortOn (Stratum K s) f) (cells : Cells (body s) f) :
    ShortOn D g ∧ PiecesOn D g ∧ ∀ x ∈ D, ∀ u, Carries K u x → Band ∅ u (g x) := by
  have m : ∀ x ∈ D, normal s (x-p) ∈ Fan K s := by
    intro x hx
    obtain ⟨u,w⟩ := carries_exists (sub hx)
    exact ⟨u,a.slot x hx u w⟩
  have eq : ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y)^2 =
      dist (f (foot s p x)) (f (foot s p y))^2 +
      dist (N s (normal s (x-p))) (N s (normal s (y-p)))^2 := by
    intro x hx y hy
    obtain ⟨u,h⟩ := m x hx
    obtain ⟨v,l⟩ := m y hy
    rw [a.prod hx,a.prod hy]
    exact band_dist (col _ (a.footIn _ hx)) (d.band h) (col _ (a.footIn _ hy)) (d.band l)
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    exact (sum_short (eq _ hx _ hy) (foot_dist s p x y)
      (short _ (a.footIn _ hx) _ (a.footIn _ hy)) (d.short _ (m _ hx) _ (m _ hy))
      dist_nonneg dist_nonneg dist_nonneg).1
  · apply product_pieces (T:=foot s p) (Z:=fun x => normal s (x-p))
      (cells_pieces cells) d.pieces (fun _ hx => (a.footIn _ hx).2.1) (fun _ hx => m _ hx)
    intro x hx y hy l r
    have e := eq _ hx _ hy
    rw [l,r] at e
    exact sum_iso e (foot_dist s p x y) dist_nonneg dist_nonneg
  · intro x hx u c
    have h := a.slot x hx u c
    rw [a.prod hx]
    exact (col _ (a.footIn _ hx)).join (d.band h) (Finset.empty_subset _) h.2.1

def Colored (K : Complex n) (A : Set (E n)) (g : E n → E n) :=
  ∀ x ∈ A, ∀ u, Carries K u x → Band ∅ u (g x)

lemma boundary_patch (fin : K.faces.Finite) (sys : NormalSystem K N)
    (old : Stage K N k f) (law : BoundaryLaw K t k N f g)
    (ht : t ∈ K.faces) (m : p ∈ Boundary K t k) :
    ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ShortOn (body t ∩ U) g ∧
      PiecesOn (body t ∩ U) g ∧ Colored K (body t ∩ U) g := by
  obtain ⟨s,c⟩ := carries_exists m.2
  have h := (level_carrier.mp c).1
  have e := (foot_chart fin h).and ((carrier_chart fin h).and (law _ m s h))
  obtain ⟨U,b,o,l⟩ := mem_nhds_iff.mp e
  have a : BandPatch (body t ∩ U) K s p f g N :=
    ⟨fun _ hx => (b hx.2).1,fun _ hx u => ((b hx.2).2.1 u).mp,
      fun _ hx => (b hx.2).2.2 (body_space ht hx.1)⟩
  have lift : ∀ x, Carries K s x → Carries (level K k) s x :=
    fun _ w => level_carrier.mpr ⟨w,c.1.2⟩
  have z := old _ c.1
  exact ⟨U,o,l,a.sound (fun _ hx => body_space ht hx.1) (sys _ h.1).1
    (fun x w => z.color _ (lift x w)) (fun x w y v => z.short _ (lift x w) _ (lift y v)) z.cells⟩

theorem boundary_thick (fin : K.faces.Finite) (sys : NormalSystem K N)
    (old : Prepared K N k f) (law : BoundaryLaw K t k N f g) (ht : t ∈ K.faces) :
    ∃ U : Set (E n), IsOpen U ∧ Boundary K t k ⊆ U ∧ ShortOn (body t ∩ U) g := by
  have a := law.agree sys
  apply thick_short (boundary_compact fin t k) (inter_subset_left _ _) (convex_convexHull ℝ _)
  · intro x hx y hy
    rw [a hx,a hy]
    exact old.2.1 x hx.2 y hy.2
  · intro x hx y hy e
    rw [a hx,a hy] at e
    exact boundary_tight old hx hy e
  · intro p m
    obtain ⟨U,o,l,b,_⟩ := boundary_patch fin sys old.1 law ht m
    exact ⟨U,o,l,b⟩

end WeakFold.Euclid
end
