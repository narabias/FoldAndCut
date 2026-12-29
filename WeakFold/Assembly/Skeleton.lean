import WeakFold.Assembly.Panels

/-!
# Compression and the successor step on the Euclidean skeleton
-/

/-! ## Skeleton -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

def level (K : Complex n) (k : ℕ) : Complex n where
  faces := {s ∈ K.faces | s.card ≤ k}
  not_empty_mem := fun h => K.not_empty_mem h.1
  indep := fun h => K.indep h.1
  down_closed := fun h sub ne => ⟨K.down_closed h.1 sub ne,(Finset.card_le_card sub).trans h.2⟩
  inter_subset_convexHull := fun a b => K.inter_subset_convexHull a.1 b.1

variable {k : ℕ}

lemma level_fin (fin : K.faces.Finite) (k : ℕ) : (level K k).faces.Finite :=
  fin.subset fun _ a => a.1

lemma level_carrier : Carries (level K k) s x ↔ Carries K s x ∧ s.card ≤ k := by
  constructor
  · rintro ⟨⟨hs,b⟩,m,h⟩
    refine ⟨⟨hs,m,?_⟩,b⟩
    intro t ht v
    obtain ⟨u,d⟩ := carries_exists (body_space hs m)
    exact (h u ⟨d.1,(Finset.card_le_card (d.2.2 _ hs m)).trans b⟩ d.2.1).trans (d.2.2 _ ht v)
  · rintro ⟨a,c⟩
    exact ⟨⟨a.1,c⟩,a.2.1,fun _ ht => a.2.2 _ ht.1⟩

lemma level_slot (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (a : Slot (level K k) s t x) : Slot K s t x := by
  obtain ⟨p,c⟩ := face_center hs
  have c' := (level_carrier.mp c).1
  obtain ⟨r,u,v⟩ := ((slot_ray (level_fin fin k) c x).and (slot_ray fin c' x)).exists
  rw [normal_fix a.perp] at u v
  exact (v t).mp (level_carrier.mp ((u t).mpr a)).1

lemma level_fan (fin : K.faces.Finite) (hs : s ∈ (level K k).faces) :
    Fan (level K k) s ⊆ Fan K s := by
  rintro x ⟨t,a⟩
  exact ⟨t,level_slot fin hs a⟩

lemma PiecesOn.restrict {A B : Set (E n)} {f : E n → E n} (h : PiecesOn A f) (sub : B ⊆ A) :
    PiecesOn B f := by
  obtain ⟨I,fi,tag,good⟩ := h
  let inc : B → A := fun x => ⟨x.val,sub x.property⟩
  exact ⟨I,fi,tag ∘ inc,fun x y => good (inc x) (inc y)⟩

variable {N : FieldN n} {f : E n → E n}

theorem level_system (fin : K.faces.Finite) (sys : NormalSystem K N) (k : ℕ) :
    NormalSystem (level K k) N := by
  intro s hs
  obtain ⟨d,compat⟩ := sys s hs.1
  have sub := level_fan fin hs
  exact ⟨⟨d.hom,fun x m => d.norm x (sub m),fun x m y v => d.short x (sub m) y (sub v),
    d.pieces.restrict sub,fun a => d.band (level_slot fin hs a),
    fun a b => d.nested (level_slot fin hs a) (level_slot fin hs b)⟩,by
      intro t ht st x m
      filter_upwards [compat t ht.1 st _ (level_slot fin hs m)] with v h using fun l => h (sub l)⟩

def Stage (K : Complex n) (N : FieldN n) (k : ℕ) (f : E n → E n) :=
  ∀ s ∈ (level K k).faces, Panel (level K k) s f (N s)

def OrderedPair (K : Complex n) (x y : E n) :=
  ∀ s t, Carries K s x → Carries K t y → s ⊆ t ∨ t ⊆ s

lemma Carries.unique (a : Carries K s x) (b : Carries K t x) : s = t :=
  Finset.Subset.antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

lemma panel_order {g : E n → E n} (h : Panel K s f g) (d : NormalData K s g)
    (a : Ready K s p x f g) (b : Ready K s p y f g)
    (eq : dist (f x) (f y) = dist x y) : OrderedPair K x y := by
  intro t u mt mu
  have e := (a.2.1 t).mp mt
  have l := (b.2.1 u).mp mu
  rw [a.2.2 (body_space mt.1 mt.2.1),b.2.2 (body_space mu.1 mu.2.1)] at eq
  have q := sum_short (band_dist (h.color _ a.1) (d.band e) (h.color _ b.1) (d.band l))
    (foot_dist s p x y) (h.short _ a.1 _ b.1) (d.short _ ⟨t,e⟩ _ ⟨u,l⟩)
    dist_nonneg dist_nonneg dist_nonneg
  exact d.nested e l (q.2 eq)

theorem compress_panels (fin : K.faces.Finite) (sys : NormalSystem K N)
    (pan : ∀ s ∈ K.faces, Panel K s f (N s)) :
    ∃ g, (∀ s ∈ K.faces, Panel K s g (N s)) ∧ ShortOn K.space g ∧
      ∀ x ∈ K.space, ∀ y ∈ K.space, dist (g x) (g y) = dist x y → OrderedPair K x y := by
  have near : ∀ p ∈ K.space, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ K.space, x ∈ U → ∀ y ∈ K.space, y ∈ U →
        dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → OrderedPair K x y) := by
    intro p hp
    obtain ⟨s,a⟩ := carries_exists hp
    have h := pan _ a.1
    obtain ⟨U,b,op,m⟩ := mem_nhds_iff.mp (panel_near fin a h)
    exact ⟨U,op,m,fun _ hx ux _ hy uy => ⟨(panel_metric h (sys _ a.1).1 (b ux) (b uy) hx hy).1,
      panel_order h (sys _ a.1).1 (b ux) (b uy)⟩⟩
  have cont : ContinuousOn f K.space := by
    intro x hx
    obtain ⟨U,op,m,b⟩ := near x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hd,sub⟩ := Metric.isOpen_iff.mp op x m
    refine ⟨min δ ε,lt_min hd he,?_⟩
    intro y hy d
    exact lt_of_le_of_lt (b y hy (sub (lt_min_iff.mp d).1) x hx m).1 (lt_min_iff.mp d).2
  have pos : PosOn K.space f := by
    intro x hx i
    obtain ⟨s,a⟩ := carries_exists hx
    exact ((pan _ a.1).color x a i).1
  obtain ⟨R,r,box⟩ := boxed (compact_space fin) cont pos
  obtain ⟨δ,h,hd,a,poly,sh,ord⟩ := compact_compress (compact_space fin) r box (OrderedPair K) near
  refine ⟨h ∘ f,?_,sh,ord⟩
  intro s hs
  have d := pan s hs
  exact ⟨cells_comp d.cells poly,fun x hx y hy => sh x (body_space hs hx.2.1) y (body_space hs hy.2.1),
    fun x hx => a.band (box _ (body_space hs hx.2.1)) (d.color _ hx),
    fun x hx => keep_germ fin a hd box (Subset.refl _) hx (body_space hs)
      (sys _ hs).1 d.color (d.germ x hx)⟩

end WeakFold.Euclid
end

/-! ## Raise -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {k : ℕ} {N : FieldN n} {f g : E n → E n}

/-- A single closed face. All comparisons with older faces take place
    on this face, so different new faces can be filled independently. -/
structure FaceFill (K : Complex n) (N : FieldN n) (k : ℕ)
    (f : E n → E n) (t : Finset (E n)) (g : E n → E n) : Prop where
  cells : Cells (body t) g
  short : ShortOn (Stratum K t) g
  color : ∀ x, Carries K t x → Band ∅ t (g x)
  agree : EqOn g f (body t ∩ (level K k).space)
  boundary : ∀ s, s ⊂ t → ∀ p, Carries K s p →
    ∀ᶠ x in 𝓝 p, x ∈ body t → g x = f (foot s p x) + N s (normal s (x-p))

lemma face_meet_old (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (ct : t.card = k+1) (cu : u.card = k+1) (ne : t ≠ u)
    (a : x ∈ body t) (b : x ∈ body u) : x ∈ (level K k).space := by
  obtain ⟨s,c⟩ := carries_exists (body_space ht a)
  have st := c.2.2 _ ht a
  have su := c.2.2 _ hu b
  have small : s.card ≤ k := by
    by_contra! h
    exact ne ((Finset.eq_of_subset_of_card_le st (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le su (by omega)))
  exact body_space (K:=level K k) ⟨c.1,small⟩ c.2.1

lemma fit_faces
    (fill : ∀ t ∈ K.faces, t.card = k+1 → ∃ g, FaceFill K N k f t g) :
    ∃ h, EqOn h f (level K k).space ∧ ∀ t ∈ K.faces, t.card = k+1 → FaceFill K N k f t h := by
  let I := {t : Finset (E n) // t ∈ K.faces ∧ t.card = k+1}
  choose G good using (fun i : I => fill _ i.property.1 i.property.2)
  have ex : ∀ x : E n, ∃ v : E n, (x ∈ (level K k).space → v = f x) ∧
      ∀ i : I, x ∈ body i.val → v = G i x := by
    intro x
    by_cases m : x ∈ (level K k).space
    · exact ⟨f x,fun _ => rfl,fun i b => ((good i).agree ⟨b,m⟩).symm⟩
    by_cases b : ∃ i : I, x ∈ body i.val
    · obtain ⟨i,bi⟩ := b
      refine ⟨G i x,fun a => False.elim (m a),?_⟩
      intro j bj
      have e : i = j := Subtype.ext (by_contradiction fun ne => m
        (face_meet_old i.property.1 j.property.1 i.property.2 j.property.2 ne bi bj))
      rw [e]
    · exact ⟨f x,fun _ => rfl,fun i a => False.elim (b ⟨i,a⟩)⟩
  choose h old new using ex
  refine ⟨h,fun x a => old x a,?_⟩
  intro t ht ct
  let i : I := ⟨t,ht,ct⟩
  have e : EqOn h (G i) (body t) := fun x a => new x i a
  have b : FaceFill K N k f t (G i) := good i
  refine ⟨transfer_cells b.cells e.symm,?_,?_,fun x a => old x a.2,?_⟩
  · intro x a y d
    rw [e a.2.1,e d.2.1]
    exact b.short x a y d
  · intro x a
    rw [e a.2.1]
    exact b.color x a
  · intro s st p c
    filter_upwards [b.boundary s st p c] with x v using fun m => (e m).trans (v m)

theorem raise_stage (fin : K.faces.Finite) (sys : NormalSystem K N) (prev : Stage K N k f)
    (fill : ∀ t ∈ K.faces, t.card = k+1 → ∃ g, FaceFill K N k f t g) :
    ∃ h, Stage K N (k+1) h ∧ EqOn h f (level K k).space := by
  obtain ⟨h,e,d⟩ := fit_faces fill
  refine ⟨h,?_,e⟩
  intro s hs
  have size : s.card ≤ k+1 := hs.2
  by_cases small : s.card ≤ k
  · have sm : s ∈ (level K k).faces := ⟨hs.1,small⟩
    have b := prev _ sm
    have eq : EqOn h f (body s) := fun _ m => e (body_space sm m)
    have back : ∀ x, Carries (level K (k+1)) s x → Carries (level K k) s x :=
      fun _ a => level_carrier.mpr ⟨(level_carrier.mp a).1,small⟩
    refine ⟨transfer_cells b.cells eq.symm,?_,?_,?_⟩
    · intro x a y l
      rw [eq a.2.1,eq l.2.1]
      exact b.short x (back x a) y (back y l)
    · intro x a
      rw [eq a.2.1]
      exact b.color x (back x a)
    · intro p c
      haveI : Finite K.faces := fin
      have allnew : ∀ᶠ x in 𝓝 p, ∀ t : K.faces, t.val.card = k+1 → s ⊆ t.val →
          x ∈ body t.val → h x = f (foot s p x) + N s (normal s (x-p)) := by
        apply eventually_all.mpr
        intro t
        by_cases u : t.val.card = k+1 ∧ s ⊆ t.val
        · have st := Finset.ssubset_iff_subset_ne.mpr
            ⟨u.2,show s ≠ t.val from fun same => by have := congrArg Finset.card same;omega⟩
          filter_upwards [(d t.val t.property u.1).boundary _ st _ (level_carrier.mp c).1]
            with x m using fun _ _ => m
        · exact eventually_of_forall (fun _ a l => False.elim (u ⟨a,l⟩))
      filter_upwards [allnew,b.germ p (back p c),foot_chart fin (level_carrier.mp c).1,
        c.upward (level_fin fin _)] with x g m ft up
      intro hx
      rw [eq ft.2.1]
      obtain ⟨t,a⟩ := carries_exists hx
      have le : t.card ≤ k+1 := a.1.2
      by_cases l : t.card ≤ k
      · have v : x ∈ (level K k).space := body_space (K:=level K k) ⟨a.1.1,l⟩ a.2.1
        exact (e v).trans (m v)
      · exact g ⟨t,a.1.1⟩ (show t.card = k+1 by omega) (up t a.1 a.2.1) a.2.1
  · have z := d s hs.1 (by omega)
    refine ⟨z.cells,fun x a y b => z.short x (level_carrier.mp a).1 y (level_carrier.mp b).1,
      fun x a => z.color x (level_carrier.mp a).1,?_⟩
    intro p c
    filter_upwards [c.upward (level_fin fin _)] with x up
    intro hx
    obtain ⟨t,a⟩ := carries_exists hx
    have le : t.card ≤ k+1 := a.1.2
    have eq := Finset.eq_of_subset_of_card_le (up t a.1 a.2.1) (by omega)
    subst t
    rw [foot_fixed c.2.1 a.2.1,normal_kill (body_sub a.2.1 c.2.1),
      (sys s hs.1).1.origin,add_zero]

end WeakFold.Euclid
end
