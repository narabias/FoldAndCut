import WeakFold.Fan.Extension

/-!
# Combining sectors and constructing the normal system
-/

/-! ## The successor step -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

lemma Above.lower (fin : K.faces.Finite) (up : Above K s N) (k : ℕ) :
    Above (level K k) s N := by
  intro t ht st
  obtain ⟨d,compat⟩ := up t ht.1 st
  have sub := level_fan fin ht
  exact ⟨⟨d.hom,fun x m => d.norm x (sub m),fun x m y v => d.short x (sub m) y (sub v),
    d.pieces.restrict sub,fun a => d.band (level_slot fin ht a),
    fun a b => d.nested (level_slot fin ht a) (level_slot fin ht b)⟩,by
      intro u hu tu x m
      filter_upwards [compat u hu.1 tu _ (level_slot fin ht m)] with v h using fun l => h (sub l)⟩

lemma pieces_cover {I : Type} [Finite I] (U : I → Set (E n))
    (cover : ∀ x ∈ A, ∃ i, x ∈ U i) (h : ∀ i, PiecesOn (U i) f) :
    PiecesOn A f := by
  letI := Fintype.ofFinite I
  have e : ∀ J : Finset I, PiecesOn (⋃ i ∈ J, U i) f := by
    intro J
    induction J using Finset.induction_on with
    | empty => simpa using cells_pieces (cells_empty f)
    | @insert i J _ ih => simpa only [Finset.set_biUnion_insert] using (h i).union ih
  apply (e Finset.univ).restrict
  intro x hx
  obtain ⟨i,m⟩ := cover x hx
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,m⟩

def NewSector (K : Complex n) (s : Finset (E n)) (k : ℕ) (t : Finset (E n)) :=
  t ∈ K.faces ∧ s ⊆ t ∧ t.card = k+1

structure FanJoin (K : Complex n) (s : Finset (E n)) (k : ℕ)
    (N : FieldN n) (f g : E n → E n) : Prop where
  hom : Homogeneous g
  old : EqOn g f (Fan (level K k) s)
  fresh : ∀ t, NewSector K s k t → ∃ h, SectorFill K s t k N f h ∧ EqOn g h (Sector s t)

lemma next_face (hs : s ∈ (level K k).faces) : s ∈ (level K (k+1)).faces :=
  ⟨hs.1,Nat.le_succ_of_le hs.2⟩

/-- Glue all sectors of a fixed rank along the previous stage. -/
theorem join_fan (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (hs : s ∈ (level K k).faces) (up : Above K s N) (old : SectorStage K s k N f) :
    ∃ g, FanJoin K s k N f g := by
  have ex : ∀ t : Finset (E n), ∃ h, Homogeneous h ∧ (t.card ≤ k → h = f) ∧
      (NewSector K s k t → SectorFill K s t k N f h) := by
    intro t
    by_cases a : NewSector K s k t
    · obtain ⟨h,d⟩ := sector_fill fin bound hs a.1 a.2.1 a.2.2 up old
      exact ⟨h,d.hom,fun b => False.elim ((Nat.not_succ_le_self k) (a.2.2.ge.trans b)),fun _ => d⟩
    · exact ⟨f,old.data.hom,fun _ => rfl,fun b => False.elim (a b)⟩
  choose H hom low fill using ex
  let C := level K (k+1)
  have pick : ∀ x, ∃ v : E n, (x ∉ Fan C s → v = 0) ∧
      ∀ t, Slot C s t x → v = H t x := by
    intro x
    by_cases a : x ∈ Fan C s
    · obtain ⟨t,b⟩ := a
      exact ⟨H t x,fun h => False.elim (h ⟨t,b⟩),fun u c => by rw [b.unique c]⟩
    · exact ⟨0,fun _ => rfl,fun t b => False.elim (a ⟨t,b⟩)⟩
  choose g out eq using pick
  have prev : EqOn g f (Fan (level K k) s) := by
    rintro x ⟨u,c⟩
    have w := (level_slot fin hs c).lower (Nat.le_succ_of_le c.1.2)
    rw [eq x u w,low u c.1.2]
  refine ⟨g,?_,prev,?_⟩
  · intro x r hr
    rcases hr.eq_or_lt with z|l
    · rw [← z,zero_smul,zero_smul,prev (show (0:E n) ∈ Fan (level K k) s from ⟨s,slot_zero hs⟩),
        old.data.origin]
    by_cases m : x ∈ Fan C s
    · obtain ⟨u,c⟩ := m
      rw [eq _ u ((slot_pos l).mpr c),eq _ u c,hom _ _ _ l.le]
    · have q : r • x ∉ Fan C s := by
        rintro ⟨u,c⟩
        exact m ⟨u,(slot_pos l).mp c⟩
      rw [out _ q,out _ m,smul_zero]
  · intro t a
    refine ⟨H t,fill t a,?_⟩
    intro v m
    obtain ⟨u,c⟩ := sector_fan fin hs.1 a.1 a.2.1 m
    have ut := c.2.2.2 _ a.1 a.2.1 m
    by_cases e : u = t
    · subst u
      exact eq _ t (c.lower a.2.2.le)
    · have l := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ut,e⟩)
      have ct := a.2.2
      have b : v ∈ Fan (level K k) s := ⟨u,c.lower (by omega)⟩
      exact (prev b).trans ((fill t a).agree ⟨m,b⟩).symm

lemma FanJoin.next_law (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (up : Above K s N) (old : SectorStage K s k N f) (a : FanJoin K s k N f g)
    (ht : t ∈ (level K (k+1)).faces) (st : s ⊂ t) :
    Compatible (level K (k+1)) s t g (N t) := by
  intro x w
  have nx := mt w.apex.mp (Finset.ssubset_iff_subset_ne.mp st).2
  have b := level_slot fin (next_face hs) w
  by_cases small : t.card ≤ k
  · have low := b.lower small
    obtain ⟨p,c⟩ := face_center hs
    haveI : Finite K.faces := fin
    have patch : ∀ᶠ y in 𝓝 x, ∀ i : K.faces, NewSector K s k i.val →
        t ⊆ i.val → y ∈ Sector s i.val → g y = fanRaw t N f y := by
      apply eventually_all.mpr
      intro i
      by_cases z : NewSector K s k i.val ∧ t ⊆ i.val
      · obtain ⟨H,d,e⟩ := a.fresh i.val z.1
        have m := sector_mono z.2 b.2.2.1
        filter_upwards [d.boundary x m nx t low] with y v using fun _ _ hy => (e hy).trans (v hy)
      · exact eventually_of_forall fun _ v u => False.elim (z ⟨v,u⟩)
    filter_upwards [patch,fan_upward fin hs.1 b,tang_chart (level_fin fin k) c low,
      old.law t low.1 st _ low] with y h j r q
    rintro ⟨u,d⟩
    have e := level_slot fin (next_face hs) d
    have m : tang t y ∈ Fan (level K k) s := ⟨t,r e.perp⟩
    rw [a.old m]
    by_cases sm : u.card ≤ k
    · have l : y ∈ Fan (level K k) s := ⟨u,e.lower sm⟩
      exact (a.old l).trans (q l)
    · have card : u.card ≤ k+1 := d.1.2
      exact h ⟨u,e.1⟩ ⟨e.1,e.2.1,show u.card = k+1 by omega⟩ (j u e) e.2.2.1
  · filter_upwards [fan_upward fin hs.1 b] with y h
    rintro ⟨u,d⟩
    have card : u.card ≤ k+1 := d.1.2
    have tu := Finset.eq_of_subset_of_card_le (h u (level_slot fin (next_face hs) d)) (by omega)
    subst u
    rw [tang_fix d.tangent,normal_kill d.tangent,(up t ht.1 st).1.origin,add_zero]

theorem FanJoin.panels (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (up : Above K s N) (old : SectorStage K s k N f) (a : FanJoin K s k N f g) :
    FanPanels (level K (k+1)) s N g := by
  have pick : ∀ t ∈ (level K (k+1)).faces, s ⊆ t →
      (∀ x ∈ Sector s t, ‖g x‖ = ‖x‖) ∧ ShortOn (Sector s t) g ∧ PiecesOn (Sector s t) g ∧
      (∀ x, Slot (level K (k+1)) s t x → Band s t (g x)) := by
    intro t ht st
    by_cases small : t.card ≤ k
    · have sub := sector_fan (level_fin fin k) hs (t:=t) ⟨ht.1,small⟩ st
      have eq : EqOn g f (Sector s t) := fun _ m => a.old (sub m)
      refine ⟨fun x m => by rw [eq m];exact old.data.norm _ (sub m),?_,
        (old.data.pieces.restrict sub).congr eq.symm,?_⟩
      · intro x m y v
        rw [eq m,eq v]
        exact old.data.short _ (sub m) _ (sub v)
      · intro x b
        rw [eq b.2.2.1]
        exact old.data.band ((level_slot fin (next_face hs) b).lower small)
    · have ct : t.card ≤ k+1 := ht.2
      obtain ⟨H,d,e⟩ := a.fresh t ⟨ht.1,st,by omega⟩
      refine ⟨fun x m => by rw [e m];exact d.norm x m,?_,d.pieces.congr e.symm,?_⟩
      · intro x m y v
        rw [e m,e v]
        exact d.short _ m _ v
      · intro x b
        rw [e b.2.2.1]
        exact d.color x (level_slot fin (next_face hs) b)
  refine ⟨a.hom,?_,?_,?_,fun _ ht st => a.next_law fin hs up old ht st,?_⟩
  · rintro x ⟨t,b⟩
    exact (pick t b.1 b.2.1).1 x b.2.2.1
  · haveI : Finite (level K (k+1)).faces := level_fin fin _
    let I := {i : (level K (k+1)).faces // s ⊆ i.val}
    apply pieces_cover (fun i : I => Sector s i.val.val) _
      (fun i => (pick _ i.val.property i.property).2.2.1)
    rintro x ⟨t,b⟩
    exact ⟨⟨⟨t,b.1⟩,b.2.1⟩,b.2.2.1⟩
  · intro t x b
    exact (pick _ b.1 b.2.1).2.2.2 x b
  · intro t x y b d
    exact (pick _ b.1 b.2.1).2.1 _ b.2.2.1 _ d.2.2.1

end WeakFold.Euclid
end

/-! ## Induction on the rank of a sector -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

/-- Start at the apex. Each subsequent layer uses one homogeneous
    filling on each new sector, followed by common angular compression. -/
theorem build_fan (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (hs : s ∈ K.faces) (up : Above K s N) (j : ℕ) :
    ∃ f, SectorStage K s (s.card+j) N f := by
  induction j with
  | zero =>
    have m : s ∈ (level K (s.card+0)).faces := ⟨hs,le_rfl⟩
    have thin : Thin (level K (s.card+0)) s := fun _ h _ => Nat.le_succ_of_le h.2
    obtain ⟨f,d,l⟩ := thin_step (level_fin fin _) m (bound _ hs) thin N (up.lower fin _)
    exact ⟨f,d,l⟩
  | succ j ih =>
    obtain ⟨f,old⟩ := ih
    have m : s ∈ (level K (s.card+j)).faces := ⟨hs,by omega⟩
    obtain ⟨g,a⟩ := join_fan fin bound m up old
    have panels := a.panels fin m up old
    have h := next_face m
    have u := up.lower fin (s.card+j+1)
    have localData := fan_local (level_fin fin _) h u panels
    obtain ⟨F,b,d⟩ := finish_fan (level_fin fin _) h (bound _ hs) u localData
    exact ⟨F,b,d⟩

theorem all_links (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (hs : s ∈ K.faces) : LinkStep K s := by
  intro N up
  obtain ⟨f,h⟩ := build_fan fin bound hs (N:=N) up n
  obtain ⟨d,law⟩ := h
  have e : level K (s.card+n) = K :=
    level_full (fun t ht => (bound t ht).trans (Nat.le_add_left _ _))
  rw [e] at d law
  exact ⟨f,d,law⟩

/-- Fill the normal fan while respecting every previously fixed upper map. -/
theorem fan_filling (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (hs : s ∈ K.faces) : FanFilling K s := by
  intro N up
  obtain ⟨f,d,e⟩ := all_links fin bound hs N up
  exact ⟨f,d.hom,d.norm,d.pieces,d.band,e,fun a b => d.short _ ⟨_,a⟩ _ ⟨_,b⟩⟩

/-- Choose compatible normal maps for every face, including maximal faces. -/
theorem normal_system (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n) :
    ∃ N, NormalSystem K N :=
  normal_recursion fin bound (fun _ hs _ => all_links fin bound hs)

end WeakFold.Euclid
end
