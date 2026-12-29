import WeakFold.Fan.Truncation

/-!
# Filling a sector by homogeneous extension
-/

/-! ## Radial Block -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

variable {j : ℕ} {e : Fin j ↪ Fin n} {L : E n →ₗ[ℝ] E j}

lemma select_norm (a : Supported e x) : ‖selectBlock e x‖ = ‖x‖ := by
  have b : Supported e (0:E n) := fun _ _ => rfl
  have eq : selectBlock e (0:E n) = 0 := by ext;rfl
  simpa only [eq,dist_zero_right] using select_dist a b

lemma put_norm (e : Fin j ↪ Fin n) (v : E j) : ‖putBlock e v‖ = ‖v‖ := by
  have o : putBlock e 0 = 0 := by simpa only [zero_smul] using put_smul e v 0
  simpa only [o,dist_zero_right] using put_dist e v 0

structure ConeOutput (D A : Set (E n)) (e : Fin j ↪ Fin n)
    (g f : E n → E n) : Prop where
  hom : Homogeneous f
  norm : ∀ x ∈ D, ‖f x‖ = ‖x‖
  short : ShortOn D f
  pieces : PiecesOn D f
  agree : ∀ x, Rays A x → f x = g x
  supp : ∀ x, Supported e (f x)
  pos : Nonneg f
  zero : ∀ i ∈ range e, ∀ x ∈ D, f x i = 0 → ∃ r : ℝ, 0 < r ∧ r • x ∈ A ∧ g (r • x) i = 0

theorem radial_block (sub : A ⊆ D) (d : BlockData A e g) (iso : IsoOnD D L)
    (origin : 0 ∈ A) (norm : ∀ x ∈ A, ‖g x‖ = ‖x‖) (hom : Homogeneous g)
    (scale : ∀ x ∈ D, ∀ r : ℝ, 0 ≤ r → r • x ∈ D) :
    ∃ F, ConeOutput D A e g F := by
  obtain ⟨h,c,s,p,z,eq⟩ := block_input d (iso.restrict sub)
  have normL (x) (m : x ∈ D) : ‖L x‖ = ‖x‖ := by
    simpa only [map_zero,dist_zero_right] using iso x m 0 (sub origin)
  have o : 0 ∈ L '' A := ⟨0,origin,map_zero _⟩
  have l : ∀ v ∈ L '' A, ‖h v‖ = ‖v‖ := by
    rintro _ ⟨x,m,rfl⟩
    rw [eq x m,select_norm (d.supp x m),norm _ m,normL _ (sub m)]
  obtain ⟨P,poly,sh,pos,H,u,a,b⟩ := radial_extension c s p z o l
  let F := fun x => putBlock e (P (L x))
  have fh : Homogeneous F := by
    intro x r hr
    dsimp only [F]
    rw [map_smul,H _ _ hr,put_smul]
  refine ⟨F,fh,fun x m => (put_norm e _).trans ((u _).trans (normL _ m)),?_,
    pull_pieces iso poly e,?_,fun _ => put_support _ _,?_,?_⟩
  · intro x m y k
    dsimp only [F]
    rw [put_dist,← iso _ m _ k]
    exact sh _ _
  · rintro x ⟨r,hr,m⟩
    apply smul_right_injective (E n) hr.ne'
    change r • F x = r • g x
    rw [← fh _ _ hr.le,← hom _ _ hr.le]
    dsimp only [F]
    rw [a _ (mem_image_of_mem _ m),eq _ m,put_select (d.supp _ m)]
  · intro x i
    dsimp only [F]
    by_cases v : i ∈ range e
    · obtain ⟨j,rfl⟩ := v
      rw [put_inside]
      exact pos _ _
    · rw [put_support _ _ i v]
  · rintro _ ⟨i,rfl⟩ x m v
    dsimp only [F] at v
    rw [put_inside] at v
    obtain ⟨r,hr,⟨y,hy,j⟩,l⟩ := (b i _).mp v
    rw [← map_smul] at j
    have my : r • x ∈ A := iso.inj (sub hy) (scale _ m _ hr.le) j ▸ hy
    rw [← map_smul,eq _ my] at l
    exact ⟨r,hr,my,l⟩

lemma RimPad.input (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) (ct : t.card = k+1) (hp : p ∈ body s)
    (old : SectorStage K s k N f) (eq : EqOn g f (Fan (level K k) s))
    (a : RimPad K s t k p A g) (r : BlockRange s t e) : BlockData A e g := by
  have sub : A ⊆ Sector s t := a.inside.trans (trunc_sub hp)
  have access := sector_fan fin hs.1 ht st
  have low (i) (hi : i ∈ range e) (x) (m : x ∈ A) (z : g x i = 0) :
      x ∈ Fan (level K k) s := by
    obtain ⟨u,c⟩ := access (sub m)
    have inc := c.2.2.2 t ht st (sub m)
    by_cases ne : u = t
    · subst u
      exact False.elim ((((a.paint _ m).2 _ c i).2.mpr ((r i).mp hi)) z)
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,ne⟩)
    exact ⟨u,c.lower (by omega)⟩
  refine ⟨a.cells,a.short,?_,?_,?_⟩
  · intro x m i
    obtain ⟨u,c⟩ := access (sub m)
    exact ((a.paint _ m).2 u c i).1
  · intro x m
    obtain ⟨u,c⟩ := access (sub m)
    exact ((a.paint _ m).2 _ c).support r (c.2.2.2 t ht st (sub m))
  · intro i hi x hx y hy z w d
    have l := low i hi x hx z
    have q := low i hi y hy w
    rw [eq l,eq q] at d
    obtain ⟨u,b⟩ := l
    obtain ⟨v,c⟩ := q
    have cv : Convex ℝ (Trunc s t p) := by rw [trunc_hull];exact convex_convexHull _ _
    exact (subset_inter (cv.segment_subset (a.inside hx) (a.inside hy))
      (pair_sector (level_fin fin k) hs b c (old.data.nested b c d))).trans a.lower

end WeakFold.Euclid
end

/-! ## Sector Fill -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

structure SectorFill (K : Complex n) (s t : Finset (E n)) (k : ℕ)
    (N : FieldN n) (f h : E n → E n) : Prop where
  hom : Homogeneous h
  norm : ∀ x ∈ Sector s t, ‖h x‖ = ‖x‖
  short : ShortOn (Sector s t) h
  pieces : PiecesOn (Sector s t) h
  color : ∀ x, Slot K s t x → Band s t (h x)
  agree : EqOn h f (Sector s t ∩ Fan (level K k) s)
  boundary : ∀ x ∈ Sector s t, x ≠ 0 → ∀ u, Slot (level K k) s u x →
    GermEq (Sector s t) x h (fanRaw u N f)

lemma RimPad.origin (hp : p ∈ body s) (st : s ⊆ t) (hs : s ∈ (level K k).faces)
    (a : RimPad K s t k p A g) : (0:E n) ∈ A := by
  apply a.lower
  exact ⟨⟨p,body_mono st hp,by rw [normalAffine_apply,sub_self,map_zero]⟩,s,slot_zero hs⟩

/-- Fill one sector without changing the formulas near its old directions. -/
theorem sector_fill (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (hs : s ∈ (level K k).faces) (ht : t ∈ K.faces) (st : s ⊆ t) (ct : t.card = k+1)
    (up : Above K s N) (old : SectorStage K s k N f) :
    ∃ h, SectorFill K s t k N f h := by
  obtain ⟨p,c⟩ := face_center hs.1
  obtain ⟨g,hom,law⟩ := fan_germs fin hs up old
  obtain ⟨A,a⟩ := rim_pad fin hs ht st c up old law hom
  have prev := law.agree fin hs up old hom
  have l := Finset.card_le_card st
  have pos := Finset.card_pos.mpr (face_ne hs)
  obtain ⟨e,r⟩ := block_exists (s:=s) (k:=t.card-s.card) (bound t ht) (by omega)
  have inp := a.input fin hs ht st ct c.2.1 old prev r
  obtain ⟨L,h⟩ := subspace_coordinates (e:=e) _ (sector_rank hs.1 ht st)
  have iso : IsoOnD (Sector s t) L := fun x m y b => coordinate_iso h
    ((Submodule.span ℝ (Sector s t)).sub_mem (Submodule.subset_span m) (Submodule.subset_span b))
  have sub := a.inside.trans (trunc_sub c.2.1)
  obtain ⟨F,v⟩ := radial_block sub inp iso (a.origin c.2.1 st hs)
    (fun _ m => (a.paint _ m).1) hom (fun _ m _ hr => sector_scale hr m)
  refine ⟨F,v.hom,v.norm,v.short,v.pieces,?_,?_,?_⟩
  · intro x w i
    refine ⟨v.pos _ _,?_⟩
    rw [← r i]
    refine ⟨fun ne => by_contradiction (fun out => ne (v.supp x i out)),?_⟩
    intro m z
    obtain ⟨b,hb,d,q⟩ := v.zero i m _ w.2.2.1 z
    exact (((a.paint _ d).2 t ((slot_pos hb).mpr w) i).2.mpr ((r i).mp m)) q
  · rintro x ⟨m,b⟩
    by_cases nx : x = 0
    · rw [nx,homogeneous_zero v.hom,old.data.origin]
    exact (v.agree _ ((a.rays m b nx).self_of_nhds m)).trans (prev b)
  · intro x m ne u w
    filter_upwards [a.rays m ⟨u,w⟩ ne,law x ne u w] with y b d
    intro hy
    exact (v.agree _ (b hy)).trans (d (sector_fan fin hs.1 ht st hy))

end WeakFold.Euclid
end
