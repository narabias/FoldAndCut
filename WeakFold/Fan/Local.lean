import WeakFold.Collar.Face

/-!
# Homogeneous local representatives and shortness near the rim
-/

/-! ## Sector Base -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def Above (K : Complex n) (s : Finset (E n)) (N : FieldN n) :=
  ∀ t ∈ K.faces, s ⊂ t → Installed K N t

structure SectorStage (K : Complex n) (s : Finset (E n)) (k : ℕ)
    (N : FieldN n) (f : E n → E n) : Prop where
  data : NormalData (level K k) s f
  law : ∀ t ∈ (level K k).faces, s ⊂ t → Compatible (level K k) s t f (N t)

lemma Slot.lower (a : Slot K s t x) (b : t.card ≤ k) : Slot (level K k) s t x :=
  ⟨⟨a.1,b⟩,a.2.1,a.2.2.1,fun _ m => a.2.2.2 _ m.1⟩

lemma low_iff (fin : K.faces.Finite) (hs : s ∈ (level K k).faces) (a : Slot K s u x) :
    x ∈ Fan (level K k) s ↔ u.card ≤ k := by
  constructor
  · rintro ⟨v,h⟩
    rw [a.unique (level_slot fin hs h)]
    exact h.1.2
  · exact fun b => ⟨u,a.lower b⟩

lemma sector_mono (h : u ⊆ t) : Sector s u ⊆ Sector s t := by
  rintro x ⟨m,p,a,z,b,r,hr,e⟩
  exact ⟨m,p,a,z,body_mono h b,r,hr,e⟩

lemma sector_fan (fin : K.faces.Finite) (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) : Sector s t ⊆ Fan K s := by
  obtain ⟨p,c⟩ := face_center hs
  exact fun _ m => (fan_iff fin c).mpr ⟨t,ht,st,m⟩

lemma sector_convex (hs : s ∈ K.faces) (ht : t ∈ K.faces) (st : s ⊆ t) :
    Convex ℝ (Sector s t) := by
  obtain ⟨p,c⟩ := face_center hs
  intro x hx y hy a b ha hb eq
  refine ⟨(Dir s)ᗮ.add_mem ((Dir s)ᗮ.smul_mem _ hx.1) ((Dir s)ᗮ.smul_mem _ hy.1),
    (tangent_test c ht st).mpr ?_⟩
  filter_upwards [(tangent_test c ht st).mp hx.2,(tangent_test c ht st).mp hy.2]
    with r u v
  have h := (convex_convexHull ℝ (t : Set (E n))) u v ha hb eq
  rw [smul_add,smul_add b,add_add_add_comm,← add_smul,eq,one_smul,smul_comm a r,smul_comm b r,
    ← smul_add] at h
  exact h

lemma sector_segment_ne (ht : t ∈ K.faces) (st : s ⊆ t) (a : x ∈ Sector s t)
    (b : y ∈ Sector s t) (hx : x ≠ 0) (hy : y ≠ 0) {z} (m : z ∈ segment ℝ x y) :
    z ≠ 0 := by
  obtain ⟨L,d⟩ := sector_hemisphere ht st
  obtain ⟨u,v,hu,hv,e,rfl⟩ := m
  have pos : 0 < L (u • x + v • y) := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rcases hu.eq_or_lt with l|l
    · have h : v = 1 := by linarith
      rw [← l,h,zero_mul,zero_add,one_mul]
      exact d _ b hy
    · exact add_pos_of_pos_of_nonneg (mul_pos l (d _ a hx)) (mul_nonneg hv (d _ b hy).le)
  exact fun q => by rw [q,map_zero] at pos;exact lt_irrefl _ pos

def Trunc (s t : Finset (E n)) (p : E n) := normalAffine s p '' body t

lemma trunc_hull (s t : Finset (E n)) (p : E n) :
    Trunc s t p = convexHull ℝ (normalAffine s p '' (t : Set (E n))) :=
  (normalAffine s p).image_convexHull _

lemma trunc_sub (hp : p ∈ body s) : Trunc s t p ⊆ Sector s t := by
  rintro _ ⟨z,m,rfl⟩
  exact normal_sector.mpr (Wedge.of_body hp m)

lemma trunc_local (c : Carries K s p) (ht : t ∈ K.faces) (st : s ⊆ t) :
    ∀ᶠ x in 𝓝 (0:E n), x ∈ Sector s t → x ∈ Trunc s t p := by
  have lim : Tendsto (fun v => p + v) (𝓝 0) (𝓝 p) := by
    simpa using ((continuous_const.add continuous_id : Continuous (fun v => p + v)).tendsto 0)
  filter_upwards [lim.eventually (wedge_chart c ht st)] with v e
  intro m
  refine ⟨p+v,e.mpr (by rw [add_sub_cancel_left];exact m.2),?_⟩
  rw [normalAffine_apply,add_sub_cancel_left,normal_fix m.1]

lemma trunc_lower (hp : p ∈ body s) (ht : t ∈ K.faces) (su : s ⊆ u) (ut : u ⊆ t)
    (a : x ∈ Trunc s t p) (m : x ∈ Sector s u) : x ∈ Trunc s u p := by
  obtain ⟨z,b,rfl⟩ := a
  obtain ⟨T,F,bt,h⟩ := frame_exists ht
  have sub : (t : Set (E n)) ⊆ range F := fun y v => ⟨⟨y,bt v⟩,h _⟩
  have sm := (Finset.coe_subset.mpr ut).trans sub
  refine ⟨z,(bary_body F sm).mpr ⟨((bary_body F sub).mp b).1,?_⟩,rfl⟩
  intro i hi
  exact (wedge_coord F su sm hp (normal_sector.mp m) i (fun l => hi (su l))).2 hi

lemma homogeneous_zero (a : Homogeneous f) : f 0 = 0 := by
  simpa only [zero_smul] using a 0 0 le_rfl

end WeakFold.Euclid
end

/-! ## Fan Germs -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def fanRaw (t : Finset (E n)) (N : FieldN n) (f : E n → E n) (x : E n) :=
  f (tang t x) + N t (normal t x)

lemma fanRaw_hom (h : Homogeneous f) (d : Homogeneous (N t)) :
    Homogeneous (fanRaw t N f) := by
  intro x r hr
  rw [fanRaw,map_smul,map_smul,h _ _ hr,d _ _ hr,← smul_add,fanRaw]

lemma fanRaw_fixed (d : Homogeneous (N t)) (b : x ∈ Dir t) :
    fanRaw t N f x = f x := by
  rw [fanRaw,tang_fix b,normal_kill b,homogeneous_zero d,add_zero]

lemma fanRaw_inherit (fin : K.faces.Finite) (hs : s ∈ K.faces) (up : Above K s N)
    (a : Slot K s t x) (st : s ⊂ t) :
    ∀ᶠ y in 𝓝 x, ∀ u, Slot K s u y → NormalAt K s u y (fanRaw t N f) (N u) := by
  obtain ⟨p,c⟩ := face_center hs
  obtain ⟨d,b⟩ := up t a.1 st
  let M : FieldN n := fun v => if v = s then fanRaw t N f else N v
  have ms : M s = fanRaw t N f := if_pos rfl
  have mt : M t = N t := if_neg (Ne.symm (Finset.ssubset_iff_subset_ne.mp st).2)
  have prod : NormalAt K s t x (M s) (M t) := by
    rw [ms,mt]
    exact eventually_of_forall (fun v _ => by
      rw [fanRaw_fixed d.hom (tang_mem t v)];rfl)
  have comp : ∀ u ∈ K.faces, t ⊂ u → Compatible K t u (M t) (M u) := by
    intro u hu tu
    have eq : M u = N u := if_neg (fun (h : u = s) => st.2 (h ▸ tu.1))
    rw [mt,eq]
    exact b u hu tu
  filter_upwards [fan_upward fin hs a,inherit_normal fin c a prod comp] with v e h
  intro u w
  have eq : M u = N u := if_neg (fun (z : u = s) => st.2 (z ▸ e u w))
  rw [← ms,← eq]
  exact h u w

lemma fanRaw_agree (fin : K.faces.Finite) (hs : s ∈ (level K k).faces) (up : Above K s N)
    (old : SectorStage K s k N f) (a : Slot (level K k) s t x) (st : s ⊂ t) :
    ∀ᶠ y in 𝓝 x, ∀ u, Slot (level K k) s u y →
      GermEq (Fan K s) y (fanRaw t N f) (fanRaw u N f) := by
  have A := level_slot fin hs a
  have h := old.law t a.1 st _ a
  obtain ⟨p,c⟩ := face_center hs
  filter_upwards [fanRaw_inherit (f:=f) fin hs.1 up A st,h.eventually_nhds] with y b g
  intro u w
  have d := level_slot fin hs w
  have lim : Tendsto (tang u) (𝓝 y) (𝓝 y) := by
    simpa only [tang_fix w.tangent] using (tang u).continuous.tendsto y
  filter_upwards [b _ d,lim.eventually g,tang_chart (level_fin fin k) c w] with v prod eq slot
  intro m
  have perp : v ∈ (Dir s)ᗮ := by obtain ⟨_,l⟩ := m;exact l.perp
  have mx := eq (show tang u v ∈ Fan (level K k) s from ⟨u,slot perp⟩)
  rw [prod m,show fanRaw t N f (tang u v) = f (tang u v) from mx.symm]
  rfl

def FanLaw (K : Complex n) (s : Finset (E n)) (k : ℕ) (N : FieldN n)
    (f g : E n → E n) := ∀ x, x ≠ 0 → ∀ t, Slot (level K k) s t x →
      GermEq (Fan K s) x g (fanRaw t N f)

theorem fan_germs (fin : K.faces.Finite) (hs : s ∈ (level K k).faces) (up : Above K s N)
    (old : SectorStage K s k N f) : ∃ g, Homogeneous g ∧ FanLaw K s k N f g := by
  let B := Link (level K k) s
  have aux : ∀ x, ∃ u, x ∈ B → Slot (level K k) s u x := by
    intro x
    by_cases m : x ∈ B
    · obtain ⟨u,a⟩ := m.1
      exact ⟨u,fun _ => a⟩
    · exact ⟨s,fun a => False.elim (m a)⟩
  choose T d using aux
  let G := fun x => fanRaw (T x) N f
  have a : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ B → GermEq (Fan K s) y (G x) (G y) := by
    intro x m
    have l := d x m
    filter_upwards [fanRaw_agree fin hs up old l (l.strict m.2)] with y e using fun w => e _ (d _ w)
  obtain ⟨F,h⟩ := glue_germs (link_compact (level_fin fin _) hs) G a
  refine ⟨coneLift F,cone_hom F,?_⟩
  intro x nx t w
  have st := Finset.ssubset_iff_subset_ne.mpr ⟨w.2.1,mt w.apex.mpr nx⟩
  have b : unitDir x ∈ B := in_link ⟨t,w⟩ nx
  have eq : G (unitDir x) = fanRaw t N f := by
    dsimp only [G]
    rw [(d _ b).unique (unit_slot w nx)]
  have e := h _ b
  rw [eq] at e
  have hom := fanRaw_hom old.data.hom (up _ w.1.1 st).1.hom
  filter_upwards [(unit_cont nx).eventually e,isOpen_ne.mem_nhds nx] with v j ne
  intro m
  rw [coneLift,j (in_link m ne).1,← hom _ _ (norm_nonneg _),dir_mul]

lemma FanLaw.agree (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (up : Above K s N) (old : SectorStage K s k N f) (hg : Homogeneous g)
    (a : FanLaw K s k N f g) : EqOn g f (Fan (level K k) s) := by
  rintro v ⟨t,h⟩
  by_cases ne : v = 0
  · rw [ne,homogeneous_zero hg,old.data.origin]
  have st := Finset.ssubset_iff_subset_ne.mpr ⟨h.2.1,mt h.apex.mpr ne⟩
  exact ((a v ne _ h).self_of_nhds ⟨t,level_slot fin hs h⟩).trans
    (fanRaw_fixed (up _ h.1.1 st).1.hom h.tangent)

end WeakFold.Euclid
end

/-! ## Sector Patch -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def Painted (K : Complex n) (s : Finset (E n)) (A : Set (E n)) (g : E n → E n) :=
  ∀ x ∈ A, ‖g x‖ = ‖x‖ ∧ ∀ u, Slot K s u x → Band s u (g x)

theorem fan_patch (fin : K.faces.Finite) (hs : s ∈ (level K k).faces) (up : Above K s N)
    (old : SectorStage K s k N f) (law : FanLaw K s k N f g)
    (m : x ∈ Fan (level K k) s) (ne : x ≠ 0) :
    ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧ ShortOn (Fan K s ∩ U) g ∧
      PiecesOn (Fan K s ∩ U) g ∧ Painted K s (Fan K s ∩ U) g := by
  obtain ⟨t,w⟩ := m
  have st := Finset.ssubset_iff_subset_ne.mpr ⟨w.2.1,mt w.apex.mpr ne⟩
  have d := (up _ w.1.1 st).1
  have e := (law x ne _ w).and (collar_near fin hs.1 (level_slot fin hs w))
  obtain ⟨U,b,o,l⟩ := mem_nhds_iff.mp e
  let A := Fan K s ∩ U
  have c : A ⊆ Collar K s t := fun _ h => (b h.2).2 h.1
  have z : ∀ v ∈ A, g v = f (tang t v) + N t (normal t v) := fun _ h => (b h.2).1 h.1
  have a : ∀ v ∈ A, Slot (level K k) s t (tang t v) :=
    fun _ h => (c h).2.1.lower w.1.2
  have T : MapsTo (tang t) A (Fan (level K k) s) := fun _ h => ⟨t,a _ h⟩
  have Z : MapsTo (normal t) A (Fan K t) := fun _ h => collar_normal (c h)
  have q : ∀ v ∈ A, ∀ y ∈ A, dist (g v) (g y)^2 =
      dist (f (tang t v)) (f (tang t y))^2 +
      dist (N t (normal t v)) (N t (normal t y))^2 := by
    intro v h y j
    obtain ⟨u,r⟩ := Z h
    obtain ⟨u',r'⟩ := Z j
    rw [z _ h,z _ j]
    exact band_dist (old.data.band (a _ h)) (d.band r) (old.data.band (a _ j)) (d.band r')
  refine ⟨U,o,l,?_,?_,?_⟩
  · intro v h y j
    exact (sum_short (q _ h _ j) (split_dist t v y) (old.data.short _ (T h) _ (T j))
      (d.short _ (Z h) _ (Z j)) dist_nonneg dist_nonneg dist_nonneg).1
  · apply product_pieces old.data.pieces d.pieces T Z
    intro v h y j l r
    have eq := q _ h _ j
    rw [l,r] at eq
    exact sum_iso eq (split_dist t _ _) dist_nonneg dist_nonneg
  · intro v h
    have left := old.data.band (a _ h)
    rw [z _ h]
    constructor
    · obtain ⟨u,r⟩ := Z h
      have eq := left.norm (d.band r)
      rw [old.data.norm _ (T h),d.norm _ (Z h)] at eq
      exact sum_iso eq (split_sq t v) (norm_nonneg _) (norm_nonneg _)
    · intro u r
      have k := (c h).2.2 u r
      exact left.join (d.band k) w.2.1 k.2.1

def Rim (K : Complex n) (s t : Finset (E n)) (k : ℕ) :=
  Sector s t ∩ Link (level K k) s

lemma rim_compact (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) : IsCompact (Rim K s t k) := by
  obtain ⟨p,c⟩ := face_center hs.1
  exact (link_compact (level_fin fin k) hs).inter_left (sector_closed c ht st)

lemma pair_sector (fin : K.faces.Finite) (hs : s ∈ K.faces) (a : Slot K s t x)
    (b : Slot K s u y) (ord : t ⊆ u ∨ u ⊆ t) : segment ℝ x y ⊆ Fan K s := by
  rcases ord with h|h
  · exact ((sector_convex hs b.1 b.2.1).segment_subset
      (sector_mono h a.2.2.1) b.2.2.1).trans (sector_fan fin hs b.1 b.2.1)
  · exact ((sector_convex hs a.1 a.2.1).segment_subset
      a.2.2.1 (sector_mono h b.2.2.1)).trans (sector_fan fin hs a.1 a.2.1)

theorem rim_short (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) (up : Above K s N)
    (old : SectorStage K s k N f) (law : FanLaw K s k N f g) (hom : Homogeneous g) :
    ∃ U : Set (E n), IsOpen U ∧ Rim K s t k ⊆ U ∧ ShortOn (Sector s t ∩ U) g := by
  have eq := law.agree fin hs up old hom
  have local' : ∀ x ∈ Fan (level K k) s, x ≠ 0 → LocShort (Sector s t) g x := by
    intro v m ne
    obtain ⟨U,o,b,a,_⟩ := fan_patch fin hs up old law m ne
    have sub := sector_fan fin hs.1 ht st
    exact ⟨U,o,b,fun _ h _ j => a _ ⟨sub h.1,h.2⟩ _ ⟨sub j.1,j.2⟩⟩
  have nz : ∀ x ∈ Rim K s t k, x ≠ 0 := by
    intro v m h
    have w := m.2.2
    rw [h,norm_zero] at w
    exact zero_ne_one w
  apply thick_short_path (rim_compact fin hs ht st) (fun _ m => m.1) (sector_convex hs.1 ht st)
  · intro v a y b
    rw [eq a.2.1,eq b.2.1]
    exact old.data.short _ a.2.1 _ b.2.1
  · intro v a y b e z m
    rw [eq a.2.1,eq b.2.1] at e
    obtain ⟨u,h⟩ := a.2.1
    obtain ⟨w,d⟩ := b.2.1
    exact local' z (pair_sector (level_fin fin k) hs h d (old.data.nested h d e) m)
      (sector_segment_ne ht st a.1 b.1 (nz _ a) (nz _ b) m)
  · exact fun _ m => local' _ m.2.1 (nz _ m)

end WeakFold.Euclid
end
