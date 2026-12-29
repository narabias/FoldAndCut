import WeakFold.Assembly.Levels
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Link charts, compactness and rank
-/

/-! ## Link Chart -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {N : FieldN n}

/-- A homogeneous local solution on the cone over an open part of the link.
    The normal identities hold at every incident stratum in that part. -/
structure LinkPatch (K : Complex n) (s : Finset (E n)) (N : FieldN n)
    (U : Set (E n)) (g : E n → E n) : Prop where
  hom : Homogeneous g
  norm : ∀ x ∈ U ∩ Fan K s, ‖g x‖ = ‖x‖
  short : ShortOn (U ∩ Fan K s) g
  pieces : PiecesOn (U ∩ Fan K s) g
  band : ∀ {u x}, x ∈ U → Slot K s u x → Band s u (g x)
  nested : ∀ {u v x y}, x ∈ U → y ∈ U → Slot K s u x → Slot K s v y →
    dist (g x) (g y) = dist x y → u ⊆ v ∨ v ⊆ u
  germ : ∀ {u x}, x ∈ U → Slot K s u x → NormalAt K s u x g (N u)

/-- A genuine local construction in arbitrary dimension. The input
    consists solely of the previously selected upper maps. -/
theorem link_vertex_patch (fin : K.faces.Finite) (bound : ∀ t ∈ K.faces, t.card ≤ n)
    (hs : s ∈ K.faces) (up : ∀ t ∈ K.faces, s ⊂ t → Installed K N t)
    (a : Slot K s t x) (step : s.card + 1 = t.card) :
    ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧ ∃ g, LinkPatch K s N U g := by
  have lt : s.card < t.card := by omega
  have st := Finset.ssubset_iff_subset_ne.mpr ⟨a.2.1,fun e => lt.ne (congrArg Finset.card e)⟩
  have l := bound _ a.1
  have pos := Finset.card_pos.mpr (face_ne hs)
  let i : Fin n := ⟨s.card-1,by omega⟩
  have hi : i.val + 1 = s.card := by dsimp [i];omega
  obtain ⟨p,c⟩ := face_center hs
  obtain ⟨H,d⟩ := up _ a.1 st
  let g := bud i t (N t)
  let M : FieldN n := fun u => if u = s then g else N u
  have mt : ∀ u, s ⊂ u → M u = N u := by
    intro u su
    exact if_neg (Ne.symm (Finset.ssubset_iff_subset_ne.mp su).2)
  have ms : M s = g := if_pos rfl
  have prod : NormalAt K s t x (M s) (M t) := by
    rw [ms,mt t st]
    exact eventually_of_forall (fun v _ => bud_product i t H.origin v)
  have comp : ∀ u ∈ K.faces, t ⊂ u → Compatible K t u (M t) (M u) := by
    intro u hu tu
    rw [mt t st,mt u (show s ⊂ u from ⟨st.1.trans tu.1,fun us => st.2 (tu.1.trans us)⟩)]
    exact d u hu tu
  have near := (collar_near fin hs a).and ((fan_upward fin hs a).and
    (inherit_normal fin c a prod comp))
  obtain ⟨U,b,op,m⟩ := mem_nhds_iff.mp near
  have sub : U ∩ Fan K s ⊆ Collar K s t := fun _ h => (b h.1).1 h.2
  refine ⟨U,op,m,g,bud_hom i t H.hom,fun _ h => bud_norm step hi H (sub h),
    fun _ h _ k => (bud_metric hs step hi H (sub h) (sub k)).1,
    (bud_pieces hs step hi H).restrict sub,?_,?_,?_⟩
  · intro u y v w
    exact bud_band step hi H (sub ⟨v,u,w⟩) w
  · intro u v y z hy hz w l eq
    exact (bud_metric hs step hi H (sub ⟨hy,u,w⟩) (sub ⟨hz,v,l⟩)).2 eq _ _ w l
  · intro u y v w
    have tu := (b v).2.1 u w
    have su := Finset.ssubset_iff_subset_ne.mpr ⟨w.2.1,show s ≠ u from
      fun e => (lt_of_lt_of_le lt (Finset.card_le_card tu)).ne (congrArg Finset.card e)⟩
    have q := (b v).2.2 u w
    rwa [ms,mt _ su] at q

/-- Once the upper maps are fixed, specifying their homogeneous
    extension or just the unit-section solution is equivalent. -/
theorem link_step_iff : LinkStep K s ↔ SphereStep K s := by
  refine ⟨?_,lift_step⟩
  intro step N up
  obtain ⟨f,h,d⟩ := step N up
  have sub : Link K s ⊆ Fan K s := fun _ m => m.1
  refine ⟨f,⟨fun x m => (h.norm x m.1).trans m.2,fun x m y l => h.short _ m.1 _ l.1,
    h.pieces.restrict sub,fun a _ => h.band a,fun a b _ _ => h.nested a b⟩,?_⟩
  intro t ht st x a _
  filter_upwards [d t ht st x a] with y eq
  intro m
  rw [eq m.1,coneLift,← h.hom _ _ (norm_nonneg _),dir_mul]

end WeakFold.Euclid
end

/-! ## Link Compact -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

lemma sector_inter (c : Carries K s p) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (st : s ⊆ t) (su : s ⊆ u) :
    Sector s t ∩ Sector s u = Sector s (t ∩ u) := by
  have sub : s ⊆ t ∩ u := Finset.subset_inter st su
  have ne : t ∩ u ≠ ∅ := (face_ne c.1).mono sub |>.ne_empty
  have mem := K.down_closed ht (Finset.inter_subset_left t u) ne
  ext v
  constructor
  · rintro ⟨⟨m,a⟩,_,b⟩
    refine ⟨m,(tangent_test c mem sub).mpr ?_⟩
    filter_upwards [(tangent_test c ht st).mp a,(tangent_test c hu su).mp b] with r x y
    unfold body
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht hu ⟨x,y⟩
  · rintro ⟨m,a,z,b,v,r,hr,w⟩
    exact ⟨⟨m,a,z,b,body_mono (Finset.inter_subset_left _ _) v,r,hr,w⟩,
      ⟨m,a,z,b,body_mono (Finset.inter_subset_right _ _) v,r,hr,w⟩⟩

theorem projected_center (c : Carries K s p) (a : Carries K t x) (st : s ⊆ t) :
    Slot K s t (normal s (x-p)) := by
  have e : normal s (x-p) ∈ Sector s t := normal_sector.mpr (Wedge.of_body c.2.1 a.2.1)
  refine ⟨a.1,st,e,?_⟩
  intro u hu su w
  have m : normal s (x-p) ∈ Sector s (t ∩ u) := sector_inter c a.1 hu st su ▸
    (show normal s (x-p) ∈ Sector s t ∩ Sector s u from ⟨e,w⟩)
  obtain ⟨T,b,bt,eb⟩ := frame_exists a.1
  have sub : (t : Set (E n)) ⊆ range b := fun z hz => ⟨⟨z,bt hz⟩,eb _⟩
  intro z hz
  obtain ⟨i,rfl⟩ := sub hz
  by_contra out
  have ss : s ⊆ t ∩ u := Finset.subset_inter st su
  have bi : ((t ∩ u : Finset (E n)) : Set (E n)) ⊆ range b :=
    (Finset.coe_subset.mpr (Finset.inter_subset_left _ _)).trans sub
  have v := wedge_coord b ss bi c.2.1 (normal_sector.mp m) i (fun h => out (su h))
  exact (positive_carrier b a sub i hz).ne' (v.2 (fun h => out (Finset.mem_inter.mp h).2))

theorem link_incidence (hs : s ∈ K.faces) :
    (∃ v ∈ Link K s, Slot K s t v) ↔ t ∈ K.faces ∧ s ⊂ t := by
  constructor
  · rintro ⟨v,⟨_,a⟩,b⟩
    refine ⟨b.1,Finset.ssubset_iff_subset_ne.mpr ⟨b.2.1,?_⟩⟩
    intro eq
    rw [b.apex.mpr eq,norm_zero] at a
    exact zero_ne_one a
  · rintro ⟨ht,st⟩
    obtain ⟨p,c⟩ := face_center hs
    obtain ⟨q,d⟩ := face_center ht
    have w := projected_center c d st.1
    have nz := mt w.apex.mp (Finset.ssubset_iff_subset_ne.mp st).2
    exact ⟨_,in_link ⟨t,w⟩ nz,unit_slot w nz⟩

lemma sector_closed (c : Carries K s p) (ht : t ∈ K.faces) (st : s ⊆ t) :
    IsClosed (Sector s t) := by
  have e : Sector s t = (↑(Dir s)ᗮ : Set (E n)) ∩ {v | Wedge s t v} := rfl
  rw [e]
  apply IsClosed.inter (Dir s)ᗮ.closed_of_finiteDimensional
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,g⟩ := (pos.and ((ray_lim p x).eventually
    (wedge_chart c ht st).eventually_nhds)).exists
  have out : p + r • x ∉ body t := by
    intro h
    have a := g.self_of_nhds.mp h
    rw [add_sub_cancel_left] at a
    apply hx
    simpa [inv_smul_smul₀ hr.ne'] using a.smul (inv_pos.mpr hr).le
  have lim : Tendsto (fun y : E n => p + r • y) (𝓝 x) (𝓝 (p + r • x)) :=
    (continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun y : E n => p + r • y)).continuousAt
  filter_upwards [lim.eventually g,lim.eventually ((body_closed t).isOpen_compl.mem_nhds out)]
    with y b d
  intro w
  apply d
  apply b.mpr
  rw [add_sub_cancel_left]
  exact Wedge.smul w hr.le

theorem fan_closed (fin : K.faces.Finite) (hs : s ∈ K.faces) : IsClosed (Fan K s) := by
  obtain ⟨p,c⟩ := face_center hs
  haveI : Finite K.faces := fin
  let I := {t : K.faces // s ⊆ t.val}
  have eq : Fan K s = ⋃ t : I, Sector s t.val.val := by
    ext x
    rw [fan_iff fin c,mem_iUnion]
    exact ⟨fun ⟨t,h,b,m⟩ => ⟨⟨⟨t,h⟩,b⟩,m⟩,
      fun ⟨t,m⟩ => ⟨_,t.val.property,t.property,m⟩⟩
  rw [eq]
  exact isClosed_iUnion_of_finite (fun t => sector_closed c t.val.property t.property)

theorem link_compact (fin : K.faces.Finite) (hs : s ∈ K.faces) : IsCompact (Link K s) := by
  have e : Link K s = Fan K s ∩ Metric.sphere 0 1 := by
    ext x
    simp [Link,Metric.mem_sphere]
  rw [e]
  exact (isCompact_sphere _ _).inter_left (fan_closed fin hs)

end WeakFold.Euclid
end

/-! ## Dimension -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

open FiniteDimensional

lemma dir_rank (ht : t ∈ K.faces) : finrank ℝ (Dir t) + 1 = t.card := by
  letI : Nonempty t := (face_ne ht).to_subtype
  have e := (K.indep ht).finrank_vectorSpan_add_one
  have eq : range (fun y : t => y.val) = (t : Set (E n)) := Subtype.range_coe
  exact ((congrArg (fun A : Set (E n) => finrank ℝ (vectorSpan ℝ A) + 1) eq).symm.trans
    e).trans (Fintype.card_coe t)

lemma normal_span (hp : p ∈ body s) (m : x ∈ Dir t) :
    normal s x ∈ Submodule.span ℝ (Sector s t) := by
  have a (z : E n) (hz : z ∈ (t : Set (E n))) :
      normal s (z-p) ∈ Submodule.span ℝ (Sector s t) :=
    Submodule.subset_span (normal_sector.mpr (Wedge.of_body hp
      (subset_convexHull ℝ (t : Set (E n)) hz)))
  unfold Dir vectorSpan at m
  let S := Submodule.span ℝ (Sector s t)
  refine Submodule.span_induction (p:=fun v => normal s v ∈ S) m ?_ ?_ ?_ ?_
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    change normal s (u-v) ∈ S
    have e := S.sub_mem (a u hu) (a v hv)
    rwa [← map_sub,sub_sub_sub_cancel_right] at e
  · change normal s 0 ∈ S
    rw [map_zero];exact S.zero_mem
  · intro x y hx hy
    rw [map_add]
    exact S.add_mem hx hy
  · intro k x hx
    rw [map_smul]
    exact S.smul_mem k hx

theorem sector_span (hs : s ∈ K.faces) (st : s ⊆ t) :
    Submodule.span ℝ (Sector s t) = Dir t ⊓ (Dir s)ᗮ := by
  obtain ⟨p,c⟩ := face_center hs
  refine le_antisymm (Submodule.span_le.mpr (fun v m => ⟨m.2.tangent st,m.1⟩)) ?_
  intro v h
  have e := normal_span c.2.1 (show v ∈ Dir t from h.1)
  rwa [normal_fix (show v ∈ (Dir s)ᗮ from h.2)] at e

lemma dir_sum (hs : s ∈ K.faces) (st : s ⊆ t) :
    Dir s ⊔ Submodule.span ℝ (Sector s t) = Dir t := by
  obtain ⟨p,c⟩ := face_center hs
  refine le_antisymm (sup_le (dir_mono st) ?_) ?_
  · rw [sector_span hs st]
    exact inf_le_left
  · intro v m
    exact Submodule.mem_sup.mpr ⟨tang s v,tang_mem s _,normal s v,
      normal_span c.2.1 m,(split_vec _ _).symm⟩

theorem sector_rank (hs : s ∈ K.faces) (ht : t ∈ K.faces) (st : s ⊆ t) :
    finrank ℝ (Submodule.span ℝ (Sector s t)) = t.card - s.card := by
  have dis : Dir s ⊓ Submodule.span ℝ (Sector s t) = ⊥ := by
    rw [sector_span hs st]
    exact ((Dir s).orthogonal_disjoint.mono_right inf_le_right).eq_bot
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Dir s) (Submodule.span ℝ (Sector s t))
  rw [dir_sum hs st,dis,finrank_bot,add_zero] at e
  have a := dir_rank hs
  have b := dir_rank ht
  omega

/-- Normalizing the generators does not change the span. -/
theorem unit_sector_span (s t : Finset (E n)) :
    Submodule.span ℝ {v ∈ Sector s t | ‖v‖ = 1} = Submodule.span ℝ (Sector s t) := by
  apply le_antisymm (Submodule.span_mono (fun _ h => h.1))
  apply Submodule.span_le.mpr
  intro v m
  by_cases z : v = 0
  · rw [z];exact zero_mem _
  have h : unitDir v ∈ {w ∈ Sector s t | ‖w‖ = 1} :=
    ⟨sector_scale (by positivity) m,dir_unit z⟩
  have e := (Submodule.span ℝ {w ∈ Sector s t | ‖w‖ = 1}).smul_mem ‖v‖
    (Submodule.subset_span h)
  rwa [dir_mul] at e

theorem unit_sector_dimension (hs : s ∈ K.faces) (ht : t ∈ K.faces) (st : s ⊂ t) :
    finrank ℝ (Submodule.span ℝ {v ∈ Sector s t | ‖v‖ = 1}) =
      (t.card - s.card - 1) + 1 := by
  rw [unit_sector_span,sector_rank hs ht st.1]
  have := Finset.card_lt_card st
  omega

end WeakFold.Euclid
end
