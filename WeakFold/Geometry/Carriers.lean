import WeakFold.Assembly.Local
import WeakFold.Extension.Radial

/-!
# Minimal faces and simultaneous local charts
-/

/-! ## Carrier -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

/-- A point's smallest original face, not a face of an auxiliary subdivision. -/
def Carries (K : Complex n) (s : Finset (E n)) (p : E n) : Prop :=
  s ∈ K.faces ∧ p ∈ body s ∧ ∀ t ∈ K.faces, p ∈ body t → s ⊆ t

lemma body_mono (h : s ⊆ t) : body s ⊆ body t :=
  convexHull_mono (Finset.coe_subset.mpr h)

lemma body_closed (s : Finset (E n)) : IsClosed (body s) :=
  s.finite_toSet.isCompact_convexHull.isClosed

lemma carries_exists (hp : p ∈ K.space) : ∃ s, Carries K s p := by
  classical
  let P := fun s => s ∈ K.faces ∧ p ∈ body s
  have ex : ∃ k, ∃ s, P s ∧ s.card = k := by
    obtain ⟨s,h,m⟩ := SimplicialComplex.mem_space_iff.mp hp
    exact ⟨_,s,⟨h,m⟩,rfl⟩
  obtain ⟨s,⟨hs,m⟩,e⟩ := Nat.find_spec ex
  refine ⟨s,hs,m,?_⟩
  intro t ht b
  have w : p ∈ body (s ∩ t) := by
    unfold body
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨m,b⟩
  have nz : s ∩ t ≠ ∅ := by
    intro h
    rw [h] at w
    simp [body] at w
  have a := K.down_closed hs (Finset.inter_subset_left s t) nz
  have le : s.card ≤ (s ∩ t).card := e.le.trans
    (Nat.find_min' ex ⟨_,⟨a,w⟩,rfl⟩)
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left _ _) le
  exact (Finset.subset_of_eq eq.symm).trans (Finset.inter_subset_right _ _)

lemma Carries.skeleton (h : Carries K s p) (j : ℕ) :
    Skel K j p ↔ s.card ≤ j + 1 := by
  constructor
  · rintro ⟨t,ht,card,m⟩
    exact (Finset.card_le_card (h.2.2 t ht m)).trans card
  · exact fun a => ⟨s,h.1,a,h.2.1⟩

lemma Carries.upward (h : Carries K s p) (fin : K.faces.Finite) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ K.faces, q ∈ body t → s ⊆ t := by
  haveI : Finite K.faces := fin
  have aux : ∀ᶠ q in 𝓝 p, ∀ t : K.faces, q ∈ body t.val → s ⊆ t.val := by
    apply eventually_all.mpr
    intro t
    by_cases a : p ∈ body t.val
    · exact eventually_of_forall (fun _ _ => h.2.2 _ t.property a)
    · filter_upwards [(body_closed t.val).isOpen_compl.mem_nhds a] with q b
      exact fun c => False.elim (b c)
  filter_upwards [aux] with q hq
  exact fun t ht => hq ⟨t,ht⟩

lemma frame_exists (ht : t ∈ K.faces) :
    ∃ (T : Set (E n)) (b : AffineBasis T ℝ (E n)), (t : Set (E n)) ⊆ T ∧
      ∀ i, b i = i.val := by
  obtain ⟨T,sub,ind,tot⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep ht)
  refine ⟨T,⟨Subtype.val,ind,?_⟩,sub,fun _ => rfl⟩
  rwa [Subtype.range_coe]

variable {T : Set (E n)} (b : AffineBasis T ℝ (E n))

lemma bary_body (sub : (s : Set (E n)) ⊆ range b) :
    p ∈ body s ↔ (∀ i, 0 ≤ b.coord i p) ∧ ∀ i, b i ∉ s → b.coord i p = 0 := by
  classical
  constructor
  · intro h
    have e := convexHull_mono (𝕜:=ℝ) sub h
    rw [b.convexHull_eq_nonneg_coord] at e
    refine ⟨e,?_⟩
    intro i hi
    have v : (s : Set (E n)) ⊆ b.coord i ⁻¹' ({0} : Set ℝ) := by
      intro x hx
      obtain ⟨j,rfl⟩ := sub hx
      exact b.coord_apply_ne (fun a => hi (a.symm ▸ hx))
    exact convexHull_min v ((convex_singleton (0:ℝ)).affine_preimage _) h
  · rintro ⟨nonneg,out⟩
    haveI : Finite T := b.finite
    letI := Fintype.ofFinite T
    let W := Finset.univ.filter fun i => b i ∈ s
    have skip : ∀ i ∈ (Finset.univ : Finset T), i ∉ W → b.coord i p = 0 :=
      fun i _ h => out i (fun u => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩))
    have sum : ∑ i ∈ W, b.coord i p = 1 :=
      (Finset.sum_subset (Finset.subset_univ W) skip).trans (b.sum_coord_apply_eq_one p)
    have H := Finset.centerMass_mem_convexHull (s:=(s : Set (E n))) W
      (w:=fun i => b.coord i p) (fun i _ => nonneg i) (by rw [sum]; exact zero_lt_one)
      (z:=b) (fun _ h => (Finset.mem_filter.mp h).2)
    rw [W.centerMass_eq_of_sum_1 b sum,Finset.sum_subset (Finset.subset_univ W)
      (fun i hi h => by rw [skip i hi h,zero_smul]), b.linear_combination_coord_eq_self] at H
    exact H

lemma positive_carrier (h : Carries K s p) (sub : (s : Set (E n)) ⊆ range b)
    (i : T) (hi : b i ∈ s) : 0 < b.coord i p := by
  obtain ⟨a,c⟩ := (bary_body b sub).mp h.2.1
  by_contra! z
  have zero := le_antisymm z (a i)
  have e : p ∈ body (s.erase (b i)) := by
    apply (bary_body b ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans sub)).mpr
    refine ⟨a,?_⟩
    intro j hj
    by_cases ne : b j = b i
    · rw [b.ind.injective ne]
      exact zero
    · exact c j (fun m => hj (Finset.mem_erase.mpr ⟨ne,m⟩))
  have nz : s.erase (b i) ≠ ∅ := by
    intro hz
    rw [hz] at e
    simp [body] at e
  have m := h.2.2 _ (K.down_closed h.1 (Finset.erase_subset _ _) nz) e hi
  exact Finset.not_mem_erase _ _ m

def Dir (s : Finset (E n)) := vectorSpan ℝ (s : Set (E n))

lemma dir_mono (h : s ⊆ t) : Dir s ≤ Dir t :=
  vectorSpan_mono ℝ (Finset.coe_subset.mpr h)

lemma body_sub (hx : x ∈ body s) (hy : y ∈ body s) : x-y ∈ Dir s := by
  unfold Dir
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan (𝕜:=ℝ) (s : Set (E n)) hx)
    (convexHull_subset_affineSpan (𝕜:=ℝ) (s : Set (E n)) hy)

lemma bary_frozen (sub : (s : Set (E n)) ⊆ range b)
    (i : T) (hi : b i ∉ s) {v : E n} (hv : v ∈ Dir s) :
    (b.coord i).linear v = 0 := by
  have k : ∀ z ∈ (s : Set (E n)), b.coord i z = 0 := by
    intro z hz
    obtain ⟨j,rfl⟩ := sub hz
    exact b.coord_apply_ne (fun e => hi (e.symm ▸ hz))
  unfold Dir vectorSpan at hv
  refine Submodule.span_induction (p:=fun u => (b.coord i).linear u = 0) hv ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [AffineMap.linearMap_vsub,k _ hx,k _ hy]
    exact sub_self _
  · exact map_zero _
  · intro x y hx hy; rw [map_add,hx,hy,add_zero]
  · intro a x hx; rw [map_smul,hx,smul_zero]

/-- Tangent wedge in the ambient vector space. Intersect with the normal
    space to get the corresponding sector of the normal fan. -/
def Wedge (s t : Finset (E n)) (v : E n) :=
  ∃ a ∈ body s, ∃ z ∈ body t, ∃ r : ℝ, 0 ≤ r ∧ v - r • (z-a) ∈ Dir s

lemma Wedge.add_dir {v d : E n} (h : Wedge s t v) (hd : d ∈ Dir s) :
    Wedge s t (v+d) := by
  obtain ⟨a,ma,z,mz,r,hr,w⟩ := h
  exact ⟨a,ma,z,mz,r,hr,by rw [add_sub_right_comm];exact (Dir s).add_mem w hd⟩

lemma Wedge.smul {v : E n} (h : Wedge s t v) {k : ℝ} (hk : 0 ≤ k) :
    Wedge s t (k • v) := by
  obtain ⟨a,ma,z,mz,r,hr,w⟩ := h
  refine ⟨a,ma,z,mz,k*r,mul_nonneg hk hr,?_⟩
  rw [← smul_smul, ← smul_sub]
  exact (Dir s).smul_mem k w

lemma Wedge.tangent {v : E n} (h : Wedge s t v) (st : s ⊆ t) : v ∈ Dir t := by
  obtain ⟨a,ma,z,mz,r,_,w⟩ := h
  have m := (Dir t).smul_mem r (body_sub mz (body_mono st ma))
  exact (sub_add_cancel v _ ▸ (Dir t).add_mem (dir_mono st w) m)

lemma Wedge.of_body (hp : p ∈ body s) (hx : x ∈ body t) : Wedge s t (x-p) :=
  ⟨p,hp,x,hx,1,zero_le_one,by rw [one_smul, sub_self];exact zero_mem _⟩

end WeakFold.Euclid
end

/-! ## Star -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

lemma wedge_coord {T : Set (E n)} (b : AffineBasis T ℝ (E n))
    (st : s ⊆ t) (sub : (t : Set (E n)) ⊆ range b)
    (hp : p ∈ body s) (h : Wedge s t (x-p)) (i : T) (hi : b i ∉ s) :
    0 ≤ b.coord i x ∧ (b i ∉ t → b.coord i x = 0) := by
  obtain ⟨a,ha,z,hz,r,hr,dir⟩ := h
  have small := (Finset.coe_subset.mpr st).trans sub
  have ea := ((bary_body b small).mp ha).2 i hi
  have ep := ((bary_body b small).mp hp).2 i hi
  have e := bary_frozen b small i hi dir
  have step (u v : E n) : (b.coord i).linear (u-v) = b.coord i u - b.coord i v :=
    (b.coord i).linearMap_vsub _ _
  rw [map_sub,map_smul,step,step,ea,ep,sub_zero,sub_zero,sub_eq_zero,smul_eq_mul] at e
  obtain ⟨pos,out⟩ := (bary_body b sub).mp hz
  rw [e]
  exact ⟨mul_nonneg hr (pos i),fun h => by rw [out i h,mul_zero]⟩

lemma wedge_chart (c : Carries K s p) (ht : t ∈ K.faces) (st : s ⊆ t) :
    ∀ᶠ x in 𝓝 p, x ∈ body t ↔ Wedge s t (x-p) := by
  obtain ⟨T,b,bt,eb⟩ := frame_exists ht
  have sub : (t : Set (E n)) ⊆ range b := fun x hx => ⟨⟨x,bt hx⟩,eb _⟩
  haveI : Finite T := b.finite
  have pos : ∀ᶠ x in 𝓝 p, ∀ i, b i ∈ s → 0 < b.coord i x := by
    apply eventually_all.mpr
    intro i
    by_cases h : b i ∈ s
    · have hp := positive_carrier b c ((Finset.coe_subset.mpr st).trans sub) i h
      filter_upwards [((b.coord i).continuous_of_finiteDimensional.continuousAt
        (x:=p)).eventually (lt_mem_nhds hp)] with x hx
      exact fun _ => hx
    · exact eventually_of_forall (fun _ he => False.elim (h he))
  filter_upwards [pos] with x px
  refine ⟨Wedge.of_body c.2.1,fun h => (bary_body b sub).mpr ⟨?_,?_⟩⟩
  · intro i
    by_cases a : b i ∈ s
    · exact (px i a).le
    · exact (wedge_coord b st sub c.2.1 h i a).1
  · intro i hnt
    exact (wedge_coord b st sub c.2.1 h i (fun m => hnt (st m))).2 hnt

/-- One neighborhood works for all original faces, including nonincident ones. -/
theorem star_chart (fin : K.faces.Finite) (c : Carries K s p) :
    ∀ᶠ x in 𝓝 p, ∀ t ∈ K.faces, x ∈ body t ↔ s ⊆ t ∧ Wedge s t (x-p) := by
  haveI : Finite K.faces := fin
  have w : ∀ᶠ x in 𝓝 p, ∀ i : K.faces, s ⊆ i.val →
      (x ∈ body i.val ↔ Wedge s i.val (x-p)) := by
    apply eventually_all.mpr
    intro i
    by_cases h : s ⊆ i.val
    · filter_upwards [wedge_chart c i.property h] with _ e using fun _ => e
    · exact eventually_of_forall (fun _ a => False.elim (h a))
  filter_upwards [w,c.upward fin] with x wx up
  intro t ht
  exact ⟨fun h => ⟨up t ht h,Wedge.of_body c.2.1 h⟩,
    fun h => (wx ⟨t,ht⟩ h.1).mpr h.2⟩

lemma tangent_test {v : E n} (c : Carries K s p) (ht : t ∈ K.faces) (st : s ⊆ t) :
    Wedge s t v ↔ ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • v ∈ body t := by
  have lim : Tendsto (fun r : ℝ => p + r • v) (𝓝[>] 0) (𝓝 p) := by
    simpa [ContinuousWithinAt] using ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun r : ℝ => p + r • v)).continuousWithinAt (s:=Ioi 0) (x:=0))
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  constructor
  · intro h
    filter_upwards [pos,lim.eventually (wedge_chart c ht st)] with r hr wh
    apply wh.mpr
    rw [add_sub_cancel_left]
    exact h.smul hr.le
  · intro h
    obtain ⟨r,hr,m⟩ := (pos.and h).exists
    have w := Wedge.of_body c.2.1 m
    rw [add_sub_cancel_left] at w
    simpa [inv_smul_smul₀ hr.ne'] using w.smul (inv_pos.mpr hr).le

end WeakFold.Euclid
end
