import WeakFold.Geometry.Carriers

/-!
# Normal sectors and changes of carrier
-/

/-! ## Projection -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

def tang (s : Finset (E n)) : E n →L[ℝ] E n :=
  (Dir s).subtypeL.comp (orthogonalProjection (Dir s))

def normal (s : Finset (E n)) : E n →L[ℝ] E n :=
  (Dir s)ᗮ.subtypeL.comp (orthogonalProjection (Dir s)ᗮ)

def Sector (s t : Finset (E n)) := {v | v ∈ (Dir s)ᗮ ∧ Wedge s t v}

lemma split_vec (s : Finset (E n)) (x : E n) : x = tang s x + normal s x :=
  DFunLike.congr_fun (id_eq_sum_orthogonalProjection_self_orthogonalComplement (Dir s)) x

lemma split_sq (s : Finset (E n)) (x : E n) :
    ‖x‖^2 = ‖tang s x‖^2 + ‖normal s x‖^2 :=
  norm_sq_eq_add_norm_sq_projection x (Dir s)

lemma tang_mem (s : Finset (E n)) (x : E n) : tang s x ∈ Dir s :=
  (orthogonalProjection (Dir s) x).property

lemma normal_mem (s : Finset (E n)) (x : E n) : normal s x ∈ (Dir s)ᗮ :=
  (orthogonalProjection (Dir s)ᗮ x).property

lemma normal_fix (h : x ∈ (Dir s)ᗮ) : normal s x = x :=
  orthogonalProjection_eq_self_iff.mpr h

lemma tang_fix (h : x ∈ Dir s) : tang s x = x :=
  orthogonalProjection_eq_self_iff.mpr h

lemma normal_kill (h : x ∈ Dir s) : normal s x = 0 := by
  have e := split_vec s x
  rw [tang_fix h] at e
  exact (add_left_cancel (e.symm.trans (add_zero x).symm))

lemma normal_nested (st : s ⊆ t) (x : E n) : normal t (normal s x) = normal t x :=
  congrArg Subtype.val (orthogonalProjection_orthogonalProjection_of_le
    (Submodule.orthogonal_le (dir_mono st)) x)

lemma normal_reverse (st : s ⊆ t) (x : E n) : normal s (normal t x) = normal t x :=
  normal_fix (Submodule.orthogonal_le (dir_mono st) (normal_mem t x))

lemma normal_mod (h : x-y ∈ Dir s) : normal s x = normal s y :=
  sub_eq_zero.mp ((map_sub (normal s) x y).symm.trans (normal_kill h))

lemma normal_sector : normal s x ∈ Sector s t ↔ Wedge s t x := by
  constructor
  · intro h
    have a := h.2.add_dir (tang_mem s x)
    rw [add_comm,← split_vec] at a
    exact a
  · intro h
    refine ⟨normal_mem s x,?_⟩
    have a := h.add_dir ((Dir s).neg_mem (tang_mem s x))
    rwa [show x + -tang s x = normal s x by
      calc
        _ = (tang s x + normal s x) + -tang s x := congrArg (· + -tang s x) (split_vec s x)
        _ = _ := by abel] at a

theorem project_sector (st : s ⊆ t) (hp : p ∈ body s) (u : Finset (E n)) :
    normal t '' Sector s u = Sector t u := by
  ext w
  constructor
  · rintro ⟨v,⟨_,a,ma,z,mz,r,hr,h⟩,rfl⟩
    exact normal_sector.mpr ⟨a,body_mono st ma,z,mz,r,hr,dir_mono st h⟩
  · rintro ⟨m,a,ma,z,mz,r,hr,h⟩
    refine ⟨normal s (r • (z-p)),normal_sector.mpr ((Wedge.of_body hp mz).smul hr),?_⟩
    rw [normal_nested st]
    have d := (Dir t).smul_mem r (body_sub ma (body_mono st hp))
    have eq : w - r • (z-p) = w - r • (z-a) - r • (a-p) := by
      rw [← sub_add_eq_sub_sub,← smul_add,sub_add_sub_cancel]
    exact ((normal_mod (s:=t) (eq.symm ▸ (Dir t).sub_mem h d)).symm.trans (normal_fix m))

/-- Any finite sequence of intermediate projections disappears, even when
    intermediate faces are incomparable, provided all are below the endpoint. -/
theorem project_chain (l : List (Finset (E n))) (h : ∀ a ∈ l, a ⊆ t) (v : E n) :
    normal t (l.foldl (fun z a => normal a z) v) = normal t v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun b m => h b (List.mem_cons_of_mem a m)),
      normal_nested (h a (List.mem_cons_self _ _))]

end WeakFold.Euclid
end

/-! ## Fan -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

/-- Minimal coface of a vector in the normal fan. Includes its apex. -/
def Slot (K : Complex n) (s t : Finset (E n)) (v : E n) : Prop :=
  t ∈ K.faces ∧ s ⊆ t ∧ v ∈ Sector s t ∧
    ∀ u ∈ K.faces, s ⊆ u → v ∈ Sector s u → t ⊆ u

def Fan (K : Complex n) (s : Finset (E n)) : Set (E n) :=
  {v | ∃ t, Slot K s t v}

lemma Slot.tangent (h : Slot K s t x) : x ∈ Dir t :=
  h.2.2.1.2.tangent h.2.1

lemma Slot.perp (h : Slot K s t x) : x ∈ (Dir s)ᗮ := h.2.2.1.1

lemma Slot.unique (h : Slot K s t x) (g : Slot K s u x) : t = u :=
  Finset.Subset.antisymm (h.2.2.2 _ g.1 g.2.1 g.2.2.1) (g.2.2.2 _ h.1 h.2.1 h.2.2.1)

lemma Slot.apex (h : Slot K s t x) : x = 0 ↔ s = t := by
  constructor
  · rintro rfl
    obtain ⟨a,m,_⟩ := h.2.2.1.2
    have nz : s ≠ ∅ := by
      rintro rfl
      simp [body] at m
    have v := Wedge.of_body m m
    rw [sub_self] at v
    exact Finset.Subset.antisymm h.2.1
      (h.2.2.2 _ (K.down_closed h.1 h.2.1 nz) (Finset.Subset.refl _) ⟨zero_mem _,v⟩)
  · rintro rfl
    exact (normal_fix h.perp).symm.trans (normal_kill h.tangent)

lemma sector_scale {r : ℝ} (hr : 0 ≤ r) (h : x ∈ Sector s t) : r • x ∈ Sector s t :=
  ⟨(Dir s)ᗮ.smul_mem r h.1,h.2.smul hr⟩

lemma sector_pos {r : ℝ} (hr : 0 < r) :
    r • x ∈ Sector s t ↔ x ∈ Sector s t := by
  refine ⟨fun h => ?_,sector_scale hr.le⟩
  simpa [inv_smul_smul₀ hr.ne'] using sector_scale (inv_pos.mpr hr).le h

lemma slot_pos {r : ℝ} (hr : 0 < r) :
    Slot K s t (r • x) ↔ Slot K s t x := by
  simp only [Slot,sector_pos hr]

theorem carrier_chart (fin : K.faces.Finite) (c : Carries K s p) :
    ∀ᶠ x in 𝓝 p, ∀ t, Carries K t x ↔ Slot K s t (normal s (x-p)) := by
  filter_upwards [star_chart fin c] with x h
  intro t
  simp only [Slot,normal_sector]
  constructor
  · rintro ⟨ht,m,a⟩
    exact ⟨ht,((h t ht).mp m).1,((h t ht).mp m).2,
      fun u hu su w => a u hu ((h u hu).mpr ⟨su,w⟩)⟩
  · rintro ⟨ht,st,w,a⟩
    exact ⟨ht,(h t ht).mpr ⟨st,w⟩,
      fun u hu m => a u hu ((h u hu).mp m).1 ((h u hu).mp m).2⟩

lemma ray_lim (p v : E n) :
    Tendsto (fun r : ℝ => p + r • v) (𝓝[>] 0) (𝓝 p) := by
  simpa [ContinuousWithinAt] using ((continuous_const.add (continuous_id.smul continuous_const) :
    Continuous (fun r : ℝ => p + r • v)).continuousWithinAt (s:=Ioi 0) (x:=0))

theorem slot_ray (fin : K.faces.Finite) (c : Carries K s p) (v : E n) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, Carries K t (p + r • v) ↔ Slot K s t (normal s v) := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [pos,(ray_lim p v).eventually (carrier_chart fin c)] with r hr eq
  intro t
  rw [eq,add_sub_cancel_left,map_smul,slot_pos hr]

theorem fan_iff (fin : K.faces.Finite) (c : Carries K s p) :
    x ∈ Fan K s ↔ ∃ t ∈ K.faces, s ⊆ t ∧ x ∈ Sector s t := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨t,ht,st,h⟩
    obtain ⟨r,m,b⟩ := (((tangent_test c ht st).mp h.2).and (slot_ray fin c x)).exists
    obtain ⟨u,hu⟩ := carries_exists (K:=K) (SimplicialComplex.mem_space_iff.mpr ⟨t,ht,m⟩)
    exact ⟨u,normal_fix h.1 ▸ (b u).mp hu⟩

/-- The entire stratification agrees locally. This is uniform in the upper
    face and works in the original ambient space without normalizing units. -/
theorem fan_change (fin : K.faces.Finite) (c : Carries K s p) (w : Slot K s t x) :
    ∀ᶠ y in 𝓝 x, ∀ u, Slot K s u (normal s y) ↔ Slot K t u (normal t y) := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,e,op⟩ := (pos.and ((slot_ray fin c x).and
    ((ray_lim p x).eventually (Eventually.eventually_nhds (carrier_chart fin c))))).exists
  have q := (e t).mpr (by rw [normal_fix w.perp]; exact w)
  have lim : Tendsto (fun y : E n => p + r • y) (𝓝 x) (𝓝 (p + r • x)) :=
    (continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun y : E n => p + r • y)).continuousAt
  filter_upwards [lim.eventually op,lim.eventually (carrier_chart fin q)] with y a b
  intro u
  have eq := (a u).symm.trans (b u)
  rwa [add_sub_cancel_left,add_sub_add_left_eq_sub,map_sub,map_smul,map_smul,map_smul,
    normal_kill w.tangent,smul_zero,sub_zero,slot_pos hr,slot_pos hr] at eq

end WeakFold.Euclid
end
