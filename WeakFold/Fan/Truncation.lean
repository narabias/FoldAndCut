import WeakFold.Fan.Local

/-!
# Truncated sectors and a polyhedral collar at positive radius
-/

/-! ## Truncated -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

lemma trunc_mono (h : u ⊆ t) : Trunc s u p ⊆ Trunc s t p := image_mono (body_mono h)

theorem lower_cells (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) (hp : p ∈ body s)
    (old : SectorStage K s k N f) (eq : EqOn g f (Fan (level K k) s)) :
    Cells (Trunc s t p ∩ Fan (level K k) s) g := by
  let J := {u : (level K k).faces // s ⊆ u.val ∧ u.val ⊆ t}
  haveI : Finite (level K k).faces := level_fin fin k
  let W : J → Set (E n) := fun i => Trunc s i.val.val p
  have sub (i : J) : W i ⊆ Fan (level K k) s :=
    (trunc_sub hp).trans (sector_fan (level_fin fin k) hs i.val.property i.property.1)
  apply cells_glue (A:=Trunc s t p ∩ Fan (level K k) s) W (fun i _ m => ⟨trunc_mono i.property.2 m,sub i m⟩)
  · rintro v ⟨m,u,a⟩
    have ut := (level_slot fin hs a).2.2.2 t ht st (trunc_sub hp m)
    exact ⟨⟨⟨u,a.1⟩,a.2.1,ut⟩,trunc_lower hp ht a.2.1 ut m a.2.2.1⟩
  · intro i
    have c := (short_cont old.data.short).mono (sub i)
    have d := old.data.pieces.restrict (sub i)
    apply transfer_cells _ (fun _ m => (eq (sub i m)).symm)
    dsimp only [W] at c d ⊢
    rw [trunc_hull] at c d ⊢
    exact pieces_cells (i.val.val.finite_toSet.image _) c d

lemma unit_in (a : x ∈ Sector s t) : unitDir x ∈ Sector s t :=
  sector_scale (by positivity) a

lemma hom_short_units (hom : Homogeneous g) (norm : ∀ x ∈ A, ‖g x‖ = ‖x‖)
    (sub : ∀ x ∈ A, x ≠ 0 → unitDir x ∈ B) (short : ShortOn B g) : ShortOn A g := by
  intro x hx y hy
  by_cases nx : x = 0
  · subst x
    rw [homogeneous_zero hom,dist_zero_left,norm _ hy]
  by_cases ny : y = 0
  · subst y
    rw [homogeneous_zero hom,dist_zero_right,dist_zero_right,norm _ hx]
  have u (v) (m : v ∈ A) (n : v ≠ 0) : ‖g (unitDir v)‖ = 1 := by
    rw [unitDir,hom _ _ (by positivity),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),norm v m,inv_mul_cancel (norm_ne_zero_iff.mpr n)]
  have e := cone_sq ‖x‖ ‖y‖ (u _ hx nx) (u _ hy ny)
  rw [← hom _ _ (norm_nonneg _),← hom _ _ (norm_nonneg _),dir_mul,dir_mul] at e
  have d := cone_sq ‖x‖ ‖y‖ (dir_unit nx) (dir_unit ny)
  rw [dir_mul,dir_mul] at d
  apply by_sq _ dist_nonneg
  rw [e,d]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left dist_nonneg (short _ (sub _ hx nx) _ (sub _ hy ny)) 2) (by positivity)) _

lemma unit_scale {r : ℝ} (hr : 0 < r) (x : E n) : unitDir (r • x) = unitDir x := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_inv_rev,mul_smul,
    inv_smul_smul₀ hr.ne',unitDir]

lemma unit_fixed (h : ‖x‖ = 1) : unitDir x = x := by simp [unitDir,h]

lemma scale_ne {r : ℝ} (hr : 0 < r) (h : x ≠ 0) : r • x ≠ 0 :=
  smul_ne_zero hr.ne' h

def scaledRim (K : Complex n) (s t : Finset (E n)) (k : ℕ) (r : ℝ) :=
  (fun x => r • x) '' Rim K s t k

lemma scaled_rim_info {r : ℝ} (hr : 0 < r) (m : x ∈ scaledRim K s t k r) :
    x ∈ Fan (level K k) s ∧ x ≠ 0 ∧ unitDir x ∈ Rim K s t k ∧ ‖x‖ = r := by
  obtain ⟨z,a,rfl⟩ := m
  obtain ⟨u,d⟩ := a.2.1
  have e : ‖r • z‖ = r := by rw [norm_smul,a.2.2,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  exact ⟨⟨u,(slot_pos hr).mpr d⟩,norm_ne_zero_iff.mp (by rw [e];exact hr.ne'),
    by rw [unit_scale hr,unit_fixed a.2.2];exact a,e⟩

lemma choose_scale (c : Carries K s p) (ht : t ∈ K.faces) (st : s ⊆ t) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ = r → ∀ᶠ y in 𝓝 x, y ∈ Sector s t → y ∈ Trunc s t p := by
  obtain ⟨δ,hd,b⟩ := Metric.mem_nhds_iff.mp (trunc_local c ht st)
  refine ⟨δ/2,by positivity,?_⟩
  intro x eq
  have m : x ∈ Metric.ball (0:E n) δ := by rw [Metric.mem_ball,dist_zero_right,eq];linarith
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds m) b

end WeakFold.Euclid
end

/-! ## Padding old directions -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

structure RimPad (K : Complex n) (s t : Finset (E n)) (k : ℕ)
    (p : E n) (A : Set (E n)) (g : E n → E n) : Prop where
  inside : A ⊆ Trunc s t p
  lower : Trunc s t p ∩ Fan (level K k) s ⊆ A
  cells : Cells A g
  short : ShortOn A g
  paint : Painted K s A g
  rim : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ scaledRim K s t k r,
    ∀ᶠ y in 𝓝 x, y ∈ Sector s t → y ∈ A

lemma rim_cover (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) (c : Carries K s p) (up : Above K s N)
    (old : SectorStage K s k N f) (law : FanLaw K s k N f g)
    {U : Set (E n)} (op : IsOpen U) (sub : Rim K s t k ⊆ U) :
    ∃ V : Set (E n), V ⊆ Trunc s t p ∧ Cells V g ∧ Painted K s V g ∧
      (∀ x ∈ V, unitDir x ∈ U) ∧ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ scaledRim K s t k r,
        ∀ᶠ y in 𝓝 x, y ∈ Sector s t → y ∈ V := by
  obtain ⟨r,hr,buf⟩ := choose_scale c ht st
  let C := {x ∈ Trunc s t p | unitDir x ∈ U ∧ ‖g x‖ = ‖x‖ ∧
    ∀ u, Slot K s u x → Band s u (g x)}
  have cp : IsCompact (scaledRim K s t k r) :=
    (rim_compact fin hs ht st).image (continuous_const.smul continuous_id)
  have loc : ∀ x ∈ scaledRim K s t k r, ∃ V : Set (E n), V ⊆ C ∧ Cells V g ∧
      ∀ᶠ y in 𝓝 x, y ∈ Sector s t → y ∈ V := by
    intro x m
    obtain ⟨l,nx,b,q⟩ := scaled_rim_info hr m
    obtain ⟨O,o,w,h,d,a⟩ := fan_patch fin hs up old law l nx
    have v := inter_mem (o.mem_nhds w) ((unit_cont nx).preimage_mem_nhds (op.mem_nhds (sub b)))
    obtain ⟨W,fw,inc,j⟩ := small_hull (t.finite_toSet.image (normalAffine s p)) v
    rw [← trunc_hull] at inc j
    have e : convexHull ℝ W ⊆ Fan K s ∩ O :=
      fun _ z => ⟨sector_fan fin hs.1 ht st (trunc_sub c.2.1 (inc z).1),(inc z).2.1⟩
    exact ⟨convexHull ℝ W,fun _ z => ⟨(inc z).1,(inc z).2.2,a _ (e z)⟩,
      pieces_cells fw ((short_cont h).mono e) (d.restrict e),
      ((buf x q).and j).mono fun _ u h => u.2 (u.1 h)⟩
  obtain ⟨V,b,d,e⟩ := finite_buffer cp loc
  exact ⟨V,fun _ m => (b m).1,d,fun _ m => (b m).2.2,fun _ m => (b m).2.1,r,hr,e⟩

/-- Protect the old rays at a common positive radius and include the truncated old fan. -/
theorem rim_pad (fin : K.faces.Finite) (hs : s ∈ (level K k).faces)
    (ht : t ∈ K.faces) (st : s ⊆ t) (c : Carries K s p) (up : Above K s N)
    (old : SectorStage K s k N f) (law : FanLaw K s k N f g) (hom : Homogeneous g) :
    ∃ A, RimPad K s t k p A g := by
  have eq := law.agree fin hs up old hom
  obtain ⟨U,o,m,sh⟩ := rim_short fin hs ht st up old law hom
  obtain ⟨V,b,d,a,u,r,hr,e⟩ := rim_cover fin hs ht st c up old law o m
  let B := Trunc s t p ∩ Fan (level K k) s
  have paint : Painted K s (V ∪ B) g := by
    rintro x (h|h)
    · exact a _ h
    · rw [eq h.2]
      refine ⟨old.data.norm _ h.2,?_⟩
      intro v w
      exact old.data.band (w.lower ((low_iff fin hs w).mp h.2))
  have inside : V ∪ B ⊆ Trunc s t p := union_subset b (inter_subset_left _ _)
  refine ⟨V ∪ B,inside,subset_union_right _ _,cells_union d (lower_cells fin hs ht st c.2.1 old eq),
    ?_,paint,r,hr,fun _ h => (e _ h).mono fun _ w l => Or.inl (w l)⟩
  apply hom_short_units hom (fun _ z => (paint _ z).1) _ sh
  intro x hx ne
  have j := unit_in (trunc_sub c.2.1 (inside hx))
  refine ⟨j,?_⟩
  rcases hx with l|l
  · exact u _ l
  · exact m ⟨j,in_link l.2 ne⟩

lemma RimPad.rays (a : RimPad K s t k p A g) (m : x ∈ Sector s t)
    (d : x ∈ Fan (level K k) s) (ne : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ Sector s t → Rays A y := by
  obtain ⟨r,hr,h⟩ := a.rim
  let b := r * ‖x‖⁻¹
  have pos : 0 < b := mul_pos hr (inv_pos.mpr (norm_pos_iff.mpr ne))
  have e : b • x ∈ scaledRim K s t k r :=
    ⟨unitDir x,⟨unit_in m,in_link d ne⟩,(mul_smul r ‖x‖⁻¹ x).symm⟩
  have lim := (continuous_const.smul continuous_id :
    Continuous (fun v : E n => b • v)).tendsto x
  filter_upwards [lim.eventually (h _ e)] with y l using fun w =>
    ⟨b,pos,l (sector_scale pos.le w)⟩

end WeakFold.Euclid
end
