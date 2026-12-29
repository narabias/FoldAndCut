import WeakFold.Statement

/-!
# Norm-preserving extension and homogeneous lifting
-/

noncomputable section
namespace WeakFold.Euclid
open Set Filter Topology
variable {n : ℕ}

lemma WholeIso.scale {q : E n → E n} (iso : WholeIso q) (h : q 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (x : E n) : q (t • x) = t • q x := by
  by_cases le : t ≤ 1
  · simpa [mix,h] using iso.line 0 x ⟨ht,le⟩
  · have gt : 1 < t := lt_of_not_ge le
    have pos : 0 < t := lt_trans zero_lt_one gt
    have l : t⁻¹ ≤ 1 := by rw [← one_div, div_le_iff pos,one_mul]; exact gt.le
    have e := iso.line 0 (t • x) ⟨(inv_pos.mpr pos).le,l⟩
    simp [mix,h,inv_smul_smul₀ pos.ne'] at e
    rw [e,smul_inv_smul₀ pos.ne']

lemma Short.radial {f : E n → E n} (S : Short f) (o : f 0 = 0) {x : E n}
    (h : ‖f x‖ = ‖x‖) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    f (r • x) = r • f x := by
  have e : dist (f 0) (f x) = dist (0:E n) x := by simp [o,h]
  simpa [mix,o] using rigid hr e (S _ _) (S _ _)

lemma small_sheet {f : E n → E n} (S : Short f) (o : f 0 = 0)
    {C : Type} [Fintype C] (L : C → E n → E n)
    (iso : ∀ i, WholeIso (L i)) (sel : ∀ x, ∃ i, f x = L i x) (x : E n) :
    ∃ i, L i 0 = 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, f (r • x) = r • L i x := by
  have H : ∀ᶠ z : E n in 𝓝 0, ∀ i, f z = L i z → L i 0 = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : L i 0 = 0
    · exact eventually_of_forall (fun _ _ => h)
    · have hn : f 0 ≠ L i 0 := by rw [o]; exact Ne.symm h
      have neq := (isClosed_eq S.cont (iso i).cont).isOpen_compl.mem_nhds hn
      exact Eventually.mono neq (fun _ z e => False.elim (z e))
  have lim : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using ((continuous_id.smul (continuous_const (y:=x)) :
      Continuous (fun r : ℝ => r • x)).continuousWithinAt (s:=Ioi 0) (x:=0))
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨s,hs,hz⟩ := (pos.and (lim.eventually H)).exists
  change (0:ℝ) < s at hs
  obtain ⟨i,hi⟩ := sel (s • x)
  have zero := hz i hi
  have norm : ‖f (s • x)‖ = ‖s • x‖ := by
    rw [hi]
    simpa [zero] using iso i (s • x) 0
  refine ⟨i,zero,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hs)] with r hr hrs
  change (0:ℝ) < r at hr
  have h := S.radial o norm (r:=r/s) ⟨(div_pos hr hs).le,
    (div_le_iff hs).mpr (by rw [one_mul]; exact le_of_lt hrs)⟩
  rw [hi,(iso i).scale zero hs.le,smul_smul,smul_smul,div_mul_cancel₀ _ hs.ne'] at h
  exact h

def AtZero (f h : E n → E n) := ∀ x, ∀ᶠ t : ℝ in 𝓝[>] 0,
  f (t • x) = t • h x

lemma lift_zero {f : E n → E n} (S : Short f) (o : f 0 = 0) (sh : Sheets f) :
    ∃ h : E n → E n, AtZero f h ∧ Short h ∧ Sheets h ∧ ∀ x, ‖h x‖ = ‖x‖ := by
  classical
  obtain ⟨C,fc,L,iso,sel⟩ := sh
  letI : Fintype C := fc
  have is : ∀ i, WholeIso (L i) := iso
  choose j zj lim using small_sheet S o L is sel
  let h : E n → E n := fun x => L (j x) x
  refine ⟨h,lim,?_,⟨C,fc,L,iso,fun x => ⟨j x,rfl⟩⟩,?_⟩
  · intro x y
    have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hx,hy⟩ := (pos.and ((lim x).and (lim y))).exists
    have d := S (r • x) (r • y)
    rw [hx,hy,dist_smul₀,dist_smul₀] at d
    exact (mul_le_mul_left (norm_pos_iff.mpr hr.ne')).mp d
  · intro x
    simpa [h,zj x] using iso (j x) x 0

def Homogeneous (h : E n → E n) := ∀ x, ∀ r : ℝ, 0 ≤ r → h (r • x) = r • h x

lemma homogeneous {h : E n → E n} (s : Short h) (is : ∀ x, ‖h x‖ = ‖x‖) :
    Homogeneous h := by
  have o : h 0 = 0 := norm_eq_zero.mp (by rw [is,norm_zero])
  intro x t ht
  by_cases le : t ≤ 1
  · exact s.radial o (is x) ⟨ht,le⟩
  · have gt : 1 < t := lt_of_not_ge le
    have pos : 0 < t := lt_trans zero_lt_one gt
    have l : t⁻¹ ≤ 1 := by rw [← one_div, div_le_iff pos,one_mul]; exact gt.le
    have e := s.radial o (is (t • x)) (r:=t⁻¹) ⟨(inv_pos.mpr pos).le,l⟩
    rw [inv_smul_smul₀ pos.ne'] at e
    rw [e,smul_inv_smul₀ pos.ne']

/-- The input is a bounded section of a fan, with its prescribed map.
    The conclusion recovers the entire fan by positive dilation. -/
def Rays (A : Set (E n)) (x : E n) := ∃ r : ℝ, 0 < r ∧ r • x ∈ A

theorem radial_extension {A : Set (E n)} {g : E n → E n}
    (cells : Cells A g) (short : ShortOn A g) (pos : PosOn A g)
    (cz : ClosedZeros A g) (o : (0:E n) ∈ A) (is : ∀ x ∈ A, ‖g x‖ = ‖x‖) :
    ∃ h : E n → E n, PolyFold h ∧ Short h ∧ Nonneg h ∧
      Homogeneous h ∧ (∀ x, ‖h x‖ = ‖x‖) ∧ (∀ x ∈ A, h x = g x) ∧
      ∀ i x, h x i = 0 ↔ Rays {p | p ∈ A ∧ g p i = 0} x := by
  obtain ⟨f,_,sf,sh,nn,eq,zf⟩ := euclidean_extension cells short pos cz
  have f0 : f 0 = 0 := norm_eq_zero.mp (by rw [eq 0 o,is 0 o,norm_zero])
  obtain ⟨h,lim,s,shh,norm⟩ := lift_zero sf f0 sh
  have hom := homogeneous s norm
  have gt : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have matchA : ∀ x ∈ A, h x = g x := by
    intro x hx
    have lt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨r,hr,hr1,e⟩ := (gt.and (lt.and (lim x))).exists
    have e' := sf.radial f0 (x:=x) (by rw [eq x hx,is x hx]) (r:=r) ⟨hr.le,hr1.le⟩
    rw [e,eq x hx] at e'
    exact smul_right_injective (E n) hr.ne' e'
  refine ⟨h,poly_of_sheets s.cont shh,s,?_,hom,norm,matchA,?_⟩
  · intro x i
    obtain ⟨r,hr,e⟩ := (gt.and (lim x)).exists
    have u := nn (r • x) i
    rw [e] at u
    change 0 ≤ r * h x i at u
    exact nonneg_of_mul_nonneg_right u hr
  · intro i x
    constructor
    · intro z
      obtain ⟨r,hr,e⟩ := (gt.and (lim x)).exists
      refine ⟨r,hr,(zf i (r • x)).mp ?_⟩
      rw [e]
      change r * h x i = 0
      rw [z,mul_zero]
    · rintro ⟨r,hr,ha,hz⟩
      have e := hom x r hr.le
      rw [matchA _ ha] at e
      rw [e] at hz
      exact (mul_eq_zero.mp (show r * h x i = 0 from hz)).resolve_left hr.ne'

end WeakFold.Euclid
end
