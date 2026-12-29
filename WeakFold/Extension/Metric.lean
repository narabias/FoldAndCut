import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import WeakFold.Extension.Invariant

/-!
# Metric rigidity and the cone update
-/

/-! ## Metric -/

noncomputable section
namespace WeakFold.Euclid
open Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def mix (x y : E n) (t : ℝ) := (1-t) • x + t • y

lemma mix_apply (x y : E n) (t : ℝ) (i : Fin n) :
    mix x y t i = (1-t) * x i + t * y i := rfl

lemma d2 (x y : E n) : dist x y ^ 2 = ∑ i, (x i - y i)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

lemma variance (x y z : E n) (t : ℝ) :
    dist (mix x y t) z ^ 2 = (1-t) * dist x z ^ 2 + t * dist y z ^ 2 -
      t*(1-t)*dist x y ^ 2 := by
  simp only [d2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mix_apply]
  ring

lemma by_sq {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y := by
  nlinarith

lemma compare_mix {x y z u v w : E n} {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (tight : dist u v = dist x y)
    (hx : dist u w ≤ dist x z) (hy : dist v w ≤ dist y z) :
    dist (mix u v t) w ≤ dist (mix x y t) z := by
  apply by_sq _ dist_nonneg
  rw [variance, variance, tight]
  exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left dist_nonneg hx 2) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left dist_nonneg hy 2) ht.1)) _

lemma equal_mix {x y z u v w : E n} {t : ℝ}
    (tight : dist u v = dist x y) (hx : dist u w = dist x z)
    (hy : dist v w = dist y z) : dist (mix u v t) w = dist (mix x y t) z := by
  have h : dist (mix u v t) w ^ 2 = dist (mix x y t) z ^ 2 := by
    rw [variance, variance, tight, hx, hy]
  exact le_antisymm (by_sq h.le dist_nonneg) (by_sq h.ge dist_nonneg)

lemma rigid {x y : E n} {t : ℝ} {f : E n → E n}
    (ht : t ∈ Icc (0:ℝ) 1) (tight : dist (f x) (f y) = dist x y)
    (hx : dist (f x) (f (mix x y t)) ≤ dist x (mix x y t))
    (hy : dist (f y) (f (mix x y t)) ≤ dist y (mix x y t)) :
    f (mix x y t) = mix (f x) (f y) t := by
  have h := compare_mix ht tight hx hy
  rw [dist_self] at h
  exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

def Short (f : E n → E n) := ∀ x y, dist (f x) (f y) ≤ dist x y

theorem Short.cont {f : E n → E n} (h : Short f) : Continuous f := by
  have L : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (by
    intro x y
    simpa using h x y)
  exact L.continuous

def Pieces (f : E n → E n) : Prop :=
  ∃ (C : Type) (_ : Finite C) (c : E n → C), ∀ x y, c x = c y → dist (f x) (f y) = dist x y

abbrev OpenT := {t : ℝ // t ∈ Ioo (0 : ℝ) 1}
def Nonneg (f : E n → E n) := ∀ x i, 0 ≤ f x i
lemma mix_nonneg {x y : E n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin n) (hx : 0 ≤ x i) (hy : 0 ≤ y i) : 0 ≤ mix x y t i :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)

lemma mix_zero {x y : E n} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (i : Fin n) (hx : 0 ≤ x i) (hy : 0 ≤ y i) (h : mix x y t i = 0) :
    x i = 0 ∧ y i = 0 := by
  rw [mix_apply] at h
  constructor
  · by_contra hn
    exact (ne_of_gt (add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hx (Ne.symm hn))) (mul_nonneg ht.1.le hy))) h
  · by_contra hn
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hx)
      (mul_pos ht.1 (lt_of_le_of_ne hy (Ne.symm hn))))) h
end WeakFold.Euclid
end

/-! ## Cone -/

noncomputable section
namespace WeakFold.Euclid
open Set
variable {n : ℕ} {a b : E n} {f : E n → E n}

def Outside (a b : E n) (f : E n → E n) (x : E n) :=
  dist b (f x) ≤ dist a x

inductive Rep (a b : E n) (f : E n → E n) : E n → E n → Prop
  | old (x) (hx : Outside a b f x) : Rep a b f x (f x)
  | tip : Rep a b f a b
  | cone (y : E n) (t : OpenT) (hy : dist b (f y) = dist a y) :
      Rep a b f (mix a y t.val) (mix b (f y) t.val)

lemma against {z w x u : E n} (r : Rep a b f x u)
    (ha : dist b w ≤ dist a z)
    (ho : ∀ y, Outside a b f y → dist (f y) w ≤ dist y z) :
    dist u w ≤ dist x z := by
  cases r with
  | tip => exact ha
  | old x h => exact ho x h
  | cone y t h => exact compare_mix (Ioo_subset_Icc_self t.property) h ha (ho y h.le)

lemma compatible (hf : Short f) {x u z w : E n} (r : Rep a b f x u)
    (s : Rep a b f z w) : dist u w ≤ dist x z := by
  apply against r
  · rw [dist_comm, dist_comm a]
    apply against s
    · simp
    · intro y hy
      rw [dist_comm, dist_comm y]
      exact hy
  · intro y hy
    rw [dist_comm, dist_comm y]
    exact against s hy (fun p _ => hf p y)

lemma repPieces {h : E n → E n} (fp : Pieces f)
    (hr : ∀ x, Rep a b f x (h x)) : Pieces h := by
  classical
  obtain ⟨C, fc, c, iso⟩ := fp
  letI : Finite C := fc
  letI : Fintype C := Fintype.ofFinite C
  let Witness (x : E n) (k : Option (C ⊕ C)) : Prop :=
    match k with
    | none => x = a ∧ h x = b
    | some (.inl i) => c x = i ∧ h x = f x
    | some (.inr i) => ∃ y t, c y = i ∧ dist b (f y) = dist a y ∧
        x = mix a y t ∧ h x = mix b (f y) t
  have aux : ∀ x u, Rep a b f x u → h x = u → ∃ k, Witness x k := by
    intro x u r e
    cases r with
    | tip => exact ⟨none, rfl, e⟩
    | old x _ => exact ⟨some (.inl (c x)), rfl, e⟩
    | cone y t hy => exact ⟨some (.inr (c y)), y, t.val, rfl, hy, rfl, e⟩
  have H : ∀ x, ∃ k, Witness x k := fun x => aux x (h x) (hr x) rfl
  refine ⟨Option (C ⊕ C), inferInstance, fun x => Classical.choose (H x), ?_⟩
  intro x z eq
  have hx := Classical.choose_spec (H x)
  have hz := Classical.choose_spec (H z)
  change Classical.choose (H x) = Classical.choose (H z) at eq
  rw [eq] at hx
  generalize Classical.choose (H z) = k at hx hz
  rcases k with _ | (i | i)
  · rw [hx.1, hz.1]
    simp
  · rw [hx.2, hz.2]
    exact iso x z (hx.1.trans hz.1.symm)
  · obtain ⟨y,t,cy,ty,ex,ux⟩ := hx
    obtain ⟨v,s,cv,tv,ez,uz⟩ := hz
    rw [ux,uz,ex,ez]
    apply equal_mix ty
    · rw [dist_comm, dist_comm a]
      apply equal_mix tv (by simp)
      rw [dist_comm, dist_comm v]
      exact tv
    · rw [dist_comm, dist_comm y]
      exact equal_mix tv ty (iso v y (cv.trans cy.symm))

def Escape (a b : E n) (f : E n → E n) :=
  ∀ x, x ≠ a → ∃ r : ℝ, 1 ≤ r ∧ Outside a b f (mix a x r)

lemma hasRep (hf : Short f) (esc : Escape a b f) (x : E n) :
    ∃ u, Rep a b f x u := by
  by_cases ho : Outside a b f x
  · exact ⟨_, .old x ho⟩
  by_cases he : x = a
  · subst x; exact ⟨_, .tip⟩
  obtain ⟨r,hr,far⟩ := esc x he
  let F := fun t => dist b (f (mix a x t)) - dist a (mix a x t)
  have cm : Continuous (mix a x) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have cf : Continuous F :=
    (continuous_const.dist (hf.cont.comp cm)).sub (continuous_const.dist cm)
  have pos : 0 < F 1 := by
    simpa [F, mix, sub_pos, Outside] using (lt_of_not_ge ho)
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' hr cf.continuousOn
    (show (0:ℝ) ∈ Icc (F r) (F 1) from ⟨sub_nonpos.mpr far,pos.le⟩)
  have hs1 : 1 < s := lt_of_le_of_ne hs.1 (by
    intro h
    rw [← h] at eq
    exact pos.ne' eq)
  have ht : s⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨inv_pos.mpr (by linarith), by rw [← one_div, div_lt_iff (by linarith : 0 < s),one_mul]; exact hs1⟩
  have back : mix a (mix a x s) s⁻¹ = x := by
    apply PiLp.ext
    intro i
    simp only [mix_apply]
    have sn : s ≠ 0 := by linarith
    have hi := inv_mul_cancel sn
    linear_combination (x i - a i) * hi
  have R := Rep.cone (a:=a) (b:=b) (f:=f) (mix a x s) ⟨s⁻¹,ht⟩ (sub_eq_zero.mp eq)
  change Rep _ _ _ (mix a (mix a x s) s⁻¹) _ at R
  rw [back] at R
  exact ⟨_,R⟩

end WeakFold.Euclid
end
