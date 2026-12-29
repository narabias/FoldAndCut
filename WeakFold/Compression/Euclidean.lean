import WeakFold.Statement

/-!
# Compression by scalar folds on compact sets
-/

noncomputable section
namespace WeakFold.Euclid
open Set Metric
variable {n : ℕ}

/-- At most a factor of 3/4 remains after one mirror fold of [0,R]. -/
def squash (R x : ℝ) := 3*R/4 - |x-3*R/4|

lemma squash_spec {R x : ℝ} (hx : 0 ≤ x) (h : x ≤ R) :
    0 ≤ squash R x ∧ squash R x ≤ 3*R/4 ∧
    (squash R x = 0 ↔ x = 0) ∧ (x ≤ 3*R/4 → squash R x = x) := by
  unfold squash
  rcases le_or_lt x (3*R/4) with le|lt
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    constructor
    · linarith
    constructor
    · linarith
    exact ⟨by constructor <;> intro <;> linarith, by intro; linarith⟩
  · rw [abs_of_pos (sub_pos.mpr lt)]
    exact ⟨by linarith, by linarith, by constructor <;> intro <;> linarith, by intro; linarith⟩

def squeeze (R : ℝ) (x : E n) : E n := fun i => squash R (x i)

lemma squeeze_short (R : ℝ) : Short (squeeze (n:=n) R) := by
  intro x y
  apply by_sq _ dist_nonneg
  rw [d2,d2]
  apply Finset.sum_le_sum
  intro i _
  change (squash R (x i) - squash R (y i))^2 ≤ _
  unfold squash
  rw [sub_sub_sub_cancel_left]
  have h := abs_abs_sub_abs_le_abs_sub (y i - 3*R/4) (x i - 3*R/4)
  rw [sub_sub_sub_cancel_right] at h
  have hh := pow_le_pow_left (abs_nonneg _) (h.trans (le_refl _)) 2
  rw [sq_abs,sq_abs,show (y i - x i)^2 = (x i - y i)^2 by ring] at hh
  exact hh

lemma squeeze_sheets (R : ℝ) : Sheets (squeeze (n:=n) R) := by
  classical
  let L : (Fin n → Bool) → E n → E n :=
    fun c x i => if c i then x i else 3*R/4 - (x i - 3*R/4)
  refine ⟨Fin n → Bool, inferInstance,L,?_,?_⟩
  · intro c x y
    have eq : dist (L c x) (L c y)^2 = dist x y^2 := by
      rw [d2,d2]
      apply Finset.sum_congr rfl
      intro i _
      simp only [L]
      split <;> ring
    exact le_antisymm (by_sq eq.le dist_nonneg) (by_sq eq.ge dist_nonneg)
  · intro x
    refine ⟨fun i => decide (x i ≤ 3*R/4), ?_⟩
    apply PiLp.ext
    intro i
    by_cases h : x i ≤ 3*R/4
    · simp [L,squeeze,squash,h,abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [L,squeeze,squash,h,abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]

lemma sheets_comp {f g : E n → E n} (sf : Sheets f) (sg : Sheets g) : Sheets (f ∘ g) := by
  obtain ⟨C,fc,L,hL,a⟩ := sf
  obtain ⟨D,fd,P,hP,b⟩ := sg
  letI : Fintype C := fc
  letI : Fintype D := fd
  refine ⟨C × D,inferInstance,fun j => L j.1 ∘ P j.2,?_,?_⟩
  · intro j x y
    simp only [Function.comp_apply,hL,hP]
  · intro x
    obtain ⟨i,hi⟩ := a (g x)
    obtain ⟨j,hj⟩ := b x
    exact ⟨(i,j),hi.trans (congrArg (L i) hj)⟩

def Box (R : ℝ) (x : E n) := ∀ i, 0 ≤ x i ∧ x i ≤ R
def SmallFold (n : ℕ) (R r : ℝ) (P : E n → E n) : Prop :=
  Sheets P ∧ Short P ∧ ∀ x, Box R x → Box r (P x) ∧
    ∀ i, (P x i = 0 ↔ x i = 0) ∧ (x i ≤ r → P x i = x i)

lemma repeat_fold (n : ℕ) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ P, SmallFold n R ((3/4 : ℝ)^k * R) P := by
  induction k with
  | zero =>
    simp only [pow_zero,one_mul]
    exact ⟨id,⟨Unit,inferInstance,fun _ => id,fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩,
      fun _ _ => le_rfl,fun _ hx => ⟨hx,fun _ => ⟨Iff.rfl,fun _ => rfl⟩⟩⟩
  | succ k ih =>
    obtain ⟨P,S,T,Q⟩ := ih
    let B := (3/4 : ℝ)^k * R
    have hb : 0 < B := by dsimp only [B]; positivity
    rw [show (3/4 : ℝ)^(k+1)*R = 3*B/4 by dsimp only [B]; rw [pow_succ]; ring]
    refine ⟨squeeze B ∘ P,sheets_comp (squeeze_sheets B) S,
      fun x y => (squeeze_short B _ _).trans (T x y),?_⟩
    intro x hx
    obtain ⟨box,fix⟩ := Q x hx
    have u := fun i => squash_spec (box i).1 (box i).2
    refine ⟨fun i => ⟨(u i).1,(u i).2.1⟩,fun i =>
      ⟨(u i).2.2.1.trans (fix i).1,?_⟩⟩
    intro hi
    have e : P x i = x i := (fix i).2 (show x i ≤ B by linarith)
    exact ((u i).2.2.2 (e.symm ▸ hi)).trans e

lemma box_diameter {r : ℝ} {x y : E n} (hx : Box r x) (hy : Box r y) :
    dist x y ^ 2 ≤ (n : ℝ) * r ^ 2 := by
  rw [d2]
  have H : (∑ i, (x i - y i)^2) ≤ ∑ _ : Fin n, r^2 := by
    apply Finset.sum_le_sum
    intro i _
    have a : |x i - y i| ≤ r := abs_le.mpr
      ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
    simpa only [sq_abs] using pow_le_pow_left (abs_nonneg _) a 2
  simpa using H

theorem compact_compress {A : Set (E n)} {f : E n → E n}
    (ha : IsCompact A) {R : ℝ} (hR : 0 < R) (bound : ∀ x ∈ A, Box R (f x))
    (Q : E n → E n → Prop)
    (near : ∀ p ∈ A, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ A, x ∈ U → ∀ y ∈ A, y ∈ U →
        dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → Q x y)) :
    ∃ (r : ℝ) (P : E n → E n), 0 < r ∧ SmallFold n R r P ∧
      PolyFold P ∧ ShortOn A (P ∘ f) ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (P (f x)) (P (f y)) = dist x y → Q x y := by
  classical
  choose U op mem loc using fun p : A => near p.val p.property
  obtain ⟨δ,hδ,cover⟩ := lebesgue_number_lemma_of_metric ha op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  let B := (n:ℝ)+1
  have hb : 0 < B := by dsimp only [B]; positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / B / R by positivity)
    (show (3/4:ℝ) < 1 by norm_num)
  let r := (3/4:ℝ)^k * R
  have rp : 0 < r := by dsimp only [r]; positivity
  have D : r * B < δ := (lt_div_iff hb).mp ((lt_div_iff hR).mp hk)
  have gap : (n:ℝ) * r^2 < δ^2 := by
    have h : (n:ℝ) ≤ B^2 := by dsimp only [B]; nlinarith
    calc
      _ ≤ B^2 * r^2 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
      _ = (r*B)^2 := by ring
      _ < _ := by nlinarith [mul_pos rp hb]
  obtain ⟨P,hP⟩ := repeat_fold n hR k
  have H : ∀ x ∈ A, ∀ y ∈ A, dist (P (f x)) (P (f y)) ≤ dist x y ∧
      (dist (P (f x)) (P (f y)) = dist x y → Q x y) := by
    intro x hx y hy
    by_cases h : dist x y < δ
    · obtain ⟨i,u⟩ := cover x hx
      obtain ⟨s,e⟩ := loc i x hx (u (mem_ball_self hδ)) y hy
        (u (mem_ball.mpr (by rw [dist_comm]; exact h)))
      have red := hP.2.1 (f x) (f y)
      exact ⟨red.trans s,fun eq => e (le_antisymm s (eq ▸ red))⟩
    · have small := (box_diameter (hP.2.2 _ (bound x hx)).1
        (hP.2.2 _ (bound y hy)).1).trans_lt gap
      have lt : dist (P (f x)) (P (f y)) < δ := by nlinarith
      have e := lt.trans_le (le_of_not_gt h)
      exact ⟨e.le,fun eq => False.elim (e.ne eq)⟩
  exact ⟨r,P,rp,hP,poly_of_sheets hP.2.1.cont hP.1,fun x hx y hy => (H x hx y hy).1,
    fun x hx y hy => (H x hx y hy).2⟩

end WeakFold.Euclid
end
