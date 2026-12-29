import WeakFold.Geometry.Generators

/-!
# Angular compression by plane reflections
-/

/-! ## Mirror -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {i j : Fin n} {r : ℝ}

def tilt (i j : Fin n) (r : ℝ) (x : E n) := x j - r * x i

def jump (i j : Fin n) (r : ℝ) (x : E n) := 2 * tilt i j r x / (1+r^2)

def shiftPair (i j : Fin n) (r : ℝ) (x : E n) (a : ℝ) : E n :=
  fun k => if k = i then x i + r*a else if k = j then x j - a else x k

def mirror (i j : Fin n) (r : ℝ) (x : E n) := shiftPair i j r x (jump i j r x)

def flap (i j : Fin n) (r : ℝ) (x : E n) :=
  if 0 < tilt i j r x then mirror i j r x else x

lemma jump_mul (i j : Fin n) (r : ℝ) (x : E n) :
    jump i j r x * (1+r^2) = 2 * tilt i j r x := div_mul_cancel₀ _ (by positivity)

lemma shift_zero (i j : Fin n) (r : ℝ) (x : E n) : shiftPair i j r x 0 = x := by
  ext k
  by_cases a : k = i
  · subst k; simp [shiftPair]
  by_cases b : k = j
  · subst k; simp [shiftPair,a]
  · simp [shiftPair,a,b]

lemma shift_sq (ne : i ≠ j) (r a b : ℝ) (x y : E n) :
    dist (shiftPair i j r x a) (shiftPair i j r y b)^2 =
      dist x y^2 + (a-b)*((a-b)*(1+r^2)-2*(tilt i j r x - tilt i j r y)) := by
  let A := (x i + r*a - (y i + r*b))^2 - (x i-y i)^2
  let B := (x j - a - (y j - b))^2 - (x j-y j)^2
  have e : dist (shiftPair i j r x a) (shiftPair i j r y b)^2 =
      dist x y^2 + A + B := by
    rw [d2,d2]
    have l : A = ∑ k : Fin n, if k = i then A else 0 := by simp
    have m : B = ∑ k : Fin n, if k = j then B else 0 := by simp
    rw [l,m,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases u : k = i
    · subst k
      simp [shiftPair,A,ne]
    by_cases v : k = j
    · subst k
      simp [shiftPair,B,ne.symm]
    · simp [shiftPair,u,v]
  rw [e]
  dsimp only [A,B,tilt]
  ring

lemma mirror_iso (ne : i ≠ j) (r : ℝ) : WholeIso (mirror i j r) := by
  intro x y
  have h := shift_sq ne r (jump i j r x) (jump i j r y) x y
  rw [sub_mul _ _ (1+r^2),jump_mul,jump_mul,← mul_sub,sub_self,mul_zero,add_zero] at h
  exact le_antisymm (by_sq h.le dist_nonneg) (by_sq h.ge dist_nonneg)

lemma mirror_cross (ne : i ≠ j) (a : 0 < tilt i j r x) (b : ¬ 0 < tilt i j r y) :
    dist (mirror i j r x) y ≤ dist x y := by
  have h := shift_sq ne r (jump i j r x) 0 x y
  rw [shift_zero,sub_zero,jump_mul] at h
  have jp : 0 ≤ jump i j r x := div_nonneg (by positivity) (by positivity)
  apply by_sq _ dist_nonneg
  rw [mirror,h]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos jp (by linarith))

lemma flap_short (ne : i ≠ j) (r : ℝ) : Short (flap i j r) := by
  intro x y
  unfold flap
  split
  · rename_i a
    split
    · exact (mirror_iso ne r x y).le
    · rename_i b
      exact mirror_cross ne a b
  · rename_i a
    split
    · rename_i b
      rw [dist_comm,dist_comm x y]
      exact mirror_cross ne b a
    · exact le_rfl

lemma flap_sheets (ne : i ≠ j) (r : ℝ) : Sheets (flap i j r) := by
  let L : Bool → E n → E n := fun b => if b then mirror i j r else id
  refine ⟨Bool,inferInstance,L,?_,?_⟩
  · intro b x y
    cases b
    · rfl
    · exact mirror_iso ne r x y
  · intro x
    unfold flap
    split
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩

lemma flap_norm (ne : i ≠ j) (r : ℝ) (x : E n) : ‖flap i j r x‖ = ‖x‖ := by
  have o : mirror i j r 0 = 0 := by
    rw [mirror,show jump i j r 0 = 0 by simp [jump,tilt],shift_zero]
  unfold flap
  split
  · simpa only [o,dist_zero_right] using mirror_iso ne r x 0
  · rfl

end WeakFold.Euclid
end

/-! ## Angle -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {i j : Fin n} {r : ℝ} {P : E n → E n}

def Front (i : Fin n) (x : E n) := 0 < x i ∧ ∀ j, 0 ≤ x j

def Narrow (i : Fin n) (r : ℝ) (x : E n) :=
  ∀ j, j ≠ i → x j ≤ r * x i

lemma flap_other (k : Fin n) (ki : k ≠ i) (kj : k ≠ j) (r : ℝ) (x : E n) :
    flap i j r x k = x k := by
  unfold flap
  split
  · simp [mirror,shiftPair,ki,kj]
  · rfl

lemma flap_pair (ne : i ≠ j) (hr : 0 < r) (a : Front i x)
    (b : r = 1 ∨ x j ≤ 2*r*x i) :
    x i ≤ flap i j r x i ∧ 0 ≤ flap i j r x j ∧ flap i j r x j ≤ x j ∧
    flap i j r x j ≤ r * flap i j r x i ∧
    (flap i j r x j = 0 ↔ x j = 0) ∧ (x j ≤ r*x i → flap i j r x j = x j) := by
  unfold flap
  split
  · rename_i lt
    have mul := jump_mul i j r x
    have m : 0 < jump i j r x := div_pos (by positivity) (by positivity)
    unfold tilt at lt mul
    have inc := mul_pos hr a.1
    have pos : 0 < x j - jump i j r x := by
      rcases b with e|b
      · subst r
        linarith [a.1]
      · have q := mul_pos m (sq_pos_of_pos hr)
        nlinarith
    simp only [mirror,shiftPair,if_true,if_neg ne.symm]
    exact ⟨le_add_of_nonneg_right (mul_pos hr m).le,pos.le,sub_le_self _ m.le,
      by nlinarith,by constructor <;> intro <;> linarith,fun le => False.elim (by linarith)⟩
  · rename_i h
    unfold tilt at h
    exact ⟨le_rfl,a.2 _,le_rfl,by linarith,Iff.rfl,fun _ => rfl⟩

structure RadialFold (P : E n → E n) : Prop where
  sh : Sheets P
  short : Short P
  norm : ∀ x, ‖P x‖ = ‖x‖

lemma RadialFold.comp {Q : E n → E n} (a : RadialFold P) (b : RadialFold Q) :
    RadialFold (P ∘ Q) :=
  ⟨sheets_comp a.sh b.sh,fun x y => (a.short _ _).trans (b.short x y),
    fun x => (a.norm _).trans (b.norm x)⟩

def Sweep (i : Fin n) (r : ℝ) (J : Finset (Fin n)) (P : E n → E n) :=
  RadialFold P ∧ ∀ x, Front i x → (r = 1 ∨ Narrow i (2*r) x) →
    x i ≤ P x i ∧ ∀ k, k ≠ i → 0 ≤ P x k ∧ P x k ≤ x k ∧
      (k ∈ J → P x k ≤ r * P x i) ∧
      (P x k = 0 ↔ x k = 0) ∧ (x k ≤ r*x i → P x k = x k)

theorem sweep_exists (i : Fin n) (hr : 0 < r) (J : Finset (Fin n)) (out : i ∉ J) :
    ∃ P, Sweep i r J P := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨id,⟨⟨Unit,inferInstance,fun _ => id,fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩,
      fun _ _ => le_rfl,fun _ => rfl⟩,?_⟩
    exact fun x a _ => ⟨le_rfl,fun k _ =>
      ⟨a.2 k,le_rfl,fun m => False.elim (Finset.not_mem_empty _ m),Iff.rfl,fun _ => rfl⟩⟩
  | @insert j J _ ih =>
    rw [Finset.mem_insert,not_or] at out
    obtain ⟨Q,d,H⟩ := ih out.2
    have fl : RadialFold (flap i j r) :=
      ⟨flap_sheets out.1 r,flap_short out.1 r,flap_norm out.1 r⟩
    refine ⟨flap i j r ∘ Q,fl.comp d,?_⟩
    intro x a b
    obtain ⟨h,g⟩ := H x a b
    have front : Front i (Q x) := by
      refine ⟨a.1.trans_le h,?_⟩
      intro k
      by_cases eq : k = i
      · subst k;exact (a.1.trans_le h).le
      · exact (g k eq).1
    have e : r = 1 ∨ Q x j ≤ 2*r*Q x i := b.imp_right (fun l =>
      (g j (Ne.symm out.1)).2.1.trans ((l j (Ne.symm out.1)).trans
        (mul_le_mul_of_nonneg_left h (by positivity))))
    obtain ⟨inc,pos,le,cap,zero,fix⟩ := flap_pair out.1 hr front e
    refine ⟨h.trans inc,?_⟩
    intro k ki
    obtain ⟨p,q,c,z,f⟩ := g k ki
    simp only [Function.comp_apply]
    by_cases kj : k = j
    · subst k
      exact ⟨pos,le.trans q,fun _ => cap,zero.trans z,fun v =>
        (fix (q.trans (v.trans (mul_le_mul_of_nonneg_left h hr.le)))).trans (f v)⟩
    · rw [flap_other k ki kj]
      exact ⟨p,q,fun l => (c ((Finset.mem_insert.mp l).resolve_left kj)).trans
        (mul_le_mul_of_nonneg_left inc hr.le),z,f⟩

end WeakFold.Euclid
end

/-! ## Angular -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {i : Fin n} {r : ℝ} {P : E n → E n}

structure Angular (i : Fin n) (r : ℝ) (P : E n → E n) : Prop where
  toRadialFold : RadialFold P
  head : ∀ x, Front i x → x i ≤ P x i
  front : ∀ x, Front i x → Front i (P x)
  narrow : ∀ x, Front i x → Narrow i r (P x)
  zeros : ∀ x, Front i x → ∀ k, P x k = 0 ↔ x k = 0
  fix : ∀ x, Front i x → ∀ k, k ≠ i → x k ≤ r * x i → P x k = x k

lemma angular_step (i : Fin n) (hr : 0 < r)
    (start : r = 1 ∨ ∃ Q, Angular i (2*r) Q) :
    ∃ P, Angular i r P := by
  obtain ⟨P,F,h⟩ := sweep_exists i hr (Finset.univ.erase i) (Finset.not_mem_erase _ _)
  have init : ∃ Q, RadialFold Q ∧ ∀ x, Front i x → Front i (Q x) ∧
      (r = 1 ∨ Narrow i (2*r) (Q x)) ∧ x i ≤ Q x i ∧
      (∀ k, Q x k = 0 ↔ x k = 0) ∧
      (∀ k, k ≠ i → x k ≤ r*x i → Q x k = x k) := by
    rcases start with e|⟨Q,a⟩
    · exact ⟨id,⟨⟨Unit,inferInstance,fun _ => id,fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩,
        fun _ _ => le_rfl,fun _ => rfl⟩,
        fun _ b => ⟨b,Or.inl e,le_rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩⟩
    · exact ⟨Q,a.toRadialFold,fun x b => ⟨a.front _ b,Or.inr (a.narrow _ b),a.head _ b,
        a.zeros _ b,fun k ki m => a.fix _ b k ki (m.trans
          (mul_le_mul_of_nonneg_right (by linarith) b.1.le))⟩⟩
  obtain ⟨Q,D,d⟩ := init
  have e (x) (a : Front i x) := h _ (d x a).1 (d x a).2.1
  have head (x) (a : Front i x) := (d x a).2.2.1.trans (e x a).1
  refine ⟨P ∘ Q,F.comp D,head,?_,?_,?_,?_⟩
  · intro x b
    have pos := b.1.trans_le (head x b)
    refine ⟨pos,?_⟩
    intro k
    by_cases ki : k = i
    · subst k;exact pos.le
    · exact ((e x b).2 k ki).1
  · intro x b k ki
    exact ((e x b).2 k ki).2.2.1 (Finset.mem_erase.mpr ⟨ki,Finset.mem_univ _⟩)
  · intro x b k
    by_cases ki : k = i
    · subst k
      exact iff_of_false (b.1.trans_le (head x b)).ne' b.1.ne'
    · exact ((e x b).2 k ki).2.2.2.1.trans ((d x b).2.2.2.1 k)
  · intro x b k ki m
    have f := (d x b).2.2.2.2 k ki m
    exact (((e x b).2 k ki).2.2.2.2 (by
      rw [f];exact m.trans (mul_le_mul_of_nonneg_left (d x b).2.2.1 hr.le))).trans f

theorem angular_exists (i : Fin n) (k : ℕ) : ∃ P, Angular i ((1/2 : ℝ)^k) P := by
  induction k with
  | zero => exact angular_step _ (by positivity) (Or.inl (pow_zero _))
  | succ k ih =>
    apply angular_step _ (by positivity)
    right
    rw [pow_succ,show 2*((1/2:ℝ)^k * (1/2)) = (1/2:ℝ)^k by ring]
    exact ih

lemma Angular.band (a : Angular i r P) (b : Front i x) (c : Band s t x) :
    Band s t (P x) :=
  fun k => ⟨(a.front x b).2 k,(not_congr (a.zeros _ b k)).trans (c k).2⟩

lemma coord_bound (x : E n) (k : Fin n) : x k ≤ ‖x‖ := by
  apply by_sq _ (norm_nonneg _)
  rw [← dist_zero_right x,d2]
  simpa using (Finset.single_le_sum (f:=fun j => (x j - (0:E n) j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

theorem Angular.product (a : Angular i r P) (b : Front i x) (c : Front i (x+y))
    (h : Band s t x) (g : Band t u y) (small : ‖y‖ < r * x i) :
    P (x+y) = P x + y := by
  have lt := ((h i).2.mp b.1.ne').2
  let z := P (x+y) - y
  have hz : Band s t z := by
    intro j
    change 0 ≤ P (x+y) j - y j ∧ (P (x+y) j - y j ≠ 0 ↔ _)
    rcases lt_or_ge (j.val+1) t.card with l|l
    · have e := g.before j l
      have f : (x+y) j = x j := by change x j + y j = _;rw [e,add_zero]
      rw [e,sub_zero]
      exact ⟨(a.front _ c).2 j,
        (not_congr ((a.zeros _ c j).trans (iff_of_eq (congrArg (· = 0) f)))).trans (h j).2⟩
    · have z1 : (x+y) j = y j := by change x j + y j = _;rw [h.after j l,zero_add]
      have z2 : (x+y) i = x i := by change x i + y i = _;rw [g.before i lt,add_zero]
      have ne : j ≠ i := by rintro rfl;omega
      have e := a.fix _ c j ne (by rw [z1,z2]; exact (coord_bound y j).trans small.le)
      rw [e,z1,sub_self]
      exact ⟨le_rfl,fun v => False.elim (v rfl),fun v => False.elim (l.not_lt v.2)⟩
  have z0 : Band t t (0:E n) := by
    intro j
    change 0 ≤ (0:ℝ) ∧ ((0:ℝ) ≠ 0 ↔ _)
    simp
  have eq := band_dist hz g (a.band b h) z0
  have f : z + y = P (x+y) := sub_add_cancel _ _
  rw [f,add_zero,dist_zero_right] at eq
  have le := pow_le_pow_left dist_nonneg (a.toRadialFold.short (x+y) x) 2
  rw [eq,dist_eq_norm (x+y) x,add_sub_cancel_left] at le
  have e : z = P x := dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=z) (y:=P x)])
  rw [← e,f]

end WeakFold.Euclid
end
