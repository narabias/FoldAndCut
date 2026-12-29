import WeakFold.Extension.Metric

/-!
# Positive initialization, reflection and iteration over anchors
-/

/-! ## Start -/

noncomputable section
namespace WeakFold.Euclid
open Set
variable {n : ℕ}

def base (M : ℝ) (x : E n) : E n := fun i => 1 + abs (|x i| - M)

lemma base_short (M : ℝ) : Short (base (n:=n) M) := by
  intro x y
  apply by_sq _ dist_nonneg
  rw [d2,d2]
  apply Finset.sum_le_sum
  intro i _
  change (1 + abs (|x i| - M) - (1 + abs (|y i| - M)))^2 ≤ _
  rw [add_sub_add_left_eq_sub]
  have h := abs_abs_sub_abs_le_abs_sub (|x i|-M) (|y i|-M)
  rw [sub_sub_sub_cancel_right] at h
  have hh := pow_le_pow_left (abs_nonneg _) (h.trans (abs_abs_sub_abs_le_abs_sub (x i) (y i))) 2
  simpa only [sq_abs] using hh

lemma base_pieces (M : ℝ) : Pieces (base (n:=n) M) := by
  classical
  let c : E n → Fin n → Bool × Bool := fun x i =>
    (decide (0 ≤ x i), decide (M ≤ |x i|))
  refine ⟨Fin n → Bool × Bool, inferInstance, c, ?_⟩
  intro x y h
  have eq : dist (base M x) (base M y)^2 = dist x y ^ 2 := by
    rw [d2,d2]
    apply Finset.sum_congr rfl
    intro i _
    have e := congrFun h i
    simp [c] at e
    change (1 + abs (|x i| - M) - (1 + abs (|y i| - M)))^2 = _
    rw [add_sub_add_left_eq_sub]
    have same : (|x i| - |y i|)^2 = (x i - y i)^2 := by
      by_cases z : 0 ≤ x i
      · rw [abs_of_nonneg z, abs_of_nonneg (e.1.mp z)]
      · rw [abs_of_neg (lt_of_not_ge z), abs_of_neg (lt_of_not_ge (mt e.1.mpr z))]
        ring
    rw [← same]
    by_cases z : M ≤ |x i|
    · rw [abs_of_nonneg (sub_nonneg.mpr z), abs_of_nonneg (sub_nonneg.mpr (e.2.mp z))]
      ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge z)),
        abs_of_neg (sub_neg.mpr (lt_of_not_ge (mt e.2.mpr z)))]
      ring
  exact le_antisymm (by_sq eq.le dist_nonneg) (by_sq eq.ge dist_nonneg)

lemma coordinate_estimate (x a b M : ℝ) (hm : |a|+|1-b|+1 ≤ M) :
    (1 + abs (|x| - M) - b)^2 + |x| ≤ (x-a)^2 + (M+|1-b|)^2 := by
  have hM : 0 ≤ M := by linarith [abs_nonneg a,abs_nonneg (1-b)]
  have h0 : abs (|x|-M) ≤ |x|+M := by
    simpa [abs_of_nonneg hM] using abs_sub (|x|) M
  have h1 : abs (|x|-M) * (1-b) ≤ (|x|+M)*|1-b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h0 (abs_nonneg _))
  have h2 : x*a ≤ |x| * |a| := by rw [← abs_mul]; exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left hm (abs_nonneg x)
  nlinarith only [h1,h2,h3,sq_abs (|x|-M),sq_abs x,sq_abs (1-b),sq_nonneg a,abs_nonneg x]

def Far (L : ℝ) (x : E n) := ∃ i, L ≤ |x i|

lemma start_outside {M : ℝ} {x a b : E n}
    (hm : ∀ i, |a i| + |1-b i| + 1 ≤ M)
    (hfar : Far (∑ _i : Fin n, (M+M)^2) x) : Outside a b (base M) x := by
  obtain ⟨i,hi⟩ := hfar
  have big := hi.trans (Finset.single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have H : ∀ j, (base M x j - b j)^2 + |x j| ≤ (x j-a j)^2 + (M+M)^2 := by
    intro j
    apply (coordinate_estimate (x j) (a j) (b j) M (hm j)).trans
    have h1 : |1-b j| ≤ M := by linarith [hm j,abs_nonneg (a j)]
    exact add_le_add_left (pow_le_pow_left (by linarith [abs_nonneg (1-b j)])
      (add_le_add_left h1 M) 2) _
  have Hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => H j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at Hs
  unfold Outside
  rw [dist_comm,dist_comm a]
  apply by_sq _ dist_nonneg
  rw [d2,d2]
  exact le_of_add_le_add_right (Hs.trans (add_le_add_left big _))

lemma ray_far {a x : E n} (ne : x ≠ a) (L : ℝ) :
    ∃ r : ℝ, 1 ≤ r ∧ Far L (mix a x r) := by
  have diff : ∃ i, x i ≠ a i := by
    by_contra! h
    exact ne (PiLp.ext h)
  obtain ⟨i, hi⟩ := diff
  have pos : 0 < |x i - a i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  let r := max 1 ((L + |a i|) / |x i - a i|)
  have hr : 1 ≤ r := le_max_left _ _
  have h : L + |a i| ≤ r * |x i - a i| := (div_le_iff pos).mp (le_max_right _ _)
  refine ⟨r, hr, i, ?_⟩
  have ha := abs_sub (mix a x r i) (a i)
  rw [mix_apply, show (1-r)*a i + r*x i - a i = r*(x i-a i) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r by linarith)] at ha
  rw [mix_apply]
  linarith

end WeakFold.Euclid
end

/-! ## Sheets -/

noncomputable section
namespace WeakFold.Euclid
open Set
open scoped RealInnerProductSpace
variable {n : ℕ}

def Sheets (f : E n → E n) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (L : C → E n → E n),
    (∀ i x y, dist (L i x) (L i y) = dist x y) ∧ ∀ x, ∃ i, f x = L i x

def reflect (a b x : E n) := b - reflection (ℝ ∙ (a - b))ᗮ (a - x)
lemma ref_dist (a b x y : E n) :
    dist (reflect a b x) (reflect a b y) = dist x y := by
  unfold reflect
  rw [dist_sub_left, (reflection (ℝ ∙ (a - b))ᗮ).isometry.dist_eq, dist_sub_left]
lemma ref_fixed {a b x : E n} (h : dist a x = dist b x) : reflect a b x = x := by
  rw [dist_eq_norm,dist_eq_norm] at h
  have sub := reflection_sub h
  rw [sub_sub_sub_cancel_right] at sub
  unfold reflect
  rw [sub, sub_sub_cancel]

lemma repSheets {a b : E n} {f h : E n → E n} (fp : Sheets f)
    (hr : ∀ x, Rep a b f x (h x)) : Sheets h := by
  classical
  obtain ⟨C,fc,L,iso,sel⟩ := fp
  letI : Fintype C := fc
  let G : C ⊕ C → E n → E n := Sum.elim L (fun i x => reflect (L i a) b (L i x))
  refine ⟨C ⊕ C, inferInstance,G,?_,?_⟩
  · rintro (i|i) x y
    · exact iso i x y
    · simp only [G,Sum.elim_inr,ref_dist,iso]
  · have aux : ∀ x u, Rep a b f x u → ∃ i, u = G i x := by
      intro x u r
      cases r with
      | old y _ =>
        obtain ⟨i,hi⟩ := sel _
        exact ⟨.inl i,hi⟩
      | tip =>
        obtain ⟨i,_⟩ := sel a
        exact ⟨.inr i,by simp [G,reflect]⟩
      | cone y t hy =>
        obtain ⟨i,hi⟩ := sel y
        let q := G (.inr i)
        have qi : ∀ x z, dist (q x) (q z) = dist x z := by
          intro x z
          simp only [q,G,Sum.elim_inr,ref_dist,iso]
        have qa : q a = b := by simp [q,G,reflect]
        have qy : q y = f y := by
          rw [hi]
          apply ref_fixed
          rw [iso,← hi,hy]
        have eq := rigid (f:=q) (Ioo_subset_Icc_self t.property) (qi a y)
          (qi _ _).le (qi _ _).le
        rw [qa,qy] at eq
        exact ⟨.inr i,eq.symm⟩
    exact fun x => aux _ _ (hr x)

def signFold (p : Bool) (x : ℝ) := if p then x else -x

lemma base_sheets (M : ℝ) : Sheets (base (n:=n) M) := by
  classical
  let C := Fin n → Bool × Bool
  let L : C → E n → E n := fun (c : C) (x : E n) => (fun i =>
    1 + signFold (c i).2 (signFold (c i).1 (x i) - M) : E n)
  refine ⟨C,inferInstance,L,?_,?_⟩
  · intro c x y
    have eq : dist (L c x) (L c y)^2 = dist x y ^ 2 := by
      rw [d2,d2]
      apply Finset.sum_congr rfl
      intro i _
      simp only [L,signFold]
      split_ifs <;> ring
    exact le_antisymm (by_sq eq.le dist_nonneg) (by_sq eq.ge dist_nonneg)
  · intro x
    refine ⟨fun i => (decide (0 ≤ x i), decide (M ≤ |x i|)), ?_⟩
    apply PiLp.ext
    intro i
    have h : signFold (decide (0 ≤ x i)) (x i) = |x i| := by
      simp [signFold,abs_eq_max_neg]
      split <;> simp [max_def] <;> split <;> linarith
    simp only [L,base,h]
    by_cases z : M ≤ |x i|
    · simp [z,signFold,abs_of_nonneg (sub_nonneg.mpr z)]
    · simp [z,signFold,abs_of_neg (sub_neg.mpr (lt_of_not_ge z))]

end WeakFold.Euclid
end

/-! ## Extension -/

noncomputable section
namespace WeakFold.Euclid
open Set
variable {n : ℕ}

def radius (n : ℕ) (M : ℝ) := ∑ _i : Fin n, (M+M)^2

def geo (A : Set (E n)) (g : E n → E n) (M : ℝ) :
    Model (E n) ℝ (Fin n) OpenT where
  dist := dist
  le := (· ≤ ·)
  seg := fun x y t => mix x y t.val
  zero := fun i x => x i = 0
  On := (· ∈ A)
  g := g
  admissible := fun f => Sheets f ∧ Nonneg f ∧
    ∀ x, Far (radius n M) x → f x = base M x

variable {A : Set (E n)} {g : E n → E n} {M : ℝ}

def Bound (A : Set (E n)) (g : E n → E n) (M : ℝ) :=
  ∀ a ∈ A, ∀ i, |a i| + |1-g a i| + 1 ≤ M

def PosOn (A : Set (E n)) (g : E n → E n) := ∀ a ∈ A, ∀ i, 0 ≤ g a i

lemma agreeRep {a b x u v : E n} {f : E n → E n} (hf : Short f)
    (r : Rep a b f x u) (s : Rep a b f x v) : u = v := by
  have h := compatible hf r s
  rw [dist_self] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

lemma nonnegRep {a b x u : E n} {f : E n → E n} (hf : Nonneg f)
    (hb : ∀ i, 0 ≤ b i) (r : Rep a b f x u) (i : Fin n) : 0 ≤ u i := by
  cases r with
  | old y _ => exact hf _ i
  | tip => exact hb i
  | cone y t _ => exact mix_nonneg (Ioo_subset_Icc_self t.property) i (hb i) (hf y i)

theorem construction (hm : Bound A g M) (pos : PosOn A g) :
    (geo A g M).Construction := by
  classical
  constructor
  · refine ⟨base M, ⟨⟨base_sheets M, ?_, fun _ _ => rfl⟩,
      fun x y _ _ => base_short M x y⟩, ?_⟩
    · intro x i
      exact add_nonneg zero_le_one (abs_nonneg _)
    · intro i x
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
  · intro a f ha hf
    have S : Short f := fun x y => hf.2 x y trivial trivial
    have out : ∀ x, Far (radius n M) x → Outside a (g a) f x := by
      intro x far
      unfold Outside
      rw [hf.1.2.2 x far]
      exact start_outside (hm a ha) far
    have esc : Escape a (g a) f := by
      intro x ne
      obtain ⟨r,hr,far⟩ := ray_far ne (radius n M)
      exact ⟨r,hr,out _ far⟩
    choose h rep using hasRep S esc
    have fixed : ∀ x, Outside a (g a) f x → h x = f x :=
      fun x hx => agreeRep S (rep x) (.old x hx)
    refine ⟨h, ⟨⟨repSheets hf.1.1 rep,
      fun x => nonnegRep hf.1.2.1 (pos a ha) (rep x), ?_⟩,
      fun x y _ _ => compatible S (rep x) (rep y)⟩,
      ⟨agreeRep S (rep a) .tip, fixed, ?_⟩⟩
    · intro x far
      exact (fixed x (out x far)).trans (hf.1.2.2 x far)
    · intro x
      generalize eq : h x = u
      have r := rep x
      rw [eq] at r
      cases r with
      | old => exact Or.inl rfl
      | tip => exact Or.inr (Or.inl rfl)
      | cone y t hy => exact Or.inr (Or.inr ⟨y,t,hy,rfl,rfl⟩)

def ShortOn (A : Set (E n)) (g : E n → E n) :=
  ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y) ≤ dist x y

def ClosedZeros (A : Set (E n)) (g : E n → E n) :=
  ∀ (i : Fin n) (x y : E n) (t : OpenT), x ∈ A → y ∈ A →
    g x i = 0 → g y i = 0 → dist (g x) (g y) = dist x y →
    mix x y t.val ∈ A

theorem laws (pos : PosOn A g) (short : ShortOn A g) (cz : ClosedZeros A g) :
    (geo A g M).Laws := by
  constructor
  · exact fun x y hx hy => short x hx y hy
  · intro i x y t hx hy zx zy eq
    have hz := cz i x y t hx hy zx zy eq
    refine ⟨hz, ?_⟩
    change g x i = 0 at zx
    change g y i = 0 at zy
    change g (mix x y t.val) i = 0
    rw [rigid (f:=g) (Ioo_subset_Icc_self t.property) eq (short x hx _ hz) (short y hy _ hz),
      mix_apply,zx,zy]
    ring
  · intro f a y t i hf ha _ z
    exact mix_zero t.property i (pos a ha i) (hf.1.2.1 y i) z
  · intro B f x y t _ _ _ s hx hy hp eq
    exact rigid (f:=f) (Ioo_subset_Icc_self t.property) eq (s x _ hx hp) (s y _ hy hp)

end WeakFold.Euclid
end
