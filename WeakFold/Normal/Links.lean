import WeakFold.Normal.Recursion

/-!
# Unit links, homogeneous data and coordinate blocks
-/

/-! ## Unit Cone -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

def Link (K : Complex n) (s : Finset (E n)) := {x ∈ Fan K s | ‖x‖ = 1}

def unitDir (x : E n) := ‖x‖⁻¹ • x

def coneLift (f : E n → E n) (x : E n) := ‖x‖ • f (unitDir x)

lemma dir_unit (h : x ≠ 0) : ‖unitDir x‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel (norm_ne_zero_iff.mpr h)]

lemma dir_mul (x : E n) : ‖x‖ • unitDir x = x := by
  by_cases e : x = 0
  · simp [e]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _

lemma unit_cont (h : x ≠ 0) : ContinuousAt unitDir x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id

lemma unit_slot (a : Slot K s t x) (h : x ≠ 0) : Slot K s t (unitDir x) :=
  (slot_pos (inv_pos.mpr (norm_pos_iff.mpr h))).mpr a

lemma in_link (a : x ∈ Fan K s) (h : x ≠ 0) : unitDir x ∈ Link K s := by
  obtain ⟨t,b⟩ := a
  exact ⟨⟨t,unit_slot b h⟩,dir_unit h⟩

lemma cone_hom (f : E n → E n) : Homogeneous (coneLift f) := by
  intro x r hr
  rcases hr.eq_or_lt with eq|lt
  · simp [← eq,coneLift]
  have e : unitDir (r • x) = unitDir x := by
    rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_inv_rev, mul_smul,
      inv_smul_smul₀ lt.ne',unitDir]
  rw [coneLift,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_smul,coneLift]

lemma cone_on_unit (f : E n → E n) (h : ‖x‖ = 1) : coneLift f x = f x := by
  simp [coneLift,unitDir,h]

lemma cone_sq (a b : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (a • x) (b • y) ^ 2 = (a-b)^2 + a*b * dist x y ^ 2 := by
  have h : ∀ x y : E n, dist (a • x) (b • y)^2 =
      (a^2-a*b) * dist x 0 ^ 2 + (b^2-a*b) * dist y 0 ^ 2 + a*b * dist x y ^ 2 := by
    intro v w
    simp only [d2,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (a * v i - b * w i)^2 = (a^2-a*b)*(v i - 0)^2 +
        (b^2-a*b)*(w i - 0)^2 + a*b*(v i - w i)^2
    ring
  rw [h,dist_zero_right,dist_zero_right,hx,hy]
  ring

structure LinkData (K : Complex n) (s : Finset (E n)) (f : E n → E n) : Prop where
  unit : ∀ x ∈ Link K s, ‖f x‖ = 1
  short : ShortOn (Link K s) f
  pieces : PiecesOn (Link K s) f
  band : ∀ {t x}, Slot K s t x → ‖x‖ = 1 → Band s t (f x)
  nested : ∀ {t u x y}, Slot K s t x → Slot K s u y → ‖x‖ = 1 → ‖y‖ = 1 →
    dist (f x) (f y) = dist x y → t ⊆ u ∨ u ⊆ t

variable {f : E n → E n}

lemma LinkData.norm (a : LinkData K s f) (m : x ∈ Fan K s) : ‖coneLift f x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h,coneLift]
  rw [coneLift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    a.unit _ (in_link m h),mul_one]

lemma LinkData.compare (a : LinkData K s f) (m : x ∈ Fan K s) (l : y ∈ Fan K s)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (coneLift f x) (coneLift f y) ≤ dist x y ∧
    (dist (coneLift f x) (coneLift f y) = dist x y ↔
      dist (f (unitDir x)) (f (unitDir y)) = dist (unitDir x) (unitDir y)) := by
  have vx := in_link m hx
  have vy := in_link l hy
  have orig := cone_sq ‖x‖ ‖y‖ vx.2 vy.2
  rw [dir_mul,dir_mul] at orig
  have img := cone_sq ‖x‖ ‖y‖ (a.unit _ vx) (a.unit _ vy)
  change dist (coneLift f x) (coneLift f y)^2 = _ at img
  have sh := a.short _ vx _ vy
  have p := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have le : dist (coneLift f x) (coneLift f y) ≤ dist x y := by
    apply by_sq _ dist_nonneg
    rw [orig,img]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left dist_nonneg sh 2) p.le) _
  refine ⟨le,fun e => le_antisymm sh ?_,fun e => le_antisymm le ?_⟩
  · apply by_sq _ dist_nonneg
    rw [e,orig] at img
    exact (mul_left_cancel₀ p.ne' (add_left_cancel img)).le
  · apply by_sq _ dist_nonneg
    rw [orig,img,e]

end WeakFold.Euclid
end

/-! ## Link Lift -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {f : E n → E n}

lemma lift_pieces (a : LinkData K s f) : PiecesOn (Fan K s) (coneLift f) := by
  obtain ⟨I,fi,tag,good⟩ := a.pieces
  letI := Fintype.ofFinite I
  let T (x : Fan K s) := if h : x.val ≠ 0 then
      some (tag ⟨unitDir x.val,in_link x.property h⟩) else none
  refine ⟨Option I,inferInstance,T,?_⟩
  rintro ⟨x,m⟩ ⟨y,l⟩ e
  change dist (coneLift f x) (coneLift f y) = dist x y
  by_cases hx : x = 0
  · subst x
    simpa [coneLift] using a.norm l
  by_cases hy : y = 0
  · subst y
    simpa [coneLift] using a.norm m
  apply (a.compare m l hx hy).2.mpr
  apply good ⟨_,in_link m hx⟩ ⟨_,in_link l hy⟩
  simpa only [T,dif_pos hx,dif_pos hy,Option.some.injEq] using e

theorem lift_data (a : LinkData K s f) : NormalData K s (coneLift f) := by
  refine ⟨cone_hom _,fun _ m => a.norm m,?_,lift_pieces a,?_,?_⟩
  · intro x m y l
    by_cases hx : x = 0
    · subst x
      simpa [coneLift] using (a.norm l).le
    by_cases hy : y = 0
    · subst y
      simpa [coneLift] using (a.norm m).le
    exact (a.compare m l hx hy).1
  · intro t x h i
    by_cases hx : x = 0
    · have e := h.apex.mp hx
      subst t
      simp [hx,coneLift]
    obtain ⟨p,z⟩ := a.band (unit_slot h hx) (dir_unit hx) i
    change 0 ≤ ‖x‖ * f (unitDir x) i ∧ (‖x‖ * f (unitDir x) i ≠ 0 ↔ _)
    exact ⟨mul_nonneg (norm_nonneg _) p,by simpa [hx] using z⟩
  · intro t u x y v w eq
    by_cases hx : x = 0
    · rw [← v.apex.mp hx]
      exact Or.inl w.2.1
    by_cases hy : y = 0
    · rw [← w.apex.mp hy]
      exact Or.inr v.2.1
    exact a.nested (unit_slot v hx) (unit_slot w hy) (dir_unit hx) (dir_unit hy)
      ((a.compare ⟨t,v⟩ ⟨u,w⟩ hx hy).2.mp eq)

/-- This formula is only imposed on the unit section. The tangential
    argument need not have length one and must be rescaled. -/
def LinkProduct (K : Complex n) (s t : Finset (E n)) (f h : E n → E n) :=
  ∀ x, Slot K s t x → ‖x‖ = 1 → ∀ᶠ v in 𝓝 x, v ∈ Link K s →
    f v = coneLift f (tang t v) + h (normal t v)

theorem lift_product {h : E n → E n} (st : s ⊂ t) (hom : Homogeneous h)
    (b : LinkProduct K s t f h) : Compatible K s t (coneLift f) h := by
  intro x a
  have nx : x ≠ 0 := fun e => (Finset.ssubset_iff_subset_ne.mp st).2 (a.apex.mp e)
  have e := b _ (unit_slot a nx) (dir_unit nx)
  filter_upwards [(unit_cont nx).eventually e,isOpen_ne.mem_nhds nx] with v hv nv
  intro m
  have z := hv (in_link m nv)
  calc
    coneLift f v = ‖v‖ • f (unitDir v) := rfl
    _ = _ := by
      rw [z,smul_add,← cone_hom _ _ _ (norm_nonneg _),← hom _ _ (norm_nonneg _),
        ← map_smul,← map_smul,dir_mul]

def SphereStep (K : Complex n) (s : Finset (E n)) :=
  ∀ N : FieldN n, (∀ t ∈ K.faces, s ⊂ t → Installed K N t) →
    ∃ f, LinkData K s f ∧ ∀ t ∈ K.faces, s ⊂ t → LinkProduct K s t f (N t)

theorem lift_step (a : SphereStep K s) : LinkStep K s := by
  intro N up
  obtain ⟨f,b,c⟩ := a N up
  exact ⟨coneLift f,lift_data b,fun t ht st => lift_product st (up t ht st).1.hom (c t ht st)⟩

theorem sphere_recursion (fin : K.faces.Finite) (bound : ∀ s ∈ K.faces, s.card ≤ n)
    (fill : ∀ s ∈ K.faces, ¬ Thin K s → SphereStep K s) :
    ∃ N : FieldN n, NormalSystem K N :=
  normal_recursion fin bound (fun s hs h => lift_step (fill s hs h))

end WeakFold.Euclid
end

/-! ## Blocks -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {z w : E n}

lemma Band.before (a : Band s t x) (i : Fin n) (lt : i.val+1 < s.card) : x i = 0 :=
  by_contradiction (fun ne => lt.not_le (((a i).2.mp ne).1))

lemma Band.after (a : Band s t x) (i : Fin n) (le : t.card ≤ i.val+1) : x i = 0 :=
  by_contradiction (fun ne => le.not_lt (((a i).2.mp ne).2))

lemma Band.join (a : Band s t x) (b : Band t u y) (st : s ⊆ t) (tu : t ⊆ u) :
    Band s u (x+y) := by
  intro i
  have h := Finset.card_le_card st
  have g := Finset.card_le_card tu
  change 0 ≤ x i + y i ∧ (x i + y i ≠ 0 ↔ _)
  refine ⟨add_nonneg (a i).1 (b i).1,?_⟩
  rcases lt_or_ge (i.val+1) t.card with lt|le
  · rw [b.before i lt,add_zero,(a i).2]
    omega
  · rw [a.after i le,zero_add,(b i).2]
    omega

lemma band_dist {s' u' : Finset (E n)} (a : Band s t x) (b : Band t u y)
    (c : Band s' t z) (d : Band t u' w) :
    dist (x+y) (z+w)^2 = dist x z ^ 2 + dist y w ^ 2 := by
  rw [d2,d2,d2,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (x i + y i - (z i + w i))^2 = _
  rcases lt_or_ge (i.val+1) t.card with lt|le
  · rw [b.before i lt,d.before i lt];ring
  · rw [a.after i le,c.after i le];ring

lemma split_dist (s : Finset (E n)) (x y : E n) :
    dist x y ^ 2 = dist (tang s x) (tang s y) ^ 2 + dist (normal s x) (normal s y) ^ 2 := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← split_sq]

lemma sum_short {a b c d e f : ℝ} (im : a^2 = c^2 + d^2) (src : b^2 = e^2 + f^2)
    (l : c ≤ e) (r : d ≤ f) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ≤ b ∧ (a = b → d = f) := by
  have p := pow_le_pow_left hc l 2
  have q := pow_le_pow_left hd r 2
  constructor
  · apply by_sq _ hb
    linarith
  · intro eq
    exact le_antisymm r (by_sq (by rw [eq] at im;linarith) hd)

lemma sum_iso {a b c d : ℝ} (im : a^2 = c^2+d^2) (src : b^2 = c^2+d^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b :=
  le_antisymm (by_sq (im.trans src.symm).le hb) (by_sq (src.trans im.symm).le ha)

lemma Band.norm (a : Band s t x) (b : Band t u y) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have z : Band t t (0:E n) := by
    intro i
    change 0 ≤ (0:ℝ) ∧ ((0:ℝ) ≠ 0 ↔ _)
    simp
  simpa only [add_zero,dist_zero_right] using band_dist a b z z

lemma first_band (st : s.card + 1 = t.card) (i : Fin n) (hi : i.val + 1 = s.card)
    (v : E n) (nz : v ≠ 0) : Band s t (rayMap i v) := by
  intro j
  rw [rayMap,EuclideanSpace.single_apply]
  split
  · rename_i e
    subst j
    exact ⟨norm_nonneg _,fun _ => by omega,fun _ => norm_ne_zero_iff.mpr nz⟩
  · rename_i e
    have h : j.val ≠ i.val := fun a => e (Fin.ext a)
    exact ⟨le_rfl,fun m => False.elim (m rfl),fun _ => False.elim (h (by omega))⟩

lemma ray_hom (i : Fin n) : Homogeneous (rayMap i) := by
  intro x r hr
  ext j
  simp only [rayMap,PiLp.smul_apply,EuclideanSpace.single_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hr,smul_eq_mul]
  split <;> simp

lemma ray_norm (i : Fin n) (x : E n) : ‖rayMap i x‖ = ‖x‖ := by
  rw [rayMap,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

end WeakFold.Euclid
end
