import WeakFold.Compression.Angular

/-!
# Global link estimates that preserve upper normal maps
-/

/-! ## Cap -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {i : Fin n} {r : ℝ} {P : E n → E n}

lemma unit_sq (a : ‖x‖ = 1) : ∑ j, (x j)^2 = 1 := by
  have e := d2 x 0
  simpa [a] using e.symm

lemma cap_order (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : Front i x) (b : Front i y)
    (c : Narrow i r y) (le : y i ≤ x i) (hr : 0 < r) :
    dist x y^2 ≤ n * (2*r^2) := by
  have h : ∀ j, (x j - y j)^2 - (x j)^2 + (y j)^2 ≤ 2*r^2 := by
    intro j
    by_cases eq : j = i
    · subst j
      nlinarith [mul_nonneg (sub_nonneg.mpr le) b.1.le]
    · have u : y j ≤ r := (c j eq).trans (by
        have m := coord_bound y i
        rw [hy] at m
        exact mul_le_of_le_one_right hr.le m)
      nlinarith [pow_le_pow_left (b.2 j) u 2,mul_nonneg (a.2 j) (b.2 j)]
  have v := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,unit_sq hx,unit_sq hy,sub_add_cancel,
    ← d2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  exact v

lemma Angular.diameter (d : Angular i r P) (hr : 0 < r)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : Front i x) (b : Front i y) :
    dist (P x) (P y)^2 ≤ n * (2*r^2) := by
  have h := (d.toRadialFold.norm x).trans hx
  have k := (d.toRadialFold.norm y).trans hy
  rcases le_total (P y i) (P x i) with l|l
  · exact cap_order h k (d.front x a) (d.front y b) (d.narrow y b) l hr
  · rw [dist_comm]
    exact cap_order k h (d.front y b) (d.front x a) (d.narrow x a) l hr

theorem sphere_compress {A : Set (E n)} {f : E n → E n} (ha : IsCompact A)
    (unit : ∀ x ∈ A, ‖f x‖ = 1) (front : ∀ x ∈ A, Front i (f x))
    (Q : E n → E n → Prop)
    (near : ∀ p ∈ A, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ A, x ∈ U → ∀ y ∈ A, y ∈ U →
        dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → Q x y)) :
    ∃ (r : ℝ) (P : E n → E n), 0 < r ∧ Angular i r P ∧
      ShortOn A (P ∘ f) ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (P (f x)) (P (f y)) = dist x y → Q x y := by
  choose U op mem loc using fun p : A => near p.val p.property
  obtain ⟨δ,hδ,cover⟩ := lebesgue_number_lemma_of_metric ha op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  let B := (n:ℝ)+1
  have hb : 0 < B := by dsimp only [B];positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / B by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  let r := (1/2 : ℝ)^k
  have rp : 0 < r := by dsimp only [r];positivity
  have D : r * B < δ := (lt_div_iff hb).mp hk
  have gap : (n:ℝ) * (2*r^2) < δ^2 := by
    have h : (n:ℝ)*2 ≤ B^2 := by dsimp only [B];nlinarith
    calc
      _ = (n:ℝ)*2*r^2 := by ring
      _ ≤ B^2 * r^2 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
      _ = (r*B)^2 := by ring
      _ < _ := by nlinarith [mul_pos rp hb]
  obtain ⟨P,hP⟩ := angular_exists i k
  have H : ∀ x ∈ A, ∀ y ∈ A, dist (P (f x)) (P (f y)) ≤ dist x y ∧
      (dist (P (f x)) (P (f y)) = dist x y → Q x y) := by
    intro x hx y hy
    by_cases h : dist x y < δ
    · obtain ⟨j,u⟩ := cover x hx
      obtain ⟨s,e⟩ := loc j x hx (u (Metric.mem_ball_self hδ)) y hy
        (u (Metric.mem_ball.mpr (by rw [dist_comm];exact h)))
      have red := hP.toRadialFold.short (f x) (f y)
      exact ⟨red.trans s,fun eq => e (le_antisymm s (eq ▸ red))⟩
    · have small := (hP.diameter rp (unit x hx) (unit y hy) (front x hx) (front y hy)).trans_lt gap
      have lt : dist (P (f x)) (P (f y)) < δ := by nlinarith
      have e := lt.trans_le (le_of_not_gt h)
      exact ⟨e.le,fun eq => False.elim (e.ne eq)⟩
  exact ⟨r,P,rp,hP,fun x hx y hy => (H x hx y hy).1,fun x hx y hy => (H x hx y hy).2⟩

lemma PiecesOn.post {A : Set (E n)} {f : E n → E n} (a : PiecesOn A f) (d : Sheets P) :
    PiecesOn A (P ∘ f) := by
  obtain ⟨I,hi,tag,b⟩ := a
  obtain ⟨J,fj,L,iso,sel⟩ := d
  letI : Fintype J := fj
  choose c eq using sel
  refine ⟨I × J,inferInstance,fun x => (tag x,c (f x)),?_⟩
  intro x y e
  obtain ⟨k,l⟩ := Prod.mk.inj e
  simp only [Function.comp_apply,eq (f x),eq (f y),l,iso,b x y k]

end WeakFold.Euclid
end

/-! ## Preserve -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {i : Fin n} {r : ℝ} {P f : E n → E n} {N : FieldN n}

lemma Band.front (hi : i.val + 1 = s.card) (st : s ⊂ t) (a : Band s t x) : Front i x := by
  have pos := (a i).2.mpr ⟨hi.ge,hi.symm ▸ Finset.card_lt_card st⟩
  exact ⟨lt_of_le_of_ne (a i).1 (Ne.symm pos),fun j => (a j).1⟩

lemma Slot.strict (a : Slot K s t x) (h : ‖x‖ = 1) : s ⊂ t := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨a.2.1,?_⟩
  intro e
  rw [a.apex.mpr e,norm_zero] at h
  exact zero_ne_one h

lemma RadialFold.hom (a : RadialFold P) : Homogeneous P := homogeneous a.short a.norm

lemma RadialFold.lift (a : RadialFold P) (f : E n → E n) (x : E n) :
    coneLift (P ∘ f) x = P (coneLift f x) := by
  rw [coneLift,coneLift,a.hom _ _ (norm_nonneg _),Function.comp_apply]

/-- Compression preserves the installed upper maps literally. The
    tangential projection may have length different from one. -/
theorem compress_product (fin : K.faces.Finite) (hs : s ∈ K.faces)
    (hi : i.val + 1 = s.card) (ar : Angular i r P) (hr : 0 < r)
    (st : s ⊂ t) (D : NormalData K t (N t))
    (band : ∀ {u x}, Slot K s u x → Band s u (f x))
    (cont : ContinuousOn f (Fan K s)) (prod : Compatible K s t f (N t)) :
    Compatible K s t (P ∘ f) (N t) := by
  intro x w
  have a := (band w).front hi st
  have lim : ContinuousWithinAt (fun v => r * (f v i)) (Fan K s) x :=
    continuousWithinAt_const.mul (((EuclideanSpace.proj i).continuous.comp_continuousOn cont) x ⟨t,w⟩)
  have low : ‖normal t x‖ < r * f x i := by
    rw [normal_kill w.tangent,norm_zero]
    exact mul_pos hr a.1
  have small : ∀ᶠ v in 𝓝[Fan K s] x, ‖normal t v‖ < r * f v i :=
    ((normal t).continuous.norm.continuousWithinAt).eventually_lt lim low
  filter_upwards [prod _ w,collar_near fin hs w,eventually_nhdsWithin_iff.mp small]
    with v eq m size
  intro hv
  have b := m hv
  have e := eq hv
  obtain ⟨u,h⟩ := hv
  have d := b.2.2 u h
  have g := band b.2.1
  have ta := D.band d
  have su := Finset.ssubset_iff_subset_ne.mpr ⟨h.2.1,show s ≠ u from fun same =>
    st.2 (same.symm ▸ d.2.1)⟩
  have ix : f v i = f (tang t v) i := by
    rw [e,PiLp.add_apply,ta.before i (hi.symm ▸ Finset.card_lt_card st),add_zero]
  have h1 := (band h).front hi su
  rw [e] at h1
  simp only [Function.comp_apply,e]
  apply ar.product (g.front hi st) h1 g ta
  rw [D.norm _ ⟨u,d⟩,← ix]
  exact size ⟨u,h⟩

def FanOrder (K : Complex n) (s : Finset (E n)) (x y : E n) :=
  ∀ t u, Slot K s t x → Slot K s u y → t ⊆ u ∨ u ⊆ t

/-- All conditions before the final compression are local except for the
    finite isometric cover, homogeneity and pointwise color and norm. -/
structure LocalFan (K : Complex n) (s : Finset (E n)) (N : FieldN n) (f : E n → E n) : Prop where
  hom : Homogeneous f
  norm : ∀ x ∈ Fan K s, ‖f x‖ = ‖x‖
  pieces : PiecesOn (Fan K s) f
  band : ∀ {u x}, Slot K s u x → Band s u (f x)
  germ : ∀ t ∈ K.faces, s ⊂ t → Compatible K s t f (N t)
  localMetric : ∀ p ∈ Fan K s, p ≠ 0 → ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
    ∀ x ∈ Fan K s, x ∈ U → ∀ y ∈ Fan K s, y ∈ U →
      dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → FanOrder K s x y)

lemma LocalFan.cont (a : LocalFan K s N f) : ContinuousOn f (Fan K s) := by
  intro p m
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  by_cases z : p = 0
  · subst p
    refine ⟨ε,he,?_⟩
    intro y hy d
    have o : f 0 = 0 := by simpa only [zero_smul] using a.hom 0 0 le_rfl
    rwa [o,dist_zero_right,a.norm _ hy,← dist_zero_right]
  obtain ⟨U,op,k,b⟩ := a.localMetric _ m z
  obtain ⟨δ,hd,sub⟩ := Metric.isOpen_iff.mp op p k
  refine ⟨min δ ε,lt_min hd he,?_⟩
  intro y hy d
  exact lt_of_le_of_lt (b y hy (sub (lt_min_iff.mp d).1) p m k).1 (lt_min_iff.mp d).2

end WeakFold.Euclid
end

/-! ## Fan Finish -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {N : FieldN n} {f : E n → E n}

lemma Homogeneous.lift_self (h : Homogeneous f) : coneLift f = f := by
  funext x
  rw [coneLift,← h _ _ (norm_nonneg _),dir_mul]

theorem finish_fan (fin : K.faces.Finite) (hs : s ∈ K.faces) (bound : s.card ≤ n)
    (up : ∀ t ∈ K.faces, s ⊂ t → Installed K N t) (a : LocalFan K s N f) :
    ∃ g, NormalData K s g ∧ ∀ t ∈ K.faces, s ⊂ t → Compatible K s t g (N t) := by
  have pos := Finset.card_pos.mpr (face_ne hs)
  let i : Fin n := ⟨s.card-1,by omega⟩
  have hi : i.val + 1 = s.card := by dsimp [i];omega
  have front : ∀ x ∈ Link K s, Front i (f x) := by
    rintro x ⟨⟨t,h⟩,m⟩
    exact (a.band h).front hi (h.strict m)
  have unit : ∀ x ∈ Link K s, ‖f x‖ = 1 := fun x h => (a.norm x h.1).trans h.2
  have near : ∀ p ∈ Link K s, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ Link K s, x ∈ U → ∀ y ∈ Link K s, y ∈ U →
        dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → FanOrder K s x y) := by
    rintro p ⟨m,b⟩
    have ne : p ≠ 0 := by intro e;rw [e,norm_zero] at b;exact zero_ne_one b
    obtain ⟨U,o,l,h⟩ := a.localMetric _ m ne
    exact ⟨U,o,l,fun x hx u y hy v => h _ hx.1 u _ hy.1 v⟩
  obtain ⟨r,P,hr,ar,short,ord⟩ :=
    sphere_compress (link_compact fin hs) unit front (FanOrder K s) near
  have hom : Homogeneous (P ∘ f) := by
    intro x r hr
    simp only [Function.comp_apply,a.hom x r hr,ar.toRadialFold.hom _ _ hr]
  have d : LinkData K s (P ∘ f) := by
    refine ⟨fun x m => (ar.toRadialFold.norm _).trans (unit x m),short,
      (a.pieces.post ar.toRadialFold.sh).restrict (fun _ m => m.1),?_,?_⟩
    · intro t x h q
      exact ar.band (front x ⟨⟨t,h⟩,q⟩) (a.band h)
    · intro t u x y h l q v e
      exact ord x ⟨⟨t,h⟩,q⟩ y ⟨⟨u,l⟩,v⟩ e t u h l
  have D := lift_data d
  rw [hom.lift_self] at D
  exact ⟨P ∘ f,D,fun t ht st => compress_product fin hs hi ar hr st
    (up t ht st).1 a.band a.cont (a.germ t ht st)⟩

end WeakFold.Euclid
end

/-! ## Fan Panel -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {N : FieldN n} {f : E n → E n}

/-- Only comparisons internal to one stratum appear here. -/
structure FanPanels (K : Complex n) (s : Finset (E n)) (N : FieldN n) (f : E n → E n) : Prop where
  hom : Homogeneous f
  norm : ∀ x ∈ Fan K s, ‖f x‖ = ‖x‖
  pieces : PiecesOn (Fan K s) f
  band : ∀ {u x}, Slot K s u x → Band s u (f x)
  germ : ∀ t ∈ K.faces, s ⊂ t → Compatible K s t f (N t)
  short : ∀ {t x y}, Slot K s t x → Slot K s t y → dist (f x) (f y) ≤ dist x y

theorem fan_local (fin : K.faces.Finite) (hs : s ∈ K.faces)
    (up : ∀ t ∈ K.faces, s ⊂ t → Installed K N t) (a : FanPanels K s N f) :
    LocalFan K s N f := by
  refine ⟨a.hom,a.norm,a.pieces,a.band,a.germ,?_⟩
  rintro p ⟨t,w⟩ ne
  have st := Finset.ssubset_iff_subset_ne.mpr ⟨w.2.1,mt w.apex.mpr ne⟩
  have d := (up t w.1 st).1
  obtain ⟨U,b,op,m⟩ := mem_nhds_iff.mp
    ((collar_near fin hs w).and (a.germ t w.1 st p w))
  refine ⟨U,op,m,?_⟩
  intro x hx ux y hy uy
  obtain ⟨u,l⟩ := hx
  obtain ⟨v,h⟩ := hy
  have X := (b ux).1 ⟨u,l⟩
  have Y := (b uy).1 ⟨v,h⟩
  have L := X.2.2 u l
  have H := Y.2.2 v h
  rw [(b ux).2 ⟨u,l⟩,(b uy).2 ⟨v,h⟩]
  have e := sum_short (band_dist (a.band X.2.1) (d.band L) (a.band Y.2.1) (d.band H))
    (split_dist t x y) (a.short X.2.1 Y.2.1)
    (d.short _ ⟨u,L⟩ _ ⟨v,H⟩) dist_nonneg dist_nonneg dist_nonneg
  exact ⟨e.1,fun eq _ _ c k => d.nested (X.2.2 _ c) (Y.2.2 _ k) (e.2 eq)⟩

def FanFilling (K : Complex n) (s : Finset (E n)) :=
  ∀ N : FieldN n, (∀ t ∈ K.faces, s ⊂ t → Installed K N t) →
    ∃ f, FanPanels K s N f

theorem fan_step (fin : K.faces.Finite) (hs : s ∈ K.faces) (bound : s.card ≤ n)
    (a : FanFilling K s) : LinkStep K s := by
  intro N up
  obtain ⟨f,h⟩ := a N up
  exact finish_fan fin hs bound up (fan_local fin hs up h)

theorem full_from_fillings
    (fan : ∀ (m : ℕ) (C : Complex m), C.faces.Finite →
      (∀ t ∈ C.faces, t.card ≤ m) → ∀ s ∈ C.faces, ¬ Thin C s → FanFilling C s)
    (face : ∀ (m : ℕ) (C : Complex m), C.faces.Finite →
      (∀ t ∈ C.faces, t.card ≤ m) → ∀ N, NormalSystem C N → HigherFaces C N) :
    FullStatement := by
  intro m C fin bound
  obtain ⟨N,sys⟩ := normal_recursion fin bound
    (fun s hs z => fan_step fin hs (bound _ hs) (fan _ C fin bound s hs z))
  exact assemble_levels fin bound sys (face _ C fin bound N sys)

end WeakFold.Euclid
end
