import WeakFold.Normal.Links

/-!
# Local product estimates and preservation under compression
-/

/-! ## Collar -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

def Collar (K : Complex n) (s t : Finset (E n)) : Set (E n) :=
  {v ∈ Fan K s | Slot K s t (tang t v) ∧ ∀ u, Slot K s u v → Slot K t u (normal t v)}

lemma collar_near (fin : K.faces.Finite) (hs : s ∈ K.faces) (w : Slot K s t x) :
    ∀ᶠ v in 𝓝 x, v ∈ Fan K s → v ∈ Collar K s t := by
  obtain ⟨p,c⟩ := face_center hs
  filter_upwards [tang_chart fin c w,fan_change fin c w] with v a b
  rintro ⟨u,hu⟩
  exact ⟨⟨u,hu⟩,a hu.perp,fun i hi => (b i).mp (by rw [normal_fix hi.perp]; exact hi)⟩

lemma collar_normal (a : x ∈ Collar K s t) : normal t x ∈ Fan K t := by
  obtain ⟨u,b⟩ := a.1
  exact ⟨u,a.2.2 u b⟩

def bud (i : Fin n) (t : Finset (E n)) (h : E n → E n) (x : E n) :=
  rayMap i (tang t x) + h (normal t x)

lemma bud_hom (i : Fin n) (t : Finset (E n)) {h : E n → E n} (hom : Homogeneous h) :
    Homogeneous (bud i t h) := by
  intro x r hr
  rw [bud,map_smul,map_smul,ray_hom i _ _ hr,hom _ _ hr,← smul_add,bud]

lemma bud_product (i : Fin n) (t : Finset (E n)) {h : E n → E n} (o : h 0 = 0)
    (x : E n) : bud i t h x = bud i t h (tang t x) + h (normal t x) := by
  simp only [bud,normal_kill (tang_mem t x),tang_fix (tang_mem t x),o,add_zero]

variable {i : Fin n} {h : E n → E n}

lemma collar_first (step : s.card + 1 = t.card) (hi : i.val + 1 = s.card)
    (a : x ∈ Collar K s t) : Band s t (rayMap i (tang t x)) := by
  apply first_band step i hi
  intro e
  have w := a.2.1.apex.mp e
  subst t
  omega

lemma bud_band (step : s.card + 1 = t.card) (hi : i.val + 1 = s.card)
    (H : NormalData K t h) (a : x ∈ Collar K s t) (b : Slot K s u x) :
    Band s u (bud i t h x) := by
  have w := a.2.2 _ b
  exact (collar_first step hi a).join (H.band w) a.2.1.2.1 w.2.1

lemma bud_norm (step : s.card + 1 = t.card) (hi : i.val + 1 = s.card)
    (H : NormalData K t h) (a : x ∈ Collar K s t) : ‖bud i t h x‖ = ‖x‖ := by
  obtain ⟨u,b⟩ := a.1
  have e := (collar_first step hi a).norm (H.band (a.2.2 _ b))
  rw [ray_norm,H.norm _ (collar_normal a)] at e
  exact sum_iso e (split_sq t x) (norm_nonneg _) (norm_nonneg _)

lemma bud_dist (hs : s ∈ K.faces) (step : s.card + 1 = t.card) (hi : i.val + 1 = s.card)
    (H : NormalData K t h) (a : x ∈ Collar K s t) (b : y ∈ Collar K s t) :
    dist (bud i t h x) (bud i t h y)^2 =
      dist (tang t x) (tang t y)^2 + dist (h (normal t x)) (h (normal t y))^2 := by
  obtain ⟨u,m⟩ := a.1
  obtain ⟨v,l⟩ := b.1
  rw [bud,bud,band_dist (collar_first step hi a) (H.band (a.2.2 _ m))
    (collar_first step hi b) (H.band (b.2.2 _ l)),ray_dist,one_ray hs step.ge a.2.1 b.2.1]

theorem bud_metric (hs : s ∈ K.faces) (step : s.card + 1 = t.card) (hi : i.val + 1 = s.card)
    (H : NormalData K t h) (a : x ∈ Collar K s t) (b : y ∈ Collar K s t) :
    dist (bud i t h x) (bud i t h y) ≤ dist x y ∧
    (dist (bud i t h x) (bud i t h y) = dist x y →
      ∀ u v, Slot K s u x → Slot K s v y → u ⊆ v ∨ v ⊆ u) := by
  have e := sum_short (bud_dist hs step hi H a b) (split_dist t x y)
    le_rfl (H.short _ (collar_normal a) _ (collar_normal b)) dist_nonneg dist_nonneg dist_nonneg
  exact ⟨e.1,fun eq u v m l => H.nested (a.2.2 u m) (b.2.2 v l) (e.2 eq)⟩

theorem bud_pieces (hs : s ∈ K.faces) (step : s.card + 1 = t.card) (hi : i.val + 1 = s.card)
    (H : NormalData K t h) : PiecesOn (Collar K s t) (bud i t h) := by
  obtain ⟨I,fi,tag,same⟩ := H.pieces
  let v : Collar K s t → Fan K t := fun x => ⟨normal t x.val,collar_normal x.property⟩
  refine ⟨I,fi,tag ∘ v,?_⟩
  intro x y eq
  have e := bud_dist hs step hi H x.property y.property
  have d : dist (h (normal t x.val)) (h (normal t y.val)) =
      dist (normal t x.val) (normal t y.val) := same (v x) (v y) eq
  rw [d] at e
  exact sum_iso e (split_dist t _ _) dist_nonneg dist_nonneg

end WeakFold.Euclid
end

/-! ## Panel -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

lemma body_space (ht : t ∈ K.faces) : body t ⊆ K.space :=
  fun _ hx => SimplicialComplex.mem_space_iff.mpr ⟨t,ht,hx⟩

lemma common_stays (ht : t ∈ K.faces) (hx : x ∈ body t) (hy : y ∈ body t) : Stays K x y := by
  intro r
  exact body_space ht ((convex_convexHull ℝ (t : Set (E n))) hx hy
    (sub_nonneg.mpr r.property.2.le) r.property.1.le (sub_add_cancel 1 _))

lemma carries_stays (a : Carries K s x) (b : Carries K t y) (cmp : s ⊆ t ∨ t ⊆ s) :
    Stays K x y := by
  rcases cmp with h|h
  · exact common_stays b.1 (body_mono h a.2.1) b.2.1
  · exact common_stays a.1 a.2.1 (body_mono h b.2.1)

lemma band_flag (a : Carries K s x) (b : Band ∅ s y) (j : ℕ) (hj : j < n) :
    Flag j y ↔ Skel K j x := by
  rw [a.skeleton]
  constructor
  · intro h
    by_contra! z
    exact ((b ⟨j,hj⟩).2.mpr ⟨Nat.zero_le _,z⟩) (h _ le_rfl)
  · exact fun h i hi => b.after i (h.trans (Nat.add_le_add_right hi 1))

lemma foot_dist (s : Finset (E n)) (p x y : E n) :
    dist x y^2 = dist (foot s p x) (foot s p y)^2 +
      dist (normal s (x-p)) (normal s (y-p))^2 := by
  unfold foot
  rw [dist_add_left,← split_dist,dist_sub_right]

variable {f : E n → E n} {N : FieldN n}

def Stratum (K : Complex n) (s : Finset (E n)) := {p | Carries K s p}

/-- Facewise requirements. The metric hypothesis only compares points
    in a single relative interior. There is no cross-face assumption. -/
structure Panel (K : Complex n) (s : Finset (E n)) (f g : E n → E n) : Prop where
  cells : Cells (body s) f
  short : ShortOn (Stratum K s) f
  color : ∀ x, Carries K s x → Band ∅ s (f x)
  germ : ∀ x, Carries K s x → ProductAt K s x f g

def Ready (K : Complex n) (s : Finset (E n)) (p x : E n) (f g : E n → E n) :=
  Carries K s (foot s p x) ∧
  (∀ t, Carries K t x ↔ Slot K s t (normal s (x-p))) ∧
  (x ∈ K.space → f x = f (foot s p x) + g (normal s (x-p)))

lemma panel_near {g : E n → E n} (fin : K.faces.Finite) (a : Carries K s p)
    (h : Panel K s f g) : ∀ᶠ x in 𝓝 p, Ready K s p x f g :=
  (foot_chart fin a).and ((carrier_chart fin a).and (h.germ _ a))

theorem panel_metric {g : E n → E n} (h : Panel K s f g) (d : NormalData K s g)
    (a : Ready K s p x f g) (b : Ready K s p y f g)
    (hx : x ∈ K.space) (hy : y ∈ K.space) :
    dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → Stays K x y) := by
  obtain ⟨t,mt⟩ := carries_exists hx
  obtain ⟨u,mu⟩ := carries_exists hy
  have e := (a.2.1 t).mp mt
  have l := (b.2.1 u).mp mu
  rw [a.2.2 hx,b.2.2 hy]
  have q := sum_short (band_dist (h.color _ a.1) (d.band e) (h.color _ b.1) (d.band l))
    (foot_dist s p x y) (h.short _ a.1 _ b.1) (d.short _ ⟨t,e⟩ _ ⟨u,l⟩)
    dist_nonneg dist_nonneg dist_nonneg
  exact ⟨q.1,fun eq => carries_stays mt mu (d.nested e l (q.2 eq))⟩

theorem panel_finish (fin : K.faces.Finite) (sys : NormalSystem K N)
    (pan : ∀ s ∈ K.faces, Panel K s f (N s)) : Conclusion K := by
  have cells : Cells K.space f := by
    haveI : Finite K.faces := fin
    apply cells_glue (fun s : K.faces => body s.val) (fun s => body_space s.property)
    · intro x hx
      obtain ⟨s,a⟩ := carries_exists hx
      exact ⟨⟨s,a.1⟩,a.2.1⟩
    · exact fun s => (pan _ s.property).cells
  have near : ∀ p ∈ K.space, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ K.space, x ∈ U → ∀ y ∈ K.space, y ∈ U →
        dist (f x) (f y) ≤ dist x y ∧ (dist (f x) (f y) = dist x y → Stays K x y) := by
    intro p hp
    obtain ⟨s,a⟩ := carries_exists hp
    have h := pan _ a.1
    obtain ⟨U,b,op,m⟩ := mem_nhds_iff.mp (panel_near fin a h)
    exact ⟨U,op,m,fun _ hx ux _ hy uy => panel_metric h (sys _ a.1).1 (b ux) (b uy) hx hy⟩
  apply local_finish fin
  refine ⟨f,cells,?_,?_,?_,near⟩
  · intro x hx
    obtain ⟨U,op,m,b⟩ := near x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hd,sub⟩ := Metric.isOpen_iff.mp op x m
    refine ⟨min δ ε,lt_min hd he,?_⟩
    intro y hy d
    exact lt_of_le_of_lt (b y hy (sub (lt_min_iff.mp d).1) x hx m).1 (lt_min_iff.mp d).2
  · intro x hx i
    obtain ⟨s,a⟩ := carries_exists hx
    exact ((pan _ a.1).color x a i).1
  · intro x hx
    obtain ⟨s,a⟩ := carries_exists hx
    exact band_flag a ((pan _ a.1).color x a)

end WeakFold.Euclid
end

/-! ## Keep -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {P : E n → E n} {R r : ℝ}

lemma SmallFold.band (a : SmallFold n R r P) (b : Box R x) (h : Band s t x) :
    Band s t (P x) := by
  intro i
  obtain ⟨p,q⟩ := a.2.2 _ b
  exact ⟨(p i).1,(not_congr (q i).1).trans (h i).2⟩

/-- Even without assuming coordinate independence, shortness forces
    the head to remain unchanged when the small tail is preserved. -/
lemma SmallFold.product (a : SmallFold n R r P) (b : Box R x) (d : Box R (x+y))
    (h : Band ∅ s x) (k : Band s t y) (small : ‖y‖ < r) :
    P (x+y) = P x + y := by
  let z := P (x+y) - y
  have hz : Band ∅ s z := by
    intro i
    change 0 ≤ P (x+y) i - y i ∧ (P (x+y) i - y i ≠ 0 ↔ _)
    rcases lt_or_ge (i.val+1) s.card with l|l
    · have e := k.before i l
      have w := (a.2.2 _ d).2 i
      have f : (x+y) i = x i := by change x i + y i = _;rw [e,add_zero]
      rw [e,sub_zero]
      exact ⟨((a.2.2 _ d).1 i).1,(not_congr (w.1.trans (iff_of_eq (congrArg (· = 0) f)))).trans (h i).2⟩
    · have e : (x+y) i = y i := by change x i + y i = _;rw [h.after i l,zero_add]
      have u : y i ≤ ‖y‖ := by
        apply by_sq _ (norm_nonneg _)
        rw [← dist_zero_right y,d2]
        simpa using (Finset.single_le_sum (f:=fun j => (y j - (0:E n) j)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      rw [((a.2.2 _ d).2 i).2 (e.symm ▸ u.trans small.le),e,sub_self]
      exact ⟨le_rfl,fun v => False.elim (v rfl),fun v => False.elim (l.not_lt v.2)⟩
  have z0 : Band s s (0:E n) := by
    intro i
    change 0 ≤ (0:ℝ) ∧ ((0:ℝ) ≠ 0 ↔ _)
    simp
  have eq := band_dist hz k (a.band b h) z0
  have f : z + y = P (x+y) := sub_add_cancel _ _
  rw [f,add_zero,dist_zero_right] at eq
  have le := pow_le_pow_left dist_nonneg (a.2.1 (x+y) x) 2
  rw [eq,dist_eq_norm (x+y) x,add_sub_cancel_left] at le
  have e : z = P x := dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=z) (y:=P x)])
  rw [← e,f]

lemma keep_germ {g f : E n → E n} {A : Set (E n)}
    (fin : K.faces.Finite) (a : SmallFold n R r P) (hr : 0 < r)
    (bound : ∀ x ∈ A, Box R (f x)) (sub : A ⊆ K.space)
    (c : Carries K s p) (inc : body s ⊆ A) (d : NormalData K s g)
    (color : ∀ x, Carries K s x → Band ∅ s (f x))
    (e : ∀ᶠ x in 𝓝 p, x ∈ A → f x = f (foot s p x) + g (normal s (x-p))) :
    ∀ᶠ x in 𝓝 p, x ∈ A →
      (P ∘ f) x = (P ∘ f) (foot s p x) + g (normal s (x-p)) := by
  have lim : Continuous (fun x => ‖normal s (x-p)‖) :=
    ((normal s).continuous.comp (continuous_id.sub continuous_const)).norm
  have pos : ‖normal s (p-p)‖ < r := by simpa using hr
  filter_upwards [foot_chart fin c,carrier_chart fin c,e,(lim.tendsto p).eventually
    (gt_mem_nhds pos)] with x m h eq sm
  intro hx
  obtain ⟨t,mt⟩ := carries_exists (sub hx)
  have v := (h t).mp mt
  simp only [Function.comp_apply,eq hx]
  apply a.product (bound _ (inc m.2.1)) _ (color _ m) (d.band v)
  · rw [d.norm _ ⟨t,v⟩]
    exact sm
  · rw [← eq hx]
    exact bound _ hx

end WeakFold.Euclid
end
