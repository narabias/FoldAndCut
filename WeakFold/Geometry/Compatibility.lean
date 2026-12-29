import WeakFold.Geometry.Sectors

/-!
# Nested normal and affine products
-/

/-! ## Transport -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

def foot (s : Finset (E n)) (p x : E n) := p + tang s (x-p)

lemma foot_sub (s : Finset (E n)) (p x : E n) :
    foot s p x = x - normal s (x-p) := by
  unfold foot
  have e := split_vec s (x-p)
  rw [← sub_eq_of_eq_add e]
  abel

lemma foot_fixed (hp : p ∈ body s) (hx : x ∈ body s) : foot s p x = x := by
  rw [foot_sub,normal_kill (body_sub hx hp),sub_zero]

lemma foot_lim (hp : p ∈ body s) (hx : x ∈ body s) :
    Tendsto (foot s p) (𝓝 x) (𝓝 x) := by
  have a : Continuous (foot s p) :=
    continuous_const.add ((tang s).continuous.comp (continuous_id.sub continuous_const))
  simpa only [foot_fixed hp hx] using (a.tendsto x)

lemma foot_base (hp : p ∈ body s) (hx : x ∈ body s) (y : E n) :
    normal s (y-p) = normal s (y-x) := by
  apply normal_mod
  rw [sub_sub_sub_cancel_left]
  exact body_sub hx hp

lemma foot_nested (st : s ⊆ t) (p y : E n) :
    foot s p (foot t p y) = foot s p y ∧
    normal s (foot t p y - p) = tang t (normal s (y-p)) := by
  have e : normal s (foot t p y - p) = normal s (y-p) - normal t (y-p) := by
    rw [foot_sub,sub_right_comm,map_sub,normal_reverse st]
  constructor
  · rw [foot_sub s,e,foot_sub t,foot_sub s]
    abel
  · rw [e]
    have h := split_vec t (normal s (y-p))
    rw [normal_nested st] at h
    exact sub_eq_of_eq_add h

lemma foot_chart (fin : K.faces.Finite) (c : Carries K s p) :
    ∀ᶠ x in 𝓝 p, Carries K s (foot s p x) := by
  have lim := foot_lim c.2.1 c.2.1
  filter_upwards [lim.eventually (carrier_chart fin c)] with x e
  rw [e,foot,add_sub_cancel_left,normal_kill (tang_mem s _)]
  simpa only [sub_self,map_zero] using ((carrier_chart fin c).self_of_nhds s).mp c

abbrev FieldN (n : ℕ) := Finset (E n) → E n → E n

/-- Local product of two normal maps in shared ambient coordinates. -/
def Compatible (K : Complex n) (s t : Finset (E n)) (g h : E n → E n) :=
  ∀ w, Slot K s t w → ∀ᶠ v in 𝓝 w, v ∈ Fan K s →
    g v = g (tang t v) + h (normal t v)

/-- Product germ for the Euclidean assembly. -/
def ProductAt (K : Complex n) (s : Finset (E n)) (p : E n) (f g : E n → E n) :=
  ∀ᶠ y in 𝓝 p, y ∈ K.space →
    f y = f (foot s p y) + g (normal s (y-p))

/-- Formula (3) transports (4) to *every* incident face met in a
    sufficiently small open neighborhood. No choice of a subdivision. -/
theorem inherit_product (fin : K.faces.Finite) (c : Carries K s p)
    {f : E n → E n} {N : FieldN n} (prod : ProductAt K s p f (N s))
    (comp : ∀ t ∈ K.faces, s ⊂ t → Compatible K s t (N s) (N t)) :
    ∀ᶠ x in 𝓝 p, ∀ t, Carries K t x → ProductAt K t x f (N t) := by
  filter_upwards [(carrier_chart fin c).eventually_nhds,Eventually.eventually_nhds prod]
    with x ch pr
  intro t h
  have w := (ch.self_of_nhds t).mp h
  have hp := body_mono w.2.1 c.2.1
  have base (y : E n) : foot t x y = foot t p y := by
    rw [foot_sub,foot_sub,foot_base hp h.2.1]
  by_cases eq : s = t
  · subst t
    filter_upwards [pr] with y a
    rw [base,← foot_base hp h.2.1]
    exact a
  have split := comp t h.1 (Finset.ssubset_iff_subset_ne.mpr ⟨w.2.1,eq⟩) _ w
  have lim : Tendsto (fun y => normal s (y-p)) (𝓝 x) (𝓝 (normal s (x-p))) :=
    ((normal s).continuous.comp (continuous_id.sub continuous_const) :
      Continuous (fun y => normal s (y-p))).tendsto x
  have ft := foot_lim hp h.2.1
  filter_upwards [ch,pr,lim.eventually split,ft.eventually pr,foot_chart fin h]
    with y a b d e k
  intro m
  obtain ⟨u,hu⟩ := carries_exists m
  have vf : normal s (y-p) ∈ Fan K s := ⟨u,(a u).mp hu⟩
  rw [base] at k
  have mk : foot t p y ∈ K.space := SimplicialComplex.mem_space_iff.mpr ⟨t,k.1,k.2.1⟩
  obtain ⟨aa,bb⟩ := foot_nested w.2.1 p y
  rw [base,← foot_base hp h.2.1,b m,d vf,normal_nested w.2.1,e mk,aa,bb,add_assoc]

end WeakFold.Euclid
end

/-! ## Nested -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

lemma face_ne (hs : s ∈ K.faces) : s.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (fun e => K.not_empty_mem (e ▸ hs))

lemma slot_zero (hs : s ∈ K.faces) : Slot K s s 0 := by
  obtain ⟨a,ha⟩ := face_ne hs
  have h : a ∈ body s := subset_convexHull ℝ (s : Set (E n)) ha
  have v := Wedge.of_body h h
  rw [sub_self] at v
  exact ⟨hs,Finset.Subset.refl _,⟨zero_mem _,v⟩,fun _ _ a _ => a⟩

lemma tang_perp (st : s ⊆ t) (hx : x ∈ (Dir s)ᗮ) : tang t x ∈ (Dir s)ᗮ := by
  rw [← sub_eq_of_eq_add (split_vec t x)]
  exact (Dir s)ᗮ.sub_mem hx (Submodule.orthogonal_le (dir_mono st) (normal_mem t x))

lemma tang_chart (fin : K.faces.Finite) (c : Carries K s p) (w : Slot K s t x) :
    ∀ᶠ v in 𝓝 x, v ∈ (Dir s)ᗮ → Slot K s t (tang t v) := by
  have lim : Tendsto (tang t) (𝓝 x) (𝓝 x) := by
    simpa only [tang_fix w.tangent] using (tang t).continuous.tendsto x
  filter_upwards [lim.eventually (fan_change fin c w)] with v hv
  intro m
  have e := hv t
  rw [normal_fix (tang_perp w.2.1 m),normal_kill (tang_mem _ _)] at e
  exact e.mpr (slot_zero w.1)

lemma tang_nested (st : s ⊆ t) (v : E n) :
    tang s (tang t v) = tang s v ∧ normal s (tang t v) = tang t (normal s v) := by
  simpa only [foot,sub_zero,zero_add] using foot_nested st (0:E n) v

def NormalAt (K : Complex n) (s t : Finset (E n)) (x : E n) (g h : E n → E n) :=
  ∀ᶠ v in 𝓝 x, v ∈ Fan K s → g v = g (tang t v) + h (normal t v)

/-- Elimination of an intermediate face in the normal recursion.
    Only the two successive product laws are used, not the direct one. -/
theorem inherit_normal (fin : K.faces.Finite) (c : Carries K s p)
    {N : FieldN n} (w : Slot K s t x) (prod : NormalAt K s t x (N s) (N t))
    (comp : ∀ u ∈ K.faces, t ⊂ u → Compatible K t u (N t) (N u)) :
    ∀ᶠ y in 𝓝 x, ∀ u, Slot K s u y → NormalAt K s u y (N s) (N u) := by
  filter_upwards [(fan_change fin c w).eventually_nhds,Eventually.eventually_nhds prod]
    with y ch pr
  intro u a
  have b := ch.self_of_nhds u
  rw [normal_fix a.perp] at b
  have d := b.mp a
  by_cases eq : t = u
  · subst u
    exact pr
  have z := comp u a.1 (Finset.ssubset_iff_subset_ne.mpr ⟨d.2.1,eq⟩) _ d
  have lim := (normal t).continuous.tendsto y
  have lt : Tendsto (tang u) (𝓝 y) (𝓝 y) := by
    simpa only [tang_fix a.tangent] using (tang u).continuous.tendsto y
  filter_upwards [ch,pr,lim.eventually z,lt.eventually pr,tang_chart fin c a]
    with v e f g h k
  intro m
  obtain ⟨i,mi⟩ := m
  have e' := e i
  rw [normal_fix mi.perp] at e'
  have mv : normal t v ∈ Fan K t := ⟨i,e'.mp mi⟩
  obtain ⟨aa,bb⟩ := tang_nested d.2.1 v
  rw [f ⟨i,mi⟩,g mv,normal_nested d.2.1,h ⟨u,k mi.perp⟩,aa,bb,add_assoc]

end WeakFold.Euclid
end
