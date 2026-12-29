import WeakFold.Geometry.Compatibility

/-!
# Descending induction on the original faces
-/

/-! ## Discrete -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

/-- At most one extra vertex in each coface. No purity assumption. -/
def Thin (K : Complex n) (s : Finset (E n)) :=
  ∀ t ∈ K.faces, s ⊆ t → t.card ≤ s.card + 1

lemma ray_generator (hs : s ∈ K.faces) (a : E n) (hp : p ∈ body s)
    (h : x ∈ Sector s (insert a s)) :
    ∃ r : ℝ, 0 ≤ r ∧ x = r • normal s (a-p) := by
  obtain ⟨m,b,hb,z,hz,r,hr,w⟩ := h
  have ne : (s : Set (E n)).Nonempty := face_ne hs
  unfold body at hz
  rw [Finset.coe_insert,convexHull_insert ne,mem_convexJoin] at hz
  obtain ⟨a',ea,d,hd,z'⟩ := hz
  rw [mem_singleton_iff] at ea
  subst a'
  rw [segment_symm,segment_eq_image'] at z'
  obtain ⟨k,hk,rfl⟩ := z'
  refine ⟨r*k,mul_nonneg hr hk.1,?_⟩
  have e := (normal_fix m).symm.trans (normal_mod w)
  dsimp only at e
  have g := normal_mod (body_sub (s:=s) hd hp)
  have f := normal_mod (body_sub (s:=s) hb hp)
  rw [e,map_smul,map_sub,map_add,map_smul,map_sub,g,f,add_sub_cancel_left,
    map_sub,smul_smul]

lemma one_ray (hs : s ∈ K.faces) (k : t.card ≤ s.card + 1)
    (a : Slot K s t x) (b : Slot K s t y) :
    dist ‖x‖ ‖y‖ = dist x y := by
  by_cases eq : s = t
  · rw [a.apex.mpr eq,b.apex.mpr eq,dist_self,dist_self]
  have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨a.2.1,eq⟩)
  obtain ⟨v,_,rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨a.2.1,show s.card + 1 = t.card by omega⟩
  obtain ⟨p,hp⟩ := face_ne hs
  have pm : p ∈ body s := subset_convexHull ℝ (s : Set (E n)) hp
  obtain ⟨r,hr,rx⟩ := ray_generator hs v pm a.2.2.1
  obtain ⟨q,hq,qy⟩ := ray_generator hs v pm b.2.2.1
  rw [rx,qy,Real.dist_eq,dist_eq_norm,← sub_smul,norm_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hq,
    ← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]

lemma same_ray (hs : s ∈ K.faces) (thin : Thin K s)
    (a : Slot K s t x) (b : Slot K s t y) :
    dist ‖x‖ ‖y‖ = dist x y := by
  exact one_ray hs (thin t a.1 a.2.1) a b

lemma slot_segment (a : Slot K s t x) (b : Slot K s u y)
    (seg : x ∈ segment ℝ 0 y) : t ⊆ u := by
  rw [segment_eq_image'] at seg
  obtain ⟨r,hr,e⟩ := seg
  simp only [sub_zero,zero_add] at e
  exact a.2.2.2 u b.1 b.2.1 (e ▸ sector_scale hr.1 b.2.2.1)

lemma radial_nested (a : Slot K s t x) (b : Slot K s u y)
    (eq : dist ‖x‖ ‖y‖ = dist x y) : t ⊆ u ∨ u ⊆ t := by
  rw [← dist_zero_right x,← dist_zero_right y] at eq
  exact (radial_eq eq).imp (slot_segment a b) (slot_segment b a)

end WeakFold.Euclid
end

/-! ## Centers -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

theorem face_center (hs : s ∈ K.faces) : ∃ p, Carries K s p := by
  obtain ⟨T,b,bt,eb⟩ := frame_exists hs
  have sub : (s : Set (E n)) ⊆ range b := fun x hx => ⟨⟨x,bt hx⟩,eb _⟩
  have aux : ∀ g : Finset (E n), g ⊆ s →
      ∃ p ∈ body s, ∀ i, b i ∈ g → 0 < b.coord i p := by
    intro g
    induction g using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨z,hz⟩ := face_ne hs
      exact ⟨z,subset_convexHull ℝ (s : Set (E n)) hz,by simp⟩
    | @insert a g _ ih =>
      intro h
      obtain ⟨p,hp,pos⟩ := ih ((Finset.subset_insert _ _).trans h)
      have ma : a ∈ body s := subset_convexHull ℝ (s : Set (E n)) (h (Finset.mem_insert_self _ _))
      refine ⟨midpoint ℝ p a,?_,?_⟩
      · rw [midpoint_eq_smul_add,smul_add]
        exact (convex_convexHull ℝ (s : Set (E n))) hp ma (by norm_num) (by norm_num) (by norm_num)
      intro i hi
      rw [AffineMap.map_midpoint,midpoint_eq_smul_add,smul_eq_mul]
      have np := ((bary_body b sub).mp hp).1 i
      have na := ((bary_body b sub).mp ma).1 i
      apply mul_pos (by norm_num)
      rcases Finset.mem_insert.mp hi with e|m
      · rw [← e,b.coord_apply,if_pos rfl]
        linarith
      · exact add_pos_of_pos_of_nonneg (pos i m) na
  obtain ⟨p,hp,h⟩ := aux s (Finset.Subset.refl _)
  refine ⟨p,hs,hp,?_⟩
  intro t ht m a ha
  have e : p ∈ body (s ∩ t) := by
    unfold body
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨hp,m⟩
  obtain ⟨i,rfl⟩ := sub ha
  by_contra z
  have subs := (Finset.coe_subset.mpr (Finset.inter_subset_left s t)).trans sub
  exact (h i ha).ne' (((bary_body b subs).mp e).2 i (fun f => z (Finset.mem_inter.mp f).2))

lemma fan_upward (fin : K.faces.Finite) (hs : s ∈ K.faces) (a : Slot K s t x) :
    ∀ᶠ y in 𝓝 x, ∀ u, Slot K s u y → t ⊆ u := by
  obtain ⟨p,c⟩ := face_center hs
  filter_upwards [fan_change fin c a] with y e
  intro u m
  exact ((e u).mp (by rw [normal_fix m.perp]; exact m)).2.1

lemma thin_chart (fin : K.faces.Finite) (hs : s ∈ K.faces) (thin : Thin K s)
    (a : Slot K s t x) (ne : s ⊂ t) :
    ∀ᶠ y in 𝓝 x, y ∈ Fan K s → y ∈ Dir t := by
  filter_upwards [fan_upward fin hs a] with y hy
  rintro ⟨u,b⟩
  have e := Finset.eq_of_subset_of_card_le (hy u b)
    ((thin _ b.1 b.2.1).trans (Finset.card_lt_card ne))
  rw [e]
  exact b.tangent

end WeakFold.Euclid
end

/-! ## Normal Data -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

/-- A finite distance-preserving cover on a cone. Labels need only be
    assigned on the domain, and no continuity of the labels is required. -/
def PiecesOn (A : Set (E n)) (g : E n → E n) : Prop :=
  ∃ (I : Type) (_ : Finite I) (tag : A → I),
    ∀ x y : A, tag x = tag y → dist (g x) (g y) = dist x.val y.val

/-- The normal block occupies global indices [dim s, dim t). -/
def Band (s t : Finset (E n)) (x : E n) :=
  ∀ i : Fin n, 0 ≤ x i ∧ (x i ≠ 0 ↔ s.card ≤ i.val + 1 ∧ i.val + 1 < t.card)

structure NormalData (K : Complex n) (s : Finset (E n)) (g : E n → E n) : Prop where
  hom : Homogeneous g
  norm : ∀ x ∈ Fan K s, ‖g x‖ = ‖x‖
  short : ShortOn (Fan K s) g
  pieces : PiecesOn (Fan K s) g
  band : ∀ {t x}, Slot K s t x → Band s t (g x)
  nested : ∀ {t u x y}, Slot K s t x → Slot K s u y →
    dist (g x) (g y) = dist x y → t ⊆ u ∨ u ⊆ t

lemma NormalData.origin {g : E n → E n} (h : NormalData K s g) : g 0 = 0 := by
  simpa only [zero_smul] using h.hom 0 0 le_rfl

def rayMap (k : Fin n) (x : E n) := EuclideanSpace.single k ‖x‖

lemma ray_dist (k : Fin n) (x y : E n) :
    dist (rayMap k x) (rayMap k y) = dist ‖x‖ ‖y‖ :=
  EuclideanSpace.dist_single_same _ _ _

theorem discrete_data (fin : K.faces.Finite) (hs : s ∈ K.faces) (thin : Thin K s)
    (k : Fin n) (hk : k.val + 1 = s.card) : NormalData K s (rayMap k) := by
  constructor
  · intro x r hr
    ext i
    simp only [rayMap,PiLp.smul_apply,EuclideanSpace.single_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hr,smul_eq_mul]
    split <;> simp
  · intro x _
    rw [rayMap,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  · intro x _ y _
    rw [ray_dist,Real.dist_eq]
    exact abs_norm_sub_norm_le x y
  · haveI : Finite K.faces := fin
    have f : ∀ v : Fan K s, ∃ i : K.faces, Slot K s i.val v.val := by
      rintro ⟨v,t,h⟩
      exact ⟨⟨t,h.1⟩,h⟩
    choose tag htag using f
    refine ⟨K.faces,inferInstance,tag,?_⟩
    intro x y eq
    rw [ray_dist]
    have hx := htag x
    rw [eq] at hx
    exact same_ray hs thin hx (htag y)
  · intro t x w i
    rw [rayMap,EuclideanSpace.single_apply]
    have a := thin t w.1 w.2.1
    have b := Finset.card_le_card w.2.1
    have eq : x = 0 ↔ t.card = s.card := by
      rw [w.apex]
      exact ⟨fun e => by rw [e],fun e => Finset.eq_of_subset_of_card_le w.2.1 e.le⟩
    split
    · rename_i e
      subst i
      refine ⟨norm_nonneg _,?_⟩
      rw [Ne,norm_eq_zero,eq]
      omega
    · rename_i e
      have ne : i.val ≠ k.val := fun h => e (Fin.ext h)
      exact ⟨le_rfl,fun m => False.elim (m rfl),fun _ => False.elim (ne (by omega))⟩
  · intro t u x y a b h
    rw [ray_dist] at h
    exact radial_nested a b h

/-- The discrete formula works with every previously installed upper map. -/
theorem discrete_compatible (fin : K.faces.Finite) (hs : s ∈ K.faces) (thin : Thin K s)
    (st : s ⊂ t) (g : E n → E n) {h : E n → E n} (H : NormalData K t h) :
    Compatible K s t g h := by
  intro x a
  filter_upwards [thin_chart fin hs thin a st] with y b
  intro m
  rw [normal_kill (b m),tang_fix (b m),H.origin,add_zero]

end WeakFold.Euclid
end

/-! ## Recursion -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

/-- Every installed face owns one map. Its restrictions must use the
    actual maps already selected on all strict cofaces. -/
def Installed (K : Complex n) (N : FieldN n) (s : Finset (E n)) : Prop :=
  NormalData K s (N s) ∧ ∀ t ∈ K.faces, s ⊂ t → Compatible K s t (N s) (N t)

def NormalSystem (K : Complex n) (N : FieldN n) : Prop :=
  ∀ s ∈ K.faces, Installed K N s

/-- The single remaining step of the downward induction. Only faces
    whose links have positive dimension need this construction. -/
def LinkStep (K : Complex n) (s : Finset (E n)) : Prop :=
  ∀ N : FieldN n, (∀ t ∈ K.faces, s ⊂ t → Installed K N t) →
    ∃ g, NormalData K s g ∧ ∀ t ∈ K.faces, s ⊂ t → Compatible K s t g (N t)

theorem thin_step (fin : K.faces.Finite) (hs : s ∈ K.faces) (bound : s.card ≤ n)
    (thin : Thin K s) : LinkStep K s := by
  intro N up
  have pos := Finset.card_pos.mpr (face_ne hs)
  let k : Fin n := ⟨s.card-1,by omega⟩
  exact ⟨rayMap k,discrete_data fin hs thin k (by dsimp [k];omega),
    fun t ht st => discrete_compatible fin hs thin st _ (up t ht st).1⟩

lemma install_layer {P : Finset (E n) → Prop} {k : ℕ} {N : FieldN n}
    (upper : ∀ s ∈ K.faces, P s → ∀ t ∈ K.faces, s ⊂ t → P t)
    (old : ∀ s ∈ K.faces, P s → k < s.card → Installed K N s)
    (step : ∀ s ∈ K.faces, P s → s.card = k → LinkStep K s) :
    ∃ M : FieldN n, (∀ t, k < t.card → M t = N t) ∧
      ∀ s ∈ K.faces, P s → k ≤ s.card → Installed K M s := by
  have ex : ∀ s : Finset (E n), ∃ g : E n → E n, s ∈ K.faces → P s → s.card = k →
      NormalData K s g ∧ ∀ t ∈ K.faces, s ⊂ t → Compatible K s t g (N t) := by
    intro s
    by_cases h : s ∈ K.faces ∧ P s ∧ s.card = k
    · obtain ⟨hs,ps,eq⟩ := h
      obtain ⟨g,good⟩ := step s hs ps eq N (fun t ht st =>
        old t ht (upper s hs ps t ht st) (eq ▸ Finset.card_lt_card st))
      exact ⟨g,fun _ _ _ => good⟩
    · exact ⟨N s,fun a b c => False.elim (h ⟨a,b,c⟩)⟩
  choose G good using ex
  let M : FieldN n := fun t => if t.card = k then G t else N t
  have keep : ∀ t, k < t.card → M t = N t :=
    fun t h => if_neg (ne_of_gt h)
  refine ⟨M,keep,?_⟩
  intro s hs ps sk
  have current : NormalData K s (M s) ∧
      ∀ t ∈ K.faces, s ⊂ t → Compatible K s t (M s) (N t) := by
    rcases eq_or_lt_of_le sk with eq|lt
    · rw [show M s = G s from if_pos eq.symm]
      exact good s hs ps eq.symm
    · rw [keep s lt]
      exact old s hs ps lt
  refine ⟨current.1,?_⟩
  intro t ht st
  rw [keep t (lt_of_le_of_lt sk (Finset.card_lt_card st))]
  exact current.2 t ht st

theorem descend {P : Finset (E n) → Prop}
    (bound : ∀ s ∈ K.faces, s.card ≤ n)
    (upper : ∀ s ∈ K.faces, P s → ∀ t ∈ K.faces, s ⊂ t → P t)
    (step : ∀ s ∈ K.faces, P s → LinkStep K s) :
    ∃ N : FieldN n, ∀ s ∈ K.faces, P s → Installed K N s := by
  have aux : ∀ j : ℕ, ∃ N : FieldN n, ∀ s ∈ K.faces, P s → n < s.card + j → Installed K N s := by
    intro j
    induction j with
    | zero =>
      exact ⟨fun _ _ => 0,fun s hs _ hk => False.elim ((bound s hs).not_lt hk)⟩
    | succ j ih =>
      obtain ⟨N,old⟩ := ih
      have e : ∀ s ∈ K.faces, P s → n-j < s.card → Installed K N s :=
        fun s hs ps h => old s hs ps (by omega)
      obtain ⟨M,_,b⟩ := install_layer upper e (fun s hs ps _ => step s hs ps)
      exact ⟨M,fun s hs ps hk => b s hs ps (by omega)⟩
  obtain ⟨N,b⟩ := aux (n+1)
  exact ⟨N,fun s hs ps => b s hs ps (by omega)⟩

/-- Unconditional simultaneous construction, including lower-dimensional
    maximal faces and all faces with discrete links. -/
theorem discrete_system (fin : K.faces.Finite) (bound : ∀ s ∈ K.faces, s.card ≤ n) :
    ∃ N : FieldN n, ∀ s ∈ K.faces, Thin K s → Installed K N s := by
  apply descend bound _ (fun s hs h => thin_step fin hs (bound s hs) h)
  intro s _ h t _ st u hu tu
  exact (h u hu (st.1.trans tu)).trans (Nat.add_le_add_right (Finset.card_le_card st.1) 1)

theorem normal_recursion (fin : K.faces.Finite) (bound : ∀ s ∈ K.faces, s.card ≤ n)
    (fill : ∀ s ∈ K.faces, ¬ Thin K s → LinkStep K s) :
    ∃ N : FieldN n, NormalSystem K N := by
  have step (s) (hs : s ∈ K.faces) (_ : True) : LinkStep K s := by
    by_cases h : Thin K s
    · exact thin_step fin hs (bound s hs) h
    · exact fill s hs h
  obtain ⟨N,b⟩ := descend (P:=fun _ => True) bound (fun _ _ _ _ _ _ => trivial) step
  exact ⟨N,fun s hs => b s hs trivial⟩

end WeakFold.Euclid
end
