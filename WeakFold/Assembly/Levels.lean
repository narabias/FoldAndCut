import WeakFold.Assembly.Skeleton

/-!
# The base cases and the induction over all faces
-/

/-! ## Edges -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {N : FieldN n} {f : E n → E n} {d : E n → ℝ}

lemma stage_vertex (a : Stage K N 1 f) (m : x ∈ (level K 1).space) : f x = 0 := by
  obtain ⟨s,c⟩ := carries_exists m
  have le : s.card ≤ 1 := c.1.2
  ext i
  exact ((a _ c.1).color x c).after i (by omega)

lemma singleton_body (c : Carries K s p) (eq : s.card = 1) : body s = {p} := by
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp eq
  have b := c.2.1
  simp [body] at b
  simp [body,b]

theorem vertex_stage (fin : K.faces.Finite) (sys : NormalSystem K N) :
    Stage K N 1 (fun _ => 0) := by
  have empty : Stage K N 0 (fun _ => 0) := by
    intro s hs
    have h := Finset.card_pos.mpr (face_ne hs)
    exact False.elim (h.not_le hs.2)
  have fill : ∀ t ∈ K.faces, t.card = 0+1 → ∃ g, FaceFill K N 0 (fun _ => 0) t g := by
    intro t ht ct
    obtain ⟨x,hx⟩ := face_center ht
    have e := singleton_body hx ct
    refine ⟨fun _ => 0,?_,fun _ _ _ _ => by rw [dist_self];exact dist_nonneg,?_,
      fun _ _ => rfl,?_⟩
    · rw [e]
      refine ⟨{x},by simp,?_⟩
      rintro y rfl
      refine ⟨{y},by simp,by simp,by simp,?_⟩
      simp
    · intro _ _ i
      change 0 ≤ (0:ℝ) ∧ ((0:ℝ) ≠ 0 ↔ _)
      simp [ct]
    · intro s st p b
      have v := Finset.card_lt_card st
      have pos := Finset.card_pos.mpr (face_ne b.1)
      omega
  obtain ⟨h,a,_⟩ := raise_stage fin sys empty fill
  intro s hs
  have e : EqOn h (fun _ => 0) (level K 1).space := fun _ m => stage_vertex a m
  have b := a s hs
  refine ⟨transfer_cells b.cells (fun _ m => e (body_space hs m)),
    fun _ _ _ _ => by rw [dist_self];exact dist_nonneg,?_,?_⟩
  · intro x c
    change Band ∅ s (0:E n)
    rw [← stage_vertex a (body_space hs c.2.1)]
    exact b.color _ c
  · intro p c
    filter_upwards [b.germ _ c,foot_chart (level_fin fin 1) c] with x eq m
    intro hx
    have z := eq hx
    rw [stage_vertex a hx,stage_vertex a (body_space hs m.2.1)] at z
    exact z

lemma edge_short (ht : t ∈ K.faces)
    (e : ∀ x ∈ body t, ∀ a, Nearest x t a → d x = dist x a) (i : Fin n) :
    ShortOn (body t) (axis i ∘ d) := by
  have h : ∀ x ∈ body t, ∀ y ∈ body t, d x - d y ≤ dist x y := by
    intro x hx y hy
    obtain ⟨a,ha,ma⟩ := t.exists_min_image (dist x) (face_ne ht)
    obtain ⟨b,hb,mb⟩ := t.exists_min_image (dist y) (face_ne ht)
    rw [e x hx a ⟨ha,ma⟩,e y hy b ⟨hb,mb⟩]
    linarith [ma b hb,dist_triangle x y b]
  intro x hx y hy
  change dist (EuclideanSpace.single i (d x)) (EuclideanSpace.single i (d y)) ≤ _
  rw [EuclideanSpace.dist_single_same,Real.dist_eq,abs_le]
  exact ⟨by linarith [h y hy x hx,dist_comm x y],h x hx y hy⟩

lemma edge_cells (ht : t ∈ K.faces) (b : t.card ≤ 2)
    (e : ∀ x ∈ body t, ∀ a, Nearest x t a → d x = dist x a) (i : Fin n) :
    Cells (body t) (axis i ∘ d) := by
  let j : t → Side K := fun a => ⟨⟨t,ht⟩,a⟩
  let U := fun a : t => region K (j a)
  have ends : ∀ a : t, ∃ x ∈ U a, ∃ y ∈ U a, U a ⊆ segment ℝ x y := by
    intro a
    have m : a.val ∈ U a := ⟨subset_convexHull ℝ (t : Set (E n)) a.property,a.property,
      fun _ _ => by rw [dist_self];exact dist_nonneg⟩
    obtain ⟨q,h⟩ := body_segment b a.property
    apply extremes (region_compact _) ⟨a.val,m⟩ (fun x => dist x a.val)
      (continuous_id.dist continuous_const)
    intro x hx y hy
    exact on_line (h ▸ (show x ∈ body t from hx.1)) (h ▸ (show y ∈ body t from hy.1))
  choose x hx y hy sub using ends
  let W := fun a : t => ({x a,y a} : Set (E n))
  have fw : (⋃ a : t, W a).Finite := finite_iUnion fun _ => (finite_singleton _).insert _
  refine ⟨fw.toFinset,?_,?_⟩
  · intro z hz
    obtain ⟨a,m⟩ := mem_iUnion.mp (fw.mem_toFinset.mp hz)
    rcases (show z = x a ∨ z = y a from m) with rfl|rfl
    · exact (hx a).1
    · exact (hy a).1
  intro z hz
  obtain ⟨a,ha,ma⟩ := t.exists_min_image (dist z) (face_ne ht)
  let l : t := ⟨a,ha⟩
  have m : z ∈ U l := ⟨hz,ha,ma⟩
  have seg : segment ℝ (x l) (y l) ⊆ body t :=
    (convex_convexHull ℝ (t : Set (E n))).segment_subset (hx l).1 (hy l).1
  refine ⟨W l,fun _ h => fw.mem_toFinset.mpr (mem_iUnion.mpr ⟨l,h⟩),?_⟩
  rw [show W l = {x l,y l} from rfl,convexHull_pair]
  refine ⟨sub l m,seg,segment_iso (edge_short ht e i) seg ?_⟩
  obtain ⟨q,h⟩ := body_segment b ha
  change dist (EuclideanSpace.single i (d (x l))) (EuclideanSpace.single i (d (y l))) = _
  rw [EuclideanSpace.dist_single_same,e _ (hx l).1 a (hx l).2,e _ (hy l).1 a (hy l).2]
  exact on_line (h ▸ (show x l ∈ body t from (hx l).1)) (h ▸ (show y l ∈ body t from (hy l).1))

end WeakFold.Euclid
end

/-! ## Edge Fill -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {N : FieldN n} {f : E n → E n}

lemma narrow_vector (a : Band s u x) (b : u.card ≤ 2) (i : Fin n) (hi : i.val = 0) :
    x = axis i ‖x‖ := by
  have e : x = EuclideanSpace.single i (x i) := by
    ext j
    rw [EuclideanSpace.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i h
      have m : j.val ≠ i.val := fun l => h (Fin.ext l)
      exact a.after _ (by omega)
  have l : ‖x‖ = x i := (congrArg norm e).trans (by
    rw [EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg (a i).1])
  rw [l]
  exact e

lemma vertex_nearest (a : p ∈ t) : ∀ᶠ x in 𝓝 p, Nearest x t p := by
  have e : ∀ᶠ x in 𝓝 p, ∀ i : t, dist x p ≤ dist x i.val := by
    apply eventually_all.mpr
    intro i
    by_cases h : p = i.val
    · exact eventually_of_forall (fun x => by rw [h])
    have d : dist p p < dist p i.val := by rw [dist_self];exact dist_pos.mpr h
    have op : IsOpen {x : E n | dist x p < dist x i.val} :=
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    filter_upwards [op.mem_nhds d] with x hx using le_of_lt hx
  filter_upwards [e] with x hx using ⟨a,fun y m => hx ⟨y,m⟩⟩

lemma vertex_in (a : Carries K s p) (c : s.card = 1) : p ∈ s := by
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp c
  have b := a.2.1
  simpa [body] using b

theorem edge_fill (fin : K.faces.Finite) (sys : NormalSystem K N)
    (old : Stage K N 1 f) (ht : t ∈ K.faces) (ct : t.card = 2) (hn : 0 < n) :
    ∃ g, FaceFill K N 1 f t g := by
  let i : Fin n := ⟨0,hn⟩
  have hi : i.val = 0 := rfl
  obtain ⟨d,h⟩ := choose_height (K:=level K 2) (fun _ hs => hs.2)
  have e := h _ ⟨ht,ct.le⟩
  refine ⟨axis i ∘ d,edge_cells ht ct.le e i,?_,?_,?_,?_⟩
  · exact fun x m y l => edge_short ht e i x m.2.1 y l.2.1
  · intro x a
    obtain ⟨q,m,l⟩ := t.exists_min_image (dist x) (face_ne ht)
    have nz : x ≠ q := by
      rintro rfl
      have small := K.down_closed ht (Finset.singleton_subset_iff.mpr m) (Finset.singleton_ne_empty _)
      have inc := a.2.2 _ small (by simp [body])
      have le := Finset.card_le_card inc
      rw [Finset.card_singleton] at le
      omega
    intro j
    simp only [Function.comp_apply,axis,EuclideanSpace.single_apply,e x a.2.1 q ⟨m,l⟩]
    split
    · rename_i z
      subst j
      exact ⟨dist_nonneg,fun _ => by simp [ct,hi],fun _ => (dist_pos.mpr nz).ne'⟩
    · rename_i z
      have ne : j.val ≠ i.val := fun w => z (Fin.ext w)
      exact ⟨le_rfl,fun v => False.elim (v rfl),fun v => False.elim (ne (by omega))⟩
  · rintro x ⟨b,m⟩
    obtain ⟨s,c⟩ := carries_exists m
    have v := small_vertex K c.1.1 c.1.2 c.2.1
    have mx := (SimplicialComplex.vertex_mem_convexHull_iff v ht).mp b
    rw [Function.comp_apply,e x b x (vertex_nearest mx).self_of_nhds,dist_self,stage_vertex old m]
    ext j
    simp [axis,EuclideanSpace.single_apply]
  · intro s st p c
    have l := Finset.card_lt_card st
    have pos := Finset.card_pos.mpr (face_ne c.1)
    have sz : s.card = 1 := by omega
    have pm : p ∈ (level K 1).space := body_space (K:=level K 1) ⟨c.1,sz.le⟩ c.2.1
    filter_upwards [vertex_nearest (st.1 (vertex_in c sz)),foot_chart fin c,carrier_chart fin c]
      with x m ft chart
    intro hx
    have eq : foot s p x = p := by
      have a := ft.2.1
      rwa [singleton_body c sz,mem_singleton_iff] at a
    have w : normal s (x-p) = x-p := by
      rw [foot_sub] at eq
      exact (sub_eq_of_eq_add ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))).symm
    obtain ⟨u,b⟩ := carries_exists (body_space ht hx)
    have le := (Finset.card_le_card (b.2.2 _ ht hx)).trans ct.le
    have a := (chart u).mp b
    have D := (sys s c.1).1
    rw [Function.comp_apply,e x hx p m,eq,stage_vertex old pm,zero_add,
      narrow_vector (D.band a) le i hi,D.norm _ ⟨u,a⟩,w,dist_eq_norm]

end WeakFold.Euclid
end

/-! ## Assembly -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

variable {N : FieldN n} {k : ℕ}

/-- Input supplied to a single higher-dimensional simplex. -/
def Prepared (K : Complex n) (N : FieldN n) (k : ℕ) (f : E n → E n) :=
  Stage K N k f ∧ ShortOn (level K k).space f ∧
  ∀ x ∈ (level K k).space, ∀ y ∈ (level K k).space,
    dist (f x) (f y) = dist x y → OrderedPair (level K k) x y

def HigherFaces (K : Complex n) (N : FieldN n) :=
  ∀ k : ℕ, 2 ≤ k → ∀ f, Prepared K N k f →
    ∀ t ∈ K.faces, t.card = k+1 → ∃ g, FaceFill K N k f t g

theorem edge_stage (fin : K.faces.Finite) (bound : ∀ t ∈ K.faces, t.card ≤ n)
    (sys : NormalSystem K N) : ∃ f, Stage K N 2 f := by
  have v := vertex_stage fin sys
  have l : ∀ t ∈ K.faces, t.card = 1+1 → ∃ g, FaceFill K N 1 (fun _ => 0) t g := by
    intro t ht e
    have := bound t ht
    exact edge_fill fin sys v ht e (by omega)
  obtain ⟨f,h,_⟩ := raise_stage fin sys v l
  exact ⟨f,h⟩

theorem build_levels (fin : K.faces.Finite) (bound : ∀ t ∈ K.faces, t.card ≤ n)
    (sys : NormalSystem K N) (fill : HigherFaces K N) (k : ℕ) :
    ∃ f, Prepared K N (2+k) f := by
  have aux : ∀ j, (∃ f, Stage K N j f) → ∃ f, Prepared K N j f := by
    rintro j ⟨f,h⟩
    exact compress_panels (level_fin fin j) (level_system fin sys j) h
  induction k with
  | zero => exact aux _ (edge_stage fin bound sys)
  | succ k ih =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,e,_⟩ := raise_stage fin sys h.1 (fill _ (by omega) f h)
    exact aux _ ⟨g,e⟩

lemma level_full (b : ∀ t ∈ K.faces, t.card ≤ k) : level K k = K := by
  have e : (level K k).faces = K.faces := Set.ext fun t =>
    ⟨fun h => h.1,fun h => ⟨h,b t h⟩⟩
  exact SimplicialComplex.ext _ _ e

theorem assemble_levels (fin : K.faces.Finite) (bound : ∀ t ∈ K.faces, t.card ≤ n)
    (sys : NormalSystem K N) (fill : HigherFaces K N) : Conclusion K := by
  obtain ⟨f,h⟩ := build_levels fin bound sys fill n
  have a := h.1
  unfold Stage at a
  rw [level_full (K:=K) (k:=2+n) (fun t ht => by have := bound t ht;omega)] at a
  exact panel_finish fin sys a

/-- The two remaining mathematical inputs are explicit: positive-dimensional
    spherical links, and filling one Euclidean face of dimension at least two. -/
theorem section_four (fin : K.faces.Finite) (bound : ∀ t ∈ K.faces, t.card ≤ n)
    (sphere : ∀ s ∈ K.faces, ¬ Thin K s → SphereStep K s)
    (face : ∀ N, NormalSystem K N → HigherFaces K N) : Conclusion K := by
  obtain ⟨N,sys⟩ := sphere_recursion fin bound sphere
  exact assemble_levels fin bound sys (face N sys)

theorem graph_via_recursion (fin : K.faces.Finite) (bound : ∀ t ∈ K.faces, t.card ≤ n)
    (graph : Graph K) : Conclusion K := by
  apply section_four fin bound
  · intro s hs nt
    exfalso
    apply nt
    intro t ht _
    have pos := Finset.card_pos.mpr (face_ne hs)
    have := graph t ht
    omega
  · intro _ _ k l _ _ t ht eq
    have := graph t ht
    omega

theorem full_from_section_four
    (sphere : ∀ (m : ℕ) (C : Complex m), C.faces.Finite →
      (∀ t ∈ C.faces, t.card ≤ m) → ∀ s ∈ C.faces, ¬ Thin C s → SphereStep C s)
    (face : ∀ (m : ℕ) (C : Complex m), C.faces.Finite →
      (∀ t ∈ C.faces, t.card ≤ m) → ∀ N, NormalSystem C N → HigherFaces C N) :
    FullStatement := by
  intro m C fin bound
  exact section_four fin bound (sphere m C fin bound) (face m C fin bound)

end WeakFold.Euclid
end
