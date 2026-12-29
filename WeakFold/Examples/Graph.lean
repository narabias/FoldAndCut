import WeakFold.Compression.Euclidean
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# A direct construction for straight-line graphs
-/

/-! ## Graph -/

noncomputable section
open Set Geometry
open scoped Classical
namespace WeakFold.Euclid
variable {n : ℕ} {K : Complex n}
def Graph (K : Complex n) := ∀ σ ∈ K.faces, σ.card ≤ 2

def body (s : Finset (E n)) := convexHull ℝ (s : Set (E n))

lemma small_vertex (K : Complex n) {s : Finset (E n)} {x : E n}
    (hs : s ∈ K.faces) (hc : s.card ≤ 1) (hx : x ∈ body s) : x ∈ K.vertices := by
  have hn : s ≠ ∅ := fun h => K.not_empty_mem (h ▸ hs)
  have e := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr hn)))
  obtain ⟨a,rfl⟩ := e
  simp [body] at hx
  subst x; exact hs

lemma unique_edge (kg : Graph K) {s t : Finset (E n)} {x : E n}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hx : x ∈ body s) (hy : x ∈ body t) (nv : x ∉ K.vertices) : s = t := by
  have h : x ∈ body (s ∩ t) := by
    unfold body
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨hx,hy⟩
  have hn : s ∩ t ≠ ∅ := by
    intro eq
    rw [eq] at h
    simp [body] at h
  have hc : 2 ≤ (s ∩ t).card := by
    by_contra! he
    exact nv (small_vertex K (K.down_closed hs (Finset.inter_subset_left s t) hn)
      (by omega) h)
  exact (Finset.eq_of_subset_of_card_le (Finset.inter_subset_left s t)
    ((kg s hs).trans hc)).symm.trans
      (Finset.eq_of_subset_of_card_le (Finset.inter_subset_right s t) ((kg t ht).trans hc))

def Nearest (x : E n) (s : Finset (E n)) (a : E n) :=
  a ∈ s ∧ ∀ b ∈ s, dist x a ≤ dist x b

lemma choose_height (kg : Graph K) :
    ∃ d : E n → ℝ, ∀ s ∈ K.faces, ∀ x ∈ body s, ∀ a, Nearest x s a → d x = dist x a := by
  classical
  suffices H : ∀ x : E n, ∃ r : ℝ, ∀ s ∈ K.faces, x ∈ body s →
      ∀ a, Nearest x s a → r = dist x a by
    choose d H using H
    exact ⟨d,fun s hs x hx => H x s hs hx⟩
  intro x
  by_cases v : x ∈ K.vertices
  · refine ⟨0,?_⟩
    intro s hs hx a ha
    have le := ha.2 x ((SimplicialComplex.vertex_mem_convexHull_iff v hs).mp hx)
    rw [dist_self] at le
    exact le_antisymm dist_nonneg le
  by_cases p : x ∈ K.space
  · obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp p
    obtain ⟨a,ha,H⟩ := s.exists_min_image (dist x) (Finset.nonempty_iff_ne_empty.mpr
      (fun e => K.not_empty_mem (e ▸ hs)))
    refine ⟨dist x a,?_⟩
    intro t ht hy b hb
    have eq := unique_edge kg hs ht hx hy v
    subst t
    exact le_antisymm (H b hb.1) (hb.2 a ha)
  · exact ⟨0,fun s hs hx => False.elim (p (SimplicialComplex.convexHull_subset_space hs hx))⟩

abbrev Side (K : Complex n) := Σ s : K.faces, (s.val : Finset (E n))

def region (K : Complex n) (i : Side K) :=
  {x | x ∈ body i.1.val ∧ Nearest x i.1.val i.2.val}

lemma region_compact (i : Side K) : IsCompact (region K i) := by
  have e : region K i = body i.1.val ∩
      ⋂ b ∈ i.1.val, {x | dist x i.2.val ≤ dist x b} := by
    ext x
    simp [region,Nearest,i.2.property]
  rw [e]
  exact i.1.val.finite_toSet.isCompact_convexHull.inter_right
    (isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

lemma in_region {x : E n} (hx : x ∈ K.space) : ∃ i : Side K, x ∈ region K i := by
  obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨a,ha,H⟩ := s.exists_min_image (dist x) (Finset.nonempty_iff_ne_empty.mpr
      (fun e => K.not_empty_mem (e ▸ hs)))
  exact ⟨⟨⟨s,hs⟩,⟨a,ha⟩⟩,hx,ha,H⟩

lemma Side.inK {x : E n} {i : Side K} (hx : x ∈ region K i) : x ∈ K.space :=
  SimplicialComplex.convexHull_subset_space i.1.property hx.1

lemma region_vertex {p : E n} (v : p ∈ K.vertices) {i : Side K} (h : p ∈ region K i) :
    p = i.2.val := by
  have le := h.2.2 p ((SimplicialComplex.vertex_mem_convexHull_iff v i.1.property).mp h.1)
  rw [dist_self] at le
  exact dist_eq_zero.mp (le_antisymm le dist_nonneg)

lemma body_segment {s : Finset (E n)} (h : s.card ≤ 2) {a : E n} (ha : a ∈ s) :
    ∃ b, body s = segment ℝ a b := by
  by_cases hc : s.card = 2
  · obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨v,by simp [body,convexHull_pair]⟩
    · exact ⟨u,by simp [body,convexHull_pair,segment_symm ℝ u]⟩
  · have hp := Finset.card_pos.mpr ⟨a,ha⟩
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    simp only [Finset.mem_singleton] at ha
    subst a
    exact ⟨u,by simp [body]⟩

lemma on_line {a b x y : E n} (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    dist (dist x a) (dist y a) = dist x y := by
  rw [segment_eq_image'] at hx hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  dsimp only
  rw [add_comm a, add_comm a,Real.dist_eq]
  rcases wbtw_or_wbtw_smul_vadd_of_nonneg a (b-a) hs.1 ht.1 with h|h
  · have H := h.dist_add_dist
    simp only [vadd_eq_add] at H
    rw [dist_comm a, dist_comm a] at H
    rw [abs_eq_max_neg,max_eq_right] <;> linarith [dist_nonneg (x:=s • (b-a)+a) (y:=t • (b-a)+a)]
  · have H := h.dist_add_dist
    simp only [vadd_eq_add] at H
    rw [dist_comm a, dist_comm a,dist_comm (t • (b-a)+a) (s • (b-a)+a)] at H
    rw [abs_eq_max_neg,max_eq_left] <;> linarith [dist_nonneg (x:=s • (b-a)+a) (y:=t • (b-a)+a)]

lemma side_finite (h : K.faces.Finite) : Finite (Side K) := by
  haveI : Finite K.faces := h
  unfold Side
  infer_instance

def Height (K : Complex n) (d : E n → ℝ) :=
  ∀ i : Side K, ∀ x ∈ region K i, d x = dist x i.2.val

def Together (K : Complex n) (x y : E n) :=
  ∃ s ∈ K.faces, x ∈ body s ∧ y ∈ body s

lemma radial_eq {a x y : E n} (e : dist (dist x a) (dist y a) = dist x y) :
    x ∈ segment ℝ a y ∨ y ∈ segment ℝ a x := by
  rw [Real.dist_eq] at e
  rcases le_total (dist x a) (dist y a) with h|h
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at e
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff,dist_comm a x,dist_comm a y]
    linarith
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at e
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff,dist_comm a x,dist_comm a y,dist_comm y x]
    linarith

lemma nearby {d : E n → ℝ} (D : Height K d) (kg : Graph K) (fin : K.faces.Finite)
    (p : E n) :
    ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ∀ x ∈ K.space, x ∈ U → ∀ y ∈ K.space, y ∈ U →
      dist (d x) (d y) ≤ dist x y ∧ (dist (d x) (d y) = dist x y → Together K x y) := by
  haveI : Finite (Side K) := side_finite fin
  let V := ⋃ i : {i : Side K // p ∉ region K i}, region K i.val
  have vc : IsClosed V := isClosed_iUnion_of_finite (fun i => (region_compact i.val).isClosed)
  have guard : ∀ x ∈ Vᶜ, ∀ i, x ∈ region K i → p ∈ region K i := by
    intro x hx i hi
    by_contra hp
    exact hx (mem_iUnion.mpr ⟨⟨i,hp⟩,hi⟩)
  refine ⟨Vᶜ,vc.isOpen_compl,?_,?_⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact i.property hi
  intro x hx ux y hy uy
  obtain ⟨i,xi⟩ := in_region hx
  obtain ⟨j,yj⟩ := in_region hy
  have pi := guard x ux i xi
  have pj := guard y uy j yj
  rw [D i x xi,D j y yj]
  by_cases vp : p ∈ K.vertices
  · rw [← region_vertex vp pi,← region_vertex vp pj]
    refine ⟨?_,?_⟩
    · rw [Real.dist_eq,abs_le]
      constructor <;> linarith [dist_triangle x y p,dist_triangle y x p,dist_comm y x]
    · intro eq
      rcases radial_eq eq with h|h
      · exact ⟨_,j.1.property, (convex_convexHull ℝ _).segment_subset pj.1 yj.1 h,yj.1⟩
      · exact ⟨_,i.1.property,xi.1,(convex_convexHull ℝ _).segment_subset pi.1 xi.1 h⟩
  have eq := unique_edge kg i.1.property j.1.property pi.1 pj.1 vp
  have li := xi.2.2 j.2.val (eq.symm ▸ j.2.property)
  have lj := yj.2.2 i.2.val (eq ▸ i.2.property)
  refine ⟨?_,fun _ => ⟨_,i.1.property,xi.1,eq.symm ▸ yj.1⟩⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [dist_triangle x y j.2.val,dist_triangle y x i.2.val,dist_comm y x]

end WeakFold.Euclid
end

/-! ## Intervals -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry
open scoped Classical
variable {n : ℕ} {K : Complex n}

/-- An isometric compact subset of a line has two extreme points.
    If the ambient map is short, their entire segment is tight. -/
lemma extremes {A : Set (E n)} (comp : IsCompact A) (ne : A.Nonempty)
    (u : E n → ℝ) (cu : Continuous u)
    (iso : ∀ x ∈ A, ∀ y ∈ A, dist (u x) (u y) = dist x y) :
    ∃ x ∈ A, ∃ y ∈ A, A ⊆ segment ℝ x y := by
  obtain ⟨x,hx,l⟩ := comp.exists_isMinOn ne cu.continuousOn
  obtain ⟨y,hy,r⟩ := comp.exists_isMaxOn ne cu.continuousOn
  refine ⟨x,hx,y,hy,?_⟩
  intro p hp
  rw [mem_segment_iff_wbtw,← dist_add_dist_eq_iff, ← iso _ hx _ hp,
    ← iso _ hp _ hy,← iso _ hx _ hy,Real.dist_eq,Real.dist_eq,Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (show u x ≤ u p from l hp)),abs_of_nonpos (sub_nonpos.mpr (show u p ≤ u y from r hp)),
    abs_of_nonpos (sub_nonpos.mpr (show u x ≤ u y from l hy))]
  ring

lemma segment_iso {f : E n → E n} {A : Set (E n)} (s : ShortOn A f)
    {a b : E n} (sub : segment ℝ a b ⊆ A) (e : dist (f a) (f b) = dist a b) :
    ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ a b, dist (f x) (f y) = dist x y := by
  have ha := sub (left_mem_segment ℝ a b)
  have hb := sub (right_mem_segment ℝ a b)
  have along : ∀ x ∈ segment ℝ a b, dist (f x) (f a) = dist x a := by
    intro x hx
    have t := dist_add_dist_of_mem_segment hx
    have q := dist_triangle (f a) (f x) (f b)
    rw [dist_comm, dist_comm x]
    exact le_antisymm (s a ha x (sub hx)) (by linarith [s x (sub hx) b hb])
  intro x hx y hy
  refine le_antisymm (s x (sub hx) y (sub hy)) ?_
  rw [← on_line hx hy,← along x hx,← along y hy,Real.dist_eq,abs_le]
  constructor <;> linarith [dist_triangle (f x) (f y) (f a),
    dist_triangle (f y) (f x) (f a),dist_comm (f x) (f y)]

def axis (i : Fin n) (r : ℝ) : E n := EuclideanSpace.single i r

lemma graph_cells (kg : Graph K) (fin : K.faces.Finite) {d : E n → ℝ}
    (D : Height K d) (k : Fin n) {P : E n → E n} (sh : Sheets P) (ps : Short P)
    (s : ShortOn K.space (P ∘ axis k ∘ d)) : Cells K.space (P ∘ axis k ∘ d) := by
  classical
  obtain ⟨C,fc,L,iso,sel⟩ := sh
  letI : Fintype C := fc
  haveI : Finite (Side K) := side_finite fin
  let f := P ∘ axis k ∘ d
  let u := fun (i : Side K) (x : E n) => dist x i.2.val
  let v := fun (i : Side K) (x : E n) => axis k (u i x)
  let B := fun z : Side K × C =>
    region K z.1 ∩ {x | P (v z.1 x) = L z.2 (v z.1 x)}
  have uc : ∀ i, Continuous (u i) := fun _ => continuous_id.dist continuous_const
  have vc : ∀ i, Continuous (v i) := by
    have c : Isometry (axis k) := Isometry.of_dist_eq (EuclideanSpace.dist_single_same k)
    exact fun i => c.continuous.comp (uc i)
  have cp : ∀ z, IsCompact (B z) := by
    intro z
    exact (region_compact _).inter_right (isClosed_eq (ps.cont.comp (vc _))
      ((WholeIso.cont (iso z.2)).comp (vc _)))
  let J := {z : Side K × C // (B z).Nonempty}
  have line : ∀ i : Side K, ∀ x ∈ region K i, ∀ y ∈ region K i,
      dist (u i x) (u i y) = dist x y := by
    intro i x hx y hy
    obtain ⟨b,h⟩ := body_segment (kg _ i.1.property) i.2.property
    exact on_line (h ▸ hx.1) (h ▸ hy.1)
  have ends : ∀ j : J, ∃ x ∈ B j.val, ∃ y ∈ B j.val, B j.val ⊆ segment ℝ x y :=
    fun j => extremes (cp _) j.property (u j.val.1) (uc _)
      (fun _ hx _ hy => line _ _ hx.1 _ hy.1)
  choose a ha b hb cover using ends
  let W := fun j : J => ({a j,b j} : Set (E n))
  have finW : (⋃ j : J, W j).Finite :=
    finite_iUnion (fun j => (finite_singleton _).insert _)
  refine ⟨finW.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (finW.mem_toFinset.mp hx)
    rcases (show x = a j ∨ x = b j from hj) with rfl | rfl
    · exact Side.inK (ha j).1
    · exact Side.inK (hb j).1
  intro x hx
  obtain ⟨i,hi⟩ := in_region hx
  obtain ⟨l,hl⟩ := sel (v i x)
  let j : J := ⟨(i,l),x,hi,hl⟩
  refine ⟨W j,fun z hz => finW.mem_toFinset.mpr (mem_iUnion.mpr ⟨j,hz⟩),?_⟩
  dsimp only [W]
  rw [convexHull_pair]
  have sub : segment ℝ (a j) (b j) ⊆ K.space :=
    (convex_convexHull ℝ _).segment_subset (ha j).1.1 (hb j).1.1 |>.trans
      (SimplicialComplex.convexHull_subset_space i.1.property)
  refine ⟨cover j ⟨hi,hl⟩,sub,segment_iso s sub ?_⟩
  have eq : ∀ z ∈ B j.val, f z = L l (v i z) := by
    intro z hz
    dsimp only [f, Function.comp_apply]
    rw [D i _ hz.1]
    exact hz.2
  change dist (f (a j)) (f (b j)) = _
  rw [eq _ (ha j),eq _ (hb j),iso]
  exact (EuclideanSpace.dist_single_same k _ _).trans (line i _ (ha j).1 _ (hb j).1)

end WeakFold.Euclid
end

/-! ## Graph Fold -/

noncomputable section

namespace WeakFold.Euclid
open Set Geometry
open scoped Classical
variable {n : ℕ} {K : Complex n}

lemma compact_space (fin : K.faces.Finite) : IsCompact K.space :=
  fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull)

lemma vertex_iff {x : E n} : Skel K 0 x ↔ x ∈ K.vertices := by
  constructor
  · rintro ⟨s,hs,hc,hx⟩
    exact small_vertex K hs hc hx
  · intro v
    exact ⟨{x},v,by simp,by simp⟩

lemma height_zero {d : E n → ℝ} (D : Height K d) {x : E n} (hx : x ∈ K.space) :
    d x = 0 ↔ x ∈ K.vertices := by
  obtain ⟨i,hi⟩ := in_region hx
  rw [D i x hi,dist_eq_zero]
  refine ⟨?_,fun v => region_vertex v hi⟩
  intro ex
  rw [ex]
  exact K.down_closed i.1.property (Finset.singleton_subset_iff.mpr i.2.property)
    (Finset.singleton_ne_empty _)

theorem assemble_graph (kg : Graph K) (fin : K.faces.Finite) (hn : 0 < n) :
    Assembled K := by
  classical
  let k : Fin n := ⟨0,hn⟩
  obtain ⟨d,hd⟩ := choose_height kg
  have D : Height K d := fun i x hx => hd _ i.1.property x hx.1 _ hx.2
  let f := axis k ∘ d
  have fd : ∀ x y, dist (f x) (f y) = dist (d x) (d y) :=
    fun x y => EuclideanSpace.dist_single_same k _ _
  have comp := compact_space fin
  obtain ⟨B,hB⟩ := comp.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let R := 2*|B|+1
  have rp : 0 < R := by dsimp only [R]; positivity
  have bound : ∀ x ∈ K.space, Box R (f x) := by
    intro x hx l
    obtain ⟨i,hi⟩ := in_region hx
    have m := SimplicialComplex.subset_space i.1.property (show i.2.val ∈
      (i.1.val : Set (E n)) from i.2.property)
    change 0 ≤ EuclideanSpace.single k (d x) l ∧ EuclideanSpace.single k (d x) l ≤ R
    rw [EuclideanSpace.single_apply,D i _ hi]
    split
    · have bx : ‖x‖ ≤ B := hB x hx
      have bi : ‖i.2.val‖ ≤ B := hB _ m
      refine ⟨dist_nonneg,?_⟩
      dsimp only [R]
      linarith [dist_le_norm_add_norm x i.2.val,le_abs_self B]
    · exact ⟨le_rfl,rp.le⟩
  obtain ⟨r,P,_,small,_,sh,test⟩ := compact_compress comp rp bound (Together K) (by
    intro p _
    obtain ⟨U,op,mem,h⟩ := nearby D kg fin p
    refine ⟨U,op,mem,?_⟩
    intro x hx ux y hy uy
    rw [fd]
    exact h x hx ux y hy uy)
  refine ⟨P ∘ f,graph_cells kg fin D k small.1 small.2.1 sh,sh,
      fun x hx i => ((small.2.2 _ (bound x hx)).1 i).1,?_,?_⟩
  · intro x hx i
    rw [Function.comp_apply,((small.2.2 _ (bound x hx)).2 i).1]
    change EuclideanSpace.single k (d x) i = 0 ↔ _
    rw [EuclideanSpace.single_apply]
    by_cases eq : i = k
    · subst i
      rw [if_pos rfl,height_zero D hx]
      exact vertex_iff.symm
    · rw [if_neg eq]
      obtain ⟨σ,hσ,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
      have ne : i.val ≠ 0 := fun e => eq (Fin.ext e)
      exact iff_of_true rfl ⟨σ,hσ,(kg σ hσ).trans (by omega),hx⟩
  · intro j x y sx sy eq
    obtain ⟨a,ha,hca,hxa⟩ := sx
    obtain ⟨b,hb,hcb,hyb⟩ := sy
    have hx := SimplicialComplex.convexHull_subset_space ha hxa
    have hy := SimplicialComplex.convexHull_subset_space hb hyb
    by_cases z : j = 0
    · subst j
      have xd := (height_zero D hx).mpr (small_vertex K ha hca hxa)
      have yd := (height_zero D hy).mpr (small_vertex K hb hcb hyb)
      have fx : f x = f y := by simp [f,xd,yd]
      rw [Function.comp_apply,Function.comp_apply,fx,dist_self] at eq
      have xy := dist_eq_zero.mp eq.symm
      exact ⟨a,ha,hca,hxa,xy ▸ hxa⟩
    · obtain ⟨c,hc,xc,yc⟩ := test x hx y hy eq
      exact ⟨c,hc,(kg c hc).trans (by omega),xc,yc⟩

/-- Weak fold-and-cut for every finite embedded graph, in any positive ambient
    dimension. Both the vertex and edge strata have the prescribed preimages. -/
theorem graph_fold (kg : Graph K) (fin : K.faces.Finite) (hn : 0 < n) :
    Conclusion K := finish (assemble_graph kg fin hn)

theorem low_dimensions (m : ℕ) (K : Complex m) (fin : K.faces.Finite)
    (dim : ∀ σ ∈ K.faces, σ.card ≤ m) (low : m ≤ 2) : Conclusion K := by
  by_cases hn : 0 < m
  · exact graph_fold (fun s hs => (dim s hs).trans low) fin hn
  obtain ⟨f,pf,s,nn,_⟩ := finite_points (n:=m) (Set.finite_empty)
  exact ⟨f,pf,s,nn,fun j hj => False.elim (by omega)⟩

end WeakFold.Euclid
end
