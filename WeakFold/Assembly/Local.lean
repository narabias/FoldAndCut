import WeakFold.Polyhedra.Refinement
import WeakFold.Examples.Graph

/-!
# Local criteria and finite gluing
-/

/-! ## Reduction -/

noncomputable section
open Set Geometry
open scoped Classical
namespace WeakFold.Euclid
variable {n : ℕ} {K : Complex n}

def Stays (K : Complex n) (x y : E n) :=
  ∀ t : OpenT, mix x y t.val ∈ K.space

/-- Surface-only input. There are no constraints on the map off K.space.
    A separate neighborhood is permitted at each point. -/
def LocalData (K : Complex n) : Prop :=
  ∃ g : E n → E n, Cells K.space g ∧ ContinuousOn g K.space ∧ PosOn K.space g ∧
    (∀ x ∈ K.space, ∀ j < n, Flag j (g x) ↔ Skel K j x) ∧
    (∀ p ∈ K.space, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ K.space, x ∈ U → ∀ y ∈ K.space, y ∈ U →
        dist (g x) (g y) ≤ dist x y ∧
        (dist (g x) (g y) = dist x y → Stays K x y))

lemma boxed {A : Set (E n)} {g : E n → E n} (compact : IsCompact A)
    (cg : ContinuousOn g A) (pos : PosOn A g) :
    ∃ R, 0 < R ∧ ∀ x ∈ A, Box R (g x) := by
  have bound : ∀ i : Fin n, ∃ R : ℝ, ∀ x ∈ A, g x i ≤ R := by
    intro i
    obtain ⟨R,hR⟩ := compact.bddAbove_image ((EuclideanSpace.proj i).continuous.comp_continuousOn cg)
    exact ⟨R,fun x hx => hR (mem_image_of_mem _ hx)⟩
  choose r hr using bound
  obtain ⟨B,u⟩ := Finite.bddAbove_range r
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx i => ⟨pos x hx i, (hr i x hx).trans
      ((u (mem_range_self i)).trans (le_max_left _ _))⟩⟩

theorem local_finish (fin : K.faces.Finite) (localData : LocalData K) : Conclusion K := by
  obtain ⟨g,c,cg,p,z,near⟩ := localData
  have comp := compact_space fin
  obtain ⟨R,hR,b⟩ := boxed comp cg p
  obtain ⟨r,P,_,sm,poly,short,strict⟩ := compact_compress comp hR b (Stays K) near
  have pos : PosOn K.space (P ∘ g) := fun x hx i => ((sm.2.2 _ (b x hx)).1 i).1
  have cz : ClosedZeros K.space (P ∘ g) := fun _ x y t hx hy _ _ eq =>
    strict x hx y hy eq t
  obtain ⟨f,pf,s,nn,_,zero⟩ := extension_poly (cells_comp c poly) short pos cz
  refine ⟨f,pf,s,nn,?_⟩
  intro j hj x
  constructor
  · intro flag
    have hx := ((zero ⟨j,hj⟩ x).mp (flag ⟨j,hj⟩ le_rfl)).1
    apply (z x hx j hj).mp
    intro i hi
    exact ((sm.2.2 _ (b x hx)).2 i).1.mp (((zero i x).mp (flag i hi)).2)
  · intro sk i hi
    obtain ⟨σ,hσ,_,hx⟩ := id sk
    have mem := SimplicialComplex.convexHull_subset_space hσ hx
    exact (zero i x).mpr ⟨mem,((sm.2.2 _ (b x mem)).2 i).1.mpr
      ((z x mem j hj).mpr sk i hi)⟩

lemma space_cells (fin : K.faces.Finite) : Cells K.space id := by
  haveI : Finite K.faces := fin
  refine cells_glue (fun s : K.faces => body s.val)
    (fun s => SimplicialComplex.convexHull_subset_space s.property) ?_ ?_
  · intro x hx
    obtain ⟨σ,hσ,m⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact ⟨⟨σ,hσ⟩,m⟩
  · intro s
    exact ⟨s.val,subset_convexHull ℝ _, fun x hx =>
      ⟨↑s.val,Subset.rfl,hx,Subset.rfl,fun _ _ _ _ => rfl⟩⟩

theorem restrict_solution (fin : K.faces.Finite) (dim : ∀ σ ∈ K.faces, σ.card ≤ n)
    (sol : Conclusion K) : LocalData K := by
  obtain ⟨f,pf,s,nn,flags⟩ := sol
  refine ⟨f,cells_comp (space_cells fin) pf,pf.1.continuousOn,
    fun x _ => nn x,fun x _ j hj => flags j hj x,?_⟩
  intro p hp
  obtain ⟨σ,hσ,_⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hp
  have pos := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (show σ ≠ ∅ from fun e => K.not_empty_mem (e ▸ hσ)))).trans_le (dim _ hσ)
  have hn : n-1 < n := by omega
  have top : ∀ x ∈ K.space, Flag (n-1) (f x) := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact (flags _ hn _).mpr ⟨a,ha,(dim a ha).trans (by omega),hx⟩
  refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
  intro x hx _ y hy _
  refine ⟨s x y,?_⟩
  intro e t
  have eq := rigid (Ioo_subset_Icc_self t.property) e (s _ _) (s _ _)
  have zero : Flag (n-1) (f (mix x y t.val)) := by
    intro i hi
    rw [eq,mix_apply,top x hx i hi,top y hy i hi]
    ring
  obtain ⟨a,ha,_,m⟩ := (flags _ hn _).mp zero
  exact SimplicialComplex.convexHull_subset_space ha m

theorem local_equivalence (fin : K.faces.Finite) (dim : ∀ σ ∈ K.faces, σ.card ≤ n) :
    Conclusion K ↔ LocalData K :=
  ⟨restrict_solution fin dim,local_finish fin⟩

def SurfaceStatement : Prop :=
  ∀ (m : ℕ) (K : Complex m), K.faces.Finite →
    (∀ σ ∈ K.faces, σ.card ≤ m) → LocalData K

theorem reduction : FullStatement ↔ SurfaceStatement :=
  ⟨fun m n K fin dim => restrict_solution fin dim (m n K fin dim),
   fun m n K fin dim => local_finish fin (m n K fin dim)⟩

end WeakFold.Euclid
end

/-! ## Gluing -/

noncomputable section
namespace WeakFold.Euclid
open Set Filter Topology
open scoped Classical
variable {n : ℕ} {K : Complex n} {f g : E n → E n}

lemma transfer_cells {A : Set (E n)} (h : Cells A f) (e : EqOn f g A) :
    Cells A g := by
  obtain ⟨V,hv,H⟩ := h
  refine ⟨V,hv,?_⟩
  intro x hx
  obtain ⟨W,sub,m,sw,iso⟩ := H x hx
  refine ⟨W,sub,m,sw,?_⟩
  intro a ha b hb
  rw [← e (sw ha),← e (sw hb)]
  exact iso a ha b hb

/-- Small finite patches, with a buffer inside any given neighborhood. -/
def Chart (K : Complex n) (f : E n → E n) (p : E n) : Prop :=
  ContinuousWithinAt f K.space p ∧ (∀ i, 0 ≤ f p i) ∧
  (∀ j < n, Flag j (f p) ↔ Skel K j p) ∧
  (∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧
    ∀ x ∈ K.space, x ∈ U → ∀ y ∈ K.space, y ∈ U →
      dist (f x) (f y) ≤ dist x y ∧
      (dist (f x) (f y) = dist x y → Stays K x y)) ∧
  (∀ O : Set (E n), IsOpen O → p ∈ O →
    ∃ (V B : Set (E n)), IsOpen V ∧ p ∈ V ∧ K.space ∩ V ⊆ B ∧
      B ⊆ K.space ∩ O ∧ Cells B f)

lemma Chart.transfer {p : E n} (hp : p ∈ K.space) (c : Chart K f p)
    {U : Set (E n)} (op : IsOpen U) (pu : p ∈ U)
    (e : EqOn f g (K.space ∩ U)) : Chart K g p := by
  obtain ⟨cont,pos,flag,⟨V,v,pv,t⟩,pieces⟩ := c
  have ep := e (show p ∈ K.space ∩ U from ⟨hp,pu⟩)
  refine ⟨?_,by rw [← ep]; exact pos,by rw [← ep]; exact flag,
    ⟨V ∩ U,v.inter op,⟨pv,pu⟩,?_⟩,?_⟩
  · apply cont.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds pu)]
        with x hx hu using (e ⟨hx,hu⟩).symm
    · exact ep.symm
  · rintro x hx ⟨vx,ux⟩ y hy ⟨vy,uy⟩
    rw [← e (show x ∈ K.space ∩ U from ⟨hx,ux⟩),← e (show y ∈ K.space ∩ U from ⟨hy,uy⟩)]
    exact t x hx vx y hy vy
  · intro O oo po
    obtain ⟨W,B,wo,pw,s,b,h⟩ := pieces (O ∩ U) (oo.inter op) ⟨po,pu⟩
    exact ⟨W,B,wo,pw,s,fun x hx => ⟨(b hx).1,(b hx).2.1⟩,
      transfer_cells h (fun x hx => e ⟨(b hx).1,(b hx).2.2⟩)⟩

/-- The compatibility hypothesis is only required around D ∩ J, in the
    relative topology of the original complex. -/
theorem glue_charts {D J O : Set (E n)}
    (d : IsClosed D) (j : IsClosed J) (op : IsOpen O) (common : D ∩ J ⊆ O)
    (cd : ∀ p ∈ D, p ∈ K.space → Chart K f p)
    (cj : ∀ p ∈ J, p ∈ K.space → Chart K g p)
    (agree : EqOn f g (K.space ∩ O)) :
    ∃ (h : E n → E n) (U V : Set (E n)), IsOpen U ∧ IsOpen V ∧ D ⊆ U ∧ J ⊆ V ∧
      EqOn f h (K.space ∩ U) ∧ EqOn g h (K.space ∩ V) ∧
      ∀ p ∈ D ∪ J, p ∈ K.space → Chart K h p := by
  classical
  have dis : Disjoint (D ∩ Oᶜ) (J ∩ Oᶜ) := Set.disjoint_left.mpr
    (fun _ hd hj => hd.2 (common ⟨hd.1,hj.1⟩))
  obtain ⟨U,V,ou,ov,du,jv,uv⟩ := normal_separation (d.inter op.isClosed_compl)
    (j.inter op.isClosed_compl) dis
  have du' : D ⊆ U ∪ O := fun x hx =>
    (em (x ∈ O)).elim Or.inr (fun no => Or.inl (du ⟨hx,no⟩))
  have jv' : J ⊆ V ∪ O := fun x hx =>
    (em (x ∈ O)).elim Or.inr (fun no => Or.inl (jv ⟨hx,no⟩))
  let h := fun x => if x ∈ U ∪ O then f x else g x
  have e : EqOn f h (K.space ∩ (U ∪ O)) := fun x hx => (if_pos hx.2).symm
  have e' : EqOn g h (K.space ∩ (V ∪ O)) := by
    rintro x ⟨hx,hv⟩
    dsimp only [h]
    split
    · rename_i hu
      apply Eq.symm
      apply agree
      refine ⟨hx,?_⟩
      rcases hu with u|o
      · rcases hv with v|o
        · exact False.elim (Set.disjoint_left.mp uv u v)
        · exact o
      · exact o
    · rfl
  refine ⟨h,U ∪ O,V ∪ O,ou.union op,ov.union op,du',jv',e,e',?_⟩
  rintro p (pd|pj) hp
  · exact (cd p pd hp).transfer hp (ou.union op) (du' pd) e
  · exact (cj p pj hp).transfer hp (ov.union op) (jv' pj) e'

theorem finish_charts (fin : K.faces.Finite) (h : ∀ p ∈ K.space, Chart K f p) :
    Conclusion K := by
  apply local_finish fin
  refine ⟨f,?_,fun p hp => (h p hp).1,fun p hp => (h p hp).2.1,
    fun p hp => (h p hp).2.2.1, fun p hp => (h p hp).2.2.2.1⟩
  choose V B op mem s sub c using fun p : K.space =>
    (h p.val p.property).2.2.2.2 univ isOpen_univ (mem_univ _)
  obtain ⟨t,cover⟩ := (compact_space fin).elim_finite_subcover V op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  refine cells_glue (fun i : ↥t => B i.val) (fun i x hx => (sub i.val hx).1) ?_
    (fun i => c i.val)
  intro x hx
  obtain ⟨p,pt,v⟩ := mem_iUnion₂.mp (cover hx)
  exact ⟨⟨p,pt⟩,s p ⟨hx,v⟩⟩

end WeakFold.Euclid
end

/-! ## Atlas -/

noncomputable section
namespace WeakFold.Euclid
open Set
open scoped Classical
variable {n : ℕ} {K : Complex n} {ι : Type}

def SameNear (K : Complex n) (p : E n) (f g : E n → E n) :=
  ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ EqOn f g (K.space ∩ U)

lemma SameNear.trans {p : E n} {f g h : E n → E n}
    (a : SameNear K p f g) (b : SameNear K p g h) : SameNear K p f h := by
  obtain ⟨U,op,m,e⟩ := a
  obtain ⟨V,v,pv,d⟩ := b
  exact ⟨U ∩ V,op.inter v,⟨m,pv⟩,fun x hx =>
    (e ⟨hx.1,hx.2.1⟩).trans (d ⟨hx.1,hx.2.2⟩)⟩

/-- The matching invariant remembers all old formulas as germs. -/
lemma glue_many (D : ι → Set (E n)) (F : ι → E n → E n)
    (closed : ∀ i, IsClosed (D i))
    (charts : ∀ i, ∀ p ∈ D i, p ∈ K.space → Chart K (F i) p)
    (matchOn : ∀ i j, ∀ p ∈ D i ∩ D j, SameNear K p (F i) (F j))
    (s : Finset ι) :
    ∃ f : E n → E n, ∀ i ∈ s, ∀ p ∈ D i, SameNear K p (F i) f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨g,old⟩ := ih
    let B := ⋃ i ∈ s, D i
    have bc : IsClosed B := s.finite_toSet.isClosed_biUnion (fun i _ => closed i)
    have agre : ∀ p ∈ D a ∩ B, SameNear K p (F a) g := by
      rintro p ⟨ha,hb⟩
      obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hb
      exact (matchOn a i p ⟨ha,hp⟩).trans (old i hi p hp)
    choose U op mem eq using fun p : ↥(D a ∩ B) => agre p.val p.property
    have og : ∀ p ∈ B, p ∈ K.space → Chart K g p := by
      intro p hb hp
      obtain ⟨i,hi,pi⟩ := mem_iUnion₂.mp hb
      obtain ⟨V,v,m,e⟩ := old i hi p pi
      exact (charts i p pi hp).transfer hp v m e
    have E : EqOn (F a) g (K.space ∩ ⋃ p, U p) := by
      rintro x ⟨hx,h⟩
      obtain ⟨p,u⟩ := mem_iUnion.mp h
      exact eq p ⟨hx,u⟩
    have sub : D a ∩ B ⊆ ⋃ p, U p :=
      fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,mem ⟨p,hp⟩⟩
    obtain ⟨h,V,W,v,w,sv,sw,e,d,_⟩ := glue_charts (closed a) bc
      (isOpen_iUnion op) sub (charts a) og E
    refine ⟨h,?_⟩
    intro i hi p pi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨V,v,sv pi,e⟩
    · exact (old i hi p pi).trans ⟨W,w,sw (mem_iUnion₂.mpr ⟨i,hi,pi⟩),d⟩

theorem finite_assembly [Finite ι] (fin : K.faces.Finite)
    (D : ι → Set (E n)) (F : ι → E n → E n)
    (closed : ∀ i, IsClosed (D i)) (cover : K.space ⊆ ⋃ i, D i)
    (charts : ∀ i, ∀ p ∈ D i, p ∈ K.space → Chart K (F i) p)
    (matchOn : ∀ i j, ∀ p ∈ D i ∩ D j, SameNear K p (F i) (F j)) :
    Conclusion K := by
  letI := Fintype.ofFinite ι
  obtain ⟨f,h⟩ := glue_many D F closed charts matchOn Finset.univ
  apply finish_charts (f:=f) fin
  intro p hp
  obtain ⟨i,pi⟩ := mem_iUnion.mp (cover hp)
  obtain ⟨V,v,m,e⟩ := h i (Finset.mem_univ _) p pi
  exact (charts i p pi hp).transfer hp v m e

end WeakFold.Euclid
end
