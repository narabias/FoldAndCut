import WeakFold.Collar.Padding

/-!
# Extension in the active coordinate space
-/

/-! ## Coordinates -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

open FiniteDimensional
variable {e : Fin k ↪ Fin n}

def selectBlock (e : Fin k ↪ Fin n) (x : E n) : E k := fun j => x (e j)
def putBlock (e : Fin k ↪ Fin n) (x : E k) : E n :=
  fun j => if h : j ∈ range e then x (Classical.choose h) else 0
def Supported (e : Fin k ↪ Fin n) (x : E n) := ∀ j, j ∉ range e → x j = 0

lemma put_inside (e : Fin k ↪ Fin n) (x : E k) (j : Fin k) :
    putBlock e x (e j) = x j := by
  have h : e j ∈ range e := mem_range_self j
  simp only [putBlock,dif_pos h]
  exact congrArg (fun u => x u) (e.injective (Classical.choose_spec h))

lemma put_support (e : Fin k ↪ Fin n) (x : E k) : Supported e (putBlock e x) := by
  intro j h
  simp [putBlock,h]

lemma put_select (h : Supported e x) : putBlock e (selectBlock e x) = x := by
  ext j
  by_cases m : j ∈ range e
  · obtain ⟨i,rfl⟩ := m
    rw [put_inside];rfl
  · rw [put_support _ _ _ m,h _ m]

lemma select_dist (a : Supported e x) (b : Supported e y) :
    dist (selectBlock e x) (selectBlock e y) = dist x y := by
  have q : dist (selectBlock e x) (selectBlock e y)^2 = dist x y^2 := by
    rw [d2,d2,← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image (fun _ _ _ _ eq => e.injective eq)]
      rfl
    · intro j _ h
      have m : j ∉ range e := by
        rintro ⟨i,rfl⟩
        exact h (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [a j m,b j m,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact le_antisymm (by_sq q.le dist_nonneg) (by_sq q.ge dist_nonneg)

lemma put_dist (e : Fin k ↪ Fin n) (a b : E k) :
    dist (putBlock e a) (putBlock e b) = dist a b := by
  rw [← select_dist (put_support e a) (put_support e b)]
  have eq (v : E k) : selectBlock e (putBlock e v) = v := PiLp.ext (put_inside e v)
  rw [eq,eq]

lemma put_smul (e : Fin k ↪ Fin n) (a : E k) (r : ℝ) :
    putBlock e (r • a) = r • putBlock e a := by
  ext j
  by_cases m : j ∈ range e
  · obtain ⟨i,rfl⟩ := m
    simp only [PiLp.smul_apply,put_inside]
  · rw [put_support _ _ _ m,PiLp.smul_apply,put_support _ _ _ m,smul_zero]

lemma subspace_coordinates (V : Submodule ℝ (E n)) (h : finrank ℝ V = k) :
    ∃ L : E n →ₗ[ℝ] E k, ∀ x ∈ V, ‖L x‖ = ‖x‖ := by
  subst k
  let b := (stdOrthonormalBasis ℝ V).repr
  refine ⟨b.toLinearEquiv.toLinearMap.comp (orthogonalProjection V).toLinearMap,?_⟩
  intro x hx
  change ‖b (orthogonalProjection V x)‖ = _
  rw [b.norm_map,← Submodule.norm_coe,orthogonalProjection_eq_self_iff.mpr hx]

lemma coordinate_iso {V : Submodule ℝ (E n)} {L : E n →ₗ[ℝ] E k}
    (iso : ∀ x ∈ V, ‖L x‖ = ‖x‖) (h : x-y ∈ V) : dist (L x) (L y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,iso _ h]

lemma poly_pieces {P : E k → E k} (d : PolyFold P) :
    ∃ (I : Type) (_ : Finite I) (tag : E k → I), ∀ x y, tag x = tag y →
      dist (P x) (P y) = dist x y := by
  obtain ⟨_,D,fd,q,_,b⟩ := d
  refine ⟨Set D,inferInstance,fun x => {i | q i x ≤ 0},?_⟩
  intro x y e
  dsimp only at e
  obtain ⟨L,iso,h⟩ := b x
  have w : ∀ i, q i x ≤ 0 → q i y ≤ 0 := fun i m =>
    (show i ∈ {i | q i y ≤ 0} from e ▸ (show i ∈ {i | q i x ≤ 0} from m))
  rw [h _ w,h _ (fun _ => id),iso x y]

def IsoOnD (D : Set (E n)) (L : E n → E k) :=
  ∀ x ∈ D, ∀ y ∈ D, dist (L x) (L y) = dist x y

lemma pull_pieces {L : E n → E k} {P : E k → E k} (iso : IsoOnD D L)
    (d : PolyFold P) (e : Fin k ↪ Fin n) :
    PiecesOn D (fun x => putBlock e (P (L x))) := by
  obtain ⟨I,fi,tag,h⟩ := poly_pieces d
  exact ⟨I,fi,fun x => tag (L x.val),fun x y m =>
    (put_dist _ _ _).trans ((h _ _ m).trans (iso _ x.property _ y.property))⟩

end WeakFold.Euclid
end

/-! ## Block Extension -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

variable {e : Fin k ↪ Fin n} {L : E n →ₗ[ℝ] E k}

lemma IsoOnD.inj (iso : IsoOnD D L) : InjOn L D := by
  intro x hx y hy eq
  apply dist_eq_zero.mp
  rw [← iso x hx y hy,eq,dist_self]

lemma IsoOnD.restrict (iso : IsoOnD D L) (sub : A ⊆ D) : IsoOnD A L :=
  fun _ m _ h => iso _ (sub m) _ (sub h)

structure BlockData (A : Set (E n)) (e : Fin k ↪ Fin n) (g : E n → E n) : Prop where
  cells : Cells A g
  short : ShortOn A g
  pos : PosOn A g
  supp : ∀ x ∈ A, Supported e (g x)
  closed : ∀ i ∈ range e, ∀ x ∈ A, ∀ y ∈ A, g x i = 0 → g y i = 0 →
    dist (g x) (g y) = dist x y → segment ℝ x y ⊆ A

theorem block_input (d : BlockData A e g) (iso : IsoOnD A L) :
    ∃ h, Cells (L '' A) h ∧ ShortOn (L '' A) h ∧ PosOn (L '' A) h ∧
      ClosedZeros (L '' A) h ∧ ∀ x ∈ A, h (L x) = selectBlock e (g x) := by
  let h := fun z => selectBlock e (g (Function.invFunOn L A z))
  have eq : ∀ x ∈ A, h (L x) = selectBlock e (g x) := by
    intro x hx
    dsimp only [h]
    rw [iso.inj.leftInvOn_invFunOn hx]
  have measure : ∀ x ∈ A, ∀ y ∈ A, dist (h (L x)) (h (L y)) = dist (g x) (g y) := by
    intro x hx y hy
    rw [eq x hx,eq y hy,select_dist (d.supp _ hx) (d.supp _ hy)]
  refine ⟨h,?_,?_,?_,?_,eq⟩
  · obtain ⟨V,b,c⟩ := d.cells
    have fv := V.finite_toSet.image L
    refine ⟨fv.toFinset,?_,?_⟩
    · rw [fv.coe_toFinset];exact image_mono b
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨W,w,l,tight,j⟩ := c x m
    refine ⟨L '' W,?_,?_⟩
    · rw [fv.coe_toFinset];exact image_mono w
    rw [← L.image_convexHull]
    refine ⟨mem_image_of_mem _ l,image_mono tight,?_⟩
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [measure _ (tight hy) _ (tight hz),iso _ (tight hy) _ (tight hz),j _ hy _ hz]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [measure _ hx _ hy,iso _ hx _ hy]
    exact d.short _ hx _ hy
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [eq _ hx]
    exact d.pos _ hx (e i)
  · rintro i _ _ t ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ a b u
    rw [measure _ hx _ hy,iso _ hx _ hy] at u
    rw [eq _ hx] at a
    rw [eq _ hy] at b
    have w := d.closed (e i) (mem_range_self _) x hx y hy a b u
    refine ⟨mix x y t.val,w ⟨_,_,sub_nonneg.mpr t.property.2.le,t.property.1.le,
      sub_add_cancel _ _,rfl⟩,?_⟩
    rw [mix,map_add,map_smul,map_smul,mix]

structure BlockOutput (D A : Set (E n)) (e : Fin k ↪ Fin n)
    (g f : E n → E n) : Prop where
  short : ShortOn D f
  pieces : PiecesOn D f
  agree : EqOn f g A
  supp : ∀ x, Supported e (f x)
  pos : Nonneg f
  zero : ∀ i ∈ range e, ∀ x ∈ D, f x i = 0 → x ∈ A

theorem block_extension (sub : A ⊆ D) (d : BlockData A e g) (iso : IsoOnD D L) :
    ∃ f, BlockOutput D A e g f := by
  obtain ⟨h,c,s,p,z,eq⟩ := block_input d (iso.restrict sub)
  obtain ⟨P,poly,short,pos,agree,zero⟩ := extension_poly c s p z
  refine ⟨fun x => putBlock e (P (L x)),⟨?_,pull_pieces iso poly e,?_,fun _ => put_support _ _,?_,?_⟩⟩
  · intro x m y l
    rw [put_dist,← iso _ m _ l]
    exact short _ _
  · intro x m
    dsimp only
    rw [agree _ (mem_image_of_mem _ m),eq _ m,put_select (d.supp _ m)]
  · intro x i
    dsimp only
    by_cases b : i ∈ range e
    · obtain ⟨j,rfl⟩ := b
      rw [put_inside]
      exact pos _ _
    · rw [put_support _ _ i b]
  · rintro _ ⟨i,rfl⟩ x m a
    dsimp only at a
    rw [put_inside] at a
    obtain ⟨y,hy,w⟩ := ((zero i _).mp a).1
    exact iso.inj (sub hy) m w ▸ hy

end WeakFold.Euclid
end
