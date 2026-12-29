import WeakFold.Geometry.Links

/-!
# Simplicial generators and a separating functional
-/

/-! ## Generators -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

open FiniteDimensional
def generator (s t : Finset (E n)) (p : E n) (i : ↥(t \ s : Finset (E n))) :=
  normal s (i.val - p)

def normalAffine (s : Finset (E n)) (p : E n) : E n →ᵃ[ℝ] E n :=
  (normal s).toLinearMap.toAffineMap.comp (AffineMap.id ℝ (E n) - AffineMap.const ℝ (E n) p)

lemma normalAffine_apply (s : Finset (E n)) (p v : E n) :
    normalAffine s p v = normal s (v-p) := rfl

lemma projected_body (hs : s ∈ K.faces) (st : s ⊆ t) (hp : p ∈ body s) :
    normalAffine s p '' body t = convexHull ℝ (insert 0 (range (generator s t p))) := by
  rw [body,AffineMap.image_convexHull]
  congr 1
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases m : z ∈ s
    · exact Or.inl (normal_kill (body_sub (subset_convexHull ℝ (s : Set (E n)) m) hp))
    · exact Or.inr ⟨⟨z,Finset.mem_sdiff.mpr ⟨hz,m⟩⟩,rfl⟩
  · rintro (e|⟨z,rfl⟩)
    · obtain ⟨q,hq⟩ := face_ne hs
      exact ⟨q,st hq,(normal_kill (body_sub (subset_convexHull ℝ (s : Set (E n)) hq) hp)).trans
        (show v = 0 from e).symm⟩
    · exact ⟨z.val,(Finset.mem_sdiff.mp z.property).1,rfl⟩

/-- A geometric sector is precisely the cone over a finite simplex
    with the origin and one projected vector for each extra vertex. -/
theorem sector_generated (hs : s ∈ K.faces) (st : s ⊆ t) (hp : p ∈ body s) :
    x ∈ Sector s t ↔ ∃ r : ℝ, 0 ≤ r ∧
      ∃ v ∈ convexHull ℝ (insert 0 (range (generator s t p))), x = r • v := by
  rw [← projected_body hs st hp]
  constructor
  · rintro ⟨m,a,ha,z,hz,r,hr,h⟩
    refine ⟨r,hr,_,⟨z,hz,rfl⟩,?_⟩
    have e := (normal_fix m).symm.trans (normal_mod h)
    rwa [map_smul,foot_base ha hp z] at e
  · rintro ⟨r,hr,_,⟨z,hz,rfl⟩,rfl⟩
    exact sector_scale hr (normal_sector.mpr (Wedge.of_body hp hz))

theorem generator_span (hs : s ∈ K.faces) (st : s ⊆ t) (hp : p ∈ body s) :
    Submodule.span ℝ (range (generator s t p)) = Submodule.span ℝ (Sector s t) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    exact normal_sector.mpr (Wedge.of_body hp (subset_convexHull ℝ (t : Set (E n))
      (Finset.mem_sdiff.mp z.property).1))
  · let V := Submodule.span ℝ (range (generator s t p))
    have b : insert (0:E n) (range (generator s t p)) ⊆ (V:Set (E n)) :=
      insert_subset_iff.mpr ⟨V.zero_mem,Submodule.subset_span⟩
    apply Submodule.span_le.mpr
    intro v m
    obtain ⟨r,_,z,hz,rfl⟩ := (sector_generated hs st hp).mp m
    exact V.smul_mem r (convexHull_min b V.convex hz)

theorem generator_independent (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (st : s ⊆ t) (hp : p ∈ body s) : LinearIndependent ℝ (generator s t p) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card ↥(t \ s : Finset (E n)) =
    finrank ℝ (Submodule.span ℝ (range (generator s t p)))
  rw [Fintype.card_coe,Finset.card_sdiff st,generator_span hs st hp,sector_rank hs ht st]

end WeakFold.Euclid
end

/-! ## Hemisphere -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}

/-- Each individual link simplex is contained in an open hemisphere.
    A linear form strictly positive on all its nonzero vectors witnesses it. -/
theorem sector_hemisphere (ht : t ∈ K.faces) (st : s ⊆ t) :
    ∃ L : E n →ₗ[ℝ] ℝ, ∀ x ∈ Sector s t, x ≠ 0 → 0 < L x := by
  obtain ⟨T,b,bt,eb⟩ := frame_exists ht
  have sub : (t : Set (E n)) ⊆ range b := fun z hz => ⟨⟨z,bt hz⟩,eb _⟩
  have ss := (Finset.coe_subset.mpr st).trans sub
  haveI : Finite T := b.finite
  letI := Fintype.ofFinite T
  let A := Finset.univ.filter (fun i : T => b i ∉ s)
  let L : E n →ₗ[ℝ] ℝ := ∑ i ∈ A, (b.coord i).linear
  refine ⟨L,?_⟩
  rintro x ⟨m,p,hp,z,hz,r,hr,h⟩ ne
  have nz : z ∉ body s := by
    intro v
    have a := (Dir s).add_mem h ((Dir s).smul_mem r (body_sub v hp))
    rw [sub_add_cancel] at a
    exact ne ((normal_fix m).symm.trans (normal_kill a))
  have rp : 0 < r := hr.lt_of_ne (by
    intro eq
    rw [← eq,zero_smul,sub_zero] at h
    exact ne ((normal_fix m).symm.trans (normal_kill h)))
  have e : ∀ i ∈ A, (b.coord i).linear x = r * b.coord i z := by
    intro i a
    have no := (Finset.mem_filter.mp a).2
    have f := bary_frozen b ss i no h
    have k : (b.coord i).linear (z-p) = b.coord i z - b.coord i p :=
      (b.coord i).linearMap_vsub _ _
    rwa [map_sub,sub_eq_zero,map_smul,k,((bary_body b ss).mp hp).2 i no,
      sub_zero,smul_eq_mul] at f
  have pos := ((bary_body b sub).mp hz).1
  have ex : ∃ i ∈ A, 0 < b.coord i z := by
    by_contra! bad
    apply nz
    exact (bary_body b ss).mpr ⟨pos,fun i hi =>
      le_antisymm (bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) (pos i)⟩
  obtain ⟨i,a,g⟩ := ex
  simp only [L,LinearMap.sum_apply]
  exact Finset.sum_pos' (fun j m => by rw [e j m];exact mul_nonneg hr (pos j))
    ⟨i,a,by rw [e i a];exact mul_pos rp g⟩

theorem normalized_generator_independent (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (st : s ⊆ t) (hp : p ∈ body s) :
    LinearIndependent ℝ (fun i => unitDir (generator s t p i)) := by
  have h := generator_independent hs ht st hp
  exact h.units_smul (fun i => Units.mk0 ‖generator s t p i‖⁻¹
    (inv_ne_zero (norm_ne_zero_iff.mpr (h.ne_zero i))))

end WeakFold.Euclid
end
