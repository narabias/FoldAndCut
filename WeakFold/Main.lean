import WeakFold.Fan.Assembly

/-!
# Weak fold-and-cut and exact coordinate zero sets
-/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

/-- Weak fold-and-cut, with simultaneous exact preimages for every skeleton. -/
theorem weak_fold_and_cut : FullStatement := by
  intro m C fin bound
  obtain ⟨M,sys⟩ := normal_system fin bound
  exact from_normals fin bound sys

/-- Discharge both hypotheses of the modular assembly theorem. -/
theorem via_fillings : FullStatement :=
  full_from_fillings (fun _ _ fin bound _ hs _ => fan_filling fin bound hs)
    (fun _ _ fin bound _ sys => higher_faces fin bound sys)

/-- A coordinate at zero-based index i vanishes exactly on the i-skeleton.
    In particular all coordinates are strictly positive off the complex. -/
def ExactZeros (K : Complex n) (f : E n → E n) :=
  ∀ (i : Fin n) (x : E n), f x i = 0 ↔ Skel K i.val x

lemma ExactZeros.flags (h : ExactZeros K f) (j : ℕ) (hj : j < n) (x : E n) :
    Flag j (f x) ↔ Skel K j x := by
  refine ⟨fun e => (h ⟨j,hj⟩ x).mp (e _ le_rfl),?_⟩
  rintro ⟨u,m,l,w⟩ i hi
  exact (h i x).mpr ⟨u,m,l.trans (Nat.add_le_add_right hi 1),w⟩

lemma ExactZeros.outside (h : ExactZeros K f) (nn : Nonneg f)
    (out : x ∉ K.space) (i : Fin n) : 0 < f x i := by
  refine lt_of_le_of_ne (nn _ _) (fun z => ?_)
  obtain ⟨t,ht,_,m⟩ := (h i x).mp z.symm
  exact out (body_space ht m)

lemma ExactZeros.stratum (h : ExactZeros K f) (nn : Nonneg f)
    (a : Carries K t x) (i : Fin n) : 0 < f x i ↔ i.val + 1 < t.card := by
  rw [← not_le (a:=t.card),← a.skeleton i.val,← h i x]
  exact ⟨fun e => e.ne',fun e => lt_of_le_of_ne (nn _ _) (Ne.symm e)⟩

lemma surface_exact (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n) :
    ∃ f, Cells K.space f ∧ ShortOn K.space f ∧ PosOn K.space f ∧
      ClosedZeros K.space f ∧ ∀ x ∈ K.space, ∀ i : Fin n, f x i = 0 ↔ Skel K i.val x := by
  obtain ⟨M,sys⟩ := normal_system fin bound
  obtain ⟨F,pan,sh,ord⟩ := build_levels fin bound sys (higher_faces fin bound sys) n
  have e : level K (2+n) = K := level_full (fun u hu => by have := bound u hu;omega)
  unfold Stage at pan
  rw [e] at pan sh ord
  haveI : Finite K.faces := fin
  refine ⟨F,?_,sh,?_,?_,?_⟩
  · apply cells_glue (fun i : K.faces => body i.val) (fun i => body_space i.property)
    · intro x hx
      obtain ⟨u,c⟩ := carries_exists hx
      exact ⟨⟨u,c.1⟩,c.2.1⟩
    · exact fun i => (pan _ i.property).cells
  · intro x hx i
    obtain ⟨u,c⟩ := carries_exists hx
    exact ((pan _ c.1).color _ c i).1
  · intro i x y r hx hy _ _ h
    obtain ⟨u,a⟩ := carries_exists hx
    obtain ⟨v,b⟩ := carries_exists hy
    exact carries_stays a b (ord x hx y hy h _ _ a b) r
  · intro x hx i
    obtain ⟨u,c⟩ := carries_exists hx
    have b := ((pan _ c.1).color x c i).2
    rw [c.skeleton]
    simp only [Finset.card_empty,Nat.zero_le,true_and] at b
    exact not_iff_not.mp (by rw [not_le];exact b)

/-- Retain the isometric branches as well as the individual zero sets. -/
theorem exact_fold (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n) :
    ∃ f, PolyFold f ∧ Short f ∧ Nonneg f ∧ Sheets f ∧ ExactZeros K f := by
  obtain ⟨g,a,b,c,d,e⟩ := surface_exact fin bound
  obtain ⟨F,cont,sh,p,nn,_,z⟩ := euclidean_extension a b c d
  refine ⟨F,poly_of_sheets cont p,sh,nn,p,?_⟩
  intro i x
  rw [z]
  refine ⟨fun h => (e _ h.1 i).mp h.2,?_⟩
  intro w
  obtain ⟨u,m,_,l⟩ := id w
  have h := body_space m l
  exact ⟨h,(e _ h i).mpr w⟩

/-- A single fold identifies all strata and has no zero coordinates off the complex. -/
theorem strong_weak_fold_and_cut (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n) :
    ∃ f, PolyFold f ∧ Short f ∧ Nonneg f ∧ ExactZeros K f ∧
      (∀ j < n, ∀ x, Flag j (f x) ↔ Skel K j x) ∧
      (∀ x ∉ K.space, ∀ i, 0 < f x i) ∧
      (∀ t x, Carries K t x → ∀ i : Fin n, 0 < f x i ↔ i.val+1 < t.card) := by
  obtain ⟨F,poly,sh,nn,_,z⟩ := exact_fold fin bound
  exact ⟨F,poly,sh,nn,z,z.flags,fun _ out => z.outside nn out,fun _ _ a => z.stratum nn a⟩

end WeakFold.Euclid
end
