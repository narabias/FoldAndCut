import WeakFold.Collar.Boundary

/-!
# A finite polyhedral collar with controlled zero sets
-/

/-! ## Trim -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def Trim (q : E n → ℝ) (S : Set (E n)) :=
  ∃ W : Set (E n), W.Finite ∧ convexHull ℝ W ⊆ convexHull ℝ S ∧
    (∀ x ∈ convexHull ℝ W, q x ≤ 0) ∧
    ∀ x ∈ convexHull ℝ S, q x < 0 → x ∈ convexHull ℝ W

lemma trim_hull {q : E n → ℝ} (aff : Aff q) (fin : A.Finite) : Trim q A := by
  suffices aux : ∀ T : Finset (E n), ∀ V : Set (E n), V.Finite →
      (∀ x ∈ V, q x ≠ 0 → x ∈ T) → Trim q V from
    aux fin.toFinset A fin (fun _ h _ => fin.mem_toFinset.mpr h)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro V hV keep
    by_cases one : OneSide V q
    · rcases one_side (A:=univ) (fun x _ y _ => aff.2 x y) (subset_univ _) one with l|l
      · exact ⟨V,hV,Subset.rfl,fun _ m => l _ m,fun _ m _ => m⟩
      · exact ⟨∅,finite_empty,by simp,by simp,fun x m hx => False.elim (hx.not_le (l _ m))⟩
    unfold OneSide at one
    push_neg at one
    obtain ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩ := one
    have av := subset_convexHull ℝ V ha
    have bv := subset_convexHull ℝ V hb
    obtain ⟨z,hz,zero⟩ := zero_cross pa pb (aff.2 a b)
    have inside := (convex_convexHull ℝ V).segment_subset av bv hz
    have halve : ∀ x ∈ V, q x ≠ 0 →
        convexHull ℝ (insert z (V \ {x})) ⊆ convexHull ℝ V ∧
        Trim q (insert z (V \ {x})) := by
      intro x hx px
      have cut : convexHull ℝ (insert z (V \ {x})) ⊆ convexHull ℝ V :=
        convexHull_min (insert_subset_iff.mpr ⟨inside,(diff_subset _ _).trans
          (subset_convexHull ℝ V)⟩) (convex_convexHull ℝ V)
      refine ⟨cut,ih _ (Finset.erase_ssubset (keep x hx px)) _
        ((hV.diff _).insert _) ?_⟩
      intro y hy py
      rcases hy with e|⟨yv,ne⟩
      · exact False.elim (py ((congrArg q e).trans zero))
      · exact Finset.mem_erase.mpr ⟨ne,keep y yv py⟩
    obtain ⟨la,ca⟩ := halve a ha pa.ne'
    obtain ⟨lb,cb⟩ := halve b hb pb.ne

    obtain ⟨U,hu,su,qu,cu⟩ := ca
    obtain ⟨W,hw,sw,qw,cw⟩ := cb
    have left := subset_convexHull ℝ U
    have right := subset_convexHull ℝ W
    refine ⟨U ∪ W,hu.union hw,convexHull_min (union_subset (left.trans (su.trans la))
      (right.trans (sw.trans lb))) (convex_convexHull ℝ _),?_,?_⟩
    · have cv : Convex ℝ {x | q x ≤ 0} := by
        intro x hx y hy a b ha hb eq
        have v : a = 1-b := by linarith
        change q (a • x + b • y) ≤ 0
        have f := aff.2 x y b ⟨hb,by linarith⟩
        unfold mix at f
        rw [← v] at f
        rw [f]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
      exact fun _ m => convexHull_min (show U ∪ W ⊆ {x | q x ≤ 0} by
        rintro x (h|h)
        · exact qu _ (left h)
        · exact qw _ (right h)) cv m
    · intro x m neg
      rcases bisect_hull V ha hb (show a ≠ b from fun e => by subst b;linarith) hz m with l|l
      · exact convexHull_mono (subset_union_left U W) (cu x l neg)
      · exact convexHull_mono (subset_union_right U W) (cw x l neg)

lemma affine_separate (ne : x ≠ y) : ∃ q, Aff q ∧ q x < 0 ∧ 0 < q y := by
  have h : ∃ i, x i ≠ y i := by
    by_contra! h
    exact ne (PiLp.ext h)
  obtain ⟨i,b⟩ := h
  let a := (x i + y i)/2
  have c : Continuous (fun z : E n => z i) := (EuclideanSpace.proj i).continuous
  rcases lt_or_gt_of_ne b with l|l
  · refine ⟨fun z => z i - a,⟨c.sub continuous_const,?_⟩,by dsimp [a];linarith,by dsimp [a];linarith⟩
    intro x y t _
    simp only [mix_apply];ring
  · refine ⟨fun z => a - z i,⟨continuous_const.sub c,?_⟩,by dsimp [a];linarith,by dsimp [a];linarith⟩
    intro x y t _
    simp only [mix_apply];ring

theorem small_hull (fin : A.Finite) (o : B ∈ 𝓝 p) :
    ∃ W : Set (E n), W.Finite ∧ convexHull ℝ W ⊆ convexHull ℝ A ∩ B ∧
      ∀ᶠ x in 𝓝 p, x ∈ convexHull ℝ A → x ∈ convexHull ℝ W := by
  obtain ⟨O,ob,op,m⟩ := mem_nhds_iff.mp o
  let P := fun C : Set (E n) => ∀ S : Set (E n), S.Finite →
    ∃ W : Set (E n), W.Finite ∧ convexHull ℝ W ⊆ convexHull ℝ S ∧
      (∀ x ∈ convexHull ℝ W, x ∉ C) ∧
      ∀ᶠ x in 𝓝 p, x ∈ convexHull ℝ S → x ∈ convexHull ℝ W
  have comp := fin.isCompact_convexHull.inter_right op.isClosed_compl
  have aux : P (convexHull ℝ A ∩ Oᶜ) := by
    apply comp.induction_on (p:=P)
    · exact fun S fs => ⟨S,fs,Subset.rfl,fun _ _ => Set.not_mem_empty _,eventually_of_forall fun _ => id⟩
    · intro C D sub h S fs
      obtain ⟨W,a,b,c,e⟩ := h S fs
      exact ⟨W,a,b,fun _ v w => c _ v (sub w),e⟩
    · intro C D a b S fs
      obtain ⟨V,fv,l,v,e⟩ := a S fs
      obtain ⟨W,fw,k,w,g⟩ := b V fv
      exact ⟨W,fw,k.trans l,fun x h d => d.elim (v _ (k h)) (w _ h),
        (e.and g).mono fun _ h z => h.2 (h.1 z)⟩
    · intro y hy
      obtain ⟨q,a,h,b⟩ := affine_separate (show p ≠ y from fun z => hy.2 (z ▸ m))
      refine ⟨{x | 0 < q x},mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const a.1).mem_nhds b),?_⟩
      intro S fs
      obtain ⟨W,fw,sub,t,e⟩ := trim_hull a fs
      exact ⟨W,fw,sub,fun x hx => (t x hx).not_lt,
        ((a.1.tendsto p).eventually (gt_mem_nhds h)).mono (fun x hx v => e x v hx)⟩
  obtain ⟨W,fw,b,c,e⟩ := aux A fin
  exact ⟨W,fw,fun _ h => ⟨b h,ob (by_contradiction fun z => c _ h ⟨b h,z⟩)⟩,e⟩

end WeakFold.Euclid
end

/-! ## Padding -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def Buffer (D B A : Set (E n)) :=
  A ⊆ D ∧ ∀ p ∈ B, ∀ᶠ x in 𝓝 p, x ∈ D → x ∈ A

lemma Buffer.includes (h : Buffer D B A) (sub : B ⊆ D) : B ⊆ A :=
  fun _ m => (h.2 _ m).self_of_nhds (sub m)

lemma cells_empty (f : E n → E n) : Cells ∅ f :=
  ⟨∅,by simp,by simp⟩

lemma finite_buffer {C : Set (E n)} (comp : IsCompact B)
    (loc : ∀ p ∈ B, ∃ V : Set (E n), V ⊆ C ∧ Cells V f ∧
      ∀ᶠ x in 𝓝 p, x ∈ D → x ∈ V) :
    ∃ V : Set (E n), V ⊆ C ∧ Cells V f ∧ ∀ p ∈ B, ∀ᶠ x in 𝓝 p, x ∈ D → x ∈ V := by
  apply comp.induction_on (p:=fun S => ∃ V : Set (E n), V ⊆ C ∧ Cells V f ∧
    ∀ p ∈ S, ∀ᶠ x in 𝓝 p, x ∈ D → x ∈ V)
  · exact ⟨∅,empty_subset _,cells_empty _,by simp⟩
  · rintro _ _ sub ⟨V,a,b,c⟩
    exact ⟨V,a,b,fun x h => c _ (sub h)⟩
  · rintro _ _ ⟨V,a,b,c⟩ ⟨W,h,d,e⟩
    refine ⟨V ∪ W,union_subset a h,cells_union b d,?_⟩
    rintro x (m|m)
    · exact (c _ m).mono fun _ u v => Or.inl (u v)
    · exact (e _ m).mono fun _ u v => Or.inr (u v)
  · intro x hx
    obtain ⟨V,a,b,c⟩ := loc x hx
    exact ⟨{y | ∀ᶠ v in 𝓝 y, v ∈ D → v ∈ V},mem_nhdsWithin_of_mem_nhds c.eventually_nhds,
      V,a,b,fun _ m => m⟩

structure Padding (K : Complex n) (t : Finset (E n)) (k : ℕ) (N : FieldN n)
    (f g : E n → E n) (A : Set (E n)) : Prop where
  buffer : Buffer (body t) (Boundary K t k) A
  cells : Cells A g
  short : ShortOn A g
  color : Colored K A g
  agree : EqOn g f (Boundary K t k)
  law : BoundaryLaw K t k N f g

/-- Retain the boundary product on a neighborhood covered by finitely many convex hulls. -/
theorem boundary_padding (fin : K.faces.Finite) (sys : NormalSystem K N)
    (old : Prepared K N k f) (ht : t ∈ K.faces) :
    ∃ g A, Padding K t k N f g A := by
  obtain ⟨g,law⟩ := boundary_germs fin sys old.1 t
  obtain ⟨U,op,b,sh⟩ := boundary_thick fin sys old law ht
  let C := {x ∈ body t ∩ U | ∀ u, Carries K u x → Band ∅ u (g x)}
  have loc : ∀ p ∈ Boundary K t k, ∃ V : Set (E n), V ⊆ C ∧ Cells V g ∧
      ∀ᶠ x in 𝓝 p, x ∈ body t → x ∈ V := by
    intro p m
    obtain ⟨O,o,q,_,d,e⟩ := boundary_patch fin sys old.1 law ht m
    obtain ⟨W,fw,l,v⟩ := small_hull t.finite_toSet ((op.inter o).mem_nhds ⟨b m,q⟩)
    have j : convexHull ℝ W ⊆ body t ∩ O := fun _ a => ⟨(l a).1,(l a).2.2⟩
    have z : convexHull ℝ W ⊆ body t ∩ U := fun _ a => ⟨(l a).1,(l a).2.1⟩
    exact ⟨convexHull ℝ W,fun _ a => ⟨z a,e _ (j a)⟩,
      pieces_cells fw ((short_cont sh).mono z) (d.restrict j),v⟩
  obtain ⟨V,a,d,e⟩ := finite_buffer (boundary_compact fin _ _) loc
  exact ⟨g,V,⟨fun _ h => (a h).1.1,e⟩,d,fun _ h _ m => sh _ (a h).1 _ (a m).1,
    fun _ h => (a h).2,law.agree sys,law⟩

lemma Padding.anchors (a : Padding K t k N f g A) :
    Boundary K t k ⊆ A := a.buffer.includes (fun _ m => m.1)

lemma Padding.zero (ht : t ∈ K.faces)
    (a : Padding K t k N f g A) (hx : x ∈ A)
    (i : Fin n) (hi : i.val < k) (z : g x i = 0) : x ∈ Boundary K t k := by
  have m := a.buffer.1 hx
  obtain ⟨s,c⟩ := carries_exists (body_space ht m)
  have v := (a.color x hx s c i).2
  have l : s.card ≤ k := by
    by_contra! h
    exact (v.mpr ⟨by simp,by omega⟩) z
  exact ⟨m,body_space (K:=level K k) ⟨c.1,l⟩ c.2.1⟩

theorem Padding.closed (ht : t ∈ K.faces)
    (a : Padding K t k N f g A) (old : Prepared K N k f)
    (i : Fin n) (hi : i.val < k) (hx : x ∈ A) (hy : y ∈ A)
    (z : g x i = 0) (w : g y i = 0) (eq : dist (g x) (g y) = dist x y) :
    segment ℝ x y ⊆ A := by
  have mx := a.zero ht hx i hi z
  have my := a.zero ht hy i hi w
  rw [a.agree mx,a.agree my] at eq
  exact (boundary_tight old mx my eq).trans a.anchors

end WeakFold.Euclid
end
