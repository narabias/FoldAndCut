import WeakFold.Statement
import Mathlib.Analysis.Convex.Join
import WeakFold.Compression.Euclidean

/-!
# Finite cuts and stability under composition
-/

/-! ## Cuts -/

noncomputable section
open Set
open scoped Classical
namespace WeakFold.Euclid
variable {n : ℕ}

/-- The two hulls share the new vertex z. -/
lemma bisect_hull (S : Set (E n)) {a b z : E n} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
    (hz : z ∈ segment ℝ a b) :
    convexHull ℝ S ⊆ convexHull ℝ (insert z (S \ {a})) ∪ convexHull ℝ (insert z (S \ {b})) := by
  let W := insert z (S \ {a,b})
  have sw : S ⊆ ({a,b} : Set (E n)) ∪ W := by
    intro x hx
    by_cases h : x ∈ ({a,b} : Set (E n))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hx,h⟩)
  have e := convexHull_mono (𝕜:=ℝ) sw
  rw [convexHull_union (by simp) (show W.Nonempty from ⟨z,Or.inl rfl⟩),convexHull_pair] at e
  have hseg : segment ℝ a b ⊆ segment ℝ z b ∪ segment ℝ a z := by
    intro x hx
    by_cases l : a = x
    · exact Or.inr (l ▸ left_mem_segment ℝ a z)
    by_cases r : b = x
    · exact Or.inl (r ▸ right_mem_segment ℝ z b)
    have hz' : z ∈ range (AffineMap.lineMap a b : ℝ → E n) := by
      rw [segment_eq_image_lineMap] at hz
      exact image_subset_range _ _ hz
    rcases openSegment_subset_union a b hz' (mem_openSegment_of_ne_left_right l r hx)
      with he|he|he
    · exact Or.inl (he.symm ▸ left_mem_segment ℝ z b)
    · exact Or.inr (openSegment_subset_segment _ _ _ he)
    · exact Or.inl (openSegment_subset_segment _ _ _ he)
  apply e.trans
  apply (convexJoin_mono_left hseg).trans
  rw [convexJoin_union_left]
  apply union_subset_union
  · apply convexJoin_subset _ _ (convex_convexHull ℝ _)
    · rw [← convexHull_pair]
      exact convexHull_mono (by intro x h; rcases h with h|h; exact Or.inl h; rw [show x = b from h]; exact Or.inr ⟨hb, Ne.symm ab⟩)
    · apply convexHull_mono
      exact insert_subset_insert (diff_subset_diff_right (by simp))
  · apply convexJoin_subset _ _ (convex_convexHull ℝ _)
    · rw [← convexHull_pair]
      exact convexHull_mono (by intro x h; rcases h with h|h; rw [show x = a from h]; exact Or.inr ⟨ha,ab⟩; exact Or.inl h)
    · apply convexHull_mono
      exact insert_subset_insert (diff_subset_diff_right (by simp))

lemma cells_union {A B : Set (E n)} {f : E n → E n}
    (ha : Cells A f) (hb : Cells B f) : Cells (A ∪ B) f := by
  obtain ⟨a,sa,ca⟩ := ha
  obtain ⟨b,sb,cb⟩ := hb
  refine ⟨a ∪ b,?_,?_⟩
  · rw [Finset.coe_union]
    exact union_subset_union sa sb
  intro p hp
  rw [Finset.coe_union]
  rcases hp with hp | hp
  · obtain ⟨w,u,v,t,l⟩ := ca p hp
    exact ⟨w,u.trans (subset_union_left _ _),v,t.trans (subset_union_left _ _),l⟩
  · obtain ⟨w,u,v,t,l⟩ := cb p hp
    exact ⟨w,u.trans (subset_union_right _ _),v,t.trans (subset_union_right _ _),l⟩

def LinearOnCell (A : Set (E n)) (q : E n → ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ t ∈ Icc (0:ℝ) 1,
    q (mix x y t) = (1-t)*q x + t*q y

def OneSide (A : Set (E n)) (q : E n → ℝ) :=
  (∀ x ∈ A, q x ≤ 0) ∨ (∀ x ∈ A, 0 ≤ q x)

lemma one_side {V A : Set (E n)} {q : E n → ℝ} (aff : LinearOnCell A q)
    (sub : convexHull ℝ V ⊆ A) (side : OneSide V q) : OneSide (convexHull ℝ V) q := by
  rcases side with h|h
  · left
    have cv : Convex ℝ {x | x ∈ convexHull ℝ V ∧ q x ≤ 0} := by
      intro x hx y hy a b ha hb e
      have ea : a = 1-b := by linarith
      subst a
      refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb e,?_⟩
      change q (mix x y b) ≤ 0
      rw [aff _ (sub hx.1) _ (sub hy.1) b ⟨hb,by linarith⟩]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.2)
    exact fun x hx => (convexHull_min (t:={x | x ∈ convexHull ℝ V ∧ q x ≤ 0}) (fun y hy => ⟨subset_convexHull ℝ V hy,h y hy⟩) cv hx).2
  · right
    have cv : Convex ℝ {x | x ∈ convexHull ℝ V ∧ 0 ≤ q x} := by
      intro x hx y hy a b ha hb e
      have ea : a = 1-b := by linarith
      subst a
      refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb e,?_⟩
      change 0 ≤ q (mix x y b)
      rw [aff _ (sub hx.1) _ (sub hy.1) b ⟨hb,by linarith⟩]
      exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
    exact fun x hx => (convexHull_min (t:={x | x ∈ convexHull ℝ V ∧ 0 ≤ q x}) (fun y hy => ⟨subset_convexHull ℝ V hy,h y hy⟩) cv hx).2

lemma zero_cross {q : E n → ℝ} {a b : E n} (ha : 0 < q a) (hb : q b < 0)
    (line : ∀ t ∈ Icc (0:ℝ) 1, q (mix a b t) = (1-t)*q a + t*q b) :
    ∃ z ∈ segment ℝ a b, q z = 0 := by
  have pos : 0 < q a - q b := by linarith
  let t := q a / (q a - q b)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos ha pos).le,(div_le_iff pos).mpr (by linarith)⟩
  refine ⟨mix a b t,⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,?_⟩
  rw [line _ ht]
  have e : t*(q a-q b) = q a := div_mul_cancel₀ _ pos.ne'
  linarith

lemma one_cut {q : E n → ℝ} {f : E n → E n} {A : Set (E n)}
    (aff : LinearOnCell A q)
    (leaf : ∀ W : Set (E n), W.Finite → convexHull ℝ W ⊆ A →
      OneSide (convexHull ℝ W) q → Cells (convexHull ℝ W) f)
    (S : Set (E n)) (fin : S.Finite) (sub : convexHull ℝ S ⊆ A) :
    Cells (convexHull ℝ S) f := by
  suffices aux : ∀ T : Finset (E n), ∀ V : Set (E n), V.Finite → convexHull ℝ V ⊆ A →
      (∀ x ∈ V, q x ≠ 0 → x ∈ T) → Cells (convexHull ℝ V) f from
    aux fin.toFinset S fin sub (fun _ h _ => fin.mem_toFinset.mpr h)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro V hV u keep
    by_cases one : OneSide V q
    · exact leaf V hV u (one_side aff u one)
    unfold OneSide at one
    push_neg at one
    obtain ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩ := one
    have av := subset_convexHull ℝ V ha
    have bv := subset_convexHull ℝ V hb
    obtain ⟨z,hz,zero⟩ := zero_cross pa pb (aff a (u av) b (u bv))
    have inside := (convex_convexHull ℝ V).segment_subset av bv hz
    have halve : ∀ x ∈ V, q x ≠ 0 →
        convexHull ℝ (insert z (V \ {x})) ⊆ convexHull ℝ V ∧
        Cells (convexHull ℝ (insert z (V \ {x}))) f := by
      intro x hx px
      have cut : convexHull ℝ (insert z (V \ {x})) ⊆ convexHull ℝ V :=
        convexHull_min (insert_subset_iff.mpr ⟨inside,(diff_subset _ _).trans
          (subset_convexHull ℝ V)⟩) (convex_convexHull ℝ V)
      refine ⟨cut,ih _ (Finset.erase_ssubset (keep x hx px)) _
        ((hV.diff _).insert _) (cut.trans u) ?_⟩
      intro y hy py
      rcases hy with e|⟨yv,ne⟩
      · exact False.elim (py ((congrArg q e).trans zero))
      · exact Finset.mem_erase.mpr ⟨ne,keep y yv py⟩
    obtain ⟨la,ca⟩ := halve a ha pa.ne'
    obtain ⟨lb,cb⟩ := halve b hb pb.ne
    have eq := subset_antisymm (bisect_hull V ha hb
      (show a ≠ b from fun e => by subst b; linarith) hz) (union_subset la lb)
    rw [eq]
    exact cells_union ca cb

end WeakFold.Euclid
end

/-! ## Refine -/

noncomputable section
open Set
open scoped Classical
namespace WeakFold.Euclid
variable {n : ℕ}

lemma cuts {D : Type} (q : D → E n → ℝ) {f : E n → E n}
    {A : Set (E n)} (aff : ∀ i, LinearOnCell A (q i)) (l : List D)
    (leaf : ∀ W : Set (E n), W.Finite → convexHull ℝ W ⊆ A →
      (∀ i ∈ l, OneSide (convexHull ℝ W) (q i)) → Cells (convexHull ℝ W) f)
    (S : Set (E n)) (fin : S.Finite) (sub : convexHull ℝ S ⊆ A) :
    Cells (convexHull ℝ S) f := by
  induction l generalizing A S with
  | nil => exact leaf S fin sub (by simp)
  | cons i l ih =>
    apply one_cut (aff i) _ S fin sub
    intro W hw sw side
    have a : ∀ j, LinearOnCell (convexHull ℝ W) (q j) :=
      fun j x hx y hy => aff j x (sw hx) y (sw hy)
    apply ih a _ W hw Subset.rfl
    intro V hv sv c
    apply leaf V hv (sv.trans sw)
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · rcases side with h|h
      · exact Or.inl (fun x hx => h x (sv hx))
      · exact Or.inr (fun x hx => h x (sv hx))
    · exact c k h

lemma one_cell {f P : E n → E n} (pf : PolyFold P)
    {V : Set (E n)} (hv : V.Finite)
    (iso : ∀ x ∈ convexHull ℝ V, ∀ y ∈ convexHull ℝ V,
      dist (f x) (f y) = dist x y) : Cells (convexHull ℝ V) (P ∘ f) := by
  classical
  obtain ⟨_,D,fd,q,aff,cell⟩ := pf
  letI : Finite D := fd
  letI := Fintype.ofFinite D
  have a : ∀ i, LinearOnCell (convexHull ℝ V) (q i ∘ f) := by
    intro i x hx y hy t ht
    have m : mix x y t ∈ convexHull ℝ V :=
      convex_convexHull ℝ V hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    have eq := rigid ht (iso x hx y hy) (iso _ hx _ m).le (iso _ hy _ m).le
    simp only [Function.comp_apply,eq,(aff i).2 (f x) (f y) t ht]
  apply cuts _ a (Finset.univ.toList) _ V hv Subset.rfl
  intro W hw sw side
  have same : ∀ x ∈ convexHull ℝ W, ∀ y ∈ convexHull ℝ W,
      dist ((P ∘ f) x) ((P ∘ f) y) = dist x y := by
    intro x hx y hy
    let m := mix x y (1/2)
    obtain ⟨L,hL,h⟩ := cell (f m)
    have both : ∀ i, q i (f m) ≤ 0 → q i (f x) ≤ 0 ∧ q i (f y) ≤ 0 := by
      intro i e
      rcases side i (by simp) with u|u
      · exact ⟨u _ hx,u _ hy⟩
      · have ha : 0 ≤ q i (f x) := u _ hx
        have hb : 0 ≤ q i (f y) := u _ hy
        have avg := a i x (sw hx) y (sw hy) (1/2) (by constructor <;> norm_num)
        simp only [Function.comp_apply] at avg
        change q i (f m) = _ at avg
        constructor <;> linarith
    simp only [Function.comp_apply]
    rw [h _ (fun i e => (both i e).1),h _ (fun i e => (both i e).2),
      hL _ _,iso _ (sw hx) _ (sw hy)]
  refine ⟨hw.toFinset,?_,fun x hx => ⟨W,?_,hx,Subset.rfl,same⟩⟩
  · simpa only [hw.coe_toFinset] using subset_convexHull ℝ W
  · rw [hw.coe_toFinset]

lemma cells_glue {A : Set (E n)} {g : E n → E n} {I : Type} [Finite I]
    (U : I → Set (E n)) (sub : ∀ i, U i ⊆ A) (cover : ∀ x ∈ A, ∃ i, x ∈ U i)
    (piece : ∀ i, Cells (U i) g) : Cells A g := by
  choose V s h using piece
  have fin : (⋃ i, (V i : Set (E n))).Finite := finite_iUnion fun i => (V i).finite_toSet
  refine ⟨fin.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (fin.mem_toFinset.mp hx)
    exact sub i (s i hi)
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  obtain ⟨W,sw,hw,u,eq⟩ := h i x hi
  exact ⟨W,fun z hz => fin.mem_toFinset.mpr (mem_iUnion.mpr ⟨i,sw hz⟩),
    hw,u.trans (sub i),eq⟩

theorem cells_comp {A : Set (E n)} {f P : E n → E n} (c : Cells A f)
    (p : PolyFold P) : Cells A (P ∘ f) := by
  obtain ⟨V,_,cover⟩ := c
  let J := {W : Set (E n) // W ⊆ ↑V ∧ convexHull ℝ W ⊆ A ∧
    ∀ x ∈ convexHull ℝ W, ∀ y ∈ convexHull ℝ W, dist (f x) (f y) = dist x y}
  haveI : Finite J := by
    apply Finite.of_injective (fun j : J => fun x : ↥V => decide (x.val ∈ j.val))
    intro i j h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ V
    · simpa using congrFun h ⟨x,hx⟩
    · exact iff_of_false (fun hi => hx (i.property.1 hi)) (fun hj => hx (j.property.1 hj))
  refine cells_glue (fun j : J => convexHull ℝ j.val) (fun j => j.property.2.1) ?_
    (fun j => one_cell p (V.finite_toSet.subset j.property.1) j.property.2.2)
  intro x hx
  obtain ⟨W,wv,hw,hA,iso⟩ := cover _ hx
  exact ⟨⟨W,wv,hA,iso⟩,hw⟩

end WeakFold.Euclid
end
