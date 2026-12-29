import WeakFold.Polyhedra.Rigidity

/-!
# Gluing local representatives and thickening shortness
-/

/-! ## Local representatives -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def GermEq (D : Set (E n)) (p : E n) (g h : E n → E n) :=
  ∀ᶠ x in 𝓝 p, x ∈ D → g x = h x

/-- Realize compatible relative germs along a compact set by one function. -/
theorem glue_germs (comp : IsCompact B) (G : E n → E n → E n)
    (agree : ∀ p ∈ B, ∀ᶠ q in 𝓝 p, q ∈ B → GermEq D q (G p) (G q)) :
    ∃ f, ∀ p ∈ B, GermEq D p f (G p) := by
  have aux (p : B) := Metric.nhds_basis_closedBall.mem_iff.mp (agree _ p.property)
  choose r pos sub using aux
  obtain ⟨J,cover⟩ := comp.elim_finite_subcover (fun p : B => Metric.ball p.val (r p))
    (fun _ => Metric.isOpen_ball) (fun p m => mem_iUnion.mpr ⟨⟨p,m⟩,Metric.mem_ball_self (pos _)⟩)
  let C (i : J) := Metric.closedBall i.val.val (r i.val)
  have ex : ∀ x, ∃ z : E n, (∃ i, x ∈ C i) → ∃ i, x ∈ C i ∧ z = G i.val.val x := by
    intro x
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i,b⟩ := h
      exact ⟨_,fun _ => ⟨i,b,rfl⟩⟩
    · exact ⟨0,fun m => False.elim (h m)⟩
  choose f a using ex
  refine ⟨f,?_⟩
  intro p m
  have all : ∀ᶠ x in 𝓝 p, ∀ i : J, x ∈ C i → x ∈ D → G i.val.val x = G p x := by
    apply eventually_all.mpr
    intro i
    by_cases h : p ∈ C i
    · filter_upwards [show ∀ᶠ x in 𝓝 p, x ∈ D → G i.val.val x = G p x from
        sub i.val h m] with x e using fun _ => e
    · have closed : IsClosed (C i) := isClosed_le (continuous_id.dist continuous_const) continuous_const
      filter_upwards [closed.isOpen_compl.mem_nhds h] with x b using fun v => False.elim (b v)
  obtain ⟨i,hi,w⟩ := mem_iUnion₂.mp (cover m)
  filter_upwards [all,Metric.isOpen_ball.mem_nhds w] with x e b
  intro d
  obtain ⟨j,hj,z⟩ := a x ⟨⟨i,hi⟩,Metric.ball_subset_closedBall b⟩
  exact z.trans (e j hj d)

lemma PiecesOn.congr (a : PiecesOn A f) (h : EqOn f g A) : PiecesOn A g := by
  obtain ⟨I,fi,c,b⟩ := a
  refine ⟨I,fi,c,?_⟩
  intro x y e
  rw [← h x.property,← h y.property]
  exact b x y e

lemma PiecesOn.union (a : PiecesOn A f) (b : PiecesOn B f) : PiecesOn (A ∪ B) f := by
  obtain ⟨I,fi,c,h⟩ := a
  obtain ⟨J,fj,d,l⟩ := b
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  let tag : ↥(A ∪ B) → I ⊕ J := fun x => if m : x.val ∈ A then .inl (c ⟨_,m⟩)
    else .inr (d ⟨_,x.property.resolve_left m⟩)
  refine ⟨I ⊕ J,inferInstance,tag,?_⟩
  intro x y e
  dsimp only [tag] at e
  split at e <;> split at e
  · rename_i u v
    exact h ⟨_,u⟩ ⟨_,v⟩ (Sum.inl.inj e)
  · contradiction
  · contradiction
  · rename_i u v
    exact l ⟨_,x.property.resolve_left u⟩ ⟨_,y.property.resolve_left v⟩ (Sum.inr.inj e)

lemma pieces_compact (comp : IsCompact A)
    (near : ∀ x ∈ A, ∃ U ∈ 𝓝 x, PiecesOn (A ∩ U) f) : PiecesOn A f := by
  apply comp.induction_on (p:=fun S => PiecesOn S f)
  · exact ⟨Unit,inferInstance,fun _ => (),fun x => False.elim x.property⟩
  · exact fun _ _ sub h => h.restrict sub
  · exact fun _ _ a b => a.union b
  · intro x m
    obtain ⟨U,u,b⟩ := near x m
    exact ⟨A ∩ U,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds u),b⟩

lemma cells_pieces (d : Cells A f) : PiecesOn A f := by
  obtain ⟨V,_,cov⟩ := d
  have a : ∀ x : A, ∃ S : Set V, let W := (Subtype.val '' S : Set (E n))
      x.val ∈ convexHull ℝ W ∧ ∀ y ∈ convexHull ℝ W, ∀ z ∈ convexHull ℝ W,
        dist (f y) (f z) = dist y z := by
    intro x
    obtain ⟨W,sub,m,_,e⟩ := cov _ x.property
    refine ⟨Subtype.val ⁻¹' W,?_⟩
    dsimp only
    rw [image_preimage_eq_of_subset (by simpa using sub : W ⊆ range (@Subtype.val _ (· ∈ V)))]
    exact ⟨m,e⟩
  choose tag h using a
  refine ⟨Set V,inferInstance,tag,?_⟩
  intro x y eq
  have m := (h x).1
  rw [eq] at m
  exact (h y).2 _ m _ (h y).1

end WeakFold.Euclid
end

/-! ## Uniform thickening -/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

open Metric

def LocShort (D : Set (E n)) (f : E n → E n) (p : E n) :=
  ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ShortOn (D ∩ U) f

lemma LocShort.cont (h : LocShort D f p) (m : p ∈ D) : ContinuousWithinAt f D p := by
  obtain ⟨U,o,l,b⟩ := h
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,v⟩ := Metric.isOpen_iff.mp o _ l
  refine ⟨min ε δ,lt_min he hd,?_⟩
  intro y hy d
  exact lt_of_le_of_lt (b y ⟨hy,v (lt_min_iff.mp d).2⟩ p ⟨m,l⟩) (lt_min_iff.mp d).1

theorem short_segment (sub : segment ℝ x y ⊆ D) (near : ∀ p ∈ segment ℝ x y, LocShort D f p) :
    dist (f x) (f y) ≤ dist x y := by
  let S := segment ℝ x y
  have comp : IsCompact S := by
    rw [show S = _ from segment_eq_image ℝ x y]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  choose U op m h using (fun p : S => near p.val p.property)
  obtain ⟨δ,hd,e⟩ := lebesgue_number_lemma_of_metric comp op
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,m ⟨z,hz⟩⟩)
  have step (k : ℕ) : ∀ a ∈ S, ∀ b ∈ S, (1/2:ℝ)^k * dist a b < δ →
      dist (f a) (f b) ≤ dist a b := by
    induction k with
    | zero =>
      intro a ha b hb d
      rw [pow_zero,one_mul] at d
      obtain ⟨i,c⟩ := e a ha
      exact h i _ ⟨sub ha,c (mem_ball_self hd)⟩ _ ⟨sub hb,c (mem_ball.mpr (by rw [dist_comm];exact d))⟩
    | succ k ih =>
      intro a ha b hb d
      have z : midpoint ℝ a b ∈ S :=
        (convex_segment x y).segment_subset ha hb (midpoint_mem_segment _ _)
      have l : dist a (midpoint ℝ a b) = 1/2 * dist a b := by
        rw [dist_left_midpoint (𝕜:=ℝ)];norm_num
      have r : dist (midpoint ℝ a b) b = 1/2 * dist a b := by
        rw [dist_midpoint_right (𝕜:=ℝ)];norm_num
      rw [pow_succ,mul_assoc] at d
      have q := ih _ ha _ z (by rw [l];exact d)
      have v := ih _ z _ hb (by rw [r];exact d)
      exact (dist_triangle _ _ _).trans ((add_le_add q v).trans (by rw [l,r];linarith))
  by_cases eq : x = y
  · rw [eq,dist_self,dist_self]
  have pos := dist_pos.mpr eq
  obtain ⟨k,l⟩ := exists_pow_lt_of_lt_one (div_pos hd pos) (show (1/2:ℝ)<1 by norm_num)
  exact step k x (left_mem_segment _ _ _) y (right_mem_segment _ _ _) ((lt_div_iff pos).mp l)

lemma segment_open {O : Set (E n)} (op : IsOpen O) (h : segment ℝ x y ⊆ O) :
    ∀ᶠ z : E n × E n in 𝓝 (x,y), segment ℝ z.1 z.2 ⊆ O := by
  let m : ℝ × E n × E n → E n := fun z => mix z.2.1 z.2.2 z.1
  have c : Continuous m :=
    ((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))
  have e : Icc (0:ℝ) 1 ×ˢ {(x,y)} ⊆ m ⁻¹' O := by
    rintro ⟨r,z⟩ ⟨hr,hz⟩
    change z = (x,y) at hz
    subst z
    apply h
    rw [segment_eq_image]
    exact ⟨r,hr,rfl⟩
  obtain ⟨U,V,_,o,b,v,g⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton (op.preimage c) e
  filter_upwards [o.mem_nhds (v (mem_singleton _))] with z d
  rw [segment_eq_image]
  rintro _ ⟨r,hr,rfl⟩
  exact g (show (r,z) ∈ U ×ˢ V from ⟨b hr,d⟩)

/-- Equality pairs need local control along their entire segment. -/
theorem thick_short_path (comp : IsCompact B) (sub : B ⊆ D) (cv : Convex ℝ D)
    (short : ShortOn B f) (tight : ∀ x ∈ B, ∀ y ∈ B,
      dist (f x) (f y) = dist x y → ∀ z ∈ segment ℝ x y, LocShort D f z)
    (near : ∀ p ∈ B, LocShort D f p) :
    ∃ U : Set (E n), IsOpen U ∧ B ⊆ U ∧ ShortOn (D ∩ U) f := by
  let O := {p | LocShort D f p}
  have op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨U,u,m,h⟩
    exact mem_of_superset (u.mem_nhds m) (fun x b => ⟨U,u,b,h⟩)
  let R := {z : E n × E n | z ∈ D ×ˢ D → dist (f z.1) (f z.2) ≤ dist z.1 z.2}
  have e : B ×ˢ B ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    rcases (short x hx y hy).eq_or_lt with eq|lt
    · have h : segment ℝ x y ⊆ O := fun z m => tight _ hx _ hy eq z m
      filter_upwards [segment_open op h] with z a
      intro d
      exact short_segment (cv.segment_subset d.1 d.2) (fun _ b => a b)
    · have c : ContinuousWithinAt (fun z : E n × E n => dist (f z.1) (f z.2))
          (D ×ˢ D) (x,y) := by
        have a := (near _ hx).cont (sub hx)
        have b := (near _ hy).cont (sub hy)
        exact (a.comp continuous_fst.continuousWithinAt (fun _ m => m.1)).dist
          (b.comp continuous_snd.continuousWithinAt (fun _ m => m.2))
      have v := c.eventually_lt (continuous_fst.dist continuous_snd).continuousWithinAt lt
      filter_upwards [eventually_nhdsWithin_iff.mp v] with z b using fun m => (b m).le
  obtain ⟨U,V,u,v,a,b,h⟩ := generalized_tube_lemma comp comp isOpen_interior e
  exact ⟨U ∩ V,u.inter v,subset_inter a b,fun x hx y hy =>
    interior_subset (h (show (x,y) ∈ U ×ˢ V from ⟨hx.2.1,hy.2.2⟩)) ⟨hx.1,hy.1⟩⟩

theorem thick_short (comp : IsCompact B) (sub : B ⊆ D) (cv : Convex ℝ D)
    (short : ShortOn B f) (tight : ∀ x ∈ B, ∀ y ∈ B,
      dist (f x) (f y) = dist x y → segment ℝ x y ⊆ B)
    (near : ∀ p ∈ B, LocShort D f p) :
    ∃ U : Set (E n), IsOpen U ∧ B ⊆ U ∧ ShortOn (D ∩ U) f :=
  thick_short_path comp sub cv short
    (fun x a y b e z m => near z (tight x a y b e m)) near

end WeakFold.Euclid
end
