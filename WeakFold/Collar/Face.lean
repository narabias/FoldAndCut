import WeakFold.Collar.Coordinates

/-!
# Filling a Euclidean simplex with a prescribed collar
-/

noncomputable section
namespace WeakFold.Euclid
open Set Geometry Filter Topology
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {K : Complex n} {s t u : Finset (E n)} {p x y : E n}
variable {A B D : Set (E n)} {f g : E n → E n} {N : FieldN n} {k : ℕ}

def BlockRange (s t : Finset (E n)) (e : Fin k ↪ Fin n) :=
  ∀ i : Fin n, i ∈ range e ↔ s.card ≤ i.val + 1 ∧ i.val + 1 < t.card

lemma block_exists (b : t.card ≤ n) (a : s.card - 1 + k + 1 = t.card) :
    ∃ e : Fin k ↪ Fin n, BlockRange s t e := by
  let e : Fin k ↪ Fin n := ⟨fun j => ⟨s.card - 1 + j.val,by have := j.isLt;omega⟩,by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  refine ⟨e,?_⟩
  intro i
  constructor
  · rintro ⟨j,rfl⟩
    dsimp [e]
    have := j.isLt
    omega
  · intro m
    refine ⟨⟨i.val - (s.card-1),by omega⟩,Fin.ext ?_⟩
    dsimp [e]
    omega

lemma Band.support {e : Fin k ↪ Fin n} (r : BlockRange s t e) (a : Band s u x)
    (sub : u ⊆ t) : Supported e x := by
  intro i out
  by_contra ne
  obtain ⟨l,b⟩ := (a i).2.mp ne
  exact out ((r i).mpr ⟨l,b.trans_le (Finset.card_le_card sub)⟩)

/-- Extend only in the active coordinates, leaving all other coordinates zero. -/
theorem fill_simplex (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (sys : NormalSystem K N) (old : Prepared K N k f) (ht : t ∈ K.faces) (ct : t.card = k+1) :
    ∃ h, FaceFill K N k f t h := by
  obtain ⟨g,A,a⟩ := boundary_padding fin sys old ht
  obtain ⟨e,r⟩ := block_exists (s:=∅) (k:=k) (bound t ht) (by simp [ct])
  have d : BlockData A e g := by
    refine ⟨a.cells,a.short,?_,?_,?_⟩
    · intro x m i
      obtain ⟨u,c⟩ := carries_exists (body_space ht (a.buffer.1 m))
      exact (a.color x m u c i).1
    · intro x m
      obtain ⟨u,c⟩ := carries_exists (body_space ht (a.buffer.1 m))
      exact (a.color x m u c).support r (c.2.2 _ ht (a.buffer.1 m))
    · intro i hi x hx y hy
      have l := ((r i).mp hi).2
      exact a.closed ht old i (by omega) hx hy
  obtain ⟨L,h⟩ := subspace_coordinates (e:=e) (k:=k) (Dir t) (by have := dir_rank ht;omega)
  have iso : IsoOnD (body t) L := fun _ m _ b => coordinate_iso h (body_sub m b)
  obtain ⟨F,v⟩ := block_extension a.buffer.1 d iso
  refine ⟨F,pieces_cells t.finite_toSet (short_cont v.short) v.pieces,
    fun _ m _ l => v.short _ m.2.1 _ l.2.1,?_,?_,?_⟩
  · intro x c i
    refine ⟨v.pos _ _,?_⟩
    rw [← r i]
    refine ⟨fun ne => by_contradiction (fun out => ne (v.supp x i out)),?_⟩
    intro m z
    have l := v.zero i m x c.2.1 z
    have q := (a.color _ l _ c i).2.mpr ((r i).mp m)
    rw [v.agree l] at z
    exact q z
  · exact fun _ m => (v.agree (a.anchors m)).trans (a.agree m)
  · intro s st p c
    have l := Finset.card_lt_card st
    have m : p ∈ Boundary K t k :=
      ⟨body_mono st.1 c.2.1,body_space (K:=level K k) ⟨c.1,by omega⟩ c.2.1⟩
    filter_upwards [a.buffer.2 p m,a.law p m s c] with x b q
    intro w
    exact (v.agree (b w)).trans (q (body_space ht w))

/-- Supply all higher-dimensional face fillings for the ascending induction. -/
theorem higher_faces (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (sys : NormalSystem K N) : HigherFaces K N :=
  fun _ _ _ old _ ht ct => fill_simplex fin bound sys old ht ct

theorem from_normals (fin : K.faces.Finite) (bound : ∀ u ∈ K.faces, u.card ≤ n)
    (sys : NormalSystem K N) : Conclusion K :=
  assemble_levels fin bound sys (higher_faces fin bound sys)

end WeakFold.Euclid
end
