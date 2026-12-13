module

public import AEC.Section9.CubeChain
public import AEC.Section9.MarkLayout

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: AEC/Section9/text.md:58
- step: Its objects are systems indexed by the subsets of {1,..., n}, with the prescribed marks and
  componentwise strong arrows.
- note: the marks of a compatible sequence `C_0, C_1, …` (`CubeChain`) are the root marks of `C_0`
  (the fixed names) and the components of the axis marks, each copied to the vertices of every
  later layer. `CubeChain.kind` reads off which of these a mark is. A mark is determined by its
  vertex and its kind (`CubeChain.mark_ext`), and its label is determined by them as well
  (`CubeChain.lab_eq_of_kind`). Permitted arrows preserve labels and hence kinds
  (`CubeChain.kind_eq_of_lab`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace CubeScheme

variable {n : ℕ}

/-- An occurrence of a cube object, read in subset coordinates. -/
def occOf {C : CubeScheme K n} {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {X : C.W.Object μ hμ}
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) :
    Σ s : Set (Fin n), ((C.faces hμ X).obj s).carrier :=
  ⟨o.1.down, o.2⟩

theorem occOf_injective {C : CubeScheme K n} {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    {X : C.W.Object μ hμ} : Function.Injective (occOf (C := C) (X := X)) := by
  rintro ⟨⟨s⟩, x⟩ ⟨⟨t⟩, y⟩ h
  have h' : (⟨s, x⟩ : Σ s : Set (Fin n), ((C.faces hμ X).obj s).carrier) = ⟨t, y⟩ := h
  cases h'
  rfl

theorem layerFace_lower_ne_upper (s t : Set (Fin n)) : layerFace false s ≠ layerFace true t := by
  intro h
  have hl : Fin.last n ∈ layerFace (n := n) true t := Set.mem_insert _ _
  rw [← h] at hl
  obtain ⟨i, _, hi⟩ := hl
  exact Fin.castSucc_ne_last i hi

theorem layerFace_upper_ne_empty (t : Set (Fin n)) : layerFace true t ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨Fin.last n, Set.mem_insert _ _⟩

theorem layerFace_lower_eq_empty {s : Set (Fin n)} (h : layerFace false s = ∅) : s = ∅ := by
  simpa [layerFace] using h

namespace Increment

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)} {p : StationaryPrescription K _ C.W}

/-- The label of a successor mark, read through its three kinds. -/
theorem lab_eq (step : Increment C D p) {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    (d : D.markData.idx A) :
    D.markData.lab A d = step.markLabel (Sum.map (C.markData.lab (step.lower.obj A))
      (Sum.map (C.markData.lab (step.upper.obj A)) (p.arity _ (step.lower.obj A)))
        (step.markIdx A d)) := by
  obtain ⟨i, rfl⟩ := (step.markIdx A).symm.surjective d
  simp only [Equiv.apply_symm_apply]
  rcases i with i | i | i
  · exact (step.mark_lower A i).2
  · exact (step.mark_upper A i).2
  · exact (step.mark_axis A i).2

theorem lower_vmap_ne_upper (step : Increment C D p) (v w : (cubeShape.{u} n).Vertex) :
    step.lower.vmap v ≠ step.upper.vmap w := by
  intro h
  have := congrArg ULift.down h
  rw [show v = ⟨v.down⟩ from rfl, show w = ⟨w.down⟩ from rfl, step.lower.face,
    step.upper.face] at this
  exact layerFace_lower_ne_upper _ _ this

end Increment

end CubeScheme

namespace CubeChain

variable {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
  (ch : CubeChain W r)

/-- The kinds of marks along a chain: a root mark of `C_0` (a fixed name) or a component of an
axis mark. -/
def Kind : Type u := (ch.C 0).markData.Label ⊕ ULift.{u} ℕ

/-- The kind of a mark of a `C_n`-object. A mark of a layer keeps its kind; the mark added by the
increment `C_{n+1} = (C_n)^b` has the kind of its component. -/
def kind : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C n).W.eligible}
    (X : (ch.C n).W.Object μ hμ), (ch.C n).markData.idx X → ch.Kind
  | 0, _, _, X, i => Sum.inl ((ch.C 0).markData.lab X i)
  | n + 1, _, _, A, d =>
    Sum.elim (kind n ((ch.step n).lower.obj A))
      (Sum.elim (kind n ((ch.step n).upper.obj A))
        (fun j => Sum.inr ⟨((ch.p n).arity _ ((ch.step n).lower.obj A) j).val⟩))
      ((ch.step n).markIdx A d)

variable {ch}

theorem kind_zero {μ} {hμ : μ ∈ (ch.C 0).W.eligible} (X : (ch.C 0).W.Object μ hμ) (i) :
    ch.kind 0 X i = Sum.inl ((ch.C 0).markData.lab X i) := rfl

theorem kind_lower {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (i) :
    ch.kind (n + 1) A (((ch.step n).markIdx A).symm (.inl i)) =
      ch.kind n ((ch.step n).lower.obj A) i := by
  simp [kind]

theorem kind_upper {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (i) :
    ch.kind (n + 1) A (((ch.step n).markIdx A).symm (.inr (.inl i))) =
      ch.kind n ((ch.step n).upper.obj A) i := by
  simp only [kind, Equiv.apply_symm_apply]
  rfl

theorem kind_axis {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (j) :
    ch.kind (n + 1) A (((ch.step n).markIdx A).symm (.inr (.inr j))) =
      Sum.inr ⟨((ch.p n).arity _ ((ch.step n).lower.obj A) j).val⟩ := by
  simp only [kind, Equiv.apply_symm_apply]
  rfl

/-- **Permitted arrows preserve kinds.** Equal labels give equal kinds, also between objects
at different levels. -/
theorem kind_eq_of_lab : ∀ (n : ℕ) {μ ν : Cardinal.{u}} {hμ : μ ∈ (ch.C n).W.eligible}
    {hν : ν ∈ (ch.C n).W.eligible} (X : (ch.C n).W.Object μ hμ) (Y : (ch.C n).W.Object ν hν)
    (i : (ch.C n).markData.idx X) (j : (ch.C n).markData.idx Y),
    (ch.C n).markData.lab X i = (ch.C n).markData.lab Y j → ch.kind n X i = ch.kind n Y j
  | 0, _, _, _, _, X, Y, i, j, h => by
    rw [kind_zero, kind_zero, h]
  | n + 1, _, _, _, _, A, B, d, d', h => by
    rw [(ch.step n).lab_eq A d, (ch.step n).lab_eq B d'] at h
    have h := (ch.step n).markLabel_injective h
    obtain ⟨a, rfl⟩ := ((ch.step n).markIdx A).symm.surjective d
    obtain ⟨b, rfl⟩ := ((ch.step n).markIdx B).symm.surjective d'
    simp only [Equiv.apply_symm_apply] at h
    rcases a with a | a | a <;> rcases b with b | b | b <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [kind_lower, kind_lower]
      exact kind_eq_of_lab n _ _ a b h
    · rw [kind_upper, kind_upper]
      exact kind_eq_of_lab n _ _ a b h
    · rw [kind_axis, kind_axis, h]

/-- The vertex of a mark added by an increment is the new axis: its mark lies at the root
of the upper layer. -/
theorem axis_mark_vertex {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (j) :
    (((ch.step n).axis A).mark j).1 = ⟨∅⟩ := by
  have hv := sameGaloisType_vertex
    (t := asTuple ((ch.step n).axis A).incl ((ch.step n).axis A).permitted
      ((ch.step n).axis A).mark)
    (q := (ch.p n).assign _ ((ch.step n).lower.obj A))
    (Equiv.refl _) (Equiv.refl _) ((ch.step n).axis A).realizes j
  have he := (ch.iter n).assignment_vertex_empty μ _ ((ch.step n).lower.obj A)
    ((ch.p n).arity _ ((ch.step n).lower.obj A) j)
  simp only [Equiv.symm_apply_apply] at he
  exact hv.trans he

/-- The vertex of a mark of a successor object, by its kind. -/
theorem dat_lower {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (i) :
    ((ch.C (n + 1)).markData.dat A (((ch.step n).markIdx A).symm (.inl i))).1 =
      (ch.step n).lower.vmap ((ch.C n).markData.dat ((ch.step n).lower.obj A) i).1 := by
  rw [((ch.step n).mark_lower A i).1]
  rfl

theorem dat_upper {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (i) :
    ((ch.C (n + 1)).markData.dat A (((ch.step n).markIdx A).symm (.inr (.inl i)))).1 =
      (ch.step n).upper.vmap ((ch.C n).markData.dat ((ch.step n).upper.obj A) i).1 := by
  rw [((ch.step n).mark_upper A i).1]
  rfl

theorem dat_axis {n μ} {hμ : μ ∈ (ch.C (n + 1)).W.eligible}
    (A : (ch.C (n + 1)).W.Object μ hμ) (j) :
    ((ch.C (n + 1)).markData.dat A (((ch.step n).markIdx A).symm (.inr (.inr j)))).1 =
      (ch.step n).upper.vmap ⟨∅⟩ := by
  rw [((ch.step n).mark_axis A j).1]
  exact congrArg (ch.step n).upper.vmap (axis_mark_vertex A j)

/-- **Marks at the root vertex are root marks** (the fixed names). -/
theorem root_kind : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C n).W.eligible}
    (X : (ch.C n).W.Object μ hμ) (i : (ch.C n).markData.idx X),
    ((ch.C n).markData.dat X i).1.down = ∅ → ∃ l, ch.kind n X i = Sum.inl l
  | 0, _, _, X, i, _ => ⟨_, kind_zero X i⟩
  | n + 1, _, _, A, d, h => by
    obtain ⟨a, rfl⟩ := ((ch.step n).markIdx A).symm.surjective d
    rcases a with a | a | a
    · rw [dat_lower] at h
      rw [kind_lower]
      apply root_kind n _ a
      rw [show ((ch.C n).markData.dat ((ch.step n).lower.obj A) a).1 =
        ⟨((ch.C n).markData.dat ((ch.step n).lower.obj A) a).1.down⟩ from rfl,
        (ch.step n).lower.face] at h
      exact CubeScheme.layerFace_lower_eq_empty h
    · rw [dat_upper] at h
      rw [show ((ch.C n).markData.dat ((ch.step n).upper.obj A) a).1 =
        ⟨((ch.C n).markData.dat ((ch.step n).upper.obj A) a).1.down⟩ from rfl,
        (ch.step n).upper.face] at h
      exact (CubeScheme.layerFace_upper_ne_empty _ h).elim
    · rw [dat_axis, (ch.step n).upper.face] at h
      exact (CubeScheme.layerFace_upper_ne_empty _ h).elim

/-- **A mark's label is determined by its vertex and its kind**, across objects at any levels. -/
theorem lab_eq_of_kind : ∀ (n : ℕ) {μ ν : Cardinal.{u}} {hμ : μ ∈ (ch.C n).W.eligible}
    {hν : ν ∈ (ch.C n).W.eligible} (X : (ch.C n).W.Object μ hμ) (Y : (ch.C n).W.Object ν hν)
    (i : (ch.C n).markData.idx X) (j : (ch.C n).markData.idx Y),
    ((ch.C n).markData.dat X i).1 = ((ch.C n).markData.dat Y j).1 →
    ch.kind n X i = ch.kind n Y j →
    (ch.C n).markData.lab X i = (ch.C n).markData.lab Y j
  | 0, _, _, _, _, X, Y, i, j, _, hk => by
    rw [kind_zero, kind_zero] at hk
    exact Sum.inl.inj hk
  | n + 1, _, _, _, _, A, B, d, d', hv, hk => by
    obtain ⟨a, rfl⟩ := ((ch.step n).markIdx A).symm.surjective d
    obtain ⟨b, rfl⟩ := ((ch.step n).markIdx B).symm.surjective d'
    rw [(ch.step n).lab_eq A, (ch.step n).lab_eq B]
    simp only [Equiv.apply_symm_apply]
    have rootK : ∀ {κ} {hκ : κ ∈ (ch.C (n + 1)).W.eligible} (E : (ch.C (n + 1)).W.Object κ hκ) i,
        ((ch.C n).markData.dat ((ch.step n).upper.obj E) i).1 = ⟨∅⟩ →
        ∃ l, ch.kind n ((ch.step n).upper.obj E) i = Sum.inl l := fun E i h =>
      root_kind n _ i (congrArg ULift.down h)
    rcases a with a | a | a <;> rcases b with b | b | b
    · rw [dat_lower, dat_lower] at hv
      rw [kind_lower, kind_lower] at hk
      rw [Sum.map_inl, Sum.map_inl,
        lab_eq_of_kind n _ _ a b ((ch.step n).lower.vmap_injective hv) hk]
    · rw [dat_lower, dat_upper] at hv
      exact ((ch.step n).lower_vmap_ne_upper _ _ hv).elim
    · rw [dat_lower, dat_axis] at hv
      exact ((ch.step n).lower_vmap_ne_upper _ _ hv).elim
    · rw [dat_upper, dat_lower] at hv
      exact ((ch.step n).lower_vmap_ne_upper _ _ hv.symm).elim
    · rw [dat_upper, dat_upper] at hv
      rw [kind_upper, kind_upper] at hk
      simp only [Sum.map_inr, Sum.map_inl]
      rw [lab_eq_of_kind n _ _ a b ((ch.step n).upper.vmap_injective hv) hk]
    · rw [dat_upper, dat_axis] at hv
      rw [kind_upper, kind_axis] at hk
      obtain ⟨l, hl⟩ := rootK A a ((ch.step n).upper.vmap_injective hv)
      rw [hl] at hk
      exact (Sum.inl_ne_inr hk).elim
    · rw [dat_axis, dat_lower] at hv
      exact ((ch.step n).lower_vmap_ne_upper _ _ hv.symm).elim
    · rw [dat_axis, dat_upper] at hv
      rw [kind_axis, kind_upper] at hk
      obtain ⟨l, hl⟩ := rootK B b ((ch.step n).upper.vmap_injective hv).symm
      rw [hl] at hk
      exact (Sum.inr_ne_inl hk).elim
    · rw [kind_axis, kind_axis] at hk
      injection hk with hk
      injection hk with hk
      simp only [Sum.map_inr]
      rw [Fin.ext hk]

/-- **A mark is determined by its vertex and its kind.** -/
theorem mark_ext {n μ} {hμ : μ ∈ (ch.C n).W.eligible} (X : (ch.C n).W.Object μ hμ)
    (i j : (ch.C n).markData.idx X)
    (hv : ((ch.C n).markData.dat X i).1 = ((ch.C n).markData.dat X j).1)
    (hk : ch.kind n X i = ch.kind n X j) : i = j :=
  (ch.marked n).label_injective X (lab_eq_of_kind n X X i j hv hk)

end CubeChain

end
end AEC
