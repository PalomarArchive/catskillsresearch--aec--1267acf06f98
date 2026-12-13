module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.MarkLayout
public import AEC.Section9.infra_9_5_joint_one
public import AEC.Section9.infra_9_5_type_claim
public import AEC.Section9.infra_9_5_base_iso
public import AEC.Section8.Lemma82StepsSupport

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary)
- source: AEC/Section9/text.md:90
- step: At the levels used for $C_n$, every boundary map between two $n$-axis objects at the same level preserves all bounded $C_n$-diagrams on their boundary unions.
- excerpt: This includes joint diagrams of entries from different faces and all equality information on their actual overlaps.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem zero_boundary_diagram {K : AbstractElementaryClass.{u}}
    (C : CubeScheme K 0) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (J : C.W.Object μ hμ) (Kf : C.W.Object ν hν) {α : Type u}
    (xs : α → BoundaryElt (C.faces hμ J))
    (ys : α → BoundaryElt (C.faces hν Kf)) :
    C.W.DiagramEq (X := J) (Y := Kf)
      (fun i => C.boundaryOcc J (xs i).1.1 (xs i).2)
      (fun i => C.boundaryOcc Kf (ys i).1.1 (ys i).2) := by
  letI : IsEmpty α :=
    ⟨fun i => (boundaryElt_isEmpty_fin_zero (C.faces hμ J)).false (xs i)⟩
  let e : α ≃ PEmpty.{u + 1} := Equiv.equivOfIsEmpty _ _
  let xso : α → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ J) :=
    fun i => C.boundaryOcc J (xs i).1.1 (xs i).2
  let yso : α → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hν Kf) :=
    fun i => C.boundaryOcc Kf (ys i).1.1 (ys i).2
  apply (C.W.diagram_reindex J Kf e xso yso).2
  have hx : (fun b : PEmpty.{u + 1} => xso (e.symm b)) = fun b => b.elim := by
    funext b
    exact b.elim
  have hy : (fun b : PEmpty.{u + 1} => yso (e.symm b)) = fun b => b.elim := by
    funext b
    exact b.elim
  rw [hx, hy]
  exact C.W.diagram_empty J Kf

/-- **Lemma 9.5, successor step (`n = m + 2`).** Reduction of the boundary diagrams to the type
claim (text.md:157): split a bounded boundary list into its lower-layer entries `a` and its
upper-layer entries `v`; the type claim (`infra_9_5_type_claim`) identifies the type of
`(v, b⁻)` over `X⁻` with the restriction along `e` of that of `(h(v), b⁺)`; base homogeneity
replaces `e` by an isomorphism agreeing with it on `a` and on the lower preimages of `v`
(`infra_9_5_base_iso`); pointed Lemma 8.2 extends it to an isomorphism of the marked pairs
matching `(a, v)` with `(e(a), h(v))`; gluing its two layers gives a permitted arrow of `C_n`
(`Increment.boundary_diagram_of_markedArrow`), which preserves the full diagram. -/
private theorem joint_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] {m : ℕ}
    {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {C : CubeScheme K (m + 1)} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (m + 1 + 1)} {q : StationaryPrescription K _ D.W}
    (prev : CubeScheme.IteratedIncrement B.scheme r (m + 1) C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p)
    (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
    (iso : q.CommutesWithIso) (tied : q.TiedAlongGeneral) (hD : D.IsMarked)
    (typeClaim : ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D)
        {ι : Type u} (v : ι → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J))),
        #ι < μ →
        SameGaloisType
          (asTuple (step.axis J).pair.incl (step.axis J).pair.incl_arrow
            (Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.1 (v i).2)
              (step.axis J).pair.b))
          (markedJointOver (step.axis J).pair (step.axis Kf).pair
            (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
            (step.lower_permitted working h hm)
            ((step.axis J).pair.realEq.trans
              (((p.arity (step.axis J).pair.hμ (step.axis J).pair.X).trans
                (p.arity (step.axis Kf).pair.hμ (step.axis Kf).pair.X).symm).trans
                (step.axis Kf).pair.realEq.symm))
            (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.1
              ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace
                (v i).1.2 (v i).2)))
          (Equiv.refl _) (Equiv.refl _)) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)), h.PreservesMarks D →
        ∀ {α : Type u} (xs : α → BoundaryElt (D.faces hμ J)), #α < μ →
          D.W.DiagramEq (X := J) (Y := Kf)
            (fun i => D.boundaryOcc J (xs i).1.1 (xs i).2)
            (fun i => D.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2)) := by
  have hiso : p.CommutesWithIso := prev.commutesWithIso
  obtain ⟨T1, hT1, H82⟩ := infra_82_pointed_eligible C.W p working.package working.arrows hiso
    working.componentwiseIso working.eligible
  obtain ⟨T2, hT2, HTR⟩ := infra_9_5_base_iso C.W p working.package hiso C.W.eligible
    working.eligible
  obtain ⟨T3, hT3, HTC⟩ := typeClaim
  have hC12 := (hT1.inter hT2).inter step.levels
  have hD12 : EligibleSubclass D.W.eligible ((T1 ∩ T2) ∩ D.W.eligible) :=
    ⟨fun μ hμ => hμ.2, hC12.2.1, hC12.2.2⟩
  refine ⟨((T1 ∩ T2) ∩ D.W.eligible) ∩ T3, hD12.inter hT3, ?_⟩
  rintro μ hμ ⟨⟨⟨hμ1, hμ2⟩, -⟩, hμ3⟩ J Kf h hm α xs hα
  classical
  let M := (step.axis J).pair
  let N := (step.axis Kf).pair
  let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
  have he : C.W.permitted (X := M.X) (Y := N.X) e := step.lower_permitted working h hm
  let σ : M.bIdx ≃ N.bIdx := M.realEq.trans
    (((p.arity M.hμ M.X).trans (p.arity N.hμ N.X).symm).trans N.realEq.symm)
  -- split the boundary list by layer
  let isLow : α → Prop := fun i =>
    ∃ o, step.lower.pullOcc J o = D.boundaryOcc J (xs i).1.1 (xs i).2
  have hupEx : ∀ i : {i // ¬ isLow i},
      ∃ o, step.upper.pullOcc J o = D.boundaryOcc J (xs i.1).1.1 (xs i.1).2 :=
    fun i => (step.pullOcc_cases J _).resolve_left i.2
  let tU : {i // ¬ isLow i} →
      Occurrence K _ (C.W.asSystem (step.upper.levels hμ) (step.upper.obj J)) :=
    fun i => Classical.choose (hupEx i)
  have htU : ∀ i, step.upper.pullOcc J (tU i) = D.boundaryOcc J (xs i.1).1.1 (xs i.1).2 :=
    fun i => Classical.choose_spec (hupEx i)
  have htUp : ∀ i, IsProper (tU i).1.down := by
    intro i
    have hw : (step.upper.vmap ⟨(tU i).1.down⟩).down = (xs i.1).1.1 :=
      congrArg (fun w : Occurrence K _ (D.W.asSystem hμ J) => w.1.down) (htU i)
    have hp' : IsProper (step.upper.vmap ⟨(tU i).1.down⟩).down := hw ▸ (xs i.1).1.2
    rw [step.upper.face] at hp'
    exact (CubeScheme.layerFace_upper_proper_iff _).1 hp'
  let v : {i // ¬ isLow i} → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J)) :=
    fun i => ⟨⟨(tU i).1.down, htUp i⟩, (tU i).2⟩
  let t : {i // ¬ isLow i} → Occurrence K _ (C.W.asSystem M.hμ M.Y) :=
    fun i => C.boundaryOcc (step.upper.obj J) (v i).1.1 (v i).2
  let t' : {i // ¬ isLow i} → Occurrence K _ (C.W.asSystem N.hμ N.Y) :=
    fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.1
      ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace (v i).1.2 (v i).2)
  -- lower entries, and lower preimages of upper entries
  let a₀ : {i // isLow i} → Occurrence K _ (C.W.asSystem M.hμ M.X) :=
    fun i => Classical.choose i.2
  have ha₀ : ∀ i, step.lower.pullOcc J (a₀ i) = D.boundaryOcc J (xs i.1).1.1 (xs i.1).2 :=
    fun i => Classical.choose_spec i.2
  let isIncl : {i // ¬ isLow i} → Prop := fun i => ∃ x, t i = M.incl.mapOcc x
  let a₁ : {i // isIncl i} → Occurrence K _ (C.W.asSystem M.hμ M.X) :=
    fun i => Classical.choose i.2
  have ha₁ : ∀ i, t i.1 = M.incl.mapOcc (a₁ i) := fun i => Classical.choose_spec i.2
  -- cardinal bounds
  have hι : #{i // ¬ isLow i} < μ := (Cardinal.mk_subtype_le _).trans_lt hα
  have hβ : #({i // isLow i} ⊕ {i // isIncl i}) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (C.W.eligible_infinite μ M.hμ)
      ((Cardinal.mk_subtype_le _).trans_lt hα) ((Cardinal.mk_subtype_le _).trans_lt hι)
  -- the type claim, the base isomorphism, and pointed Lemma 8.2
  have hTC := HTC μ hμ hμ3 J Kf h hm v hι
  obtain ⟨e', he', hbij, hagree, hSGT⟩ :=
    HTR M N hμ2 rfl e he t t' hι hTC (Sum.elim a₀ a₁) hβ
  have hclause : ∀ i (x : Occurrence K _ (C.W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
      t' i = N.incl.mapOcc (e'.mapOcc x) := by
    intro i x hx
    have hxi : x = a₁ ⟨i, x, hx⟩ :=
      SystemArrow.mapOcc_injective M.incl (hx.symm.trans (ha₁ ⟨i, x, hx⟩))
    have hex : e'.mapOcc x = e.mapOcc x := by
      rw [hxi]
      exact hagree (Sum.inr ⟨i, x, hx⟩)
    rw [hex]
    exact step.upperBoundaryMap_axis_mapOcc h (t i) (htUp i) x hx
  obtain ⟨arr, hX, hσ, -, hmap⟩ :=
    (H82 M N e' hμ1 hμ1 hbij he' σ t t' hι).2 ⟨hclause, hSGT⟩
  -- glue the two layers and conclude
  refine step.boundary_diagram_of_markedArrow h xs hα arr
    (hσ.trans (Equiv.ext fun _ => rfl)) ?_ ?_
  · intro i o ho
    have hi : isLow i := ⟨o, ho⟩
    have hoi : o = a₀ ⟨i, hi⟩ :=
      step.lower.pullOcc_injective J (ho.trans (ha₀ ⟨i, hi⟩).symm)
    subst hoi
    exact (congrArg (fun f => SystemArrow.mapOcc f (a₀ ⟨i, hi⟩)) hX).trans
      (hagree (Sum.inl ⟨i, hi⟩))
  · intro i o ho hs
    have hi : ¬ isLow i := by
      rintro ⟨o₁, ho₁⟩
      exact step.lower_pullOcc_ne_upper J o₁ o (ho₁.trans ho.symm)
    have hoi : o = tU ⟨i, hi⟩ :=
      step.upper.pullOcc_injective J (ho.trans (htU ⟨i, hi⟩).symm)
    subst hoi
    exact hmap ⟨i, hi⟩

/-- **Lemma 9.5 in dimension two**, independently of the higher-dimensional hole. -/
theorem infra_9_5_joint_two (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (C : CubeScheme K 2) (hC : C.IsMarked) {B : SingleModelData K}
    {r : StationaryPrescription K _ B.scheme} {p : StationaryPrescription K _ C.W}
    (hIter : CubeScheme.IteratedIncrement B.scheme r 2 C p) :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ (hμ : μ ∈ C.W.eligible), μ ∈ T → ∀ (J Kf : C.W.Object μ hμ)
        (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf)), h.PreservesMarks C →
        ∀ {α : Type u} (xs : α → BoundaryElt (C.faces hμ J)), #α < μ →
          C.W.DiagramEq (X := J) (Y := Kf)
            (fun i => C.boundaryOcc J (xs i).1.1 (xs i).2)
            (fun i => C.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2)) := by
  cases hIter with
  | succ prev working step lift iso tied =>
    exact joint_succ K prev working step lift iso tied hC
      (infra_9_5_type_claim_two K prev working step hC)

/-- **Lemma 9.5, joint form.** `C_n` is the output of the iterated construction
(`CubeScheme.IteratedIncrement`), the boundary map consists of compatible strong face maps
preserving the marks at proper vertices (`BoundaryMap.PreservesMarks`, Definition 9.4 with the
Section 9 arrow convention), and a bounded list of tagged boundary elements (entries from
different proper faces, possibly overlapping in a containing vertex) has the same `C_n`-diagram
as its image.

Proof notes:
* `n = 0` is vacuous (`C_0` has no proper faces); `n = 1` is `infra_9_5_joint_one`, via the
  increment's `lower_comparison`, the induced lower arrow `Layer.lowerSystemArrow`, and `C_0`
  having no marks.
* `n = 2` is also proved independently by `infra_9_5_joint_two`: the predecessor's boundary
  is retained by its lower projection, so Proposition 9.1 supplies the type claim.
* `n = m + 2` is `joint_succ` above. It has no local `sorry`: it splits the list into lower-layer
  entries and upper-layer entries, and combines the type claim `infra_9_5_type_claim`
  (text.md:157), base homogeneity with a prescribed partial map (`infra_9_5_base_iso`), pointed
  Lemma 8.2 (`infra_82_pointed_eligible`), and the layer glue
  (`Increment.boundary_diagram_of_markedArrow`, `IncrementGlue.lean`). The level class is the
  intersection of the eligible classes of these four ingredients.
* The only remaining hole in this theorem's dependency closure is `infra_9_5_type_claim`: the
  return-tree / orbit-counting argument. The paper proves it jointly with Theorem 9.6 by
  induction on `n` (the claim at `m + 2` uses completion at `m + 1`, and Theorem 9.6 at `m + 2`
  uses this lemma at `m + 2`), so closing it needs a paired induction on the `IteratedIncrement`
  witness rather than a call to `infra_9_6_above` at the same dimension.
* Without `PreservesMarks` the statement is false: moving the newest mark on its singleton face
  (vector spaces, `b ↦ 2b`) changes the diagram.
* Shortcuts ruled out: separate facewise comparisons do not determine equalities on overlaps;
  retaining full maps from both return-tree children would assume the distinction the orbit
  argument must establish; invoking 9.6 at dimension `n` is circular. -/
theorem infra_9_5_joint_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n) (hC : C.IsMarked) {B : SingleModelData K}
    {r : StationaryPrescription K _ B.scheme} {p : StationaryPrescription K _ C.W}
    (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), h.PreservesMarks C →
        ∀ {α : Type u} (xs : α → BoundaryElt (C.faces _ J)), #α < μ →
          C.W.DiagramEq (X := J) (Y := Kf)
            (fun i => C.boundaryOcc J (xs i).1.1 (xs i).2)
            (fun i => C.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2)) := by
  cases n with
  | zero =>
    refine ⟨C.W.eligible, ⟨fun _ h => h, hC.eligible.2.1⟩, ?_⟩
    intro μ hμ J Kf h hm α xs hα
    exact zero_boundary_diagram C J Kf xs (fun i => h.mapBoundary (xs i))
  | succ n =>
    cases n with
    | zero =>
      refine ⟨C.W.eligible, ⟨fun _ h => h, hC.eligible.2.1⟩, ?_⟩
      intro μ hμ J Kf h hm α xs hα
      exact infra_9_5_joint_one K C hIter μ hμ J Kf h xs hα
    | succ m =>
      cases hIter with
      | succ prev working step lift iso tied =>
        obtain ⟨T, hT, H⟩ := joint_succ K prev working step lift iso tied hC
          (infra_9_5_type_claim K prev working step lift iso tied hC)
        exact ⟨T, ⟨hT.1, hT.2.1⟩,
          fun μ hμ J Kf h hm α xs hα => H μ (hT.1 hμ) hμ J Kf h hm xs hα⟩

end
end AEC
