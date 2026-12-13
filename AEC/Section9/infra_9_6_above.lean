module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.infra_9_6_zero
public import AEC.Section9.infra_9_6_one

/-!
- result: Theorem 9.6 (Amalgamated boundary completion)
- source: AEC/Section9/text.md:92
- step: If $J$ and $K$ are $C_n$-objects at the same level and $h \colon \partial J \to \partial K$ is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the second restricts to the composite of $h$ with the first on every proper projection.
- excerpt: If $J$ and $K$ are $C_n$-objects at the same level and $h \colon \partial J \to \partial K$ is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the second restricts to the composite of $h$ with the first on every proper projection. The extension is in the same scheme and at the same level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 9.6, same-level marked boundary completion (hole tip).**

Proof notes:
* Dimension zero is closed by `infra_9_6_zero`, using the empty boundary and categoricity.
* For positive dimension, completion must be proved in the same induction as joint boundary
  preservation: the successor step may use completion only at the preceding dimension. Calling
  the open 9.5 theorem at the same dimension would be circular.
* The remaining placement construction must preserve condition (C) against every bounded source
  boundary list, keep previous assignments fixed, pull target tests back to the source natural
  layout before using uniform testing, and include strong-submodel enumerations for the union
  arrow. No target-side natural-layout assumption is available.
  Direct use of `IsSaturated` only realizes an extension over one already-matched bounded base
  list; it does not choose one assignment coherent with all bounded tests against the full
  boundary. The missing step is the uniform compact placement over the source's designated layout.
  The underlying `NaturalPresentation.natRel.DesignatedTester` is a placement-level property and
  does not itself require system arrows. Its wrapper
  `general_65_testing_wellOrdered_designated` does require two full arrows, so it cannot be
  applied directly here. The intended route is to construct source and target placements from
  each bounded saturation witness, compactify these requests over the source's designated term
  sorts, then apply the placement-level tester. The boundary-to-placement translation, including
  coherent restriction and exact preservation of previous assignments, is not yet formalized.
  `PlacementRel.compact_designated_agreement` in `Section7/GeneralDesignatedCompactPlacement.lean`
  now packages the abstract compactification-and-testing step without assuming a source arrow;
  this theorem still needs concrete Section 9 witnesses for its local placements, restriction
  coherence, coverage of designated terms by boundary parameters, and transfer back to extensions
  of the given target.
* Dimension one is closed by `infra_9_6_one`: Proposition 7.5 extends the upper-layer axis
  mark over the lower boundary arrow, and `Increment.glue` constructs a permitted arrow into the
  given target extending its entire (single-face) boundary.
* Current status: dimensions zero and one are proved; completion in dimensions at least two
  remains open. It must be proved together with joint boundary preservation,
  using completion only at the preceding dimension. -/
theorem infra_9_6_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), h.PreservesMarks C →
        ∃ (Star : C.W.Object μ (Tail.mem hT hμ))
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  cases n with
  | zero =>
    refine ⟨C.W.eligible, ⟨fun _ h => h, hC.eligible.2.1⟩, ?_⟩
    intro μ hμ J Kf h hm
    exact infra_9_6_zero K C hIter μ hμ J Kf h
  | succ n =>
    cases n with
    | zero =>
      cases hIter with
      | succ prev working step lift iso tied =>
        cases prev with
        | zero root rootLift rootIso rootTied =>
          obtain ⟨T, hT, H⟩ := infra_9_6_one _ step working rootTied _ working.eligible
          refine ⟨T, ⟨hT.1, hT.2.1⟩, ?_⟩
          intro μ hμ J Kf h hm
          obtain ⟨f, hf, hext⟩ := H μ hμ (hT.1 hμ) J Kf h hm
          exact ⟨Kf, f, SystemArrow.refl _, hf,
            C.W.structural_iso _ _ _ (C.W.isStructIso_refl _), hext⟩
    | succ n =>
      sorry

end
end AEC
