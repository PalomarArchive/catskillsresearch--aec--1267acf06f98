module

public import AEC.Section9.ResultsSupport

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: AEC/Section9/text.md:68
- step: Suppose the assertion is known for $ C_{n}. $
- excerpt: Proof. We induct on the number of axes. At depth zero the working package and the prescription r are the given ones. Suppose the assertion is known for $ C_{n}. $ By the exact type correspondence for the root projection, r determines a unique type over every $ C_{n}-object. $ Projection commutes with free lifting, so this prescription is stationary, including under mixed arrows. Theorem 8.6 therefore supplies the working scheme $ C_{n+1} = (C_{n})^{b}. $
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_3_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso)
    (hrTA : r.TiedAlongGeneral)
    (ih : ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset))) :
    ∃ (C : CubeScheme K (n + 1)) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r (n + 1) C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin (n + 1))) (h : s ⊂ t),
          ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  /-
  The shared axis label erases coordinate identity and causes the arity obstruction found in the
  audit. A coherent repair should retain arbitrary `MarkedArrow`s in Chapter 8 and use the
  Section 5 bounded-naming construction on the raw doubled output: include the prescribed
  coordinates in both the named arrow condition and the joint diagrams. The previous attempt to
  restrict the output permissions alone failed because `MarkedPairScheme.permitted_iff` and its
  orbit/diagram interface still quantify over arbitrary mark maps.

  `Infra86Ready.canonicalPair_covers_positional` now proves same-level coverage on a further
  eligible refinement, using the pointed pair-isomorphism test and the exact `realEq`/arity map
  (its axiom audit is clean). `Infra86Ready.canonicalCoordinates_diagramEq` now proves that the
  ordered coordinate lists on canonical pairs have the raw cross-level diagram relation on a
  common eligible refinement; it uses `TiedAlongGeneral`, and its axiom audit is also clean.
  `namedCoordinateScheme` now packages these names with Section 5's `namedWorkingScheme`, and
  `namedCanonicalObject` constructs the canonical realization on its naming tail. Still to prove
  is the full `MarkedPairScheme` output, including an exact positional arrow characterization,
  `Section8Arrows`, and `DDFixedPres` for inherited data and distinct axis-position names. Do not
  infer equality of an arbitrary `markMap` from equality of values; repeated entries invalidate
  that inference.

  Independently, `SchemeProjection.tiedAlongArrow_iff_toProj` now proves the exact-position type
  and mixed tied-free equivalence for retained representatives on a common eligible tail.
  `LiftsPrescription` now requires these representatives to have the base level, and the zero
  witness supplies that equality from `assign_level`. The zero case now derives and records
  `TiedAlongGeneral` in `IteratedIncrement`, transporting the restricted tuple's position
  equivalence explicitly with `Eq.rec`. The successor still needs to transfer this property
  across its per-object Galois-type correspondences and satisfy the strengthened invariant. A direct
  transitivity route reaches a mixed-host Galois-type composition for general working schemes.
  The available `infra_79s_trans_at` requires its middle tuple at a common bounding level, and the
  working-package API does not directly provide the cross-level amalgamation over the shared
  lower-level host needed for that composition. Section 6 has a related one-end cross-level
  transitivity theorem for `SingleModelData` on `oneVertexShape`, but it does not apply to the
  arbitrary working scheme in this induction. Do not assume a generalization. This is the
  remaining formal work behind the English assertion that projection commutes with free lifting
  "including under mixed arrows," not evidence against that assertion.
  -/
  sorry

end
end AEC
