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
  The induction needs to transfer the exact-position mixed free-lift property of `r` to the
  prescription on `C` through the root projection before invoking Theorem 8.6. `LiftsPrescription`
  currently records type correspondences object-by-object, not their compatibility with mixed
  arrows. It also needs the Convention 5.3 eligible subclass and the componentwise-isomorphism
  invariant now recorded by `C.IsMarked`. The English asserts this transfer ("Projection commutes
  with free lifting ... including under mixed arrows"); the missing formal step is a projection
  transfer theorem, not a counterexample to that assertion.
  -/
  sorry

end
end AEC
