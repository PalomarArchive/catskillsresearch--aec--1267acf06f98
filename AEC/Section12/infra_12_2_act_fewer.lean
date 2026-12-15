module

public import AEC.Section12.ResultsSupport
public import AEC.Section5.EligibleSubclass

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4768
- step: (a) the fewer-axis lifting classes, finitely many shapes, refined to one common eligible class.
- excerpt: aec.tex 4768 "Suppose the top is active and exact lifting is available on fewer axes. Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional layout bounds."; 4815 "For a fixed finite shape the dimension induction used only its finitely many proper restrictions."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_fewer {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) := by
  sorry

end
end AEC
