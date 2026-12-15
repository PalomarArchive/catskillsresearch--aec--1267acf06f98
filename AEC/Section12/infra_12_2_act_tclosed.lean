module

public import AEC.Section4.StableDiagram
public import AEC.Section5.EligibleSubclass

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4768
- step: the levels closed under the stable-diagram threshold t (every bounded tuple's diagram is computed below µ) form an eligible class.
- excerpt: aec.tex 4768 "Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional layout bounds."; 2773 "We retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently closed level below is chosen in its unbounded refined subclass"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: added to the split of `infra_12_2_succ_active` because the alternating chain compares diagrams of bounded stages, which needs t(κ) < µ for every κ < µ ("sufficiently closed"); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_tclosed {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) :
    EligibleSubclass Set.univ {μ : Cardinal.{u} | ∀ κ < μ, SD.t κ < μ} := by
  sorry

end
end AEC
