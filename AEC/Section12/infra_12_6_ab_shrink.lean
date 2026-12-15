module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: aec.tex:4756
- step: J together with the supports of z* has cardinality µ.
- excerpt: aec.tex 4756 "Shrink J* to J together with supports for z*, so its cardinality is still µ."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_ab_shrink {lab : Type u} {arity : lab → ℕ} {J Jstar : Type u} [LinearOrder J]
    [LinearOrder Jstar] (incl : J ↪o Jstar) {α : Type u} (zStar : α → SupportTerm lab arity Jstar)
    {μ : Cardinal.{u}} (hJ : #J = μ) (hμ : aleph0 ≤ μ) (hα : #α ≤ μ) :
    #↥(Set.range incl ∪ tupleSupport zStar) = μ := by
  sorry

end
end AEC
