module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: aec.tex:4758
- step: the sufficiently closed levels: an eligible class of μ above ls K, categorical, closed under the diagram threshold t, under 2^λ (strong limit), and under the testing bound g.
- excerpt: aec.tex 4752 "a pointed K-presentation of cardinality µ at a sufficiently closed uniform level"; 4758 "Strong-limit closure keeps the resulting set S below µ"; 4760 "Saturation for bounded K-diagrams in E(S ∪ V)"; 519 "fix one AEC K categorical in unboundedly many cardinals".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data; CategoricalUnbounded K is the paper's standing hypothesis (aec.tex 519).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_ab_levels (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : StableDiagram K) (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ls K < μ ∧ aleph0 < μ ∧ Categorical K μ ∧ (∀ σ, σ < μ → D.t σ < μ) ∧
      (∀ l, l < μ → (2 : Cardinal.{u}) ^ l < μ) ∧ (∀ σ τ, σ < μ → τ < μ → g σ τ < μ) := by
  sorry

end
end AEC
