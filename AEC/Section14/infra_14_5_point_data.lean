module

public import AEC.Section14.ResultsSupport
public import AEC.Section1.LoewenheimSkolem
public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: aec.tex:5298
- step: Choose γ as above.
- excerpt: aec.tex 5298 "Proof. All preceding constructions were made for this fixed AEC under the hypothesis of unbounded categoricity. Choose γ as above."; the minimal data is that of Proposition 10.2 at "a sufficiently closed single-model level λ₀", with the product clauses of Definition 10.3.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the choice of the minimal data in `infra_14_5_point`. Open: Proposition 10.2 (`infra_10_2_remaining`) supplies `D.LamClosed`, but nothing in the repo constructs `MinimalData.ProductAxioms` (the product clauses of Definition 10.3 are carried as a hypothesis everywhere), so the data with both is not yet available.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_5_point_data (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, D.ProductAxioms ∧ D.LamClosed := by
  sorry

end
end AEC
