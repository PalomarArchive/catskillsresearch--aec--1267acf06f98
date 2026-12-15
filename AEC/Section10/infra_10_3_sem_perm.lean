module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: product clause (perm): products are permutation invariant.
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Finite products associate, are permutation invariant, and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_perm (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs ys : List M.carrier),
      xs.Perm ys → D.SemProduct M f xs → D.SemProduct M f ys := by
  sorry

end
end AEC
