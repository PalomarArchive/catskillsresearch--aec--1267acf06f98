module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: binary symmetry of products inside a size-λ₀ section: the last two entries of a product of copies of p₀ may be exchanged (Proposition 6.12, "Binary products are symmetric").
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the indicated permutation of coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the only non-formal step of the permutation clause `infra_10_3_sem_perm`; every other permutation is assembled from it there (a snoc witness depends only on the set of earlier entries). Open: the paper takes it from Proposition 6.12's symmetry clause (proved in the general single-model scheme, `proposition_6_12`, AEC/Section6/ProductTied.lean). Using it needs a bridge from `SemProductIn` over size-λ₀ models to `IsProductTied` over `(singleModelData_of_categorical K).scheme` objects at level λ₀ (λ₀ in the tail of Proposition 6.12 for σ = ℵ₀); no such bridge exists yet.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_perm_swap (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (l : List S.carrier) (y z : S.carrier),
      K.Mem S → K.Strong fS → Model.card S = D.lam0 →
      D.SemProductIn S fS (l ++ [y, z]) → D.SemProductIn S fS (l ++ [z, y]) := by
  sorry

end
end AEC
