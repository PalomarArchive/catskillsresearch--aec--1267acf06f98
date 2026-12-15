module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_3_sem_transfer_fwd

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: product clause (step): a realization of p₀ outside a size-λ₀ section extends a product there.
- excerpt: aec.tex 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension"; 3941 (Proposition 10.2) "there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (N N' : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
      (g : Language.Embedding K.τ N.carrier N'.carrier) (xs : List N.carrier) (x : N'.carrier),
      K.Mem N → K.Mem N' → K.Strong f → K.Strong g → Model.card N = D.lam0 →
      D.SemProduct N f xs → D.realizes N' (g.comp f) x → (∀ y, g y ≠ x) →
      D.SemProduct N' (g.comp f) (xs.map g ++ [x]) := by
  sorry

end
end AEC
