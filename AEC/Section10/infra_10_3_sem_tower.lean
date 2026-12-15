module

public import AEC.Section10.SemProduct
public import AEC.Section10.infra_10_3_sem_transfer_fwd
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: product clause (tower): a product xs ++ [x] in a size-λ₀ section is realized with x outside a size-λ₀ model holding M₀ and xs, inside an amalgam of size λ₀.
- excerpt: aec.tex 3967 "an identification of two copies of that type is witnessed in an amalgam"; 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_tower (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
      (xs : List N.carrier) (x : N.carrier),
      K.Mem N → K.Strong f → Model.card N = D.lam0 → D.SemProduct N f (xs ++ [x]) →
      ∃ (W : Model K.τ) (h : Language.Embedding K.τ N.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card W = D.lam0 ∧ Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ y ∈ xs, ∃ d, dW d = h y) ∧ ∀ d, dW d ≠ h x := by
  sorry

end
end AEC
