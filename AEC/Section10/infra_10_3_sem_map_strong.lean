module

public import AEC.Section10.SemProduct
public import AEC.Section10.infra_10_3_sem_transfer_bwd
public import AEC.Section10.infra_10_3_sem_transfer_fwd
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: product clause (map_strong): strong embeddings over M₀ preserve and reflect products.
- excerpt: aec.tex 3963 "The embeddings into that section preserve their types over $ M_{0}.$ ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_map_strong (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
      (g : Language.Embedding K.τ M.carrier N.carrier) (xs : List M.carrier),
      K.Mem M → K.Mem N → K.Strong f → K.Strong g →
      (D.SemProduct M f xs ↔ D.SemProduct N (g.comp f) (xs.map g)) := by
  sorry

end
end AEC
