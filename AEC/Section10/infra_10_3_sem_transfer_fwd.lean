module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: products computed in a size-λ₀ section are preserved by a strong map into a larger size-λ₀ section (amalgamate the witness amalgam with the larger section at λ₀).
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings into that section preserve their types over $ M_{0}.$"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the forward half of section independence, used by the product clauses map_strong, step and tower.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_transfer_fwd (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S T : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (a : Language.Embedding K.τ S.carrier T.carrier) (ys : List S.carrier),
      K.Mem S → K.Mem T → K.Strong fS → K.Strong a → Model.card S = D.lam0 →
      Model.card T = D.lam0 →
      D.SemProductIn S fS ys → D.SemProductIn T (a.comp fS) (ys.map a) := by
  sorry

end
end AEC
