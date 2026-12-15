module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: products computed in a section are reflected to a smaller section (compose the witness map with the strong map).
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings into that section preserve their types over $ M_{0}.$"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the reverse half of section independence, used by the product clause map_strong.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_transfer_bwd (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S T : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (a : Language.Embedding K.τ S.carrier T.carrier) (ys : List S.carrier),
      K.Mem S → K.Mem T → K.Strong fS → K.Strong a →
      D.SemProductIn T (a.comp fS) (ys.map a) → D.SemProductIn S fS ys := by
  sorry

end
end AEC
