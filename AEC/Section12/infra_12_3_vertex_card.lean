module

public import AEC.Section12.ResultsSupport
public import AEC.Section11.infra_11_10_zero_card
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4660
- step: every vertex of a pointed system uniform at a level µ above the Corollary 10.10 threshold has cardinality µ: its points are spanned by finitely many independent pieces of size µ, and rank equals size.
- excerpt: aec.tex 4660 "Unless otherwise stated, every active basis piece in this section has cardinality equal to the uniform level µ."; 4700 "All these objects have level µ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): internal lemma for `infra_12_3_act_lower` (the comparison passes through the lower top, which needs the same size bound as the top). Generalizes `infra_11_10_zero_card` (zero axes) to any number of axes by the same Corollary 10.10 rank argument, with the spanning set the union of the piece images below t (`GeometricSystem.lower`).
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_vertex_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
      ∀ (Y : GeometricSystem K n L), Y.IsPointed D → Y.UniformAt μ →
        ∀ t, Model.card (Y.vertex t) = μ := by
  sorry

end
end AEC
