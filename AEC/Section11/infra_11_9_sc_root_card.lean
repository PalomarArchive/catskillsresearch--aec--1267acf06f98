module

public import AEC.Section11.PointedSystem
public import AEC.Section10.Results

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4316, 4146
- step: the root of a pointed system uniform at a level above the threshold of Corollary 10.10 has size the level.
- excerpt: aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10. ... At an eligible uniform level µ, all vertices have size µ."; 4146 "for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖".
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_sc_root_iso` (Dec 15). The root piece `H_∅` is a basis of `P(X_∅)` (Definition 11.1, equation (12) at t = ∅), of size µ, so the rank clause of Corollary 10.10 gives `‖X_∅‖ = µ` (the `n = 0` case is `infra_11_10_zero_card`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_root_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
        ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
          Model.card (X.vertex ∅) = μ := by
  sorry

end
end AEC
