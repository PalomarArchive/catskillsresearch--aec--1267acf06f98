module

public import AEC.Section12.infra_12_2_inactive_points
public import AEC.Section10.Results

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4680
- step: above Corollary 10.10's threshold, the inclusion of the vertex at the largest active lower label is a bijection (Corollary 10.10, no growth).
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question."; 5196 "All these ranks are at least $\gamma $, so Corollary 10.10 shows that the same formula gives \(\|X_t\|\). It also shows that an inactive vertex equals $ X\_{a\_L(t)}$."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): Corollary 10.10's identification of a vertex with the vertex at its largest active lower label (aec.tex 5196).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_inactive_bij (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
        {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
        lam ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1) := by
  sorry


end
end AEC
