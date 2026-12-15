module

public import AEC.Section12.ResultsSupport
public import AEC.Section10.infra_10_5_rel_closed
public import AEC.Section10.PointMatroid
public import AEC.Section11.infra_11_12_ch_support
public import AEC.Section11.LargestActiveLabel

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4680
- step: the point set of a vertex is the image of the point set of the vertex at its largest active lower label (pieces below t lie below that label; relative closedness, Theorem 10.5).
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question."; 5196 "All these ranks are at least $\gamma $, so Corollary 10.10 shows that the same formula gives \(\|X_t\|\). It also shows that an inactive vertex equals $ X\_{a\_L(t)}$."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the point-set hypothesis of Corollary 10.10's no-growth clause for the inclusion of the vertex at the largest active lower label.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_inactive_points (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    {t a : Finset (Fin n)} (ha : IsLargestActive L t a)
    (hcard : D.lam0 ≤ Model.card (X.vertex a)) :
    ∀ y, InPointSet D (X.vertex t) (PX.copy t) y ↔
      ∃ x, InPointSet D (X.vertex a) (PX.copy a) x ∧ X.le ha.2.1 x = y := by
  sorry


end
end AEC
