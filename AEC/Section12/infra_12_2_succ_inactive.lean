module

public import AEC.Section12.ResultsSupport
public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4680
- step: If the top label is inactive, the top vertex is the vertex at the largest active label u, a proper face, and the prescribed map at u gives the lift.
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question. We may assume the top label is active."; 4768 "The zero-axis and inactive-top cases were addressed above."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): inactive-top case of `infra_12_2_step_succ`. "The top vertex is X_u" is Corollary 10.10's identification of an inactive vertex with the vertex at its largest active lower label (aec.tex 5196 "It also shows that an inactive vertex equals $ X_{a\_L(t)}$"), so the levels are those above Corollary 10.10's threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_succ_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∉ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D (n + 1) L μ := by
  sorry

end
end AEC
