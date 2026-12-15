module

public import AEC.Section12.ResultsSupport
public import AEC.Section10.ResultsSupport
public import AEC.Section11.infra_11_9_sc_root_iso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4676
- step: At zero axes it is pointed categoricity.
- excerpt: aec.tex 4676 "We prove the theorem by induction on the number of axes. At zero axes it is pointed categoricity."; 3657 "For n = 0 the boundary is empty."; 4420 "On no axes, the first assertion is exactly the assertion that a prescribed isomorphism of the root models is an isomorphism of the systems."
- note: REPAIR OF STUB DECOMPOSITION: zero-axis case of `infra_12_2_step` (Dec 15). On no axes the only face is `∅ = univ`, there is no proper boundary, and an exact lift is a pointed root isomorphism, supplied by `infra_11_9_sc_root_iso` (pointed categoricity, Proposition 10.6 with the fixed diagram ∆).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_step_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {L : Set (Finset (Fin 0))} (hL : Admissible 0 L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D 0 L μ := by
  sorry

end
end AEC
