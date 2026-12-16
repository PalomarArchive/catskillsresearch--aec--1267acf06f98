module

public import AEC.Section12.ResultsSupport
public import AEC.Section10.ResultsSupport
public import AEC.Section12.infra_12_2_step_zero
public import AEC.Section12.infra_12_2_step_succ

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:49-54
- step: We prove the theorem by induction on the number of axes.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): split by the number of axes into `infra_12_2_step_zero` (pointed categoricity) and `infra_12_2_step_succ`.
- excerpt: We prove the theorem by induction on the number of axes. At zero axes it is pointed categoricity. The induction at a positive number of axes has two parts: preserving the joint diagrams of the entire boundary, and realizing successive extensions of a partial match inside the given target. The first part supplies, among other things, the missing compatibility on actual intersections.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    (ih : ∀ m, m < n → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ)
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D n L μ := by
  cases n with
  | zero => exact infra_12_2_step_zero K D hD hD0 hls0 hL
  | succ n => exact infra_12_2_step_succ K D hD hD0 hls0 n ih hL

end
end AEC
