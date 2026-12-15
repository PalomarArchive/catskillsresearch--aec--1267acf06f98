module

public import AEC.Section14.ResultsSupport
public import AEC.Section1.LoewenheimSkolem
public import AEC.Section10.ResultsSupport
public import AEC.Section11.Proposition116Clauses

/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: aec.tex:5298
- step: Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of M₀ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models.
- excerpt: aec.tex 5298 "Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of $ M_{0}$ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models. Such a ρ is available from the single-model working levels and Proposition 10.6. We may take θ = ρ."; 5300 "Let M be any model of cardinality κ ≥ ρ. Choose a subset of its universe of cardinality ρ. The LS axiom gives a strong submodel $N \leq_K M $ containing that subset and of size at most ρ + LS(K) = ρ. Thus ‖N‖ = ρ exactly. Categoricity in ρ identifies N with the pointed presentation just chosen. Transport its copy of $ M_{0}$ into N and then into M. The fixed diagram on its whole enumeration is preserved by the strong inclusion, so M has the required point pattern."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the point-pattern part of `infra_14_5_point`, for given minimal data. The pointed presentation at ρ is `E(J₀ + (λ + ρ))` over the fixed placement (aec.tex 4015), which has ∆ by strong transport.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_5_point_pattern (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    ∃ θ : Cardinal.{u}, ℵ₀ ≤ θ ∧ ls K ≤ θ ∧
      ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
        ∃ P : PointedModel K D, P.M = M ∧ D.HasDiagram P.M P.copy := by
  sorry

end
end AEC
