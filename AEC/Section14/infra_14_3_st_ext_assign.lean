module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:86
- step: The cardinal assignment on L' is monotone.
- excerpt: The old pieces have their previous cardinalities and the additional pieces all have cardinality χ. ... The cardinal assignment on L' is monotone. Comparisons among old labels use the old monotonicity, comparisons among new labels use equality to χ, and an old label below a new one has size at most χ by its choice. No new label is contained in an old one. All assigned cardinals are at least γ and the maximum is still strictly below κ.

The assignment on L' = L ∪ {s ∪ {k} : s ∈ Q} (aec.tex 5268): old sizes σ on old labels, χ on new labels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ext_assign {n : ℕ} {L Q : Set (Finset (Fin n))} {γ χ κ : Cardinal.{u}}
    (hQ : Q ⊆ L) (σ : Finset (Fin n) → Cardinal.{u})
    (hσγ : ∀ s, s ∈ L → γ ≤ σ s) (hσmono : ∀ s t, s ∈ L → t ∈ L → s ⊆ t → σ s ≤ σ t)
    (hσχ : ∀ s, s ∈ L → σ s ≤ χ) (hχ : γ ≤ χ) (hχκ : χ < κ) :
    ∃ A' : CardinalAssignment (n + 1) (extendFamily n L Q) γ,
      (∀ s, s ∈ L → A'.kappa (castUp n s) = σ s) ∧
      (∀ s, s ∈ Q → A'.kappa (withLast n s) = χ) ∧
      ∀ t, t ∈ extendFamily n L Q → A'.kappa t < κ := by
  sorry

end
end AEC
