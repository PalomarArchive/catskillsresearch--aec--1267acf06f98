module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:76
- step: This gives systems with the same piece sizes and maximum below κ.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments. Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the given prescription.

The initial cardinal assignment: the retained values κ_s < κ, and χ on the growing labels (aec.tex 5262).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_init_assign {n : ℕ} {L : Set (Finset (Fin n))} {γ κ χ : Cardinal.{u}}
    (A : CardinalAssignment n L γ) (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (hχ : γ ≤ χ) (hχκ : χ < κ) (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ) :
    ∃ A0 : CardinalAssignment n L γ,
      (∀ s, s ∈ L → A.kappa s < κ → A0.kappa s = A.kappa s) ∧
      (∀ s, s ∈ L → A.kappa s = κ → A0.kappa s = χ) ∧
      ∀ s, s ∈ L → A0.kappa s < κ := by
  sorry

end
end AEC
