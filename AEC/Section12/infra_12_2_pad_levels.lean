module

public import AEC.Section5.EligibleSubclass
public import AEC.Section6.PaddedPlacement
public import AEC.Section4.StableDiagram

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (p1) levels: an eligible class of levels µ > LS(K), ℵ₀ closed under the diagram threshold t and under the σ⁺ profile-count recursion of Lemma 6.4 at every bounded σ and test size.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."; aec.tex 2593 "For a padded order that need not be well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded subset and closure under the profile-count growth used in the proof."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_levels (K : AbstractElementaryClass.{u}) (SD : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, ls K < μ ∧ aleph0 < μ ∧
      (∀ σ, σ < μ → SD.t σ < μ) ∧
      ∀ σ κ, aleph0 ≤ σ → σ < μ → κ < μ →
        infra_69_pad_recursion_closed σ (max (ls K) aleph0) κ μ := by
  sorry

end
end AEC
