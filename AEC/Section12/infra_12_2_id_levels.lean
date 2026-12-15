module

public import AEC.Section5.EligibleSubclass
public import AEC.Section4.StableDiagram

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (i1) levels: an eligible class of levels above a given cardinal, closed under the diagram threshold and under a given cardinal bound in two arguments (the testing bound of Lemma 12.5).
- excerpt: aec.tex 4728 "There is a monotone cardinal bound g_A(σ, τ), depending also on E and J_0, with the following property whenever |J| = µ and µ is a sufficiently closed level above the input cardinals, |J_0|, and this bound."; 4770 "Use its testing bound for this layout in the following placement and realization arguments."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_id_levels (K : AbstractElementaryClass.{u}) (SD : StableDiagram K)
    (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) (c : Cardinal.{u}) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, c < μ ∧
      (∀ σ, σ < μ → SD.t σ < μ) ∧ ∀ σ τ, σ < μ → τ < μ → g σ τ < μ := by
  sorry

end
end AEC
