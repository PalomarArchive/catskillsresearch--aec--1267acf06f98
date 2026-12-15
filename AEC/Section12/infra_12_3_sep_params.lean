module

public import AEC.Section11.Claim1110

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4720
- step: (g2) the parameters: the splitting tests (one for each node of length below ϵ and each index of β) number at most χ ("there were at most χ splitting nodes and each test had length at most σ").
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_sep_params {μ : Cardinal.{u}} (sc : TreeScale μ) {β : Type u}
    (hβ : #β ≤ sc.σ) :
    #(Σ i : Set.Iio sc.ε.ord, (Set.Iio i.1 → Bool) × β) ≤ Cardinal.lift.{u + 1} sc.χ := by
  sorry

end
end AEC
