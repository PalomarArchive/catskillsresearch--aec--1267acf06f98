module

public import AEC.Section11.Claim1110

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g1) the leaves: functions from sc.ε.ord.ToType (the ordinal ϵ as a type, Ordinal.ToType.mk : Iio ϵ ≃o ϵ.ToType) to Bool number 2^ϵ.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_sep_count {μ : Cardinal.{u}} (sc : TreeScale μ) :
    #(sc.ε.ord.ToType → Bool) = (2 : Cardinal.{u}) ^ sc.ε := by
  rw [Cardinal.mk_arrow, Cardinal.mk_toType, Cardinal.card_ord]
  simp

end
end AEC
