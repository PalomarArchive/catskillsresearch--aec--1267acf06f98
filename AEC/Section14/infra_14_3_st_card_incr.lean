module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:102
- step: At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces.
- excerpt: The variable pieces have equal sizes on the two sides and at all growing labels. This is immediate initially and at successors, where the same additional cardinal χ is used everywhere. At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces.

Two well-ordered families of sets whose new parts P_i \ ⋃_{j<i} P_j have equal sizes have unions of equal size (aec.tex 5282).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_card_incr {I : Type u} [LinearOrder I] [WellFoundedLT I] {α β : Type u}
    (P : I → Set α) (P' : I → Set β)
    (hinc : ∀ i, #↥(P i \ ⋃ (j) (_ : j < i), P j) = #↥(P' i \ ⋃ (j) (_ : j < i), P' j)) :
    #↥(⋃ i, P i) = #↥(⋃ i, P' i) := by
  sorry

end
end AEC
