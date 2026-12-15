module

public import AEC.Section12.UpperTree
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4716
- step: (e) limit stage: a coherent chain of fewer than µ pointed systems uniform at µ in G_L on a has a pointed union uniform at µ (chain property of the working scheme, Lemma 11.5).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The union of the coherent boundary maps is built from these unions in `infra_12_3_up_tree`.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L : Set (Finset (Fin m))} (hL : Admissible m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, ChainUnionAt D m L μ := by
  sorry

end
end AEC
