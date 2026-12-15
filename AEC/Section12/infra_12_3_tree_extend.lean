module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4706
- step: (t3b) adding a top level: a stage of strict height ℓ > 0 together with the data of a new top level ℓ extends to a stage of strict height succ ℓ restricting to it.
- excerpt: aec.tex 4706 "Start with C_∅ = R_0 = X⁻ and the identity boundary map. Suppose the objects at level i have been constructed."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_extend {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} {ℓ : Ordinal.{u}}
    (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : 0 < ℓ) (top : T.TopData) :
    ∃ T' : StrictTree K D SD L Q μ (Order.succ ℓ) β X PX f, T'.restrict (Order.le_succ ℓ) = T := by
  sorry

end
end AEC
