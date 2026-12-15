module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4698
- step: (t4) a stage of strict height succ ϵ (levels i < succ ϵ, i.e. i ≤ ϵ) is a BranchTree of height ϵ with the splitting property: reindex the bounds along Order.lt_succ_iff.
- excerpt: aec.tex 4698 "We construct a binary tree of branch worlds C_η in G_L, for η ∈ ≤ϵ2, and a single increasing reference chain (R_i: i ≤ ϵ) in that scheme."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_out {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} {ϵ : Ordinal.{u}}
    (T : StrictTree K D SD L Q μ (Order.succ ϵ) β X PX f) :
    ∃ Tr : BranchTree K D L Q μ ϵ β X f, Tr.Splits SD := by
  sorry

end
end AEC
