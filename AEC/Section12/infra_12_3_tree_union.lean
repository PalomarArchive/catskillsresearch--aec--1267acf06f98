module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4716
- step: (t3c) a nonempty chain of stages (ordered by agreement), of bounded heights, has an upper bound: the stage of strict height the supremum of the heights whose level i is that of any member of height > i.
- excerpt: aec.tex 4716 "take unions along each branch and in the reference chain"; 4698 "Those images will be retained at all later stages."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_union {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    (S : Set (Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f))
    (hS : IsChain StrictTree.Agrees S) (hne : S.Nonempty) (B : Ordinal.{u})
    (hB : ∀ a ∈ S, a.1 ≤ B) :
    ∃ v : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f, ∀ a ∈ S, StrictTree.Agrees a v := by
  sorry

end
end AEC
