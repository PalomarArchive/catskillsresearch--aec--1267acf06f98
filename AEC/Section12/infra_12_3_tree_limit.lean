module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4716
- step: (t2) a limit level ℓ (ℓ.card < µ) over a stage of strict height ℓ: unions along each branch and in the reference chain (the chain-union property over Iio ℓ), with the union of the boundary maps (well defined by commutation and injectivity, onto by the cover clause); no reference step or test is needed at a limit.
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} (hlim : ChainUnionAt D m L μ)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : Order.IsSuccLimit ℓ)
    (hcard : ℓ.card < μ) : Nonempty T.TopData := by
  sorry

end
end AEC
