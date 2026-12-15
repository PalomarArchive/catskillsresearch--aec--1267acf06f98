module

public import AEC.Section12.StrictTree
public import AEC.Section12.infra_12_3_tree_root
public import AEC.Section12.infra_12_3_tree_extend
public import AEC.Section12.infra_12_3_tree_succ
public import AEC.Section12.infra_12_3_tree_limit
public import AEC.Section12.infra_12_3_tree_union

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4706
- step: (t3) the recursion: a stage of strict height succ ϵ exists, by Zorn's lemma on stages of strict heights in [1, succ ϵ] ordered by agreement (chains: unions; a maximal stage of height ℓ ≤ ϵ would extend by a successor or limit top level).
- excerpt: aec.tex 4706 "Suppose the objects at level i have been constructed."; 4716 "Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_zorn (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
      {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
      ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
    (hlim : ChainUnionAt D m L μ) (ϵ : Ordinal.{u}) (hϵ : ϵ.card < μ) :
    Nonempty (StrictTree K D SD L Q μ (Order.succ ϵ) β X PX f) := by
  sorry

end
end AEC
