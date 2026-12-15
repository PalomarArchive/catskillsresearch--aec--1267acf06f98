module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4706
- step: (t1) the successor level i+1 over a stage of strict height i+1: the reference step R_i → R_{i+1} is the minus child of the return transport over R_i (arrow from X⁻ = R_0); the two children of each C_η are the return transport over C_η (arrow from C_∅ = X⁻); their boundary maps onto ∂R_{i+1} come from the plus-child boundary extension; the upper test and the opposite comparisons are those of the children.
- excerpt: aec.tex 4706 "Choose a reference step R_i → R_{i+1} of shape Q."; 4710 "Use the return isomorphism ... to transport the two children ... over C_η"; 4714 "extend b_η ... to boundary maps of both children onto ∂R_{i+1}, under which the two copies of the test have the same image."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_succ (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
      {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
      ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
    {i : Ordinal.{u}} (T : StrictTree K D SD L Q μ (Order.succ i) β X PX f) :
    Nonempty T.TopData := by
  sorry

end
end AEC
