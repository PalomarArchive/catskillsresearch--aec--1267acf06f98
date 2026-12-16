module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:119-121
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
  have s : ∀ {i : Ordinal.{u}}, i ≤ ϵ → i < Order.succ ϵ := fun h => Order.lt_succ_of_le h
  refine ⟨{ C := fun i hi η => T.C i (s hi) η
            R := fun i hi => T.R i (s hi)
            PC := fun i hi η => T.PC i (s hi) η
            PR := fun i hi => T.PR i (s hi)
            C_uniform := fun i hi η => T.C_uniform i (s hi) η
            R_uniform := fun i hi => T.R_uniform i (s hi)
            incC := fun hij hj η => T.incC hij (s hj) η
            incR := fun hij hj => T.incR hij (s hj)
            incC_pointed := fun hij hj η => T.incC_pointed hij (s hj) η
            incR_pointed := fun hij hj => T.incR_pointed hij (s hj)
            R_step := fun i hi => T.R_step i (s hi)
            copyF := fun i hi η => T.copyF i (s hi) η
            copyF_inc := fun hij hj η => T.copyF_inc hij (s hj) η
            b := fun i hi η => T.b i (s hi) η
            b_pointed := fun i hi η => T.b_pointed i (s hi) η
            b_comm := fun hij hj η => T.b_comm hij (s hj) η
            testFace := fun i hi => T.testFace i (s hi)
            test := fun i hi => T.test i (s hi)
            test_same := fun i hi => T.test_same i (s hi)
            C_root := T.C_root (s (branchRoot_le ϵ))
            R_root := T.R_root (s (branchRoot_le ϵ))
            copyF_root := T.copyF_root (s (branchRoot_le ϵ))
            b_root := T.b_root (s (branchRoot_le ϵ)) }, ?_⟩
  intro i hi η
  exact T.splits i (s hi) η

end
end AEC
