module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4706
- step: (t1a) the reference step R_i → R_{i+1}: a pointed uniform step of shape Q over R_i (the minus child of the return transport over R_i, along the arrow X⁻ = R_0 → R_i).
- excerpt: aec.tex 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists: categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along that identification."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_succ` (the reference step, the children of each branch world, and the assembly of the new level with the plus-child boundary extension); no hypothesis beyond `infra_12_3_tree_succ`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_succ_ref (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (i : Ordinal.{u}) (hi : i < ℓ) :
    ∃ (R' : GeometricSystem K m L) (PR' : R'.IsPointed D) (_ : R'.UniformAt μ)
      (r : GeometricArrow K (T.R i hi) R'), r.IsPointed (T.PR i hi) PR' ∧ r.IsStepOfShape Q μ := by
  sorry

end
end AEC
