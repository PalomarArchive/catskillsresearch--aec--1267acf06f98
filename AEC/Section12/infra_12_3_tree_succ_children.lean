module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4710
- step: (t1b) the two children of a branch world C_η at level i, for its copy f_η of f: the return transport over C_η along the arrow X⁻ = C_∅ → C_η, which carries f to f_η.
- excerpt: aec.tex 4710 "For each η ∈ 2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. ... Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children ... over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_succ` (the reference step, the children of each branch world, and the assembly of the new level with the plus-child boundary extension); no hypothesis beyond `infra_12_3_tree_succ`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_succ_children (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (i : Ordinal.{u}) (hi : i < ℓ)
    (η : Set.Iio i → Bool) :
    Nonempty (BranchChildren D SD Q μ β (T.PC i hi η) (T.copyF i hi η)) := by
  sorry

end
end AEC
