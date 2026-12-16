module

public import AEC.Section12.UpperTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:182-185
- step: (f) leaf isomorphisms: the induction hypothesis on the (n - 1)-axis worlds C_η and R_ϵ with the boundary prescription b_η gives a full isomorphism j_η : C_η ≃ R_ϵ.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more, this time to the (n - 1)-axis worlds C_η and R_ϵ, with the boundary prescription b_η. Obtain a full isomorphism j_η: C_η ≃ R_ϵ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note).
- note: proved (Dec 15): one application of `ExactBoundaryLiftingAt` (the induction hypothesis) to `C_η`, `R_ϵ` and `b_η`.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_leaf (K : AbstractElementaryClass.{u}) (D : MinimalData K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} {ϵ : Ordinal.{u}} {α β : Type u}
    {X : GeometricSystem K m L} {f : α → (X.vertex Finset.univ).carrier}
    (hlift : ExactBoundaryLiftingAt D m L μ) (Tr : BranchTree K D L Q μ ϵ β X f)
    (η : Set.Iio ϵ → Bool) : Tr.LeafIsoAt η := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hlift _ _ (Tr.PC ϵ le_rfl η) (Tr.PR ϵ le_rfl)
    (Tr.C_uniform ϵ le_rfl η) (Tr.R_uniform ϵ le_rfl) (Tr.b ϵ le_rfl η) (Tr.b_pointed ϵ le_rfl η)
  exact ⟨e, h1, h2, h3, h4⟩

end
end AEC
