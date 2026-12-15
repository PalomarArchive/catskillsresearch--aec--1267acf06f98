module

public import AEC.Section12.OrderPlacementRel

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (p3) Lemma 6.4's padded clause over a parameter set of an order presentation: if every bounded list of parameters has a locally possible prescription (realized in E(I) itself), coherently given by fixed terms, one placement over I realizes all prescriptions through the test size κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."; aec.tex 2593 "Let P be any chosen parameter set in a well-ordered presentation, with one fixed term representation for each parameter. ... For a padded order that need not be well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded subset and closure under the profile-count growth used in the proof. The conclusion then holds simultaneously at any one specified bounded test size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_compact {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    (E : OrderPresentation K) (D : StableDiagram K)
    {I : Type u} [LinearOrder I] [Nonempty I] {A ζ : Type u}
    (rep r : A → SupportTerm E.lab E.arity I) (x0 : ζ → SupportTerm E.lab E.arity I)
    (σ b κ : Cardinal.{u}) (hσinf : aleph0 ≤ σ) (hζ : #ζ ≤ σ) (hb : aleph0 ≤ b)
    (hσκ : σ ≤ κ) (hbκ : b ≤ κ) (hlab : #E.lab ≤ κ)
    (hloc : ∀ {β : Type u}, #β ≤ infra_69_pad_recursion σ b κ (Order.succ σ).ord →
      ∀ p : β → A, ∃ c : ζ → SupportTerm E.lab E.arity I,
        E.NatDiagAll D (Sum.elim x0 (fun j => r (p j))) (Sum.elim c (fun j => rep (p j)))) :
    ∃ P : Placement E.lab E.arity I ζ, ∀ {β : Type u}, #β ≤ κ → ∀ p : β → A,
      E.NatDiagAll D (P.joint (fun j => rep (p j))) (Sum.elim x0 (fun j => r (p j))) := by
  sorry

end
end AEC
