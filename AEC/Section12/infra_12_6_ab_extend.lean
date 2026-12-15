module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: aec.tex:4766
- step: the layout's testing bound extends equality on tests of size at most g(σ, 0) to every bounded test.
- excerpt: aec.tex 4766 "This proves equality on tests of size at most χ. Both tuples have placed comparisons over the original permitted layout, so its testing bound gives equality on every bounded test, as asserted."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data; CategoricalUnbounded K (aec.tex 519) is used for reindexing natural diagrams.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_ab_extend (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (E : OrderPresentation K) (D : StableDiagram K) {J : Type u} [LinearOrder J] [Nonempty J]
    {B : Type u} (q0 : B → SupportTerm E.lab E.arity J) {μ : Cardinal.{u}}
    {g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}} (hg : LayoutTestingBound K E D q0 μ g)
    {Istar : Type u} [LinearOrder Istar] [Nonempty Istar] (incl : J ↪o Istar)
    {α : Type u} (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hα : #α ≤ σ) (hσμ : σ < μ)
    (t s : α → SupportTerm E.lab E.arity Istar)
    (hsmall : ∀ {ι : Type u} (q : ι → B), #ι ≤ g σ 0 → ∀ (h : #(α ⊕ ι) ≤ σ + g σ 0),
      SameNaturalDiagram K E D (σ + g σ 0) h
        (Sum.elim t (fun k => SupportTerm.along incl (q0 (q k))))
        (Sum.elim s (fun k => SupportTerm.along incl (q0 (q k))))) :
    ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (h : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
      SameNaturalDiagram K E D κ h
        (Sum.elim t (fun k => SupportTerm.along incl (q0 (q k))))
        (Sum.elim s (fun k => SupportTerm.along incl (q0 (q k)))) := by
  sorry

end
end AEC
