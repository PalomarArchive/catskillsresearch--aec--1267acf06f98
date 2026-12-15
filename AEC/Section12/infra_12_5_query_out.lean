module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4730
- step: agreement of the two placements on all designated terms is the conclusion of Lemma 12.5: the same comparison over B together with c, for queries of any size.
- excerpt: aec.tex 4730 "Two placements ... have the same comparison over B together with the fixed tuple c"; 4728 "Let B be the union of the designated term sets E(J_A)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond `infra_12_5_raw`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_query_out (K : AbstractElementaryClass.{u}) (E : OrderPresentation K) (D : StableDiagram K)
    {J₀ : Type u} [LinearOrder J₀] [Nonempty J₀] {m : ℕ} (𝒜 : Finset (Finset (Fin m)))
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] {Istar : Type u} [LinearOrder Istar]
    [Nonempty Istar] (incl : TiledOrder J₀ H ↪o Istar) {α β : Type u} (σ τ : Cardinal.{u})
    (hσ : #α ≤ σ) (hτ : #β ≤ τ) (hσinf : aleph0 ≤ σ) (t s : α → SupportTerm E.lab E.arity Istar)
    (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H))
    (hag : ({ J := Istar, f := incl, z := Sum.elim t (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)).AgreeOnTerms E D ({ J := Istar, f := incl, z := Sum.elim s (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β))
      {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y}) :
    ∀ (κ : Cardinal.{u}) (ι : Type u) (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1))
      (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ),
        SameNaturalDiagram K E D (σ + τ + κ) hquery
          (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))
          (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2)) := by
  sorry

end
end AEC
