module

public import AEC.Section12.TiledTesting
public import AEC.Section12.infra_12_5_cat

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4730
- step: the hypothesis of Lemma 12.5 (agreement on every parameter query from B of size at most γ, with c fixed) gives agreement of the two placements on every set of at most γ designated terms, at every query size (diagram levels compared by categoricity).
- excerpt: aec.tex 4730 "Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most g_A(σ, τ), with c retained as fixed data."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond `infra_12_5_raw`'s own plus categoricity in unboundedly many cardinals, which `infra_12_5_cat` reads off D.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_query_in (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (E : OrderPresentation K) (D : StableDiagram K)
    {J₀ : Type u} [LinearOrder J₀] [Nonempty J₀] {m : ℕ} (𝒜 : Finset (Finset (Fin m)))
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] {Istar : Type u} [LinearOrder Istar]
    [Nonempty Istar] (incl : TiledOrder J₀ H ↪o Istar) {α β : Type u} (σ τ : Cardinal.{u})
    (hσ : #α ≤ σ) (hτ : #β ≤ τ) (hσinf : aleph0 ≤ σ) (t s : α → SupportTerm E.lab E.arity Istar)
    (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H)) (γ : Cardinal.{u})
    (hyp : ∀ (ι : Type u) (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1)) (hq : #ι ≤ γ) (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + γ),
        SameNaturalDiagram K E D (σ + τ + γ) hquery
          (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))
          (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2)))
    (Y : Set (SupportTerm E.lab E.arity (TiledOrder J₀ H)))
    (hY : ∀ y ∈ Y, Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y) (hYc : #Y ≤ γ) :
    ({ J := Istar, f := incl, z := Sum.elim t (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)).AgreeOnTerms E D ({ J := Istar, f := incl, z := Sum.elim s (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)) Y := by
  sorry

end
end AEC
