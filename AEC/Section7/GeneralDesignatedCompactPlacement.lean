module

public import AEC.Section7.GeneralCompactPlacement
public import AEC.Section7.GeneralDesignatedTesting

@[expose] public section

namespace AEC
section

universe u

open Cardinal

variable {lab : Type u} {arity : lab → ℕ}

/-- Compactify parameter-indexed local placements, then use designated testing to obtain agreement
on every designated term. No system arrow from the source presentation is assumed. -/
theorem PlacementRel.compact_designated_agreement
    (N : PlacementRel lab arity)
    {I : Type u} [LinearOrder I] [Nonempty I] [WellFoundedLT I]
    {α A : Type u} {m : ℕ} (𝒜 : Set (Set lab × Set (Fin m)))
    {g : Cardinal.{u} → Cardinal.{u}} (hTester : N.toNatRel.DesignatedTester 𝒜 g)
    (σ χ : Cardinal.{u}) (hσinf : aleph0 ≤ σ) (hα : #α ≤ σ) (hσχ : σ < χ)
    (hgχ : g σ ≤ χ)
    (hlab : #lab ≤ χ) (hpow : χ ^ σ = χ)
    (κ : I → Fin m) (hκ : Monotone κ)
    (rep : A → SupportTerm lab arity I) (source : Placement lab arity I α)
    (hcover : ∀ t, Designated 𝒜 κ t → ∃ a, rep a = t)
    (q : ∀ {β : Type u}, #β ≤ χ → (β → A) →
      α ⊕ β → SupportTerm lab arity source.J)
    (hq : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A),
      q hβ p = source.joint (fun b => rep (p b)))
    (hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ)
      (p : β → A) (ι : β' → β),
      N.R (fun i => q hβ p (Sum.map id ι i))
        (q hβ' (fun b => p (ι b))))
    (hloc : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A),
      ∃ P : Placement lab arity I α,
        N.R (P.joint (fun b => rep (p b))) (q hβ p)) :
    ∃ P : Placement lab arity I α,
      N.toNatRel.AgreeOnTerms P source {t | Designated 𝒜 κ t} := by
  obtain ⟨P, hP⟩ := N.compact_placement rep σ χ hσinf hα hσχ hlab hpow q hcoh hloc
  have hsmall : ∀ Y : Set (SupportTerm lab arity I),
      (∀ t ∈ Y, Designated 𝒜 κ t) → #Y ≤ g σ →
      N.toNatRel.AgreeOnTerms P source Y := by
    intro Y hY hYcard β par hpar
    classical
    let p : ↥Y → A := fun t => Classical.choose (hcover t.1 (hY t.1 t.2))
    have hp : ∀ t, rep (p t) = t.1 := fun t => Classical.choose_spec
      (hcover t.1 (hY t.1 t.2))
    have hYχ : #(↥Y) ≤ χ := hYcard.trans hgχ
    have hbase := hP hYχ p
    rw [hq hYχ p] at hbase
    have hrep : (fun t : ↥Y => rep (p t)) = Subtype.val := funext hp
    rw [hrep] at hbase
    have hIndexed := N.reindex _ _ (Sum.map id (fun b => ⟨par b, hpar b⟩)) hbase
    have hleft : (fun c => P.joint Subtype.val
        (Sum.map id (fun b => ⟨par b, hpar b⟩) c)) = P.joint par := by
      funext c
      cases c <;> rfl
    have hright : (fun c => source.joint Subtype.val
        (Sum.map id (fun b => ⟨par b, hpar b⟩) c)) = source.joint par := by
      funext c
      cases c <;> rfl
    rw [hleft, hright] at hIndexed
    exact hIndexed
  refine ⟨P, hTester κ hκ σ hσinf hα P source hsmall⟩

end
end AEC
