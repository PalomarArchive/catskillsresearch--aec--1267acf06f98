module

public import AEC.Section12.TiledTesting
public import AEC.Section12.infra_12_5_small

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4748
- step: the uniform bound: supremum over frozen records of size at most ζ and over the descriptors (m, 𝒜), increased to dominate |E| and ℵ₀, monotone in ζ.
- excerpt: aec.tex 4748 "Bound this cardinal over the set of witnesses and then over the set of frozen records. ... Increase the bound to dominate the input cardinals and take monotone majorants in σ and τ. This defines the required g_A independently of the level. Taking the same supremum over a fixed set of bounded descriptors proves the last uniformity assertion."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_small`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_bound {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ G : Cardinal.{u} → Cardinal.{u}, Monotone G ∧ (∀ ζ, aleph0 ≤ G ζ) ∧ (∀ ζ, #E.lab ≤ G ζ) ∧
      ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (ζ : Cardinal.{u})
        (F : CFrozen E.lab E.arity ζ (m + 1)),
        let 𝒜 : Set (Set E.lab × Set (Fin (m + 1))) := TiledTesting.designFam 𝒜
        ∀ {I L : Type u} [LinearOrder I] [Nonempty I] [LinearOrder L] (κ : I → Fin (m + 1)),
      Monotone κ → ∀ (e : I ↪o L) (ιT : ↥F.F.T ↪o L),
      (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) →
      (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) →
      (∀ (c : LowerSet ↥F.F.T) (col : Fin (m + 1)), ∃ o : Ordinal.{u},
        Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
          (o.ToType ×ₗ ULift.{u} ℚ))) →
      ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
          Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) } {t | Designated 𝒜 κ t} →
      ∃ X : Set I, #X ≤ G ζ ∧
        ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
            Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
          { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
          {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  sorry

end
end AEC
