module

public import AEC.Section12.TiledTesting
public import AEC.Section12.infra_12_5_embed
public import AEC.Section12.infra_12_5_witness

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4748
- step: for a fixed frozen record, an unequal comparison in any valid configuration differs on designated parameter terms supported on a set of positions of bounded cardinality.
- excerpt: aec.tex 4746 "Coordinatewise domination between the two valid configurations gives the embedding just constructed, so the query witnessing inequality in the smaller configuration still witnesses inequality after that embedding."; 4748 "An unequal comparison in any valid configuration therefore differs on a designated parameter query of at most that bounded cardinality, retaining c as fixed data."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_embed`, `infra_12_5_witness`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_small {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
    (D : StableDiagram K) {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
    (F : CFrozen E.lab E.arity σ m) :
    ∃ b : Cardinal.{u}, ∀ {I L : Type u} [LinearOrder I] [Nonempty I] [LinearOrder L] (κ : I → Fin m),
      Monotone κ → ∀ (e : I ↪o L) (ιT : ↥F.F.T ↪o L),
      (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) →
      (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) →
      (∀ (c : LowerSet ↥F.F.T) (col : Fin m), ∃ o : Ordinal.{u},
        Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
          (o.ToType ×ₗ ULift.{u} ℚ))) →
      ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
          Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) } {t | Designated 𝒜 κ t} →
      ∃ X : Set I, #X ≤ b ∧
        ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
            Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
          { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
          {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  sorry

end
end AEC
