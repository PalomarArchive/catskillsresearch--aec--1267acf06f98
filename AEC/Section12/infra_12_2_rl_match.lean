module

public import AEC.Section12.OrderPlacementRel
public import AEC.Section12.PlacedMatch
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4784
- step: (r3) the realized tuple satisfies (15): a tuple of E(J) retaining the old representations and having the natural diagram of the placement jointly with every bounded boundary query, read in the target top through the tiled presentation, satisfies (15) for the larger tuple.
- excerpt: aec.tex 4784 "It realizes the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple."; 4776 "D^K(a⁻, b) = D^K(a⁺, h(b)) for every bounded occurrence-tagged b in B⁻. (15)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_rl_match {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) (hω : aleph0 < μ) {α β : Type u}
    (a : α → (X.vertex Finset.univ).carrier) (b : α → (Y.vertex Finset.univ).carrier)
    (v : β → (X.vertex Finset.univ).carrier)
    (rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrb : ∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i))
    {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar] (incl : d.Vertex Finset.univ ↪o Jstar)
    (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar)
    (hpl : PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ)
    (q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hq0 : ∀ o, Tm.E.realize (q0 o) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)))
    (z : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hzold : ∀ i, SupportTerm.along incl (z (Sum.inl i)) = SupportTerm.along incl (rb i))
    (hz : ∀ {ι : Type u} (q : ι → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)) (κ : Cardinal.{u})
      (hq : #((α ⊕ β) ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
        SameNaturalDiagram K Tm.E SD κ hq (Sum.elim z (fun k => q0 (q k)))
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k))))) :
    BoundaryMatch SD h μ (Sum.elim a v)
      (Sum.elim b (fun j => (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inr j))))) := by
  sorry

end
end AEC
