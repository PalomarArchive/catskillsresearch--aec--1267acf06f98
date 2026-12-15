module

public import AEC.Section12.PlacedMatch
public import AEC.Section12.TopOnlyTile
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (f6) identification at the Lemma 12.5 bound: if placements exist at every bounded test size, one placement has the prescribed comparison on every bounded query (Lemma 12.5 with the old tuple as fixed data).
- excerpt: aec.tex 4782 "Choose the test size at least the bound from Lemma 12.5, including the old tuple as fixed data. Any two such outputs agree on that bound, so the lemma identifies their full placed comparisons. Fix one output. For any bounded query choose another output at a test size including that query; their equality proves that the fixed output also has the prescribed value there. Thus a bounded tuple v* has the required placed comparison on every bounded query, with the previous coordinate equalities included."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof. The placements of `infra_12_2_fw_pad` are taken as the hypothesis (that step's output).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_ident (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : (Finset.univ : Finset (Fin n)) ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (σ' : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ'), d.IsAt μ →
        d.IsRationallyTiledAt μ → d.HasTopOnlyTile htop μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ (pY : TiledPresentation Tm d PY)
          {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
          (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
        (∀ κ < μ, ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ) →
        ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ := by
  sorry

end
end AEC
