module

public import AEC.Section12.PlacedMatch
public import AEC.Section12.TopOnlyTile
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4784
- step: (f7) realization: a placement with the prescribed comparison on every bounded query, retaining the old tuple whose representations avoid an unoccupied convex strip of cardinality µ in the top-only tile, is realized by Lemma 12.6 by a tuple of the actual target top satisfying (15) for the larger tuple.
- excerpt: aec.tex 4784 "Apply Lemma 12.6 to this substrip. It realizes the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple. This completes the forward step."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_realize (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) (Tm : PointedOrderTemplate D) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (σ' : ActiveLabel L ↪ ℕ)
        (htop : (Finset.univ : Finset (Fin n)) ∈ L) (d : TiledOrders Tm.J₀ σ'),
        #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY)
        {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
        (b : α → (Y.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier),
        #α < μ → #β < μ →
      ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
        (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
      ∀ V : Set (d.Vertex Finset.univ), V.OrdConnected → #V = μ →
        (∀ p ∈ V, d.tileOf p.1 = some (topSlot σ' htop)) → (∀ i k, (rb i).pos k ∉ V) →
      ∀ {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar] (incl : d.Vertex Finset.univ ↪o Jstar)
        (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
        (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) →
        PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ →
        ∃ w : β → (Y.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  sorry

end
end AEC
