module

public import AEC.Section12.OrderPlacementRel
public import AEC.Section12.PlacedMatch
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4778
- step: (p2) local possibility read in the E-order: for each bounded list of boundary parameters and old coordinates, the local possibility hypothesis gives terms over J whose joint natural diagram with the parameters' representing terms equals that of the representing terms of the source tuple with the source parameters.
- excerpt: aec.tex 4778 "Prescribe its joint comparisons with B⁺ by transport along h, and prescribe the actual values a⁺ for the old coordinates."; aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (pX : TiledPresentation Tm d PX) (pY : TiledPresentation Tm d PY)
    {α β : Type u} (a : α → (X.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier)
    (repX : (X.vertex Finset.univ).carrier → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrepX : ∀ x, Tm.E.realize (repX x) = pX.iso Finset.univ x)
    (rep : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrep : ∀ o, Tm.E.realize (rep (Sum.inl o)) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)))
    (b : α → (Y.vertex Finset.univ).carrier) (rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrb : ∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) (hrepr : ∀ i, rep (Sum.inr i) = rb i)
    (μ : Cardinal.{u}) (hμ0 : aleph0 < μ) (ht : ∀ σ, σ < μ → SD.t σ < μ)
    (hls : ls K < μ) (hcard : #(d.Vertex Finset.univ) = μ)
    (hloc : ∀ {γ : Type u} (occ : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)), #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))) :
    ∀ {γ : Type u} (p : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α), #((α ⊕ β) ⊕ γ) < μ →
      ∃ c : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
        Tm.E.NatDiagAll SD
          (Sum.elim (fun i => repX (Sum.elim a v i))
            (fun j => repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a (p j))))
          (Sum.elim c (fun j => rep (p j))) := by
  sorry

end
end AEC
