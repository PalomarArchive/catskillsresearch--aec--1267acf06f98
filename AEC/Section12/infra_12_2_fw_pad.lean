module

public import AEC.Section12.PlacedMatch
public import AEC.Section12.TopOnlyTile
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (f5) padded placement at one test size: from locally possible prescriptions on every bounded boundary list, Lemma 6.4's padded-order clause gives, for each bounded test size κ, a placement of the requested tuple in an enlargement of the target's E-order, keeping the old tuple fixed, with the prescribed comparison on every boundary query of size at most κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof. The local possibility of `infra_12_2_fw_local` is taken as the hypothesis (it is that step's output).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_pad (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
        (∀ {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier), #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))) →
        ∀ κ < μ, ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ := by
  sorry

end
end AEC
