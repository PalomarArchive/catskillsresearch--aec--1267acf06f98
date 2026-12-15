module

public import AEC.Section12.LayoutTestingBound
public import AEC.Section12.TopOnlyTile
public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4784
- step: (r2) the testing bound of Lemma 12.5 for the boundary layout: a permitted parameter layout given by representing terms of the boundary occurrences has the testing bound of Lemma 12.5 (Definition of a layout testing bound used by Lemma 12.6).
- excerpt: aec.tex 4770 "The finite family of these designated parts is exactly a parameter layout covered by Lemma 12.5. That lemma also allows the bounded old matched tuple as fixed data. Use its testing bound for this layout in the following placement and realization arguments."; 4750 (Lemma 12.6) "a permitted parameter layout B"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_rl_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) :
    ∃ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u},
      EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (σ' : ActiveLabel L ↪ ℕ)
        (d : TiledOrders Tm.J₀ σ'), d.IsRationallyTiledAt μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y)
        (pY : TiledPresentation Tm d PY)
        (q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ)),
        (∀ o, Tm.E.realize (q0 o) =
          pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2))) →
        LayoutTestingBound K Tm.E SD q0 μ g := by
  sorry

end
end AEC
