module

public import AEC.Section12.BoundaryMatch
public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4778
- step: (f4) local possibility: for a match satisfying (15), a bounded request v and one bounded boundary list, some tuple of the actual target top realizes the transported joint comparison over the list and the old tuple.
- excerpt: aec.tex 4778–4780 "Every bounded local request is possible in the target top. To see this, collect all its boundary parameters into one bounded list. The invariant matches that list jointly with a⁻. Bounded diagram homogeneity, or the equivalent saturation clause, then realizes the requested extension v⁻ over its target copy and the actual old tuple."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof. INTERPRETATION: "possible in the target top" is realization by a tuple of the target top for that one list (the witness may depend on the list).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), BoundaryMatch SD h μ a b →
        ∀ (v : β → (X.vertex Finset.univ).carrier) {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier),
          #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2))) := by
  sorry

end
end AEC
