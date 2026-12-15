module

public import AEC.Section12.SplitLastAxis
public import AEC.Section12.StepOfShape
public import AEC.Section11.Repiece
public import AEC.Section12.ResultsSupport
public import AEC.Section11.Results

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4690
- step: (b3) the plus child: Y's upper layer, re-pieced by the images of the pieces of X⁻ under e followed by Y's layer map, together with Y's upper pieces, is pointed and uniform, and X⁻ →e X⁺ → Y⁺ is a pointed step of shape Q into it.
- excerpt: aec.tex 4684 "The boundary prescription gives a full system isomorphism e: X⁻ ≃ X⁺"; 4710 "using e on the plus base"; 4494 "Extend chosen basis pieces at every step"; 4360 "Replacing H_s by any basis of the same flat over its lower span".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own. INTERPRETATION: e need not carry the named pieces of X⁻ to those of Y's lower layer, so the plus child is Y⁺ with the exchanged pieces (Lemma 11.4, 4360); its vertices and inclusions are Y⁺'s.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_fail_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ (PXm : (X.lowerLayer hL).IsPointed D), (∀ t, PXm.copy t = PX.copy (castUp m t)) →
          (X.lowerLayer hL).UniformAt μ →
          ∃ (P : ∀ s, s ∈ L → Set ((Y.upperLayer hL hQ).vertex s).carrier)
            (PYp : ((Y.upperLayer hL hQ).repiece P).IsPointed D),
            (∀ t, PYp.copy t = PY.copy (withLast m t)) ∧
            ((Y.upperLayer hL hQ).repiece P).UniformAt μ ∧
            ∃ g : GeometricArrow K (X.lowerLayer hL) ((Y.upperLayer hL hQ).repiece P),
              (∀ s x, g.onVertex s x = Y.layerMap hL hQ s (h.splitLower hL s x)) ∧
              g.IsPointed PXm PYp ∧ g.IsStepOfShape Q μ := by
  sorry

end
end AEC
