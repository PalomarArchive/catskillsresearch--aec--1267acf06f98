module

public import AEC.Section12.SplitLastAxis
public import AEC.Section12.StepOfShape
public import AEC.Section11.Results

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4690
- step: (b1) the minus child: splitting off the last axis of X gives the pointed uniform lower layer X⁻, the pointed uniform upper layer Y⁻ and the layer arrow X⁻ → Y⁻, a step of shape Q whose complementary pieces are the upper pieces.
- excerpt: aec.tex 4682 "Split off the last axis k. The lower layer X⁻ and the upper layer Y⁻ form an arrow X⁻ → Y⁻ of G_L"; 4684 "The extension adds rank µ at a fixed upward closed Q ⊆ L and add no rank at the other labels. Call such a step a step of shape Q."; 4372 "put X_s = Z_s and Y_s = Z_{s∪{k}}".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_fail_minus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (X : GeometricSystem K (m + 1) (extendFamily m L Q)) (PX : X.IsPointed D), X.UniformAt μ →
        ∃ (PXm : (X.lowerLayer hL).IsPointed D) (PXp : (X.upperLayer hL hQ).IsPointed D),
          (∀ t, PXm.copy t = PX.copy (castUp m t)) ∧ (∀ t, PXp.copy t = PX.copy (withLast m t)) ∧
          (X.lowerLayer hL).UniformAt μ ∧ (X.upperLayer hL hQ).UniformAt μ ∧
          ∃ g : GeometricArrow K (X.lowerLayer hL) (X.upperLayer hL hQ),
            (∀ s, g.onVertex s = X.layerMap hL hQ s) ∧ g.IsPointed PXm PXp ∧
            g.IsStepOfShape Q μ ∧ IsPieceExtension g (fun s hs => X.upperComplement s hs) := by
  sorry

end
end AEC
