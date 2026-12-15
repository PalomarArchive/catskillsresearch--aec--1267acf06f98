module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.JointDiagram
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4694
- step: no upper test: every occurrence lies on a lower face (not containing the last axis k); the base isomorphism e on the lower top and the strong inclusions give equality.
- excerpt: aec.tex 4694 "If there is no upper test $ d^{-},$ the base isomorphism and the strong arrows already give equality, so this case cannot witness failure."; 4690 "All occurrences from the lower layer may be included in f"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): case of `infra_12_3_active` on one more axis (shape `extendFamily m L Q`, Definition 11.1) in which no occurrence face contains the last axis.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_act_lower (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          (∀ i, Fin.last m ∉ (occ i).1.1) → h.JointDiagramAt SD occ := by
  sorry

end
end AEC
