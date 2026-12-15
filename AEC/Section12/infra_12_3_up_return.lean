module

public import AEC.Section12.UpperTree
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4708
- step: (c) successor stage: over a branch world C receiving an arrow from X⁻ (taking f to f_η), a return isomorphism X⁻ ≃ C taking f to f_η, and the minus and plus extensions transported along it: children of C with opposite comparisons to f_η and the given identification of their proper upper vertices.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in the working scheme is implemented by an isomorphism. Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."; 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists: categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along that identification."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The reference step R_i → R_{i+1} (4706) is the minus child of this transport over R_i, so it needs no separate node.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_return (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D), X.UniformAt μ →
        ∀ (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f),
          #α < μ → ReturnTransport D SD Q μ PX f ch0 := by
  sorry

end
end AEC
