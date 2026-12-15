module

public import AEC.Section11.Theorem119
public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: the root isomorphism behind "In particular G_L is categorical": two pointed systems uniform at an eligible level have root models isomorphic over the indicated copy of M_0.
- excerpt: aec.tex 4413 "If X, Y ∈ G_L, an isomorphism e_∅ : X_∅ ≃ Y_∅ and arbitrary bijections between the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y. In particular G_L is categorical at these levels."; 4017 "Proposition 10.6 (Pointed working levels). At all sufficiently closed levels µ ..., models with a distinguished strong copy of M_0 whose enumeration has diagram ∆ form a categorical working scheme."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). INTERPRETATION: "In particular" needs some root isomorphism e_∅ carrying the copy of M_0; it is supplied by the categoricity of the pointed working scheme of Proposition 10.6 at its levels.
- open (Dec 15): left sorry. The categoricity of Proposition 10.6 in the repo (`PointedCopies.IsPointedScheme`, third clause; `infra_10_9_compare`) needs the fixed diagram, `C.RealizesDiagram P` (4017 "whose enumeration has diagram ∆"), or a strong map between the two pointed models. `GeometricSystem.IsPointed` carries only the legacy `D.Delta` (vacuous in the audit witnesses), so two arbitrary pointed roots X_∅, Y_∅ cannot be compared, and there is no general amalgamation over M_0 in the repo. Fix needs the fixed diagram on pointed systems (a definitional change across Section 11), not attempted here.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_root_iso (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∃ e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier,
          ∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a := by
  sorry

end
end AEC
