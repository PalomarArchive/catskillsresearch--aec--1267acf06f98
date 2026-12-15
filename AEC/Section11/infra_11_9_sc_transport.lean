module

public import AEC.Section11.infra_11_9_sc_defs
public import AEC.Section11.Theorem119

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: transport to G_L: the second assertion for arbitrary pointed systems follows from the same assertion for objects of G_L with their faces.
- excerpt: aec.tex 4492 "We finish the second assertion of the theorem. Identify the two bases with X, and keep the prescribed bijections of all complementary pieces."; 4332 "The resulting scheme is denoted G_L"
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). Each system is realized as an object of G_L by a pointed vertex-bijective arrow carrying pieces onto pieces (GLSchemeBase.realize); the arrows and the prescribed bijections are carried along.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_transport (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hlam : D.lam0 ≤ μ)
    (h : infra_11_9_SchemeAmalgam Gd hμ) : ClassifyAmalgam D n L μ := by
  sorry

end
end AEC
