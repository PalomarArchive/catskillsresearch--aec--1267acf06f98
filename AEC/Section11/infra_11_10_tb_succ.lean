module

public import AEC.Section11.infra_11_10_tb_stage
public import AEC.Section11.infra_11_10_tb_transport
public import AEC.Section11.infra_11_10_tb_fresh_stack
public import AEC.Section11.infra_11_10_tb_le_refl

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: the successor step: pass the level η by the child for b η.
- excerpt: aec.tex 4494 "Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Successor step (aec.tex 4494): every stage has an arrow to a stage that has passed `η`. -/
theorem infra_11_10_tb_succ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hβ : #β < μ) (a : TbStage w f b) (η : J) :
    ∃ (a' : TbStage w f b) (kg : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)),
      TbLe a a' kg ∧ η ∈ a'.done := by
  sorry

end
end AEC
