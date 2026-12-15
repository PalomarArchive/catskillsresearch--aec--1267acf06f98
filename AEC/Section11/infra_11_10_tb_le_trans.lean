module

public import AEC.Section11.infra_11_10_tb_stage

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: composition of arrows of stages.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Arrows of stages compose. -/
theorem infra_11_10_tb_le_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} {a a' a'' : TbStage w f b}
    {k1 : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)} {k2 : GeometricArrow K (Gb.G a'.V) (Gb.G a''.V)}
    (h1 : TbLe a a' k1) (h2 : TbLe a' a'' k2) : TbLe a a'' (k1.compArrow k2) := by
  sorry

end
end AEC
