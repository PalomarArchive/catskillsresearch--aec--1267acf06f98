module

public import AEC.Section11.infra_11_10_tb_stage

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: the root of the branch: the stage X itself, with no level passed.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The root stage (aec.tex 4494): `X` with the identity arrows and no marked level. -/
theorem infra_11_10_tb_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} (w : TbWitness Gb hμ X labs hlabs) {β : Type u}
    (f : β → Occurrence K S (W.asSystem hμ X)) {J : Type u} (b : J → Bool) :
    ∃ a : TbStage w f b, a.done = ∅ := by
  sorry

end
end AEC
