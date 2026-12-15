module

public import AEC.Section11.infra_11_10_tb_stage
public import AEC.Section11.infra_11_10_tb_base
public import AEC.Section11.infra_11_10_tb_succ
public import AEC.Section11.infra_11_10_tb_limit
public import AEC.Section11.infra_11_10_tb_le_refl
public import AEC.Section11.infra_11_10_tb_le_trans
public import AEC.Section11.infra_11_10_tb_engine

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: the whole branch: transfinite recursion over the levels, from the root through successor and limit steps.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. ... At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The branch `b` (aec.tex 4494): a stage that has passed every level, for a well-ordered set
of fewer than `μ` levels. -/
theorem infra_11_10_tb_branch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hβ : #β < μ)
    [LinearOrder J] [WellFoundedLT J] (hJ : #J < μ) :
    ∃ a : TbStage w f b, a.done = Set.univ := by
  sorry

end
end AEC
