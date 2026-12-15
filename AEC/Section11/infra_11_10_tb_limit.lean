module

public import AEC.Section11.infra_11_10_tb_stage
public import AEC.Section11.infra_11_5_union_system_inf

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: the limit step: the union of a chain of stages along the branch.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch. ... The total size along a branch is µ, so all unions are allowed."; Lemma 11.5 (4362) "Same-level chains of total size the level have unions in G_L".
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Limit step (aec.tex 4494): a coherent chain of stages, of length below `μ`, has a stage
above it, with coherent arrows. -/
theorem infra_11_10_tb_limit {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hβ : #β < μ)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I < μ)
    (cf : I → TbStage w f b)
    (kg : ∀ i j, i ≤ j → GeometricArrow K (Gb.G (cf i).V) (Gb.G (cf j).V))
    (hle : ∀ i j (h : i ≤ j), TbLe (cf i) (cf j) (kg i j h))
    (hcoh : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) t, (kg i l (hij.trans hjl)).onVertex t =
      ((kg j l hjl).onVertex t).comp ((kg i j hij).onVertex t)) :
    ∃ (a : TbStage w f b) (G : ∀ i, GeometricArrow K (Gb.G (cf i).V) (Gb.G a.V)),
      (∀ i, TbLe (cf i) a (G i)) ∧
        ∀ i j (h : i ≤ j) t, ((G j).onVertex t).comp ((kg i j h).onVertex t) = (G i).onVertex t := by
  sorry

end
end AEC
