module

public import AEC.Section11.infra_11_10_tb_stage

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4496
- step: the rich leaf: a further rich extension of the end of the branch.
- excerpt: aec.tex 4496 "At every leaf make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over the original X_∅."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The rich leaf (aec.tex 4496): from a stage that has passed every level, a root-rich extension
of `X` with all marked tuples jointly fresh and the diagrams of every level. -/
theorem infra_11_10_tb_leaf_rich {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hrich : RichExtensionsAt D n L μ)
    (hβ : #β < μ) (a : TbStage w f b) (hdone : a.done = Set.univ) :
    ∃ (V : W.Object μ hμ) (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
      (gV : GeometricArrow K (Gb.G X) (Gb.G V))
      (mV : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V).vertex (labs p.2.down)).carrier),
      W.permitted (X := X) (Y := V) sfV ∧ gV.IsPointed (Gb.P X) (Gb.P V) ∧ gV.RootRich μ ∧
      JointlyFreshIndexed gV (fun p : J × ULift.{u} (Fin k) => labs p.2.down)
        (fun p => hlabs p.2.down) mV ∧
      ∀ η c, b η = c → TbDiag w f c V sfV (fun i => mV (η, i)) := by
  sorry

end
end AEC
