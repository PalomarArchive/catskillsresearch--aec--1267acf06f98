module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.LayoutTestingBound
public import AEC.Section12.infra_12_6_ab_levels
public import AEC.Section12.infra_12_6_ab_shrink
public import AEC.Section12.infra_12_6_ab_close
public import AEC.Section12.infra_12_6_ab_pattern_strip
public import AEC.Section12.infra_12_6_ab_realize
public import AEC.Section12.infra_12_6_ab_extend
public import AEC.Section12.infra_12_6_ab_terms_card

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: AEC/Section12/text.md:94
- step: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level.
- excerpt: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level. Let V ⊆ J be a convex substrip of cardinality µ. Let B ⊆ E(J) be a permitted parameter layout, with chosen representations of all its entries using positions in J \ V. Include the fixed point data among these represented parameters.
- note: INTERPRETATION (Dec 15): restated to the quoted text (aec.tex 4832): the parameters are a permitted layout B with chosen representations q0 in J minus V, entering through its testing bound (LayoutTestingBound, aec.tex 4750, 4756 "Choose a bounded test cardinal χ < µ at least the tuple length and the testing bound for this permitted layout", 4766 "its testing bound gives equality on every bounded test"); the level class may depend on that bound; the conclusion is over every bounded list from B at infinite bounds. The former form quantified over every list of terms avoiding V, which no testing bound covers when J minus V is not well-ordered. Pointedness of E(J) is not represented: the proof uses the point only as one more fixed parameter of B (4756 "S ... containing the supports of the fixed old entries and the point"), and in Theorem 12.2 the point data lie in the boundary layout.
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_6_ab_levels` (sufficiently closed levels), `infra_12_6_ab_side`, `infra_12_6_ab_shrink` (4756 shrink J*), `infra_12_6_ab_close` (4756 Lemma 6.14), `infra_12_6_ab_pattern`, `infra_12_6_ab_pattern_strip` (4762 joint order patterns), `infra_12_6_ab_realize` (4760 realization in E(S ∪ V)), `infra_12_6_ab_extend` (4766 testing bound), `infra_12_6_ab_terms_card` (4760, added later: REPAIR OF STUB DECOMPOSITION); this theorem is the assembly. INTERPRETATION (Dec 15): `[CategoricalUnbounded K]` added to Lemma 12.6 and its chain (`infra_12_6_above`, `infra_12_6_remaining`, `infra_12_6_assemble`, `lemma_12_6`): it is the paper's standing hypothesis (aec.tex 519 "it suffices to fix one AEC K categorical in unboundedly many cardinals"), needed for the categoricity of the sufficiently closed level µ used by the saturation step (4760); the only caller (`infra_12_2_fw_realize`) already has it.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∀ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {B : Type u} (q0 : B → SupportTerm E.lab E.arity J), (∀ b a, (q0 b).pos a ∉ V) →
        LayoutTestingBound K E D q0 μ g →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z (fun k => q0 (q k)))
                  (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) := by
  sorry

end
end AEC
