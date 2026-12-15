module

public import AEC.Section10.infra_10_7_prime_avoid
public import AEC.Section6.ProductTied
public import AEC.Section7.MixedLevel
public import AEC.Section10.SemProduct

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3941
- step: bridge step (b'): a tied free lift of p₀ (`IsTiedFreeMixed`) to any object of the single-model scheme is not in the image of that object: the free lift of a nonalgebraic type is nonalgebraic.
- excerpt: aec.tex 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (b') of `infra_10_3_swap_tail` (the converse direction of (b) needed when a tied product is read back as a configuration of Definition 10.3, step (e)). No paper statement changes.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_free_out (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (μ : Cardinal.{u}) (hμ : μ ∈ (singleModelData_of_categorical K).eligible)
      (B : (singleModelData_of_categorical K).scheme.Object μ hμ) (f : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hμ B))
      (qB : TupleOver K oneVertexShape (singleModelData_of_categorical K).scheme hμ B) (eB : PUnit.{u+1} ≃ qB.idx),
      IsTiedFreeMixed f (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)) qB eB →
      ∀ x, qB.incl.onVertex PUnit.unit x ≠ (qB.val (eB PUnit.unit)).2 := by
  sorry

end
end AEC
