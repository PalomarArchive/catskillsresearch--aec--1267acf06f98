module

public import AEC.Section10.infra_10_7_prime_avoid
public import AEC.Section6.ProductTied
public import AEC.Section7.MixedLevel
public import AEC.Section10.SemProduct

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3941
- step: bridge step (b): a realization of p₀ outside a model A ≥ M₀ of size λ₀ is the tied free lift (`IsTiedFreeMixed`) of p₀ along the coded copy of M₀ in A, read in the single-model scheme.
- excerpt: aec.tex 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (b) of `infra_10_3_swap_tail`. Proposition 10.2's last sentence identifies the unique nonalgebraic extension with the free lift; here the free lift is Theorem 6.10's tied free lift in the single-model scheme. Plan: the tied free lift of p₀ to A exists (Theorem 6.10), restricts to p₀ and is nonalgebraic, so it realizes p₀ outside A (`RealizesStrong`), and `unique_ext` identifies it with the given realization. No paper statement changes.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_free (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (A N : Model K.τ) (hA : K.Mem A) (hN : K.Mem N) (hAc : Model.card A = D.lam0)
      (hNc : Model.card N = D.lam0) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
      (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier)
      (iA : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel A hA hAc)))
      (j : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel A hA hAc))
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel N hN hNc))),
      K.Strong fA → K.Strong g →
      (∀ m, iA.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = SMObject.ofModelEquiv A hA hAc (fA m)) →
      (∀ x, j.onVertex PUnit.unit (SMObject.ofModelEquiv A hA hAc x) =
        SMObject.ofModelEquiv N hN hNc (g x)) →
      D.realizes N (g.comp fA) a → (∀ x, g x ≠ a) →
      IsTiedFreeMixed iA (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b))
        (pointsOver K D hD0 j trivial (idx := PUnit.{u+1})
          (fun _ => SMObject.ofModelEquiv N hN hNc a))
        (Equiv.refl _) := by
  sorry

end
end AEC
