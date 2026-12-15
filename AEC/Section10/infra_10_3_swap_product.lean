module

public import AEC.Section10.infra_10_7_prime_avoid
public import AEC.Section6.ProductTied
public import AEC.Section7.MixedLevel
public import AEC.Section10.SemProduct
public import AEC.Section10.infra_10_3_swap_free

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:2688
- step: bridge step (c): a configuration of Definition 10.3 (entries `v` in a size-λ₀ model B ≥ M₀ of an amalgam, the new entry `x` a realization of p₀ outside B) is the tied product `tp(v) ⊗ p₀` (`IsProductTied`) of the coded tuples over the coded copy of M₀.
- excerpt: aec.tex 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."; 3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $."; 3967 "an identification of two copies of that type is witnessed in an amalgam"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (c) of `infra_10_3_swap_tail`. Uses (b) for the last entry, coding a size-λ₀ section of the amalgam as the common host. No paper statement changes.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (v : Fin k → S.carrier) (x : S.carrier),
      D.realizes S fS x → (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ i : Fin (k), ∃ d, dW d = h (v i)) ∧ ∀ d, dW d ≠ h x) →
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (E : ULift.{u} (Fin k) ⊕ PUnit.{u+1} ≃ ULift.{u} (Fin (k + 1))),
      (∀ i, E (Sum.inl i) = ⟨i.down.castSucc⟩) → E (Sum.inr PUnit.unit) = ⟨Fin.last k⟩ →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i => (SMObject.ofModelEquiv S hS hSc) (v i.down))) (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)) (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v x) i.down))) E := by
  sorry

end
end AEC
