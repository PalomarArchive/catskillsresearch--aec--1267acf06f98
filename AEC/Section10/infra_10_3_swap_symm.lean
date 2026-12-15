module

public import AEC.Section10.infra_10_7_prime_avoid
public import AEC.Section6.ProductTied
public import AEC.Section7.MixedLevel
public import AEC.Section10.SemProduct

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:2688
- step: bridge step (d): for tied products `(tp(v) ⊗ p) ⊗ p` of coded tuples at level λ₀, exchanging the last two coordinates keeps the Galois type over the coded copy of M₀ (Proposition 6.12 clauses 2–4 at level λ₀).
- excerpt: aec.tex 2688 (Proposition 6.12) "The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices. Binary products are symmetric, with the indicated permutation of coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections."; 3963 "These definitions do not depend on the section. ... Products are permutation invariant, so independence is a property of the underlying finite set."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (d) of `infra_10_3_swap_tail`. Plan: `(tp(v) ⊗ p) ⊗ p = tp(v) ⊗ (p ⊗ p)` (clause 4), `p ⊗ p` symmetric (clause 3), independence of choices (clause 2). `proposition_6_12` hides its tail; λ₀ lies in the tail of its proof for σ = ℵ₀ (`lamClosed_wide_lt`), so the fill uses the level form behind it. No paper statement changes.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_symm (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (v : Fin k → S.carrier) (y z : S.carrier)
      (p : TupleOver K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)), p.ν = D.lam0 → #p.idx ≤ ℵ₀ →
    ∀ (E1 : ULift.{u} (Fin k) ⊕ p.idx ≃ ULift.{u} (Fin (k + 1)))
      (E2 : ULift.{u} (Fin (k + 1)) ⊕ p.idx ≃ ULift.{u} (Fin (k + 1 + 1))),
      (∀ i, E1 (Sum.inl i) = ⟨i.down.castSucc⟩) → (∀ j, E1 (Sum.inr j) = ⟨Fin.last k⟩) →
      (∀ i, E2 (Sum.inl i) = ⟨i.down.castSucc⟩) → (∀ j, E2 (Sum.inr j) = ⟨Fin.last (k + 1)⟩) →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i => (SMObject.ofModelEquiv S hS hSc) (v i.down))) p (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v y) i.down))) E1 →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v y) i.down))) p (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down))) E2 →
      SameGaloisType (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y) i.down))) (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down)))
        (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
