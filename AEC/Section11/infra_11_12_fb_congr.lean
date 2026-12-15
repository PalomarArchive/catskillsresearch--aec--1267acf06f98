module

public import AEC.Section11.Claim1112
public import AEC.Section11.infra_11_12_fb_source_congr

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:2688
- step: a tied product depends only on the Galois types of its factors and of the joint.
- excerpt: aec.tex 2688 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices."; 4470 "the tuple d and every a_i retain their actual positions in U. Equivalently, the witnessing-chain amalgamation may retain all of these data in a common extension."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. Used to read the product computed in the common extension of the witnessing chain back on the tuples hosted in U.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied products are invariant under Galois-type equality of the factors and the joint
(aec.tex 2688, 4470). -/
theorem infra_11_12_fb_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q joint p' q' joint' : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
        (e' : p'.idx ⊕ q'.idx ≃ joint'.idx) (ep : p.idx ≃ p'.idx) (eq : q.idx ≃ q'.idx)
        (ej : joint.idx ≃ joint'.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → p'.ν = μ → q'.ν = μ → joint'.ν = μ →
        #p.idx < μ → #q.idx < μ →
        SameGaloisType p p' ep (Equiv.refl _) → SameGaloisType q q' eq (Equiv.refl _) →
        SameGaloisType joint joint' ej (Equiv.refl _) →
        e.trans ej = (Equiv.sumCongr ep eq).trans e' →
        General.IsProductTied p q joint e → General.IsProductTied p' q' joint' e' := by
  sorry

end
end AEC
