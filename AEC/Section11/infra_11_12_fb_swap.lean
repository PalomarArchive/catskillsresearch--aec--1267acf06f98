module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:2688
- step: symmetry of tied products: if p and q have product joint over A, then q and p have the same joint with the coordinates swapped.
- excerpt: aec.tex 2688 "Binary products are symmetric, with the indicated permutation of coordinates."; 4478 "gives that a_n and d have product over X"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. REPAIR OF ENGLISH PROOF (with fb_descend): the paper cites the base-change rule (p ⊗ q)^B = p_B ⊗ q^B; as formalized (`infra_612s_base_change`) it needs both factors to be free lifts over B, and tp(d/V_n) is not one. The descent from V_n to X instead swaps the factors (this node), restricts the base along X → V_n using that a_n is tied free over V_n from X (fb_descend), and swaps back.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Symmetry of tied binary products for a fixed joint (aec.tex 2688). -/
theorem infra_11_12_fb_swap {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsProductTied p q joint e →
        General.IsProductTied q p joint ((Equiv.sumComm _ _).trans e) := by
  sorry

end
end AEC
