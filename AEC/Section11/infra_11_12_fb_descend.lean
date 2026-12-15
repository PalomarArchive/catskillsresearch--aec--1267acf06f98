module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4478
- step: restricting the base of a tied product along g : X → A, when the second factor over A is tied free from X.
- excerpt: aec.tex 4478 "The base-change rule of Proposition 6.12, together with the freeness of a_n over V_n from X, gives that a_n and d have product over X."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. REPAIR OF ENGLISH PROOF: see infra_11_12_fb_swap; this is the restriction step, by transitivity of tied free lifts (`infra_79s_tied_trans`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A tied product over A restricts to a tied product over X when the second factor is tied
free over A from X (aec.tex 4478). -/
theorem infra_11_12_fb_descend {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X A : W.Object μ hμ)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
        (hg : W.permitted (X := X) (Y := A) g)
        (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsTiedFreeMixed g (q.restrict g hg) q (Equiv.refl _) →
        General.IsProductTied p q joint e →
        General.IsProductTied (p.restrict g hg) (q.restrict g hg) (joint.restrict g hg) e := by
  sorry

end
end AEC
