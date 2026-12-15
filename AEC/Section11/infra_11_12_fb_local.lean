module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4476
- step: Proposition 6.13 at the limit of an ω-witnessing chain: a finite tuple over the top stage V_ω is tied free from some stage V_n.
- excerpt: aec.tex 4476 "The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type tp(d/V_ω; U) free from some V_n."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. The stages of a witnessing chain indexed by ω form a same-level chain whose union is the top stage (continuity of Definition 7.10), and `infra_613s_local` applies.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Proposition 6.13 on the stages of a witnessing chain for an ω-list (aec.tex 4476). -/
theorem infra_11_12_fb_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (L : TupleList W hμ X)
        [LinearOrder L.δ] (eω : L.δ ≃o ℕ) (C : General.TiedListWitnessingChain L)
        (p : TupleOver K S W hμ (C.stage ⊤)), p.ν = μ → Finite p.idx →
        ∃ i : L.δ, General.IsTiedFree (C.step (le_top : (i : WithTop L.δ) ≤ ⊤))
          (p.restrict (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow le_top)) p
          (Equiv.refl _) := by
  sorry

end
end AEC
