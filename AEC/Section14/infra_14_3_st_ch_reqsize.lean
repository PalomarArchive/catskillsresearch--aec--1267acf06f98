module

public import AEC.Section14.infra_14_2_su_union

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:80
- step: the next requested enumeration segments
- excerpt: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.

The requested points at a stage, an initial segment below some α_i of the enumerations of the finitely many vertices, are fewer than κ (aec.tex 5264, 5276–5280). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_reqsize {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {n : ℕ}
    (V : Finset (Fin n) → Type u) (e : ∀ t, κ.ord.ToType → V t) (a : κ.ord.ToType)
    (A : Set κ.ord.ToType) (hA : A ⊆ Set.Iio a) :
    #(Σ t, {x // x ∈ e t '' A}) < κ := by
  sorry

end
end AEC
