module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:80
- step: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.
- excerpt: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.

Finitely many cardinals below the infinite κ, and γ < κ, have a common bound χ with γ ≤ χ < κ (aec.tex 5262, 5264). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

theorem infra_14_3_st_ch_bound {κ γ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hγκ : γ < κ)
    {ι : Type u} [Finite ι] (a : ι → Cardinal.{u}) (ha : ∀ i, a i < κ) :
    ∃ χ, γ ≤ χ ∧ χ < κ ∧ ∀ i, a i ≤ χ := by
  sorry

end
end AEC
