module

public import Mathlib.Order.WellFounded
public import Mathlib.Order.Basic
public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:70
- step: We construct continuous chains of subsystems ... and compatible full system isomorphisms
- excerpt: Let δ = cf(κ). ... We construct continuous chains of subsystems $ (U_{i^{-}}: i < $ δ), $ (U_{i^{+}}: i < $ δ), and compatible full system isomorphisms $ f_{i}: U_{i^{-}} ≃ U_{i^{+}}. $

Recursion with history along a well-order (the construction of the chain, aec.tex 5256): if a new element can be chosen after every admissible history, there is a sequence each of whose elements is admissible after its own history. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u v

set_option linter.unusedVariables false

open Cardinal

theorem infra_14_3_st_ch_rec {J : Type u} [LinearOrder J] [WellFoundedLT J] {σ : Type v}
    (Q : ∀ i : J, ({j // j < i} → σ) → σ → Prop)
    (step : ∀ i (c : {j // j < i} → σ),
      (∀ x : {j // j < i}, Q x.1 (fun y => c ⟨y.1, y.2.trans x.2⟩) (c x)) → ∃ b, Q i c b) :
    ∃ F : J → σ, ∀ i, Q i (fun j => F j.1) (F i) := by
  sorry

end
end AEC
