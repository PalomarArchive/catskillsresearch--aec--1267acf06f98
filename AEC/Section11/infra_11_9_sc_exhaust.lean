module

public import AEC.Section11.infra_11_9_sc_defs

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: countable exhaustion of a target by bounded lists.
- excerpt: aec.tex 4492 "Choose countable exhaustions of the two targets by bounded lists; these exist because the eligible level µ has cofinality ω and there are only finitely many vertex sorts."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). Every vertex of an object at μ has cardinality μ (WorkingScheme.vertex_card).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_exhaust (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (hcof : Ordinal.cof μ.ord = ℵ₀) (Y : W.Object μ hμ) :
    ∃ (ι : ℕ → Type u) (d : ∀ k, ι k → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      (∀ k, #(ι k) < μ) ∧ ∀ t (y : ((Gd.G Y).vertex t).carrier), ∃ k i, d k i = ⟨t, y⟩ := by
  sorry

end
end AEC
