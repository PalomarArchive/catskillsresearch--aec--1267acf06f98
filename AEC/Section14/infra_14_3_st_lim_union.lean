module

public import AEC.Section2.DirectedLimit
public import AEC.Section14.infra_14_2_su_union

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:90
- step: The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom.
- excerpt: The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom.

Union of an increasing family of strong submodels of a model of K, indexed by a nonempty linear order (aec.tex 5274): it is a model of K, strong in the ambient model, with range the union of the ranges. Generalizes `infra_14_2_su_union` (indexed by ℕ) to the limit stages i < δ. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_union (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (N : I → Model K.τ) (f : ∀ i, Language.Embedding K.τ (N i).carrier M.carrier)
    (hf : ∀ i, K.Strong (f i))
    (hmono : ∀ i j, i ≤ j → Set.range (f i) ⊆ Set.range (f j)) :
    ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier M.carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range (f i) := by
  sorry

end
end AEC
