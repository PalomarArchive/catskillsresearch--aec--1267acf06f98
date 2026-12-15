module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4476
- step: a tuple b realized in B and a tuple over B that is tied free from A have product over A (Proposition 6.12's definition of p ⊗ q).
- excerpt: aec.tex 4476 "Hence d and a_n have product over V_n."; 2688 "realize p in an extension B ≥ A and then realize q^B in a further extension. The joint type of (x, y) over A, denoted p ⊗ q"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Realizing b in B and then a tuple over B tied free from A gives the product over A
(aec.tex 2688, 4476). -/
theorem infra_11_12_fb_join {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) {ι : Type u}
    (b : ι → Occurrence K S (W.asSystem hμ B)) (p : TupleOver K S W hμ B)
    (hfree : General.IsTiedFree f (p.restrict f hf) p (Equiv.refl _)) :
    General.IsProductTied (asTuple f hf b) (p.restrict f hf) ((asTuple f hf b).join p)
      (Equiv.refl _) := by
  sorry

end
end AEC
