module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4744
- step: coordinatewise domination of valid vectors gives a colour-preserving order embedding of the configurations fixing the frozen data: embed the shorter ordinal interval into the longer one and the identity on each rational fibre.
- excerpt: aec.tex 4744 "If two valid vectors satisfy α_{i,u} ≤ β_{i,u} at every coordinate, embed the shorter ordinal interval into the longer one at each coordinate, and send each full rational fiber by the identity on its rational coordinate. Together with the identity on F, these maps give an order embedding of the two configurations, fixing the candidate supports and the old frozen data. Every old position stays in its tile"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_embed {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ}
    {F : CFrozen lab arity σ m} {v w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : RLayout F v)
    (W' : RLayout F w) (hvw : ∀ c, v c ≤ w c) :
    ∃ (hI : W.I ↪o W'.I) (hL : W.L ↪o W'.L),
      (∀ i, hL (W.e i) = W'.e (hI i)) ∧ (∀ t, hL (W.ιT t) = W'.ιT t) ∧
        ∀ i, W'.κ (hI i) = W.κ i := by
  sorry

end
end AEC
