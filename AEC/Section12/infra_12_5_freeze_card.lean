module

public import AEC.Section12.TiledTesting
public import AEC.Section12.infra_12_5_exc_card

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4740
- step: the frozen set F (S, all of J₀, every rational position of every exceptional fibre) has cardinality at most max(|S|, |J₀|, ℵ₀).
- excerpt: aec.tex 4740 "Freeze the entire initial order J₀, every rational position of every exceptional fiber, and all positions of T. The resulting ordered set F has cardinality at most ζ, since every fiber is countable."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_exc_card`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_freeze_card {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L) :
    #(TiledTesting.frozenSet e S) ≤ max (max #S #J₀) aleph0 := by
  sorry

end
end AEC
