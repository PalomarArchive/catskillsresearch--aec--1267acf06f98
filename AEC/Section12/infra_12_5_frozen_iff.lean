module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4740
- step: an old position lies in F exactly when it lies in J₀ or in an exceptional fibre (a fibre containing a position of S is exceptional).
- excerpt: aec.tex 4738 "Call an old fiber exceptional if it contains a position of T"; 4740 "Freeze the entire initial order J₀, every rational position of every exceptional fiber, and all positions of T."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_frozen_iff {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
    (x : TiledOrder J₀ H) : e x ∈ TiledTesting.frozenSet e S ↔ TiledTesting.InFrozen e S x := by
  sorry

end
end AEC
