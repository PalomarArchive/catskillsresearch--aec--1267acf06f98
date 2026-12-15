module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4738
- step: at most |S| old fibres are exceptional: each position of S hits or splits at most one old fibre.
- excerpt: aec.tex 4738 "Each position of T hits or splits at most one old fiber: two distinct fibers are disjoint convex suborders. Hence at most ζ fibers are exceptional."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_exc_card {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L) :
    #{p : Σ i, H i // TiledTesting.Exc e S p} ≤ #S := by
  sorry

end
end AEC
