module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4742
- step: a nonexceptional old fibre lies wholly in one strict cut of F: every position of F lies below all or above all of its positions.
- excerpt: aec.tex 4742 "Every nonexceptional old fiber lies wholly in one strict cut of F: it contains no point of F, no candidate support splits it, and distinct exceptional fibers are convex and disjoint from it."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_exc_cut {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
    (p : Σ i, H i) (hp : ¬ TiledTesting.Exc e S p) (q q' : ℚ) (y : L)
    (hy : y ∈ TiledTesting.frozenSet e S) :
    y < e (TiledTesting.fib p.1 p.2 q) ↔ y < e (TiledTesting.fib p.1 p.2 q') := by
  sorry

end
end AEC
