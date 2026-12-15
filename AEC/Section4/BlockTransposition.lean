module

public import AEC.Section4.NaturalDiagram
public import AEC.Section4.BinaryTreeOrder
public import AEC.Section4.OrbitsOverParameters
public import AEC.Section1.UnboundedCategoricity
public import AEC.Section5.TermTemplate
public import Mathlib.Order.Sum.Order

@[expose] public section

/-!
# Degenerate `DisjointBlockSwap` packaging (not English Lemma 4.6)

`DisjointBlockSwap` requires an order automorphism that swaps adjacent exclusive blocks.
That forces every block empty (`orderIso_swaps_blocks_empty` in `BlockInterchange.lean`).
The English Lemma 4.6 lives in `BlockInterchange.lean` (`BlockRegions` / `lemma_4_6`).

This module keeps the auto-along-padded-swap reading and the older `χ`/tree scaffolding
for reference only.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal Sum


/-- Pad `I` on the right so the presentation meets the diagram threshold. -/
noncomputable def blockSwapPad (I : Type u) [LinearOrder I] (θ : Cardinal.{u}) : Type u :=
  I ⊕ₗ Below θ

noncomputable instance blockSwapPad.linearOrder {I : Type u} [LinearOrder I] {θ : Cardinal.{u}} :
    LinearOrder (blockSwapPad I θ) :=
  inferInstanceAs (LinearOrder (I ⊕ₗ Below θ))


end
end AEC
