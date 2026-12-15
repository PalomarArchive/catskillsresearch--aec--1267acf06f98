module

public import AEC.Section12.TiledTesting
public import AEC.Section12.infra_12_5_frozen_iff
public import AEC.Section12.infra_12_5_exc_cut

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4742
- step: for each strict cut u of F and colour, the nonfrozen old positions in u of that colour form (horizontal positions of nonexceptional fibres of the tile in u, a well-ordered set of ordinal length α_{i,u}) × ℚ.
- excerpt: aec.tex 4742 "For each tile label i and strict cut u of F, record the ordinal length α_{i,u} of the horizontal positions of nonexceptional fibers of tile i lying in that cut. These positions form an interval of the well-order H_i."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_frozen_iff`, `infra_12_5_exc_cut`; the interval property is not needed, only well-ordering.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_slot {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] [∀ i, WellFoundedLT (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
    {T : Type u} [LinearOrder T] (ιT : T ↪o L) (hT : Set.range ιT = TiledTesting.frozenSet e S)
    (c : LowerSet T) (col : Fin (m + 1)) :
    ∃ o : Ordinal.{u}, Nonempty ({x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧
      OrderAmalgam.cut ιT (e x) = c ∧ TiledTesting.tileCol x = col} ≃o (o.ToType ×ₗ ULift.{u} ℚ)) := by
  sorry

end
end AEC
