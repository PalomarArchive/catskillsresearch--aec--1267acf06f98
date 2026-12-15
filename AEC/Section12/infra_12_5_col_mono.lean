module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4726
- step: the tile colour (0 on J₀, i + 1 on tile i) is monotone on J = J₀ + Σ_{i<m} (H_i × ℚ).
- excerpt: aec.tex 4726 "J = J₀ + Σ_{i<m} (H_i × Q), with lexicographic order on each product."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_col_mono {J₀ : Type u} [LinearOrder J₀] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] : Monotone (TiledTesting.tileCol (J₀ := J₀) (H := H)) := by
  sorry

end
end AEC
