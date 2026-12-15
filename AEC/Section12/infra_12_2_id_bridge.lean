module

public import AEC.Section12.TopOnlyTile
public import AEC.Section12.ResultsSupport

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (i2) the top order of a rationally tiled datum is Lemma 12.5's order J₀ + Σ_{i<m} (H_i × ℚ) (tiles and buffers are the m tile labels), and the vertex orders of the proper faces are exactly its designated parts J_A for a finite family 𝒜.
- excerpt: aec.tex 4770 "Choose each tile and buffer as H_i × Q, where H_i is a well-order of cardinality µ. ... Every proper face is generated on the fixed point positions, all buffers, and its designated tiles, so its chosen representations omit the top-only tile. The finite family of these designated parts is exactly a parameter layout covered by Lemma 12.5."; 4726 "For well-orders H_i, put J = J_0 + Σ_{i<m} (H_i × Q), with lexicographic order on each product. For A ∈ A, let J_A consist of J_0 and the tiles whose labels belong to A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_id_bridge {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
    {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders J₀ σ') (μ : Cardinal.{u})
    (hd : d.IsRationallyTiledAt μ) :
    ∃ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (H : Fin m → Type u) (_ : ∀ i, LinearOrder (H i))
      (_ : ∀ i, WellFoundedLT (H i)) (φ : d.Vertex Finset.univ ≃o TiledOrder J₀ H),
      (∀ s : Finset (Fin n), s ≠ Finset.univ → ∃ A ∈ 𝒜,
        ∀ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) ∈ TiledOrder.part A) ∧
      (∀ A ∈ 𝒜, ∃ s : Finset (Fin n), s ≠ Finset.univ ∧
        ∀ x ∈ TiledOrder.part A, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = x) := by
  sorry

end
end AEC
