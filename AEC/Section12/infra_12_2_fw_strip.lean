module

public import AEC.Section12.TopOnlyTile

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4784
- step: (f3) unoccupied strip: in the top-only tile (order type µ·µ times ℚ) some convex substrip of cardinality µ avoids any given set of fewer than µ positions.
- excerpt: aec.tex 4770 "its µ consecutive intervals of order type µ give pairwise disjoint convex substrips of cardinality µ"; 4784 "All boundary supports avoid the top-only tile, and the old matched tuple has boundedly many supporting positions. Some convex substrip of cardinality µ in that tile avoids those positions as well."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

theorem infra_12_2_fw_strip {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
    {σ : ActiveLabel L ↪ ℕ} (d : TiledOrders J₀ σ) (htop : (Finset.univ : Finset (Fin n)) ∈ L)
    (μ : Cardinal.{u}) (hμ : aleph0 ≤ μ) (hd : d.HasTopOnlyTile htop μ)
    (P : Set (d.Vertex Finset.univ)) (hP : #P < μ) :
    ∃ V : Set (d.Vertex Finset.univ), V.OrdConnected ∧ #V = μ ∧ Disjoint V P ∧
      ∀ p ∈ V, d.tileOf p.1 = some (topSlot σ htop) := by
  sorry

end
end AEC
