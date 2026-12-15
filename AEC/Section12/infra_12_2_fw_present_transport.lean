module

public import AEC.Section11.TiledPresentation
public import AEC.Section11.PointedSystem

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4770
- step: (f2a) a tiled presentation transports along a pointed system isomorphism (bijective on every vertex) to the target system.
- excerpt: aec.tex 4770 "Use Proposition 11.6 and geometric categoricity to present the two systems by tiled presentations."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_present_transport {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ) {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (f : PointedSystemMap PX PY) (hf : ∀ t, Function.Bijective (f.onVertex t))
    (pX : TiledPresentation Tm d PX) : Nonempty (TiledPresentation Tm d PY) := by
  sorry

end
end AEC
