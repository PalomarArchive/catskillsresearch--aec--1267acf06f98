module

public import AEC.Section12.infra_12_2_fw_present_transport
public import AEC.Section11.Proposition116
public import AEC.Section11.Results
public import AEC.Section11.infra_11_9_sc_root_iso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4770
- step: (f2) presentation: at a sufficiently closed level every pointed system uniform at µ has a tiled presentation over every tiled datum at µ of one fixed pointed template (Proposition 11.6 and Theorem 11.9(1)), and the template's initial order is below µ.
- excerpt: aec.tex 4770 "Use Proposition 11.6 and geometric categoricity to present the two systems by tiled presentations."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_present (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ Tm : PointedOrderTemplate D, ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, #Tm.J₀ < μ ∧
        ∀ (σ : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ), d.IsAt μ →
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ →
          Nonempty (TiledPresentation Tm d PY) := by
  sorry

end
end AEC
