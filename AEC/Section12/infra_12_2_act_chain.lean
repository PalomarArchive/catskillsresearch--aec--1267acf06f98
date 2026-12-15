module

public import AEC.Section12.BoundaryMatch

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4786
- step: (g) the alternating chain: at a level of countable cofinality, countable bounded exhaustions of both tops and alternating forward and backward steps give one matched family covering both tops, every finite part of which satisfies (15).
- excerpt: aec.tex 4786 "Since cf(µ) = ℵ0, choose countable bounded exhaustions of both tops and alternate these two steps so that both are covered."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION (refined Dec 15: the level hypotheses ls K + ℵ₀ < µ and t(κ) < µ for κ < µ were added, "sufficiently closed", so that diagrams of bounded stages and their finite parts are computed in the tops): piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_chain {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (hcof : Ordinal.cof μ.ord = ℵ₀) (hls : ls K + aleph0 < μ)
    (hclosed : ∀ κ < μ, SD.t κ < μ)
    (hX : #(X.vertex Finset.univ).carrier = μ) (hY : #(Y.vertex Finset.univ).carrier = μ)
    (h0 : BoundaryMatch SD h μ (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim)
    (hfwd : ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∃ w : β → (Y.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w))
    (hbwd : ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ w : β → (Y.vertex Finset.univ).carrier, #β < μ →
        ∃ v : β → (X.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w)) :
    ∃ (ι : Type u) (a : ι → (X.vertex Finset.univ).carrier)
      (b : ι → (Y.vertex Finset.univ).carrier),
      Function.Surjective a ∧ Function.Surjective b ∧
        ∀ F : Set ι, F.Finite → BoundaryMatch SD h μ (fun i : F => a i) (fun i : F => b i) := by
  sorry

end
end AEC
