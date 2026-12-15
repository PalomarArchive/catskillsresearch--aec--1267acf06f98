module

public import AEC.Section12.BoundaryMatch
public import AEC.Section10.ResultsSupport
public import AEC.Section11.infra_11_9_sc_root_iso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4778
- step: (e) forward step: a bounded match satisfying (15) extends to any requested bounded tuple of the source top, by a tuple of the actual target top (tiled presentations with a top-only tile, Lemma 6.4's padded clause at the Lemma 12.5 bound, realization by Lemma 12.6 in an unoccupied convex substrip).
- excerpt: aec.tex 4778 "For a forward step, enlarge a⁻ to a requested bounded tuple v⁻ in the source top. Prescribe its joint comparisons with B⁺ by transport along h, and prescribe the actual values a⁺ for the old coordinates."; 4784 "Apply Lemma 12.6 to this substrip. It realizes the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple. This completes the forward step."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own. To be split further (tiled presentations 4770, local possibility 4778–4780, placement 4782, realization 4784).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_forward (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
          ∃ w : β → (Y.vertex Finset.univ).carrier,
            BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  sorry

end
end AEC
