module

public import AEC.Section12.BoundaryMatch
public import AEC.Section10.ResultsSupport
public import AEC.Section11.infra_11_9_sc_root_iso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4786
- step: the top of a pointed system uniform at a sufficiently closed level µ has cardinality µ.
- excerpt: aec.tex 4258 "At an eligible uniform level µ, all vertices have size µ."; 4786 "Since cf(µ) = ℵ0, choose countable bounded exhaustions of both tops"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own. INTERPRETATION: `GeometricSystem.UniformAt` records the level and the piece ranks; the vertex size µ of 4258 is derived here at the refined levels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (X : GeometricSystem K (n + 1) L), X.IsPointed D → X.UniformAt μ →
        #(X.vertex Finset.univ).carrier = μ := by
  sorry

end
end AEC
