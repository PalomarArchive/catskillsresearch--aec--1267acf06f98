module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.StepOfShape
public import AEC.Section10.ResultsSupport
public import AEC.Section11.infra_11_9_sc_root_iso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4768
- step: Suppose the top is active and exact lifting is available on fewer axes: boundary union, tiled presentations, alternating forth and back matches, union.
- excerpt: aec.tex 4768 "Suppose the top is active and exact lifting is available on fewer axes. Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional layout bounds. The compatible face maps have a bijective union h: $ B^{-} → B^{+}$ preserving all bounded joint K-diagrams in the tops."; 4786 "Since cf(µ) \(= \aleph_0,\) choose countable bounded exhaustions of both tops and alternate these two steps so that both are covered."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): active-top case of `infra_12_2_step_succ`. Next split (once Section 12's occurrence-tagged diagrams, tiled presentations and Lemmas 12.5/12.6 specialized to `ih` exist as definitions): boundary union (4768), tiled presentations with a top-only tile (4770), forward step (4778–4784), backward step by symmetry (4784), union of the alternating chain (4786).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_succ_active (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ)
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D (n + 1) L μ := by
  /- Proof notes for a later attempt:
     * Re-assessed (Dec 11): a massive project. It is the induction step for Theorem 12.2 and
       needs the occurrence-tagged boundary comparison (Lemma 12.3, `infra_12_3_above`) and
       testing on tiled orders (`infra_12_5_raw`), both open and massive, specialized to the
       induction hypothesis `ih`. Nothing in Section 12 beyond placeholders is available; treat
       12.2, 12.3, 12.5, 12.6 as one development.
     * The boundary-diagram and inside-target extension arguments are separate
       substeps; the former needs occurrence-tagged lists from multiple faces.
     * Restated (Dec 11) to the paper's form: the good levels are an unbounded
       class closed under strictly increasing countable suprema
       (`EligibleSubclass Set.univ T`), not a tail `∃ θ, ∀ μ ≥ θ`; the hypotheses
       `D.LamClosed` and `ls K ≤ D.lam0` (levels above Corollary 10.10) were added.
       `infra_14_3_base` intersects these closed classes over all shapes
       (`exists_mem_iInter_eligible`). The proof must also refine to levels
       uniform for the one-dimensional scheme and tiling bounds.
     * `ExactBoundaryLiftingAt` requires more than a top equivalence: it must
       preserve the pointed copies, the prescribed boundary maps, and every
       inclusion square. Compatibility of repeated boundary occurrences is
       part of the diagram argument, not an automatic consequence of facewise
       extensions.
     * Do not use the global Lemmas 12.3, 12.5, and 12.6 as hard prerequisites
       here. Their assembly depends transitively on Theorem 12.2, so those
       edges make a cycle. The induction step needs versions specialized to
       this `ih` (or a mutually proved package), not the global conclusions.
     * Any step-local testing/realization statements must expose the fewer-axis
       lifting hypothesis explicitly so the induction closes without circular
       reliance on the theorem being proved.
     * The current supporting module contains only placeholder `True` lemmas
       for the setup, construction, estimate, coherence, and closure steps;
       none supplies the occurrence-tagged comparison or target realization.
  -/
  sorry

end
end AEC
