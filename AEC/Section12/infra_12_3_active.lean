module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.StepOfShape
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4682
- step: top label active: split off the last axis k, read both systems as steps of shape Q in G_L on a, and refute a failing comparison by the binary tree of branch worlds and the orbit bound of Lemma 6.1.
- excerpt: aec.tex 4680 "We may assume the top label is active."; 4682 "Write the axis set as a ∪ \{k\}, with k last and \textbar a\textbar{} = n - 1. Splitting off k writes the two systems as $X^{-} \longrightarrow Y^{-}, X^{+} \longrightarrow Y^{+}$ in the scheme $ G_{L}$ on a."; "If joint comparison fails, choose bounded lists f from $ X^{-}$ and $ d^{-}$ from the proper vertices of $ Y^{-}$ witnessing failure"; "We construct a binary tree of branch worlds $ C_{η}$ in $ G_{L},$ for η ∈ ≤ϵ2, and a single increasing reference chain $ (R_{i}: i ≤$ ϵ)"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): active-top case of `infra_12_3_above` (aec.tex 4682–4760). Open; next split (once Section 12's step-of-shape-Q systems in G_L, branch worlds and the reference chain are definitions): splitting off the last axis, the failing lists (13), the tree of branch worlds with boundary maps (14), the successor and limit stages, and the orbit-count contradiction.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared diagram is infinite (`hσinf : aleph0 ≤ σ`); aec.tex 1745 (Proposition 4.2) "t(σ) > ℓ + σ a categoricity cardinal for every infinite σ" (bounded diagrams are defined for infinite bounds only) and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_active (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (hσinf : aleph0 ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
  /- Proof notes for a later attempt:
     * Re-assessed (Dec 11): a massive project. The splitting-tree argument needs a formal notion
       of an occurrence-tagged splitting tree over several faces, coherent lifts of the
       prescribed boundary maps on overlapping subfaces (the hypothesis `ExactBoundaryLiftingAt`
       only lifts one boundary at a time), and the orbit-bound contradiction at the level; none
       of this is in the repo (Section 12 modules contain only placeholders). It is also one of
       the three lemmas (12.3, 12.5, 12.6) whose global assembly depends on Theorem 12.2, so it
       is best proved together with `infra_12_2_step` as a mutual induction package.
     * The lower-dimensional `ExactBoundaryLiftingAt` hypotheses extend one
       prescribed boundary at a time; they do not directly identify the joint
       diagram of occurrences on incomparable faces.
     * A differing diagram needs a bounded splitting-tree witness. At each
       split, lift the prescribed maps on proper subfaces coherently, retain
       the occurrence tags, and pass the distinguishing query to the top
       models. The resulting number of distinct branches must contradict the
       working-scheme orbit bound at a sufficiently closed level.
     * The direct induction on faces does not close by applying
       `ExactBoundaryLiftingAt` independently: those extensions need not agree
       on overlapping subfaces, so the resulting top-model comparisons need
       not preserve the joint diagram of `occ`.
     * The generic overlap counterexample does not refute this strengthened
       statement: its hypotheses do not supply the lower-dimensional exact
       boundary lifts.
  -/
  sorry

end
end AEC
