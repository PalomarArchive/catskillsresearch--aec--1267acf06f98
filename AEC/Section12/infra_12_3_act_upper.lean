module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.JointDiagram
public import AEC.Section10.ResultsSupport
public import AEC.Section12.SplitLastAxis
public import AEC.Section12.BranchTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4682
- step: upper test present: split off the last axis k (X⁻ → Y⁻, X⁺ → Y⁺, steps of shape Q in G_L on a), take failing lists (13) f from X⁻ and d⁻ from the proper upper vertices, build the binary tree of branch worlds and the reference chain with boundary maps (14), lift at the leaves by the induction hypothesis, and contradict the orbit bound of Lemma 6.1.
- excerpt: aec.tex 4682 "Write the axis set as a ∪ \{k\}, with k last and \textbar a\textbar{} = n - 1. Splitting off k writes the two systems as $X^{-} \longrightarrow Y^{-}, X^{+} \longrightarrow Y^{+}$ in the scheme $ G_{L}$ on a."; 4690 "If joint comparison fails, choose bounded lists f from $ X^{-}$ and $ d^{-}$ from the proper vertices of $ Y^{-}$ witnessing failure"; 4698 "We construct a binary tree of branch worlds"; 4720 "Consequently the $ 2^{ϵ}$ lists $ j_{η} (f_{η}) $ lie in different orbits over A. This contradicts the bound χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): case of `infra_12_3_active` on one more axis with some occurrence face containing the last axis. Next split (machinery in SplitLastAxis.lean, BranchTree.lean; scale `TreeScale` and orbit bound `general_lemma_6_1_scheme` as in Claim 11.10): (a) levels and scale (4696: σ, χ^σ = χ, ϵ least with 2^ϵ > χ, 2^ϵ < µ); (b) failing lists (13) and the working-diagram difference (4690–4696); (c) successor stage: return isomorphism X⁻ ≃ C_η taking f to f_η and the two children with opposite comparisons (4706–4712); (d) plus-child boundary extension over s ⊊ a by the induction hypothesis on s ∪ {k} (4714); (e) limit stage by unions (4716, Lemma 11.5); (f) leaf isomorphisms j_η : C_η ≃ R_ϵ (4718); (g) separation of the 2^ϵ lists j_η(f_η) over A (4720); (h) the count contradiction.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_act_upper (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q)
    (htop : Finset.univ ∈ extendFamily m L Q) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ → (∃ i, Fin.last m ∈ (occ i).1.1) → h.JointDiagramAt SD occ := by
  sorry

end
end AEC
