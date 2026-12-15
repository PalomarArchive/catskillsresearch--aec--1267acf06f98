module

public import AEC.Section12.UpperTree
public import AEC.Section12.SplitLastAxis
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4690
- step: (b) failing lists (13): from a failure of joint comparison with an upper occurrence, the lower layer X⁻ (pointed, uniform), a bounded list f of its top, an upper test d⁻ in the proper upper vertices with d⁺ = h(d⁻), and the two children Y⁻, Y⁺ over X⁻ (the plus one through e) whose comparisons (13) differ.
- excerpt: aec.tex 4690 "If joint comparison fails, choose bounded lists f from X⁻ and d⁻ from the proper vertices of Y⁻ witnessing failure, and put d⁺ = h(d⁻). All occurrences from the lower layer may be included in f; all the remaining occurrences lie in these upper proper vertices. The comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ."; 4694 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The two children of X⁻ are the paper's minus and plus extensions X⁻ → Y⁻ and X⁻ →e X⁺ → Y⁺ (4710 "using e on the plus base"), with the identification h on the proper upper vertices (`splitUpper`).
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_failing (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) (htop : Finset.univ ∈ extendFamily m L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ → (∃ i, Fin.last m ∈ (occ i).1.1) → ¬ h.JointDiagramAt SD occ →
          ∃ (PXm : (X.lowerLayer hL).IsPointed D) (_ : (X.lowerLayer hL).UniformAt μ)
            (αf β : Type u) (f : αf → ((X.lowerLayer hL).vertex Finset.univ).carrier)
            (σ : Cardinal.{u}), ℵ₀ ≤ σ ∧ σ < μ ∧ #αf ≤ σ ∧ #β ≤ σ ∧
            Nonempty (BranchChildren D SD Q μ β PXm f) := by
  sorry

end
end AEC
