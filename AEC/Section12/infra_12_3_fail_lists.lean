module

public import AEC.Section12.UpperTree
public import AEC.Section12.SplitLastAxis
public import AEC.Section12.JointDiagram

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4690
- step: (b5) the failing lists (13): a failure of joint comparison is read as a bounded list f of the top of X⁻ (all lower-face occurrences) followed by an upper test d⁻ in the proper upper vertices, with d⁺ = h(d⁻), whose comparisons in the tops of Y⁻ and Y⁺ differ at an infinite bound σ < µ.
- excerpt: aec.tex 4690 "If joint comparison fails, choose bounded lists f from X⁻ and d⁻ from the proper vertices of Y⁻ witnessing failure, and put d⁺ = h(d⁻). All occurrences from the lower layer may be included in f; all the remaining occurrences lie in these upper proper vertices. The comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ."; 4694 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_fail_lists (K : AbstractElementaryClass.{u}) (SD : StableDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
    (X Y : GeometricSystem K (m + 1) (extendFamily m L Q)) (h : PrescribedBoundaryIso K X Y)
    {μ : Cardinal.{u}} (hXc : Model.card (X.vertex Finset.univ) = μ)
    (hYc : Model.card (Y.vertex Finset.univ) = μ) (hls : SD.t (ls K) ≤ μ)
    {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
      (X.vertex s.1).carrier) (hfail : ¬ h.JointDiagramAt SD occ) :
    ∃ (αf β : Type u) (f : αf → ((X.lowerLayer hL).vertex Finset.univ).carrier)
      (tf : β → {s : Finset (Fin m) // s ≠ Finset.univ})
      (d : ∀ j, ((X.upperLayer hL hQ).vertex (tf j).1).carrier) (σ : Cardinal.{u}),
      aleph0 ≤ σ ∧ σ < μ ∧ #αf ≤ σ ∧ #β ≤ σ ∧
      TopListsDiffer SD (X.upperLayer hL hQ) (Y.upperLayer hL hQ)
        (topTestList _ (fun a => X.layerMap hL hQ Finset.univ (f a)) tf d)
        (topTestList _ (fun a => Y.layerMap hL hQ Finset.univ (h.splitLower hL Finset.univ (f a))) tf
          (fun j => (h.splitUpper hL hQ).onFace _ (tf j).2 (d j))) := by
  sorry

end
end AEC
