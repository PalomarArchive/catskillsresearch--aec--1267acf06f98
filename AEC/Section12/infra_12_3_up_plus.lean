module

public import AEC.Section12.UpperTree
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4714
- step: (d) plus-child boundary extension: processing s ⊊ a by increasing cardinality, the induction hypothesis on the restriction to s ∪ {k} of the plus step and of the reference step lifts the boundary prescription onto the upper vertex; composing with the identification gives the minus boundary map; both extend b_η and the two test copies have equal reference images.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. ... The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex. ... Compose it with the given minus-to-plus boundary identification to obtain the minus boundary map. Both extend b_η, and the two copies of the test have equal reference images."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note).
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ {α β : Type u} {C : GeometricSystem K m L} {PC : C.IsPointed D}
        {f : α → (C.vertex Finset.univ).carrier} (ch : BranchChildren D SD Q μ β PC f),
        PlusBoundaryExt ch := by
  sorry

end
end AEC
