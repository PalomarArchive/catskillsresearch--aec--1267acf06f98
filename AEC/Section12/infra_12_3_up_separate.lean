module

public import AEC.Section12.UpperTree
public import AEC.Section11.GLSchemeBase
public import AEC.Section11.infra_11_10_orbit_bound

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4720
- step: (g) separation: with A the reference images of the splitting tests (at most χ), the 2^ϵ lists j_η(f_η), read in an object of G_L presenting R_ϵ, lie in pairwise different orbits over A.
- excerpt: aec.tex 4718 "Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η (f_η) lie in different orbits over A."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). INTERPRETATION: "different orbits over A" is the negated working-scheme diagram equality of Lemma 6.1 (`W.DiagramEq` over the parameters A), as in Claim 11.10 (`OrbitFamily`); the leaves are the functions `Set.Iio ϵ → Bool` with ϵ = `sc.ε.ord`.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_separate (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (W : WorkingScheme K (glShape m)) (hpack : IsWorkingPackage W) (Gb : GLSchemeBase W D m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (hμ : μ ∈ W.eligible) (sc : TreeScale μ) {α β : Type u}, #α ≤ sc.σ → #β ≤ sc.σ →
        ∀ {X : GeometricSystem K m L} {f : α → (X.vertex Finset.univ).carrier}
          (Tr : BranchTree K D L Q μ sc.ε.ord β X f), Tr.Splits SD → (∀ η, Tr.LeafIsoAt η) →
          ∃ F : OrbitFamily W hμ sc α, #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
            ∀ b1 b2, b1 ≠ b2 →
              ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
                (Sum.elim (F.image b2) F.param) := by
  sorry

end
end AEC
