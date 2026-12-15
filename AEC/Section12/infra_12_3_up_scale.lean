module

public import AEC.Section12.UpperTree
public import AEC.Section11.Results
public import AEC.Section11.GLSchemeBase
public import AEC.Section11.infra_11_10_orbit_bound

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4692
- step: (a) levels and scale: the working scheme G_L on a (categoricity by Theorem 11.9, working package by Proposition 11.7) with its presentation, at strong-limit levels; for every infinite σ < µ a scale χ < µ with χ^σ = χ above the template labels, and ϵ least with 2^ϵ > χ, 2^ϵ < µ.
- excerpt: aec.tex 4692 "Its categoricity is supplied by Theorem 11.9; after refining the levels, Proposition 11.7 supplies its working package."; 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists. Enlarge a cardinal χ < µ so that χ^σ = χ, it bounds the relevant labels and parameter-orbit constants, so that Lemma 6.1 gives at most χ orbits of σ-lists over χ parameters. Choose µ closed far enough that all the following tree costs are below it. Let ϵ be the least infinite cardinal with 2^ϵ > χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). INTERPRETATION: the scale is `TreeScale` of Claim 11.10 (same choice, aec.tex 4490); "closed far enough" is a strong limit in an eligible subclass of the scheme's levels.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_scale (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L : Set (Finset (Fin m))} (hL : Admissible m L) :
    ∃ (W : WorkingScheme K (glShape m)) (_ : IsWorkingPackage W) (Gb : GLSchemeBase W D m L)
      (Pd : TermPresentationData W) (T : Set Cardinal.{u}),
      EligibleSubclass Set.univ T ∧ T ⊆ W.eligible ∧ ∀ μ ∈ T, μ.IsStrongLimit ∧
        ∀ σ : Cardinal.{u}, ℵ₀ ≤ σ → σ < μ →
          ∃ sc : TreeScale μ, sc.σ = σ ∧ #(Σ v, Pd.fs.Lab v) + σ < sc.χ := by
  sorry

end
end AEC
