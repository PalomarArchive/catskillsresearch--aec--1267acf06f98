module

public import AEC.Section11.infra_11_9_sc_defs
public import AEC.Section11.infra_11_7_remaining
public import AEC.Section11.infra_11_10_remaining
public import AEC.Section11.infra_11_12_remaining
public import AEC.Section11.infra_11_13_remaining

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: refine the levels: Proposition 11.7 gives G_L as a working package, Claim 11.10 its fresh types, Claims 11.12 and 11.13 their clauses, on levels of countable cofinality.
- excerpt: aec.tex 4424 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the proof is given in four claims."; 541 "Eligible working levels have countable cofinality and are strong limits closed under the displayed bounds."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). INTERPRETATION: the levels are cut to countable cofinality (aec.tex 541, used at 4492 "these exist because the eligible level µ has cofinality ω") and above ℵ₀ and λ₀. For n ≠ 0 Claim 11.10 uses the second assertion for zero axes (hamal0, aec.tex 4500).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_scheme (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (h1 : ∀ μ ∈ T, ClassifyExtend D n L μ)
    (hamal0 : n ≠ 0 → ∀ μ ∈ T, ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ) :
    ∃ (S : SystemShape.{u}) (W : WorkingScheme K S) (Gd : GLSchemeData W D n L)
      (T' : Set Cardinal.{u}), EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
        ChosenRankCost K S W Gd T' hT' ∧ ComplementsEmbed K S W Gd T' hT' ∧
        ∀ μ ∈ T', Ordinal.cof μ.ord = ℵ₀ ∧ ℵ₀ < μ ∧ D.lam0 ≤ μ := by
  sorry

end
end AEC
