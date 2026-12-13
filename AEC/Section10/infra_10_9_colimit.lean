module

public import AEC.Section10.ResultsSupport
public import AEC.Section5.EligibleSubclassFamily

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: AEC/Section10/text.md:144
- step: The colimit of the coherent finite marked systems is a pointed model of size µ whose
  point set is that of its root, of size at most λ.
- excerpt: Take I of cardinality µ > λ, where µ is a sufficiently closed single-model pointed
  level. The ordinary directed colimit in the AEC exists ... Thus the colimit N has size exactly
  µ. Every element of N comes from one finite vertex. Preservation and reflection of P give
  P (N) $ = P (J_{0}), $ |P (N)| ≤ λ.
- note: the main construction of Theorem 10.9 (text.md 146–167). Given a bad pair at `λ`, it
  produces a sufficiently closed level `µ > λ` and a pointed model of size `µ` with at most `λ`
  points. The last paragraph of the proof (the tower, `infra_10_9_tower`, and pointed
  categoricity, `infra_10_9_compare`) turns this into the contradiction.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The colimit (Theorem 10.9, main construction).** There is `λ > λ₀` such that every proper
strong pointed pair of size `λ` with unchanged points yields, at some sufficiently closed level
`µ > λ`, a pointed model of size `µ` whose point set has at most `λ` elements. -/
theorem infra_10_9_colimit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ μ : Cardinal.{u}, lam < μ ∧ LamClosedLevel K μ ∧
          ∃ N : PointedModel K D, Model.card N.M = μ ∧
            #{x | InPointSet D N.M N.copy x} ≤ lam := by
  /- Proof notes for a later attempt (text.md 146–167):
     * `λ` must be chosen before the pair: a common level for the finite marked constructions of
       every anchored descriptor of Lemma 10.8 (a set of descriptors, `lemma_10_8`), above the
       single-model and pointed bounds and above `λ₀ + β`. Theorem 9.8 exports only a `Tail` of
       levels; intersecting set-many of them needs the levels as an `EligibleSubclass`
       (restate 9.8 to output it; `infra_9_8_above.lean` builds one internally).
     * From the pair, pick `a ∈ B \ A`, take `r = tp(a/A)`, anchor it by Lemma 10.8 (names `c`),
       and work in the named pointed scheme (`namedWorkingScheme`, as in `infra_10_6_scheme`).
       Section 9 is stated over `B.scheme` of a `SingleModelData`; it must be threaded through a
       named root `W` (the root names become the zero cube's `markData`; `infra_9_6_zero` needs
       only same-level joint embedding).
     * One-step all-dominated increments add no P-points: pointed categoricity carries the base
       onto `A`; the witness `A < B` gives an extension realizing `r` with unchanged P; primeness
       embeds the increment into it; strong maps preserve and reflect P
       (`infra_10_10_points_iff`).
     * Induction over `C_n` uses the retained-axis projections of Theorem 9.3 (each `P_s` of a
       cube object is again a cube object), not yet formalized (`PALOMAR_PREFLIGHT.md`, Section 9).
     * Coherent systems `e_{n,s}` come from Theorem 9.8 by induction on `n` and `|s|`; the
       directed system over finite subsets of `I`, `|I| = µ`, has distinct marks; its colimit
       (`directLimit_in_class`) has size `µ` and the root's points.
  -/
  sorry

end
end AEC
