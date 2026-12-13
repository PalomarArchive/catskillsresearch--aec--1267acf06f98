module

public import AEC.Section10.infra_10_9_defs
public import AEC.Section5.EligibleSubclassFamily

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: AEC/Section10/text.md:132
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  We next construct coherent finite systems.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. ... Every one-step
  all-dominated increment of this scheme has no new P-points. ... It follows by induction that the
  P-points in the top of every $ C_{n} $ object are precisely those in its root. ... We next
  construct coherent finite systems. ... This constructs every $ e_{n,s} $ with the asserted
  commutation.
- note: the cube part of the proof of Theorem 10.9 (text.md 132–154), from the uniform choice of
  `λ` to the coherent finite systems, read at the top vertices (`PointedFaceSystem`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The coherent finite systems (Theorem 10.9).** There is `λ > λ₀`, chosen uniformly before any
pair, such that every proper strong pointed pair of size `λ` with unchanged points yields coherent
finite marked systems whose top vertices have size at most `λ`. -/
theorem infra_10_9_coherent (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ F : PointedFaceSystem K D, ∀ n, Model.card (F.obj n).M ≤ lam := by
  /- Proof notes for a later attempt (text.md 132–154):
     * `λ` must be chosen before the pair: a common level for the finite marked constructions of
       every anchored descriptor of Lemma 10.8, above the single-model and pointed bounds and above
       `λ₀ + β`. Theorem 9.8 exports its levels as an `EligibleSubclass` of the cube's levels, and
       `EligibleSubclass.iInter` intersects set-many of them. The descriptors can be indexed by a
       name set `S ⊆ β.out` and a tuple of a fixed object `X0` at one categorical level `κ_β`
       ("the named diagram itself can be witnessed at one fixed eligible level large enough for
       arity β").
     * From the pair, pick `a ∈ B \ A`, take `r = tp(a/A)`, anchor it by Lemma 10.8 (names `c`),
       and work in the named pointed scheme (`namedWorkingScheme`, as in `infra_10_6_scheme`).
       Section 9 (Lemma 9.5 – Theorem 9.8 and the successor step of 9.3) is stated over any
       one-vertex root `W`; the zero cube of a named root (names as its `markData`) is still to be
       built (`infra_9_3_zero.lean` builds it for `B.scheme`).
     * One-step all-dominated increments add no P-points: pointed categoricity carries the base
       onto `A`; the witness `A < B` gives an extension realizing `r` with unchanged P; primeness
       embeds the increment into it; strong maps preserve and reflect P
       (`infra_10_10_points_iff`).
     * Induction over `C_n` uses the retained-axis projections of Theorem 9.3 (each `P_s` of a
       cube object is again a cube object), not yet formalized (`PALOMAR_PREFLIGHT.md`, Section 9).
     * Coherent systems `e_{n,s}` come from Theorem 9.8 by induction on `n` and `|s|`; their top
       components with the face inclusions are the maps of `PointedFaceSystem`.
  -/
  sorry

end
end AEC
