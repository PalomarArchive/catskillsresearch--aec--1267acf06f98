module

public import AEC.Section10.infra_10_9_cube_level
public import AEC.Section5.EligibleSubclassFamily
public import AEC.Section9.CubeChain

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: AEC/Section10/text.md:132
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  It follows by induction that the P-points in the top of every $ C_{n} $ object are precisely
  those in its root.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. ... Every one-step
  all-dominated increment of this scheme has no new P-points. ... It follows by induction that the
  P-points in the top of every $ C_{n} $ object are precisely those in its root.
- note: the cube part of the proof of Theorem 10.9 (text.md 132–150): the uniform choice of `λ` and
  the marked constructions `C_n` at `λ`, packaged as a `CubeLevel`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The marked constructions at a uniform level (Theorem 10.9).** There is `λ > λ₀`, chosen
uniformly before any pair, such that every proper strong pointed pair of size `λ` with unchanged
points yields the marked constructions `C_n` at `λ` (`CubeLevel`). -/
theorem infra_10_9_cube_level_exists (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        Nonempty (CubeLevel K D lam) := by
  /- Proof notes for a later attempt (text.md 132–150). The construction of the coherent systems
     from a `CubeLevel` is proved (`infra_10_9_faces`); what remains is the cube side.
     * `λ` must be chosen before the pair: a common level for the finite marked constructions of
       every anchored descriptor of Lemma 10.8, above the single-model and pointed bounds and above
       `λ₀ + β`. Theorem 9.8 exports its levels as an `EligibleSubclass` of the cube's levels, and
       `EligibleSubclass.iInter` intersects set-many of them. The descriptors can be indexed by a
       name set `S ⊆ β.out` and a tuple of a fixed object `X0` at one categorical level `κ_β`
       ("the named diagram itself can be witnessed at one fixed eligible level large enough for
       arity β").
     * From the pair, pick `a ∈ B \ A`, take `r = tp(a/A)`, anchor it by Lemma 10.8 (names `c`),
       and work in the named pointed scheme (`namedWorkingScheme`, as in `infra_10_6_scheme`).
       Section 9 (Lemma 9.5 – Theorem 9.8 and the successor step `infra_9_3_succ_step`) is stated
       over any one-vertex root `W`; the zero cube of a named root (names as its `markData`) is still
       to be built (`infra_9_3_zero.lean` builds it for `B.scheme`). `CubeChain.exists_of_zero`
       then gives the whole chain `C_0 → C_1 → …` with its increments.
     * `CubeLevel` fields and their sources:
       - `Obj n`, `faces`, `card_top`: the `C_n` objects at `λ` (`CubeScheme.faces`,
         `WorkingScheme.vertex_card`).
       - marks (`idx`, `occ`, `kind`, `mark_ext`): the `markData` labels of `CubeScheme`; the kind of
         a mark is its root name or its axis component (`IsMarked.label_injective`).
       - `extend`: Theorem 9.8 (`theorem_9_8`) at `λ`; its `SystemArrow` with `IsStructIso`
         (doubled-permitted and bijective) gives the `FaceIso` and the mark transfer, and the kind
         conditions give `BoundaryMap.PreservesMarks`. At `m = 0` the boundary is empty and this is
         pointed categoricity ("At dimension zero it is simply pointed categoricity").
       - `restrict`: the retained-axis projections of Theorem 9.3 (each `P_s` of a cube object is
         again a cube object with the marks located in that face), not yet formalized
         (`PALOMAR_PREFLIGHT.md`, Section 9).
       - `rootCopy`, `rootCopy_mark`: the names `c` and the copy of `M₀` are root marks.
       - `points`: one-step all-dominated increments add no P-points. Pointed categoricity carries
         the base onto `A`; the witness `A < B` gives an extension realizing `r` with unchanged P;
         primeness embeds the increment into it; strong maps preserve and reflect P
         (`infra_10_10_points_iff`). Induction over `C_n` uses the retained-axis projections.
       - `axisKind`, `axis_mark`, `axis_distinct`: the new mark of `J_2` lies in the root of its
         upper one-axis layer, whereas the old mark is the nonalgebraic mark of that layer and is
         outside its root.
  -/
  sorry

end
end AEC
