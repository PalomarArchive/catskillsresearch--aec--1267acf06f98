module

public import AEC.Section9.CubeChainKinds
public import AEC.Section10.PointSet
public import AEC.Section10.PointedModel
public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: AEC/Section10/text.md:132
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  We work in the pointed scheme also naming this list, with its fixed joint diagram. Write
  $ C_{n} $ for its n-fold marked iteration with the root prescription r, as in Theorem 9.3. Every
  one-step all-dominated increment of this scheme has no new P-points.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. We work in the
  pointed scheme also naming this list, with its fixed joint diagram. Write $ C_{n} $ for its
  n-fold marked iteration with the root prescription r, as in Theorem 9.3. Every one-step
  all-dominated increment of this scheme has no new P-points. Indeed, pointed categoricity carries
  its base, including the named list c, onto A. Transporting the witness $ A <_{K} B $ back gives
  an extension with a realization of the required r and unchanged P. Primeness embeds the
  all-dominated increment into that extension over its base and mark. Since strong maps preserve
  and reflect P and fix the base, the increment has exactly the base points.
- note: the named chain `C_0, C_1, …` at the uniform level `λ` (`NamedChainAt`): Theorem 9.8 at `λ`
  for every `C_n`, the names (the copy of `M₀`) as root marks of `C_0`, the nonalgebraic component
  of the prescription, and the one-step claim. `infra_10_9_cube_level_of_chain` reads the
  `CubeLevel` off it.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The named marked constructions at one level `λ` (Theorem 10.9, text.md 132–148).**

* `W`, `r`, `ch`: the pointed scheme also naming the list `c` of Lemma 10.8, its root prescription
  `r`, and the marked iterations `C_0 → C_1 → …` of Theorem 9.3 (`CubeChain`). `λ` is a level of
  every `C_n` (`mem`).
* `exact`: Theorem 9.8 for every `C_n` at `λ`, the common level chosen before the pair.
* `nameLabel`, `copy`: the names. The distinguished copy of `M₀` is part of the named data, so its
  entries are root marks of `C_0` (`copy_mark`), with the pointed copy invariant.
* `axisIdx`, `fresh`: the component of the prescription that realizes the nonalgebraic type. In a
  one-step increment it lies outside the base ("the old mark is the nonalgebraic mark of that layer
  and is outside its root").
* `one_step`: "Every one-step all-dominated increment of this scheme has no new P-points." -/
structure NamedChainAt (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (lam : Cardinal.{u}) where
  W : WorkingScheme K oneVertexShape
  r : StationaryPrescription K _ W
  ch : CubeChain W r
  mem : ∀ n, lam ∈ (ch.C n).W.eligible
  exact : ∀ (n : ℕ) (J Kf : (ch.C n).W.Object lam (mem n))
    (h : BoundaryMap K ((ch.C n).faces _ J) ((ch.C n).faces _ Kf)),
    IsBoundaryIso h → h.PreservesMarks (ch.C n) →
    ∃ e : SystemArrow K (cubeShape.{u} n) ((ch.C n).W.asSystem _ J) ((ch.C n).W.asSystem _ Kf),
      (ch.C n).W.IsStructIso (X := J) (Y := Kf) e ∧
      ∀ (s : Set (Fin n)) (hs : IsProper s) (x : (((ch.C n).faces _ J).obj s).carrier),
        e.onVertex ⟨s⟩ x = h.onFace hs x
  nameLabel : D.M0.carrier → (ch.C 0).markData.Label
  copy : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible} (X : (ch.C 0).W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier (((ch.C 0).W.asSystem hμ X).obj ⟨∅⟩).carrier
  copy_strong : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ), K.Strong (copy X)
  copy_delta : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ), D.Delta (((ch.C 0).W.asSystem hμ X).obj ⟨∅⟩) (copy X)
  copy_mark : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ) (a : D.M0.carrier),
    ∃ i, (ch.C 0).markData.lab X i = nameLabel a ∧ (ch.C 0).markData.dat X i = ⟨⟨∅⟩, copy X a⟩
  axisIdx : Fin (ch.p 0).n
  fresh : ∀ (X : (ch.C 0).W.Object lam (mem 0)) (i : ((ch.p 0).assign (mem 0) X).idx),
    (ch.p 0).arity (mem 0) X i = axisIdx →
    ((ch.p 0).assign (mem 0) X).val i ∉ Set.range ((ch.p 0).assign (mem 0) X).incl.mapOcc
  one_step : ∀ (M : MarkedPair K _ (ch.C 0).W (ch.p 0)), M.μ = lam →
    ∀ y : (((ch.C 0).W.asSystem M.hμ M.Y).obj ⟨∅⟩).carrier,
      InPointSet D (((ch.C 0).W.asSystem M.hμ M.Y).obj ⟨∅⟩) (copy M.Y) y →
      ∃ z, M.incl.onVertex ⟨∅⟩ z = y

/-- **The named marked constructions at a uniform level (Theorem 10.9).** There is `λ > λ₀`,
chosen uniformly before any pair, such that every proper strong pointed pair of size `λ` with
unchanged points yields the named marked constructions `C_n` at `λ`. -/
theorem infra_10_9_named_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        Nonempty (NamedChainAt K D lam) := by
  /- Proof notes for a later attempt (text.md 132–148).
     * `λ` must be chosen before the pair: a common level for the finite marked constructions of
       every anchored descriptor of Lemma 10.8 (`infra_10_8_prescription`), above the single-model
       and pointed bounds and above `λ₀ + β`. Theorem 9.8 (`theorem_9_8`) exports its levels as an
       `EligibleSubclass` of the cube's levels, and `EligibleSubclass.iInter` intersects set-many of
       them. The descriptors can be indexed by a name set `S ⊆ β.out` and a tuple of a fixed object
       `X0` at one categorical level `κ_β` ("the named diagram itself can be witnessed at one fixed
       eligible level large enough for arity β").
     * From the pair, pick `a ∈ B \ A`, take `r = tp(a/A)`, anchor it by Lemma 10.8 (names `c`),
       and work in the named pointed scheme (`namedWorkingScheme`, as in `infra_10_6_scheme`).
       Section 9 (Lemma 9.5 – Theorem 9.8 and the successor step `infra_9_3_succ_step`) is stated
       over any one-vertex root `W`; the zero cube of a named root (names and the copy of `M₀` as
       its `markData`) is still to be built (`infra_9_3_zero.lean` builds it for `B.scheme`).
       `CubeChain.ofZero` then gives the whole chain with its increments while keeping `C 0`
       definitionally equal to the chosen zero stage.
     * `fresh`: the prescription is the singleton `r`; its entry is new (`AddsNewEntry`, by
       Lemma 10.1 nonalgebraicity), and the zero-cube projection keeps it new (`CubeScheme.root_fresh`
       in `IncrementStrictness.lean`; its underlying `FreshAt` predicate is now public).
     * `one_step`: pointed categoricity at `λ` carries the base `M.X`, with the names, onto `A`;
       transporting `A < B` gives an extension realizing `r` with unchanged `P`; primeness embeds
       the all-dominated increment `M.Y` into it over the base and mark; strong maps preserve and
       reflect `P` (`infra_10_10_points_iff`, `infra_10_10_inPoint_down`). -/
  sorry

end
end AEC
