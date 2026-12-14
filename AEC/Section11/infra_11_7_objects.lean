module

public import AEC.Section11.ResultsSupport
public import AEC.Section10.ResultsSupport
public import AEC.Section11.TiledOrbitBound
public import AEC.Section11.GLShape

/-!
- result: Proposition 11.7 (Conditional working package)
- source: AEC/Section11/text.md:114
- step: Proposition 11.6 supplies term presentations and mixed presentation arrows before categoricity.
- arrows: On an unbounded further class of sufficiently closed levels, it satisfies the full working package of Definition 5.2, with its actual system isomorphisms and its arrows from Definition 11.1. (The face `face X` is the scheme's own presentation of `X` as a pointed geometric system; permitted arrows are the pointed geometric arrows read through these faces.)
- excerpt: Proof. The structural conditions are Lemma 11.5. Proposition 11.6 supplies term presentations and mixed presentation arrows before categoricity. By the assumed categoricity, every object at an input level is isomorphic to its presentation.

**Proof notes (Dec 14):**
- Statement repaired (Stage A of the 11.7 repair plan): the scheme lives on the fixed shape
  `glShape n` of Definition 11.1, and a uniform pointed system is realized by an object up to
  isomorphism (aec.tex 4428 "isomorphic to its presentation"), not literally; the former literal
  clause asked a `Type u` of objects to equal a proper class of systems.
- The existing `infra_11_7_*` names in `ResultsSupport.lean` are `True` placeholders; they do not
  discharge the working-package clauses. The remaining proof still needs the Section 11
  construction, the reversal/orbit argument, and the English first route of Proposition 5.8 (the
  Lean proposition is only a residual). Do not close this hole with `sorry`, an axiom, or a
  degenerate package.
- Do not use Theorem 1.3 as a proved prerequisite: it is the downstream conclusion of
  Theorem 14.5, and its axiom check still contains `sorryAx`. Nor should the single-model
  Proposition 3.9 be applied independently to slots: the needed orbit names are system names.
- For alignment, put copies of `H(β)` in all tiles and buffers, unite the ordinal supports of
  all requested parameters, and close that one set by Lemma 3.7. Choose one profile ordinal
  `δ` and use the same `H(δ) ↪o H(β)` in every slot, fixing the initial order. Expand Lemma 3.8
  as in Proposition 3.9 so support coverage and occupancy preservation use the same witness
  `horderPush (segmentPosition eT)`; its public statement does not link the returned map to the
  returned support set. This pure-order extraction has been checked without `sorryAx`.
  Transport to small-universe copies, then use Proposition 11.6 for an actual system arrow.
- Checked Stage B work (all compiled in targeted builds): `infra_11_7_prescheme` constructs the
  structural pre-scheme on an eligible tail; `infra_11_7_orbit_bound` transports the uniform
  orbit bound from tiled presentations to arbitrary categorical systems; and
  `infra_11_7_aligned` constructs a small system containing the prescribed parameters and
  preserving every bounded chosen record. The latter is conditional on the cofinally recurring
  profile ordinals and Proposition 11.6 presentation/arrows.
- `infra_11_7_union_coded` now integrates Lemma 11.5's coherent partitions, geometric union,
  coded realization, cocone, and common-upper-bound factorization. It has both the bounded-index
  route and the package's representative-cover bound, and a system-arrow adapter.
  `infra_11_7_union_linear` (`GLPreScheme.chain_union_arrows_linear`) removes the well-founded
  index assumption by restricting to a well-ordered cofinal subchain, so the union has exactly the
  arbitrary-linear-order shape of `HasChainUnions`. `infra_11_7_union_partition` packages
  Lemma 11.4's extension of a pointwise relatively independent partial family. No unified
  term-template/substitution result for the pre-scheme has been proved.
- Reversal is proved. The English text gives it by reference ("exactly as in Theorem 3.11",
  text.md:118) and sketches the contradiction (text.md:120). `infra_11_7_common_profile`
  (infra_11_7_profile) produces two categorical levels with a common cofinally recurring
  system profile and the `Deltas`/`β` inputs of `infra_11_7_aligned`; `infra_11_7_reversal`
  carries out the two-union contradiction. `infra_11_7_reversal_on` is the arity-by-arity
  reversal input of Proposition 5.8's first route for `PointedSystemMap`s on the class `T`.
  None of these assumes profile recurrence or reversal, and all are free of `sorryAx`. No
  adapter restating reversal for `GLPreScheme.permitted` arrows has been written yet.
- Still open: the first-route diagram construction (combining the orbit bound and
  `infra_11_7_reversal_on` with mixed downward closure into `WorkingScheme.diagram_iso` and the
  stabilized diagrams), saturation/naturality fields, mixed downward closure (text.md:122),
  the term-template/substitution clause, exhaustion (text.md:130), and assembly into
  `IsWorkingPackage`. Preserve realization of a chosen record, not equality of independently
  chosen canonical records. Large cofinalities concern the index ordinals of Lemma 3.10, not
  the eligible cardinals themselves.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_7_objects (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K (glShape n), IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = glVertex n) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
        G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
          φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
          ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
            SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
        ∃ sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y),
          SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) := by
  sorry

end
end AEC
