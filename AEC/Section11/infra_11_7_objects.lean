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
- Checked next steps: `TiledIsomorphism` lifts shared slot isomorphisms to mutually inverse
  actual pointed arrows, matching all chosen terms across vertices. `TiledRecord` gives joint
  records with fixed initial positions and shared slot equality/order/occupancy data.
  `TiledRecordCode` is a `Type u` palette independent of the receiving level: its local indices
  are subsets of the tuple's finite term occurrences, not arbitrary small types.
  `tiled_system_orbit_bound` proves the uniform bound for Hausdorff-order presentations, using
  an actual tuple-matching system automorphism for equal codes. `Realization.map` and
  `Realization.exists_map_arrow` preserve a chosen record under occupancy-preserving tiled
  embeddings. These results have been checked without `sorryAx`.
- Still needed: transport the orbit bound to arbitrary categorical systems; unite and count
  prescribed ordinal supports and lift `sharedShrink` to a parameter-containing small system;
  construct system profiles including their named-arrow relation, and prove repeated-profile
  reversal with uniform small and large chain unions. The first-route diagram construction and
  exhaustion also remain open. No result here
  yet supplies `WorkingScheme.diagram_iso`. Preserve realization of a chosen record, not
  equality of independently chosen canonical records. Large cofinalities concern the index
  ordinals of Lemma 3.10, not the eligible cardinals themselves.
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
