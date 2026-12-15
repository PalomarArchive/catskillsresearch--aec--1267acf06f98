module

public import AEC.Section11.infra_11_10_tb_stage
public import AEC.Section11.infra_11_4_assemble
public import AEC.Section11.infra_11_4_criterion_fwd

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: exchange of chosen basis pieces: the image of any witnessing partition of X, with the complementary pieces of Y over X, is a witnessing partition of Y.
- excerpt: aec.tex 4494 "Extend chosen basis pieces at every step."; aec.tex 4356 (Lemma 11.4) "Replacing H_s by any basis of the same flat over its lower span" (4360).
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. This is what lets the marked tuples of a transported witness stay fresh over the node: the return isomorphism need not carry the named pieces of V onto those of X, only onto another witnessing partition of X.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Exchange of chosen basis pieces (aec.tex 4494, Lemma 11.4): for a pointed arrow `g : X → Y`
with complementary pieces `extra` and any witnessing partition `R` of `X`, the pieces
`g(R_s) ∪ extra_s` form a witnessing partition of `Y`, and `g(R_s)` misses `extra_s`. -/
theorem infra_11_10_tb_exchange (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (hpe : IsPieceExtension g extra)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) ∧
      ∀ s (hs : s ∈ L), Disjoint (g.onVertex s '' R s hs) (extra s hs) := by
  sorry

end
end AEC
