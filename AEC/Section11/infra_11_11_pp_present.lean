module

public import AEC.Section11.Claim1111
public import AEC.Section11.infra_11_10_tb_exchange
public import AEC.Section11.TiledRich
public import AEC.Section11.Claim1112Bounded

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: re-present the host of an arrow V → H with pieces chosen to extend the image of the pieces of V (Lemma 11.4), so that V → H followed by the re-presentation is a piece-carrying arrow.
- excerpt: aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."; aec.tex 4280 (Definition 11.1) "An arrow X → Y is a commuting family of pointed strong embeddings for which a witnessing partition for X extends to a witnessing partition for Y."; aec.tex 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_pp_lift`. A permitted arrow of `G_L` is a `PointedSystemMap` (some witnessing partition R of V extends to some Q of H), while freshness over V (`JointlyFreshIndexed`) is read against the named pieces of V. Route: re-piece V by R and H by Q, so the map is a piece-carrying arrow with complementary pieces Q \ f(R); `infra_11_10_tb_exchange` (Lemma 11.4, "Replacing H_s by any basis of the same flat over its lower span") makes f(named pieces of V) ∪ (Q \ f(R)) a witnessing partition of H, of size μ at each label; `Gd.realize` gives an object H' presenting H with these pieces and `Gd.arrow_exists` the scheme arrow H → H'. Needs `hD`, `hls0` (the point matroids of Lemma 11.4); Claim 11.11's assembly `infra_11_11_remaining` already has them.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Re-presentation of the host of a permitted arrow so that the arrow carries the named pieces
of its source into the named pieces of the new host (aec.tex 4462, Lemma 11.4). -/
theorem infra_11_11_pp_present (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (V H : W.Object μ hμ)
    (s : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ H))
    (hs : W.permitted (X := V) (Y := H) s) :
    ∃ (H' : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ H) (W.asSystem hμ H'))
      (hk : W.permitted (X := H) (Y := H') k) (geo : GeometricArrow K (Gd.G V) (Gd.G H')),
      geo.IsPointed (Gd.P V) (Gd.P H') ∧
        SchemeFacesAgree geo (SystemArrow.comp s k) (Gd.F V) (Gd.F H') := by
  sorry

end
end AEC
