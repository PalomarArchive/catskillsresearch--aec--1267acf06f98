module

public import AEC.Section11.infra_11_11_pp_present

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4528
- step: the hull Z, re-pieced by Lemma 11.4 to extend the pieces of X, is realized as an object U isomorphic to Z by permitted arrows both ways, with a pointed piece-preserving arrow G_X → G_U.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: as `infra_11_11_pp_present` (Lemma114Extend, repiece, realize), exposing the inverse realization arrow (GeometricArrow.exists_inverse, arrow_exists, permitted_iff).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The re-pieced hull as an object of `G_L` (aec.tex 4528). -/
theorem infra_11_12_fh_present (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Z : W.Object μ hμ)
    (sz : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz) :
    ∃ (U : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
      (hk : W.permitted (X := Z) (Y := U) k)
      (kinv : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z))
      (hkinv : W.permitted (X := U) (Y := Z) kinv)
      (geo : GeometricArrow K (Gd.G X) (Gd.G U)),
      (∀ v x, kinv.onVertex v (k.onVertex v x) = x) ∧
      (∀ v y, k.onVertex v (kinv.onVertex v y) = y) ∧
      geo.IsPointed (Gd.P X) (Gd.P U) ∧
      SchemeFacesAgree geo (SystemArrow.comp sz k) (Gd.F X) (Gd.F U) := by
  sorry

end
end AEC
