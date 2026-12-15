module

public import AEC.Section11.Claim1111
public import AEC.Section11.TiledRich

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: a list fresh for some extension of the pieces (Definition 11.8) becomes fresh against the named pieces after re-presenting its host with that extension.
- excerpt: aec.tex 4608 "A list of coordinates in an extension Y of X, with individual active labels, is jointly fresh over X if it is a sublist of the complementary pieces for some such extension of the pieces of X."; aec.tex 4332 "The basis partition witnesses the definition; it is not named in the system structure."; aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_pp_lift` after the INTERPRETATION of `FreeLiftFresh` (its conclusion is now `JointlyFreshSome`, Definition 11.8 as stated). Route: re-piece the host by the witnessing partition Q (`GeometricSystem.repiece`, `IsPointed.repiece`), realize it (`Gd.realize`), the scheme arrow by `Gd.arrow_exists`; the complementary pieces are carried by the realizing vertex bijections.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Re-present the host of a list fresh for some extension of the pieces, so that the list is
fresh against the named pieces of the new host (aec.tex 4608, 4332). -/
theorem infra_11_11_pp_refresh (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible)
    (V Y0 : W.Object μ hμ) (sk : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ Y0))
    (geo : GeometricArrow K (Gd.G V) (Gd.G Y0)) (hpt : geo.IsPointed (Gd.P V) (Gd.P Y0))
    (hface : SchemeFacesAgree geo sk (Gd.F V) (Gd.F Y0)) {ι : Type u}
    (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
    (val : ∀ i, ((Gd.G Y0).vertex (label i)).carrier)
    (hfr : JointlyFreshSome geo label active val) :
    ∃ (Y1 : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ Y0) (W.asSystem hμ Y1))
      (hk : W.permitted (X := Y0) (Y := Y1) k) (geo1 : GeometricArrow K (Gd.G V) (Gd.G Y1))
      (φ : ∀ t, ((Gd.G Y0).vertex t).carrier → ((Gd.G Y1).vertex t).carrier),
      geo1.IsPointed (Gd.P V) (Gd.P Y1) ∧
      SchemeFacesAgree geo1 (SystemArrow.comp sk k) (Gd.F V) (Gd.F Y1) ∧
      (∀ v, ∃ h : (Gd.F Y0).vertex v = (Gd.F Y1).vertex v, ∀ x,
        (Gd.F Y1).carrier v (k.onVertex v x) =
          castCarrier h (φ ((Gd.F Y0).vertex v) ((Gd.F Y0).carrier v x))) ∧
      JointlyFreshIndexed geo1 label active (fun i => φ (label i) (val i)) := by
  sorry

end
end AEC
