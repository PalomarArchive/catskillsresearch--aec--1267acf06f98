module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4528
- step: an occurrence of U whose image in Y is the face occurrence of y is the face occurrence of a preimage of y under the agreeing G_L arrow.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: SchemeFacesAgreeP at the vertex of the occurrence; faces are equivalences.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Reading an occurrence through agreeing faces (aec.tex 4528). -/
theorem infra_11_12_fh_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {U : W.Object μ hμ} {Y : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gu Gy : GeometricSystem K n L} {PU : Gu.IsPointed D}
    {PY : Gy.IsPointed D} (h : PointedSystemMap PU PY)
    (sh : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Y))
    (Fu : SchemeFace W hμ U Gu) (Fy : SchemeFace W hν Y Gy)
    (hag : SchemeFacesAgreeP h sh Fu Fy) (o : Occurrence K S (W.asSystem hμ U))
    (t : Finset (Fin n)) (y : (Gy.vertex t).carrier) (ho : sh.mapOcc o = Fy.occOf t y) :
    ∃ x : (Gu.vertex t).carrier, Fu.occOf t x = o ∧ h.onVertex t x = y := by
  sorry

end
end AEC
