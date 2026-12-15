module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4528
- step: G_L maps agreeing with sg, sh and sg ; sh compose to the map agreeing with the composite.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: SchemeFacesAgree at each vertex; face vertex maps are equivalences, carriers are equivalences.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Agreement with faces is compatible with composition (aec.tex 4528). -/
theorem infra_11_12_fh_faces {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {hρ : ρ ∈ W.eligible} {X : W.Object μ hμ} {U : W.Object ν hν} {Y : W.Object ρ hρ}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gx Gu Gy : GeometricSystem K n L}
    {PX : Gx.IsPointed D} {PU : Gu.IsPointed D} {PY : Gy.IsPointed D}
    (g : GeometricArrow K Gx Gu) (h : PointedSystemMap PU PY) (f : PointedSystemMap PX PY)
    (sg : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν U))
    (sh : SystemArrow K S (W.asSystem hν U) (W.asSystem hρ Y))
    (Fx : SchemeFace W hμ X Gx) (Fu : SchemeFace W hν U Gu) (Fy : SchemeFace W hρ Y Gy)
    (hg : SchemeFacesAgree g sg Fx Fu) (hh : SchemeFacesAgreeP h sh Fu Fy)
    (hf : SchemeFacesAgreeP f (SystemArrow.comp sg sh) Fx Fy) :
    ∀ t, (h.onVertex t).comp (g.onVertex t) = f.onVertex t := by
  sorry

end
end AEC
