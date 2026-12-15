module

public import AEC.Section11.infra_11_9_sc_defs

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: the initial stage: X itself, with the identity.
- excerpt: aec.tex 4492 "Initially use id_X."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_init
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (hsfY : W.permitted (X := X) (Y := Y) sfY) (hsfZ : W.permitted (X := X) (Y := Z) sfZ)
    (hfYa : SchemeFacesAgree fY sfY (Gd.F X) (Gd.F Y))
    (hfZa : SchemeFacesAgree fZ sfZ (Gd.F X) (Gd.F Z)) :
    Nonempty (infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) := by
  sorry

end
end AEC
