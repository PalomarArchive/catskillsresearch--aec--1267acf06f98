module

public import AEC.Section11.infra_11_9_sc_defs

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: a forth step: the next bounded list of the first target is taken into a larger stage.
- excerpt: aec.tex 4494 "At a forth step, apply Claim 11.12 over the current subextension on the first side to include the next bounded list and to use only remaining specified coordinates. Its new complementary list is bounded. The corresponding coordinates on the second side are jointly fresh over its current subextension. Claim 11.13, transported by the current isomorphism, embeds the enlarged subextension into the second target over that isomorphism and realizes their prescribed matching. Its image is the next subextension there. The span identities show that its complementary pieces are exactly the specified images of the new pieces, so the invariant is preserved."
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

theorem infra_11_9_sc_forth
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
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hμT : μ ∈ T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hω : ℵ₀ < μ)
    (A : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) {ι : Type u}
    (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier) (hd : #ι < μ) :
    ∃ B : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e, A.Le B ∧
      ∀ i, ∃ x, B.uy.onVertex (d i).1 x = (d i).2 := by
  sorry

end
end AEC
