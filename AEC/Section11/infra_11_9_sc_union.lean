module

public import AEC.Section11.infra_11_9_sc_defs
public import AEC.Section11.infra_11_9_sc_reflect

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: the union of the coherent isomorphisms of an exhausting chain of stages is a system isomorphism over X realizing the prescribed bijections.
- excerpt: aec.tex 4496 "The union of these countably many coherent isomorphisms covers both targets, since every list in both exhaustions is eventually included. It is therefore a system isomorphism over X. It realizes all prescribed basis bijections: every basis element is eventually in the domain, and the invariant determines its image."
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

theorem infra_11_9_sc_union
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
    (A : ℕ → infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) (hle : ∀ k, (A k).Le (A (k + 1)))
    (hYc : ∀ t (y : ((Gd.G Y).vertex t).carrier), ∃ k x, (A k).uy.onVertex t x = y)
    (hZc : ∀ t (z : ((Gd.G Z).vertex t).carrier), ∃ k x, (A k).uz.onVertex t x = z) :
    ∃ g : GeometricArrow K (Gd.G Y) (Gd.G Z), g.IsPointed (Gd.P Y) (Gd.P Z) ∧
      (∀ t, Function.Bijective (g.onVertex t)) ∧
      (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
      ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.1 = (e s hs y).1 := by
  sorry

end
end AEC
