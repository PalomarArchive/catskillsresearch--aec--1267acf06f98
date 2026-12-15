module

public import AEC.Section11.infra_11_9_sc_defs
public import AEC.Section11.Lemma114

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: an arrow of G_L carrying the pieces of U into the pieces of Y reflects them: an element sent into a piece of Y lies in the piece of U with that label.
- excerpt: aec.tex 4494 "The span identities show that its complementary pieces are exactly the specified images of the new pieces"
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_reflect {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
    {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
    (hpiece : ∀ s hs, h.onVertex s '' U.piece s hs ⊆ Y.piece s hs) {s : Finset (Fin n)}
    (hs : s ∈ L) {x : (U.vertex s).carrier} (hx : h.onVertex s x ∈ Y.piece s hs) :
    x ∈ U.piece s hs := by
  sorry

end
end AEC
