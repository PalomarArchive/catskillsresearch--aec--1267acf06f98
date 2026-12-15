module

public import AEC.Section11.infra_11_10_tb_stage
public import AEC.Section11.infra_11_10_tb_return_iso
public import AEC.Section11.infra_11_10_tb_exchange

/-!
- result: Claim 11.10, internal lemma
- source: aec.tex:4494
- step: transport of a witness extension along the return isomorphism: a child of the node V.
- excerpt: aec.tex 4494 "Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. ... Extend chosen basis pieces at every step."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. The child is the witness `Y c`, reached from `V` by the return isomorphism (`infra_11_10_tb_return_iso`) followed by `X → Y c`, re-pieced by `infra_11_10_tb_exchange` and realized as an object of `G_L` (aec.tex 4428).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A child of the node `V` for the witness `c` (aec.tex 4494): an extension `V → V'` with
complementary pieces `extra'` over `V`, a fresh tuple `m'` in them, and the diagram of `m'`
with the image of `f` equal to that of `b^c` with `f`. -/
theorem infra_11_10_tb_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (hβ : #β < μ) {V : W.Object μ hμ} (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hsf : W.permitted (X := X) (Y := V) sf) (c : Bool) :
    ∃ (V' : W.Object μ hμ) (sk : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ V'))
      (kg : GeometricArrow K (Gb.G V) (Gb.G V'))
      (extra' : ∀ s, s ∈ L → Set ((Gb.G V').vertex s).carrier)
      (m' : ∀ i : ULift.{u} (Fin k), ((Gb.G V').vertex (labs i.down)).carrier),
      W.permitted (X := V) (Y := V') sk ∧ kg.IsPointed (Gb.P V) (Gb.P V') ∧
      SchemeFacesAgree kg sk (Gb.F V) (Gb.F V') ∧ IsPieceExtension kg extra' ∧
      (∀ i, m' i ∈ extra' (labs i.down) (hlabs i.down)) ∧
      Function.Injective (fun i => (⟨labs i.down, m' i⟩ :
        Σ t : Finset (Fin n), ((Gb.G V').vertex t).carrier)) ∧
      TbDiag w f c V' (SystemArrow.comp sf sk) m' := by
  sorry

end
end AEC
