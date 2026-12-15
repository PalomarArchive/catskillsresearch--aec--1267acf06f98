module

public import AEC.Section12.UpperTree
public import AEC.Section11.infra_11_10_tb_return_iso
public import AEC.Section11.GLSchemeBase
public import AEC.Section11.GLObjectCode

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4708
- step: (c1) the return isomorphism: over a pointed uniform C receiving a pointed arrow g from X, a pointed isomorphism C ≃ X (vertexwise bijective) taking g(f) back to f, from bounded-tuple homogeneity of the working scheme G_L.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in the working scheme is implemented by an isomorphism. Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_return` (split into the return isomorphism and the transport of the children along it); no hypothesis beyond `infra_12_3_up_return`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_ret_iso {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {m : ℕ}
    {L : Set (Finset (Fin m))} (W : WorkingScheme K (glShape m)) (Gb : GLSchemeBase W D m L)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) {α : Type u} {X C : GeometricSystem K m L}
    (PX : X.IsPointed D) (PC : C.IsPointed D) (hX : X.UniformAt μ) (hC : C.UniformAt μ)
    (g : GeometricArrow K X C) (hg : g.IsPointed PX PC)
    (f : α → (X.vertex Finset.univ).carrier) (hα : #α < μ) :
    ∃ ψ : PointedSystemEmb PC PX, (∀ t, Function.Bijective (ψ.onVertex t)) ∧
      ∀ a, ψ.onVertex Finset.univ (g.onVertex Finset.univ (f a)) = f a := by
  sorry

end
end AEC
