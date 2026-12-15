module

public import AEC.Section12.UpperTree
public import AEC.Section11.infra_11_10_tb_exchange
public import AEC.Section11.GLObjectCode
public import AEC.Section11.Repiece

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4708
- step: (c2) transport of the children along the return isomorphism: precomposing the two child arrows with ψ : C ≃ X (re-piecing each child by the exchanged pieces, Lemma 11.4) gives children of C for the copy g(f) of f, with the same tests, identification and opposite comparisons.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in the working scheme is implemented by an isomorphism. Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."; 4360 "Replacing H_s by any basis of the same flat over its lower span"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_return` (split into the return isomorphism and the transport of the children along it); no hypothesis beyond `infra_12_3_up_return`'s own. INTERPRETATION: ψ need not carry the named pieces of C onto those of X, so each transported child is the old child re-pieced by the ψ-images of C's pieces together with its complementary pieces over X (Lemma 11.4 exchange, as in `infra_11_10_tb_transport`).
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_ret_transport (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K)
    {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {α β : Type u}
    {X C : GeometricSystem K m L} {PX : X.IsPointed D} {PC : C.IsPointed D}
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (g : GeometricArrow K X C) (ψ : PointedSystemEmb PC PX)
    (hψb : ∀ t, Function.Bijective (ψ.onVertex t))
    (hψf : ∀ a, ψ.onVertex Finset.univ (g.onVertex Finset.univ (f a)) = f a) :
    Nonempty (BranchChildren D SD Q μ β PC (fun a => g.onVertex Finset.univ (f a))) := by
  sorry

end
end AEC
