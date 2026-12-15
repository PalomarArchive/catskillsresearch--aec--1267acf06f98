module

public import AEC.Section7.infra_79s_tied_congr

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:2688
- step: tied freeness of a lift depends only on the Galois type of the tuple it lifts: a lift of q' tied free over A is a tied free lift of every q with the same Galois type over A.
- excerpt: aec.tex 2688 "realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_congr` (step (b) of its plan). The product p ⊗ q reads only the type q, so a tied free lift of a tuple q' with tp(q') = tp(q) serves for q.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied freeness of a lift is invariant under Galois-type equality of the lifted tuple
(aec.tex 2688). -/
theorem infra_11_12_fb_source_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (q q' : TupleOver K S W hν A) (y : TupleOver K S W hμ B)
    (eq : q.idx ≃ q'.idx) (e' : q'.idx ≃ y.idx)
    (hlen : #q.idx < ν) (hgal : SameGaloisType q q' eq (Equiv.refl _))
    (htied : General.IsTiedFreeMixed f q' y e') :
    General.IsTiedFreeMixed f q y (eq.trans e') := by
  sorry

end
end AEC
