module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4454
- step: the free lift has the diagram of the original type without parameters.
- excerpt: aec.tex 4454 "In the free lift to V, each coordinate has the same marginal as a."; 4637 "The free lift of p^X_s along an arrow X → V"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The tied free lift, queried on the empty parameter list, has the parameter-free diagram of the
type (aec.tex 4454). -/
theorem infra_11_11_fl_value_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X V : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hf : W.permitted (X := X) (Y := V) f) (p : TupleOver K S W hμ X)
    (q : TupleOver K S W hμ V) (e : p.idx ≃ q.idx) (htf : General.IsTiedFree f p q e)
    (seq : ApproximationSequence p) (hlen : seq.τ + ℵ₀ < #seq.κIndex) (hidx : #p.idx < μ) :
    W.DiagramEq (X := p.host) (Y := q.host) p.val (fun j => q.val (e j)) := by
  sorry

end
end AEC
