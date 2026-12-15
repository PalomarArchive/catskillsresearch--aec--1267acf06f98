module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: a tied free lift stays a tied free lift when its host is pushed along a permitted arrow (the diagrams of bounded lists are preserved by arrows, Definition 5.2(3)).
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_pp_lift`. The free lift given by Theorem 6.10 sits in a host whose named pieces need not extend those of the base; `infra_11_11_pp_present` moves the host along a permitted arrow to a re-pieced copy, and this lemma carries the tied free lift along. Tied freeness (`General.IsTiedFree`) is a family of diagram equalities in the host, so it survives `W.diagram_preserved` and `W.diagram_trans`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Pushing the host of a tied free lift along a permitted arrow keeps it a tied free lift. -/
theorem infra_11_11_pp_push {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    {f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)}
    {p : TupleOver K S W hμ A} {q : TupleOver K S W hμ B} {e : p.idx ≃ q.idx}
    (H : W.Object q.ν q.hν) (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem q.hν H))
    (hk : W.permitted (X := q.host) (Y := H) k) (hlev : μ ≤ q.ν) (hidx : #q.idx < μ)
    (h : General.IsTiedFree f p q e) :
    General.IsTiedFree f p
      ⟨q.ν, q.hν, H, SystemArrow.comp q.incl k, W.comp _ _ q.incl_arrow hk, q.idx,
        fun i => ⟨(q.val i).1, k.onVertex (q.val i).1 (q.val i).2⟩⟩ e := by
  sorry

end
end AEC
