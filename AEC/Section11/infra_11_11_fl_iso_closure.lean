module

public import AEC.Section11.Lemma114

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4648
- step: a vertex-bijective arrow of G_L carries D_s(Y) onto D_s(V) and closure membership over it.
- excerpt: aec.tex 4656 "It carries every lower vertex onto its counterpart and preserves the pointed closure, so F_i[D_s(Y)] = D_s(V). Transporting the dependence witness gives a_i ∈ cl(c ∪ D_s(V)) for every i."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: independence is point independence (IsPointed.indep_eq), preserved by strong pointed maps (pointIndep_map_iff); RelativeSpan is carried by GeometricArrow.image_relativeSpan-style arguments with bijectivity at the lower vertices.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transport of a dependence witness along a vertex-bijective arrow (aec.tex 4656). -/
theorem infra_11_11_fl_iso_closure (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (hbij : ∀ t, Function.Bijective (E.onVertex t))
    (s : Finset (Fin n)) (A : Set (Y.vertex s).carrier) (x : (Y.vertex s).carrier)
    (hx : InClosure (Y.indep s) (A ∪ RelativeSpan K Y s) x) :
    InClosure (V.indep s) (E.onVertex s '' A ∪ RelativeSpan K V s) (E.onVertex s x) := by
  sorry

end
end AEC
