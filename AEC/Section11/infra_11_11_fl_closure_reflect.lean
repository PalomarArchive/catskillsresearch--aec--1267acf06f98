module

public import AEC.Section11.infra_11_11_fl_iso_closure

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4456
- step: a pointed system map bijective at every vertex reflects relative closure.
- excerpt: aec.tex 4456 "It carries every lower vertex onto its counterpart and preserves the pointed closure, so F_i[D_s(Y)] = D_s(V)."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A vertexwise bijective pointed system map reflects membership in `cl(A ∪ D_s)`
(aec.tex 4456: it carries lower vertices onto their counterparts, so `F[D_s(Y)] = D_s(V)`). -/
theorem infra_11_11_fl_closure_reflect (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (hbij : ∀ t, Function.Bijective (E.onVertex t))
    (s : Finset (Fin n)) (A : Set (Y.vertex s).carrier) (x : (Y.vertex s).carrier)
    (hx : InClosure (V.indep s) (E.onVertex s '' A ∪ RelativeSpan K V s) (E.onVertex s x)) :
    InClosure (Y.indep s) (A ∪ RelativeSpan K Y s) x := by
  sorry

end
end AEC
