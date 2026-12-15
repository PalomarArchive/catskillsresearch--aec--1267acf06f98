module

public import AEC.Section11.infra_11_11_fl_iso_closure

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4456
- step: a pointed system map carries points to points.
- excerpt: aec.tex 4456 "It carries every lower vertex onto its counterpart and preserves the pointed closure"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A pointed system map carries points of a vertex to points (aec.tex 4456). -/
theorem infra_11_11_fl_point_map (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (t : Finset (Fin n))
    (x : (Y.vertex t).carrier) (hx : x ∈ Y.inP t) : E.onVertex t x ∈ V.inP t := by
  sorry

end
end AEC
