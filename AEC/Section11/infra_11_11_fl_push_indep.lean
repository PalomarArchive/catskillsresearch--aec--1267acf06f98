module

public import AEC.Section11.infra_11_4_criterion_fwd

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4454
- step: a pointed geometric arrow carries a finite set independent over D_s to one independent over D_s.
- excerpt: aec.tex 4454 "Since X → V is an arrow, this tuple remains independent modulo D_s(V)."; 4338 "each finite tuple from P(X_t) independent over D_t(X) remains independent over D_t(Y)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Independence modulo the lower span moves along an arrow (aec.tex 4454, Definition 11.1). -/
theorem infra_11_11_fl_push_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X V : GeometricSystem K n L} (PX : X.IsPointed D)
    (PV : V.IsPointed D) (g : GeometricArrow K X V) (hg : g.IsPointed PX PV)
    (s : Finset (Fin n)) (F : Set (X.vertex s).carrier) (hF : F.Finite) (h : X.IndepOver s F) :
    V.IndepOver s (g.onVertex s '' F) := by
  sorry

end
end AEC
