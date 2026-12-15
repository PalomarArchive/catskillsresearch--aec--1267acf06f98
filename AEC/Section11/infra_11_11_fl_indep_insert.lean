module

public import AEC.Section11.Lemma114

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4454
- step: adding a point outside cl(A ∪ D_s) to a finite set independent over D_s keeps it independent over D_s.
- excerpt: aec.tex 4456 "The latter flat has relative rank at most |c|, whereas the tuple has relative rank m > |c|."; 4338 "each finite tuple from P(X_t) independent over D_t(X)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Exchange step for relative independence (aec.tex 4338, 4456). -/
theorem infra_11_11_fl_indep_insert (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (s : Finset (Fin n)) (A : Set (X.vertex s).carrier) (hA : A.Finite) (hind : X.IndepOver s A)
    (x : (X.vertex s).carrier) (hx : x ∈ X.inP s)
    (hncl : ¬ InClosure (X.indep s) (A ∪ RelativeSpan K X s) x) :
    x ∉ A ∧ X.IndepOver s (insert x A) := by
  sorry

end
end AEC
