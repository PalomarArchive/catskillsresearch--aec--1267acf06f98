module

public import AEC.Section11.Claim1111
public import AEC.Section11.Lemma114

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4454
- step: a fresh coordinate is a point, independent over the image of any set of points of the base together with the lower span.
- excerpt: aec.tex 4454 "choose an m-tuple b jointly fresh over X ... and is consequently independent modulo D_s(X)"; 4608 "At a single label s, the corresponding condition is independence over cl(P(X_s) ∪ D_s(Y))."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A coordinate fresh over `X` at the active label `s` (in a complementary piece) is a point of
`Y_s` outside `cl(g[A] ∪ D_s(Y))` for every set `A` of points of `X_s` (aec.tex 4454, 4608). -/
theorem infra_11_11_fl_fresh_free (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (s : Finset (Fin n)) (hs : s ∈ L) (x : (Y.vertex s).carrier)
    (hx : JointlyFreshIndexed g (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => x))
    (A : Set (X.vertex s).carrier) (hA : A ⊆ X.inP s) :
    x ∈ Y.inP s ∧ ¬ InClosure (Y.indep s) (g.onVertex s '' A ∪ RelativeSpan K Y s) x := by
  sorry

end
end AEC
