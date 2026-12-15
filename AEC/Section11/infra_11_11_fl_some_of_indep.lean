module

public import AEC.Section11.JointFreshSome
public import AEC.Section11.Lemma114

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4648
- step: a coordinate independent over cl(P(X_s) ∪ D_s(Y)) is fresh for some extension of the pieces (Lemma 11.4).
- excerpt: aec.tex 4608 "At a single label s, the corresponding condition is independence over cl(P(X_s) ∪ D_s(Y)). For several labels these relative conditions assemble into joint freshness by Lemma 11.4."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: at every label extend the image of the pieces of X to a relative basis over D_t(Y) (infra_11_4_extend_relbasis; arrows preserve relative independence, aec.tex 4280), at s also containing x; relative bases form a witnessing partition (Lemma114Replace / infra_11_4_assemble).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Single-label freshness gives Definition 11.8 freshness (aec.tex 4608, Lemma 11.4). -/
theorem infra_11_11_fl_some_of_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (s : Finset (Fin n)) (hs : s ∈ L) (x : (Y.vertex s).carrier) (hx : x ∈ Y.inP s)
    (hncl : ¬ InClosure (Y.indep s) (g.onVertex s '' X.inP s ∪ RelativeSpan K Y s) x) :
    JointlyFreshSome g (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => x) := by
  sorry

end
end AEC
