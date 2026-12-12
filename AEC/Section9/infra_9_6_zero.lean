module

public import AEC.Section9.ResultsSupport

/-!
# Theorem 9.6 in dimension zero

The base of the paper's joint induction (aec.tex, "Proof of Lemma 9.5 and Theorem 9.6"): "For
`n = 0` the diagram assertion is empty, and joint embedding gives completion." For the iterated
construction, `C_0` reindexes the single-model scheme (`CubeScheme.AtZero`), whose objects at one
level are isomorphic by categoricity and whose arrows are all strong maps; `AtZero.full` lifts
the isomorphism to a permitted arrow of `C_0`. A `0`-cube has no proper faces, so the boundary
condition is vacuous.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A `0`-cube has no proper faces. -/
theorem IsProper.fin_zero_false {s : Set (Fin 0)} (hs : IsProper s) : False :=
  hs (Set.eq_univ_of_forall fun i => i.elim0)

/-- **Theorem 9.6 for `n = 0`**, at every eligible level of the iterated construction (no
threshold, and no mark hypothesis is needed since a `0`-cube has no boundary). -/
theorem infra_9_6_zero (K : AbstractElementaryClass.{u}) (C : CubeScheme K 0)
    {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r 0 C p) :
    ∀ μ (hμ : μ ∈ C.W.eligible) (J Kf : C.W.Object μ hμ)
      (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
      ∃ (Star : C.W.Object μ hμ)
        (toJ : SystemArrow K (cubeShape.{u} 0) (C.W.asSystem _ J) (C.W.asSystem _ Star))
        (toK : SystemArrow K (cubeShape.{u} 0) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
        C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
        ∀ (s : Set (Fin 0)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
          toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  intro μ hμ J Kf h
  cases hIter with
  | zero root lift iso =>
    have hμB : μ ∈ B.eligible := root.levels hμ
    let X : SMObject K μ := root.obj J
    let Y : SMObject K μ := root.obj Kf
    obtain ⟨e⟩ := (SingleModelData.categorical hμB).unique_model X.model Y.model X.mem Y.mem
      X.card Y.card
    let a : SystemArrow K oneVertexShape (B.scheme.asSystem (root.levels hμ) (root.obj J))
        (B.scheme.asSystem (root.levels hμ) (root.obj Kf)) :=
      oneVertexArrow (hM := X.mem) (hN := Y.mem) e.toEmbedding (strong_of_equiv K e X.mem)
    obtain ⟨f, hf, -⟩ := root.full J Kf a trivial
    exact ⟨Kf, f, SystemArrow.refl _, hf,
      C.W.structural_iso Kf Kf _ (C.W.isStructIso_refl Kf),
      fun s hs _ => (IsProper.fin_zero_false hs).elim⟩

end
end AEC
