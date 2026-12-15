module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:78
- step: Apply the extension part of Lemma 14.2.
- excerpt: Apply the extension part of Lemma 14.2. It produces $ U_{i+1^{±}} $ containing the old systems and the requested segments, with exactly χ new independent coordinates at every label in Q = {s ∈ L: $ κ_{s} = $ κ}, and none at the other labels.

The extension part of Lemma 14.2 at the fixed partitions, over the old subcubes (vertices of size at most χ), with exactly χ added coordinates at every growing label on both sides (aec.tex 5264, 5326 "The additional piece therefore has cardinality exactly χ").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_succ_cubes (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ)
    (S : LiftCube D PX PY h HX HY A κ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ) (holdY : ∀ t, Model.card (S.UY.vertex t) ≤ χ) :
    ∃ C : LiftCube D PX PY h HX HY A κ, C.rho = χ ∧
      (∀ t, Model.card (C.UX.vertex t) ≤ χ ∧ Model.card (C.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (C.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (C.intoY.onVertex t)) ∧
      (∃ (keepX : GeometricArrow K S.UX C.UX) (keepY : GeometricArrow K S.UY C.UY),
        keepX.IsPointed S.PUX C.PUX ∧ keepY.IsPointed S.PUY C.PUY ∧
        (∀ t, (C.intoX.onVertex t).comp (keepX.onVertex t) = S.intoX.onVertex t) ∧
        (∀ t, (C.intoY.onVertex t).comp (keepY.onVertex t) = S.intoY.onVertex t)) ∧
      ∀ s (hs : s ∈ L), A.kappa s = κ →
        #↥(C.imgX s hs \ S.imgX s hs) = χ ∧ #↥(C.imgY s hs \ S.imgY s hs) = χ := by
  sorry

end
end AEC
