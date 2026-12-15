module

public import AEC.Section14.infra_14_3_st_succ_cubes
public import AEC.Section14.infra_14_3_st_restrict
public import AEC.Section14.infra_14_3_st_full
public import AEC.Section14.infra_14_3_st_upclosed
public import AEC.Section14.infra_14_3_st_glue
public import AEC.Section14.infra_14_3_st_ext_assign
public import AEC.Section14.infra_14_3_st_layer_bdry

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:78
- step: Suppose U_i± and f_i are given.
- excerpt: Suppose $ U_{i^{±}} $ and $ f_{i} $ are given. Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments. ... Apply the extension part of Lemma 14.2. ... Add a new last axis k. ... The cardinal induction hypothesis applies to this shape as well, since it is simultaneous in the number of axes and its maximum decreased. It yields an isomorphism of the new tops extending $ f_{i} $ and all the enlarged proper-face maps. This is the required $ f_{i+1}. $

Successor stage (aec.tex 5264–5270). Assembly (to be written) from `infra_14_3_st_succ_cubes`, `infra_14_3_st_restrict`, `infra_14_3_st_full`, `infra_14_3_st_upclosed`, `infra_14_3_st_glue`, `infra_14_3_st_ext_assign`, `infra_14_3_st_layer_bdry` and the induction hypothesis on L'.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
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
    (S : LiftStage D PX PY h HX HY A κ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ) (holdY : ∀ t, Model.card (S.UY.vertex t) ≤ χ) :
    ∃ T : LiftStage D PX PY h HX HY A κ, S.Le T ∧ T.rho = χ ∧
      (∀ t, Model.card (T.UX.vertex t) ≤ χ ∧ Model.card (T.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (T.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (T.intoY.onVertex t)) ∧
      ∀ s (hs : s ∈ L), A.kappa s = κ →
        #↥(T.imgX s hs \ S.imgX s hs) = χ ∧ #↥(T.imgY s hs \ S.imgY s hs) = χ := by
  have := @infra_14_3_st_succ_cubes.{u}
  have := @infra_14_3_st_restrict.{u}
  have := @infra_14_3_st_full.{u}
  have := @infra_14_3_st_upclosed.{u}
  have := @infra_14_3_st_glue.{u}
  have := @infra_14_3_st_ext_assign.{u}
  have := @infra_14_3_st_layer_bdry.{u}
  sorry

end
end AEC
