module

public import AEC.Section14.LiftChain
public import AEC.Section14.infra_14_3_st_initial
public import AEC.Section14.infra_14_3_st_succ
public import AEC.Section14.infra_14_3_st_limit
public import AEC.Section14.infra_14_3_st_card_cof
public import AEC.Section14.infra_14_3_st_card_incr
public import AEC.Section14.infra_14_3_st_ch_bound

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:90
- step: At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. ... At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces.

A limit stage of the chain (aec.tex 5272–5282): fewer than cf(κ) earlier stages, so the union vertices are below κ (`infra_14_3_st_card_cof`); the earlier growth is uniform, so the union growing pieces have one size ρ on both sides (`infra_14_3_st_card_incr`); the stage is the union (`infra_14_3_st_limit`), with no growth over the earlier stages and no requests. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (hι : #ι < κ.ord.cof)
    (c : ι → LiftStage D PX PY h HX HY A κ) (hmono : ∀ x y, x ≤ y → (c x).Le (c y))
    (hρ : ∀ x s, s ∈ L → A.kappa s < κ → A.kappa s ≤ (c x).rho)
    (hunif : ∀ x, LiftStage.UniformOver (fun y : {y // y < x} => c y.1) (c x)) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c (fun _ => ∅) (fun _ => ∅) := by
  sorry

end
end AEC
