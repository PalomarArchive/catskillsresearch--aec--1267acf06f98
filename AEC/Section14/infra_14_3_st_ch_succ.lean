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
- source: AEC/Section14/text.md:80
- step: Suppose U_i± and f_i are given. Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.
- excerpt: Suppose $ U_{i^{±}} $ and $ f_{i} $ are given. Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments. ... This is the required $ f_{i+1}. $

A successor stage of the chain (aec.tex 5264–5270): with the last earlier stage m, χ from `infra_14_3_st_ch_bound` and the stage from `infra_14_3_st_succ`; the union of the earlier stages is stage m, so the growth over it is exactly χ at every growing label on both sides. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) < κ) (hreqY : #(Σ t, {x // x ∈ reqY t}) < κ)
    (ι : Type u) (c : ι → LiftStage D PX PY h HX HY A κ) (m : ι) (hm : ∀ x, (c x).Le (c m))
    (hρm : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ (c m).rho) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c reqX reqY := by
  sorry

end
end AEC
