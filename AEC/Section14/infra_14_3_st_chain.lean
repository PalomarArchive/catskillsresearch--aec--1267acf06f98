module

public import AEC.Section14.infra_14_3_st_initial
public import AEC.Section14.infra_14_3_st_succ
public import AEC.Section14.infra_14_3_st_limit
public import AEC.Section14.infra_14_3_st_card_cof
public import AEC.Section14.infra_14_3_st_card_incr

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:70
- step: Let δ = cf(κ). We construct continuous chains of subsystems and compatible full system isomorphisms.
- excerpt: Let δ = cf(κ). Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ, cofinal in κ, and fix enumerations of every growing vertex on each side by κ. We construct continuous chains of subsystems ... and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃ U_{i^{+}}. $

The transfinite construction (aec.tex 5256–5282). Assembly (to be written) by recursion on i < cf(κ) from `infra_14_3_st_initial`, `infra_14_3_st_succ`, `infra_14_3_st_limit`, with the size checks `infra_14_3_st_card_cof` and `infra_14_3_st_card_incr`; the requests at stage i are the first α_i elements of every vertex on each side. The conclusion is the directed family of stages covering every vertex of both systems (aec.tex 5284 "these unions are the two original systems"), read off by `infra_14_3_st_final`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) :
    ∃ (I : Type u) (_ : Nonempty I) (S : I → LiftStage D PX PY h HX HY A κ),
      (∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k)) ∧
      (∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x) ∧
      ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y := by
  have := @infra_14_3_st_initial.{u}
  have := @infra_14_3_st_succ.{u}
  have := @infra_14_3_st_limit.{u}
  have := @infra_14_3_st_card_cof.{u}
  have := @infra_14_3_st_card_incr.{u}
  sorry

end
end AEC
