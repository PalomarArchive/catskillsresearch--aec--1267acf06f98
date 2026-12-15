module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:68
- step: As before, an inactive top equals a proper active vertex and its prescribed map already gives the conclusion.
- excerpt: As before, an inactive top equals a proper active vertex and its prescribed map already gives the conclusion. Assume the top is active.

Inactive top (aec.tex 5254). Hypotheses: the pieces have the assignment, all at least γ, and γ is the section's standing choice (Corollary 10.10 through `hγbasis`, aec.tex 5188/5196 "Corollary 10.10 shows that the same formula gives ‖X_t‖. It also shows that an inactive vertex equals X_{a_L(t)}").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∉ L)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) :
    BoundaryExtendsToTop PX PY h := by
  sorry

end
end AEC
