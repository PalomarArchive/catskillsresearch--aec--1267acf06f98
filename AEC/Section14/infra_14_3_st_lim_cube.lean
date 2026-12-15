module

public import AEC.Section14.LiftStage
public import AEC.Section14.infra_14_2_su_system
public import AEC.Section14.infra_14_3_st_lim_union
public import AEC.Section14.infra_14_3_st_lim_support

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:90
- step: At a nonzero limit i < δ, take componentwise unions.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. ... Union pieces are still independent by finite character. Every point in a union vertex occurs at some stage and has a finite support in that stage’s selected pieces, so the union pieces span. These are thus systems of the required shape, and inclusions continue to preserve relative independence.

The componentwise unions of a chain of stages form a cube (subsystems of both sides with selected pieces H_s ∩ P(U_s)) whose vertex ranges and piece images are the unions, with growing pieces of the common size ρ (aec.tex 5272–5274; sizes from the proper-stage checks 5276–5282 as hypotheses). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_cube (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {γ : Cardinal.{u}} (hls0 : ls K ≤ D.lam0)
    (hγΔ : D.diagramBound ≤ γ) {κ : Cardinal.{u}}
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (h : PrescribedBoundaryIso K X Y)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (ρ : Cardinal.{u}) (hργ : γ ≤ ρ) (hρκ : ρ < κ)
    (hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (S i).imgX s hs) = ρ ∧ #↥(⋃ i, (S i).imgY s hs) = ρ)
    (hvert : ∀ t, #↥(⋃ i, Set.range ((S i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((S i).intoY.onVertex t)) < κ) :
    ∃ C : LiftCube D PX PY h HX HY A κ,
      (∀ t, Set.range (C.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t)) ∧
      (∀ t, Set.range (C.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) ∧
      C.rho = ρ ∧
      ∀ s (hs : s ∈ L), C.imgX s hs = (⋃ i, (S i).imgX s hs) ∧
        C.imgY s hs = ⋃ i, (S i).imgY s hs := by
  sorry

end
end AEC
