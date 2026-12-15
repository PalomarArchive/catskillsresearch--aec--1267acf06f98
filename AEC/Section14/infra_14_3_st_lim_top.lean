module

public import AEC.Section14.LiftStage
public import AEC.Section2.ChainLift
public import AEC.Section4.ClosedLevels

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:90
- step: put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these unions, with its required face restrictions.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. The maps are coherent, so $ f_{i} $ is an onto isomorphism between these unions, with its required face restrictions.

Given a cube whose vertex ranges are the unions of the ranges of a chain of stages, the union of the stage top maps is a pointed isomorphism of its tops with the required face restrictions, extending every stage (aec.tex 5272, corrected against source/eventual.pdf). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_top {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (C : LiftCube D PX PY h HX HY A κ)
    (hrX : ∀ t, Set.range (C.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t))
    (hrY : ∀ t, Set.range (C.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) :
    ∃ T : LiftStage D PX PY h HX HY A κ, T.toLiftCube = C ∧ ∀ i, (S i).Le T := by
  sorry

end
end AEC
