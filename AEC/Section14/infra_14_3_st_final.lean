module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:100
- step: Finally take the unions over i < δ.
- excerpt: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems. The union of the $ f_{i} $ is an onto isomorphism of the tops with every prescribed restriction.

Final union (aec.tex 5284): a directed family of stages whose subsystems cover every vertex of both systems ("these unions are the two original systems") gives the top isomorphism as the union of the stage maps. REPAIR OF STUB DECOMPOSITION (Dec 15): the covering hypotheses were for the tops only, which does not give the proper-face restrictions (a point of a proper vertex need not come from a stage's vertex there); restated to every vertex, as the paper says.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_final {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (I : Type u) [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hdir : ∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k))
    (hcovX : ∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x)
    (hcovY : ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y) :
    BoundaryExtendsToTop PX PY h := by
  sorry

end
end AEC
