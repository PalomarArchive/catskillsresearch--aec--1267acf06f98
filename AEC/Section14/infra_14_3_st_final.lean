module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:104
- step: Finally take the unions over i < δ.
- excerpt: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems. The union of the $ f_{i} $ is an onto isomorphism of the tops with every prescribed restriction.

Final union (aec.tex 5284): a directed family of stages whose subsystems cover both tops gives the top isomorphism as the union of the stage maps.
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
    (hcovX : ∀ x : (X.vertex Finset.univ).carrier, ∃ i y, (S i).intoX.onVertex Finset.univ y = x)
    (hcovY : ∀ y : (Y.vertex Finset.univ).carrier, ∃ i z, (S i).intoY.onVertex Finset.univ z = y) :
    BoundaryExtendsToTop PX PY h := by
  sorry

end
end AEC
