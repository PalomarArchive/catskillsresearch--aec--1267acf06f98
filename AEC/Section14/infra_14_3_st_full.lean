module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:72
- step: compatible full system isomorphisms f_i; every proper-face restriction of f_i is the given h_t
- excerpt: and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃ U_{i^{+}}. $ Every proper-face restriction of $ f_{i} $ is the given $ h_{t} $ on that subface.

The full system isomorphism of a stage: its top map together with the restrictions of h on the proper faces, commuting with all inclusions (aec.tex 5256).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_full {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (hpt : h.IsPointed PX PY) (S : LiftStage D PX PY h HX HY A κ) :
    ∃ φ : ∀ s, (S.UX.vertex s).carrier ≃[K.τ] (S.UY.vertex s).carrier,
      (∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (S.UX.vertex s).carrier),
        S.intoY.onVertex s (φ s x) = h.onFace s hs (S.intoX.onVertex s x)) ∧
      φ Finset.univ = S.top ∧
      (∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (S.UX.vertex s).carrier),
        φ t (S.UX.le hst x) = S.UY.le hst (φ s x)) ∧
      ∀ s a, φ s (S.PUX.copy s a) = S.PUY.copy s a := by
  sorry

end
end AEC
