module

public import AEC.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:76
- step: whose proper-face maps are the restrictions of the given prescription
- excerpt: Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the given prescription.

Restricting the prescription h to the subcubes, using h_t[U_t⁻] = U_t⁺ (Lemma 14.2(3), aec.tex 5216).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_restrict {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (hpt : h.IsPointed PX PY) (C : LiftCube D PX PY h HX HY A κ) :
    ∃ h' : PrescribedBoundaryIso K C.UX C.UY, h'.IsPointed C.PUX C.PUY ∧
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
        C.intoY.onVertex s (h'.onFace s hs x) = h.onFace s hs (C.intoX.onVertex s x) := by
  sorry

end
end AEC
