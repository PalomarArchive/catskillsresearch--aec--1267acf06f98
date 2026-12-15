module

public import AEC.Section14.LiftStage
public import AEC.Section12.SplitLastAxis

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:88
- step: Prescribe the boundary maps of these enlarged shapes by f_i on the entire old cube and by the given h_t on every enlarged proper face of the new cube.
- excerpt: Prescribe the boundary maps of these enlarged shapes by $ f_{i} $ on the entire old cube and by the given $ h_{t} $ on every enlarged proper face of the new cube. They commute on all indicated subfaces: on an old proper face the two prescriptions already agree by the invariant for $ f_{i}. $

A full isomorphism of the lower layers and an isomorphism of the proper upper faces, commuting with the inclusions and the layer maps, form a prescribed boundary isomorphism of the shape L' (aec.tex 5270). Every proper face of the n+1 axes is an old label castUp s (any s, including the old top) or a new label withLast s with s proper.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_layer_bdry {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} {n : ℕ} {L Q : Set (Finset (Fin n))}
    {Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q)} (PZ : Z.IsPointed D) (PZ' : Z'.IsPointed D)
    (φ : ∀ s : Finset (Fin n), (Z.vertex (castUp n s)).carrier ≃[K.τ] (Z'.vertex (castUp n s)).carrier)
    (ψ : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (Z.vertex (withLast n s)).carrier ≃[K.τ] (Z'.vertex (withLast n s)).carrier)
    (hφ : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) x,
      φ t (Z.le (castUp_mono hst) x) = Z'.le (castUp_mono hst) (φ s x))
    (hψ : ∀ {s t : Finset (Fin n)} (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (hst : s ⊆ t) x,
      ψ t ht (Z.le (withLast_mono hst) x) = Z'.le (withLast_mono hst) (ψ s hs x))
    (hφψ : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      ψ s hs (Z.le (castUp_subset_withLast s) x) = Z'.le (castUp_subset_withLast s) (φ s x))
    (hφp : ∀ s a, φ s (PZ.copy (castUp n s) a) = PZ'.copy (castUp n s) a)
    (hψp : ∀ s (hs : s ≠ Finset.univ) a, ψ s hs (PZ.copy (withLast n s) a) = PZ'.copy (withLast n s) a) :
    ∃ H : PrescribedBoundaryIso K Z Z', H.IsPointed PZ PZ' ∧
      (∀ s x, H.onFace (castUp n s) (castUp_ne_univ s) x = φ s x) ∧
      ∀ s (hs : s ≠ Finset.univ) x, H.onFace (withLast n s) (withLast_ne_univ hs) x = ψ s hs x := by
  sorry

end
end AEC
