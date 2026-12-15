module

public import AEC.Section12.ResultsSupport
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4680
- step: top label inactive: every vertex is the vertex at its largest active lower label, contained in the largest active label u, so the prescribed map at u gives all comparisons.
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): inactive-top case of `infra_12_3_above` (aec.tex 4680), as for `infra_12_2_succ_inactive`. Proof route: Corollary 10.10 (`infra_12_2_inactive_bij`) makes `X_{a(s)} → X_s` and `X_u → X_top` bijective above its threshold; every occurrence is moved to `X_u` along these bijections, the prescribed maps commute with the inclusions, and the bounded diagram is carried by the strong isomorphism `h_u` and by the strong inclusions into the tops.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : Finset.univ ∉ L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
  sorry

end
end AEC
