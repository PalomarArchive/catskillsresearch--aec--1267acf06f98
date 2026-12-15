module

public import AEC.Section14.LiftStage
public import AEC.Section11.Lemma115

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:82
- step: Add a new last axis k. Regard U_i± → U_{i+1}± as the two layers of systems with active labels L'.
- excerpt: Add a new last axis k. Regard $ U_{i^{±}} → U_{i+1^{±}} $ as the two layers of systems with active labels L' = L ∪ {s ∪ {k}: s ∈ Q}. The old pieces have their previous cardinalities and the additional pieces all have cardinality χ. These are valid decompositions: the old and added coordinate sets are disjoint subsets of the fixed global basis, and their unions span the new vertices.

Adding an axis to a pointed system along an arrow with complementary pieces, without a uniform level (aec.tex 5268; the converse direction of Lemma 11.5, aec.tex 4372, `Lemma115Glue`, whose proof `glued` does not use uniformity except for the piece ranks). The piece ranks of the glued system are the old piece sizes at old labels and the complement sizes at new labels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L)
    (hQu : UpwardClosed L Q)
    (X0 Y0 : GeometricSystem K n L) (P0 : X0.IsPointed D) (P1 : Y0.IsPointed D)
    (f : GeometricArrow K X0 Y0) (hfP : f.IsPointed P0 P1)
    (C : ∀ s, s ∈ L → Set (Y0.vertex s).carrier) (hC : IsPieceExtension f C)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) :
    ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) (PZ : Z.IsPointed D)
      (a : ∀ s, (X0.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
      (b : ∀ s, (Y0.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
      (∀ {s t} (hst : s ⊆ t) x, a t (X0.le hst x) = Z.le (castUp_mono hst) (a s x)) ∧
      (∀ {s t} (hst : s ⊆ t) y, b t (Y0.le hst y) = Z.le (withLast_mono hst) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x)) ∧
      (∀ s c, a s (P0.copy s c) = PZ.copy (castUp n s) c) ∧
      (∀ s c, b s (P1.copy s c) = PZ.copy (withLast n s) c) ∧
      (∀ s (hs : s ∈ L),
        Z.pieceRank (castUp n s) (castUp_mem_extendFamily hs) = #(X0.piece s hs)) ∧
      ∀ s (hs : s ∈ L) (hq : s ∈ Q),
        Z.pieceRank (withLast n s) (withLast_mem_extendFamily hq) = #(C s hs) := by
  sorry

end
end AEC
