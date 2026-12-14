module

public import AEC.Section9.AxisDeletion

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: AEC/Section9/text.md:66
- step: Next apply an earlier projection P: $ C_{n} → C_{k} $ to both layers of (X ≤ Y, b).
- excerpt: Next apply an earlier projection P: $ C_{n} → C_{k} $ to both layers of (X ≤ Y, b). The
  marginal of b over P X is the required type, by Proposition 9.1. We must verify all-domination of
  P Y over P X + b. ... The projected pair is thus all-dominated as required. ... Composing
  elementary axis deletions proves the assertion for every $ P_{s}. $
- note: the inductive step for the elementary axis deletions. The deletions of the axes of
  `C₁ = C₀^b` (over `C₀`) give, at sufficiently closed levels of the next increment
  `C₂ = C₁^b`, the deletions of the old axes of `C₂` (over `C₁`): delete the axis in both layers
  of the axis pair of an object of `C₂` and cover the projected marked pair by the increment
  `C₀ → C₁`. The levels are fixed before `C₂` is built (text.md:4, "imposed for each fixed finite
  iteration depth").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

open CubeScheme in
/-- **Theorem 9.3, deleting an old axis.** If every axis of `C₁ = C₀^b` has an elementary
deletion onto `C₀`, then at sufficiently closed levels every old axis of the next increment
`C₂ = C₁^b` has an elementary deletion onto `C₁`. -/
theorem infra_9_3_deletion_succ [CategoricalUnbounded K] {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} {n : ℕ} {L : Type u}
    {C₀ : CubeScheme K n} {C₁ : CubeScheme K (n + 1)}
    {p₀ : StationaryPrescription K _ C₀.W} {p₁ : StationaryPrescription K _ C₁.W}
    (marked₀ : C₀.IsMarked) (it₀ : IteratedIncrement W r n C₀ p₀)
    (marked₁ : C₁.IsMarked) (it₁ : IteratedIncrement W r (n + 1) C₁ p₁)
    (step₀ : Increment C₀ C₁ p₀) (lift₀ : step₀.lower.toSchemeProjection.LiftsPrescription p₁ p₀)
    (kd₀ : MarkKinds C₀ (L ⊕ ULift.{u} ℕ)) (hkd₀ : MarkKinds.LabelDetermined kd₀)
    (del : ∀ i : Fin (n + 1), AxisDeletion C₁ C₀ i p₁ p₀ (kindSucc step₀ kd₀) kd₀) :
    ∃ T, EligibleSubclass C₁.W.eligible T ∧
      ∀ (C₂ : CubeScheme K (n + 2)) (p₂ : StationaryPrescription K _ C₂.W)
        (step₁ : Increment C₁ C₂ p₁), C₂.IsMarked → IteratedIncrement W r (n + 2) C₂ p₂ →
        step₁.lower.toSchemeProjection.LiftsPrescription p₂ p₁ → C₂.W.eligible ⊆ T →
        ∀ i : Fin (n + 1), Nonempty (AxisDeletion C₂ C₁ i.castSucc p₂ p₁
          (kindSucc step₁ (kindSucc step₀ kd₀)) (kindSucc step₀ kd₀)) := by
  /- Proof notes (plan R2–R10, text.md 66–84).
     * Objects: for `A ∈ C₂`, apply `del i` to both layers of the axis pair
       `(step₁.axis A).pair` (`L A ≤ U A`, `b`). The mark `b` lies at the root
       (`assignment_vertex_empty`), which is retained. Its marginal over `P (L A)` is
       `p₀.assign` by forward type projection (`sameGaloisType_toProj`) and `(del i).lifts`.
       All-domination of `P (U A)` over `P (L A) + b`: by contradiction, using the nonisolation
       alternative of Proposition 7.3 on `C₀`, Corollary 9.2 for `del i`, free extension
       (Theorem 6.10), restriction/transitivity of tied freeness, Proposition 9.1 for `del i`,
       and the same-level Lemma 7.2 (`infra_72_tied_of_isolated_scheme`). Then `step₀.covers`
       gives the `C₁` object.
     * Arrows: `step₁.arrows.mp`, `(del i).arr` on both layers, `MarkedArrow.inverse`,
       `Increment.glue_permitted`, `verticalComm_of_markedArrow`.
     * Comparison: same-level reflection through the projected pair's relative isolation and
       exact type correspondence, then `comparison_of_iso_lifting`-style transfer of levels.
     * Lifts: the cover's marked arrow, `CommutesWithIso`, Proposition 9.1 injectivity for
       `step₀.lower`.
     * Marks: the cover's `markMap` and the layer deletions' marks; kinds via `kindSucc_*`.
     * `T`: the tails of Proposition 9.1 / Corollary 9.2 for every `del i` and `step₀.lower`,
       of Proposition 7.3 and Theorem 6.10 on `C₀`, of Lemma 8.2 on `C₁`, intersected
       (`EligibleSubclass.inter`). -/
  sorry

end
end AEC
