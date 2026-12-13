module

public import AEC.Section9.CubeChainKinds
public import AEC.Section9.FaceRestrict

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: AEC/Section9/text.md:62
- step: For s ⊆ {1,..., n}, retaining the axes in s in their induced order gives a projection
  $ P_{s}: C_{n} \longrightarrow C_{|s|}. $ Every such projection takes objects and arrows to
  objects and arrows, including mixed arrows, ...
- excerpt: Next apply an earlier projection P: $ C_{n} → C_{k} $ to both layers of (X ≤ Y, b). The
  marginal of b over P X is the required type, by Proposition 9.1. We must verify all-domination of
  P Y over P X + b. ... The projected pair is thus all-dominated as required. ... Composing
  elementary axis deletions proves the assertion for every $ P_{s}. $
- note: the object part of the retained-axis projections, for one compatible sequence
  `C_0, C_1, …` (`CubeChain`). Retaining the axes listed by `u` gives a `C_m` object, at the same
  level, whose faces are the retained faces of `X` and whose marks are the marks of `X` located in
  the retained face, with the vertex read through `u` and the same kind. This is the clause recorded
  as a gap in `PALOMAR_PREFLIGHT.md` (Theorem 9.3).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- **Theorem 9.3, retained axes (objects).** Retaining the axes listed by `u` takes a `C_n`
object to a `C_m` object at the same level. Its faces are the retained faces of `X`. Its marks
are the marks of `X` located in the retained face, with the vertex read through `u` and the same
kind (a root name, or the same component of an axis mark). -/
theorem infra_9_3_retained_objects [CategoricalUnbounded K] {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} (ch : CubeChain W r) {m n : ℕ} (u : Fin m ↪o Fin n)
    {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C n).W.eligible} (X : (ch.C n).W.Object μ hμ) :
    ∃ (hμ' : μ ∈ (ch.C m).W.eligible) (Y : (ch.C m).W.Object μ hμ')
      (ι : ((ch.C m).faces hμ' Y).FaceIso (((ch.C n).faces hμ X).restrict u)),
      (∀ i, ∃ j, ch.kind n X j = ch.kind m Y i ∧
        CubeScheme.occOf ((ch.C n).markData.dat X j) =
          ⟨u '' (CubeScheme.occOf ((ch.C m).markData.dat Y i)).1,
            ι.on _ (CubeScheme.occOf ((ch.C m).markData.dat Y i)).2⟩) ∧
      (∀ j, (CubeScheme.occOf ((ch.C n).markData.dat X j)).1 ⊆ u '' Set.univ →
        ∃ i, ch.kind m Y i = ch.kind n X j ∧
          u '' (CubeScheme.occOf ((ch.C m).markData.dat Y i)).1 =
            (CubeScheme.occOf ((ch.C n).markData.dat X j)).1) := by
  /- Proof notes for a later attempt (text.md 62–84).
     * Induct on the number of deleted axes ("Composing elementary axis deletions"). Forgetting
       the newest axis is the lower layer `(ch.step k).lower` (`Layer`, with its comparison
       `lower_comparison`); its marks are the lower marks `mark_lower`, with the same kinds
       (`CubeChain.kind_lower`). This case is already formalized (`IteratedIncrement.lean`).
     * Deleting an earlier axis `i < k` of `C_{k+1} = (C_k)^b`: apply the projection
       `P : C_k → C_{k-1}` deleting `i` (induction) to both layers of the marked pair
       `(L A ≤ U A, b)` (`AxisMark.pair`). The marginal of `b` over `P (L A)` is the prescribed
       type by Proposition 9.1 (`SchemeProjection.LiftsPrescription`). All-domination of
       `P (U A)` over `P (L A) + b` uses the nonisolation alternative of Proposition 7.3,
       Corollary 9.2 (placing the enlarged parameter object inside the projection of an extension),
       free extension, the exact type correspondence, and Lemma 7.2. The projected pair is then a
       marked pair of `C_{k-1}`; `Increment.covers` of `C_k = (C_{k-1})^b` gives an object of
       `C_k` and a marked isomorphism onto it, hence the face isomorphism `ι`.
     * The marks: the projected pair's marks are the projected layer marks and the same mark `b`,
       so kinds are preserved (`kind_lower`, `kind_upper`, `kind_axis`), and the marks of `X` in the
       retained face are exactly the images (`CubeChain.mark_ext`). -/
  sorry

end
end AEC
