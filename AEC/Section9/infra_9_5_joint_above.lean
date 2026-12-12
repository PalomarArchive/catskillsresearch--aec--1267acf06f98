module

public import AEC.Section9.ResultsSupport

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary)
- source: AEC/Section9/text.md:90
- step: At the levels used for $C_n$, every boundary map between two $n$-axis objects at the same level preserves all bounded $C_n$-diagrams on their boundary unions.
- excerpt: This includes joint diagrams of entries from different faces and all equality information on their actual overlaps.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 9.5, joint form (hole tip).** `C_n` is the output of the iterated construction
(`CubeScheme.IteratedIncrement`), the boundary map consists of compatible strong face maps
preserving the marks at proper vertices (`BoundaryMap.PreservesMarks`, Definition 9.4 with the
Section 9 arrow convention), and a bounded list of tagged boundary elements (entries from
different proper faces, possibly overlapping in a containing vertex) has the same `C_n`-diagram
as its image.

Proof notes:
* The paper proves this jointly with Theorem 9.6 by induction on `n`: the step at `m + 1` uses
  completion (Theorem 9.6) at `m` only, and Theorem 9.6 at `m + 1` uses this lemma at `m + 1`.
  A Lean proof should therefore prove a conjunction by induction on the `IteratedIncrement`
  witness rather than calling `infra_9_6_above` at the same `n`.
* Proved base cases (no threshold needed): `n = 0` is `lemma_9_5_joint_fin_zero`; `n = 1` is
  `infra_9_5_joint_one` (file `infra_9_5_joint_one.lean`), via the increment's
  `lower_comparison`, the induced lower arrow `Layer.lowerSystemArrow`, and `C_0` having no marks.
  Completion at `n = 0` is `infra_9_6_zero`.
* Successor (`n = m + 1`, `m ≥ 1`), lower layer: done in `MarkLayout.lean`
  (`fid_96_mark_placement`). `Increment` now fixes `D.markData` as the layer marks plus the axis
  mark at their own vertices, and `Increment.lower_permitted` makes the induced lower arrow
  `C_m`-permitted from `PreservesMarks`. Lower-layer lists then go through `lower_comparison` and
  `diagram_preserved` exactly as in `infra_9_5_joint_one`. `Increment.upper_preservesMarks`
  gives the induction hypothesis's mark clause for the upper boundary map. Lists meeting the
  upper layer, and joint lists, still need the paper's return-tree argument.
* Successor: the return-tree / orbit-counting argument (aec.tex, after Theorem 9.6) with branch
  worlds in `C_m`, then the pair-diagram comparison (Lemma 7.2 / 6.10 / 8.2).
* Without `PreservesMarks` the statement is false: moving the newest mark on its singleton face
  (vector spaces, `b ↦ 2b`) changes the diagram. -/
theorem infra_9_5_joint_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n) (hC : C.IsMarked) {B : SingleModelData K}
    {r : StationaryPrescription K _ B.scheme} {p : StationaryPrescription K _ C.W}
    (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), h.PreservesMarks C →
        ∀ {α : Type u} (xs : α → BoundaryElt (C.faces _ J)), #α < μ →
          C.W.DiagramEq (X := J) (Y := Kf)
            (fun i => C.boundaryOcc J (xs i).1.1 (xs i).2)
            (fun i => C.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2)) := by
  sorry

end
end AEC
