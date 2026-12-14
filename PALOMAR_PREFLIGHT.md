# Palomar registration: eventual categoricity

The [conclusion of Section 14](AEC/Section14/text.md) proves the two main
theorems announced in Section 1. These are the only
[comparison targets](comparator.json):

| Declaration | Claim |
| --- | --- |
| `AEC.theorem_1_2` | Uniform eventual categoricity: for each infinite LS bound, one threshold works for every AEC with that bound. Categoricity anywhere at or above the threshold gives categoricity everywhere at or above it. |
| `AEC.theorem_1_3` | Qualitative eventual categoricity: an AEC categorical in unboundedly many cardinals is categorical on a tail. This includes existence, not just uniqueness, at each cardinal on the tail. |

Following the `goubault-larrecq-2-1` layout, [Challenge.lean](Challenge.lean)
imports only Mathlib and fixes the definitions in the two statements: the
language, bundled models and their cardinalities, ordinal chains and their
unions, the AEC structure, LS bounds, categoricity, the uniform threshold,
unbounded categoricity and categoricity on a tail. These are concrete
declarations, **not** fillable `definition_names`. Only the two theorem
proofs are holes in the challenge. [Solution.lean](Solution.lean) imports the
[actual results](AEC/Section1/Results.lean). Theorem 14.5 supplies 1.3, and
Proposition 2.3 gives 1.2 from 1.3; neither is an additional registration target.

## Statement fidelity

The following entries record statement-level differences and explicit domain
restrictions in the Lean formalization:

| Result | Lean status relative to the paper |
| --- | --- |
| Theorem 9.3 | The [retained-object theorem](AEC/Section9/infra_9_3_retained.lean) proves the same-level object, face isomorphism and mark correspondences for every order-preserving choice of axes. Bounded diagram comparison, including mixed levels, is proved for each [elementary deletion](AEC/Section9/infra_9_3_deletion_succ.lean); the object theorem does not state it for arbitrary composites. The [Section 9 proof note](AEC/Section9/text.md) distinguishes the isolating-fragment argument from the manuscript's approximation lists. |
| Lemma 9.5 and Theorem 9.6 | The explicit `IteratedIncrement` witness unpacks the paper's construction of `C_n`. The explicit `PreservesMarks` condition unpacks Definition 9.4, where boundary face maps are arrows in projected marked schemes. These are faithful encodings, not additional English hypotheses. |
| Lemma 9.7 and Theorem 9.8 | The same `C_n` witness and boundary-occurrence representation make the intended objects explicit. For Theorem 9.8, `PreservesMarks` is already part of the paper's boundary-isomorphism definition; Lean spells it out because `BoundaryMap` alone records only compatible strong face maps. |
| Proposition 10.6 | The named scheme represents exactly the strong pointed copies with one fixed full enumeration diagram (`PointedCopies.RealizesDiagram`). This restores the restriction already present in the English statement; the former unrestricted representation clause was too broad. The legacy `MinimalData.Delta` invariant, constructed as `True`, is not used as evidence of that full diagram. |
| Proposition 10.7 | Proved with no added hypothesis. The converse follows the paper: the copies and the test `Z` lie in a section of size λ₀, the Definition 7.10 witnessing chain is built for the points of the copies, and local character is applied to `tp(Z/A_θ)`. An earlier Lean statement also placed `Z` inside `A_θ`; that extra clause is removed. The final step uses symmetry, associativity and independence of choices of the product in Proposition 6.12 where the paper cites its base-change identity; the model-level product clauses of Definition 10.3 are connected to Section 6 free lifts by a proved bridge (`infra_10_7_free_point`). |
| Lemma 10.8 | Proved with no added hypothesis. The abstract prescription predicate of the earlier Lean statement, which could ignore the names, is replaced by the explicit majority rule `MajorityPrescribed` on queries of arity at most τ over a Lemma 6.9 approximation list; τ = g(ℵ₀) + LS(K) is part of the conclusion. Clause (1) now also asserts that every prescribed realization is nonalgebraic, and its uniqueness no longer assumes nonalgebraicity; the identifying maps are strong and land at `B`'s level. Clause (2)'s free lifting is stated as restriction along name-preserving maps together with query matching over the names. |

Earlier generic Lean formulations of Lemmas 9.5 and 9.7 and Theorem 9.8 used arbitrary `FaceFamily`s and are refuted by the repository's counterexamples; they were not faithful encodings of the paper's `C_n`. The former Theorem 9.6 formulation also omitted whole-cube arrow permission and admitted the degenerate completion `K* = K`; it has been replaced. These rejected formulations are not the current claims or the English paper statements.

## Proof fidelity

In the paired proof of Lemma 9.5 and Theorem 9.6, the deviation is in
**Lemma 9.5's type claim**.
The [paper](AEC/Section9/text.md) grows a single level-μ accumulator across
the return tree. In [the Lean proof](AEC/Section9/ReturnTreeBuild.lean),
`liftBase` supplies one fixed host at a larger eligible level ν. Corollary 6.7
embeds each enlarged level-μ piece there over its predecessor. The common
boundary test at the first split still separates any two distinct leaves;
Lemma 6.1 counts their orbits in the host at ν. The larger host is constructed,
not assumed. This changes the proof route, not the paper's statement, and is
not a verification of the paper's particular single-accumulator construction.
See the [note accompanying Lemma 9.5](AEC/Section9/Lemma_9.5.md).

Lemma 9.7 has a separate proof-route deviation. The Lean proof uses the
Lemma 9.5 boundary type claim with two level-`ν` sections over a common base
to obtain the fixing-list conclusion; it does not reconstruct the second
binary tree and support-closure argument in the manuscript. The statement
is faithful to the paper's `C_n` setting; the explicit construction witness
unpacks that setting rather than extending the claim to arbitrary face
families. This is a dependency-fidelity disclosure, not an additional
Palomar comparison target.

The [Proposition 10.6 construction](AEC/Section10/infra_10_6_scheme.lean)
chooses a strong placement of the base enumeration and applies Proposition 5.7
with fixed supporting positions, as in the paper. Its Section 11 zero-axis
caller now uses the model-level product and bounded-testing arguments over
the actual pointed base; it does not assume that every strong copy belongs
to the one named-diagram class. See the
[Section 10 formalization note](AEC/Section10/text.md#102-pointed-levels-and-change-of-base).

## Validation

Build the two modules and inspect the **solution**, not the challenge:

```sh
lake build Challenge Solution
printf 'import Solution\n#print axioms AEC.theorem_1_2\n#print axioms AEC.theorem_1_3\n' | lake env lean --stdin
```

Both solution theorems currently depend transitively on `sorryAx`, which is
not on the comparator allowlist. A successful Lake build alone does not
validate the proofs; registration requires Palomar Comparator to accept both
targets on the submitted revision.

The completed `AEC.infra_10_6_scheme` and assembled `AEC.proposition_10_6`,
and the assembled `AEC.lemma_10_8`, have been checked separately with
`#print axioms`: each depends only on `propext`, `Classical.choice`, and
`Quot.sound`. This local completion does
not remove the remaining proof holes elsewhere in the solution.
