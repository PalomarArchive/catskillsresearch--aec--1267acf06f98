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

## Proof fidelity

In the paired proof of Lemma 9.5 and Theorem 9.6, the deviation is in
**Lemma 9.5's type claim**.
The [paper](AEC/Section9/text.md) grows a single level-μ accumulator across
the return tree. In [the Lean proof](AEC/Section9/ReturnTreeBuild.lean),
`liftBase` supplies one fixed host at a larger eligible level ν. Corollary 6.7
embeds each enlarged level-μ piece there over its predecessor. The common
boundary test at the first split still separates any two distinct leaves;
Lemma 6.1 counts their orbits in the host at ν. The larger host is constructed,
not assumed. Neither theorem's hypotheses or conclusion change, and this is
not a verification of the paper's particular single-accumulator construction.
See the [note accompanying Lemma 9.5](AEC/Section9/Lemma_9.5.md).

Lemma 9.7 has a separate proof-route deviation. The Lean proof uses the
Lemma 9.5 boundary type claim with two level-`ν` sections over a common base
to obtain the fixing-list conclusion; it does not reconstruct the second
binary tree and support-closure argument in the manuscript. The statement
and hypotheses are unchanged. This is a dependency-fidelity disclosure, not
an additional Palomar comparison target.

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
