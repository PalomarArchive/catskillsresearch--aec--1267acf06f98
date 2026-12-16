## Cycle 116 — natDiag_block (Lemma 4.6 for a scheme) decomposition (Dec 2, 2026)

Correction to Cycle 115: `diagram_count_bound` alone cannot replace Lemma 4.5 in Lemma 4.6. Its bound B depends
on the arity, and the divider parameters are part of the arity (|Node χ| ≤ χ), so the tree size would have to
be chosen after B. The paper's scheme version of Lemma 4.5 is the first sentence of Lemma 6.1 (aec.tex 2578):
"If χ > b + σ and χ^σ = χ, then, at every sufficiently closed level greater than χ, there are at most χ
diagrams of σ-tuples over a fixed parameter tuple of length at most χ. Moreover, natural diagrams are
unchanged by simultaneous disjoint block transpositions". For a natural presentation it follows from
naturality (Def 5.2(3), 2112: "On term lists diagrams are natural: they depend only on labels and the order
and equality pattern of all positions used"). Over a well-order a position's comparisons with a parameter
support S are fixed by the least point of S above it, so there are at most χ^σ = χ patterns. Any object at
the level is isomorphic to a well-ordered presentation (2112: "Consequently all objects at any one eligible
level are isomorphic"). Stubs:
- natDiag_param_count_wo: the pattern count over a well-order, then natDiag_pattern;
- param_count: Lemma 6.1, first sentence, in N(M) at level κ > χ (iso to N(κ.ord.ToType), terms by
  realize_surjective);
- natDiag_of_repeatsAlong: the orbit argument of 1826 (port of sameNaturalDiagram_of_repeatsAlong);
- natDiag_block: assembly with the generic BlockRegions.interchange.repeatsAlong.
