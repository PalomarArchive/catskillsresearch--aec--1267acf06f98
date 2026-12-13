# Theorem 9.8

Theorem 9.8 (Exact boundary lifting). For each finite $n$, at further sufficiently closed levels every boundary isomorphism $h : \partial J \to \partial K$ between $C_n$-objects at the same level extends to an isomorphism $J \simeq K$ onto the given target. All the prescribed marks and bounded named data are preserved.

**Formalization note.** Lean explicitly supplies the iterated-construction witness for $C_n$ and requires `BoundaryMap.PreservesMarks`. These match Theorem 9.3 and Definition 9.4: a boundary isomorphism there consists of isomorphisms in the projected marked schemes, while the Lean `BoundaryMap` type records only compatible strong face maps. Thus mark preservation is an explicit encoding of the English definition, not an additional hypothesis. The earlier Lean claim for arbitrary face families was false already at dimension zero and was not the paper's theorem.

The proof follows the paper: condition (BF), the fixing data of Lemma 9.7, the isomorphism $H$ and $\alpha = (\partial H)^{-1} h$, the completion $K^{\ast}$ of Theorem 9.6 with Proposition 6.3 on the boundary sorts of $K$, and the alternating countable union.

**[Results.lean](Results.lean)**

@import "Results.lean"
