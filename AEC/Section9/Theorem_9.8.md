# Theorem 9.8

Theorem 9.8 (Exact boundary lifting). For each finite $n$, at further sufficiently closed levels every boundary isomorphism $h : \partial J \to \partial K$ between $C_n$-objects at the same level extends to an isomorphism $J \simeq K$ onto the given target. All the prescribed marks and bounded named data are preserved.

**Formalization note.** Definition 9.4 takes a boundary isomorphism to be a family of
isomorphisms of the projected marked schemes. The Lean type `BoundaryMap` records only the
compatible strong face maps, so the statement carries this as the explicit clause
`BoundaryMap.PreservesMarks`. The clause is necessary: any isomorphism of the marked scheme
extending $h$ forces it. The proof follows the paper: condition (BF), the fixing data of
Lemma 9.7, the isomorphism $H$ and $\alpha = (\partial H)^{-1} h$, the completion $K^{\ast}$ of
Theorem 9.6 with Proposition 6.3 on the boundary sorts of $K$, and the alternating countable
union.

**[Results.lean](Results.lean)**

@import "Results.lean"
