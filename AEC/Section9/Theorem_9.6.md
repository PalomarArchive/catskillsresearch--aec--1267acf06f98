# Theorem 9.6

Theorem 9.6 (Amalgamated boundary completion). For each finite $n$, at sufficiently closed levels the following holds. If $J$ and $K$ are $C_n$-objects at the same level and $h : \partial J \to \partial K$ is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the second restricts to the composite of $h$ with the first on every proper projection. The extension is in the same scheme and at the same level. No assertion about completion between distinct levels is needed here.

**Formalization note.** Lean explicitly supplies the iterated-construction witness for $C_n$ and the mark-preservation condition on boundary maps. These unpack the construction specified by Theorem 9.3 and Definition 9.4, whose face maps are arrows in projected marked schemes. The conclusion uses permitted arrows of the whole cube, including its top, as stated. An earlier Lean encoding used arbitrary face families and only boundary-level arrows, allowing the degenerate choice $K^\ast=K$; that encoding was not a formalization of this theorem and has been replaced. The larger ambient object described under Lemma 9.5 occurs only in that lemma's proof and is not the target of this completion.

**[Results.lean](Results.lean)**

@import "Results.lean"
