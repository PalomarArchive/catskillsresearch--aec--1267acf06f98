# Lemma 9.5

Lemma 9.5 (Joint diagrams on the boundary). At the levels used for $C_n$, every boundary map between two $n$-axis objects at the same level preserves all bounded $C_n$-diagrams on their boundary unions. This includes joint diagrams of entries from different faces and all equality information on their actual overlaps.

**Formalization note (return tree in the joint proof with Theorem 9.6).**
Lean explicitly supplies the iterated marked increment witness for $C_n$ and requires boundary maps to preserve proper-face marks. These unpack the construction of $C_n$ and Definition 9.4, where face maps are arrows in projected marked schemes; they are not extra English hypotheses.

For the type claim, the paper processes the nodes successively in one growing accumulator at the working level. Lean instead chooses a single object at a strictly larger eligible level. Corollary 6.7 embeds each enlarged accumulator piece, still of the original size, into that object over its predecessor. Only the boundary maps into the pieces must remain coherent at a split. Thus leaves that first diverge there still disagree over the same boundary test, and Lemma 6.1 bounds their orbits in the larger object. This changes the proof route, not the paper's statement: in particular, the completion promised by Theorem 9.6 is still at the original level.

**[Results.lean](Results.lean)**

@import "Results.lean"
