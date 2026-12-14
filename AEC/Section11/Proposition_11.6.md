# Proposition 11.6

Proposition 11.6 (Tiled presentations). Let $L$ be admissible and let $\mu$ be sufficiently large for the pointed pregeometry and the no-proper-pair conclusion. The order template $E$ gives a presentation in $G_L$ as follows. Choose a fixed initial order carrying the whole enumeration of $M_0$. For each active label $t$, choose a tile Tt, preceded by a buffer Bt, and concatenate these finitely many pairs after the initial order, in any fixed order. Every tile and buffer is a dense linear order without endpoints of size $\mu$. In vertex $s$ retain the initial order, all buffers, and just the tiles with labels $t \subseteq s$. These presentations have the following properties.

1. Each active relative piece has rank $\mu$.

2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data, induce arrows, including between different eligible levels.

3. A presentation has an extension by an arrow gaining $\mu$ independent complementary coordinates at every active label simultaneously.

4. Tiles may be chosen with $\mu$ pairwise disjoint convex substrips, each of size $\mu$. Further insertions of such substrips preserve the preceding assertions and the naturalness of the underlying $K$-diagrams. No categoricity assumption about $G_L$ is used here.

**Lean proof of (1).** [The rank proof](infra_11_6_rank.lean) adds one position at a time to the active tile, keeping every buffer and proper lower vertex. The new skeleton entry makes the model inclusion proper; Corollary 10.10 supplies a new point of the geometry. [Relative closedness of the old point image](TiledRank.lean) makes these points independent over the lower span. This proves the lower bound for any relative basis, including at the root and at singular $\mu$, without assuming a uniform presentation.

**Lean proof of the presentation.** [The presentation proof](infra_11_6_presents.lean) builds [the tiled system](TiledSystem.lean) from the vertices $X_s = E(I_s)$ with their point matroids from Theorem 10.5. Before any system is assembled, each piece $H_s$ is chosen as a basis of $P(X_s)$ over the closure of the proper lower point sets. A finite move of tile positions into the preceding buffers carries finitely many points into one vertex $X_s$: points of vertices below $s$ stay fixed, the others land in proper lower point sets of $s$, and joint independence is preserved and reflected. The move makes distinct pieces disjoint, since $H_s$ avoids the relative span. Strong induction on finite families makes the pieces jointly independent, and strong induction on labels shows that every $P(X_t)$ is spanned by the pieces below $t$. The vertices have size $\mu$ because they contain all buffers, and (1) gives each piece rank $\mu$, so the presentation is uniform at $\mu$.

**[Results.lean](Results.lean)**

@import "Results.lean"
