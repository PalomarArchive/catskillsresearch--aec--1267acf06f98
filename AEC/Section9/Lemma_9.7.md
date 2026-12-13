# Lemma 9.7

Lemma 9.7 (Fixed parameters for a boundary test function). Fix $n < \omega$. At further sufficiently closed levels, let $J \in C_n$, let $z$ be a bounded tuple of $J$, and let $\sigma$ be a bounded infinite test arity. There is a bounded list $a$ in $\partial J$ such that every boundary automorphism $\alpha$ fixing $a$ pointwise satisfies

$$
D_J(z, u) = D_J(z, \alpha(u))
$$

for every boundary tuple $u$ of length at most $\sigma$.

A boundary automorphism means a compatible family of isomorphisms of all proper projections; a full automorphism of $J$ is not assumed.

**Formalization note.** Lean proves the fixing-list conclusion by choosing a
smaller object containing the given tuple, taking two sections over that
object for the test and its image, and applying the type claim from Lemma 9.5
to the resulting boundary map. It then transports the diagram comparison back
to $J$. This does not reproduce the second binary-tree and support-closure
argument in the paper's proof. The statement and its hypotheses are unchanged.

**[Results.lean](Results.lean)**

@import "Results.lean"
