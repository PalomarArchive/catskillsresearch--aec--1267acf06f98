module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4716
- step: (t2a) the union of a coherent family of isomorphisms between two directed unions: if the k-th isomorphisms commute with the inclusions, they have a common extension, an isomorphism of the unions (well defined by injectivity and commutation, onto because every element of the second union comes from some level).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit_face {τ : Tau.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
    {A B : I → Model τ} {U V : Model τ}
    (incA : ∀ i j : I, i ≤ j → (A i).carrier ↪[τ] (A j).carrier)
    (incB : ∀ i j : I, i ≤ j → (B i).carrier ↪[τ] (B j).carrier)
    (gA : ∀ k, (A k).carrier ↪[τ] U.carrier) (gB : ∀ k, (B k).carrier ↪[τ] V.carrier)
    (hgA : ∀ i j (h : i ≤ j) x, gA j (incA i j h x) = gA i x)
    (hgB : ∀ i j (h : i ≤ j) x, gB j (incB i j h x) = gB i x)
    (covA : ∀ y, ∃ k x, gA k x = y) (covB : ∀ y, ∃ k x, gB k x = y)
    (e : ∀ k, (A k).carrier ≃[τ] (B k).carrier)
    (he : ∀ i j (h : i ≤ j) x, e j (incA i j h x) = incB i j h (e i x)) :
    ∃ E : U.carrier ≃[τ] V.carrier, ∀ k x, E (gA k x) = gB k (e k x) := by
  sorry

end
end AEC
