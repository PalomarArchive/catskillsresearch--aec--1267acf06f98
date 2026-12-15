module

public import AEC.Section12.infra_12_3_tree_limit_face

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4716
- step: (t2b) the union of the boundary maps: for a coherent chain of boundary isomorphisms b_k : Z_k ≅ W_k (proper faces) commuting with the inclusions, and unions U of the Z_k and V of the W_k (covered by the images), there is a prescribed boundary isomorphism U ≅ V extending every b_k (face by face from (t2a); strong as an isomorphism out of a member of K; commuting with the face inclusions because each b_k does).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit_bunion (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))} {I : Type u} [LinearOrder I] [Nonempty I]
    {Z W : I → GeometricSystem K n L} {U V : GeometricSystem K n L}
    (incZ : ∀ i j : I, i ≤ j → GeometricArrow K (Z i) (Z j))
    (incW : ∀ i j : I, i ≤ j → GeometricArrow K (W i) (W j))
    (gZ : ∀ k, GeometricArrow K (Z k) U) (gW : ∀ k, GeometricArrow K (W k) V)
    (hgZ : ∀ i j (h : i ≤ j) t x, (gZ j).onVertex t ((incZ i j h).onVertex t x) = (gZ i).onVertex t x)
    (hgW : ∀ i j (h : i ≤ j) t x, (gW j).onVertex t ((incW i j h).onVertex t x) = (gW i).onVertex t x)
    (covZ : ∀ t (y : (U.vertex t).carrier), ∃ k x, (gZ k).onVertex t x = y)
    (covW : ∀ t (y : (V.vertex t).carrier), ∃ k x, (gW k).onVertex t x = y)
    (b : ∀ k, PrescribedBoundaryIso K (Z k) (W k))
    (hb : ∀ i j (h : i ≤ j) (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      (b j).onFace s hs ((incZ i j h).onVertex s x) = (incW i j h).onVertex s ((b i).onFace s hs x)) :
    ∃ B : PrescribedBoundaryIso K U V, ∀ k (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      B.onFace s hs ((gZ k).onVertex s x) = (gW k).onVertex s ((b k).onFace s hs x) := by
  sorry

end
end AEC
