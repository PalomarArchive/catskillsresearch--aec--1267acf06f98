module

public import AEC.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: aec.tex:4740
- step: the frozen record: a set-sized copy (on a fixed set of size ζ) of an ordered set X ⊇ supports with its old positions, their colours and both candidate lists.
- excerpt: aec.tex 4740 "Also freeze the following record: which positions of F are old, the tile label and rational coordinate of each old position in an exceptional fiber, the exceptional-fiber grouping, the labels and supporting lists of both candidates and c, and all order comparisons and equalities among these positions. ... Up to renaming the other positions on a set of size at most ζ, these records form a set."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; generic in the base order; the tile labels are recorded as colours.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_freeze {lab : Type u} {arity : lab → ℕ} {I L α : Type u} [LinearOrder I]
    [LinearOrder L] {ζ : Cardinal.{u}} {m : ℕ} (hζ : aleph0 ≤ ζ) (hα : #α ≤ ζ) (e : I ↪o L)
    (κ : I → Fin m) (z z' : α → SupportTerm lab arity L) (X : Set L)
    (hX : tupleSupport z ∪ tupleSupport z' ⊆ X) (hXc : #X ≤ ζ) :
    ∃ (F : CFrozen lab arity ζ m) (ιT : ↥F.F.T ↪o L) (ε : α ≃ ↥F.F.A),
      Set.range ιT = X ∧ (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) ∧
      (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) ∧
      (∀ a, SupportTerm.along ιT (F.F.z (ε a)) = z a) ∧
      ∀ a, SupportTerm.along ιT (F.F.z' (ε a)) = z' a := by
  sorry

end
end AEC
