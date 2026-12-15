module

public import AEC.Section11.infra_11_11_fl_indep_insert

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4454
- step: from a family of more than ℵ₀ tuples of which, over every finite set of points, all but ℵ₀ are points outside its relative closure, choose m of them, avoiding a countable set of indices, that are distinct and independent over D_s.
- excerpt: aec.tex 4454 "Choose the family longer than the union of these finitely many exceptional sets. One approximating tuple (a_1, ..., a_m) is independent modulo D_s(X)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Choice of a common good index set (aec.tex 4454). REPAIR OF ENGLISH PROOF: the `m` entries are
chosen one at a time, each a point outside the relative closure of the earlier ones, rather than
as one approximating tuple of a jointly fresh `m`-tuple (see HOLES-NOTES "infra_11_11_fl_approx
split"). -/
theorem infra_11_11_fl_choose (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (s : Finset (Fin n)) {I : Type u} (r : I → (X.vertex s).carrier) (hI : ℵ₀ < #I)
    (B : Set I) (hB : #B ≤ ℵ₀)
    (hgood : ∀ A : Set (X.vertex s).carrier, A.Finite → A ⊆ X.inP s →
      #{i : I // ¬ (r i ∈ X.inP s ∧
        ¬ InClosure (X.indep s) (A ∪ RelativeSpan K X s) (r i))} ≤ ℵ₀)
    (m : ℕ) :
    ∃ g : Fin m → I, (∀ k, g k ∉ B) ∧ Function.Injective (fun k => r (g k)) ∧
      X.IndepOver s (Set.range (fun k => r (g k))) := by
  sorry

end
end AEC
