module

public import AEC.Section12.ResultsSupport
public import AEC.Section6.Results

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: aec.tex:4756
- step: support closure (Lemma 6.14) in J*: a bounded S ⊆ J \ V containing the old supports such that any ≤ χ positions of J \ V move into S over ≤ χ positions of S and over T*, with their side of V.
- excerpt: aec.tex 4756 "By Lemma 6.14, there is a bounded S ⊆ J \ V containing the supports of the fixed old entries and the point such that the following holds. Given a list Q of at most χ positions in J \ V and at most χ positions R in S, one can move Q to a list in S, preserving all order comparisons and equalities relative to R and T*, as well as its side of V."; 4758 "the witnesses can be chosen through χ⁺ stages inside a set of size at most 2^λ".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data. The side of V is passed to Lemma 6.14 as a colour on J* (below V, in V, above V, outside J), which plays the role of the paper's convex hull of V in J*.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_ab_close {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
    (incl : J ↪o Jstar) {V : Set J} (hV : V.OrdConnected) (χ lam : Cardinal.{u})
    (hχ : aleph0 ≤ χ) (hlam : χ ≤ lam) {τ : Type u} (Tstar : τ → Jstar) (hτ : #τ ≤ lam)
    (S0 : Set J) (hS0 : #S0 ≤ lam) (hS0V : ∀ x ∈ S0, x ∉ V) :
    ∃ S : Set J, S0 ⊆ S ∧ (∀ x ∈ S, x ∉ V) ∧ #S ≤ (2 : Cardinal.{u}) ^ lam ∧
      ∀ {ι : Type u} (_hι : #ι ≤ χ) (p : ι → J), (∀ i, p i ∈ S) →
        ∀ {ρ : Type u} (_hρ : #ρ ≤ χ) (q : ρ → J), (∀ i, q i ∉ V) →
          ∃ q' : ρ → J, (∀ i, q' i ∈ S) ∧
            SameOrderDiagram (Sum.elim (Sum.elim (fun i => incl (p i)) Tstar) (fun i => incl (q i)))
              (Sum.elim (Sum.elim (fun i => incl (p i)) Tstar) (fun i => incl (q' i))) ∧
            ∀ i, ((∀ w ∈ V, q i < w) ↔ (∀ w ∈ V, q' i < w)) := by
  sorry

end
end AEC
