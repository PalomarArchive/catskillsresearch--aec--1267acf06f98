module

public import AEC.Section12.ResultsSupport

/-!
# The match invariant (15) of Theorem 12.2's active step

- result: Theorem 12.2 (Exact geometric boundary lifting), the match invariant (15)
- source: aec.tex:4774
- step: definition: a bounded tuple match a⁻ ↦ a⁺ of the tops satisfies (15) when D^K(a⁻, b) = D^K(a⁺, h(b)) for every bounded occurrence-tagged boundary list b.
- excerpt: aec.tex 4774–4776 "Construct nested bounded tuple matches in alternating directions. The invariant for a match a⁻ ↦ a⁺ is D^K(a⁻, b) = D^K(a⁺, h(b)) for every bounded occurrence-tagged b in B⁻. (15) It includes the equality comparisons needed for a partial injection, and initially holds with the empty tuple by Lemma 12.3."
- note: INTERPRETATION (Dec 15): an occurrence-tagged boundary list is indexed as in Lemma 12.3 (`occ i = ⟨s, x⟩`, x in the proper face s, read in the top through `X.le`), and h(b) is computed facewise by `h.onFace` (the union h of the compatible face maps, 4768); "bounded" is `#(α ⊕ γ) < µ` for the joint list, and the K-diagram is `SD.same` at every infinite bound σ of the list length, exactly as in Lemma 12.3's conclusion.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The match invariant (15)** (aec.tex 4774): the match `a ↦ b` of tuples of the two tops has
the same joint K-diagram as its image together with every bounded occurrence-tagged boundary
list and the facewise image of that list. -/
def BoundaryMatch {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) {α : Type u} (a : α → (X.vertex Finset.univ).carrier)
    (b : α → (Y.vertex Finset.univ).carrier) : Prop :=
  ∀ {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.1).carrier),
    #(α ⊕ γ) < μ →
    ∀ (σ : Cardinal.{u}) (hσ : #(α ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
      (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
      (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
      SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
        (Sum.elim a (fun i => X.le (Finset.subset_univ _) (occ i).2))
        (Sum.elim b (fun i => Y.le (Finset.subset_univ _)
          (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))

end
end AEC
