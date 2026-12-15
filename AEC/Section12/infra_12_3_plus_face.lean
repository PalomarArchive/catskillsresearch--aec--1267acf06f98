module

public import AEC.Section12.UpperTree
public import AEC.Section12.ResultsSupport
public import AEC.Section12.StepOfShape
public import AEC.Section11.infra_11_5_restrict_systems
public import AEC.Section11.Results

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: aec.tex:4714
- step: (d1) the lift at one proper face s of the plus child: given coherent pointed strong maps Y_t ≃ R'_t on the faces t ⊊ s extending b along the two steps, restrict both steps to the axes of s, glue each into an (|s|+1)-axis system (Lemma 11.5), and lift the induced boundary prescription by the induction hypothesis (|s|+1 ≤ m axes); its upper vertex gives Y_s ≃ R'_s.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex. This supplies the map at s, whether that vertex is active or repeated from a smaller active one. The resulting family is the required plus boundary map."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_plus` (split into the single-face lift, the induction over faces, and the assembly); no hypothesis beyond `infra_12_3_up_plus`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_plus_face (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
    (hup : UpwardClosed L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ {C Y R R' : GeometricSystem K m L} (PC : C.IsPointed D) (PY : Y.IsPointed D)
        (PR : R.IsPointed D) (PR' : R'.IsPointed D), C.UniformAt μ → Y.UniformAt μ →
        R.UniformAt μ → R'.UniformAt μ →
        ∀ (i : GeometricArrow K C Y), i.IsPointed PC PY → i.IsStepOfShape Q μ →
        ∀ (r : GeometricArrow K R R'), r.IsPointed PR PR' → r.IsStepOfShape Q μ →
        ∀ (b : PrescribedBoundaryIso K C R), b.IsPointed PC PR →
        ∀ (s : Finset (Fin m)) (hs : s ≠ Finset.univ)
          (β : ∀ t, t ⊂ s → (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier),
          (∀ t ht, K.Strong (β t ht).toEmbedding) →
          (∀ t ht (a : D.M0.carrier), β t ht (PY.copy t a) = PR'.copy t a) →
          (∀ t ht (htu : t ≠ Finset.univ) (x : (C.vertex t).carrier),
            β t ht (i.onVertex t x) = r.onVertex t (b.onFace t htu x)) →
          (∀ t t' (ht : t ⊂ s) (ht' : t' ⊂ s) (htt : t ⊆ t') (y : (Y.vertex t).carrier),
            β t' ht' (Y.le htt y) = R'.le htt (β t ht y)) →
          ∃ βs : (Y.vertex s).carrier ≃[K.τ] (R'.vertex s).carrier,
            K.Strong βs.toEmbedding ∧ (∀ a : D.M0.carrier, βs (PY.copy s a) = PR'.copy s a) ∧
            (∀ x : (C.vertex s).carrier, βs (i.onVertex s x) = r.onVertex s (b.onFace s hs x)) ∧
            ∀ t (ht : t ⊂ s) (y : (Y.vertex t).carrier),
              βs (Y.le ht.subset y) = R'.le ht.subset (β t ht y) := by
  sorry

end
end AEC
