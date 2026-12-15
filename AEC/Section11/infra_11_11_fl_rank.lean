module

public import AEC.Section11.Lemma114

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4648
- step: rank: |c|+1 distinct coordinates independent over D_s(V) cannot all lie in cl(c ∪ D_s(V)).
- excerpt: aec.tex 4656 "The latter flat has relative rank at most |c|, whereas the tuple has relative rank m > |c|. This contradiction proves that the free lift is fresh."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: the point matroid of the vertex contracted by D_s(V) (IsPointed.mat, indepOver_iff); an independent set inside the closure of c has at most |c| elements.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The relative-rank contradiction (aec.tex 4656). -/
theorem infra_11_11_fl_rank (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {V : GeometricSystem K n L} (PV : V.IsPointed D)
    (s : Finset (Fin n)) (j : ℕ) (c : Fin j → (V.vertex s).carrier)
    (a : Fin (j + 1) → (V.vertex s).carrier) (hinj : Function.Injective a)
    (hind : V.IndepOver s (Set.range a))
    (hcl : ∀ i, InClosure (V.indep s) (Set.range c ∪ RelativeSpan K V s) (a i)) : False := by
  sorry

end
end AEC
