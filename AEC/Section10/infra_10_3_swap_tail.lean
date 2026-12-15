module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3963
- step: symmetry for the last two entries: if `y` is freely realized over the earlier entries `l`, and `z` is outside a size-λ₀ model holding the copy of M₀, `l` and `y`, then `y` is outside some size-λ₀ model holding the copy of M₀, `l` and `z` (in an amalgam with the section).
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the only non-formal content of `infra_10_3_sem_perm_swap`. Open: it is the binary symmetry clause of Proposition 6.12 (with associativity, to pass the earlier entries `l`), proved in the single-model scheme (`proposition_6_12`, clauses 3 and 4, AEC/Section6/ProductTied.lean). It does not follow from the fields of `MinimalData` with `RealizesStrong` alone: those give one Galois type for each nonalgebraic extension of p₀ over each size-λ₀ model (`unique_ext`), but the witnessing model for `z` need not contain the witnessing model for `y`, so comparing the two orders needs Proposition 6.12's independence of choices and symmetry. Bridge plan (to be split once its statements are fixed): (a) code the section and the copy of M₀ as level-λ₀ objects of `(singleModelData_of_categorical K).scheme` (`SMObject.ofModel`, λ₀ eligible by `hD0`; tuples by `pointsOver`); (b) Proposition 10.2's last sentence, "This extension is its free lift": a realization of p₀ outside a size-λ₀ model is a tied free lift of p₀ (`IsTiedFreeMixed`), by Lemma 10.1 and `unique_ext`; (c) the two configurations are tied products `(tp(l) ⊗ p₀) ⊗ p₀` (`IsProductTied`); (d) clauses 3 and 4 of `proposition_6_12` at level λ₀ (`lamClosed_wide_lt` places λ₀ in its tail for σ = ℵ₀) give the same Galois type with the last two coordinates exchanged; (e) a tied product realizes the swapped configuration (Lemma 10.1), and the Galois identification gives the amalgam with the section.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_tail (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (l : List S.carrier) (y z : S.carrier),
      K.Mem S → K.Strong fS → Model.card S = D.lam0 →
      D.SemProductIn S fS (l ++ [y]) → D.realizes S fS z →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ w ∈ (l ++ [y]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h z) →
      ∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ w ∈ (l ++ [z]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h y := by
  sorry

end
end AEC
