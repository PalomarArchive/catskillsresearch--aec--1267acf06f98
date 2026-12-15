module

public import AEC.Section10.MinimalData

/-!
# Products of copies of the minimal type (Definition 10.3)

- result: Definition 10.3 (products of copies of p₀)
- source: aec.tex:3961
- step: definition: a finite ordered list of points is independent when its type over M₀ is the product of the corresponding copies of p₀, built as in Proposition 6.12.
- excerpt: aec.tex 3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $."; 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."; 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."
- note: INTERPRETATION (Dec 15). The product `tp(xs/M₀) ⊗ p₀` is built as Proposition 6.12 builds `p ⊗ q`: the entries `xs` lie in a model `B ≥ M₀` of size λ₀ and the new entry realizes `p₀^B`, the free lift, which by Proposition 10.2 is the unique nonalgebraic extension of `p₀` over `B`, i.e. it realizes `p₀` outside `B`. "Computed in such a section" and "an identification of two copies of that type is witnessed in an amalgam" (aec.tex 3963, 3967) are read as: the configuration is placed by a strong map `h` into an amalgam `W` holding `B`. A singleton product is a realization of `p₀` (the type of one copy). This replaces the placeholder of `infra_10_2_product` (only lists of length at most one), which did not express Definition 10.3: under it no pair is independent, the `noPairs` counterexample of `AEC.Audit.lemma_10_4_false`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 10.3** (products of copies of `p₀`), by Proposition 6.12's construction. -/
inductive MinimalData.SemProduct {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) :
    List M.carrier → Prop
  | nil : D.SemProduct M f []
  | single (a : M.carrier) : D.realizes M f a → D.SemProduct M f [a]
  | snoc (xs : List M.carrier) (x : M.carrier) : D.SemProduct M f xs → D.realizes M f x →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ M.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ y ∈ xs, ∃ d, dW d = h y) ∧ ∀ d, dW d ≠ h x) →
      D.SemProduct M f (xs ++ [x])

/-- Realization of `p₀` is invariant under strong maps: a strong map over the copy of `M₀` preserves
and reflects it (aec.tex 3963 "The embeddings into that section preserve their types over
$ M_{0}.$ ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite
independence"; 3963 "These definitions do not depend on the section"). -/
def MinimalData.RealizesStrong {K : AbstractElementaryClass.{u}} (D : MinimalData K) : Prop :=
  ∀ (M N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier) (a : M.carrier),
    K.Mem M → K.Mem N → K.Strong f → K.Strong g →
    (D.realizes M f a ↔ D.realizes N (g.comp f) (g a))

namespace MinimalData.SemProduct

variable {K : AbstractElementaryClass.{u}} (D : MinimalData K)

/-- A singleton product is a realization of `p₀`. -/
theorem singleton_iff (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (a : M.carrier) : D.SemProduct M f [a] ↔ D.realizes M f a := by
  constructor
  · intro h
    generalize hl : [a] = l at h
    cases h with
    | nil => cases hl
    | single b hb =>
      cases hl
      exact hb
    | snoc xs x _ hx _ =>
      rcases xs with _ | ⟨y, ys⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hl
        exact hl ▸ hx
      · simp at hl
  · exact single a

end MinimalData.SemProduct

end
end AEC
