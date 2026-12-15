module

public import AEC.Section11.Theorem119

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: the first assertion with a root isomorphism gives categoricity of G_L at the level.
- excerpt: aec.tex 4413 "In particular G_L is categorical at these levels."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). The chosen nonroot pieces of two systems uniform at μ both have cardinality μ, so bijections between them exist.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_categorical (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) {n : ℕ} {L : Set (Finset (Fin n))} {μ : Cardinal.{u}}
    (h1 : ClassifyExtend D n L μ)
    (hroot : ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
      X.UniformAt μ → Y.UniformAt μ →
      ∃ e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier,
        ∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a) :
    GLCategoricalAt D n L μ := by
  sorry

end
end AEC
