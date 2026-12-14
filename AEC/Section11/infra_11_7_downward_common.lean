module

public import AEC.Section11.infra_11_7_downward
public import AEC.Section4.ClosedLevels

/-!
- result: Proposition 11.7, comparisons between small subobjects (Stage B7, consumer form)
- source: `AEC/Section11/text.md:122`, `126`
- excerpt: "Transport through a presentation of an arbitrary large object gives mixed
  containment; coherence supplies comparisons between such subobjects." ... "Two such sections
  are contained in a common small section by mixed downward closure, and coherence gives its
  arrows, so the comparison is well defined."

These are consequences of `GLPreScheme.mixed_downward` and `GLPreScheme.coherent`; they add no
hypothesis.
- `GLPreScheme.comparison`: a subobject whose image lies in the image of another maps into it
  by a permitted arrow commuting with the two inclusions. The vertex maps are the factors
  through the injective inclusion; they are strong by the coherence clause of the AEC, and the
  arrow is permitted by Lemma 11.5 (`GLPreScheme.coherent`).
- `GLPreScheme.common_section`: two small subobjects of an object, and `ν` further
  occurrences, lie in one subobject of level `ν`, with permitted comparison arrows.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

namespace GLPreScheme

variable (P : GLPreScheme D n L)

/-- **Coherence supplies comparisons** (`text.md:122`). -/
theorem comparison {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {hρ : ρ ∈ P.eligible} {X : P.Object μ hμ} {Y : P.Object ν hν} {Z : P.Object ρ hρ}
    (xz : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hρ Z))
    (yz : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hρ Z))
    (hxz : P.permitted X Z xz) (hyz : P.permitted Y Z yz)
    (himg : ∀ v (x : ((P.asSystem hμ X).obj v).carrier),
      ∃ y, yz.onVertex v y = xz.onVertex v x) :
    ∃ xy : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y),
      P.permitted X Y xy ∧ SystemArrow.comp xy yz = xz := by
  let jv v := factorEmbedding (xz.onVertex v) (yz.onVertex v) (himg v)
  have hj v x : yz.onVertex v (jv v x) = xz.onVertex v x := factorEmbedding_apply _ _ _ _
  let xy : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y) :=
    { onVertex := jv
      onVertex_strong := fun v =>
        strong_factorEmbedding _ _ (xz.onVertex_strong v) (yz.onVertex_strong v) _
      comm := by
        intro a b hab
        ext x
        apply (yz.onVertex b).injective
        simpa only [FirstOrder.Language.Embedding.comp_apply, hj] using
          (DFunLike.congr_fun (xz.comm hab) x).trans
            ((congrArg ((P.asSystem hρ Z).edge hab) (hj a x).symm).trans
              (DFunLike.congr_fun (yz.comm hab) (jv a x)).symm) }
  have hc v : (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v :=
    factorEmbedding_comp _ _ _
  exact ⟨xy, P.coherent xy xz yz hxz hyz hc, SystemArrow.ext hc⟩

/-- An object of level `μ` has `μ` occurrences. -/
theorem mk_occurrence {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (X : P.Object μ hμ) :
    #(Occurrence K (glShape n) (P.asSystem hμ X)) = μ := by
  have hinf : ℵ₀ ≤ μ := P.eligible_infinite μ hμ
  have hV : ∀ v : (glShape.{u} n).Vertex, #((P.asSystem hμ X).obj v).carrier = μ :=
    fun v => P.vertex_card hμ X v.down
  have hfin : #((glShape.{u} n).Vertex) ≤ ℵ₀ :=
    (@Cardinal.lt_aleph0_of_finite _ (glShape.{u} n).vertexFinite).le
  have hne : #((glShape.{u} n).Vertex) ≠ 0 := Cardinal.mk_ne_zero_iff.mpr ⟨⟨∅⟩⟩
  change #(Σ v : (glShape.{u} n).Vertex, ((P.asSystem hμ X).obj v).carrier) = μ
  rw [Cardinal.mk_sigma, show (fun v : (glShape.{u} n).Vertex =>
    #((P.asSystem hμ X).obj v).carrier) = fun _ => μ from funext hV, Cardinal.sum_const']
  exact le_antisymm (Cardinal.mul_le_of_le hinf (hfin.trans hinf) le_rfl)
    (Cardinal.le_mul_left hne)

end GLPreScheme

/-- **A common small section** (`text.md:126`: "Two such sections are contained in a common
small section by mixed downward closure, and coherence gives its arrows"). Above the
threshold of `GLPreScheme.mixed_downward`, two subobjects of levels at most `ν` of an object
of level `μ ≥ ν`, together with at most `ν` further occurrences, lie in one subobject of
level `ν`, and the two given subobjects map into it by permitted arrows commuting with the
inclusions. -/
theorem GLPreScheme.common_section (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) :
    ∃ b : Cardinal.{u}, ∀ {μ ν ν₁ ν₂ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
      (hν : ν ∈ P.eligible) (hν₁ : ν₁ ∈ P.eligible) (hν₂ : ν₂ ∈ P.eligible)
      (X : P.Object μ hμ) (Y₁ : P.Object ν₁ hν₁) (Y₂ : P.Object ν₂ hν₂)
      (f₁ : SystemArrow K (glShape n) (P.asSystem hν₁ Y₁) (P.asSystem hμ X))
      (f₂ : SystemArrow K (glShape n) (P.asSystem hν₂ Y₂) (P.asSystem hμ X))
      (ι : Type u) (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      P.permitted Y₁ X f₁ → P.permitted Y₂ X f₂ →
      b ≤ ν → ν₁ ≤ ν → ν₂ ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ (Y : P.Object ν hν)
        (f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X))
        (g₁ : SystemArrow K (glShape n) (P.asSystem hν₁ Y₁) (P.asSystem hν Y))
        (g₂ : SystemArrow K (glShape n) (P.asSystem hν₂ Y₂) (P.asSystem hν Y)),
        P.permitted Y X f ∧ P.permitted Y₁ Y g₁ ∧ P.permitted Y₂ Y g₂ ∧
        SystemArrow.comp g₁ f = f₁ ∧ SystemArrow.comp g₂ f = f₂ ∧
        ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩ := by
  obtain ⟨b, hb⟩ := GLPreScheme.mixed_downward K D hD hD0 hls0 hL T hcat P hPT
  refine ⟨b, fun {μ ν ν₁ ν₂} hμ hν hν₁ hν₂ X Y₁ Y₂ f₁ f₂ ι occ hf₁ hf₂ hbν h₁ h₂ hνμ hι => ?_⟩
  have hinf : ℵ₀ ≤ ν := P.eligible_infinite ν hν
  let Idx : Type u := (Occurrence K (glShape n) (P.asSystem hν₁ Y₁) ⊕
    Occurrence K (glShape n) (P.asSystem hν₂ Y₂)) ⊕ ι
  let occ' : Idx → Occurrence K (glShape n) (P.asSystem hμ X) :=
    Sum.elim (Sum.elim (fun y => ⟨y.1, f₁.onVertex y.1 y.2⟩)
      (fun y => ⟨y.1, f₂.onVertex y.1 y.2⟩)) occ
  have hIdx : #Idx ≤ ν := by
    change #((Occurrence K (glShape n) (P.asSystem hν₁ Y₁) ⊕
      Occurrence K (glShape n) (P.asSystem hν₂ Y₂)) ⊕ ι) ≤ ν
    rw [Cardinal.mk_sum, Cardinal.mk_sum, P.mk_occurrence hν₁ Y₁, P.mk_occurrence hν₂ Y₂]
    simp only [Cardinal.lift_id, Cardinal.lift_add]
    exact Cardinal.add_le_of_le hinf (Cardinal.add_le_of_le hinf h₁ h₂) hι
  obtain ⟨Y, f, hf, hcov⟩ := hb hμ hν X Idx occ' hbν hνμ hIdx
  have himg₁ : ∀ v (x : ((P.asSystem hν₁ Y₁).obj v).carrier),
      ∃ y, f.onVertex v y = f₁.onVertex v x := by
    intro v x
    obtain ⟨⟨w, y⟩, he⟩ := hcov (Sum.inl (Sum.inl ⟨v, x⟩))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  have himg₂ : ∀ v (x : ((P.asSystem hν₂ Y₂).obj v).carrier),
      ∃ y, f.onVertex v y = f₂.onVertex v x := by
    intro v x
    obtain ⟨⟨w, y⟩, he⟩ := hcov (Sum.inl (Sum.inr ⟨v, x⟩))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  obtain ⟨g₁, hg₁, hc₁⟩ := P.comparison f₁ f hf₁ hf himg₁
  obtain ⟨g₂, hg₂, hc₂⟩ := P.comparison f₂ f hf₂ hf himg₂
  exact ⟨Y, f, g₁, g₂, hf, hg₁, hg₂, hc₁, hc₂, fun i => hcov (Sum.inr i)⟩

end
end AEC
