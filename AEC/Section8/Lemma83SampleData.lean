module

public import AEC.Section8.Lemma83SampleLikeY

@[expose] public section

/-!
# Lemma 8.3, stage 0: the sample as explicit data

Paper (proof of Lemma 8.3, "Bounded horizontal arity"): "Take an actual sample homogeneous at these
arities, with a horizontal index set containing an order copy of H. ... Choose the sample with order
saturation above λ." The sample is chosen before, and independently of, the template piece that
is matched into it (the arity `q` bounds the width of the tested list; `lam` is the size of the
input level), so every later stage needs its data as explicit arguments. `RetSampleLikeQ` hides
that data in an existential; `SampleData83` names it, together with the homogeneity of the
horizontal index set, the order saturation of `J` and of the strip `W`, and the closedness of the
sample's level.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **The stage-0 sample of Lemma 8.3, as data.** A homogeneous sample `S` (size above `lam`,
colors `c` through arity `q`) of the template colors, realized by a ret-admitted structure `N`
(`pairMAdmittedS3`) with base bundles `base`, whose ret-sample-like witnesses are exposed:
the marked pair `M` at a closed tail level, the base order `J ↪o Jp`, the identification
`g : N ≃ F(Jp)`, the `X`-copy `eX : F(J) ≅ M.X`, the embedding `F : M.Y → F(Jp)`, the Cor 6.16
retraction family `R` with bijective codes into `J`, and the saturation of `J` and of the strip
`W = Jp ∖ emb[J]` above `lam`. -/
structure SampleData83 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m) (q : ℕ)
    (lam : Cardinal.{u}) : Type (u + 1) where
  S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3)
  hom : Hull83.Homog S q c
  size : lam < #S.α
  /-- The horizontal index set is a well-order (a long ordinal-indexed sequence). -/
  wf : WellFoundedLT S.α
  N : Type u
  [str : (LS83.pairLangM3 P.E Pr.n).Structure N]
  adm : pairMAdmittedS3 P Pr N
  base : S.α → Fin 3 → N
  base_inj : ∀ i, Function.Injective fun a => base a i
  col_eq : ∀ (m : ℕ) (s : Finset S.α) (hs : s.card = m),
    S.col m s = Hull83.tpCode (Hull83.bundleOf base s hs)
  M : MarkedPair K oneVertexShape P.scheme Pr
  J : Type u
  Jp : Type u
  [ordJ : LinearOrder J]
  [neJ : Nonempty J]
  [ordJp : LinearOrder Jp]
  [neJp : Nonempty Jp]
  emb : J ↪o Jp
  g : N ≃ (P.E.obj Jp).carrier
  eX : Language.Embedding K.τ (P.E.obj J).carrier
    ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier
  F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
    (P.E.obj Jp).carrier
  R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl
  code : R.index → (P.E.obj J).carrier
  eX_surj : Function.Surjective eX
  F_inj : Function.Injective F
  eX_strong : K.Strong eX
  F_strong : K.Strong F
  F_incl : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x
  code_bij : Function.Bijective code
  mu_aleph0 : ℵ₀ ≤ M.μ
  chart_X : ∀ x, chartXM P.E Pr.n x ↔ ∃ j, P.E.skeleton (emb j) = g x
  X_closed : ∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N),
    (∀ i, g (x i) ∈ Set.range (P.E.map emb)) →
      g (xFun P.E Pr.n f x) ∈ Set.range (P.E.map emb)
  X_inter : ∀ (T : Set (P.E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
    (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
      g (xFun P.E Pr.n f x) ∈ T) →
    T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T))
  ret_eval : ∀ (i : R.index) (y : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
    g (Structure.funMap (retM3 P.E Pr.n) ![g.symm (P.E.map emb (code i)), g.symm (F y)]) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))
  Y_closed : ∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
    (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F
  /-- The chart order of the `X`-chart points of `N`: `chartLt` is the order of `J` read through
  `g` and `emb`. -/
  chart_lt : ∀ x y, chartLtXM P.E Pr.n x y ↔
    ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y
  /-- The `X`-language labels of `N` act on `X`-chart points as the labels of `E(J⁺)`. -/
  X_lab : ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
    (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
      g (xFun P.E Pr.n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)
  mu_closed : M.μ ∈ infra_78_closedTail P ∩ infra_615_closed P
  /-- The strip `W`, the convex complement of `emb[J]` in `Jp`. -/
  W : Set Jp
  W_convex : IsConvexRegion W
  W_cover : ∀ y, y ∈ Set.range emb ∨ y ∈ W
  W_disj : Disjoint (Set.range emb) W
  J_sat : OrderSat83.OrderSaturated lam J
  W_sat : OrderSat83.OrderSaturated lam W
  /-- The strip carries an increasing copy of `J` (the increasing distinguished `W`-sequence). -/
  W_seq : J ↪o Jp
  W_seq_mem : ∀ j, W_seq j ∈ W
  /-- The strip sits in a genuine gap of `J` (paper: "Insert into `J` a fresh convex strip"): a cut
  `(A, Aᶜ)` of `J`, `A` without maximum and `Aᶜ` without minimum, with `emb[A] < W < emb[Aᶜ]`. -/
  W_gap : ∃ A : Set J, OrderSat83.IsGap lam A ∧
    ∀ y ∈ W, (∀ a ∈ A, emb a < y) ∧ ∀ b, b ∉ A → y < emb b
  /-- The base order `Z` of the `Y`-chart (`Y_H ≃ F(Z_H)`) and the identification `ι : F(Z) ≅ M.Y`. -/
  Z : Type u
  [ordZ : LinearOrder Z]
  [neZ : Nonempty Z]
  ιY : (P.E.obj Z).carrier ≃[K.τ] ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
  /-- The `Y`-chart points of `N` are the points `F(ι(skeleton z))` (in `F[M.Y]`). -/
  chart_Y : ∀ x, chartYM P.E Pr.n x ↔ ∃ z, F (ιY (P.E.skeleton z)) = g x
  /-- The `Y`-chart order is the order of `Z` read through `ι` and `F`. -/
  chart_ltY : ∀ x y, chartLtYM P.E Pr.n x y ↔
    ∃ z z', z < z' ∧ F (ιY (P.E.skeleton z)) = g x ∧ F (ιY (P.E.skeleton z')) = g y
  /-- The `Y`-language labels of `N` act on `Y`-chart-valued tuples as the labels of `E(Z)`. -/
  Y_lab : ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N) (z : Fin m → (P.E.obj Z).carrier),
    (∀ i, g (y i) = F (ιY (z i))) →
      g (yFun P.E Pr.n (Sum.inr (Sum.inl (Sum.inl a))) y) = F (ιY (Lab83.labFun a z))
  /-- **The sample is expanded by the mark** (paper: "Expand a sample by sorts for the orders and
  charts, chart evaluation maps, the inclusions, and the mark"): the mark constants of `N` are read
  by `g` as `F ∘ markY M`. -/
  mark_val : ∀ i : Fin Pr.n, g (yFun P.E Pr.n (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
    (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0) = F (markY M i)
  /-- The `L`-chart points (sort `2`) of `N` are all skeleton points of `E(J⁺)`. -/
  chart_L : ∀ x, chartLM P.E Pr.n x ↔ ∃ j, P.E.skeleton j = g x
  /-- The `L`-chart order is the order of `J⁺`. -/
  chart_ltL : ∀ x y, chartLtLM P.E Pr.n x y ↔
    ∃ j j', j < j' ∧ P.E.skeleton j = g x ∧ P.E.skeleton j' = g y
  /-- The `L`-coordinate functions give the chosen representation positions. -/
  L_rep : ∀ (i : ℕ) (x : N), g (lRepFun P.E Pr.n i x) =
    Lab83.repFun (OrderIso.refl Jp).toOrderEmbedding i (g x)
  /-- The `L`-labels act as the labels of `E(J⁺)`. -/
  L_lab : ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
    g (lLabFun P.E Pr.n a y) = Lab83.labFun a (g ∘ y)

attribute [instance] SampleData83.str SampleData83.ordJ SampleData83.neJ SampleData83.ordJp
  SampleData83.neJp SampleData83.ordZ SampleData83.neZ

namespace SampleData83

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m} {q : ℕ}
  {lam : Cardinal.{u}}


end SampleData83


end AEC
