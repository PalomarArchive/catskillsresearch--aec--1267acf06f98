module
public import AEC.Section8.Lemma83Stages12


@[expose] public section

/-!
# Lemma 8.3, stage 3, sub-stage (3f): the `L`-positions of the hull match

Paper (proof of Lemma 8.3): "`X_H = F(J_H)`, `Y_H ≃ F(Z_H)`, `L_H = F(J_H + W_H)`" and "Proposition
6.15 ... puts `Y` over `X` into `L = F(J + W)`". The `X`-chart orders of the template are
naturally sub-orders of the `L`-chart orders (`X ⊆ L`, `XLLink0` of the `S2` class), and the stage-2
hull match sends the chart points of the `L`-pieces to sample points whose `g`-values are skeleton
points of `E(J⁺)`: the sort-`2` analogue `κ^L_s` of `Stage2Data83.kap`.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section Stage3F

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

variable (T : Template83Data P Pr X Y incl mk)

/-- **The type-level `L`-colimit data of the template**, chosen once. -/
noncomputable def Template83Data.lcol : LColimit83 P Pr T.hc T.hcoh T.hL := T.hLb.some


/-- The `L`-piece element whose chart image is the skeleton point `p`. -/
noncomputable def Template83Data.lPt (k : ℕ) (p : ↥(T.lcol.ch k).H) :
    Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v :=
  Function.surjInv (T.lcol.hbij k).2 (P.E.skeleton p)


variable {n : ℕ} {lam : Cardinal.{u}} (sd : SampleData83 P Pr T.c (arity83 n) lam)
  {I : Type u} [LinearOrder I]


/-! ### Joint extension of `J_H` and `W_H` (refactor 2)

Paper (proof of Lemma 8.3, p. 63): "Extend the partial matches to embeddings of the entire orders
`J_H`, `W_H` into the respective sample orders. In a recursion of at most `λ` steps, each next position
specifies an order pattern over at most `λ` earlier positions, and sample order saturation realizes
it. The initial partial maps are order embeddings by the recorded comparisons." The template side is
`L_H = F(J_H + W_H)`: `J^L_I` is the colimit of the `L`-chart orders, `J^L_X ⊆ J^L_I` its `X`-chart
part (the paper's `J_H`), and `W_H` the complement. The sample side is `J⁺ = A + W + Aᶜ`, the strip `W`
inserted at a `λ`-gap `(A, Aᶜ)` of `J` (`StripSat83`, `SampleData83.W_gap`). The sample `W` is convex, so
by `XLLink0` `W_H` is convex in `J^L_I` and each `J_H`-point lies below all of `W_H` (it goes into `A`)
or above all of it (it goes into `Aᶜ`); the three extensions (into `A`, `W`, `Aᶜ`, all `λ`-saturated)
glue to one order embedding `e_L : J^L_I ↪o J⁺`. -/


/-- The `L`-chart point `p` of the `k`-th piece is an `X`-chart point of the hull. -/
def Template83Data.XL (k : ℕ) (p : ↥(T.lcol.ch k).H) : Prop :=
  chartXM P.E Pr.n (T.lPt k p)


end Stage3F
end AEC
