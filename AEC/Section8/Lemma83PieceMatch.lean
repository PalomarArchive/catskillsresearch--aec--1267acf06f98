module

public import AEC.Section8.Lemma83SampleLike
public import AEC.Section8.Lemma83MarkValues
public import AEC.Section8.Lemma83SampleData
public import AEC.Section8.Lemma83Stage3L
public import AEC.Section8.NestedLists83
public import AEC.Section8.XSortPieces83
public import AEC.Section8.MarkedPairTransport
public import AEC.Section8.MarkedPair
public import AEC.Section7.RetractionPair
public import AEC.Section7.Results
public import AEC.Section8.Results
public import AEC.Section8.BundlePlace83
public import AEC.Section7.TiedDescent
public import AEC.Section6.DescentRetractionTied
public import AEC.Section7.Theorem79Existence
public import AEC.Section7.IsolationTransfer
public import AEC.Section7.Prop78General
public import AEC.Section7.SeedStage
public import AEC.Section8.Lemma83SampleLikeY
public import AEC.Section5.SingleModelScheme
public import AEC.Section5.SingleModelPackage
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Lemma 8.3: matching bounded-width template pieces into a bounded-arity homogeneous sample

Paper (proof of Lemma 8.3, "Bounded horizontal arity"): the sample need only be homogeneous at the
bounded arities used; the positions of the tested list are matched by an order map into the
sample order. Here the order map `e : D ↪o S.α` is arbitrary (e.g. obtained by order saturation,
`OrderSat83.extend_orderEmbedding_linear`) and homogeneity is assumed only through arity `n`.
-/

universe u

open Cardinal FirstOrder

namespace AEC


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

end


section
open FirstOrder.Language

end


section
open FirstOrder.Language

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}


end


section
variable {K : AbstractElementaryClass.{u}}


end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section

end


section

end


section

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The template bundle of Lemma 8.3.** `X, Y, incl, mk` are the values `X_I ⊆ Y_I` and the marks
of the pair template `F^b = pairTemplate83 F_X F_Y η` built from one coherent choice of colors
`c, hc, hcoh, hY` (`infra_83_pairMS3_joint`), with `F_Y = yPieces83` the `Y`-pieces (finite, of
size `≤ ls K`, `Y_I ≅ F_Y.limit I`), `F_X` the `X`-sort pieces with the strong inclusion `η` whose
image is the `X`-sort set, and the colimit data of `F_X` and `F_Y`. The bundle exposes the
construction (not only the clauses of Definition 8.1) so that template-side facts about pieces of
`Y_I` can be proved for these values. -/
structure Template83Data (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))) : Type (u + 1) where
  c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m
  hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
      Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ
  hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
      c m' hm' = Hull83.tpResB 3 f (c m hm)
  hY : Hull83.SubHullStrong (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      (fun N _ => pairMAdmittedS2 P.E Pr.n N)
  FX : EM83.FinPieces K
  η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY)
  dX : ∀ k, Fin (k + 1) → (FX.obj k).carrier
  eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (X I hI)).obj v).carrier
  eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (Y I hI)).obj v).carrier
  hincl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
      (incl I hI).onVertex v (eX I hI v x) =
        eY I hI v (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).edge
          (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)
  harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        (∀ v x, onX.onVertex v (eX I hI v x) = eX J hJ v
          (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, onY.onVertex v (eY I hI v x) = eY J hJ v
          (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).onOrder f).onVertex (Sum.inr v) x)) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i
  hsm : ∀ k, #((yPieces83 P Pr hc hcoh hY).obj k).carrier ≤ ls K
  heY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Nonempty (((yPieces83 P Pr hc hcoh hY).limit I).obj.carrier ≃[K.τ]
        (Y I hI).model.carrier)
  hηr : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k
  hvals : ∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (dX k a)) = (Hull83.witB hc k).v (a, 0)
  hXb : ColimitData83 P FX dX
  hYb : ColimitData83 P (yPieces83 P Pr hc hcoh hY)
      (fun _ a => Quotient.mk _ (FirstOrder.Language.Term.var (a, (1 : Fin 2))))
  hc3 : (∀ (n : ℕ) (κ : Cardinal.{u}),
      Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) ∧
      S3JointDemand P Pr c
  /-- The full-language hull of an `S2` witness is strong over `τ` (the `L`-pieces `L_k`). -/
  hL : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) (fun N _ => pairMAdmittedS2 P.E Pr.n N)
  /-- Colimit data of the `L`-pieces (paper: `L_H = F(J_H + W_H)`), coordinates `(a, 2)`. -/
  hLb : Nonempty (LColimit83 P Pr hc hcoh hL)
  /-- The base slots are chart points: slot `i` of every bundle satisfies the chart formula
  `θ_i` (slot 0 an `X`-chart point, slot 1 a `Y`-chart point). -/
  hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm
  /-- The base slots are increasing in the chart orders: `a < b` gives `ρ_i(a, b)`. -/
  hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm
  /-- **The template mark is the class of the mark constants** (paper: the mark of the template is
  the designated term of the mark language): at every support `s` it is the `eY`-value of the
  canonical image of the mark constant `i` of the `Y`-piece at `s`. -/
  hmk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (i : Fin Pr.n)
      (s : ((yPieces83 P Pr hc hcoh hY).system I).ι),
      mk I hI i = ⟨PUnit.unit, eY I hI PUnit.unit (((yPieces83 P Pr hc hcoh hY).limit I).canon s
        (pairMS2_markY P Pr c hc hcoh hY _ i))⟩


end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language


end

end AEC
