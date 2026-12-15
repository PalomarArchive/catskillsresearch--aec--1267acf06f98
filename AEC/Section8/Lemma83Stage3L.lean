module

public import AEC.Section8.XSortPieces83

@[expose] public section

/-!
# Lemma 8.3, stage 3, sub-stage (3d): chart and colimit data for the `L`-pieces

Paper (proof of Lemma 8.3, "Homogeneous finite hulls"): "Write the resulting chart orders as
`J_H, W_H, Z_H`, and the underlying objects as `X_H, Y_H, L_H`. The evaluation and representation
functions give both directions of generation: `X_H = F(J_H)`, `Y_H ≃ F(Z_H)`,
`L_H = F(J_H + W_H)`." The `X`- and `Y`-pieces carry this data (`ColimitData83`); the `L`-pieces
(`tpFinPiecesB` for the full language, the template's `FL`) did not, because the colored language
had no `L`-chart sort. Since sub-plan (3c) the third sort of `chartLang` is the full `J⁺`-chart,
and `thetaM 2`, `rhoM 2` are its (unary, binary) chart relations.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}


section LPieces
variable (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
  (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
    Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
  (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = Hull83.tpResB 3 f (c m hm))
  (hL : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) (fun N _ => pairMAdmittedS2 P.E Pr.n N))

/-- **The `L`-pieces** `L_k` (paper: `L_H`): the full-language term hulls of the bundles of the
witnesses, read as `τ`-structures (the `FL` of `infra_83_pairMS3_joint`). -/
noncomputable abbrev LPieces83 : EM83.FinPieces K :=
  Hull83.tpFinPiecesB (hc := hc) (hcoh := hcoh)
    (φ := (psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) hL

/-- The coordinate `(a, 2)` of the `L`-piece `L_k`: the hull element of the slot-2 point of the
`a`-th bundle (the `W`-sequence). -/
noncomputable def lCoord83 (k : ℕ) (a : Fin (k + 1)) : ((LPieces83 P Pr hc hcoh hL).obj k).carrier :=
  Quotient.mk _ (Term.var (a, (2 : Fin 3)))


/-- **Chart facts of one `L`-piece** (the `L`-analogue of `XChartFactsAt83`): the chart
`ε : L_k ≅ F(H_k)` sends the coordinate `(a, 2)` to the skeleton point `j a`; its chart points
(sort-`2` points of the hull, read in the hull's full-language structure) are exactly the
skeleton points `skeleton p`, `p ∈ H_k`; the sort-`2` chart order of the hull is the order of `H_k`;
and `ε` carries the `L`-labels of the hull to the labels of `E(H_k)`. -/
def LChartFactsAt83 (k : ℕ) (ch : PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k) : Prop :=
  (∀ a, ch.ε (lCoord83 P Pr hc hcoh hL k a) = P.E.skeleton (ch.j a)) ∧
  (∀ x : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v,
    chartLM P.E Pr.n x ↔ ∃ p, ch.ε x = P.E.skeleton p) ∧
  (∀ (x x' : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v) (p p' : ch.H),
    ch.ε x = P.E.skeleton p → ch.ε x' = P.E.skeleton p' →
      (chartLtLM P.E Pr.n x x' ↔ p < p')) ∧
  ∀ {m} (a : (Lab83.labLang P.E).Functions m)
    (xs : Fin m → Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v)
    (x : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v),
    x = lLabFun P.E Pr.n a xs → ch.ε x = Lab83.labFun a (fun i => ch.ε (xs i))

/-- The chart facts of all the `L`-pieces. -/
def LChartFacts83 (ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k) : Prop :=
  ∀ k, LChartFactsAt83 P Pr hc hcoh hL k (ch k)


/-- **Type-level colimit data of the `L`-pieces** (the `L`-analogue of `XColimit83`): the charts
`ε_k : L_k ≅ F(H^L_k)` with their chart facts, the functor `h` of chart orders, naturality of the
charts, the coordinates and the colimit data over them. -/
structure LColimit83 where
  ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k
  h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H
  hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p
  hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
    (p : (ch k).H), h (e.trans f) p = h f (h e p)
  facts : LChartFacts83 P Pr hc hcoh hL ch
  hbij : ∀ k, Function.Bijective (ch k).ε
  hnat : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
    (ch l).ε ((LPieces83 P Pr hc hcoh hL).map e x) = P.E.map (h e) ((ch k).ε x)
  hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
    h e ((ch k).j a) = (ch l).j (e a)
  cd : ColimitDataT83 P (LPieces83 P Pr hc hcoh hL)
    (fun _ a => Quotient.mk _ (Term.var (a, (2 : Fin 3)))) ch h hid hcomp


end LPieces
end AEC
