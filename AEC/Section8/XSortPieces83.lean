module

public import AEC.Section8.OrderColimit83
public import AEC.Section8.Lemma83SampleLikeY

@[expose] public section

/-!
# Lemma 8.3: `X_H` as the `X`-sort part of the `Y`-hull (template level)

English (Lemma 8.3 proof): the paper takes `X_H` to be the `X`-sort part of the term hull `Y_H`
of the whole evaluated data (the chart sorts of the term data), `X_H = F(J_H)` with `J_H` the
`X`-chart of `Y_H`.  In the pair template the `Y`-pieces `Y_k` are the `Y`-language term hulls
of the coordinates; their `X`-sort part `X'_k` is the `X`-language closure of their chart-`X`
points.  It is *not* the `X`-hull of the `J`-coordinates alone (too small), and its chart `J'_k`
is not a subset of the `Z`-chart of `Y_k` (the `X`-copy and the `Y`-copy of a sample are
unrelated through `e₀`), so `X'` is built from `Y` directly rather than from the `Y` chart
functor.

Stubs (`sorry`), to be filled left to right:

* `infra_83_XH_sort_sample_iso` — in each witness sample the intrinsic sort set of `Y_k` is
  exactly the part mapped into the sample's `X`-copy (both directions of generation);
* `infra_83_XH_pieces` — the pieces `X'_k` with strong natural inclusions `η : X' → Y`;
* `infra_83_XH_coord` — charts `ε'_k : X'_k ≅ F(H'_k)` with coordinates and the chart-`X`
  characterization of the skeleton points;
* `infra_83_XH_chart_natural` — the piece maps are `F(h_e)`;
* `infra_83_XH_chart_functor` — `h` is a functor, coordinates are carried to coordinates;
* `infra_83_XH_F_pieces` — `X' ≅ F ∘ H'` as piece functors (strong bijective limit maps);
* `infra_83_XH_colimit_data`, `infra_83_pairMS3_joint`, `infra_83_XH_sort` — the colimit data and
  the joint theorem for `X'`.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section XSort

variable (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
  (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
    Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
  (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = Hull83.tpResB 3 f (c m hm))
  (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
    (fun N _ => pairMAdmittedS2 P.E Pr.n N))

/-- The `Y`-pieces of the pair template for the coherent colors `c`. -/
noncomputable abbrev yPieces83 : EM83.FinPieces K :=
  Hull83.subLangPieces (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
    (fun i : Fin 2 => i.castSucc) hY

/-- The image of a `Y`-piece element in the witness sample. -/
noncomputable abbrev yPieceVal83 (k : ℕ) : ((yPieces83 P Pr hc hcoh hY).obj k).carrier →
    (Hull83.witB hc k).M := fun y =>
  (Hull83.subHullEmb (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
    ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) y : (Hull83.witB hc k).M)

/-- **The `X`-sort part of the `Y`-piece `Y_k`** (paper: `X_H`, the `X`-sort part of the term
hull): the elements of `Y_k` that are values of `X`-language terms in chart-`X` points of `Y_k`
(`X`-language closure of the chart-`X` points, computed in the sample). -/
def xSortSet83 (k : ℕ) : Set ((yPieces83 P Pr hc hcoh hY).obj k).carrier :=
  {y | ∃ t : (LS83.pairLangR P.E).Term
      {z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier //
        chartXM (M := (Hull83.witB hc k).M) P.E Pr.n (yPieceVal83 P Pr hc hcoh hY k z)},
    @Term.realize _ (Hull83.witB hc k).M
      (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).reduct (Hull83.witB hc k).M) _
      (fun z => yPieceVal83 P Pr hc hcoh hY k z.1) t = yPieceVal83 P Pr hc hcoh hY k y}


/-- **Colimit data of a piece functor** (the shape of the `X`- and `Y`-sides of
`infra_83_pairMS3_joint`): charts `ε_k : F_k ≅ F(H_k)`, a functor of chart orders `h`, and
natural strong bijective identifications `m_I : F(I) ≅ F(Col_I)` with the colimit orders `J_I`
functorial in `I`, coordinate embeddings `g_I : I ↪o J_I` natural in `I`, the canonical images
of the coordinate-charted elements being the skeleton points of `g_I`, and `#J_I` bounded. -/
structure ColimitDataT83 (F : EM83.FinPieces K) (d : ∀ k, Fin (k + 1) → (F.obj k).carrier)
    (ch : ∀ k, PieceChart P.E (F.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p)) : Type (u + 1) where
  /-- The identification `F(I) ≅ F(Col_I)`. -/
  m : ∀ (I : Type u) [LinearOrder I] [Nonempty I], (F.limit I).obj.carrier ↪[K.τ]
    (P.E.obj (OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I))).carrier
  hv : ∀ k (a : Fin (k + 1)), (ch k).ε (d k a) = P.E.skeleton ((ch k).j a)
  hm : ∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Strong (m I) ∧ Function.Bijective (m I)
  hsq : ∀ (I I' : Type u) [LinearOrder I] [Nonempty I] [LinearOrder I'] [Nonempty I']
      (f : I ↪o I') x,
      m I' (EM83.gEmMap (F := F) f x) = P.E.map (OCol83.colMap h hid hcomp f) (m I x)
  colMap_id : ∀ (I : Type u) [LinearOrder I] [Nonempty I],
      OCol83.colMap h hid hcomp (OrderIso.refl I).toOrderEmbedding =
        (OrderIso.refl _).toOrderEmbedding
  colMap_comp : ∀ (I I' I'' : Type u) [LinearOrder I] [Nonempty I] [LinearOrder I'] [Nonempty I']
      [LinearOrder I''] [Nonempty I''] (f : I ↪o I') (g : I' ↪o I''),
      OCol83.colMap h hid hcomp (f.trans g) =
        (OCol83.colMap h hid hcomp f).trans (OCol83.colMap h hid hcomp g)
  /-- The coordinate embeddings `I ↪o Col_I`. -/
  g : ∀ (I : Type u) [LinearOrder I],
        I ↪o OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)
  hg : ∀ (I : Type u) [LinearOrder I] (s : OCol83.Idx I) (i : I) (hi : i ∈ s.1),
        g I i = OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)
          (OCol83.phiH_id h hid I) s ((ch s.1.card.pred).j (OCol83.pos s i hi))
  hgnat : ∀ (I I' : Type u) [LinearOrder I] [LinearOrder I'] (f : I ↪o I') (i : I),
        OCol83.colMap h hid hcomp f (g I i) = g I' (f i)
  hgsk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (s : OCol83.Idx I) (i : I) (hi : i ∈ s.1)
        (x : (F.obj s.1.card.pred).carrier),
        (ch s.1.card.pred).ε x = P.E.skeleton ((ch s.1.card.pred).j (OCol83.pos s i hi)) →
        m I ((F.limit I).canon s x) = P.E.skeleton (g I i)
  hcard : ∀ (I : Type u) [LinearOrder I],
        #(OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)) ≤ #(Finset I) * ls K
  /-- **The canonical maps are `F` of the colimit injections** (full form, not only on
  skeleton points): `m_I (canon_s x) = F(ι_s)(ε_s x)`. -/
  hcanon : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (s : OCol83.Idx I)
        (x : (F.obj s.1.card.pred).carrier),
        m I ((F.limit I).canon s x) =
          P.E.map (OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)
            (OCol83.phiH_id h hid I) s) ((ch s.1.card.pred).ε x)

/-- **Colimit data (Prop)**: some charts, functor `h` and `ColimitDataT83` over them. -/
def ColimitData83 (F : EM83.FinPieces K) (d : ∀ k, Fin (k + 1) → (F.obj k).carrier) : Prop :=
  ∃ (ch : ∀ k, PieceChart P.E (F.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p)),
    Nonempty (ColimitDataT83 P F d ch h hid hcomp)


end XSort

section PairValues

variable {K : AbstractElementaryClass.{u}}


end PairValues

end AEC
