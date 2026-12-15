module

public import AEC.Section11.infra_11_11_fl_approx
public import AEC.Section11.infra_11_11_fl_finite_char
public import AEC.Section11.infra_11_11_fl_iso_closure
public import AEC.Section11.infra_11_11_fl_rank

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4648
- step: the free lift's coordinate is independent over cl(P(V_s) ∪ D_s(Y)): finite character, comparison tuples, transport, rank.
- excerpt: aec.tex 4650-4656 (the contradiction argument of Claim 11.11's first assertion).
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Assembly of fl_finite_char, fl_approx, fl_iso_closure, fl_rank.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- Single-label freshness of the free lift (aec.tex 4608, 4650-4656). -/
abbrev FreeLiftIndep (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (geoXV : GeometricArrow K (Gd.G X) (Gd.G V)) (geoXP : GeometricArrow K (Gd.G X) (Gd.G p.host))
    (geoVQ : GeometricArrow K (Gd.G V) (Gd.G q.host)),
    geoXV.IsPointed (Gd.P X) (Gd.P V) → geoXP.IsPointed (Gd.P X) (Gd.P p.host) →
    geoVQ.IsPointed (Gd.P V) (Gd.P q.host) →
    General.IsTiedFree f p q e →
    SchemeFacesAgree geoXV f (Gd.F X) (Gd.F V) →
    SchemeFacesAgree geoXP p.incl (Gd.F X) (Gd.F p.host) →
    SchemeFacesAgree geoVQ q.incl (Gd.F V) (Gd.F q.host) →
    (∃ hvt : (Gd.F p.host).vertex ((p.val (ep.symm PUnit.unit)).1) = s,
      JointlyFreshIndexed geoXP (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          ((Gd.F p.host).carrier ((p.val (ep.symm PUnit.unit)).1)
            ((p.val (ep.symm PUnit.unit)).2)))) →
    ∃ hvt : (Gd.F q.host).vertex ((q.val (e (ep.symm PUnit.unit))).1) = s,
      (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) ∈ (Gd.G q.host).inP s ∧
      ¬ InClosure ((Gd.G q.host).indep s)
        (geoVQ.onVertex s '' (Gd.G V).inP s ∪ RelativeSpan K (Gd.G q.host) s) (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2)))

theorem infra_11_11_fl_indep (hpack : IsWorkingPackage W) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftIndep K S W Gd T hT := by
  sorry

end
end AEC
