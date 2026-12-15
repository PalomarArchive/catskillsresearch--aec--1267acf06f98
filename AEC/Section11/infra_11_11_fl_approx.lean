module

public import AEC.Section11.Claim1111
public import AEC.Section11.Lemma114
public import AEC.Section11.infra_11_11_fl_iso_of_diag
public import AEC.Section11.infra_11_11_fl_majority
public import AEC.Section11.infra_11_11_fl_value_diag
public import AEC.Section11.infra_11_11_fl_point_map
public import AEC.Section11.infra_11_11_fl_closure_reflect
public import AEC.Section11.infra_11_11_fl_fresh_free
public import AEC.Section11.infra_11_11_fl_indep_insert
public import AEC.Section11.infra_11_11_fl_choose
public import AEC.Section11.infra_11_11_fl_push_indep
public import AEC.Section6.infra_69s_exists_seq

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4648
- step: approximations: for a finite c ⊆ P(V_s) with a ∈ cl(c ∪ D_s(Y)), an m-tuple (m = |c|+1) in V independent over D_s(V), each entry the image of a under a system isomorphism Y ≃ V fixing c.
- excerpt: aec.tex 4654 "Put m = |c| + 1, and choose an m-tuple b jointly fresh over X, all at label s. Every singleton marginal is p_{s^X} by Claim 11.10. Take a sufficiently long bounded family of approximations, inside X, for tp(b/X), as in Lemma 6.9. ... One approximating tuple (a_1, ..., a_m) is independent modulo D_s(X) and has, coordinate by coordinate, the required diagram with c in V. Since X → V is an arrow, this tuple remains independent modulo D_s(V)."; 4656 "The established working package therefore gives a system isomorphism F_i: Y ≃ V taking a to a_i and fixing the displayed tuple c."; 4652 "This condition is invariant under system isomorphisms and is therefore determined by the bounded diagram of (a, c) in Y."
- note: assembly (Dec 15), REPAIR OF STUB DECOMPOSITION: split into infra_11_11_fl_iso_of_diag, fl_majority, fl_value_diag, fl_point_map, fl_closure_reflect, fl_fresh_free, fl_indep_insert, fl_choose, fl_push_indep; Lemma 6.9 for an arbitrary working scheme is the existing infra_69s_exists_seq (Section 6), so no copy of lemma_6_9 is needed. REPAIR OF ENGLISH PROOF (fl_choose): the m comparison entries are chosen one at a time from approximations of tp(a/X) itself, each a point outside the relative closure of the earlier ones, instead of as one approximating tuple of a jointly fresh m-tuple b (whose existence needs Proposition 11.6 rich extensions, not among the hypotheses of Claim 11.11 here). INTERPRETATION: the tail is taken inside an eligible subclass (hT5, aec.tex 2773 "We retain the eligible-subclass hypothesis of Convention 5.3"), and the type and its lift are hosted at the level of X and V (p.ν = μ, q.ν = μ, aec.tex 2773 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated").
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). This is the Lemma 6.9 support-copy / majority / working-package core of the proof; it also shows the lift's value is a point (in P(Y_s)), a diagram property. To be split further (fresh m-tuple from Proposition 11.6 rich extensions; Lemma 6.9 approximation family; majority with a common index; diagram equality to structural iso by W.diagram_iso; independence transfer along X → V).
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

/-- The comparison tuples of the proof of Claim 11.11 (aec.tex 4652-4656). -/
abbrev FreeLiftApprox (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (geoXV : GeometricArrow K (Gd.G X) (Gd.G V)) (geoXP : GeometricArrow K (Gd.G X) (Gd.G p.host))
    (geoVQ : GeometricArrow K (Gd.G V) (Gd.G q.host)),
    p.ν = μ → q.ν = μ →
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
      ∀ (j : ℕ) (c : Fin j → ((Gd.G V).vertex s).carrier), (∀ l, c l ∈ (Gd.G V).inP s) →
        InClosure ((Gd.G q.host).indep s)
          (Set.range (fun l => geoVQ.onVertex s (c l)) ∪ RelativeSpan K (Gd.G q.host) s) (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) →
        ∃ a : Fin (j + 1) → ((Gd.G V).vertex s).carrier, Function.Injective a ∧
          (Gd.G V).IndepOver s (Set.range a) ∧
          ∀ i, ∃ E : PointedSystemMap (Gd.P q.host) (Gd.P V),
            (∀ t, Function.Bijective (E.onVertex t)) ∧ E.onVertex s (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) = a i ∧
            ∀ l, E.onVertex s (geoVQ.onVertex s (c l)) = c l

theorem infra_11_11_fl_approx (hpack : IsWorkingPackage W) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftApprox K S W Gd T hT := by
  sorry

end
end AEC
