module

public import AEC.Section9.IncrementTransfer
public import AEC.Section9.BoundaryTypeOne

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary), successor step, the type claim
- source: AEC/Section9/text.md:101
- step: the type over `X⁻` of a bounded boundary tuple of `Y⁻` together with `b⁻` equals the
  restriction along `e` of the type of its image together with `b⁺`.
- excerpt: "A boundary map gives a full base arrow e: X⁻ → X⁺ and a boundary map h: ∂Y⁻ → ∂Y⁺
  agreeing with e on ∂X⁻; the upper faces also specify h(b⁻) = b⁺. Let v be a bounded tuple from
  ∂Y⁻, enlarged to include b⁻. We first claim that its type over X⁻ in C_m equals the
  restriction along e of the type of h(v)."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The type claim for a two-axis successor. Its predecessor boundary consists entirely of
retained lower-layer sorts, so Proposition 9.1 reflects the projected type equality over the
full predecessor base. This case does not use the admitted higher-dimensional claim. -/
theorem infra_9_5_type_claim_two (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {C : CubeScheme K 1} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K 2}
    (prev : CubeScheme.IteratedIncrement B.scheme r 1 C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p) (hD : D.IsMarked) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D)
        {ι : Type u} (v : ι → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J))),
        #ι < μ →
        SameGaloisType
          (asTuple (step.axis J).pair.incl (step.axis J).pair.incl_arrow
            (Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.1 (v i).2)
              (step.axis J).pair.b))
          (markedJointOver (step.axis J).pair (step.axis Kf).pair
            (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
            (step.lower_permitted working h hm)
            ((step.axis J).pair.realEq.trans
              (((p.arity (step.axis J).pair.hμ (step.axis J).pair.X).trans
                (p.arity (step.axis Kf).pair.hμ (step.axis Kf).pair.X).symm).trans
                (step.axis Kf).pair.realEq.symm))
            (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.1
              ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace
                (v i).1.2 (v i).2)))
          (Equiv.refl _) (Equiv.refl _) := by
  cases prev with
  | succ prev0 working0 step0 lift0 iso0 tied0 =>
    have it := CubeScheme.IteratedIncrement.succ prev0 working0 step0 lift0 iso0 tied0
    obtain ⟨T, hT, H⟩ := CubeScheme.boundary_type_one step0 working0 working
    have hTD := hT.inter step.levels
    refine ⟨T ∩ D.W.eligible, ⟨fun _ h => h.2, hTD.2⟩, ?_⟩
    intro μ hμ hμT J Kf h hm ι v hι
    let a := (step.axis J).incl
    let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
    have he := step.lower_permitted working h hm
    let b := e.comp (step.axis Kf).incl
    have hb : C.W.permitted (X := step.lower.obj J) (Y := step.upper.obj Kf) b :=
      C.W.comp _ _ he (step.axis Kf).permitted
    let hU := CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h
    have marks := step.axisMark_upper_boundary_map it hD J Kf h hm (by decide)
    choose hp hmark using marks
    let t := Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.1 (v i).2)
      (step.axis J).mark
    have ht : ∀ i, IsProper (t i).1.down := by
      rintro (i | i)
      · exact (v i).1.2
      · exact hp i
    haveI : Finite (p.assign (step.lower.levels hμ) (step.lower.obj J)).idx :=
      Finite.of_equiv _ (p.arity _ _).symm
    have hlen : #(ι ⊕ (p.assign (step.lower.levels hμ) (step.lower.obj J)).idx) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (C.W.eligible_infinite μ (step.lower.levels hμ)) hι
        ((Cardinal.lt_aleph0_of_finite _).trans_le (C.W.eligible_infinite μ (step.lower.levels hμ)))
    have htG := H μ (step.lower.levels hμ) hμT.1
      (step.lower.obj J) (step.upper.obj J) (step.upper.obj Kf)
      a b (step.axis J).permitted hb hU (step.upper_preservesMarks h hm)
      (step.upperBoundaryMap_axis_incl h) t ht hlen
    have hvals :
        (fun i => C.boundaryOcc (step.upper.obj Kf) _ (hU.onFace (ht i) (t i).2)) =
          Sum.elim (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.1
            (hU.onFace (v i).1.2 (v i).2))
            (fun j => (step.axis Kf).mark
              (((p.arity _ (step.lower.obj J)).trans (p.arity _ (step.lower.obj Kf)).symm) j)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact hmark j
    obtain ⟨ρ, hρ, top, f, g, hf, hg, comm, vals⟩ := htG
    refine ⟨ρ, hρ, top, f, g, hf, hg, comm, ?_⟩
    intro i
    exact (vals i).trans (congrArg g.mapOcc (congrFun hvals i))

/-- **Lemma 9.5, successor step: the type claim (hole tip).** Write the source and target of a
mark-preserving boundary map of `D = C^b` as the axis pairs `(X⁻ ≤ Y⁻, b⁻)` and `(X⁺ ≤ Y⁺, b⁺)`
over `C`, with the induced full base arrow `e : X⁻ → X⁺` (`Layer.lowerSystemArrow`) and the
induced upper boundary map `h : ∂Y⁻ → ∂Y⁺` (`Layer.upperBoundaryMap`). At sufficiently closed
levels, for a bounded tuple `v` of upper boundary elements, the type over `X⁻` of `(v, b⁻)`
equals the restriction along `e` of the type of `(h(v), b⁺)`, the marks matched by position
(`Increment.axisMark_boundary_map`: "the upper faces also specify h(b⁻) = b⁺").

Proof notes (open):
* The two-axis case is proved separately by `infra_9_5_type_claim_two`, using type reflection
  for the predecessor's lower projection. The remaining branch has at least three axes, where
  an arbitrary joint boundary list need not lie in one retained layer.
* Paper route (text.md:103–155): suppose a bounded `f` from `X⁻` separates
  `δ₀ = D(f, v)` from `δ₁ = D(e(f), h(v))`. Choose `χ` with `χ^{|f|+ℵ₀} = χ` bounding `|v|` and
  the orbit-counting costs, `ϵ` least with `2^ϵ > χ` (so `2^{<ϵ} ≤ χ`, `2^ϵ < μ`). Build a
  return tree of branch worlds `W_s ∈ C` (`s ∈ 2^{≤ϵ}`) carrying copies `f_s` of `f`, with
  coherent full branch arrows and *boundary-only* arrows `q_s : ∂W_s → ∂A` into one common
  accumulator. At a split, bounded homogeneity gives `k_s : X⁻ ≃ W_s`; the minus child is a copy
  of `Y⁻` over `k_s⁻¹`, the plus child a copy of `Y⁺` over `e k_s⁻¹`, and `h` transports to
  `h_s : ∂W_{s0} → ∂W_{s1}`. Completion (Theorem 9.6) in the dimension of `C` extends `q_s` to a
  full map, amalgamation places the plus child, and `q_{s0} := q_{s1} h_s`. Limits are unions.
  At height `ϵ`, completion installs full maps of all `2^ϵ` leaves; leaves first differing after
  `s` give images of `f` with diagrams `δ₀ ≠ δ₁` over the common `v_s`. That is more than `χ`
  orbits over a parameter list of size `≤ χ`, contradicting Lemma 6.1.
* Lean dependency: the split step uses completion (`infra_9_6_above`) at the dimension of `C`
  (`m + 1`). That theorem's successor case needs this lemma's parent (`infra_9_5_joint_above`)
  at `m + 1`, so the two must be proved by one induction on the `IteratedIncrement` witness (a
  conjunction indexed by dimension), not by importing `infra_9_6_above` here.
* Verified local return-tree steps are in `ReturnTree.lean`: `returnSplit` uses an explicit
  predecessor-level `BoundaryCompletionAt` hypothesis and same-level amalgamation;
  `boundary_chain_union` supplies the covering union and its marked boundary map at level `μ`;
  `returnTree_orbit_bound` bounds a family separated by the retained split tests. None admits
  a proof or assumes a full minus-child map. The transfinite tree, first-divergence separation,
  and eventual discharge of `BoundaryCompletionAt` have not yet been constructed.
* Completion is now proved in dimension one (`infra_9_6_one`), and the joint diagram assertion
  in dimension two (`infra_9_5_joint_two`). The next induction prerequisite is completion in
  dimension two. The existing designated testing clause requires full arrows from the source
  presentation into both hosts; a boundary map cannot supply the second arrow without assuming
  completion. Its source-layout pullback/compactification argument must still be formalized.
  This is an unfinished proof obligation, not an established counterexample to the paper.
* Not available as shortcuts: a single isomorphism `X⁻ ≃ X⁺` does not identify the types (the
  claim is exactly that the boundary data force it); separate facewise comparisons do not
  control equalities on overlaps; retaining full maps of both children at every split would
  assume the distinction that the orbit count must produce.
* Downstream (proved): `infra_9_5_base_iso` replaces `e` by an isomorphism agreeing with it on
  any bounded list; pointed Lemma 8.2 (`infra_82_pointed_eligible`) and
  `Increment.boundary_diagram_of_markedArrow` then give the full boundary diagrams. -/
theorem infra_9_5_type_claim (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] {m : ℕ}
    {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {C : CubeScheme K (m + 1)} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (m + 1 + 1)} {q : StationaryPrescription K _ D.W}
    (prev : CubeScheme.IteratedIncrement B.scheme r (m + 1) C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p)
    (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
    (iso : q.CommutesWithIso) (tied : q.TiedAlongGeneral) (hD : D.IsMarked) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D)
        {ι : Type u} (v : ι → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J))),
        #ι < μ →
        SameGaloisType
          (asTuple (step.axis J).pair.incl (step.axis J).pair.incl_arrow
            (Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.1 (v i).2)
              (step.axis J).pair.b))
          (markedJointOver (step.axis J).pair (step.axis Kf).pair
            (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
            (step.lower_permitted working h hm)
            ((step.axis J).pair.realEq.trans
              (((p.arity (step.axis J).pair.hμ (step.axis J).pair.X).trans
                (p.arity (step.axis Kf).pair.hμ (step.axis Kf).pair.X).symm).trans
                (step.axis Kf).pair.realEq.symm))
            (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.1
              ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace
                (v i).1.2 (v i).2)))
          (Equiv.refl _) (Equiv.refl _) := by
  cases m with
  | zero =>
    exact infra_9_5_type_claim_two K prev working step hD
  | succ m =>
    sorry

end
end AEC
