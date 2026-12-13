module

public import AEC.Section8.infra_86_working
public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.infra_82_amalgam_eligible
public import AEC.Section8.infra_82_mark_type_iso_general

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- On a common refinement extend the *given* base isomorphism with the exact mark
positions. Replacing it by some other base isomorphism could lose the bounded lower
tuple matched in the diagram-reflection step of Theorem 9.3. -/
theorem infra_82_positional_iso_extension
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} [CategoricalUnbounded K]
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {T : Set Cardinal.{u}}
    (hready : EligibleSubclass W.eligible T) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ (Tpoint Tamalg : Set Cardinal.{u})
      (_hpoint : EligibleSubclass W.eligible Tpoint)
      (_hamalg : EligibleSubclass W.eligible Tamalg),
      Tpoint ⊆ T ∧ Tamalg ⊆ T ∧
      (∀ μ, μ ∈ Tamalg → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      (∀ (M N : MarkedPair K S W P), M.μ ∈ Tpoint ∩ Tamalg → M.μ = N.μ →
        ∀ (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        W.permitted M.X N.X e → (∀ v, Function.Bijective (e.onVertex v)) →
        ∃ a : MarkedArrow K S W P M N, a.onX = e ∧
          a.markMap = M.realEq.trans
            (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm) ∧
          ∀ v, Function.Bijective (a.onY.onVertex v)) := by
  obtain ⟨U, hU, pointed⟩ := infra_82_pointed_eligible W P hW harr hiso hcompIso hElig
  obtain ⟨V, hV, hsub, amalg⟩ := infra_82_amalgam_eligible W hW T hready
  refine ⟨U ∩ T, V, hU.inter hready, hV, Set.inter_subset_right, hsub,
    fun μ hμ _ => amalg μ hμ, ?_⟩
  intro M N hμ hl e he hb
  let σ := M.realEq.trans
    (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
  obtain ⟨ρ, hρ, Z, f, g, hf, hg, sq, vals⟩ :=
    infra_82_mark_type_iso_general hW P hiso M N hl (amalg M.μ hμ.2) e he hb
  have hmark : SameGaloisType (asTuple M.incl M.incl_arrow M.b)
      (infra_82_markOverIso M N e he σ) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ρ, hρ, Z, f, g, hf, hg, sq, fun i => ?_⟩
    have hv := vals (σ i)
    change f.mapOcc (M.b (σ.symm (σ i))) = g.mapOcc (N.b (σ i)) at hv
    rw [show σ.symm (σ i) = i from σ.symm_apply_apply i] at hv
    exact hv
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  have test := pointed M N e hμ.1.1 (hl ▸ hμ.1.1) hb he σ
    (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim) hι
  obtain ⟨a, haX, haσ, haY, _⟩ := test.mpr
    ⟨fun i => i.elim, infra_82_sgt_pempty_of_marks e he σ hmark⟩
  exact ⟨a, haX, haσ, haY⟩

/-- Every marked pair on a refined Infra86 level has a positional isomorphism to its
canonical representative. The base isomorphism is the one supplied by `presentIso`. -/
theorem Infra86Ready.canonicalPair_covers_positional
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ (Tpoint Tamalg : Set Cardinal.{u})
      (_hpoint : EligibleSubclass W.eligible Tpoint)
      (_hamalg : EligibleSubclass W.eligible Tamalg),
      Tpoint ⊆ T ∧ Tamalg ⊆ T ∧
      (∀ μ, μ ∈ Tamalg → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      (∀ (hTpoint : Tpoint ⊆ T) (hTamalg : Tamalg ⊆ T)
        {μ : Cardinal.{u}} (hμ : μ ∈ Tpoint ∩ Tamalg)
        (M : MarkedPair K S W P) (hM : M.μ = μ),
        let N := ready.canonicalPair hR (hTpoint hμ.1)
        ∃ a : MarkedArrow K S W P M N,
          a.markMap = M.realEq.trans
            (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm) ∧
          (∀ v, Function.Bijective (a.onX.onVertex v)) ∧
          ∀ v, Function.Bijective (a.onY.onVertex v)) := by
  obtain ⟨U, V, hu, hv, su, sv, am, lift⟩ := infra_82_positional_iso_extension
    (ready.subclass.trans hR) hW harr hiso hcompIso hElig
  refine ⟨U, V, hu, hv, su, sv, am, ?_⟩
  intro sub _ μ hμ M hM N
  have hl := hM.trans (ready.canonicalPair_level hR (sub hμ.1)).symm
  obtain ⟨f, hf, _⟩ := source.presentIso M N
    (hM.symm ▸ ready.template_levels (sub hμ.1)) hl
  obtain ⟨a, he, hs, hy⟩ := lift M N (hM.symm ▸ hμ) hl f.onX f.onX_arrow hf
  exact ⟨a, hs, fun v => he ▸ hf v, hy⟩

end
end AEC
