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

/-- Every marked pair on a refined Infra86 level has a positional isomorphism to its
canonical representative. The base isomorphism is the one supplied by `presentIso`; its
mark-index map is fixed by the two realizations and the prescription arities. -/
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
        let N := ready.canonicalPair hR
          (hTpoint hμ.1)
        ∃ a : MarkedArrow K S W P M N,
          a.markMap =
            M.realEq.trans
              (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans
                N.realEq.symm) ∧
          (∀ v, Function.Bijective (a.onX.onVertex v)) ∧
          ∀ v, Function.Bijective (a.onY.onVertex v)) := by
  let hready : EligibleSubclass W.eligible T := ready.subclass.trans hR
  obtain ⟨Tpoint₀, hpoint₀, pointed⟩ :=
    infra_82_pointed_eligible W P hW harr hiso hcompIso hElig
  obtain ⟨Tamalg, hamalg, hsub, amalg⟩ :=
    infra_82_amalgam_eligible W hW T hready
  let Tpoint := Tpoint₀ ∩ T
  have hpointW : EligibleSubclass W.eligible Tpoint := hpoint₀.inter hready
  have hamalgW : EligibleSubclass W.eligible Tamalg := hamalg
  refine ⟨Tpoint, Tamalg, hpointW, hamalgW, ?_, hsub, ?_, ?_⟩
  · intro μ hμ
    exact hμ.2
  · intro μ hμ hμW
    exact amalg μ hμ
  · intro hTpoint hTamalg μ hμ M hM
    let hμready : μ ∈ T := hTpoint hμ.1
    let N := ready.canonicalPair hR hμready
    have hMsource : M.μ ∈ source.source.data.T := by
      rw [hM]
      exact ready.template_levels hμready
    have hlevel : M.μ = N.μ := by
      dsimp [N]
      exact hM.trans (ready.canonicalPair_level hR hμready).symm
    obtain ⟨baseIso, hXbij, _hYbij⟩ := source.presentIso M N hMsource hlevel
    let σpos : M.bIdx ≃ N.bIdx :=
      M.realEq.trans
        (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
    have hμpoint : M.μ ∈ Tpoint₀ := hM ▸ hμ.1.1
    have hNpoint : N.μ ∈ Tpoint₀ := by
      dsimp [N]
      rw [ready.canonicalPair_level hR hμready]
      exact hμ.1.1
    have hMamal : M.μ ∈ Tamalg := hM ▸ hμ.2
    have hap : General.AmalgamationAt W M.hμ :=
      amalg M.μ hMamal
    have htype := infra_82_mark_type_iso_general hW P hiso M N hlevel hap
      baseIso.onX baseIso.onX_arrow hXbij
    have htypePos :
        SameGaloisType (asTuple M.incl M.incl_arrow M.b)
          ((asTuple N.incl N.incl_arrow N.b).restrict baseIso.onX baseIso.onX_arrow)
          σpos (Equiv.refl _) := htype
    have hgal :
        SameGaloisType
          (asTuple M.incl M.incl_arrow (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) M.b))
          (markedJointOver M N baseIso.onX baseIso.onX_arrow σpos
            (fun i : PEmpty.{u + 1} => i.elim))
          (Equiv.refl _) (Equiv.refl _) := by
      rcases htypePos with ⟨ρ, hρ, top, f₁, f₂, hf₁, hf₂, hcomm, hvalues⟩
      refine ⟨ρ, hρ, top, f₁, f₂, hf₁, hf₂, hcomm, ?_⟩
      intro i
      cases i with
      | inl z => cases z
      | inr j =>
          have hv := hvalues (σpos j)
          have hidx : σpos.symm (σpos j) = j :=
            Equiv.symm_apply_apply σpos j
          change f₁.mapOcc (M.b (σpos.symm (σpos j))) =
            f₂.mapOcc (N.b (σpos j)) at hv
          change f₁.mapOcc (M.b j) = f₂.mapOcc (N.b (σpos j))
          calc
            f₁.mapOcc (M.b j) =
                f₁.mapOcc (M.b (σpos.symm (σpos j))) :=
              congrArg (fun x => f₁.mapOcc x) (congrArg M.b hidx.symm)
            _ = f₂.mapOcc (N.b (σpos j)) := hv
    have hι : #(PEmpty.{u + 1}) < M.μ := by
      rw [mk_eq_zero]
      exact aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
    have hpointed := pointed M N baseIso.onX hμpoint hNpoint hXbij
    have hbase :
        ∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
          (fun j : PEmpty.{u + 1} => j.elim) i = M.incl.mapOcc x →
            (fun j : PEmpty.{u + 1} => j.elim) i =
              N.incl.mapOcc (baseIso.onX.mapOcc x) := by
      intro i
      exact i.elim
    have hempty :
        ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
            (fun j : PEmpty.{u + 1} => j.elim) i = M.incl.mapOcc x →
              (fun j : PEmpty.{u + 1} => j.elim) i =
                N.incl.mapOcc (baseIso.onX.mapOcc x)) ∧
          SameGaloisType
            (asTuple M.incl M.incl_arrow
              (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) M.b))
            (markedJointOver M N baseIso.onX baseIso.onX_arrow σpos
              (fun i : PEmpty.{u + 1} => i.elim))
            (Equiv.refl _) (Equiv.refl _)) := ⟨hbase, hgal⟩
    obtain ⟨a, haX, haσ, haY, _⟩ :=
      hpointed baseIso.onX_arrow σpos
        (fun i : PEmpty.{u + 1} => i.elim)
        (fun i : PEmpty.{u + 1} => i.elim) hι |>.2 hempty
    have hAonX : ∀ v, Function.Bijective (a.onX.onVertex v) := by
      intro v
      rw [haX]
      exact hXbij v
    exact ⟨a, haσ, hAonX, haY⟩

end
end AEC
