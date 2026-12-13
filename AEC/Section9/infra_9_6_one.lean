module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.MarkLayout
public import AEC.Section7.general_proposition_7_5_scheme_embed
public import AEC.Section7.infra_79s_m76_restrict

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

private theorem cubeShape_one_vertex_cases (v : (cubeShape.{u} 1).Vertex) :
    v = ⟨∅⟩ ∨ v = ⟨Set.univ⟩ := by
  by_cases h : (0 : Fin 1) ∈ v.down
  · right
    apply ULift.ext
    ext i
    fin_cases i
    simp [h]
  · left
    apply ULift.ext
    ext i
    fin_cases i
    simp [h]

/-- In the first marked increment, a boundary map extends to the upper layer by
Proposition 7.5: the axis tuple is all-dominated and its type is transported by
the tied prescription. -/
theorem infra_9_6_one_upper
    {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {C : CubeScheme K 0} (p : StationaryPrescription K _ C.W)
    {D : CubeScheme K 1} (step : CubeScheme.Increment C D p)
    (working : C.IsMarked) (hTA : p.TiedAlongGeneral)
    (hW : IsWorkingPackage C.W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.W.eligible T5) :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ, μ ∈ T → ∀ (hD : μ ∈ D.W.eligible)
        (J Kf : D.W.Object μ hD)
        (h : BoundaryMap K (D.faces hD J) (D.faces hD Kf))
        (hm : h.PreservesMarks D),
        ∃ f : SystemArrow K (cubeShape.{u} 0)
            (C.W.asSystem (step.upper.levels hD) (step.upper.obj J))
            (C.W.asSystem (step.upper.levels hD) (step.upper.obj Kf)),
          C.W.permitted (X := step.upper.obj J) (Y := step.upper.obj Kf) f ∧
          SystemArrow.comp (step.axis J).incl f =
            SystemArrow.comp (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
              (step.axis Kf).incl ∧
          ∀ i, f.mapOcc ((step.axis J).mark i) =
            (step.axis Kf).mark
              (((p.arity (step.lower.levels hD) (step.lower.obj J)).trans
                (p.arity (step.lower.levels hD) (step.lower.obj Kf)).symm) i) := by
  obtain ⟨T75, h75, H75⟩ :=
    general_proposition_7_5_scheme_embed C.W working.package T5 hT5
  obtain ⟨Tap, hAP, HAP⟩ :=
    infra_79s_amalgam_subclass C.W working.package T5 hT5
  let T := T75 ∩ Tap
  have h75W : EligibleSubclass C.W.eligible T75 := EligibleSubclass.trans h75 hT5
  have hAPW : EligibleSubclass C.W.eligible Tap := EligibleSubclass.trans hAP hT5
  have hT : EligibleSubclass C.W.eligible T := h75W.inter hAPW
  refine ⟨T, hT, ?_⟩
  intro μ hμT hD J Kf h hm
  let hμ0 := step.lower.levels hD
  let X := step.lower.obj J
  let X' := step.lower.obj Kf
  let Y := step.upper.obj J
  let Y' := step.upper.obj Kf
  let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
  have he : C.W.permitted (X := X) (Y := X') e :=
    step.lower_permitted working h hm
  let mJ := step.axis J
  let mK := step.axis Kf
  let pX := p.assign hμ0 X
  let pX' := p.assign hμ0 X'
  let σ := (p.arity hμ0 X).trans (p.arity hμ0 X').symm
  let g := SystemArrow.comp e mK.incl
  have hg : C.W.permitted (X := X) (Y := Y') g :=
    C.W.comp e mK.incl he mK.permitted
  let tK := (asTuple mK.incl mK.permitted mK.mark).restrict e he
  let tK' := tK.reindex σ
  have hTied : SameGaloisType pX (pX'.restrict e he) σ (Equiv.refl _) :=
    (hTA X X' e he).1
  have hTied' : SameGaloisType pX (pX'.restrict e he) (Equiv.refl _) σ.symm := by
    exact infra_79s_sameGalois_reindex hTied σ.symm (Equiv.refl _) σ.symm
      (by intro i; exact (σ.symm_apply_apply i).symm) (by intro i; rfl)
  have hK0 : SameGaloisType tK (pX'.restrict e he) (Equiv.refl _) (Equiv.refl _) :=
    infra_79s_sameGalois_restrict e he mK.realizes
  have hK0' : SameGaloisType (pX'.restrict e he) tK (σ.symm) (σ.symm) := by
    exact infra_79s_sameGalois_reindex hK0.symm σ.symm σ.symm σ.symm
      (by intro i; rfl) (by intro i; rfl)
  have hKreindex : SameGaloisType tK tK' σ.symm (Equiv.refl _) := by
    let id := SystemArrow.refl (C.W.asSystem hμ0 tK.host)
    have hid : C.W.permitted (X := tK.host) (Y := tK.host) id :=
      C.W.structural_iso _ _ id (C.W.isStructIso_refl _)
    refine ⟨μ, hμ0, tK.host, id, id, hid, hid, ?_, ?_⟩
    · intro v
      rfl
    · intro i
      change (⟨(tK.val (σ i)).1,
        id.onVertex (tK.val (σ i)).1 (tK.val (σ i)).2⟩ :
          Occurrence K _ (C.W.asSystem hμ0 tK.host)) =
        tK'.val i
      rfl
  have hK' : SameGaloisType (pX'.restrict e he) tK' σ.symm (Equiv.refl _) := by
    exact infra_79s_trans_at working.package (HAP μ hμT.2 (step.lower.levels hD))
      (show tK.ν = μ by rfl)
      (show (pX'.restrict e he).ν ≤ μ by
        change (p.assign hμ0 X').ν ≤ μ
        rw [p.assign_level])
      (show tK'.ν ≤ μ by rfl)
      hK0' hKreindex
  have hTarget : SameGaloisType pX tK' (Equiv.refl _) (Equiv.refl _) := by
    exact infra_79s_trans_at working.package (HAP μ hμT.2 (step.lower.levels hD))
      (show (pX'.restrict e he).ν = μ by
        change (p.assign hμ0 X').ν = μ
        exact p.assign_level hμ0 X')
      (show pX.ν ≤ μ by
        change (p.assign hμ0 X).ν ≤ μ
        rw [p.assign_level])
      (show tK'.ν ≤ μ by rfl)
      hTied' hK'
  haveI : Finite pX.idx := Finite.of_equiv _ (p.arity hμ0 X).symm
  have hidx : #pX.idx < μ :=
    (Cardinal.lt_aleph0_of_finite pX.idx).trans_le (C.W.eligible_infinite μ hμ0)
  have hSource : SameGaloisType pX
      (asTuple mJ.incl mJ.permitted mJ.mark) (Equiv.refl _) (Equiv.refl _) :=
    mJ.realizes.symm
  obtain ⟨f, hf, hcomm, hmark⟩ :=
    H75 μ hμT.1 hμ0 X Y pX mJ.incl mJ.permitted mJ.mark
      (p.assign_level hμ0 X) hidx mJ.dominated hSource
      μ hμ0 Y' g hg (mK.mark ∘ σ) le_rfl
      (by
        change SameGaloisType pX tK' (Equiv.refl _) (Equiv.refl _)
        simpa [tK', tK, TupleOver.restrict, TupleOver.reindex, pX, pX', g] using hTarget)
  refine ⟨f, hf, ?_, hmark⟩
  exact hcomm

end
end AEC
