module

public import AEC.Section8.infra_86_positional_coverage
public import AEC.Section8.infra_82_mark_positional_general
public import AEC.Section5.NamedWorkingScheme

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The mark coordinates of a canonical pair, read in the order of the assigned tuple. -/
noncomputable def Infra86Ready.canonicalCoordinates {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (i : ULift.{u} (Fin P.n)) : Occurrence K S (W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).Y) :=
  (ready.canonicalPair hR hμ).b
    (( (ready.canonicalPair hR hμ).realEq.trans
        (P.arity (ready.canonicalPair hR hμ).hμ (ready.canonicalPair hR hμ).X)).symm i.down)

/-- Regard a canonical mark coordinate as an occurrence of the upper copy in the doubled pair. -/
noncomputable def Infra86Ready.doubledCanonicalCoordinate {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (i : ULift.{u} (Fin P.n)) :
    Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled :=
  let x := ready.canonicalCoordinates hR hμ i
  ⟨Sum.inr x.1, x.2⟩

/-- A carried canonical tuple and the target's positional tuple are one Galois type over the
target base, with the index equivalence made explicit. -/
private theorem infra86_carried_positional_type
    (M N : MarkedPair K S W P)
    (f : MarkedArrow K S W P M N) (σ : M.bIdx ≃ N.bIdx)
    (h : SameGaloisType
      (asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i)))
      (asTuple N.incl N.incl_arrow N.b) (Equiv.refl _) σ.symm) :
    SameGaloisType
      (asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i)))
      (asTuple N.incl N.incl_arrow N.b) σ (Equiv.refl _) := by
  have h' := infra_82_sgt_uncommon_iso_general h
  simpa [asTuple, Equiv.refl_trans, Equiv.symm_symm] using h'

/-- On a further eligible refinement, the raw diagrams of canonical mark coordinates agree.
The refinement simultaneously supports the positional type theorem and the pointed
isomorphism test; no equality of arbitrary mark maps is assumed. -/
theorem Infra86Ready.canonicalCoordinates_diagramEq
    [CategoricalUnbounded K]
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (hTA : P.TiedAlongGeneral) :
    ∃ Tcoord, ∃ hcoord : EligibleSubclass W.eligible Tcoord,
      ∃ hcoordSub : Tcoord ⊆ T,
      ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
        ready.diagramEq hR hW harr hiso
          (ι := ULift.{u} (Fin P.n))
          (hcoordSub hμ) (hcoordSub hν)
          (fun (i : ULift.{u} (Fin P.n)) => ready.doubledCanonicalCoordinate (hR := hR)
            (hμ := hcoordSub hμ) i)
          (fun (i : ULift.{u} (Fin P.n)) => ready.doubledCanonicalCoordinate (hR := hR)
            (hμ := hcoordSub hν) i) := by
  classical
  let hready : EligibleSubclass W.eligible T := ready.subclass.trans hR
  obtain ⟨Tpoint₀, hTpoint₀, hpointed⟩ :=
    infra_82_pointed_eligible W P hW harr hiso hcompIso hElig
  let Tpoint := Tpoint₀ ∩ T
  have hTpoint : EligibleSubclass W.eligible Tpoint := hTpoint₀.inter hready
  have hpointSub : Tpoint ⊆ T := fun _ h => h.2
  obtain ⟨Tamalg, hTamalg, hamalgSub, hap⟩ :=
    infra_82_amalgam_eligible W hW T hready
  obtain ⟨Tpos, hTpos, hpos⟩ :=
    infra_82_mark_positional_general W P hW hTA T hready
  have hposW : EligibleSubclass W.eligible Tpos := hTpos.trans hready
  let Tcoord := Tpos ∩ Tpoint ∩ Tamalg
  have hcoord : EligibleSubclass W.eligible Tcoord :=
    (hposW.inter hTpoint).inter hTamalg
  have hcoordSub : Tcoord ⊆ T := fun _ hμ => hpointSub hμ.1.2
  refine ⟨Tcoord, hcoord, hcoordSub, ?_⟩
  intro μ ν hμ hν
  obtain ⟨ρ, hsup, hρ⟩ := hcoord.2.1 (μ ⊔ ν)
  have hμρ : μ ≤ ρ := le_sup_left.trans hsup
  have hνρ : ν ≤ ρ := le_sup_right.trans hsup
  let hρT : ρ ∈ T := hpointSub hρ.1.2
  have liftCoord : ∀ {θ} (hθ : θ ∈ Tcoord) (hθρ : θ ≤ ρ),
      ready.diagramEq hR hW harr hiso (hcoordSub hθ) hρT
        (fun i => ready.doubledCanonicalCoordinate (hR := hR)
          (hμ := hcoordSub hθ) i)
        (fun i => ready.doubledCanonicalCoordinate (hR := hR)
          (hμ := hρT) i) := by
    intro θ hθ hθρ
    let hθT := hcoordSub hθ
    let A := ready.canonicalPair hR hθT
    let hρptAm : ρ ∈ Tpoint ∩ Tamalg := ⟨hρ.1.2, hρ.2⟩
    let hρT := hpointSub hρptAm.1
    let N := ready.canonicalPair hR hρT
    let f := ready.canonicalArrow hR hW harr hiso hθT hρT hθρ
    let σpos : A.bIdx ≃ N.bIdx :=
      A.realEq.trans
        (((P.arity A.hμ A.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
    have hApos : A.μ ∈ Tpos := by
      rw [ready.canonicalPair_level hR hθT]
      exact hθ.1.1
    have hNpos : N.μ ∈ Tpos := by
      rw [ready.canonicalPair_level hR hρT]
      exact hρ.1.1
    have hposArrow := hpos A N f hApos hNpos (by
      rw [ready.canonicalPair_level hR hθT, ready.canonicalPair_level hR hρT]
      exact hθρ)
    have hposType := infra86_carried_positional_type A N f σpos hposArrow
    let qcarry := asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i))
    have hposAligned := infra_82_sgt_reindex_general hposType N.realEq
    have hreal :
        SameGaloisType qcarry (P.assign N.hμ N.X) (σpos.trans N.realEq)
          (Equiv.refl _) :=
        General.isolation_trans hW
          (hap N.μ (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.2))
          rfl rfl (P.assign_level N.hμ N.X) hposAligned N.realizes
    let qmark := asTuple N.incl N.incl_arrow N.b
    have hcarryMark :
        SameGaloisType qcarry qmark σpos (Equiv.refl _) := by
      have h := General.isolation_trans hW
        (hap N.μ (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.2))
        rfl (P.assign_level N.hμ N.X) rfl hreal (SameGaloisType.symm N.realizes)
      have h' := infra_82_sgt_uncommon_iso_general h
      have hcomp : (σpos.trans N.realEq).trans N.realEq.symm = σpos := by
        ext i
        simp
      rw [← hcomp]
      exact h'
    let lifted : MarkedPair K S W P := {
      μ := N.μ
      hμ := N.hμ
      X := N.X
      Y := N.Y
      incl := N.incl
      incl_arrow := N.incl_arrow
      bIdx := A.bIdx
      b := fun i => N.b (f.markMap i)
      realEq := σpos.trans N.realEq
      realizes := hreal
      dominated := fun cIdx c hc =>
        infra_82_isolated_reindex_mark_general N.incl N.incl_arrow f.markMap N.b c
          (N.dominated cIdx c hc)
    }
    have hliftρ : lifted.μ = ρ := by
      rw [show lifted.μ = N.μ by rfl, ready.canonicalPair_level hR hρT]
    have hgal :
        SameGaloisType
          (asTuple lifted.incl lifted.incl_arrow
            (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) lifted.b))
          (markedJointOver lifted N (SystemArrow.refl (W.asSystem N.hμ N.X))
            (W.structural_iso N.X N.X (SystemArrow.refl (W.asSystem N.hμ N.X))
              (W.isStructIso_refl N.X))
            σpos (fun i : PEmpty.{u + 1} => i.elim))
          (Equiv.refl _) (Equiv.refl _) := by
      rcases hcarryMark with ⟨ρ', hρ', top, g₁, g₂, hg₁, hg₂, hcomm, hvalues⟩
      refine ⟨ρ', hρ', top, g₁, g₂, hg₁, hg₂, hcomm, ?_⟩
      intro i
      cases i with
      | inl z => cases z
      | inr j =>
          have hv := hvalues (σpos j)
          change g₁.mapOcc (N.b (f.markMap (σpos.symm (σpos j)))) =
            g₂.mapOcc (N.b (σpos j)) at hv
          rw [Equiv.symm_apply_apply] at hv
          change g₁.mapOcc (N.b (f.markMap j)) =
            g₂.mapOcc (N.b (σpos j))
          exact hv
    have hbase :
        ∀ i (x : Occurrence K S (W.asSystem lifted.hμ lifted.X)),
          (fun j : PEmpty.{u + 1} => j.elim) i = lifted.incl.mapOcc x →
            (fun j : PEmpty.{u + 1} => j.elim) i =
              N.incl.mapOcc ((SystemArrow.refl _).mapOcc x) := by
      intro i
      exact i.elim
    have hιempty : #(PEmpty.{u + 1}) < lifted.μ := by
      rw [mk_eq_zero]
      exact aleph0_pos.trans_le (W.eligible_infinite lifted.μ lifted.hμ)
    have htest := hpointed lifted N (SystemArrow.refl (W.asSystem N.hμ N.X))
      (by rw [hliftρ]; exact hρptAm.1.1)
      (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.1.1)
      (fun _ => Function.bijective_id) (W.structural_iso N.X N.X
        (SystemArrow.refl (W.asSystem N.hμ N.X)) (W.isStructIso_refl N.X))
      σpos (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim)
      hιempty
    obtain ⟨a, haXeq, haMap, haY, _⟩ := htest.2 ⟨hbase, hgal⟩
    let g : MarkedArrow K S W P N N := {
      onX := a.onX
      onY := a.onY
      onX_arrow := a.onX_arrow
      onY_arrow := a.onY_arrow
      comm := a.comm
      markMap := f.markMap.symm.trans σpos
      preserves_mark := by
        intro j
        have hv := a.preserves_mark (f.markMap.symm j)
        change a.onY.mapOcc (N.b (f.markMap (f.markMap.symm j))) =
          N.b (a.markMap (f.markMap.symm j)) at hv
        rw [Equiv.apply_symm_apply f.markMap j] at hv
        rw [haMap] at hv
        change a.onY.mapOcc (N.b j) = N.b (σpos (f.markMap.symm j)) at hv
        change a.onY.mapOcc (N.b j) =
          N.b ((f.markMap.symm.trans σpos) j)
        exact hv
    }
    have hσcoord (i : ULift.{u} (Fin P.n)) :
        σpos ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down) =
          (N.realEq.trans (P.arity N.hμ N.X)).symm i.down := by
      simp [σpos, Equiv.trans_assoc]
    have hUpperMap : ∀ i : ULift.{u} (Fin P.n),
        g.onY.mapOcc
            (N.toUpper (f.asDoubled.mapOcc
              (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))) =
          N.toUpper
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) := by
      intro i
      change g.onY.mapOcc
          (N.toUpper (f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))) =
        N.toUpper
          (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
      rw [f.toUpper_map]
      change g.onY.mapOcc
          (f.onY.mapOcc (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) =
        N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)
      have hfmark := f.preserves_mark
        ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)
      change f.onY.mapOcc
          (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)) =
        N.b (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)) at hfmark
      have hgmark := g.preserves_mark
        (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))
      change g.onY.mapOcc
          (N.b (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) =
        N.b (g.markMap (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)))
        at hgmark
      calc
        _ = g.onY.mapOcc
            (N.b (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) := by
              rw [hfmark]
        _ = N.b (g.markMap (f.markMap
            ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) := hgmark
        _ = N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down) := by
              congr 1
              simpa [g, Equiv.trans_apply, Equiv.symm_apply_apply] using hσcoord i
    have hOrbit :
        DoubledPairOrbitEq N N
          (fun i => f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))
          (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) := by
      refine ⟨?_, ⟨g.markMap, g, rfl, ?_, ?_, hUpperMap⟩⟩
      · intro i
        have hv :
            (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)).1 =
            (N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)).1 := by
          have h := hUpperMap i
          rw [f.toUpper_map] at h
          simp only [MarkedPair.toUpper, Infra86Ready.doubledCanonicalCoordinate,
            Infra86Ready.canonicalCoordinates] at h
          simpa only [SystemArrow.mapOcc_fst] using congrArg Sigma.fst h
        change Sum.inr
            (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)).1 =
          Sum.inr
            (N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)).1
        exact congrArg Sum.inr hv
      · intro v
        change Function.Bijective (a.onX.onVertex v)
        rw [haXeq]
        exact Function.bijective_id
      · intro v
        change Function.Bijective (a.onY.onVertex v)
        exact haY v
    have hι : #(ULift.{u} (Fin P.n)) < ρ :=
      (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
        (W.eligible_infinite ρ (hR.1 (ready.subclass.1 hρT)))
    have hOrbit' :
        DoubledPairOrbitEq N N
          (fun i => f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))
          (fun i => (ready.canonicalArrow hR hW harr hiso hρT hρT le_rfl).asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)) := by
      simpa only [ready.canonicalArrow_refl hR hW harr hiso hρT,
        SystemArrow.mapOcc_refl] using hOrbit
    exact ready.diagramEq_of_level hR hW harr hiso hθT hρT hρT
      (by simpa [ready.canonicalPair_level hR hρT] using hθρ)
      le_rfl
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i)
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) hι hOrbit'
  have hleft := liftCoord hμ hμρ
  have hright := liftCoord hν hνρ
  exact ready.diagramEq_trans hR hW harr hiso
    (hcoordSub hμ) hρT (hcoordSub hν)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hμ) i)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hν) i)
    hleft
    (ready.diagramEq_symm hR hW harr hiso (hcoordSub hν) hρT
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hν) i)
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
      hright)

private theorem infra86_coordinate_tail_subclass
   {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
   {W : WorkingScheme K S} {Tcoord T : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) (hcoordSub : Tcoord ⊆ T)
   (μ0 : Cardinal.{u}) :
   EligibleSubclass T (eligibleTail Tcoord μ0) := by
 let hself : EligibleSubclass Tcoord Tcoord :=
   ⟨fun _ h => h, hcoord.2.1, hcoord.2.2⟩
 have htail := hself.tail μ0
 exact ⟨htail.1.trans hcoordSub, htail.2.1, htail.2.2⟩

/-- Pack the ordered coordinate diagram into Section 5's name-preserving working scheme. -/
noncomputable def Infra86Ready.namedCoordinateScheme
   [CategoricalUnbounded K] {Tcoord : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
   (hμ0 : μ0 ∈ Tcoord) (hcoordSub : Tcoord ⊆ T) :
   WorkingScheme K S.doubled :=
 let raw := ready.workingScheme hR hW harr hiso
 let Tnamed := eligibleTail Tcoord μ0
 let hTnamed := infra86_coordinate_tail_subclass hcoord hcoordSub μ0
 let root : raw.Object μ0 (hcoordSub hμ0) := PUnit.unit
 raw.namedWorkingScheme root (ready.doubledCanonicalCoordinate hR (hcoordSub hμ0))
   Tnamed hTnamed
   ((Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
     (W.eligible_infinite μ0 (hcoord.1 hμ0)))
   (fun μ hμ => hμ.2)
   (fun μ hμ => raw.eligible_infinite μ (hTnamed.1 hμ))

/-- Every level above the root in the coordinate tail has its canonical named realization. -/
noncomputable def Infra86Ready.namedCanonicalObject
   [CategoricalUnbounded K] {Tcoord : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
   (hμ0 : μ0 ∈ Tcoord) (hcoordSub : Tcoord ⊆ T)
   (hcoords :
     ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
       ready.diagramEq hR hW harr hiso (hcoordSub hμ) (hcoordSub hν)
         (fun i => ready.doubledCanonicalCoordinate hR (hcoordSub hμ) i)
         (fun i => ready.doubledCanonicalCoordinate hR (hcoordSub hν) i))
   {μ : Cardinal.{u}} (hμ : μ ∈ eligibleTail Tcoord μ0) :
   WorkingScheme.NamedObject (ready.workingScheme hR hW harr hiso)
     PUnit.unit (ready.doubledCanonicalCoordinate hR (hcoordSub hμ0)) μ
     ((infra86_coordinate_tail_subclass hcoord hcoordSub μ0).1 hμ) where
 base := PUnit.unit
 names := fun i =>
   ready.doubledCanonicalCoordinate hR
     (hcoordSub hμ.1) i
 realizes :=
   hcoords hμ0 hμ.1

end
end AEC
