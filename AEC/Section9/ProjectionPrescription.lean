module

public import AEC.Section9.IteratedIncrement
public import AEC.Section9.ProjectionStationarity
public import AEC.Section7.infra_78s_es_galois
public import AEC.Section7.infra_79s_m76_restrict
public import AEC.Section7.infra_79s_tied_type

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'}
  {P : SchemeProjection C D}

/-- Compose bounded diagram comparisons from successive Galois identifications, without requiring
their tuple hosts to have one common level. -/
theorem infra_9_3_diagramEq_of_sameGalois_chain
    {μ : Cardinal.{u}} {hμ : μ ∈ D.eligible} {X : D.Object μ hμ}
    {p q r s : TupleOver K S' D hμ X}
    (e₁ : p.idx ≃ q.idx) (e₂ : q.idx ≃ r.idx) (e₃ : r.idx ≃ s.idx)
    (h₁ : SameGaloisType p q e₁ (Equiv.refl _))
    (h₂ : SameGaloisType q r e₂ (Equiv.refl _))
    (h₃ : SameGaloisType r s e₃ (Equiv.refl _))
    {β : Type u} (Z : β → Occurrence K S' (D.asSystem hμ X))
    (hp : #(p.idx ⊕ β) < p.ν) (hq : #(p.idx ⊕ β) < q.ν)
    (hr : #(p.idx ⊕ β) < r.ν) (hs : #(p.idx ⊕ β) < s.ν) :
    D.DiagramEq (X := p.host) (Y := s.host) (typeJoint (p := p) Z)
      (alignJoint (e₁.trans (e₂.trans e₃)).symm (typeJoint (p := s) Z)) := by
  have hcard₁ : #(p.idx ⊕ β) = #(q.idx ⊕ β) :=
    Cardinal.mk_congr (Equiv.sumCongr e₁ (Equiv.refl β))
  have hcard₁₂ : #(p.idx ⊕ β) = #(r.idx ⊕ β) :=
    Cardinal.mk_congr (Equiv.sumCongr (e₁.trans e₂) (Equiv.refl β))
  have hcard₁₂₃ : #(p.idx ⊕ β) = #(s.idx ⊕ β) :=
    Cardinal.mk_congr (Equiv.sumCongr (e₁.trans (e₂.trans e₃)) (Equiv.refl β))
  have hq₁ : #(q.idx ⊕ β) < p.ν := by rw [← hcard₁]; exact hp
  have hq₂ : #(q.idx ⊕ β) < q.ν := by rw [← hcard₁]; exact hq
  have hr₂ : #(r.idx ⊕ β) < q.ν := by rw [← hcard₁₂]; exact hq
  have hr₃ : #(r.idx ⊕ β) < r.ν := by rw [← hcard₁₂]; exact hr
  have hs₃ : #(s.idx ⊕ β) < r.ν := by rw [← hcard₁₂₃]; exact hr
  have hs₄ : #(s.idx ⊕ β) < s.ν := by rw [← hcard₁₂₃]; exact hs
  have d₁ := infra_79s_diagramEq_of_sameGalois h₁ Z hq₁ hq₂
  have d₁' : D.DiagramEq (X := p.host) (Y := q.host) (typeJoint (p := p) Z)
      (fun i => typeJoint (p := q) Z (Sum.map e₁ id i)) := by
    exact infra_79s_dEq_transport d₁ (Equiv.sumCongr e₁ (Equiv.refl β))
      (xs' := typeJoint (p := p) Z)
      (ys' := fun i => typeJoint (p := q) Z (Sum.map e₁ id i))
      (by intro i; cases i <;> simp [alignJoint])
      (by intro i; cases i <;> simp [alignJoint])
  have d₂ := infra_79s_diagramEq_of_sameGalois h₂ Z hr₂ hr₃
  have d₂' : D.DiagramEq (X := q.host) (Y := r.host)
      (fun i => typeJoint (p := q) Z (Sum.map e₁ id i))
      (fun i => typeJoint (p := r) Z (Sum.map (e₁.trans e₂) id i)) := by
    have d := infra_79s_dEq_transport d₂
      (Equiv.sumCongr (e₁.trans e₂) (Equiv.refl β))
      (xs' := fun i => typeJoint (p := q) Z (Sum.map e₁ id i))
      (ys' := fun i => typeJoint (p := r) Z (Sum.map (e₁.trans e₂) id i))
      (by intro i; cases i <;> simp [alignJoint, Equiv.trans_apply])
      (by intro i; cases i <;> simp [alignJoint, Equiv.trans_apply])
    simpa [Equiv.trans_apply] using d
  have d₃ := infra_79s_diagramEq_of_sameGalois h₃ Z hs₃ hs₄
  have d₃' : D.DiagramEq (X := r.host) (Y := s.host)
      (fun i => typeJoint (p := r) Z (Sum.map (e₁.trans e₂) id i))
      (fun i => typeJoint (p := s) Z (Sum.map (e₁.trans (e₂.trans e₃)) id i)) := by
    have d := infra_79s_dEq_transport d₃
      (Equiv.sumCongr (e₁.trans (e₂.trans e₃)) (Equiv.refl β))
      (xs' := fun i => typeJoint (p := r) Z (Sum.map (e₁.trans e₂) id i))
      (ys' := fun i => typeJoint (p := s) Z
        (Sum.map (e₁.trans (e₂.trans e₃)) id i))
      (by intro i; cases i <;> simp [alignJoint, Equiv.trans_apply])
      (by intro i; cases i <;> simp [alignJoint, Equiv.trans_apply])
    simpa [Equiv.trans_apply, Equiv.symm_trans_apply] using d
  have d := D.diagram_trans _ _ _ _ _ _ (D.diagram_trans _ _ _ _ _ _ d₁' d₂') d₃'
  convert d using 1
  funext i
  cases i <;> simp [alignJoint, Equiv.symm_trans_apply, Equiv.trans_apply]

/-- Compose three exact-position Galois identifications over one base, including when the last
two tuple hosts are at a larger level than the first two. The strict-level case uses only
bounded-diagram recognition; the equal-level case uses same-level amalgamation. -/
theorem infra_9_3_sameGalois_of_chain [CategoricalUnbounded K]
    (W : WorkingScheme K S') (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (hμW : μ ∈ W.eligible) (X : W.Object μ hμW),
          ∀ (p q r s : TupleOver K S' W hμW X)
            (e₁ : p.idx ≃ q.idx) (e₂ : q.idx ≃ r.idx) (e₃ : r.idx ≃ s.idx),
            p.ν = μ → q.ν = μ → r.ν = ν → s.ν = ν → #p.idx < μ →
            SameGaloisType p q e₁ (Equiv.refl _) →
            SameGaloisType q r e₂ (Equiv.refl _) →
            SameGaloisType r s e₃ (Equiv.refl _) →
            SameGaloisType p s (e₁.trans (e₂.trans e₃)) (Equiv.refl _) := by
  obtain ⟨Tstrict, hstrict, recognize⟩ := infra_78s_es_galois W hW T5 hT5
  obtain ⟨Tequal, hequal, amalgamate⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  let T := Tstrict ∩ Tequal
  have hT : EligibleSubclass T5 T := hstrict.inter hequal
  have hTail : Tail W.eligible T :=
    ⟨fun _ h => hT5.1 (hT.1 h), hT.2.1⟩
  refine ⟨T, hT, hTail, ?_⟩
  intro μ hμ ν hν hle hμW X p q r s e₁ e₂ e₃ hpν hqν hrν hsν hidx h₁ h₂ h₃
  have hμstrict : μ ∈ Tstrict := hμ.1
  have hνstrict : ν ∈ Tstrict := hν.1
  rcases lt_or_eq_of_le hle with hμν | hμν
  · apply recognize μ ν hμstrict hνstrict hμν hμW
      p s (e₁.trans (e₂.trans e₃)) hpν hsν hidx
    intro β Z hβ
    have hsum : #(p.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμW) hidx hβ
    have hpbound : #(p.idx ⊕ β) < p.ν := by rw [hpν]; exact hsum
    have hqbound : #(p.idx ⊕ β) < q.ν := by rw [hqν]; exact hsum
    have hrbound : #(p.idx ⊕ β) < r.ν := by rw [hrν]; exact hsum.trans_le hμν.le
    have hsbound : #(p.idx ⊕ β) < s.ν := by rw [hsν]; exact hsum.trans_le hμν.le
    exact infra_9_3_diagramEq_of_sameGalois_chain e₁ e₂ e₃ h₁ h₂ h₃ Z
      hpbound hqbound hrbound hsbound
  · have hμν' : μ = ν := hμν
    have hμequal : μ ∈ Tequal := hμ.2
    have hap := amalgamate μ hμequal hμW
    have hrμ : r.ν = μ := hrν.trans hμν'.symm
    have hsμ : s.ν = μ := hsν.trans hμν'.symm
    let h₂' := infra_79s_sameGalois_reindex h₂ e₂.symm
      (Equiv.refl q.idx) e₂.symm
      (by intro i; simp)
      (by intro i; simp)
    let σ := e₃.symm.trans e₂.symm
    let h₃' := infra_79s_sameGalois_reindex h₃ σ e₂.symm σ
      (by intro i; simp [σ, Equiv.symm_trans_apply, Equiv.apply_symm_apply])
      (by intro i; simp [σ])
    have h₁₂ := infra_79s_trans_at hW hap hqν (by rw [hpν]) hrμ.le
      h₁ h₂'
    have h₁₂₃ := infra_79s_trans_at hW hap hrμ (by rw [hpν]) hsμ.le
      h₁₂ h₃'
    exact infra_79s_sameGalois_reindex h₁₂₃ (e₂.trans e₃)
      (e₁.trans (e₂.trans e₃)) (Equiv.refl s.idx)
      (by intro i; simp [Equiv.trans_apply])
      (by intro i; simp [σ, Equiv.symm_trans, Equiv.trans_assoc])

/-- Same-level retained representatives of the prescribed positions already satisfy the
two mixed stationarity laws. No prescription on the full scheme is assumed. -/
theorem SchemeProjection.retainedPrescription_arrows [CategoricalUnbounded K]
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5)
    {r : StationaryPrescription K S' D} (hTied : r.TiedAlongGeneral) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem (Tail.mem hT hμ) X)
            (C.asSystem (Tail.mem hT hν) Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (t : P.RetainedOver _ X) (q : P.RetainedOver _ Y)
          (et : t.idx ≃ Fin r.n) (eq : q.idx ≃ Fin r.n),
          t.ν = μ → q.ν = ν →
          SameGaloisType t.toProj (r.assign _ (P.obj X))
            (et.trans (r.arity _ _).symm) (Equiv.refl _) →
          SameGaloisType q.toProj (r.assign _ (P.obj Y))
            (eq.trans (r.arity _ _).symm) (Equiv.refl _) →
          SameGaloisType t.toFull (q.toFull.restrict f hf) (et.trans eq.symm) (Equiv.refl _) ∧
            General.IsTiedFreeMixed f t.toFull q.toFull (et.trans eq.symm) := by
  have hT5D : EligibleSubclass D.eligible T5 :=
    ⟨fun _ h => P.levels (hT5.1 h), hT5.2⟩
  obtain ⟨TD, hTD, hTailD, hChainD⟩ :=
    infra_9_3_sameGalois_of_chain D hD T5 hT5D
  obtain ⟨TP, hTP, hTailP, hProjected⟩ :=
    P.tiedAlongArrow_iff_toProj hC hD hP T5 hT5
  let T := TD ∩ TP
  have hT : EligibleSubclass T5 T := hTD.inter hTP
  have hTail : Tail C.eligible T :=
    ⟨fun _ h => hT5.1 (hT.1 h), hT.2.1⟩
  refine ⟨T, hT, hTail, ?_⟩
  intro μ hμ ν hν hle X Y f hf t q et eq htν hqν htProj hqProj
  let hμC := Tail.mem hTail hμ
  let hνC := Tail.mem hTail hν
  let hμD := P.levels hμC
  let hνD := P.levels hνC
  let PX := P.obj X
  let PY := P.obj Y
  let fD := P.arr X Y f hf
  let hfD := P.arr_permitted X Y f hf
  let rootX := r.assign hμD PX
  let rootY := r.assign hνD PY
  let eX := et.trans (r.arity hμD PX).symm
  let eY := eq.trans (r.arity hνD PY).symm
  let eR := (r.arity hμD PX).trans (r.arity hνD PY).symm
  let e := eX.trans (eR.trans eY.symm)
  let tP := t.toProj
  let qP := q.toProj
  let qPR := TupleOver.restrict fD hfD qP
  let rootYR := TupleOver.restrict fD hfD rootY
  have htLevel : tP.ν = μ := htν
  have hqLevel : qP.ν = ν := hqν
  have hrootXLevel : rootX.ν = μ := r.assign_level hμD PX
  have hrootYLevel : rootY.ν = ν := r.assign_level hνD PY
  have heX : SameGaloisType tP rootX eX (Equiv.refl _) := by
    simpa [tP, rootX, eX] using htProj
  have heY : SameGaloisType qP rootY eY (Equiv.refl _) := by
    simpa [qP, rootY, eY] using hqProj
  have hroot := hTied PX PY fD hfD
  have heYR : SameGaloisType rootYR qPR eY.symm (Equiv.refl _) := by
    have h := infra_79s_sameGalois_restrict fD hfD (SameGaloisType.symm heY)
    have h' := infra_79s_sameGalois_reindex h eY.symm eY.symm
      (Equiv.refl qP.idx)
      (by intro i; change eY i = eY i; rfl)
      (by intro i; change i = eY.symm (eY i); exact (Equiv.symm_apply_apply eY i).symm)
    simpa [rootYR, qPR, TupleOver.restrict] using h'
  have eFin : e = et.trans eq.symm := by
    ext i
    simp [e, eX, eR, eY, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hidx : #rootX.idx < μ := by
    let eFin : Fin r.n ≃ ULift.{u} (Fin r.n) := Equiv.ulift.symm
    calc
      #rootX.idx = #(ULift.{u} (Fin r.n)) :=
        Cardinal.mk_congr ((r.arity hμD PX).trans eFin)
      _ < ℵ₀ := Cardinal.lt_aleph0_of_finite _
      _ ≤ μ := D.eligible_infinite μ hμD
  have htidx : #tP.idx < μ := (Cardinal.mk_congr eX).trans_lt hidx
  have htypeProj := hChainD μ hμ.1 ν hν.1 hle
    (hμW := hμD) (X := PX) (p := tP) (q := rootX) (r := rootYR) (s := qPR)
    eX eR eY.symm htLevel hrootXLevel
    (by change rootYR.ν = ν; exact hrootYLevel)
    (by change qPR.ν = ν; exact hqLevel)
    htidx heX hroot.1 heYR
  have heY' : SameGaloisType qP rootY (Equiv.refl qP.idx) eY.symm := by
    exact infra_79s_sameGalois_reindex heY eY.symm (Equiv.refl qP.idx) eY.symm
      (by intro i; change i = eY.symm (eY i); exact (Equiv.symm_apply_apply eY i).symm)
      (by intro i; change eY i = eY i; rfl)
  have heY'' : SameGaloisType rootY qP eY.symm (Equiv.refl qP.idx) :=
    SameGaloisType.symm heY'
  have htiedProjRight := infra_79s_tiedFreeMixed_right_congr fD
    (q := rootX) (qB := rootY) (qB' := qP) eR eY.symm hroot.2
    heY'' hidx
    (by rw [hrootYLevel]; exact hle) (by rw [hqLevel]; exact hle)
  have hdiagProj : ∀ {β : Type u} (Z : β → Occurrence K S' (D.asSystem hμD PX)),
      #β < μ →
      D.DiagramEq (X := tP.host) (Y := rootX.host) (typeJoint (p := tP) Z)
        (fun s => typeJoint (p := rootX) Z (Sum.map eX id s)) := by
    intro β Z hβ
    have hs : #(rootX.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (D.eligible_infinite μ hμD) hidx hβ
    have hsT : #(rootX.idx ⊕ β) < tP.ν := by simpa [htLevel] using hs
    have hsR : #(rootX.idx ⊕ β) < rootX.ν := by
      simpa [hrootXLevel] using hs
    have d := infra_79s_diagramEq_of_sameGalois heX Z hsT hsR
    exact infra_79s_dEq_transport d (Equiv.sumCongr eX (Equiv.refl β))
      (by
        intro s
        cases s with
        | inl i =>
          apply congrArg (fun j => typeJoint Z (Sum.inl j))
          exact (Equiv.symm_apply_apply eX i).symm
        | inr b => exact rfl)
      (by
        intro s
        cases s with
        | inl i => exact rfl
        | inr b => exact rfl)
  have htiedProj := infra_79s_tiedFreeMixed_left_congr fD
    (q := rootX) (q' := tP) (qB := qP) (eB := eR.trans eY.symm) eX
    htiedProjRight hdiagProj
  have hprojPair : SameGaloisType tP qPR e (Equiv.refl qPR.idx) ∧
      General.IsTiedFreeMixed fD tP qP e := by
    constructor
    · exact htypeProj
    · exact htiedProj
  have hretPair :=
    (hProjected μ hμ.2 ν hν.2 hle X Y f hf t q e htν hqν htidx).mpr hprojPair
  rwa [eFin] at hretPair

/-- A prescription lifted from a projection is mixed tied-stationary on a sufficiently closed
tail, provided the projected prescription is. This also covers full representatives which
are only Galois-equivalent to the retained ones. -/
theorem SchemeProjection.liftsPrescription_tiedAlongGeneral [CategoricalUnbounded K]
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5)
    {p : StationaryPrescription K S C} {r : StationaryPrescription K S' D}
    (hLifts : P.LiftsPrescription p r) (hTied : r.TiedAlongGeneral) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem (Tail.mem hT hμ) X)
            (C.asSystem (Tail.mem hT hν) Y))
          (hf : C.permitted (X := X) (Y := Y) f),
          SameGaloisType (p.assign (Tail.mem hT hμ) X)
            ((p.assign (Tail.mem hT hν) Y).restrict f hf)
            ((p.arity _ X).trans (p.arity _ Y).symm) (Equiv.refl _) ∧
          General.IsTiedFreeMixed f (p.assign (Tail.mem hT hμ) X)
            (p.assign (Tail.mem hT hν) Y) ((p.arity _ X).trans (p.arity _ Y).symm) := by
  obtain ⟨TC, hTC, _, hChainC⟩ := infra_9_3_sameGalois_of_chain C hC T5 hT5
  obtain ⟨TP, hTP, _, retained⟩ := P.retainedPrescription_arrows hC hD hP T5 hT5 hTied
  let T := TC ∩ TP
  have hT : EligibleSubclass T5 T := hTC.inter hTP
  have hTail : Tail C.eligible T := ⟨fun _ h => hT5.1 (hT.1 h), hT.2.1⟩
  refine ⟨T, hT, hTail, ?_⟩
  intro μ hμ ν hν hle X Y f hf
  let hμC := Tail.mem hTail hμ
  let hνC := Tail.mem hTail hν
  obtain ⟨hn, hLift⟩ := hLifts
  obtain ⟨t, et, htν, htFull, htProj⟩ := hLift μ hμC X
  obtain ⟨q, eq, hqν, hqFull, hqProj⟩ := hLift ν hνC Y
  let e := et.trans eq.symm
  have hret := retained μ hμ.2 ν hν.2 hle X Y f hf t q
    (et.trans (finCongr hn)) (eq.trans (finCongr hn)) htν hqν htProj hqProj
  have hpos : (et.trans (finCongr hn)).trans (eq.trans (finCongr hn)).symm = e := by
    ext i
    simp [e, Equiv.trans_apply, Equiv.symm_trans_apply]
  rw [hpos] at hret
  let pX := p.assign hμC X
  let pY := p.assign hνC Y
  let pYR := pY.restrict f hf
  let e1 := (et.trans (p.arity hμC X).symm).symm
  let e3 := eq.trans (p.arity hνC Y).symm
  have hpidx : #pX.idx < μ := by
    let eFin : Fin p.n ≃ ULift.{u} (Fin p.n) := Equiv.ulift.symm
    calc
      #pX.idx = #(ULift.{u} (Fin p.n)) :=
        Cardinal.mk_congr ((p.arity hμC X).trans eFin)
      _ < ℵ₀ := Cardinal.lt_aleph0_of_finite _
      _ ≤ μ := C.eligible_infinite μ hμC
  have hqRestrict := infra_79s_sameGalois_restrict f hf hqFull
  have htFullIdx : #t.toFull.idx < μ := by
    exact (Cardinal.mk_congr (et.trans (p.arity hμC X).symm)).trans_lt hpidx
  have h1Full : SameGaloisType pX t.toFull e1 (Equiv.refl t.toFull.idx) := by
    exact infra_79s_sameGalois_reindex (SameGaloisType.symm htFull) e1 e1
      (Equiv.refl t.toFull.idx)
      (by intro i; rfl)
      (by
        intro i
        change i = e1 (e1.symm i)
        exact (Equiv.apply_symm_apply e1 i).symm)
  have htypeFull := hChainC μ hμ.1 ν hν.1 hle
    (hμW := hμC) (X := X) (p := pX) (q := t.toFull)
    (r := q.toFull.restrict f hf) (s := pYR) e1 e e3
    (by simpa [pX] using p.assign_level hμC X) htν
    hqν
    (by change pY.ν = ν; exact p.assign_level hνC Y)
    hpidx h1Full hret.1 hqRestrict
  have hmap : e1.trans (e.trans e3) =
      (p.arity hμC X).trans (p.arity hνC Y).symm := by
    ext i
    simp [e1, e, e3, Equiv.trans_apply, Equiv.symm_trans_apply]
  have htypeFinal : SameGaloisType pX pYR
      ((p.arity hμC X).trans (p.arity hνC Y).symm) (Equiv.refl pYR.idx) := by
    rw [← hmap]
    exact htypeFull
  have htiedFullRight := infra_79s_tiedFreeMixed_right_congr f
    (q := t.toFull) (qB := q.toFull) (qB' := pY) e e3 hret.2 hqFull
    htFullIdx (by change μ ≤ q.ν; rw [hqν]; exact hle)
    (by rw [p.assign_level hνC Y]; exact hle)
  have hdiagFull : ∀ {β : Type u} (Z : β → Occurrence K S (C.asSystem hμC X)),
      #β < μ →
      C.DiagramEq (X := pX.host) (Y := t.toFull.host) (typeJoint (p := pX) Z)
        (fun s => typeJoint (p := t.toFull) Z (Sum.map e1 id s)) := by
    intro β Z hβ
    have hs : #(t.toFull.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (C.eligible_infinite μ hμC) htFullIdx hβ
    have hsT : #(t.toFull.idx ⊕ β) < pX.ν := by
      simpa [pX, p.assign_level hμC X] using hs
    have hsR : #(t.toFull.idx ⊕ β) < t.toFull.ν := by
      simpa [htν, RetainedOver.toFull] using hs
    have d := infra_79s_diagramEq_of_sameGalois h1Full Z hsT hsR
    exact infra_79s_dEq_transport d (Equiv.sumCongr e1 (Equiv.refl β))
      (by
        intro s
        cases s with
        | inl i => simp [alignJoint, Equiv.symm_apply_apply]
        | inr b => rfl)
      (by
        intro s
        cases s with
        | inl i => rfl
        | inr b => rfl)
  have htiedFull := infra_79s_tiedFreeMixed_left_congr f
    (q := t.toFull) (q' := pX) (qB := pY) (eB := e.trans e3) e1
    htiedFullRight hdiagFull
  have htiedFinal : General.IsTiedFreeMixed f pX pY
      ((p.arity hμC X).trans (p.arity hνC Y).symm) := by
    rw [← hmap]
    exact htiedFull
  exact ⟨htypeFinal, htiedFinal⟩

end
end AEC
