module

public import AEC.Section9.Projection
public import AEC.Section6.General615

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal General

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'}

namespace General


/-- Convert a list of terms whose vertex labels are retained by a scheme projection
to a retained tuple in the corresponding natural presentation. -/
noncomputable def NaturalPresentation.termRetained
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D)
    {κ : Cardinal.{u}} (hκ : κ ∈ C.eligible) (M : Type u) [LinearOrder M]
    [Nonempty M] [Fact (Adm M)] (hM : #M = κ) {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) M)
    (ht : ∀ a, ∃ v : S'.Vertex, (t a).label.1 = P.vmap v) :
    P.Retained (N.pres hκ M hM) γ :=
  fun a =>
    let v := Classical.choose (ht a)
    ⟨v, Classical.choose_spec (ht a) ▸
      N.e hκ M hM (t a).label.1 (fs.realize (t a).label.1 (sigTerm (t a)))⟩


end General

end AEC

end
