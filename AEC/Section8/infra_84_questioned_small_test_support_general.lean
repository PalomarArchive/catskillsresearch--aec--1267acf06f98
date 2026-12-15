module

public import AEC.Section8.infra_84_questioned_C_factor_general
public import AEC.Section8.infra_84_constructor_chart_terms_general
public import AEC.Section7.infra_72_testing_tail
public import AEC.Section7.infra_79s_id_testing
public import AEC.Section8.Lemma83GeneralChartsT
public import AEC.Section8.infra_83_XY_natural_general

/-!
- support for Lemma 8.4's questioned small-test extraction.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The comparison clauses of the layout (aec.tex 3411–3413): for bounded `u` from `U` and `z` from
`A_{H'}`, the joint `(u, b, z)` inside `T` and inside `T'` has the type, and the diagram, of the same
list in layout (8) inside `U_{H'}`. This is exactly what `Infra84LayoutTail.built` provides for the
layout `B`; it is the only link between `B` and the ambients `T`, `T'`. -/
def Infra84Built.Compares {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}
    (B : Infra84Built F) : Prop :=
  ∀ {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)), #ι < F.ν →
    ∀ {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)), #β < F.ν →
      SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
      SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
      W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
      W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val


/-- The paper's bounded-separation step for Lemma 8.4 (aec.tex:3414–3416): "its second-part
parameters lie in `A_{H'}`, already embedded into `C`; its first-part parameters lie in the
original `U`". A separating test whose first segment lies in `U` and whose second segment lies
in the built `A_{H'}` (read in `C` through `B.jAH`), of total size at most the bound `b`. -/
structure Infra84QuestionedSmallTest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {P : StationaryPrescription K S W} (b : Cardinal.{u})
    (F : Infra84Frame W P) (B : Infra84Built F) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) where
  ιU' : Type u
  ιAH' : Type u
  ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y)
  ZAH' : ιAH' → Occurrence K S (W.asSystem B.base.hμ B.AH)
  hbound : #ιU' + #ιAH' ≤ b
  hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
    (F.candT v ZU' (fun i => B.jAH.mapOcc (ZAH' i)))
    (F.candT' v' ZU' (fun i => B.jAH.mapOcc (ZAH' i)))


end
end AEC
