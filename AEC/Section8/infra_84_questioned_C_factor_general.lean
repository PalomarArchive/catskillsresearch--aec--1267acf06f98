module

public import AEC.Section8.infra_84_layout_type_general
public import AEC.Section5.PackageClauses
public import AEC.Section5.NamedWorkingScheme

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-425
- step: The questioned C-parameters factor through A_{H'}.

The paper first puts the questioned `C`-tuple inside `V`, then embeds `V` into
`A_{H'}` over `A`, and finally maps `A_{H'}` into `C`. This helper records that
factorization at the occurrence level for the assembled layout.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_84_questioned_C_factor_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) :
    ∃ z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH),
      ∀ i, F.ZC i = B.jAH.mapOcc (z i) := by
  choose y hy using B.hcover
  refine ⟨fun i => B.emb.mapOcc (y i), fun i => ?_⟩
  calc
    F.ZC i = B.jVC.mapOcc (y i) := hy i
    _ = (SystemArrow.comp B.emb B.jAH).mapOcc (y i) := by rw [B.hcor]
    _ = B.jAH.mapOcc (B.emb.mapOcc (y i)) := rfl


end
end AEC
