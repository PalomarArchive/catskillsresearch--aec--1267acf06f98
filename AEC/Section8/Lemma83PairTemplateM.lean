module

public import AEC.Section8.PairLangM83
public import AEC.Section8.Lemma83MarkValues
public import AEC.Section8.Lemma83StripSat
public import AEC.Section8.LSNested83
public import AEC.Section8.LSRet83
public import Mathlib.Tactic.Linter.Style
public import AEC.Section8.HullBundle83
public import AEC.Section8.PairLang83
public import AEC.Section8.PairLangR83
public import AEC.Section8.HullSubBundle83
public import Mathlib.Tactic.Linter.HaveILetI
public import AEC.Section8.ChartRel83

@[expose] public section

/-!
# Lemma 8.3 for the Prop 5.6 scheme: the template with the mark as designated terms

As `Lemma83PairTemplateR4`, with the mark constants (`Fin Pr.n`, interpreted by the sample's
mark in `Y`) in the `Y`-language `pairLangM2`, and the full language `pairLangM3`.
-/

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The sublanguage maps of the marked chain. -/
abbrev chiM (E : OrderPresentation K) (n : ℕ) : LS83.pairLangR E →ᴸ LS83.pairLangM2 E n :=
  Language.LHom.sumInl

abbrev psiM (E : OrderPresentation K) (n : ℕ) : LS83.pairLangM2 E n →ᴸ LS83.pairLangM3 E n :=
  (Language.LHom.sumInl : (LS83.pairLangM2 E n).sum (Lab83.labLang E) →ᴸ LS83.pairLangM3 E n).comp
    Language.LHom.sumInl

abbrev pairMAdmitted (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  @LS83.LSClosed K N ((LS83.pairInlM3 E n).reduct N)


end AEC
