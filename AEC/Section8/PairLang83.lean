module

public import AEC.Section8.LSRet83
public import AEC.Section8.LabLang83

/-!
# Lemma 8.3: the pair language `τ(K)` + LS witnesses + `ret` + old template labels
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal Hull83

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)

/-- The pair language. -/
abbrev pairLang : Language.{u, u} := (retLang K).sum (Lab83.labLang E)

/-- The inclusion of the LS language into the pair language. -/
abbrev pairInl : lsLang K →ᴸ pairLang E :=
  (LHom.sumInl : retLang K →ᴸ pairLang E).comp (LHom.sumInl : lsLang K →ᴸ retLang K)


/-- The pair language with a second label copy for the `Y`-sort. -/
abbrev pairLang2 : Language.{u, u} := (pairLang E).sum (Lab83.labLang E)


/-- **The three-copy pair language** (`X`-sort labels restricted to `X`, `Y`-sort labels
transported along `Y ≅ F(Z)`, full labels for the `L`-sort). -/
abbrev pairLang3 : Language.{u, u} := (pairLang2 E).sum (Lab83.labLang E)


end LS83
end AEC
