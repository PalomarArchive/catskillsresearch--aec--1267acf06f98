module

public import Mathlib.ModelTheory.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Lemma 8.3: the mark as designated terms

The prescription fixes the arity `n` of the mark (`Pr.arity : idx ≃ Fin n`), so the mark is
named by `n` constant symbols.  A set containing the mark values is closed under them, and the
constants realize the mark.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Cardinal

namespace AEC
namespace Mark83

/-- `n` mark constants. -/
def markLang (n : ℕ) : Language.{u, u} where
  Functions k := {_i : ULift.{u} (Fin n) // k = 0}
  Relations _ := PEmpty


end Mark83
end AEC
