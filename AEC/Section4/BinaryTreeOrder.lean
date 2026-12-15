module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Order.PiLex
public import AEC.Section2.SmallModel

@[expose] public section

/-!
# Binary-tree parameters for Lemma 4.6

`treeHeight χ` is least infinite with `2^ε > χ`. The order carrier is
`Πₗ (Below ε), Fin 3`. Branches avoid the middle digit; there are `> χ` of them.
Dividers are indexed by `Below χ`.
-/

namespace AEC
section

universe u

open Cardinal Function

/-- Least infinite cardinal `ε` with `2^ε > χ`. -/
noncomputable def treeHeight (χ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {ε : Cardinal.{u} | aleph0 ≤ ε ∧ χ < (2 : Cardinal.{u}) ^ ε}


/-- Lex digit space: `0 < 1 < 2` plays the role of `-1 < 0 < 1`. -/
def TreePoint (χ : Cardinal.{u}) : Type u :=
  Lex (Below (treeHeight χ) → Fin 3)

noncomputable instance TreePoint.instLinearOrder (χ : Cardinal.{u}) :
    LinearOrder (TreePoint χ) :=
  inferInstanceAs (LinearOrder (Lex (Below (treeHeight χ) → Fin 3)))


end
end AEC
