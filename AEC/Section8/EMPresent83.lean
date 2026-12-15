module

public import AEC.Section8.EMExtend83
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

/-!
# Lemma 8.3: the generic Ehrenfeucht–Mostowski order presentation

Port of `AEC.Section2.Presentation` (lines 832–1528: labels, realization, finite-support
submodels, skeleton, cardinality bounds, pattern determination) from Section 2's specific
pieces to any finite-piece functor `F : FinPieces K` equipped with enumeration data
`E : PieceEnum F`: a small label set enumerating every piece, and a distinguished singleton
element whose two copies in the two-element piece differ.  The result
`PieceEnum.presentation E : OrderPresentation K` is the order presentation whose values are
`F`'s generic EM values (`FinPieces.limit`) with the maps `gEmMap`.  Section 2's
`emOrderPresentation` is the instance `section2Enum` for `section2Pieces`.
-/

@[expose] public section

namespace AEC
namespace EM83

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- Enumeration data on a finite-piece functor. -/
structure PieceEnum (F : FinPieces K) where
  Lab : Type u
  lab_small : #Lab ≤ ls K
  enum : ∀ k, Lab → (F.obj k).carrier
  surj : ∀ k, Function.Surjective (enum k)
  skelLab : Lab
  skel_distinct : ∀ {l : ℕ} (e e' : Fin 1 ↪o Fin (l + 1)), e 0 ≠ e' 0 →
    F.map e (enum 0 skelLab) ≠ F.map e' (enum 0 skelLab)

variable {F : FinPieces K} {E : PieceEnum F}

/-- Labels: a positive arity and a piece label. -/
def gLab (E : PieceEnum F) : Type u := ULift {n : ℕ // 0 < n} × E.Lab

def gArity (E : PieceEnum F) (l : gLab E) : ℕ := l.1.down.1


/-! ### Section 2 is an instance

The Section 2 pieces carry the enumerations `pieceEnum` with labels `Enum K`; the
distinguished singleton element is the slot-0 name. -/


end EM83
end AEC
