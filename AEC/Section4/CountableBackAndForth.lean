module

public import AEC.Section4.StableDiagramConstruction
public import AEC.Section2.DirectedLimit
public import Mathlib.Data.Finset.Card

/-!
# Countable back-and-forth → isomorphism (Prop 4.3 infra)

English (text.md): countable alternating partial matches; the union bijection preserves the
atomic diagram because every finite tuple appears at some stage.

Packages:
* a bijection that agrees on every finite set with some language embedding is a `Language.Equiv`;
* a compatible exhausting `SameStrongClass` sequence yields such a bijection / isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u

open Classical FirstOrder Cardinal Function

/-! ### Local embeddings → structure equivalence -/


/-! ### SameStrongClass exhaustions -/

/-- A countable back-and-forth sequence of strong-class matches. -/
structure StrongClassBAF (K : AbstractElementaryClass.{u}) (M N : Model K.τ) where
  α : ℕ → Type u
  xs : ∀ n, α n → M.carrier
  ys : ∀ n, α n → N.carrier
  restr : ∀ n, α n → α (n + 1)
  xs_restr : ∀ n i, xs (n + 1) (restr n i) = xs n i
  ys_restr : ∀ n i, ys (n + 1) (restr n i) = ys n i
  matched : ∀ n, SameStrongClass K (xs n) (ys n)
  exh_M : ∀ x : M.carrier, ∃ n i, xs n i = x
  exh_N : ∀ y : N.carrier, ∃ n i, ys n i = y

namespace StrongClassBAF

variable {K : AbstractElementaryClass.{u}} {M N : Model K.τ}


/-- The partial match as a total function on `|M|`. -/
noncomputable def toFun (B : StrongClassBAF K M N) : M.carrier → N.carrier :=
  fun x =>
    B.ys (Classical.choose (B.exh_M x))
      (Classical.choose (Classical.choose_spec (B.exh_M x)))


end StrongClassBAF


end
end AEC
