module

public import AEC.Section8.Lemma83PieceMatch
public import AEC.Section8.Lemma83SampleData

@[expose] public section

/-!
# Lemma 8.3, bounded lists: stages (1) and (2) of `infra_83_bounded_list_match`

The first two stages of the proof of `infra_83_bounded_list_match` (see `Lemma83ListStages` for the
full description of the stages and their paper text): (1) the template piece `Stage1Data83`, (2) the
bounded hull match `Stage2Data83` of the sample. They are in their own file so that the sub-stages
of stage (3) (`Lemma83Stage3X`, ...) can use them.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}


/-- **The arity of the sample for the `n`-th nested list.** The entries of `nestedList83 D Piece n`
have horizontal width at most `n + 1` (`PieceSupport83`: `|J| ≤ n` plus the base point); the
positions of the retraction images `r_i(u)` need one more index `i`; comparing two such positions
needs twice that (paper: "The positions representing `r_i(u)` in `J_H` ... require only the
additional index `i`. Comparing two such positions requires at most twice a fixed finite arity"). -/
def arity83 (n : ℕ) : ℕ := 2 * (n + 2)

section Stages

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}


variable (T : Template83Data P Pr X Y incl mk)


end Stages
end AEC
