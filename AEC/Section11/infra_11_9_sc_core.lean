module

public import AEC.Section11.infra_11_9_sc_defs
public import AEC.Section11.infra_11_9_sc_exhaust
public import AEC.Section11.infra_11_9_sc_init
public import AEC.Section11.infra_11_9_sc_forth
public import AEC.Section11.infra_11_9_sc_back
public import AEC.Section11.infra_11_9_sc_union

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: aec.tex:4492
- step: the back-and-forth: alternating forth and back steps along the two exhaustions, then the union.
- excerpt: aec.tex 4492-4496 "Construct alternating isomorphisms between subextensions of the two targets. ... A back step applies the same construction with the roles interchanged. The union of these countably many coherent isomorphisms covers both targets"
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_core (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hlev : ∀ μ ∈ T, Ordinal.cof μ.ord = ℵ₀ ∧ ℵ₀ < μ ∧ D.lam0 ≤ μ) :
    ∀ μ (hμ : μ ∈ T), infra_11_9_SchemeAmalgam Gd (Tail.mem hT hμ) := by
  sorry

end
end AEC
