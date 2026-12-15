module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: aec.tex:4528
- step: all-domination over X + b transfers along a scheme isomorphism Z ≅ U.
- excerpt: aec.tex 4528 "Call its image U."; Definition 7.4 (all-dominated) is stated by types over X, which isomorphisms over X preserve.
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: types over X are computed in hosts; the isomorphism moves each relative isolation witness (DiagramEq transport along k and kinv).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- All-domination is invariant under isomorphisms of the extension (aec.tex 4528). -/
theorem infra_11_12_fh_dominated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Z U : W.Object μ hμ}
    (sz : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz)
    (k : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
    (hk : W.permitted (X := Z) (Y := U) k)
    (kinv : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z))
    (hkinv : W.permitted (X := U) (Y := Z) kinv)
    (hl : ∀ v x, kinv.onVertex v (k.onVertex v x) = x)
    (hr : ∀ v y, k.onVertex v (kinv.onVertex v y) = y)
    {ι : Type u} (b : ι → Occurrence K S (W.asSystem hμ Z)) (hb : AllDominated sz hsz ι b) :
    AllDominated (SystemArrow.comp sz k) (W.comp sz k hsz hk) ι (fun i => k.mapOcc (b i)) := by
  sorry

end
end AEC
