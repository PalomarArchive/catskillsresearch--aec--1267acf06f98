module

public import AEC.Section11.infra_11_11_pp_chain_def
public import AEC.Section11.infra_11_11_pp_levels

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: one link of the chain: a tied free lift of the next singleton type to the preceding extension, fresh over it, extends the jointly fresh tuple and the tied product.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: route: `hlift` (Theorem 6.10 at the level) gives the tied free lift `y` of the singleton type of `b (last k)` along `sf' : X → Y'`; `hfree` (the first assertion of Claim 11.11) makes it fresh over `Y'`; `infra_11_10_tb_fresh_stack` stacks the pieces; `IsProductTied` holds with `x` the old tuple and `y` the lift.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_step (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b)
    (hprev : infra_11_11_ppChain K S W Gd X Y sf hsf k (fun i => labs i.castSucc)
      (fun i => hlabs i.castSucc) (fun i => b i.castSucc)) :
    infra_11_11_ppChain K S W Gd X Y sf hsf (k + 1) labs hlabs b := by
  sorry

end
end AEC
