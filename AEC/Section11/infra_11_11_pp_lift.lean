module

public import AEC.Section11.infra_11_11_pp_levels
public import AEC.Section11.Claim1111
public import AEC.Section11.infra_11_11_pp_push
public import AEC.Section11.infra_11_11_pp_present

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: The assertion just proved puts each new coordinate in a complementary piece over the preceding system.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): split into `infra_11_11_pp_present` and `infra_11_11_pp_push`, and takes `hD`, `hls0` (passed down from `infra_11_11_remaining` through `product`, `product_pos`, `pp_chain`, `pp_step`; not a new paper hypothesis). Reason: `hlift` gives a tied free lift `qB` whose inclusion `Y' → qB.host` is permitted, i.e. an arrow of Definition 11.1 (aec.tex 4280 "a witnessing partition for X extends to a witnessing partition for Y"), but `FreeLiftFresh` reads freshness against the named pieces and needs a piece-carrying `GeometricArrow`. Route: `cases qB`, `subst` its level; `pp_present` re-presents the host (pieces re-chosen by Lemma 11.4); `pp_push` moves the tied free lift there; `hfree` (the first assertion of Claim 11.11) gives freshness of its value `d`; the reindexing `PUnit ≃ qB.idx` is handled pointwise on the anchored lists.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (Y' : W.Object μ (Tail.mem hT hμ)) (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf') (geo' : GeometricArrow K (Gd.G X) (Gd.G Y'))
    (hpt' : geo'.IsPointed (Gd.P X) (Gd.P Y'))
    (hface' : SchemeFacesAgree geo' sf' (Gd.F X) (Gd.F Y'))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ((Gd.G Y).vertex s).carrier)
    (hfa : JointlyFreshIndexed geo (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a)) :
    ∃ (Y'' : W.Object μ (Tail.mem hT hμ)) (g : SystemArrow K S (W.asSystem _ Y') (W.asSystem _ Y''))
      (hg : W.permitted (X := Y') (Y := Y'') g) (geo'' : GeometricArrow K (Gd.G Y') (Gd.G Y'')),
      geo''.IsPointed (Gd.P Y') (Gd.P Y'') ∧ SchemeFacesAgree geo'' g (Gd.F Y') (Gd.F Y'') ∧
      ∃ d : ((Gd.G Y'').vertex s).carrier,
        JointlyFreshIndexed geo'' (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => d) ∧
        General.IsTiedFree sf' (asTuple sf hsf (fun _ : PUnit.{u+1} => (Gd.F Y).toOccurrence (⟨s, hs, a⟩ : Coordinate (Gd.G Y))))
          (asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨s, hs, d⟩ : Coordinate (Gd.G Y'')))) (Equiv.refl _) := by
  sorry

end
end AEC
