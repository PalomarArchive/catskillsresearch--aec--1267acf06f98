module

public import AEC.Section11.infra_11_11_pp_levels
public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: The assertion just proved puts each new coordinate in a complementary piece over the preceding system.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: route: `hlift` gives a tied free lift `qB` of the fresh singleton type of `a` along `sf' : X → Y'` (level `qB.ν = μ`; its host is moved to `W.Object μ _` by `cases` on `qB` and `subst`, never a cast of an object); `GLSchemeBase.permitted_iff` gives the pointed geometric arrow of `qB.incl`; `hfree` (the first assertion of Claim 11.11) makes its value a coordinate `d` at label `s`, fresh over `Y'`; the reindexing `PUnit ≃ PUnit` is the identity by `Subsingleton.elim`.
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
