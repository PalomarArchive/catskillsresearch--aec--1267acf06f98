module

public import AEC.Section11.infra_11_10_tb_fresh_stack

/-!
- result: Claim 11.11, internal lemma
- source: aec.tex:4462
- step: Extending pieces along the chain makes the whole tuple jointly fresh over X.
- excerpt: aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: route: `infra_11_10_tb_fresh_stack` stacks the two piece extensions (pieces of `X` in `V` with extra `C`, pieces of `V` in `V'` with extra `C'`) into one over `X` with extra `kg '' C ∪ C'`; the old coordinates go to `kg '' C`, the new one lies in `C'`; distinctness: `kg` is injective at each vertex (an embedding) and `kg '' C` is disjoint from `C'`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_fresh_extend {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X V V' : GeometricSystem K n L} (g : GeometricArrow K X V)
    (kg : GeometricArrow K V V') (gc : GeometricArrow K X V')
    (hgc : ∀ t, (kg.onVertex t).comp (g.onVertex t) = gc.onVertex t)
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (c : ∀ i : Fin k, (V.vertex (labs i.castSucc)).carrier)
    (d : (V'.vertex (labs (Fin.last k))).carrier)
    (hc : JointlyFreshIndexed g (fun i : Fin k => labs i.castSucc) (fun i => hlabs i.castSucc) c)
    (hd : JointlyFreshIndexed kg (fun _ : PUnit.{u+1} => labs (Fin.last k))
      (fun _ => hlabs (Fin.last k)) (fun _ => d)) :
    JointlyFreshIndexed gc labs hlabs
      (Fin.lastCases (motive := fun i => (V'.vertex (labs i)).carrier) d
        (fun i => kg.onVertex (labs i.castSucc) (c i))) := by
  sorry

end
end AEC
