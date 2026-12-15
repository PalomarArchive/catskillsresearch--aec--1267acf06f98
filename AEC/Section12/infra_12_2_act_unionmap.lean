module

public import AEC.Section12.infra_12_2_act_atomic

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4786
- step: (g') the union map: a matched family covering both tops whose finite parts satisfy (15) is a K-isomorphism of the tops restricting to the prescribed h_s on every proper face.
- excerpt: aec.tex 4786 "The union map is onto and preserves every atomic formula and its negation, because any finite tuple occurs in a stage. It is therefore a K-isomorphism of the tops; the same map criterion also supplies strongness directly. Equality tests in (15) show that its restriction to each proper face is the prescribed h_s."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_unionmap {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (hμ : ls K + aleph0 < μ)
    (hXc : SD.t (ls K + aleph0) ≤ Model.card (X.vertex Finset.univ))
    (hYc : SD.t (ls K + aleph0) ≤ Model.card (Y.vertex Finset.univ))
    {ι : Type u} (a : ι → (X.vertex Finset.univ).carrier) (b : ι → (Y.vertex Finset.univ).carrier)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hm : ∀ F : Set ι, F.Finite → BoundaryMatch SD h μ (fun i : F => a i) (fun i : F => b i)) :
    ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
        e (X.le (Finset.subset_univ s) x) = Y.le (Finset.subset_univ s) (h.onFace s hs x) := by
  have := @infra_12_2_act_atomic.{u}
  sorry

end
end AEC
