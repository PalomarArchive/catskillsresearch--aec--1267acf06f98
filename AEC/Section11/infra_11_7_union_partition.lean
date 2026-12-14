module

public import AEC.Section11.infra_11_4_assemble
public import AEC.Section11.infra_11_4_extend_relbasis

/-!
# Extending partial partitions for Proposition 11.7 chain unions

At a chain stage, a coherent union of earlier partition pieces is only a partial family.
Lemma 11.4 extends each member to a relative basis and assembles those bases into a witnessing
partition.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A pointwise relatively independent partial family extends to a witnessing partition. -/
theorem GeometricSystem.exists_witnessingPartition_of_indepOver
    (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D)
    (F : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hF : ∀ s (hs : s ∈ L), X.IndepOver s (F s hs)) :
    ∃ R : ∀ s, s ∈ L → Set (X.vertex s).carrier,
      X.IsWitnessingPartition R ∧ ∀ s (hs : s ∈ L), F s hs ⊆ R s hs := by
  classical
  choose R hFR hR using fun s (hs : s ∈ L) =>
    infra_11_4_extend_relbasis K D hD hls0 X PX hX s (F s hs) (hF s hs)
  exact ⟨R, infra_11_4_assemble K D hD hls0 X PX hX R hR, hFR⟩

end
end AEC
