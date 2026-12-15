module

public import AEC.Section12.ResultsSupport
public import AEC.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: aec.tex:4782
- step: (i3) every boundary occurrence of the target, read in the top through the tiled presentation, is represented by a term of a designated part J_A whose vertex order contains the face's.
- excerpt: aec.tex 4770 "Every proper face is generated on the fixed point positions, all buffers, and its designated tiles, so its chosen representations omit the top-only tile."; 4728 "Let B be the union of the designated term sets E(J_A), with the term representations inherited from E. Occurrences may retain their designated-part tags."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_id_query_out {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ') {X Y : GeometricSystem K n L} {PY : Y.IsPointed D}
    (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY) {m : ℕ}
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] (φ : d.Vertex Finset.univ ≃o TiledOrder Tm.J₀ H)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (A : Finset (Fin m))
    (hA : ∀ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) ∈ TiledOrder.part A)
    (x : (X.vertex s).carrier) :
    ∃ r : SupportTerm Tm.E.lab Tm.E.arity ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ s) (h.onFace s hs x)) := by
  sorry

end
end AEC
