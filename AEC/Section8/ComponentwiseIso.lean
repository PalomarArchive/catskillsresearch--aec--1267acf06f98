module

public import AEC.Section8.MarkedPair
public import AEC.Section7.infra_75_equiv_family_iso

@[expose] public section

namespace AEC

universe u

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- In a componentwise scheme (Section 8), a structural isomorphism is an arrow of the
coded system onto the entire system. Bijectivity alone need not preserve its names. -/
def ComponentwiseIso (W : WorkingScheme K S) : Prop :=
  ∀ {μ} {hμ : μ ∈ W.eligible} (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)),
    W.IsStructIso X Y f ↔ W.permitted X Y f ∧ ∀ v, Function.Bijective (f.onVertex v)

theorem IsOrdinaryScheme.componentwiseIso (h : IsOrdinaryScheme W) : ComponentwiseIso W :=
  fun X Y f => ⟨fun hf => ⟨W.structural_iso X Y f hf, W.isStructIso_bijective X Y f hf⟩,
    fun hf => (h X Y f).2 hf.2⟩

/-- Both inclusions carry the common base's labelled data *onto* the data in their targets.
The commuting triangle therefore fixes their correspondence, even for repeated entries. -/
theorem ComponentwiseIso.overBase {DD : DistinguishedData W}
    (hiso : ComponentwiseIso W) (harr : Section8Arrows W DD) : RecognizesIsoOverBase W := by
  intro μ hμ X Y Z i j f hi hj htri hbij
  apply (hiso Y Z f).2
  refine ⟨(harr Y Z f).2 ⟨f.onVertex_strong, ?_⟩, hbij⟩
  obtain ⟨s, hs⟩ := ((harr X Y i).1 hi).2
  obtain ⟨t, ht⟩ := ((harr X Z j).1 hj).2
  refine ⟨s.symm.trans t, ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := s.surjective a
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨(ht x).1.trans (hs x).1.symm, ?_⟩
  rw [← (hs x).2, ← SystemArrow.mapOcc_comp, htri, (ht x).2]

end AEC
