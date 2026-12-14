module

public import AEC.Section11.infra_11_7_template

/-!
- result: Proposition 11.7, term presentations (Stage B3): substitution arrows on term lists
- source: `AEC/Section11/text.md:128`: "Order embeddings and order amalgamation make the diagrams
  natural on term tuples, so Proposition 5.9 also applies."
- clause: Definition 5.2(3) (`AEC/Section5/text.md`): "On term lists diagrams are natural: they
  depend only on labels and the order and equality pattern of all positions used, including in
  comparisons between eligible levels."

Consequences of the fields of `GLPreScheme.TermPresentations` alone (no further property of the
tiled template is used):

* `TermPresentations.arrow_realize`, `exists_arrow_realize`: the substitution arrow of an order
  embedding `f : I ↪o J` sends the term `label(p)` of `pres I` to the term `label(f ∘ p)` of
  `pres J`.
* `TermPresentations.exists_iso_arrow`: an order isomorphism induces a structural isomorphism of
  the presentations, acting on terms in the same way.
* `TermPresentations.arrow_unique`, `arrow_refl`, `arrow_comp`: substitution arrows are determined
  by the order embedding, and are functorial.
* `TermPresentations.exists_amalgam_square`: order amalgamation of two embeddings `X ↪o I`,
  `X ↪o J` of well-orders yields a commuting square of permitted substitution arrows.
* `TermPresentations.exists_amalgam_arrows`: for well-orders `I`, `J` of eligible sizes `μ`, `ν`
  and an order embedding `ρ` of a set `U ⊆ I` into `J`, there are a well-order `Lw` of size
  `max μ ν` and permitted arrows `pres I → pres Lw ← pres J` that send a term on positions in
  `U` and its `ρ`-substitute to the same element.
* `TermPresentations.natural_of_preserved`: the naturality clause of `TermPresentationData`, for
  any relation between lists of occurrences that is symmetric, transitive and preserved by
  permitted arrows on lists bounded at both levels.

**Proof notes (Dec 14).** For a working scheme `W` whose levels are a class `El ⊆ P.eligible`
of levels `≥ b`, with `W.Object μ hμ = P.Object μ (hEl hμ)`, `W.asSystem`, `W.permitted`,
`W.IsStructIso` those of `P` and `W.template = Tp.template` (definitionally), the fields of
`TermPresentationData W` are `Tp.fs`, `Tp.pres (hEl hμ) (hElb μ hμ)`, `Tp.e`, `Tp.e_edge`,
`Tp.arrow`, `Tp.onto`, and `natural` is `Tp.natural_of_preserved El hEl hElb` applied to
`W.DiagramEq`, `W.diagram_symm`, `W.diagram_trans`, `W.diagram_preserved`. This was checked
against a scheme of that form (not kept in the repository, since the diagram fields of that
scheme are Stage B8). The class `El` needs no closure property: `max μ ν` is `μ` or `ν`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- `F` of an order isomorphism is bijective at every vertex. -/
theorem TermTemplate.onOrder_orderIso_bijective {S : SystemShape.{u}} (F : TermTemplate K S)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ≃o J)
    (v : S.Vertex) : Function.Bijective ((F.onOrder f.toOrderEmbedding).onVertex v) := by
  refine ⟨((F.onOrder f.toOrderEmbedding).onVertex v).injective, fun y =>
    ⟨(F.onOrder f.symm.toOrderEmbedding).onVertex v y, ?_⟩⟩
  have h : f.symm.toOrderEmbedding.trans f.toOrderEmbedding =
      (OrderIso.refl J).toOrderEmbedding := by
    ext x
    simp
  rw [← F.onOrder_comp, h, F.onOrder_id]

namespace GLPreScheme.TermPresentations

variable {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {P : GLPreScheme D n L}
  {b : Cardinal.{u}}

/-- A substitution arrow sends the term `label(p)` to the term `label(f ∘ p)`. -/
theorem arrow_realize (Tp : P.TermPresentations b) {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hν : ν ∈ P.eligible) (hbμ : b ≤ μ) (hbν : b ≤ ν) (I J : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ)
    (hJ : #J = ν) (f : I ↪o J)
    (arr : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
      (P.asSystem hν (Tp.pres hν hbν J hJ)))
    (harr : ∀ v x, arr.onVertex v (Tp.e hμ hbμ I hI v x) =
      Tp.e hν hbν J hJ v ((Tp.template.onOrder f).onVertex v x))
    (v : (glShape n).Vertex) (t : SupportTerm (Tp.fs.Lab v) (Tp.fs.arity v) I) :
    arr.onVertex v (Tp.e hμ hbμ I hI v (Tp.fs.realize v t)) =
      Tp.e hν hbν J hJ v
        (Tp.fs.realize v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩) := by
  rw [harr, Tp.fs.realize_map]

/-- **Substitution arrows on terms** (Definition 5.2(2)): the permitted arrow of an order
embedding, with its action on realized terms. -/
theorem exists_arrow_realize (Tp : P.TermPresentations b) {μ ν : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible) (hbμ : b ≤ μ) (hbν : b ≤ ν) (I J : Type u)
    [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J]
    [Nonempty J] (hI : #I = μ) (hJ : #J = ν) (f : I ↪o J) :
    ∃ arr : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
        (P.asSystem hν (Tp.pres hν hbν J hJ)),
      P.permitted (Tp.pres hμ hbμ I hI) (Tp.pres hν hbν J hJ) arr ∧
      (∀ v x, arr.onVertex v (Tp.e hμ hbμ I hI v x) =
        Tp.e hν hbν J hJ v ((Tp.template.onOrder f).onVertex v x)) ∧
      ∀ v (t : SupportTerm (Tp.fs.Lab v) (Tp.fs.arity v) I),
        arr.onVertex v (Tp.e hμ hbμ I hI v (Tp.fs.realize v t)) =
          Tp.e hν hbν J hJ v
            (Tp.fs.realize v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩) := by
  obtain ⟨arr, hperm, harr⟩ := Tp.arrow hμ hν hbμ hbν I J hI hJ f
  exact ⟨arr, hperm, harr, fun v t => Tp.arrow_realize hμ hν hbμ hbν I J hI hJ f arr harr v t⟩

/-- **Order isomorphisms** induce structural isomorphisms of the presentations, acting on terms
by substitution of positions. -/
theorem exists_iso_arrow (Tp : P.TermPresentations b) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hb : b ≤ μ) (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
    [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = μ) (f : I ≃o J) :
    ∃ arr : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hb I hI))
        (P.asSystem hμ (Tp.pres hμ hb J hJ)),
      P.IsStructIso (Tp.pres hμ hb I hI) (Tp.pres hμ hb J hJ) arr ∧
      (∀ v x, arr.onVertex v (Tp.e hμ hb I hI v x) =
        Tp.e hμ hb J hJ v ((Tp.template.onOrder f.toOrderEmbedding).onVertex v x)) ∧
      ∀ v (t : SupportTerm (Tp.fs.Lab v) (Tp.fs.arity v) I),
        arr.onVertex v (Tp.e hμ hb I hI v (Tp.fs.realize v t)) =
          Tp.e hμ hb J hJ v (Tp.fs.realize v
            ⟨t.label, f.toOrderEmbedding ∘ t.pos,
              f.toOrderEmbedding.strictMono.comp t.increasing⟩) := by
  obtain ⟨arr, hperm, harr, hterm⟩ :=
    Tp.exists_arrow_realize hμ hμ hb hb I J hI hJ f.toOrderEmbedding
  refine ⟨arr, ⟨hperm, fun v => ⟨(arr.onVertex v).injective, fun y => ?_⟩⟩, harr, hterm⟩
  obtain ⟨z, rfl⟩ := (Tp.e hμ hb J hJ v).surjective y
  obtain ⟨w, rfl⟩ := (Tp.template.onOrder_orderIso_bijective f v).2 z
  exact ⟨Tp.e hμ hb I hI v w, harr v w⟩

/-- The substitution arrow of an order embedding is determined by its action through the
identifications. -/
theorem arrow_unique (Tp : P.TermPresentations b) {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hν : ν ∈ P.eligible) (hbμ : b ≤ μ) (hbν : b ≤ ν) (I J : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ)
    (hJ : #J = ν) (f : I ↪o J)
    (arr arr' : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
      (P.asSystem hν (Tp.pres hν hbν J hJ)))
    (harr : ∀ v x, arr.onVertex v (Tp.e hμ hbμ I hI v x) =
      Tp.e hν hbν J hJ v ((Tp.template.onOrder f).onVertex v x))
    (harr' : ∀ v x, arr'.onVertex v (Tp.e hμ hbμ I hI v x) =
      Tp.e hν hbν J hJ v ((Tp.template.onOrder f).onVertex v x)) : arr = arr' := by
  refine SystemArrow.ext fun v => Language.Embedding.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (Tp.e hμ hbμ I hI v).surjective y
  rw [harr, harr']

/-- The identity arrow is the substitution arrow of the identity. -/
theorem arrow_refl (Tp : P.TermPresentations b) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hb : b ≤ μ) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ)
    (v : (glShape n).Vertex) (x : ((Tp.template.present I).obj v).carrier) :
    (SystemArrow.refl (P.asSystem hμ (Tp.pres hμ hb I hI))).onVertex v (Tp.e hμ hb I hI v x) =
      Tp.e hμ hb I hI v
        ((Tp.template.onOrder (OrderIso.refl I).toOrderEmbedding).onVertex v x) := by
  rw [Tp.template.onOrder_id]
  rfl

/-- The composite of the substitution arrows of `f` and `g` is the substitution arrow of
`f.trans g`. -/
theorem arrow_comp (Tp : P.TermPresentations b) {μ ν κ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hν : ν ∈ P.eligible) (hκ : κ ∈ P.eligible) (hbμ : b ≤ μ) (hbν : b ≤ ν) (hbκ : b ≤ κ)
    (I J M : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
    [WellFoundedLT J] [Nonempty J] [LinearOrder M] [WellFoundedLT M] [Nonempty M] (hI : #I = μ)
    (hJ : #J = ν) (hM : #M = κ) (f : I ↪o J) (g : J ↪o M)
    (arr : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
      (P.asSystem hν (Tp.pres hν hbν J hJ)))
    (arr' : SystemArrow K (glShape n) (P.asSystem hν (Tp.pres hν hbν J hJ))
      (P.asSystem hκ (Tp.pres hκ hbκ M hM)))
    (harr : ∀ v x, arr.onVertex v (Tp.e hμ hbμ I hI v x) =
      Tp.e hν hbν J hJ v ((Tp.template.onOrder f).onVertex v x))
    (harr' : ∀ v x, arr'.onVertex v (Tp.e hν hbν J hJ v x) =
      Tp.e hκ hbκ M hM v ((Tp.template.onOrder g).onVertex v x))
    (v : (glShape n).Vertex) (x : ((Tp.template.present I).obj v).carrier) :
    (SystemArrow.comp arr arr').onVertex v (Tp.e hμ hbμ I hI v x) =
      Tp.e hκ hbκ M hM v ((Tp.template.onOrder (f.trans g)).onVertex v x) := by
  change arr'.onVertex v (arr.onVertex v (Tp.e hμ hbμ I hI v x)) = _
  rw [harr, harr', Tp.template.onOrder_comp]

/-- **Order amalgamation of two embeddings yields commuting permitted arrows.** For order
embeddings `e : X ↪o I`, `f : X ↪o J` of well-orders of eligible sizes, there are a well-order
`Lw` of size `κ = max μ ν`, embeddings `F : I ↪o Lw`, `H : J ↪o Lw` with `F ∘ e = H ∘ f`, and
permitted substitution arrows forming a commuting square
`pres X → pres I → pres Lw`, `pres X → pres J → pres Lw`. -/
theorem exists_amalgam_square (Tp : P.TermPresentations b) {χ μ ν κ : Cardinal.{u}}
    (hχ : χ ∈ P.eligible) (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible) (hκ : κ ∈ P.eligible)
    (hbχ : b ≤ χ) (hbμ : b ≤ μ) (hbν : b ≤ ν) (hbκ : b ≤ κ) (hκmax : κ = max μ ν)
    (X I J : Type u) [LinearOrder X] [WellFoundedLT X] [Nonempty X] [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (hX : #X = χ) (hI : #I = μ) (hJ : #J = ν) (e : X ↪o I) (f : X ↪o J) :
    ∃ (Lw : Type u) (_ : LinearOrder Lw) (_ : WellFoundedLT Lw) (_ : Nonempty Lw)
      (hLw : #Lw = κ) (F : I ↪o Lw) (H : J ↪o Lw)
      (arre : SystemArrow K (glShape n) (P.asSystem hχ (Tp.pres hχ hbχ X hX))
        (P.asSystem hμ (Tp.pres hμ hbμ I hI)))
      (arrf : SystemArrow K (glShape n) (P.asSystem hχ (Tp.pres hχ hbχ X hX))
        (P.asSystem hν (Tp.pres hν hbν J hJ)))
      (arrF : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
        (P.asSystem hκ (Tp.pres hκ hbκ Lw hLw)))
      (arrH : SystemArrow K (glShape n) (P.asSystem hν (Tp.pres hν hbν J hJ))
        (P.asSystem hκ (Tp.pres hκ hbκ Lw hLw))),
      (∀ x, F (e x) = H (f x)) ∧
      P.permitted (Tp.pres hχ hbχ X hX) (Tp.pres hμ hbμ I hI) arre ∧
      P.permitted (Tp.pres hχ hbχ X hX) (Tp.pres hν hbν J hJ) arrf ∧
      P.permitted (Tp.pres hμ hbμ I hI) (Tp.pres hκ hbκ Lw hLw) arrF ∧
      P.permitted (Tp.pres hν hbν J hJ) (Tp.pres hκ hbκ Lw hLw) arrH ∧
      (∀ v x, arre.onVertex v (Tp.e hχ hbχ X hX v x) =
        Tp.e hμ hbμ I hI v ((Tp.template.onOrder e).onVertex v x)) ∧
      (∀ v x, arrf.onVertex v (Tp.e hχ hbχ X hX v x) =
        Tp.e hν hbν J hJ v ((Tp.template.onOrder f).onVertex v x)) ∧
      (∀ v x, arrF.onVertex v (Tp.e hμ hbμ I hI v x) =
        Tp.e hκ hbκ Lw hLw v ((Tp.template.onOrder F).onVertex v x)) ∧
      (∀ v x, arrH.onVertex v (Tp.e hν hbν J hJ v x) =
        Tp.e hκ hbκ Lw hLw v ((Tp.template.onOrder H).onVertex v x)) ∧
      SystemArrow.comp arre arrF = SystemArrow.comp arrf arrH := by
  have hIinf : ℵ₀ ≤ #I := hI ▸ P.eligible_infinite μ hμ
  obtain ⟨Lw, linL, wfL, neL, F, H, hcard, hFH⟩ := exists_wellOrder_amalgam_card e f hIinf
  have hLw : #Lw = κ := by rw [hcard, hI, hJ, hκmax]
  obtain ⟨arre, he, hee⟩ := Tp.arrow hχ hμ hbχ hbμ X I hX hI e
  obtain ⟨arrf, hf, hfe⟩ := Tp.arrow hχ hν hbχ hbν X J hX hJ f
  obtain ⟨arrF, hF, hFe⟩ := Tp.arrow hμ hκ hbμ hbκ I Lw hI hLw F
  obtain ⟨arrH, hH, hHe⟩ := Tp.arrow hν hκ hbν hbκ J Lw hJ hLw H
  refine ⟨Lw, linL, wfL, neL, hLw, F, H, arre, arrf, arrF, arrH, hFH, he, hf, hF, hH, hee, hfe,
    hFe, hHe, ?_⟩
  have hEq : e.trans F = f.trans H := by
    ext x
    exact hFH x
  refine Tp.arrow_unique hχ hκ hbχ hbκ X Lw hX hLw (e.trans F) _ _
    (Tp.arrow_comp hχ hμ hκ hbχ hbμ hbκ X I Lw hX hI hLw e F arre arrF hee hFe) ?_
  rw [hEq]
  exact Tp.arrow_comp hχ hν hκ hbχ hbν hbκ X J Lw hX hJ hLw f H arrf arrH hfe hHe

/-- **Order amalgamation** (`text.md:128`). For well-orders `I`, `J` of eligible sizes `μ`, `ν`
and an order embedding `ρ` of a set `U` of positions of `I` into `J`, there are a well-order `Lw`
of size `κ = max μ ν`, order embeddings `F : I ↪o Lw`, `H : J ↪o Lw` agreeing through `ρ`, and
their permitted substitution arrows `pres I → pres Lw ← pres J`, which send a term on positions
in `U` and its `ρ`-substitute to the same element of `pres Lw`. -/
theorem exists_amalgam_arrows (Tp : P.TermPresentations b) {μ ν κ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible) (hκ : κ ∈ P.eligible) (hbμ : b ≤ μ)
    (hbν : b ≤ ν) (hbκ : b ≤ κ) (hκmax : κ = max μ ν) (I J : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ)
    (hJ : #J = ν) (U : Set I) (ρ : ↥U ↪o J) :
    ∃ (Lw : Type u) (_ : LinearOrder Lw) (_ : WellFoundedLT Lw) (_ : Nonempty Lw)
      (hLw : #Lw = κ) (F : I ↪o Lw) (H : J ↪o Lw)
      (arrF : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
        (P.asSystem hκ (Tp.pres hκ hbκ Lw hLw)))
      (arrH : SystemArrow K (glShape n) (P.asSystem hν (Tp.pres hν hbν J hJ))
        (P.asSystem hκ (Tp.pres hκ hbκ Lw hLw))),
      (∀ x : ↥U, F x = H (ρ x)) ∧
      P.permitted (Tp.pres hμ hbμ I hI) (Tp.pres hκ hbκ Lw hLw) arrF ∧
      P.permitted (Tp.pres hν hbν J hJ) (Tp.pres hκ hbκ Lw hLw) arrH ∧
      (∀ v x, arrF.onVertex v (Tp.e hμ hbμ I hI v x) =
        Tp.e hκ hbκ Lw hLw v ((Tp.template.onOrder F).onVertex v x)) ∧
      (∀ v x, arrH.onVertex v (Tp.e hν hbν J hJ v x) =
        Tp.e hκ hbκ Lw hLw v ((Tp.template.onOrder H).onVertex v x)) ∧
      ∀ v (t : SupportTerm (Tp.fs.Lab v) (Tp.fs.arity v) I) (hU : ∀ a, t.pos a ∈ U),
        arrF.onVertex v (Tp.e hμ hbμ I hI v (Tp.fs.realize v t)) =
          arrH.onVertex v (Tp.e hν hbν J hJ v (Tp.fs.realize v
            ⟨t.label, fun a => ρ ⟨t.pos a, hU a⟩,
              fun _ _ h => ρ.strictMono (t.increasing h)⟩)) := by
  have hIinf : ℵ₀ ≤ #I := hI ▸ P.eligible_infinite μ hμ
  obtain ⟨Lw, linL, wfL, neL, F, H, hcard, hFH⟩ :=
    exists_wellOrder_amalgam_card (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ hIinf
  have hLw : #Lw = κ := by rw [hcard, hI, hJ, hκmax]
  obtain ⟨arrF, hF, hFe⟩ := Tp.arrow hμ hκ hbμ hbκ I Lw hI hLw F
  obtain ⟨arrH, hH, hHe⟩ := Tp.arrow hν hκ hbν hbκ J Lw hJ hLw H
  refine ⟨Lw, linL, wfL, neL, hLw, F, H, arrF, arrH, hFH, hF, hH, hFe, hHe, fun v t hU => ?_⟩
  rw [hFe, hHe, Tp.fs.realize_map, Tp.fs.realize_map]
  congr 2
  exact SupportTerm.ext_of_label_eq rfl (fun a => hFH ⟨t.pos a, hU a⟩)

/-- **Naturality of term lists** (Definition 5.2(3); `text.md:128` "Order embeddings and order
amalgamation make the diagrams natural on term tuples"). Let `DEq` be a relation between lists
of occurrences in objects of the levels of a class `El` of eligible levels `≥ b`, which is
symmetric, transitive, and preserved by permitted arrows on lists bounded at both levels
(`WorkingScheme.diagram_symm`, `diagram_trans`, `diagram_preserved`). Then a term list on `I` and
the same labels on positions moved by an order embedding `ρ` of a set `U ⊇` all positions used
into `J` are `DEq`-related: this is the `natural` field of `TermPresentationData`. -/
theorem natural_of_preserved (Tp : P.TermPresentations b) (El : Set Cardinal.{u})
    (hEl : El ⊆ P.eligible) (hElb : ∀ μ ∈ El, b ≤ μ)
    (DEq : ∀ {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν)),
      (α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X)) →
      (α → Occurrence K (glShape n) (P.asSystem (hEl hν) Y)) → Prop)
    (symm : ∀ {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν))
      (xs : α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X))
      (ys : α → Occurrence K (glShape n) (P.asSystem (hEl hν) Y)),
      DEq hμ hν X Y xs ys → DEq hν hμ Y X ys xs)
    (trans : ∀ {α : Type u} {μ ν κ : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El) (hκ : κ ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν)) (Z : P.Object κ (hEl hκ))
      (xs : α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X))
      (ys : α → Occurrence K (glShape n) (P.asSystem (hEl hν) Y))
      (zs : α → Occurrence K (glShape n) (P.asSystem (hEl hκ) Z)),
      DEq hμ hν X Y xs ys → DEq hν hκ Y Z ys zs → DEq hμ hκ X Z xs zs)
    (preserved : ∀ {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν))
      (f : SystemArrow K (glShape n) (P.asSystem (hEl hμ) X) (P.asSystem (hEl hν) Y)),
      P.permitted X Y f → ∀ xs : α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X),
      #α < μ → #α < ν →
      DEq hμ hν X Y xs (fun i => ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩))
    {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El) (I J : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ)
    (hJ : #J = ν) {α : Type u} (hαμ : #α < μ) (hαν : #α < ν) (v : α → (glShape n).Vertex)
    (t : ∀ i, SupportTerm (Tp.fs.Lab (v i)) (Tp.fs.arity (v i)) I) (U : Set I)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J) :
    DEq hμ hν (Tp.pres (hEl hμ) (hElb μ hμ) I hI) (Tp.pres (hEl hν) (hElb ν hν) J hJ)
      (fun i => ⟨v i, Tp.e (hEl hμ) (hElb μ hμ) I hI (v i) (Tp.fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, Tp.e (hEl hν) (hElb ν hν) J hJ (v i) (Tp.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩) := by
  have hκ : max μ ν ∈ El := by
    rcases max_choice μ ν with h | h
    · rw [h]; exact hμ
    · rw [h]; exact hν
  obtain ⟨Lw, linL, wfL, neL, hLw, F, H, arrF, arrH, -, hF, hH, -, -, hcomm⟩ :=
    Tp.exists_amalgam_arrows (hEl hμ) (hEl hν) (hEl hκ) (hElb μ hμ) (hElb ν hν)
      (hElb _ hκ) rfl I J hI hJ U ρ
  have h1 := preserved hμ hκ _ _ arrF hF
    (fun i => ⟨v i, Tp.e (hEl hμ) (hElb μ hμ) I hI (v i) (Tp.fs.realize (v i) (t i))⟩)
    hαμ (lt_max_of_lt_left hαμ)
  have h2 := preserved hν hκ _ _ arrH hH
    (fun i => ⟨v i, Tp.e (hEl hν) (hElb ν hν) J hJ (v i) (Tp.fs.realize (v i)
      ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
        fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩)
    hαν (lt_max_of_lt_right hαν)
  have heq : (fun i => (⟨v i, arrF.onVertex (v i)
        (Tp.e (hEl hμ) (hElb μ hμ) I hI (v i) (Tp.fs.realize (v i) (t i)))⟩ :
        Occurrence K (glShape n) (P.asSystem (hEl hκ) (Tp.pres (hEl hκ) (hElb _ hκ) Lw hLw)))) =
      fun i => ⟨v i, arrH.onVertex (v i) (Tp.e (hEl hν) (hElb ν hν) J hJ (v i)
        (Tp.fs.realize (v i) ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩))⟩ :=
    funext fun i => congrArg (Sigma.mk (v i)) (hcomm (v i) (t i) (hU i))
  refine trans hμ hκ hν _ _ _ _ _ _ h1 (symm hν hκ _ _ _ _ ?_)
  rw [heq]
  exact h2

end GLPreScheme.TermPresentations

end
end AEC
