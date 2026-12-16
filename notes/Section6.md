## Cycle 103: pre-decomposition of Proposition 6.15 (arbitrary strip)

Paper (aec.tex 2761): "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting object by A⁺. Then every same-level extension of A embeds into A⁺ over A."  The existing `infra_615_gap_transfer` needs the strip to contain the standard fibers `ℕ ×ₗ lvlOrder μ`; the paper's strip is arbitrary.  Stubs (FreshStripGeneral.lean): `infra_615_realize_in_substrip` (one substrip, no well-ordered copy) → `infra_615_gap_transfer_arbitrary` (ω-tower, any cut) → `fid_615_arbitrary_strip` → `general_proposition_6_15` (port of the same argument to `WorkingScheme`).

### Cycle 103 fills: 6.15 for an arbitrary strip

`infra_615_realize_at_cut` is now the special case (`Set.range fiberEmb`) of `infra_615_realize_in_substrip`, whose proof is the old one with the fiber replaced by an arbitrary region `Vs` of size µ (Lemma 6.14 colors replaced by the side condition). `FreshStripAbstract.lean` carries the ω-tower over an abstract ambient order (`StripTower`, `infra_615_tower_exhaust`). `fid_615_arbitrary_strip` is the paper's Proposition 6.15 (arbitrary strip, no padding) proved from it, and `infra_615_gap_transfer_arbitrary` its form at a cut of `J` (any lower set).

Re-pointed: `infra_83_samples_strip` now uses `infra_615_strip_enlargement` (from `fid_615_arbitrary_strip`), and the colors chain (`infra_83_samples_saturated_strip`) uses `infra_615_gap_transfer_arbitrary`, dropping the standard-fiber copy `ι` and the cut-nonemptiness hypotheses. `infra_615_two_sided`, `infra_615_cutWitness`, `infra_615_gap_exhaust`, `infra_615_gap_transfer` and the `stripSwap`/`gapIso` helpers are deleted.

`corollary_6_16` is re-pointed: `infra_615_middle_exhaust` (used by `ApproxRetractionProof.lean`) is now a corollary of `fid_615_arbitrary_strip` (moved to `FreshStripGeneral.lean`); the old `middle_step` tower is deleted. The `MSeg`/`segStep` geometry in `FreshStrip.lean` is now unused by any theorem (kept, dead code to remove later).

## Cycle 103: `general_proposition_6_15` — fidelity finding and decomposition plan (not yet stubbed)

**Finding (paper search, aec.tex 2096-2111 and 2761).** The Lean statement `general_proposition_6_15` quantifies over *arbitrary* linear orders `J`, `Jplus` and arbitrary `B : SystemObject`, with `W.template.present Jplus` only a `SystemObject`.  But Definition 5.2(2) grants objects only for well-orders: "For every well-order I of eligible cardinality µ, F (I) is an object of $ C_{µ}.$ ... Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ."  Proposition 6.15 itself lists the extra hypotheses on the presentation `G`: "it has a fixed set of finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the order enlargements and padded orders used. Assume also that these labels represent every element of G(J)."  So the general statement needs, for `G = F = W.template`, exactly these paper hypotheses (objects at level µ for the orders used, order embeddings give permitted arrows); `IsWorkingPackage W` alone supplies them only for well-orders (`HasTermPresentations`).  The class `HasPresentations W F` (`Section5/PackageClauses.lean`) states the all-orders version.  Decision from the paper: restate with the paper's hypotheses on `G` (not a new hypothesis).

**Plan (single-scheme proof ported vertexwise; each a labelled stub once the hypothesis is stated).** (1) `general_615_realize_in_substrip` (T5): tuple of occurrences of a strong µ-extension lifts into `F(J_t)` using `IsSaturated W` (the saturation clause, in place of `SingleModelData.exists_saturation`) and Lemma 6.14 colours; (2) `general_615_tower_step` (T4); (3) `general_615_tower_exhaust` (T4): ω-union of the vertexwise strong maps, with `comm` (naturality with the specified maps) from the term-list naturality of diagrams, and the arrow from `SatisfiesExhaustion W`; (4) assembly with the closure tail of `general_levelClosure` (T3).  The single-scheme counterparts are `infra_615_realize_in_substrip`, `infra_615_tower_step`, `infra_615_tower_exhaust` (`FreshStripAbstract.lean`).

## Cycle 104: `general_proposition_6_15` restated with the paper's G hypotheses, four-step decomposition

**Paper, Prop 6.15 (aec.tex 2761).** "Let C already satisfy the working package. In addition to its fixed
template F, one may use a presentation G with the following properties: it has a fixed set of
finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at
level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the
order enlargements and padded orders used. Assume also that these labels represent every element of G(J).
Require µ to exceed the cardinality of the label set of G and to be closed under the bounds below ...
Then every same-level extension of A embeds into A⁺ over A. In particular this applies to G = F and to
well-ordered presentations."

**Paper, Def 5.2(2) (aec.tex ~2096).** "For every well-order I of eligible cardinality µ, F(I) is an object
of C_µ. ... Substitution of positions along an order embedding induces an arrow, including when the
source and target levels differ. Every object at a level is isomorphic to a well-ordered presentation."
Def 5.2(3): "On term lists diagrams are natural: they depend only on labels and the order and equality
pattern of all positions used, including in comparisons between eligible levels."

**Restatement.** `general_proposition_6_15` now takes `fs : W.template.FiniteSupport` (fixed labels;
`fs.realize_surjective` is "labels represent every element"), the hypothesis `∀ v, #(fs.Lab v) < μ`, and
`G : General.PresentationData W fs μ hμ` (`AEC/Section7/General615.lean`): (a) `pres`, `e`, `e_edge`:
`G(J)` is an object at level µ for every order `J` of size µ, vertexwise identified with `F(J)` commuting
with the specified maps; (b) `arrow`: order embeddings give permitted arrows; (d) `natural`: `DiagramEq` of
term lists is unchanged when the positions used move along an order embedding of the position set. `B` is
now a `W.Object` and `f : G(J) → B` is permitted. **Reuse:** the shape of `HasTermPresentations.present`
(`pres`, `e`, edge clause, arrow clause) is reused, but `HasPresentations W F` does not match exactly
(`present_equiv` is only vertexwise language equivalence with no edges, and `wellOrder_arrow` is only for
well-orders), so it is not used. **Not discharged for `G = F`:** Def 5.2(2) supplies the object/arrow
clauses only for well-orders (padded orders by Lemma 5.4); applying the general statement to `F` for
Corollary 6.16 needs that instance as a separate step (to do under `general_corollary_6_16`).

**Decomposition.** `general_615_realize_in_substrip` (T5; Lifts of a bounded tuple into a substrip),
`general_615_tower_step` (T4), `general_615_tower_exhaust` (T4; edge commutation by naturality; permitted by
`SatisfiesExhaustion`) and the assembly `general_proposition_6_15` (T3, filled): the assembly uses the
closure tail of `general_levelClosure`, the new `infra_615_stripTower_of_strip` (split out of
`fid_615_arbitrary_strip`) and the exhaust step.

## Cycle 105: decomposition of `general_615_realize_in_substrip` along the paper's proof

**The paper has no proof text for Prop 6.15.** In aec.tex, after the statement (line 2761) comes Corollary 6.16
directly. The argument the paper does write down for the same step is the proof of Lemma 12.6 (aec.tex 4820,
"Realization using an unoccupied strip"), which the single-model Lean proof also follows. The decomposition
below follows that proof sentence by sentence.

**Section 6 preamble (aec.tex 2552).** "Throughout this Section, C is a scheme satisfying the working package
of Definition 5.2. Its fixed presentation is denoted by F, and b is an infinite cardinal bounding the set of
labels and the finite amount of structural data in the scheme. ... A level is an eligible strong limit
cardinal of countable cofinality." So Lemma 6.1, Prop 6.3, Lemmas 6.4, 6.5 and Thm 6.6 are stated for a scheme.
In Lean 6.3-6.6 exist only for `OrderPresentation`/`ClosedLevel` ("The scheme-level form is deferred",
`Section6/Results.lean`); `lemma_6_1` has extra hypotheses; `lemma_6_14` is pure order theory (general).

**Open problem 1: B's elements are not terms of G(Jt).** The paper's answer is placed comparisons.
Lemma 6.5: "Suppose A → N is an arrow between same-level objects and v is a bounded tuple in N. Its diagrams
over bounded subsets of A have a placed comparison over a well-ordered presentation of A. This comparison is
unique as a diagram over all of A." and Lemma 6.4: "one order enlargement realizes all these prescriptions
simultaneously ... For a padded order that need not be well-ordered, it suffices instead to have locally
possible coherent prescriptions on every bounded subset". So `d ∈ B` is first realized by terms `z*` of `G(J*)`
for an enlargement `J*` of `I` (`general_lemma_6_5`, from `general_lemma_6_4` and `general_proposition_6_3`);
only then does Lemma 12.6's argument move `z*` into the substrip (`general_615_shift_to_substrip`).

**Open problem 2: relating W-objects to presentations.** Def 5.2(2): "Its elements are represented by labels
applied to finite increasing lists from I ... Every object at a level is isomorphic to a well-ordered
presentation." and Prop 6.15: "Assume also that these labels represent every element of G(J)" (= `fs.realize_surjective`,
used by `general_615_supports`). Lemma 6.5 relates a tuple of an arbitrary object to `G` through the placed
comparison above, not through an isomorphism of `B` with a presentation.

**Lemma 12.6 proof, mapped to nodes.** "Let T* be the chosen supporting positions of z* in J*"
(`general_615_supports`, done); "Choose a bounded test cardinal χ < µ at least the tuple length and the
testing bound" (`TestingBound`); "By Lemma 6.14, there is a bounded S ⊆ J ∖ V ... moving Q to a list in S,
preserving all order comparisons and equalities relative to R and T*, as well as its side of V" (`lemma_6_14`,
colour = side of `Vs`); "Saturation for bounded K-diagrams in E(S ∪ V) therefore realizes the joint diagram
of z* with this entire list" (`general_615_saturated_in_object`); "Naturality and the diagram chosen in
E(S ∪ V) give D(z,q) = D(z,q') = D(z*,q') = D(z*,q)" (`PresentationData.natural`, in
`general_615_shift_to_substrip`); "its testing bound gives equality on every bounded test"
(`general_proposition_6_3`).

**Fidelity points found.** (1) `IsSaturated W` realizes a diagram in an extension `Z` of `X`; Lemma 12.6's
proof uses saturation of `E(S ∪ V)` itself. Def 5.2(3) says "realized over that list at its level"; it does not
say whether the realization lies in `X` itself. `general_615_saturated_in_object` states the in-object
reading; whether Def 5.2(3) means it is a question for the author. (2) Lemmas 6.4/6.5 need `J` padded; the paper's
Prop 6.15 speaks of "the order enlargements and padded orders used", so `general_proposition_6_15` now has
`Padded J`. (3) "closed under the bounds below" is `general_tail_closed_under` (Convention 5.3, aec.tex 2132).

**Replaced.** The Cycle 104 stub `general_615_realize_in_substrip` (one big T5 step) is now an assembly
(`general_lemma_6_5` + `general_615_shift_to_substrip`, filled). `general_615_tower_step` now cites
`general_theorem_6_6`. `TestingBound`, `hclosed` (levels closed under `g`) and `Padded` are new hypotheses
of the step statements; each is the paper's own ("closed under the bounds", "padded orders used").


## Cycle 108 — where the paper gets a testing bound for G (Prop 6.15); Def 5.2(3) naturality missing

**Search.** aec.tex has no separate proof of Proposition 6.15 (grep "fresh strip": only 2761). The Lean port
follows Lemma 12.6 (4820-4836), whose setting is a fixed order template, not an arbitrary per-level G:
- 4820: "Lemma 12.6 (Realization using an unoccupied strip). Let E(J) be a pointed K-presentation of
  cardinality µ at a sufficiently closed uniform level. Let V ⊆ J be a convex substrip of cardinality µ. Let
  B ⊆ E(J) be a permitted parameter layout ..."
- 4818: "A permitted parameter layout means either a natural layout covered by Proposition 6.3 or a rationally
  tiled designated-part layout covered by Lemma 12.5. ... A testing bound for a permitted layout will always
  mean the bound supplied by the corresponding one of these two results."
- 4834: "Both tuples have placed comparisons over the original permitted layout, so its testing bound gives
  equality on every bounded test, as asserted."
- 4794 (Lemma 12.5): "Fix the finite-support order template E and its natural stabilized K-diagrams."
- 4814 (proof of 12.5): "Diagrams on any particular set-sized query can be evaluated in a sufficiently large
  eligible padded presentation, as in Proposition 4.8."
- 2606 (Prop 6.3): "For each fixed natural layout there is a monotone cardinal function g(σ) ... The bound is
  independent of the eligible level."
- 2761 (Prop 6.15): G's diagrams are natural "including in the order enlargements and padded orders used" and µ
  is "closed under the bounds below with that cardinal included in their fixed input data". No clause across
  levels for G, and no passage evaluates G's diagrams in an F presentation.
- 3345, the only application: "Proposition 6.15, in its presentation-invariant form, puts Y over X into
  L = F (J + W)." i.e. G = F.

**Finding.** The paper takes G's testing bound from Prop 6.3 / Lemma 12.5 applied to G as a *fixed* natural
template (the "evaluated in a sufficiently large eligible padded presentation" step is for that template
itself, across levels). It does not derive G's bound from F's bound by evaluating G's diagrams in an F
presentation. For a per-level `PresentationData` G (no naturality across levels) the paper supplies no
level-independent bound. Proposed restatement of `general_proposition_6_15`: either for G = F (the only use,
3345 and Cor 6.16), or for G a single cross-level presentation natural across eligible levels as F is by
Def 5.2(3). Statement left unchanged for now.

**Def 5.2(3) naturality is missing from the Lean package.** aec.tex 2387: "On term lists diagrams are natural:
they depend only on labels and the order and equality pattern of all positions used, including in comparisons
between eligible levels." Neither `WorkingScheme`, `HasTermPresentations` nor `IsWorkingPackage` states it
(grep "natural" in Section5/PackageClauses, WorkingScheme, PresentationClause: none). Prop 6.3 for F (Prop 4.8's
"Natural diagrams respect these embeddings", 1844) needs exactly this clause; it must be added (paper's own
clause) and proved at `SingleModelData.scheme` (D.same is invariant under the strong maps E(f), amalgamate the
two orders over the support pattern) and at the named schemes (names are terms on the fixed support I0).

### Cycle 108b — prerequisite for restating Prop 6.3 for F
Def 5.2(3) naturality is now in `HasTermPresentations` (commit e46d94c), but only for well-ordered `I`, `J` (the orders
5.2(2) gives objects for). Prop 6.3 (2606) also says: "The extra tuple supports may lie in a non-well-ordered extension
of the layout", and placed comparisons are defined by Def 4.4 (1798): "Extend the order to size at least the threshold
for the list and compute its diagram there." For a scheme, 4814 says: "Diagrams on any particular set-sized query can be
evaluated in a sufficiently large eligible padded presentation, as in Proposition 4.8." A tuple support can have any
order type of size σ (e.g. η), which embeds in no well-order, so the placed comparisons in 6.3 for F need F(L) for
padded L with naturality across levels (Lemma 5.4, 2152: padded presentations; its naturality sentence). That is
`general_presentationData_F` plus cross-level naturality, so it must come before 6.3-for-F, not after.
Reusable from Section4/PlacedTesting.lean unchanged with lab := Σ v, fs.Lab v: FrozenData, Layout, exists_embedding,
exists_frozenData (order-theoretic). The E/D-specific parts to port: AgreeOn, badVector, exists_frozenBound (Lemma 4.7),
exists_small_disagreement_of_frozen, exists_placedTester.

## Cycle 109 — Prop 6.15 restated for one presentation G natural across levels; 6.3 for any such G
Decision (owner, Dec 2): G is a single presentation across eligible levels, natural in the sense of Def 5.2(3).
- 2761: "In addition to its fixed template F, one may use a presentation G with the following properties: it has a
  fixed set of finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at
  level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the order
  enlargements and padded orders used. ... In particular this applies to G = F and to well-ordered presentations."
- 4818: "A permitted parameter layout means either a natural layout covered by Proposition 6.3 or a rationally tiled
  designated-part layout covered by Lemma 12.5. ... A testing bound for a permitted layout will always mean the bound
  supplied by the corresponding one of these two results."
- 2606: "For each fixed natural layout there is a monotone cardinal function g(σ) with the following property. Two
  placed comparison types of tuples of length at most σ over that layout are equal if and only if they agree on
  parameter queries of size at most g(σ). The bound is independent of the eligible level."
- 2387 (Def 5.2(3)): "On term lists diagrams are natural: they depend only on labels and the order and equality pattern
  of all positions used, including in comparisons between eligible levels."
- Test cardinal paragraph after 6.3: "For a different fixed natural layout, use its testing function in the same formula."
Lean: `General.NaturalPresentation W fs Adm` (pres/e/e_edge at every eligible level, arrows and naturality between
levels μ, ν); `atLevel` restricts to `PresentationData`. `TestingBound` became `TestingBoundAt C g G` (one level's G);
`general_proposition_6_3 : ∀ N, ∃ g, ∀ hμ, TestingBoundAt C g (N.atLevel hμ)`; `general_proposition_6_15` takes
`G : NaturalPresentation` before `∃ T` (T closed under G's g); `general_presentationData_F : ∃ fs,
Nonempty (NaturalPresentation W fs IsPadded)` (Lemma 5.4 across levels).

## Cycle 113 — Prop 6.3 decomposition; abstract placed tester (Dec 2, 2026)

Finding: Lean `TestingBoundAt` (actual tuples d₀ ∈ B₀, d₁ ∈ B₁ over A = G(I)) is the last sentence of the
paper's Lemma 6.5 (aec.tex 2634: "Two such actual tuples have equal comparisons if and only if their diagrams
agree over queries in A of size at most g(|v| + ℵ₀)"), not Prop 6.3 itself. Prop 6.3 (2606) is about placed
comparison types of *term tuples* over a natural layout. Faithful decomposition:
1. placed 6.3 = Prop 4.8 argument for the natural diagram relation of a NaturalPresentation;
2. actual-tuple testing (Lemma 6.5's sentence) = placed 6.3 + Lemma 6.4 (lift d over all ≤ χ lists, χ^σ = χ).
So Lean 6.4 is a genuine prerequisite of the current Lean `general_proposition_6_3` statement; the edge is
added only when the Lean proof uses it.

Done this cycle: `AEC/Section7/GeneralPlacedTesting.lean` — `NatRel` (relation on term lists over linear
orders: reflected/preserved along order embeddings, closed under reindexing) and `NatRel.exists_placedTester`
(frozen data, layouts, Lemma 4.7). `exists_frozenData` (Section4) generalized to arbitrary labels.

Open fidelity questions before the NatRel instance for a NaturalPresentation can be built:
(a) Natural diagrams of term lists over an arbitrary order L (layouts of Prop 4.8 have arbitrary base sizes) are
evaluated in "a sufficiently large eligible padded presentation" (4814; Lemma 5.4 proof 2164: "Append a well-order
of sufficiently large eligible cardinality to make the amalgam padded"). For a general NaturalPresentation this
needs padded orders to be admissible (2761: "including in the order enlargements and padded orders used"):
proposed field `adm_padded : ∀ J [LinearOrder J], IsPadded J → Adm J` (trivial for F, Adm = IsPadded).
(b) Def 6.2 (2592): a natural layout "consists of finitely many well-ordered segments"; the Prop 4.8 argument
needs a well-ordered base (slot lengths are ordinals). Lean `TestingBoundAt` quantifies over every admissible
(padded, not necessarily well-ordered) base I. The paper's 6.15 proof applies the test over A = G(J) with J
padded; the Lean statement must say which base the testing bound is over.

## Cycle 114 — decisions (a) and (b) (Dec 2, 2026)

(a) `NaturalPresentation.adm_padded : ∀ J, IsPadded J → Adm J` added. Paper hypothesis on G: aec.tex 2761
"the diagrams of its term lists are natural, including in the order enlargements and padded orders used";
aec.tex 4814 "Diagrams on any particular set-sized query can be evaluated in a sufficiently large eligible
padded presentation, as in Proposition 4.8." Trivial for F (`Adm = IsPadded`).
(b) Prop 6.3 restricted to well-ordered bases (Def 6.2, 2592: "finitely many well-ordered segments"), in the
placed-term form (2606), from `NatRel.exists_placedTester`. The actual-tuple statement `TestingBoundAt` moves
to Lemma 6.5's last sentence (2634).
Cycle 114 stubs: `NaturalPresentation.{occ, NatDiag, exists_ext, natDiag_transfer, natDiag_along,
natDiag_of_along, natDiag_reindex, natRel}`; `general_proposition_6_3` restated (placed tester over
well-ordered bases, proved from the natRel stubs + `NatRel.exists_placedTester`); `TestingClause` /
`TestingBoundAt` documented as Lemma 6.5's testing sentence; `general_lemma_6_5_testing` assembled from
`general_65_testing_wellOrdered` (placed 6.3 + 6.4) and `general_65_testing_padded` (OPEN: reduction from
padded to well-ordered bases; 6.4's padded clause, 2625, realizes prescriptions but the paper's testing
argument over a non-well-ordered base is not yet located). 6.15 now uses `general_lemma_6_5_testing`.
Consumer edges (6.5 existence, 6.6, shift_to_substrip, tower_exhaust) now come from 6.5 testing.

## Cycle 115 — Lemma 6.4 decomposition; padded testing route (Dec 2, 2026)

general_65_testing_padded, route one (owner decision) works without comparing G with F: aec.tex 2112 "The
empty list is included in the third condition, and has one diagram. Consequently all objects at any one
eligible level are isomorphic." In Lean: `diagram_empty` + `diagram_iso` give a structural isomorphism
G(I0) → G(I) for I0 = μ.ord.ToType (well-ordered, padded, admissible by adm_padded); structural isos are
permitted, composites of permitted arrows are permitted (`WorkingScheme.comp`), so the testing clause over
G(I0) transfers to G(I) (queries pulled back along the bijection).

Lemma 6.4 restated for a NaturalPresentation N (G = N.atLevel hμ); cascade: 6.5 existence, 6.6,
realize_in_substrip, tower_step, tower_exhaust now take N (6.15 passes its G). Decomposition:
- generic `PlacementRel` (NatRel + refl/symm/trans + pattern + block = Lemma 4.6) and the port of
  CompactPlacement.lean's no-event comparison and compact_placement (GeneralCompactPlacement.lean);
- `N.placementRel` from natDiag_{refl,symm,trans,pattern,block}; natDiag_block = Lemma 4.6 for a scheme
  (aec.tex 1818), whose proof counts diagrams (`diagram_count_bound` in place of stability);
- general_64_wellOrdered (2630; local placements by saturation, 3640) and general_64_padded (2630 padded
  clause, used at 4850), assembled by cases on WellFoundedLT I.

## Cycle 117 — general_64_wellOrdered decomposition (Dec 2, 2026)

Lemma 4.6 for N is done (Cycle 116 route), so N.placementRel is sorry-free. 6.4 over a well-ordered I follows
the paper (2625): "Suppose that coherent diagrams for (v, X) are prescribed for every X ⊆ P of size at most
χ, and that each individual prescription has a placement. ... one order enlargement realizes all these
prescriptions simultaneously." In Lean, A is the occurrences of G(I), each named by a term over I
(exists_termRep). The prescription q p is the host tuple (d p, f p) moved to G(I) by a structural iso (all
objects at a level are isomorphic, 2112) and named by terms over I. Coherence is moved the same way and
becomes NatDiag (natDiag_of_diagramEq). Each individual prescription has a placement by saturation in G(I)
(general_64_local, 3640). compact_placement gives one placement P. Its support hull is an admissible J' of
size μ (exists_adm_hull, adm_mono). Evaluating NatDiag in G(J') and G(I) gives the conclusion. Moved
diagEq_sumComm, general_615_saturated_in_object, diagEq_comp_map and PresentationData.pushOcc_term above
6.4 (no statement changes).

## Cycle 118 — 6.5 testing filled; Lemma 6.4 restated as the paper's pair (Dec 3, 2026)

213e4db filled general_65_testing_wellOrdered (2634: "Two such actual tuples have equal comparisons if and
only if their diagrams agree over queries in A of size at most g(|v| + ℵ₀)"): for a bounded query c,
χ = 2^(gσ + σ + b + |c|); general_64_wellOrdered lifts d₀, d₁ to term tuples over every list of size ≤ χ;
agreement at gσ passes to them; N.natRel.PlacedTester (Prop 6.3) gives agreement on c, which passes back.
general_65_testing_padded (4bcc576) moves the bound along a structural iso to a well-ordered presentation
(2761: "In particular this applies to G = F and to well-ordered presentations"; 2112: "Consequently all
objects at any one eligible level are isomorphic"). general_lemma_6_5_testing became done.

Fidelity fix (approved). The old general_64_padded had the well-ordered hypotheses and conclusion, which
claims more than the paper. Paper 2630: "For a padded order that need not be well-ordered, it suffices
instead to have locally possible coherent prescriptions on every bounded subset and closure under the
profile-count growth used in the proof. The conclusion then holds simultaneously at any one specified
bounded test size." Paper 4850: "For each bounded desired test size, closure under the full profile-count
recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions
through that size. ... Fix one output. For any bounded query choose another output at a test size including
that query; their equality proves that the fixed output also has the prescribed value there."
- general_64_padded restated: prescriptions on every bounded list (#β < μ), coherent; hypothesis
  hclosed : infra_69_pad_recursion_closed σ b κ μ (the σ⁺ profile recursion β ↦ 2^β + σ + b from the test
  size κ stays below μ: "closure under the profile-count growth used in the proof"); conclusion for every
  list of size ≤ κ.
- general_lemma_6_4 := type_of% general_64_wellOrdered ∧ type_of% general_64_padded (the paper's two
  clauses). The combined over-strong statement no longer exists.
- general_lemma_6_5 existence by cases (4850): well-ordered I by general_64_wellOrdered; otherwise the
  padded clause at κ = gσ + σ + b + max(ls K, ℵ₀) ≥ gσ, then the testing bound (hg) gives the full Lifts.
  The existing proof already used the 6.4 output only on lists of size ≤ gσ.
- The closure comes from μ's closure, no new hypothesis on 6.5/6.6/6.15. Paper 2761: "Require µ to exceed
  the cardinality of the label set of G and to be closed under the bounds below with that cardinal included
  in their fixed input data." Convention 5.3's refined subclass is C.tail = closureTail C.P T: every
  μ ∈ C.tail lies in infra_73_tailSet C.P σ ⊆ recursionClosedLevels C.P σ for every infinite σ < μ, i.e.
  ∀ β₀ < μ, infra_69_pad_recursion_closed σ (max (ls K) ℵ₀) β₀ μ (UniformApproximations.lean
  recursionClosedLevels: "Eligible levels on which every smaller test size is profile-recursion closed").
  So the existing LevelClosure already provides it (general_tail_pad_closed).
- New stubs: PlacementRel.padded_compact_placement (port of infra_69_pad_obstruction: down-set codes,
  infra_69_pad_count, infra_69_pad_stage_card; no WellFoundedLT), general_tail_pad_closed.

## Cycle 119 — 6.4 padded filled; 6.6 decomposed; route for 6.6 / tower (Dec 3, 2026)

Filled: general_tail_pad_closed (b63c00e), PlacementRel.padded_compact_placement (ef68c1f, port of
infra_69_pad_obstruction to PlacementRel), general_64_padded (13da2dd, the well-ordered route with the
padded engine). general_lemma_6_4, general_lemma_6_5 and general_615_realize_in_substrip became done.
general_theorem_6_6 split into general_66_amalgamation, general_66_necessity (filled, 9567686:
diagram_preserved along both arrows) and general_66_sufficiency.

The paper gives no separate proof of 6.6 (2643 is the statement; 4448: "the amalgamation used below is the
conclusion of the working package and Theorem 6.6"). The single-model proof (ClosedLevelAmalgam.lean) embeds
B into E(J) at a larger categoricity cardinal and does not transfer: the scheme's saturation clause
(IsSaturated) realizes in an extension at the same level, and exhaustion is at one level.
Proposed route (no statement changes), using 2630 "The same assertion holds with bounded frozen data, after
adding its size to σ" and 4905 (Lemma 12.6) "Any specified bounded old entries of z* are retained as actual
entries of z":
1. general_64_frozen: 6.4 with bounded frozen data (prev in G(X_{n+1})); local placements by in-object
   saturation in G(X_{n+1}) over (push c, prev) ≅ (f c, jl) (hlift).
2. general_615_tower_step from 1 + realize_in_substrip with retention; drop the edge
   general_theorem_6_6 → general_615_tower_step (the Lean would not use 6.6).
3. tower_exhaust → general_proposition_6_15; then general_66_amalgamation (B₀, B₁ both embed into A⁺ over
   A) and general_66_sufficiency (start both towers at one realization z of the common placed comparison:
   d₀, d₁ agree at g, so by the testing bound both lift to z).

## Cycle 120 — frozen 6.4 and tower_step filled; exhaustion clause fidelity question (Dec 3, 2026)

Filled: diagEq_entry_eq, general_64_frozen_local, general_64_frozen (2630 "The same assertion holds with
bounded frozen data"; retention per 4905), general_615_tower_step (frozen 6.4, then
general_615_shift_to_substrip with retention through diagEq_entry_eq). The edge
general_theorem_6_6 → general_615_tower_step is dropped (the Lean no longer uses 6.6 there). The
ancestors of general_proposition_6_15 contain no 6.6 node.

Blocker for general_615_tower_exhaust: Definition 5.2(4) in Lean (SatisfiesExhaustion) concludes
`permitted` only from DiagramEq on EVERY list of size < μ. Paper 2389: "Suppose a map is obtained from
compatible diagram matches on increasing bounded lists which exhaust its domain object. Include in these
lists, for every vertex V, nested enumerations of strong submodels V_n ≤_K V of sizes below the source
level, with union V. The image of each such enumeration must enumerate a strong submodel of the
corresponding target vertex. Under these conditions the map is an arrow." At a level of countable
cofinality a bounded (even countable) list can meet every stage of the countable exhaustion, so the tower
map gives no diagram match for it; the Lean hypothesis is strictly stronger than the paper's. Proposed fix:
restate SatisfiesExhaustion per 2389 (an increasing ℕ-chain of bounded lists exhausting X, containing
enumerations of strong vertex submodels whose images enumerate strong submodels, with compatible diagram
matches) and re-check its producers (Prop 5.6 single-model package; 2214/2228: "The AEC union axioms give
the asserted componentwise exhaustion condition") and consumers.

### Sections 6.15–7.13 package scope

`fid_67_general_package` certifies the twelve numbered results exported by
[`GeneralPackage.lean`](AEC/Section7/GeneralPackage.lean) and `general_levelClosure`.
It is a board aggregate of these declarations, not an additional Lean theorem or a
claim that the separately quantified tails have a common refinement.

* **Any working scheme, under the stated hypotheses:** 6.15 uses the natural
  presentation and admissible-strip hypotheses; 6.16 supplies approximate
  retractions; 6.17 proves tied descent across levels. For same-level hosts,
  7.2 isolates through restriction, 7.3 only requires an *untied* free marginal
  in the non-isolated alternative, and 7.6 descends a *pushed* isolating fragment.
* **Path A (`oneVertexShape`, `W = Cl.P.scheme`):** 7.5 gives primeness and
  product freeness with its stated level bounds and same-level targets. The
  matrix argument in 7.8, existence and primeness in 7.9, the tied chain
  inductions in 7.11–7.12, and the bounded-list conclusions in 7.13 are not
  proved for arbitrary schemes. The restriction is on the scheme, not on all
  levels: for example, 7.9 admits larger target ambients.

`General.LevelClosure W T5` gives an unbounded subclass of closed levels, not
an equality `W = Cl.P.scheme`. In particular one cannot apply the Path-A results
to Section 8's derived schemes by choosing this closure. The unrestricted
Sections 6–7 calculus for arbitrary working schemes is therefore still missing;
that is a documentation gap and a proof obligation on Lemmas 8.2–8.5 themselves,
not a separate board tip.

### `general_lemma_6_1_scheme` pre-decomposed (Dec 8)
- Lemma 6.1 (aec.tex 2578) for any working scheme, including shapes with specified maps such as `G_L`: at every
  eligible level `μ > χ`, `σ`-tuples have at most `χ` diagrams over `≤ χ` parameters, when `χ > b + σ`,
  `χ^σ = χ` and `b` bounds the labels of the presentation data `Pd : TermPresentationData W` ("the template
  labels", 4490; 3642 "fix a sufficiently large bounded cardinal χ = χ^{|v|+ℵ₀}, larger than the label and
  testing bounds").
- Proof through the presentation (no Lemma 4.5): the object is structurally isomorphic to a well-ordered
  presentation `F(I)` (5.2(2)); a tuple's terms have a profile over the support `P` of the parameter terms
  (labels; for each position the least element of `P` above it and whether it is in `P`; the mutual order of
  the positions) — 3642 "A profile records the labels of v, its ordered supports, and their comparisons with the
  chosen representations of the projected parameters under consideration. There are at most χ profiles over at
  most χ parameters." Equal profiles give an order embedding fixing `P` (`infra_61s_profile_embed`), hence equal
  diagrams by naturality (2105, `infra_61s_same_profile_diag`); `diagram_iso` carries this back to the object.
- Compared with `lemma_6_1` (`WorkingScheme.exists_parameter_orbit_reps`): that version uses vertexwise
  automorphisms from Lemma 4.5 and so needs `hedge` (no specified maps), categoricity at the levels and
  `AssemblesStructIso`; order embeddings of a presentation commute with the specified maps by construction.
- Stubs: `infra_61s_profile_card`, `infra_61s_profile_embed`, `infra_61s_same_profile_diag`; the assembly
  `general_lemma_6_1_scheme` has no own sorry.

### `infra_79s_mixed_amalgam` deleted; Theorem 6.6 for a host above the base level via Corollary 6.7 (Dec 8) — interpretation, NOT a repair
- Fidelity check. The leaf asserted amalgamation of a level-a base with extensions at levels b, c ≤ l, e.g. two level-l hosts over a level-ν base. The paper never asserts this: aec.tex 457 "No amalgamation, joint embedding, ... hypothesis is assumed"; 2643 Theorem 6.6 "At sufficiently closed levels, C has amalgamation" is amalgamation inside one level (A → B₀, B₁ arrows of C_µ); 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension" is at one level by the standing convention 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated". The only cross-level statement is Corollary 6.7 (2664): "Let ν < µ be sufficiently closed eligible levels. If A → B are ν-objects and A → N is an arrow into a µ-object, then there is an arrow B → N extending the given arrow on A", and 2802 "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section". So only one host may lie above the base level.
- `infra_79s_id_testing` restated: `r1` hosted at level `l`, `r2` hosted at the base level `ν` (was: both at `l`). Proof: level-ν section of r1's host (2916), same-level Theorem 6.6 (`infra_79s_testing_level`, 2643) on the section and r2, then Corollary 6.7 embeds the level-ν amalgam into r1's host over the section; when ν = l, Theorem 6.6 directly.
- New leaf `infra_67s_realize_larger`: the first assertion of Corollary 6.7 for an arbitrary working scheme (2664), at the levels of an eligible subclass of T5. Paper-stated; the single-model form is `corollary_6_7`.
- `infra_79s_identify` re-proved without comparing two level-λ hosts (aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p"): the anchor diagrams (`infra_79s_anchor_transport`) and the section identification (`infra_79s_id_section`, read as diagrams by `infra_79s_diagramEq_of_sameGalois`) give agreement of `tp(bU/ι X)` (level λ) with the level-ν tuple `b'` over `φ` on small queries; restated `infra_79s_id_testing` identifies them; `infra_79s_galois_trans` (middle host at λ) composes with `p`. Statement of `infra_79s_identify` unchanged.
- Board edges (owner item 2): the paper cites Proposition 7.8 once in the 7.9 proof, aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A"; that sentence is the step `infra_79s_lift_isolate`, which keeps the edge general_proposition_7_8_scheme → infra_79s_lift_isolate. The text has no step "transitivity of types" or "tied freeness is a property of the type" and does not cite 7.8 for them; the phrase "Proposition 7.8 realizes the lifted type itself" in the old details of `infra_79s_galois_trans`/`infra_79s_tied_type` was a decomposition gloss, not paper text (grep finds no such sentence). So the removal of 7.8 → galois_trans and 7.8 → tied_type stands, and their details are corrected.

### `general_theorem_6_10_scheme` (Theorem 6.10, any scheme, mixed levels) stated and pre-decomposed (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 2710 "Let A → B be an arrow at a sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. ... in a mixed-level use the costs must remain below the level of A."
- Free lift = `General.IsTiedFreeMixed` (answers computed by transporting approximation sequences). "Extending p" = agreement of diagrams over queries in A below the level of A, as in the single-model `infra_78_tied_free_lift_mixed` (2802: a type over a smaller-level object is computed at that level). `p` is hosted at the level of A (2802 "All objects and extensions in a displayed type are at one eligible level").
- Stubs `infra_610s_exist` (existence) and `infra_610s_unique` ("a specified actual type": two tied free lifts have one type over B); the assembly is filled. Transitivity is not part of 2710's statement and is not added.
- Board: general_theorem_6_10_scheme → infra_79s_lift_free, infra_79s_lift_continuity (2928 "to which p is freely lifted"), infra_79s_m76_marginal / infra_79s_m76_approx (2920 "Lift q_{A'} freely to B"), infra_75s_pf_tests (2904 "the free lift of tp(x/X)").
- Fidelity finding (not yet changed): `infra_79s_lift_free` asks `SameGaloisType qA (lift ↾ A)` for `qA` hosted at an arbitrary level; with `qA.ν = ν` it follows from `infra_610s_exist` and the restated `infra_79s_id_testing` (Corollary 6.7), but an arbitrary-level host needs Corollary 6.7 at a level that need not be sufficiently closed. Its source is `general_theorem_7_9_scheme`, whose `p` may be hosted at any level; aec.tex 3008 "every finite-tuple type p = tp(b/X) has an all-dominated realization: there is Y ≥ X ... realizing p" with 2802 puts p at the level of X. The faithful fix is `p.ν = μ` in Theorem 7.9's existence clauses and in `infra_79s_lift`/`lift_isolate`/`identify`/`galois_trans` callers, with `infra_82_finite_realization` and its users following.

### `infra_613s_trans` proved (Dec 8) — port, not a repair
- aec.tex 2938: "local character for the finite tuple gives freeness from some earlier stage, and
  transitivity gives freeness from X_0. This is a direct application of Proposition 6.13."
- Port of `infra_78_tiedFree_trans` to an arbitrary working scheme: the image `g(x)` of an approximation
  sequence for `q ↾ X` is one for `q ↾ A` (first hypothesis at query sizes `≤ |Z|`); moves of bounded
  queries are `infra_610s_ta_move` (saturation) at one level; one index outside both exception sets
  identifies the two answers. No level hypothesis.
- `infra_610s_ta_good` proved: Stub refinement before filling (not an interpretation of the paper): one row good for two queries of size ≤ τ, needed for coherence of the prescriptions under reindexing ('It also proves coherence under restrictions and reindexing of queries'). The two exception sets have size ≤ τ + ℵ₀ < κ. Not a repair.
- `infra_610s_ta_answer` proved: Stub refinement before filling (not an interpretation of the paper): on a move Z0 of Z, two rows answering Z0 as p have the same diagram with Z in B (Equation (3) at both rows). This form avoids restricting a mixed-level move along a non-injective reindexing. Not a repair.
- `infra_610s_ta_chart` proved: The padded well-order RetWell μ of the natural presentation; Definition 5.2(3) homogeneity on the empty list gives the structural isomorphism B ≅ G(RetWell μ). Not an interpretation, not a repair.
- `infra_610s_ta_place` proved: Prescription on each bounded chart list: the image of a good row on a move of the list into A; coherence by a common good row and one-level reindexing (diagEq_comp_map); General.general_64_wellOrdered at χ = τ; qB = the placed tuple in G(J') over B via chart ∘ enlargement arrow; every row good for the move is non-exceptional. Not an interpretation, not a repair.

### `infra_613s_local` pre-decomposed and assembled (Dec 8) — port, not a repair
- aec.tex 2746 (Proposition 6.13): "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i."; 2710 (Theorem 6.10): "At every desired query size whose approximation and testing costs
  are bounded at the originating level, it is computed by transporting sufficiently long approximations".
- Assembly as the single-model `infra_78_tied_local`: the testing size `τ₀ < µ` depends only on the level and
  `|v|` (`infra_613s_upto`); local character at that size (`infra_613s_bounded`) gives a stage; the testing
  reduction makes it full tied freeness.
- Stubs: `infra_613s_bounded` (port of `infra_78_tied_local_bounded`), `infra_613s_upto` (port of
  `infra_78_tiedFree_of_upTo`), `infra_613s_trap` (port of `infra_613_trap_in_stage`, feeds `bounded`).
  New vocabulary `General.IsTiedFreeUpTo` (AEC/Section6/TiedFreeUpToScheme.lean, body of the single-model
  `IsTiedFreeUpTo` with `P.scheme ↦ W`).

### `infra_613s_upto` proved (Dec 8) — port, not a repair; stub statement refined (interpretation)
- aec.tex 2710 (Theorem 6.10): "There is a specified actual type p_B over B, called its free lift, extending
  p. At every desired query size whose approximation and testing costs are bounded at the originating level,
  it is computed by transporting sufficiently long approximations in A."
- Port of `infra_78_tiedFree_of_upTo`: the tied free lift of `q ↾ A` (`infra_610s_exist`) and `q` answer every
  test up to the testing size as `q ↾ A` does (Lemma 6.9 sequence + saturation move), so Theorem 6.6
  (`infra_72_differing_test`) gives one Galois type and the answers transfer.
- Interpretation (stub statement, my own stub from 04a6081): the arity hypothesis is `#q.idx = κ` (was
  `≤ κ`). The testing size is `max (g (max κ ℵ₀)) ℵ₀` for the Theorem 6.6 bound `g` of the testing tail,
  which is not assumed monotone, so it is fixed by the exact arity ("the bounds below depend on fixed
  scheme data and bounded arities", 2557). `infra_613s_local` applies it at `κ = #p.idx`.

### `infra_613s_trap` proved (Dec 8) — port, not a repair
- aec.tex 2746 (Proposition 6.13): "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i."
- Port of `infra_613_trap_in_stage` (with `infra_613_bounded_in_stage`, `infra_613_pull_exceptions`) to
  `General.SameLevelChain`: rows of fewer than cf(δ) points lie in one stage; either all rows (length < cf δ)
  or, by pigeonhole along a cofinal spine (cf δ < length, length regular), a full-size set of rows lie in one
  stage A_i, giving an approximation sequence of `p ↾ A_i`. Exceptions pull back by the scheme's
  preservation axiom (`W.diagram_preserved`).
- `infra_67s_realize_larger` (Corollary 6.7 for any scheme, first assertion) pre-decomposed along eventual.pdf p. 43 and assembled: stub `infra_67s_amalgam_at_mu` (a level-µ amalgam of `B` and `N` over `A`: "Use the countable exhaustion in the preceding proof, with all source lists and testing thresholds below ν. Perform the compact placement in a chart of N ... first place the source object at level µ by a presentation arrow") and stub `infra_67s_realize_back` ("The placed tuple, all of A, and the previously assigned list together have cardinality at most ν, which is bounded at µ. Saturation at µ therefore realizes their whole joint diagram back in the actual N, fixing the existing parameters"; "an isomorphism of µ-objects implementing the matching enumeration"). Interpretation of the proof route (saturation applied once to all of `B` and `A` inside the amalgam), not a repair; the amalgam statement is equivalent to the corollary (take `Z = N`).

### `infra_613s_bounded` proved (Dec 8) — port, not a repair; `infra_613s_local` complete
- aec.tex 2746 (Proposition 6.13): "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i."
- Port of `infra_78_tied_local_bounded`: a Lemma 6.9 sequence (`infra_69s_exists_seq`) of size
  τ ≥ max(τ₀, |p|, cf δ if cf δ < μ), restricted to τ⁺ rows (regular; τ⁺ < μ since tail levels are strong
  limits), so its length is on one side of cf δ; `infra_613s_trap` traps it in a stage A_i, and any
  approximation of p ↾ A_i with a move is compared with it through a common saturation move
  (`infra_613s_common_move`, port of `infra_78_common_move_mixed`) and two outside-of-two choices.
- Levels: testing-tail levels ∩ the Lemma 6.9 class (Convention 5.3 intersection, 2130).
- With `infra_613s_upto` this completes `infra_613s_local` (assembled in 04a6081), and so
  `infra_713s_cont_finite`.
- `infra_67s_realize_back` proved: Saturation (Definition 5.2(3)) realizes the joint diagram of A and B in the amalgam Z over i(A) at level µ (all of A and B: at most ν < µ occurrences), pulled back into N by the homogeneity isomorphism N ≅ Z'; diagram_iso gives a structural isomorphism θ : Z ≅ N matching the enumerations, and g = k ≫ θ. Interpretation of the proof route (one saturation step for all of B), not a repair.

### Proposition 6.12 for every working scheme pre-decomposed (Dec 8) — interpretation, NOT a repair
- aec.tex 2733: "Proposition 6.12 (Products of bounded types). For bounded types p(x), q(y) over A, realize p
  in an extension B ≥ A and then realize q^B in a further extension. The joint type of (x, y) over A, denoted
  p ⊗ q, is independent of all choices. Binary products are symmetric, with the indicated permutation of
  coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections.
  Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible levels when all originating
  arities and uniform testing costs are bounded at the smallest level."
- `general_proposition_6_12_scheme` (AEC/Section6): the seven clauses of the single-model `proposition_6_12`
  (ProductTied.lean) with `P.scheme ↦ W`, assembled from the stubs `infra_612s_exist`, `_indep`, `_symm`,
  `_assoc`, `_perm`, `_proj`, `_base_change` (one per clause, levels intersected as in Convention 5.3).
- Interpretation 1 (realizations): `General.IsProductTied` (existing vocabulary) — "realize q^B" is the tied
  free lift `General.IsTiedFreeMixed` of Theorem 6.10, with the realization of p and the lift of q at any
  eligible levels ("across eligible levels").
- Interpretation 2 (strength of "independent of all choices" across levels): the joint type over A is its
  actual µ-type, compared on level-µ copies, per 2664 (Cor 6.7) "Types of tuples of length less than ν over A
  obtained in a larger object are actual ν-types". This is the full English claim: a Galois type over A is
  determined by its µ-copy; the paper makes no claim of a literal amalgam between two hosts above µ (the
  scheme's `SameGaloisType` is a literal amalgam, transitive only at one level, BoundedProducts.lean
  `SameGaloisType.trans_via`). Same strength as the single-model clause 2; nothing dropped relative to 2733.
- Interpretation 3 (arities): "bounded types", "arities ... bounded at the smallest level" read as `#idx < µ`
  at the level µ of A, as in `general_theorem_6_10_scheme` (2710 "the costs must remain below the level of A").
- Interpretation 4 (associativity, finite clauses): intermediate products are types over A, so they are taken
  at level µ (`pq.ν = µ`, `General.IsFiniteProductTiedLevel`), as in the single-model clauses 4–6.
- Board: edge `general_proposition_6_12_scheme → infra_713s_lift_proj` (3075 "The finite projections of a free
  lift are the free lifts of the finite projections, by Proposition 6.12").
- `infra_612s_exist` proved (Dec 8) — port of `infra_612_tied_exists`, not a repair: p realizes itself,
  q^B is the tied free lift of q along `p.incl` (`infra_610s_exist`, Theorem 6.10, 2710 "There is a specified
  actual type p_B over B, called its free lift, extending p"), joint `p.join y` (2733 "realize p in an
  extension B ≥ A and then realize q^B in a further extension").
- `infra_612s_indep` proved (Dec 8) — port of `infra_612_tied_indep_core` / `_copies`, not a repair.
  2733 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices." For a bounded test
  list Y in A: a long Lemma 6.9 sequence for q, a move Z₀ of (x₁, Y) along x₁; x₁, x₂ both realize p, so Z₀
  is also a move of (x₂, Y); tied freeness gives both (y_k, x_k, Y) the type of q on Z₀; Theorem 6.6
  (`infra_72_differing_test`) closes; realizations and free lifts at any levels, joints on level-µ copies.
  New helper `infra_612s_move` (ProductTiedScheme.lean): moves along any permitted arrow, the level comparison
  ν ≤ µ read off `vertex_card` (the single model's `infra_612_le_nu`); for a shape with no vertices every
  list is empty and the move is trivial (`diagram_preserved` on the empty list). Interpretation of the
  degenerate vertex-free case only; not a repair.
- `infra_67s_amalgam_at_mu` (Corollary 6.7 for any scheme, the level-µ amalgam) pre-decomposed and assembled. Interpretation of the proof route, not a repair. eventual.pdf p.43 says "Perform the compact placement in a chart of N", and p.30 says how a small part of a large object is handled in such a chart: "In a chart for the large object, choose finite supports for the requested occurrences. Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow. If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence." Route (the scheme form of the single-model proof `exists_strong_embedding_into_larger`): stub `infra_67s_chart_suborder` (chart `N ≅ G(µ)`, a suborder `S ⊆ µ` of size `ν` holding the supports of the image of `A`, and `A → G(S)` by coherence); stub `infra_67s_strip_embed` (Proposition 6.15 at the source level `ν`, aec.tex 2761 "every same-level extension of A embeds into A+ over A ... In particular this applies to ... well-ordered presentations", for the strip `ℕ ×ₗ ν` appended after `S`), used twice to amalgamate `B` and `G(S)` over `A` at level `ν` and once more to keep `G(S)` on its presentation arrow; the order amalgam `L` of `µ` and `S ⊕ₗ (ℕ ×ₗ ν)` over `S` (size `µ`); presentation arrows into `G(L)`, Definition 5.2(2) "Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ". `Z = G(L)`. The levels are the testing tail of `infra_72_testing_tail` (an eligible subclass of the Convention 5.3 class `T5`); only `ν` is used from it. No compact placement or cross-level exhaustion is needed: the only cross-level steps are presentation arrows.
- `infra_67s_chart_suborder` proved, following eventual.pdf p.30 word for word: "In a chart for the large object" (all level-µ objects are isomorphic, so `N ≅ G(µ)` for the well-order `µ`), "choose finite supports for the requested occurrences" (term representatives of the image of `A`), "Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow" (`S = tupleSupport ∪ S₁`, the cross-level arrow `G(S) → G(µ)`), "put supports for all its occurrences into the request and use coherence" (`General.factorImage`). Interpretation of the proof route of Corollary 6.7, not a repair.
- `infra_67s_strip_embed` proved: Proposition 6.15 at the source level `ν` (aec.tex 2761 "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ ... every same-level extension of A embeds into A+ over A ... In particular this applies to ... well-ordered presentations"), with the strip `ℕ ×ₗ ν` appended after `J` and the substrips its fibres `{n} × ν`; `infra_615_stripTower_of_strip` and `general_615_tower_exhaust` as in `infra_72_testing_tail`. With it `infra_67s_amalgam_at_mu` and Corollary 6.7 for any scheme (`infra_67s_realize_larger`) are sorry-free. Interpretation of the proof route of Corollary 6.7, not a repair.
- `infra_612s_symm` proved (Dec 8) — port of `infra_612_tied_symm_core` / `_copies`, not a repair.
  2733 "Binary products are symmetric, with the indicated permutation of coordinates." The English array
  argument D(a_i, b_j, Z): Lemma 6.9 sequences a for p and b for q with |a| ≤ τ_b < |b|, both shortened to the
  regular length τ⁺ < µ (`infra_612s_exists_seq_small`; tail levels are strong limits); realizing x then y
  agrees with the array entries off ≤ e columns and in each column off ≤ e rows, the reverse order off ≤ e rows
  and in each row off ≤ e columns; a common good entry and Theorem 6.6 close. Joints on level-µ copies.
- `infra_612s_base_change` proved (Dec 8) — port of `infra_612_tied_base_change_level_joints` / `_copies`,
  not a repair. 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible levels when all
  originating arities and uniform testing costs are bounded at the smallest level." Sequences a, b, K in A
  (a, b pushed to B along the free lifts, `infra_612s_pushSeq`); a test list Y in B (size bounded by the
  testing function at the smaller level µ) is moved into A over all three (`infra_610s_move_mixed`); both
  sides are an entry of the array D(a_i, b_j, ·) (`infra_612s_product_entry`), Theorem 6.6 at µ' closes.
  Copies at µ' of free lifts / products are free lifts / products (`infra_612s_tiedFreeMixed_copy`,
  `infra_612s_isProductTied_copy`, the latter from Theorem 6.10 at µ' and `infra_612s_indep`).
  The single model's `infra_73_scheme_comp` (restriction of diagrams along any map) is replaced by the
  scheme's restriction along injective maps (`WorkingScheme.diagramEq_precomp`); both uses are injective.
- `infra_612s_assoc` proved (Dec 8) — port of `infra_612_tied_assoc_level_joints` / `_copies`, not a repair.
  2733 "Finite products associate ... These assertions hold across eligible levels when all originating arities
  and uniform testing costs are bounded at the smallest level." Three-dimensional array D(a_i, b_j, c_k) over A:
  `(p ⊗ q) ⊗ r` is read k, then j, then i, and `p ⊗ (q ⊗ r)` is read i, then k, then j
  (`infra_612s_product_entry`); the sequences are longer than a, so a common good triple exists
  (`infra_612s_exists_outside_union`); Theorem 6.6 closes. Intermediate products at the level of A
  (interpretation already recorded for `IsFiniteProductTiedLevel`).
- `infra_612s_perm` proved (Dec 8) — port of `infra_612_tied_finite_perm_level` / `infra_612_finiteLevel_copy`,
  not a repair. 2733 "Finite products associate, are permutation invariant, and commute with coordinate
  projections." n-dimensional array: increasing Lemma 6.9 sequences for the factors (`infra_612s_increasing_seqs`;
  lengths separated by a finite supremum of chosen lengths below µ instead of successor cardinals, a proof
  detail only), generic entries of a finite product (`infra_612s_finite_generic`, one factor at a time with
  `infra_612s_product_entry`), an index tuple good for both orders (`infra_612s_comb`), Theorem 6.6 closes.
  The common bound σ is the maximum of the finitely many arities and ℵ₀ (all `< µ`, 2733 "bounded at the
  smallest level"). Level-µ copies of finite products are finite products (`infra_612s_finiteLevel_copy`).
- `infra_612s_proj` proved (Dec 8) — port of `infra_612_tied_finite_proj_level`, not a repair. 2733 "Finite
  products ... commute with coordinate projections." Generic entries of `j` restricted to the chosen factors
  agree with generic entries of the subproduct `j'` (`infra_612s_finite_generic` twice, `infra_612s_comb`);
  Theorem 6.6 closes. With this `general_proposition_6_12_scheme` (Proposition 6.12 for any working scheme,
  all seven clauses of 2733, same strength as the single-model `proposition_6_12`) is sorry-free.

### infra_615s_level_iso (Dec 9) — shared Section 6 lemma
interpretation (not a repair): for a natural presentation `G` and an order `J` of eligible size μ, `F(J)` is vertexwise K-isomorphic to any object at level μ through a structural isomorphism (`W.diagram_iso` on the empty list; aec.tex 3345 "Proposition 6.15, in its presentation-invariant form", Definition 5.2(2) "Every object at a level is isomorphic to a well-ordered presentation"). Written once from the route of `infra_83_samples_high_general` ("Y ≃ F(Z)") and `infra_67s_chart_suborder`; `infra_83_samples_high_general` now uses it instead of its inline copy. Input for the Lemma 8.3 evaluation stage (X_H = F(J_H), Y_H ≃ F(Z_H), 3364).

### infra_general_tail_closed_under_subclass proved (Dec 9)
REPAIR OF STUB DECOMPOSITION. aec.tex 2132: the intersection with the bound-closure class is closed under strictly increasing countable suprema. The set of `general_tail_closed_under` is `testingClosed C g`. `testingClosed_countablySupClosed` supplies `CountablySupClosed`, and `general_closedTail_under` supplies unboundedness, so the set is an `EligibleSubclass`. `infra_general_tail_closed_under_of_subclass` forgets that to a `Tail`. The original `general_tail_closed_under` keeps its proof. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_freeLift_congr_src left sorry (Dec 9)
`IsFreeLift` has two fields. Neither moves along `SameGaloisType p p' e' (Equiv.refl p'.idx)` from the hypotheses of `infra_freeLift_congr_src`. Sorry left in place.

The first field is `SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx)`. A witness is a common extension of `p.host`. A witness for `p` and `p'` is a common extension of `p.host` and `p'.host`. The conclusion needs a common extension of `p'.host` and `q.host`. That is transitivity of Galois types, `infra_79s_trans_at`, which needs `General.AmalgamationAt` at a level bounding both hosts, plus `IsWorkingPackage`. The stub has neither, and no bound `p.ν ≤ l`. `infra_galois_transport_permitted` pushes one tuple along a permitted arrow of its own host, over the same base. It does not replace `p` by a Galois-equivalent tuple on a different host.

The second field is `∃ I : ApproximationSequence p, ∀ Z, #ι ≤ I.τ → ∃ Z0 xs, IsMajorityValue I Z0 q.hν q.host xs`. The sequence's `few_exceptions` compares `typeJoint Z` in `p.host` with `seqJoint (family i) Z` in the base. `infra_79s_seq_diagram_transfer` moves the family along `e'` once those diagrams agree with the diagrams of `p'`. The agreement is `infra_79s_diagramEq_of_sameGalois`, and that lemma needs `#(p.idx ⊕ ι) < p.ν` and `< p'.ν` because `diagram_preserved` only applies to lists shorter than the host level (`WorkingScheme.lean`). `ApproximationSequence` gives `#ι ≤ τ` and `#(κIndex × p.idx) < μ` at the base level. It does not give `τ < p.ν` or `#p.idx < p.ν`. A query of size `τ` need not be a legal diagram in the host, so the sequence is not known to be invariant.

### infra_freeLift_congr_tgt left sorry (Dec 9)
Same two fields, on the target. Sorry left in place.

`SameGaloisType q (q'.restrict)` is not the conclusion. The conclusion's Galois conjunct is `SameGaloisType p (q'.restrict f hf) (e.trans e') (Equiv.refl q'.idx)`. The given witness identifies `p` with `q.restrict`, whose inclusion is `f ≫ q.incl` and whose host is `q.host`. Replacing `q` by `q'` replaces that inclusion by `f ≫ q'.incl` and that host by `q'.host`. Composing the two Galois witnesses is again `infra_79s_trans_at`, which needs amalgamation. `hs` identifies `q` with `q'` over `B`, so the hosts of `q` and `q'` need not be the same object.

The majority list `xs` is a list in `q.host`. `IsMajorityValue` for `q'` asks for a list in `q'.host`. Nothing in `IsFreeLift` supplies an arrow `q.host → q'.host`, so the list does not move with `SameGaloisType q q'`. The approximation sequence itself stays on `p` and does not need to move, but the theorem does not go through while the Galois conjunct and the majority list do not.

### Free-lift transport restated (stubs, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2710 is Theorem 6.10. aec.tex 2105: an arrow "sends every list to a D-equal list under every arrow".

`infra_freeLift_congr_src` and `infra_freeLift_congr_tgt` left `FreeExtension.lean`. The target step is now `infra_freeLift_push_tgt`: a permitted arrow of the host pushes the tuple (`incl ≫ h`, entries `h.mapOcc`), and `diagram_preserved` needs `#idx` and the named sequence's `τ` below both levels of that arrow. The source step keeps the Galois move and adds `IsWorkingPackage`, `General.AmalgamationAt` at the host level, `#p.idx < μ`, and `I.τ < μ`, with both hosts at level `μ`. `infra_84_joint_U_marg` takes `hpack`, the ready predicate, amalgamation at `M.μ`, `#b < μ`, and `ℵ₀ < μ`. Those are the ready-level data of `lemma_8_4`.

### infra_freeLift_push_tgt left sorry (Dec 9)
The statement is unchanged and still `sorry`:

`infra_freeLift_push_tgt` takes the Galois conjunct and a named approximation sequence of `IsFreeLift p q f hf e`, a permitted arrow `g : q.host → H'`, and `#p.idx < q.ν`, `#p.idx < ρ`, `I.τ < q.ν`, `I.τ < ρ`. It concludes `IsFreeLift p qPush f hf e`, where `qPush` has host `H'`, inclusion `q.incl ≫ g`, and entries `g.mapOcc`.

### infra_freeLift_congr_src proved (Dec 9)
`SameGaloisType.swap_refl`, `unswap_refl`, and `infra_79s_trans_at` at `General.AmalgamationAt W p.hν` identify `p'` with `q.restrict`. The index `(e'.symm.trans e, refl)` is the same witness reindexed by `congrArg`. `infra_79s_diagramEq_of_sameGalois` and `infra_79s_seq_diagram_transfer` move the named sequence, using `#p.idx < μ` and `I.τ < μ`. Majority lists reindex by `Equiv.sumCongr`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

The majority list pushes along `g`: `diagram_preserved` sends `xs` to a D-equal list in `H'`, and `diagram_trans` keeps the comparison with the rows in the base. That half is not the obstruction.

The Galois conjunct is `SameGaloisType p (qPush.restrict f) e (Equiv.refl _)`. A witness is a pair of arrows from the two hosts into a common object. The given witness has an arrow `f2 : q.host → top`. Post-composing `f2` with `g` still starts at `q.host`, so it is not an arrow out of `H'`. `infra_galois_transport_permitted` identifies `q` with `qPush` by the witness `(g, refl)` and top `H'`. Chaining that identification with `p ~ q` is transitivity (`infra_79s_trans_at`), which needs `General.AmalgamationAt`. The stub does not assume amalgamation. Sorry left in place.

`infra_84_joint_U_marg` stays sorry. Its assembly is `realizes`, `along`, `hfree`, `infra_freeLift_congr_src`, and `infra_freeLift_push_tgt` along `layU`. The push is the missing piece. `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.

### Handoff (Dec 9, after 439e9bd3)
- `f4186190`: free-lift transport restated. Source congruence names amalgamation and `τ < μ`. Target step is `infra_freeLift_push_tgt`. `infra_84_joint_U_marg` takes `hpack`, readiness, amalgamation, and the level bounds.
- `e245c23c`: `infra_freeLift_push_tgt` stays sorry. Post-composing the Galois arrow does not produce an arrow out of the new host.
- `439e9bd3`: `infra_freeLift_congr_src` proved. Axioms the standard three.
- Sorry count 50. Done 1646.
- Next leaf: `infra_84_joint_C` (column 1, Section 8). aec.tex 3405 and 3412: inside `T`, the joint with the mark is the mixed free lift over `C`. `infra_84_joint_U_marg` stays blocked on `infra_freeLift_push_tgt`. `infra_85_core` was not started.

### infra_freeLift_push_tgt proved (Dec 9)
The witness `(g, refl)` shows `q.restrict f` and the pushed tuple, read back over `A`, have the same Galois type. The inclusion is `f ≫ q.incl ≫ g` by `Language.Embedding.comp_assoc`. `infra_79s_trans_at` at `q.ν`, using `hap`, attaches the free lift's witness `p ~ q.restrict f`. Each majority list is pushed by `diagram_preserved`; the joint `p.idx ⊕ ι` is shorter than both levels because `#p.idx` and `I.τ` are. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### Handoff (Dec 9, after 99141678)
- `ac0ce559`: `infra_freeLift_push_tgt` takes `General.AmalgamationAt` at `q.ν`. `layU` is same-level at `M.μ = ν`. `infra_84_joint_U_marg` already has that hypothesis.
- `99141678`: `infra_freeLift_push_tgt` proved. Axioms the standard three.
- `infra_84_joint_U_marg` is open. The push keeps the base, and the marginal's target is over `A_{H'}` while the mark is over `A`; `hglue` identifies the two inclusions.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.
- Sorry count 49. Done 1647.
- Next leaf: `infra_84_joint_U_marg` (column 1, Section 8). aec.tex 3412: "the marginal of b over A_{H'} is the prescribed free extension." `infra_85_core` was not started.

### Strip (s1) stops on template composition

`PresentationData.pushOcc_comp` (`AEC/Section6/General615.lean:1546`) rewrites the strip by `W.template.onOrder_comp`. That is `TermTemplate.onOrder_comp` (`AEC/Section5/TermTemplate.lean:81-85`): `(onOrder (f.trans g)).onVertex v x = (onOrder g).onVertex v ((onOrder f).onVertex v x)`. The same call is at `General615.lean:2886` and `:3036`. It is a field of every term template, not a fact that exists only for `W.template`, but the proved strip is written against `W.template`, and retyping `NaturalPresentation` would turn that proof into a sorry. (s1) is not committed. (s2)–(s4) wait on it.

### Handoff (Dec 9, after dbc02241)
- `dbc02241`: `Infra84Ready.unique` is Theorem 6.10's uniqueness half on the ready class. `infra_84_ready_subclass` stays proved; the class is `E0 ∩ Tu` by `EligibleSubclass.inter`. `infra_84_layout_tiedFree` is the new open stub. `infra_84_joint_T` and `infra_84_joint_Tprime` are blocked on it.
- `infra_84_layout_tiedFree`, `infra_84_joint_T`, and `infra_84_joint_Tprime` stay sorry (see above).
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`.
- Sorry count 44. Done 1655.
- Next leaf: `infra_84_layout_tiedFree` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_85_core` was not started.

### Generic strip (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION. aec.tex 2761: "In addition to its fixed template F, one may use a presentation G". `NaturalPresentation` in `General615.lean` stays the proved presentation of `W.template`. `NaturalPresentationT` is the same data for an arbitrary `Tm : TermTemplate K S`. `infra_615T_pushOcc_comp` is the copy of `General615.lean:1538`, and the rewrite at `:1546` will be `Tm.onOrder_comp` (`TermTemplate.lean:81-85`). `infra_615T_scheme_arrow_glue` is the copy of `General615.lean:2846`; the rewrites at `:2886` and `:3036` will be the same law. Both theorems are sorry.

### The strip glue stays sorry

`infra_615_scheme_arrow_glue` (`AEC/Section6/General615.lean:2863`) begins by calling `infra_615_scheme_stage_strong` (`:2762`), and that lemma takes `N : NaturalPresentation W fs Adm`. The presentation there is `W.template`. The rewrites at `:2886` and `:3036` are `W.template.onOrder_comp`, the field `TermTemplate.onOrder_comp` (`TermTemplate.lean:81-85`), which `infra_615T_pushOcc_comp` already proves for an arbitrary template. The copy of the glue stops at `stage_strong`, because that lemma is stated only for `NaturalPresentation`. `General615.lean` is unchanged. `infra_615T_scheme_arrow_glue` stays sorry.

### Handoff (Dec 9, after 6c0521b8)

- `e3479b21`: the joint in `T` is the layout type. The section and the layout are the one free lift, and Corollary 6.7 pushes the witness back into `Tt`.
- `7fdc5a32`: the image joint in `T'` is the same free lift. `F.htypes` carries the reading in `T` to the image in `T'`. `infra_84_joint_diag` becomes done.
- `d7b51a20`: `NaturalPresentationT` is a presentation of an arbitrary term template. `infra_615T_pushOcc_comp` and `infra_615T_scheme_arrow_glue` are the strip stubs. `General615.lean` is unchanged.
- `6c0521b8`: `infra_615T_pushOcc_comp` is the composition law, by `Tm.onOrder_comp`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`.
- Sorry count 42. Done 1661.
- Next leaf: `infra_615T_scheme_arrow_glue` (the strip glue; see above). The open Section 8 embedding is `infra_84_built_embed`. aec.tex 3407: "The presentation-invariant universal-strip result embeds V over A into A_{H'}." `infra_85_core` was not started.

### Lemma 6.4 padded clause checked; Lemmas 12.5 and 12.6 levels restated to an eligible subclass (Dec 15)

* Lemma 6.4 (fidelity check, no change): aec.tex 2593 states, after the well-ordered clause, "For a padded order that need not be well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded subset and closure under the profile-count growth used in the proof. The conclusion then holds simultaneously at any one specified bounded test size." This clause IS stated and proved in Lean: the paper's Lemma 6.4 on the main path is `general_lemma_6_4` (Section6/General615.lean), the pair `general_64_wellOrdered ∧ general_64_padded`; `general_64_padded` takes prescriptions on every bounded list (#β < µ), coherent, with the closure hypothesis `infra_69_pad_recursion_closed σ b κ µ` (the σ⁺ profile-count recursion from the test size κ staying below µ), and concludes for every list of size at most κ (one specified bounded test size). Both are sorry-free (propext, Classical.choice, Quot.sound). `lemma_6_4` in Section6/Results.lean is the off-path presentation-level packaging of Proposition 4.9 (the well-ordered clause only, for an `OrderPresentation`); it is not the main-path statement, so it is not a fidelity gap. The active step of Theorem 12.2 (4780 "placement by Lemma 6.4") must use `general_64_padded`.
* INTERPRETATION (statement strengthened to the paper's strength): `Lemma125Conclusion` (so `lemma_12_5`, `infra_12_5_assemble`, `infra_12_5_remaining`, `infra_12_5_raw`) and `lemma_12_6`, `infra_12_6_assemble`, `infra_12_6_remaining`, `infra_12_6_above` now give `EligibleSubclass Set.univ T` instead of `∀ κ, ∃ µ, κ ≤ µ ∧ µ ∈ T`. aec.tex 4822 (Lemma 12.5) "whenever |J| = µ and µ is a sufficiently closed level above the input cardinals, |J₀|, and this bound"; 4832 (Lemma 12.6) "Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level"; 2773 "We retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently closed level below is chosen in its unbounded refined subclass". Needed because Theorem 12.2's active step intersects these classes with Lemma 12.3's (4768 "Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional layout bounds"). Both leaves (`infra_12_5_raw`, `infra_12_6_above`) are still sorry, so no proof changed.
