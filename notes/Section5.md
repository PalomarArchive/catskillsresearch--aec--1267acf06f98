### fid_67 level closure: the paper's Convention 5.3 (cycle 102, revised)
Section 7 preamble (aec.tex ~2802): "We use the refinements of the eligible levels required in Section 6. ...
We retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently closed level
below is chosen in its unbounded refined subclass." Section 6 preamble (~2555): "For the supply of unbounded
refinements and larger auxiliary levels, we use the eligible-subclass hypothesis of Convention 5.3: the input
class contains a fixed definable unbounded subclass closed under suprema of strictly increasing countable
sequences. This subclass is used only to supply levels; the bounds below depend on fixed scheme data and bounded
arities." Convention 5.3 (~2130): "The input eligible class S must contain a fixed definable unbounded subclass T
closed under suprema of strictly increasing countable sequences. ... arbitrary unboundedness of S does not imply
it." Second paragraph (~2133): "For a fixed definable bound function, choose successive members of T beyond all
its values on the ordinals below the previous member, and take their countable supremum. This gives arbitrarily
large members of T strictly closed under that bound. The intersection with the bound-closure class is still closed
under strictly increasing countable suprema. A threshold only removes an initial segment. For a limit-point
refinement ... use {µ ∈ T: sup(T ∩ µ) = µ > 0}; ... Repeat for the finite refinement list, including the finitely
many bound functions then required."
Lean: `General.LevelClosure W T5` (data P of D, g, E + unboundedness of `General.closureTail P T5` inside T5);
`general_levelClosure` takes `hT5 : EligibleSubclass W.eligible T5` (Section5/EligibleSubclass.lean) and
`[CategoricalUnbounded K]` (Prop 4.2's hypothesis); the tower argument is `infra_78_closedTowerT_sup_mem`
(ClosureLevelT.lean), proved. All 12 `general_*` statements carry `T5`, `hT5`, and 7.8/7.9/7.13 take `Cl : LevelClosure W T5`.

**Standing hypotheses of the general port (paper, settled).** `[CategoricalUnbounded K]`: Remark 2.4 (aec.tex ~878):
"Below we fix one AEC categorical unboundedly often." The tails of the 12 `general_*` statements lie inside the
eligible subclass `T5` (`T ⊆ T5`): Section 7 preamble, "every larger auxiliary sufficiently closed level below is
chosen in its unbounded refined subclass"; Theorem 8.6, "The output class retains the eligible-subclass hypothesis."

## Cycle 106 — the open question on in-object saturation is settled by the paper

Aec.tex, right after Definition 5.2: "The empty list is included in the third condition, and has one diagram.
Consequently all objects at any one eligible level are isomorphic." So `IsSaturated` (realization in an
extension `Z`) gives realization in `X` itself: `diagram_preserved` makes `xs` and `f xs` diagram-equal, and
`diagram_iso` gives a structural isomorphism `θ : X → Z` with `θ xs = f xs`; pull `zs` back along the bijection
`θ`. `general_615_saturated_in_object` is filled with no new hypothesis. The same sentence answers the
earlier "relate W-objects to presentations" problem: every W-object at level `µ` is isomorphic to `G(J)`,
and Def 5.2(2) ("every object isomorphic to a well-ordered presentation") records the presentation form.
Also found in Def 5.2(3): "The number of diagrams at a fixed arity has a set-sized bound independent of the
level" — this clause is NOT in the Lean `WorkingScheme` (no diagram-count field); it is what
`general_proposition_6_3` (uniform testing `g`) needs, so that node cannot be proved until the clause is added
(the paper states it, so adding it is paper-faithful, not a new hypothesis).

## Cycle 107 — Def 5.2(3) diagram count; presentation data on the orders 6.15 uses

**Def 5.2(3) added (d8ebf2a).** "The number of diagrams at a fixed arity has a set-sized bound independent of
the level." `WorkingScheme.diagram_count_bound`; proved at `WorkingScheme.emptied`, `SingleModelData.scheme`
(`count_bound`: distinct diagrams are distinct strong-map classes of `E(ρ)` at one large level,
`mk_strongClassQuotient_le` generalised to every arity) and `namedWorkingScheme` (arity `ι ⊕ α` of `W`).

**`PresentationData W fs µ hµ Adm`.** The old data assumed `G(J)` an object at *every* order of size `µ`; then
`G = F` cannot instantiate it (Lemma 5.4: `F(I)` is an object for padded `I`), so `general_corollary_6_16`
(which needs `G = F`) was unprovable. The data now carries the class `Adm` of orders at which `G` is an object;
`pres`, `e`, `e_edge`, `arrow`, `natural` require `Fact (Adm J)`; `adm_mono` closes `Adm` under same-size
enlargement (the enlargements `J*`, amalgams, tower stages, `J⁺ ⊇ J`, `S ∪ V ⊇ V` the proof forms). The old
`Padded` hypotheses of the general chain are gone; `Fact (Adm J)` appears only where `G(J)` is formed.
Quotes:
- aec.tex 2761 (Prop 6.15): "every presentation G(J) used below, for an order of size µ, is an object of C at
  level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the
  order enlargements and padded orders used."
- aec.tex 4828 (Lemma 12.6 proof): "The subpresentation E(S ∪ V) is a strong submodel of E(J) and has
  cardinality µ ... Saturation for bounded K-diagrams in E(S ∪ V) therefore realizes the joint diagram of z*
  with this entire list, producing z." So `G(S ∪ V)` is an order used: `general_proposition_6_15` takes
  `∀ n S0, #S0 < µ → Adm ↥(S0 ∪ V n)` (the orders used), `general_615_realize_over_S` takes `Fact (Adm ↥SU)`,
  and the shift lemmas take `Adm ↥Vs`; the tower lemmas take the stage instances and `Adm` of the fresh parts.
- aec.tex 2152 (Lemma 5.4): "Consequently F (I) is an object whenever I has eligible cardinality µ and contains
  a well-ordered subset of cardinality µ. We call such an order padded."
- aec.tex 3345 (where 6.15 is applied to F): "We may take J, Z, and a further order W, to be padded dense orders.
  Padding means that the order has a well-ordered subset of its own cardinality. In addition, W has many
  disjoint convex substrips, each of the level size." For `G = F`, `Adm` = padding and the strips are built
  with padded substrips; `isPadded_union_bounded` then gives every `S ∪ V` padded, and `isPadded_of_embedding`
  is `adm_mono` (both done, `GeneralPresentationF.lean`). The remaining fields are the stub
  `general_presentationData_F` (Lemma 5.4).
`infra_615_stripTower_of_strip` now also returns `T.X (n+1) \ T.X n = V n` (it already proved it).

## Cycle 110 — Def 5.2(1) unions clause made faithful (needed for Lemma 5.4 / general_presentationData_F)
Paper 2383: "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is
an object at that level and the inclusions into it are arrows. If all members of the chain map by the inclusions into
one object Z at an eligible level ν ≥ µ, then the inclusion of the union into Z is an arrow."
The old `HasChainUnions.union` had an arrow `le i j` for *every* pair (so the members were mutually isomorphic and the
single-model proof just took a member) and `#index ≤ µ`; it could not be applied to a genuine chain such as the
F(J), J ⊆ I well-ordered, of Lemma 5.4 (2160: "⋃ F (I) = ⋃_{J∈J} F (J)", J of size 2^µ). New clause: index a nonempty
linear order, arrows only for i ≤ j (identity, composition), "union has total cardinality µ" as a set of ≤ µ
occurrences representing all occurrences up to the chain maps, the union covered by the inclusions, and the
upper-bound clause for cocones (i ≤ j). Re-proved: single-model (`exists_directed_union_cover`, Lemma 2.1 direct
limit), named transfer, emptied scheme. `SystemArrow.ext` moved to Section5/SystemArrow.lean.

## Cycle 112 — eligible levels are infinite (Convention 5.1)
aec.tex 2088, Convention 5.1: "An eligible level is an infinite cardinal belonging to the class of cardinals on which
the particular construction under consideration has been established." `WorkingScheme` lacked this; added field
`eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ`. Instances: single-model (`aleph0_le`), named (`hinf`), emptied (new
hypothesis; Audit counterexample now uses `{μ | ℵ₀ ≤ μ}`). This removes the finite-µ case split from padded_object.
Board edges (owner item 1): `general_proposition_6_3` is stated for an arbitrary `NaturalPresentation N` (any `Adm`), so
its Lean proof can only use N's own presentations (and `adm_mono` for same-size enlargements such as order amalgams);
Lemma 5.4 is about F and cannot be invoked for a general N. No edge from the general_54 stubs to 6.3 is added; Lemma
5.4 enters only through `general_presentationData_F` (G = F for Cor 6.16).

## Cycle — SatisfiesExhaustion restated to paper ℕ-chain (Dec 4, 2026)

Restated `SatisfiesExhaustion` in `PackageClauses.lean` from “DiagramEq on every list of size < μ”
to the paper form (aec.tex 2389 / `Section5/text.md` §5.1(4)): compatible DiagramEq matches on an
increasing ℕ-chain of bounded lists that exhaust the domain. Producers updated:
`SingleModelPackage.satisfiesExhaustion` (still trivial), `EmptiedScheme`, `NamedPresentation`,
`NamedPackageTransfer` (name preservation via `namedDiagramEq_iff_iso` at a covering stage).

`general_615_tower_exhaust` remains open: the clause fidelity blocker is removed, but the
SystemArrow construction (vertexwise strong towers + stage lifts + glue) is still unproved.

### Fixed distinguished data in the presentations (Dec 9) — REPAIR OF STUB DECOMPOSITION (definition fidelity to Def 5.2(2); not of the paper)
English, Definition 5.2(2) (aec.tex 2103): "Its elements are represented by labels applied to finite increasing lists from I ... Fixed distinguished data are included in this request"; aec.tex 4072: "All distinguished data here already belong to the parameter model ... adding them as constants".
- Reading (owner decision): the distinguished data of a presentation F(I) are realizations of fixed labels on the empty list, with an index type independent of I, each named by its own label (constants: injective labels). `DistinguishedData` is not part of `WorkingScheme`, so this is the structure `DDFixed DD N` (`AEC/Section8/DDFixed.lean`) and the standing assumption `DDFixedPres W DD` (some padded natural presentation with fixed data).
- Without it `infra_83_eval_dd_incl_general` is false in general (`DD.dat` on `N.pres` objects is otherwise arbitrary).
- `infra_72_testing_tail_of fs N Q hQ` builds the testing tail on a given presentation; `infra_72_testing_tail` is now its corollary (all ~40 callers unchanged). Sections 5–7: nothing else re-proved.
- `hfix : DDFixedPres W DD` added next to `harr` in `infra_83_eval_template_general`, `infra_83_evaluate_on_H_general`, `infra_83_values_general`, `infra_83_remaining`, `infra_83_assemble`, `lemma_8_3` (no Lean caller of `lemma_8_3` exists; Lemmas 8.4–8.6 and Section 9 cite it only in English).
- Section 9 (owner-approved minimal edit): field `CubeScheme.IsMarked.ddFixed : DDFixedPres C.W C.markData` next to `arrows`; discharged for the 0-cube in `infra_9_3_zero` (`ddFixedPres_none`: no data). The increment case (axis marks of `C_{n+1} = (C_n)^b`) is constructed inside the existing `sorry` of `infra_9_3_succ` and is recorded there (Section 9 to be worked later; eval_mark shows the marks of F^b(I) are supported in every nonempty s, i.e. fixed under all F(f)). No Section 9 theorem statement changed.
