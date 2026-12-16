## Cycle notes (2026-12-05, autoloop)

**`general_proposition_7_5` vs English (verified 2026-12-05).** `AEC/Audit/StructuralIso75.lean` showed a package-legal `WorkingScheme` with `IsStructIso :=` bijective ∧ has a fixed point still satisfies Def 5.2(3) `diagram_iso`, but clause 2 fails for a fixed-point-free derangement. **Not an English counterexample:** ordinary unmarked schemes take isomorphism = bijectivity. **Fix applied:** `general_proposition_7_5` now requires `IsOrdinaryScheme W`; audit proves `fixScheme_not_ordinary`. **Board (2026-12-05):** English proof leaves in `GeneralPrimeness.lean` (`general_75_closed_tail`, `general_75_place`, `general_75_embed`, `general_75_iso`, `general_75_product_free`); `general_proposition_7_5` is a sorry-free assembly of the shared-tail leaves and is **blocked/gray** on them.

**`infra_84_layout_chart` obstruction.** The stated segment-chart conclusion is false for every `Layout84Layout`: the two segment images must both contain an injective copy of the base of size `ν > LS(K)`, but disjoint-support term representatives intersect in at most `LS(K)` elements. Reformulation must allow the shared base in both designated parts.

**`general_proposition_7_8` — Path A only.** The English [Proposition 7.8](AEC/Section7/Proposition_7.8.md)
applies to arbitrary working schemes. The verified statement requires `oneVertexShape` and
`W = Cl.P.scheme`, as in the Proposition 7.5 packaging; it does not generalize the matrix argument.
It uses the actual unbounded `Cl.tail` inside `T5`, so the level is chosen before the mark and `θ`.
Both the finite case and the bounded case with [Definition 7.7](AEC/Section7/ContinuityCondition.md)
allow any input host and give a same-level realization with relative isolation for every `|c| ≤ θ`.
The bounded case reuses the given continuity tail and chain maps; it does not assume continuity
on all closed levels or intersect arbitrary cofinal tails.

**`infra_84_layout_arrow` and `infra_84_layout_arrow_T` — bounded `U`-leg only.**
Equation (8) in [§8.2](AEC/Section8/text.md) compares bounded joint lists. For any one
`U`-list of length `< ν`, the prescribed-tuple clause of Corollary 6.7 produces a strong
arrow on **all** of `U_{H′}` fixing **all** of `A_{H′}` and matching that list in the
specified ambient. This is proved on both sides by `infra_84_arrow_over_of_bounded_tests`.
It does not give one arrow matching every `U`-list. Enumerating `U` requires `ν`
entries, and `Layout84Layout` supplies no term-hull generation by the two legs or
coherence of the stage maps away from them. This is a missing implication, not a
counterexample. The paper instead uses local candidate realizations and compact placement.

### Theorem 7.9 scope

`general_theorem_7_9` proves [Theorem 7.9](AEC/Section7/Theorem_7.9.md) only for
`oneVertexShape` and `W = Cl.P.scheme`, matching Proposition 7.8. The conclusion is an
all-dominated realization over `X + b`, not merely a tied-free lift. Both finite marks and
bounded marks satisfying general Definition 7.7 use the same tail `Cl.tail ⊆ T5`: its
7.8 recursion bounds already give the 6.15 closure needed for existence. The bounded
case retains the original continuity witness via `SatisfiesContinuityTied.toSingle`.
There is no input host-level restriction. Every all-dominated realization embeds over `X`
and the marked occurrences into any realizing ambient at an eligible `ν ≥ μ`.
The arbitrary-scheme isolation, retraction-pair and primeness arguments remain unported;
the Path A proof is not evidence that the paper's broader claim is false.

### Lemma 7.11 scope

`general_lemma_7_11` proves [Lemma 7.11](AEC/Section7/Lemma_7.11.md) for
`oneVertexShape` and `W = Cl.P.scheme`, as in Proposition 7.8 and Theorem 7.9.
It uses the original `General.TiedListWitnessingChain`: the stages, maps, marks,
coupling and tied freeness are unchanged when read as a Path A chain. The finite
tuple `x` has a host at level `μ`; the product hypothesis compares `x` with **each
finite injective selection** of marks over `A`. The conclusion is tied freeness
of `tp(x/M_δ)` from `A`, not freeness of the list itself.

The witness tail is `Cl.tail ⊆ T5`. At its eligible levels, `ℵ₀`, `P.g ℵ₀` and
`LS(K)` are below `μ`, so the wider test arity `ℵ₀ + (P.g ℵ₀ + LS(K))` is also
below `μ`. Thus `Cl.tail` supplies both recursion bounds for `infra_711_at_level`
without a further tail or a bound on the length of the chain. For arbitrary `W`,
the tied product argument at successors and tied continuity at limits remain unported.

### Lemma 7.12 scope

`general_lemma_7_12` proves [Lemma 7.12](AEC/Section7/Lemma_7.12.md) only for
`oneVertexShape` and `W = Cl.P.scheme`. Both clauses hold on `Cl.tail ⊆ T5`:
each member is a 7.8 closure point, hence 6.15-closed, and eligibility places
the wider 7.11 test bound below it. No intersection of unrelated tails is used.

* **Existence:** a well-ordered, product-independent list of finite tuples
  with `|δ| ≤ μ` has a tied witnessing chain with all-dominated increments.
  The chain carries its original coupling to the given list: the marks and the
  list agree in one extension of its ambient.
* **Uniqueness:** for two witnessed lists, agreement of successive marginal
  types gives one amalgam over `A` identifying their whole lists. Individual
  entries may be bounded rather than finite (the entry equivalences transfer
  the bound to the second list); each list's total length may equal `μ`.
  This does not assert uniqueness of the chains or require `|δ| ≤ μ` here.

The chain construction and the recursion comparing marks in common objects
remain unported for arbitrary working schemes.

### Theorem 7.13 scope

`general_theorem_7_13` proves [Theorem 7.13](AEC/Section7/Theorem_7.13.md)
only for `oneVertexShape` and `W = Cl.P.scheme`. A bounded, well-ordered,
product-independent list of finite tuples has total length **strictly below**
`μ`; no separate bound on the number of entries is imposed.

* Matching marginal types determine the whole type among product-independent
  lists. Along a permitted same-level extension a tied free lift has the
  required tied products on finite selections; its finite coordinate types
  determine it among same-level competitors.
* The supplied `Cl.tail ⊆ T5` works both for the theorem and for its
  Definition 7.7 conclusion. Its levels are 7.12 levels, so the Path A
  continuity proofs apply to the given chain at `ν = μ` and at `ν > μ`.
  This does not assume two arbitrary unbounded tails intersect unboundedly.
* The all-dominated realization and the original list embed in a common
  same-level ambient, agreeing on the base and every marked occurrence.

`LevelClosure` gives levels, not an identification of an arbitrary scheme
with `Cl.P.scheme`. The product, continuity and realization arguments for
arbitrary working schemes remain unproved; they are not part of the completed
scoped package.

### Theorem 7.9 for an arbitrary working scheme (`general_theorem_7_9_scheme`, Dec 8)

- Triage of the "too narrow" cited results. `general_theorem_7_9`, `general_proposition_7_5`
  and `general_theorem_7_13` are Path A only (`oneVertexShape`, `W = Cl.P.scheme`), while the
  paper states Section 7 for every working scheme (aec.tex 2802: "Throughout this section, C is a
  working scheme in the sense of Definition 5.2"). `infra_82_finite_realization` (7.9) and
  `infra_11_11_dominated` (7.13) need the general versions. `infra_10_1_moved_realization` does
  not need a general Theorem 6.10: it takes the free lift as a hypothesis (`IsFreeLift`, already
  defined for every scheme) and uses only its evaluation rule.
- New node `general_theorem_7_9_scheme` (AEC/Section7/GeneralTheorem79Scheme.lean): aec.tex 3217
  for every shape and working scheme. Interpretation, not a repair: "at sufficiently closed
  eligible levels" is an eligible subclass `T` of the Convention 5.3 class `T5` (aec.tex 2132:
  "The intersection with the bound-closure class is still closed under strictly increasing
  countable suprema"), so the steps' level classes intersect (`EligibleSubclass.inter`).
- Pre-decomposed along the proof (aec.tex 3008–3026): `infra_79s_lift_isolate` (lift to λ and
  Prop 7.8 with θ = ν), `infra_79s_retraction_pair` (Cor 6.16 and closure (6)),
  `infra_79s_descent` (Lemma 6.17 and downward transfer), `infra_79s_identify` (A' ≃ X),
  `infra_79s_rename` (transport), and `general_proposition_7_5_scheme_embed` (Prop 7.5 (1), the
  embedding clause). The assembly `general_theorem_7_9_scheme_exists` and the theorem are proved
  from these.
- `infra_82_finite_realization` proved from the finite clause of `general_theorem_7_9_scheme`
  (aec.tex 3529 "Existence is Theorem 7.9 applied to the finite prescription"). Interpretation, not
  a repair: `[CategoricalUnbounded K]` added to it and to `infra_82_exists_eligible` /
  `infra_82_exists_general`; it is the paper's standing hypothesis (aec.tex 489: "it suffices to
  fix one AEC K categorical in unboundedly many cardinals") and `lemma_8_2` already carries it.
  Its todo/ extract is deleted; the open work is now the six `infra_79s_*` / 7.5(1) stubs.
- `infra_79s_descent` proved from Lemma 6.17 and a new stub `infra_79s_mixed_76` (mixed-level
  Lemma 7.6 for an arbitrary scheme, aec.tex 3177). To use Lemma 6.17 on an eligible subclass, its
  body is factored out as `general_lemma_6_17_at` (levels in `testingClosed C Order.succ`, which is
  countably sup-closed by `testingClosed_countablySupClosed`); `general_lemma_6_17` is unchanged.

### Theorem 7.13 for an arbitrary working scheme (Dec 8)
- `general_theorem_7_13` is Path-A only (`oneVertexShape`, `W = Cl.P.scheme`), but
  `infra_11_11_dominated` needs it on the Section 11 scheme. Paper: "Theorem 7.13. Let b = (b_i)_{i < δ}
  be a bounded product-independent list of finite tuples over X at a sufficiently closed eligible
  level." (aec.tex 3270), and Section 7 is for any working scheme (aec.tex 2802).
- New: `general_theorem_7_13_scheme` (AEC/Section7/GeneralTheorem713Scheme.lean), same four clauses
  as the Path-A version, "sufficiently closed" read as an eligible subclass of `T5` (as for 7.9).
  Stubs `infra_713s_unique` (1a), `infra_713s_lift` (1b), `infra_713s_continuity` (2). Clause (3) is
  proved from `general_theorem_7_9_scheme` (aec.tex 3079: "We may now apply the general forms of
  Proposition 7.8 and Theorem 7.9 … Primeness gives the assertion about the actual ambient"), with the
  actual ambient the host of the list.
- OPEN (interpretation needed downstream): `infra_11_11_dominated` asserts `BoundedFreshHull` on the
  arbitrary tail `T` handed over by `infra_11_11_free_lift`, while 7.13 holds only at sufficiently
  closed levels. `infra_11_11_remaining` only needs `∃ T`, so the repair is to let the dominated step
  shrink the tail (intersect with the 7.13 subclass; `FreeLiftFresh`/`FiniteFreshProduct` are
  `∀ μ ∈ T` statements and pass to subtails). Not yet done.

### `infra_79s_lift_isolate` pre-decomposed; general Proposition 7.8 stated (Dec 8)
- aec.tex 3008–3011: "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a
  presentation arrow. Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ
  such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A."
- New: `general_proposition_7_8_scheme` (Prop 7.8 for every working scheme, same two clauses as
  `proposition_7_8`, "sufficiently closed" = eligible subclass of T5), `infra_79s_lift` (the lift,
  mixed tied free, keeping Def 7.7: "at every sufficiently closed eligible level to which p is freely
  lifted"), `infra_79s_transport` (7.8's realization has the lifted type, so the same restriction and
  tied freeness over X). `infra_79s_lift_isolate` is proved from these.
- Port scope (for the next rounds): the single-model 7.8 proof (Bookkeeping, Matrix*, ChainEngine,
  RecursionOutputs, IsolatedStage, ThetaShrink, IsolationTransfer, Prop78General, MixedDescent ...)
  is ~15k lines over `P : SingleModelData K`. The P-specific inputs are the block presentation
  `A ≅ E(σ⁺ ×ₗ μ)` (`infra_73_block_restriction`), the single-model approximation sequences
  (`infra_78_sequence_mixed`), mixed tied free lift existence (`infra_78_tied_free_lift_mixed`),
  `infra_73_differing_test` and the Fodor/ρ⁺ matrix. General counterparts exist for Prop 7.3, 6.15,
  6.16, 6.17 and 7.2 (`GeneralPackage.lean`) and for same-level isolation transfer
  (`GeneralIsolation.lean`); the mixed-level and matrix layers do not yet.

### `infra_79s_mixed_76` and `infra_79s_lift` pre-decomposed (Dec 8)
- Lemma 7.6 mixed (aec.tex 2910-2922), any scheme: `infra_79s_m76_fragment` (Prop 7.3 fragment
  below ν, 2914), `infra_79s_m76_free_lift` (2920, from `infra_79s_lift_free`),
  `infra_79s_m76_marginal` (2920), `infra_79s_m76_approx` (2916-2922, approximation list inside A),
  `infra_79s_m76_restrict` (2922). The mixed_76 proof composes them following 2922.
- Theorem 7.9 lift (aec.tex 3010): `infra_79s_lift_base` (presentation arrow to level λ),
  `infra_79s_lift_free` (tied-free lift realized at λ), `infra_79s_tied_congr` (tied freeness over
  the type, read as the restriction), `infra_79s_lift_continuity` (Def 7.7, 2928).

### `MinimalData.unique_ext` at level λ₀ (Dec 8) — interpretation, NOT a repair
- Paper: Prop 10.2 (aec.tex 3990) "over every M₀ ≤_K A ∈ K of size λ₀, there is exactly one
  nonalgebraic extension of p₀"; Galois types are "defined by identification in an amalgam over A"
  (2655, Theorem 6.6) and Theorem 4.11 amalgamates only at the closed level; 2802 "A type over an
  object at a smaller eligible level is computed in a section of that level"; Def 10.3 (4010)
  "in a strong section N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀".
- `unique_ext` (and `infra_10_2_type`) identified realizations in hosts N₁, N₂ of *any* size by an
  amalgam of N₁ and N₂ over A. That asks for amalgamation of arbitrary-size models over a λ₀-model,
  which the paper never proves (it amalgamates large hosts nowhere, 457). The field now takes
  `Model.card N₁ = λ₀`, `Model.card N₂ = λ₀`: the type over A is computed at λ₀.
- Users: `infra_10_7_st_uniq_amalg` already worked at λ₀ (passes its sizes). `infra_10_6_pB_restrict`
  (statement unchanged) now cuts both hosts to λ₀-sections containing A and the realization
  (2802), applies `unique_ext` there, and moves the joint diagrams back to the hosts along the
  strong section maps (`JointAgree.of_strong`) — exactly 4070 "Both types restrict to nonalgebraic
  extensions of p₀ over A and are equal there by Proposition 10.2. Their diagrams on Z are
  consequently equal." Audit witnesses take the two extra hypotheses.
- `infra_79s_identify` (aec.tex 3026) pre-decomposed, checked against the one-vertex
  `infra_79_identify` chain (`infra_78_tied_at_mixed`, `infra_78_seq_diagram_transfer`,
  `infra_78_marginal_identify_level` = anchor_iso / anchor_answers / anchor_transport /
  marginal_section / sameGalois_of_diagramEq): general ports `infra_79s_anchor_iso`,
  `infra_79s_anchor_answers`, `infra_79s_anchor_transport`, `infra_79s_id_section`; paper stubs
  `infra_79s_id_seq` (Lemma 6.9, 2701/2916) and `infra_79s_id_testing` (Theorem 6.6, 2643/2916).
  `infra_79s_galois_trans` now asks only the middle host at the larger level (interpretation:
  the identification chain ends at the level-ν section host).

### Section 7 general-scheme leaf stubs filled (Dec 8)
Ports of the one-vertex proofs using only the Definition 5.2 working-scheme rules (aec.tex 2802: "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated").
- `infra_78s_rename_iso` DONE (aec.tex 3001 "Renaming U along this isomorphism gives the asserted extension of the original X"): the fragment is pulled back along the inverse arrow of the structural isomorphism (permitted by coherence), exactly as in `infra_79s_rename`. No statement change.
- `infra_79s_lift_base` DONE (aec.tex 3010 "lift the type to a level-λ base by a presentation arrow"): X ≅ F(I) by Def 5.2(2) (`onto`), invert the structural isomorphism (coherence), and compose with the substitution arrow F(I) → F(λ.ord.ToType) along an order embedding I ↪o λ.ord.ToType (type I < λ.ord since #I = ν < λ). No statement change.
- `infra_79s_tied_congr` DONE (aec.tex 3010; tied freeness reads only bounded diagrams of the lower type): general-scheme ports of `infra_78_diagramEq_of_sameGalois`, `infra_78_seq_diagram_transfer`, `infra_612_dEq_transport`, `infra_78_tiedFreeMixed_left_congr` (only `diagram_preserved`/`diagram_reindex`/`diagram_trans`; level comparison by `vertex_card`, or vacuous when the shape has no vertex). No statement change.
- Restated (interpretation, NOT a repair) `infra_79s_galois_trans` (+ `p.ν ≤ l`, `r2.ν ≤ l`), `infra_79s_transport`, `infra_79s_identify`, `infra_79s_lift_isolate` (+ `p.ν ≤ l`); `general_theorem_7_9_scheme_exists` chooses `l ≥ max(μ⁺, p.ν)` (statement unchanged). Paper: aec.tex 3010 "Choose a much larger eligible λ > ν"; 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated"; 2643 "At sufficiently closed levels, C has amalgamation". `SameGaloisType` is one amalgam, so it composes only where the two witnesses can be amalgamated: compress both witnesses to level λ (Def 5.2(2) mixed downward) and amalgamate there (Theorem 6.6). An end host above λ would need amalgamation above every closed level, which the paper does not have (457 "No amalgamation ... hypothesis is assumed").
- `infra_79s_galois_trans` DONE: `infra_79s_amalgam_subclass` (Theorem 6.6 amalgamation on the testing-closed eligible subclass, as `infra_82_amalgam_eligible`), mixed-level `infra_79s_factorImage` / `infra_79s_compress` (Def 5.2(2) downward; vacuous for a vertex-free shape), and `infra_79s_trans_at` (compress both witnesses to λ, amalgamate over the middle host). Drops the spurious edge general_proposition_7_8_scheme → infra_79s_galois_trans (the proof does not use Proposition 7.8).
- `infra_79s_m76_restrict` DONE (aec.tex 2922 "restriction identifies q_{A′} with q_A"): restrict the identification of the lifts along A → B (same witness), reindex to u ⊕ c, and compose tp(q_A) = tp(q_B)↾A = tp(q_B′)↾A = tp(q_A′) twice by `infra_79s_trans_at` at the level of B.
- `infra_79s_rp_family` DONE (aec.tex 3013 "Choose ν distinct indices from the family in Corollary 6.16"): the approximate retraction of the testing-closed eligible subclass (`infra_72_testing_tail`, Corollary 6.16) at the level of B, restricted to a set of ν indices; almost-identity passes to the subfamily.
- `infra_79s_tied_type` DONE (aec.tex 3010, "Proposition 7.8 realizes the lifted type itself"): right congruence of mixed tied freeness along tp(t₁/B) = tp(t₂/B) (port of `infra_79_tiedFreeMixed_right_congr`) and left congruence along the restricted identification (`infra_79s_tiedFreeMixed_left_congr`). Drops the spurious edge general_proposition_7_8_scheme → infra_79s_tied_type.
- `infra_75s_embed_section` DONE (aec.tex 2900 Proposition 7.5 "every embedding ... of a section ... extends"; Def 5.2 mixed downward rule): mixed downward on the host occurrences of the section and the target tuple gives a level-ν object, and the image-factoring helper `infra_79s_factorImage` provides the section arrow; interpretation only, no repair.
- `infra_79s_rp_closure` DONE (aec.tex 3015-3020 "Iterate countably many times and take unions. Same-level chain closure and the common upper bound clause into A, U give the pair and (6)"): direct instance of the existing infrastructure `General.exists_retraction_closed_pair` (GeneralRetractionPair.lean, sorry-free, uses only mixed downward and chain unions), with seed sets the range of ι and of bU; eligible subclass taken to be T5 itself. Interpretation only, no repair.
- `infra_79s_id_testing` DONE modulo new stub `infra_79s_mixed_amalgam` (interpretation, no repair). Proof: level-ν sections of both hosts containing the base image and the tuple (Def 5.2(2) downward; aec.tex 2916 "computed by taking a level-ν section containing A and w"), diagram transfer by `diagram_preserved`, same-level Theorem 6.6 sufficiency on the sections (`infra_79s_testing_level`, aec.tex 2643, as `infra_72_differing_test`) with τ0 = g(max σ ℵ₀), then two amalgamations across levels carry the level-ν amalgam back to the level-l hosts. The new leaf `infra_79s_mixed_amalgam` is amalgamation of C with base and extensions at different sufficiently closed levels (aec.tex 2643 "C has amalgamation", 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension"); it is needed because Lean `SameGaloisType` amalgamates the whole hosts, while Def 5.2 and `general_66_amalgamation` give amalgamation at one level only. The same-level testing helper `infra_79s_testing_level` is sorry-free and usable directly for same-level separating steps.
- `infra_79s_id_seq` DONE (aec.tex 2701 Lemma 6.9; 2916 "computed by taking a level-ν section containing A and w ... Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν"): a level-ν section C of the host containing the image of X and the tuple (Def 5.2(2) downward), the approximate retraction C → X of the testing tail at ν (Corollary 6.16), `General.retractionSequence` at size max τ0 ℵ₀, and transfer of the exception sets from C to the host by `diagram_preserved`. Interpretation only, no repair.

### `infra_11_12_fb_dominated` is Proposition 7.5(3) for `G_L` (Dec 8) — finding, no statement change
- aec.tex 4534 "Domination of U over X + d now makes tp(a_n/U) free from X" is exactly Prop 7.5(3), 2888 "In an actual
  coupling, if a bounded tuple x has product with b over X, then tp(x/Y) is free from X" (Y = U all-dominated over
  X + d, b = d, x = a_n). The repo proves 7.5(3) only for single-model schemes (`general_75_product_free`,
  `proposition_7_5_product_free`, `oneVertexShape`, `W = C.P.scheme`). An any-scheme Prop 7.5(3) (proof 2888: symmetry,
  type-identifying amalgamation, Lemma 7.2, testing theorem) is not on the board; it belongs to the Section 7 general
  port. Once it exists, `infra_11_12_fb_dominated` is an instance of it at the levels of `G_L`.

### `general_proposition_7_5_scheme_product_free` (Proposition 7.5 (3), any scheme) stated and pre-decomposed (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 2888 "In an actual coupling, if a bounded tuple x has product with b over X, then tp(x/Y) is free from X"; proof 2904 "For the third assertion, use symmetry and the definition of product to choose a model W ≥ X containing x over which b is free from X. Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X. Hence x and (b, c) have product over X. Symmetry and projection give the free evaluation of x on every bounded test c from Y. The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)."
- Statement: general form of `general_75_product_free` (single-model): eligible subclass T of T5; `Y` all-dominated over `X + b` (Def 7.4), `x` hosted at the level of `Y` ("actual coupling", 2802 one level), `#x.idx < μ` ("bounded"), tied product (`General.IsProductTied`) ⇒ `General.IsTiedFreeMixed f (x ↾ X) x`.
- Stubs (proof of the assembly is filled): `infra_75s_pf_tests` (testing theorem, 2904 last sentence; Theorem 6.6 and the tied free lift of Theorem 6.10), `infra_75s_pf_product` (steps up to "Hence x and (b, c) have product over X", cites Lemma 7.2 = `general_lemma_7_2`, already any-scheme), `infra_75s_pf_project` ("Symmetry and projection give the free evaluation").
- Board: edge general_proposition_7_5_scheme_product_free → infra_11_12_fb_dominated (4534 "Domination of U over X + d now makes tp(a_n/U) free from X" is 7.5(3) for G_L); general_lemma_7_2 → infra_75s_pf_product; general_theorem_6_6 → infra_75s_pf_tests.

### Theorem 7.9 (any scheme): the type p is at X's level (Dec 8) — interpretation, NOT a repair
- aec.tex 3008 "every finite-tuple type p = tp(b/X) has an all-dominated realization: there is Y ≥ X all-dominated over X + b realizing p", read with 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated". The existence clauses of `general_theorem_7_9_scheme` (and `_exists`) now take `p.ν = μ`; the embedding clause is unchanged.
- Threaded: `infra_79s_lift_isolate` (`p.ν ≤ l` → `p.ν = ν`), `infra_79s_lift` (new `p.ν = ν`), `infra_79s_lift_free` (new `qA.ν = ν`, which is what `infra_610s_exist` needs), `infra_79s_identify` (`p.ν ≤ l` → `p.ν = ν`). `infra_79s_galois_trans` keeps its general hypotheses `p.ν ≤ l`, `r2.ν ≤ l` (a composition lemma; it is applied with `p.ν = ν ≤ l`).
- Users: `GeneralTheorem713Scheme` passes `rfl` (`TupleList.whole` is hosted at the list's level). `infra_82_finite_realization` takes `p.ν = μ`; `infra_82_exists_eligible` gets it from a new field `StationaryPrescription.assign_level` (aec.tex 3556 "A stationary finite prescription for C assigns to every object X a type p_X of a finite tuple", read with 2802 as a type computed at X's level; interpretation). The only constructor, `zeroPrescription` (Section 9), inherits it.
- `infra_79s_lift_free` DONE modulo `infra_610s_exist` (aec.tex 3010 "lift the type to a level-λ base by a presentation arrow"; 2920 "Lift q_{A'} freely to B"): the tied free lift qB of qA along f (Theorem 6.10, 2710), realized in its level-l host (Y := host, g := incl); "extending p" (bounded diagrams over A agree) plus `infra_79s_id_testing` (2802 "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section") gives SameGaloisType qA (lift ↾ A). Interpretation only (qA.ν = ν), no repair.

### `infra_75s_es_step` proved (Dec 8) — not an interpretation, not a repair
- aec.tex 2900: "Suppose the image of c_n has already been chosen with the correct full type over X.
  Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram
  over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative
  isolation makes its full type over X correct."
- Proof: isolating fragment Z from Definition 7.4 (`AllDominated`); the old match restricted to the
  matched entries (bounded even when the old index is not) gives equal diagrams over Z
  (`infra_79s_diagramEq_of_sameGalois`); `infra_75s_sat_pull` (Definition 5.2(3) saturation pulled
  back into N by the one-level diagram criterion, as in `infra_610s_move_mixed`) extends the match
  to c'; equal entries stay equal (one-level diagram criterion), so the extension agrees with the
  old image; Definition 7.1 isolation gives the full type. Helpers `infra_75s_occ_inj`,
  `infra_75s_dEq_sub` (sublists), `infra_75s_sat_pull`, all proved.
- Board: added the missing edges `infra_75s_es_step`, `infra_75s_es_lists` → `infra_75s_embed_same`
  (its proof cites both).
- File move only (no proof or statement change): `General615.lean` (any-scheme Prop 6.3, Lemmas 6.4/6.5, Theorem 6.6 necessity/sufficiency/amalgamation, Prop 6.15 machinery) moved from AEC/Section7 to AEC/Section6 (Lars t319u). Importer `GeneralPresentationF` and AEC.lean updated; board paths updated. `GeneralPackage.lean` (Section 7) still mixes general Prop 6.15 / Cor 6.16 / Lemma 6.17 with 7.x results; not split (would move statements between modules).

### `infra_75s_es_lists` proved (Dec 8) — not a repair; levels refined (closed levels)
- aec.tex 2900: "Choose increasing bounded lists c_n, n < ω, exhausting Y; include ... exhaustions of
  every vertex by smaller strong submodels. ... Taking the union gives a map on all of Y fixing X:
  whenever an entry of X occurs in a list, its equality with the corresponding parameter is part of
  its full type. The strong-submodel exhaustions and the map criterion in the working package show
  that this map is an arrow."
- Levels: countable cofinality (`EligibleSubclass.countableCofinality`) above `(ls K)⁺`, a tail of
  the given eligible subclass ("sufficiently closed eligible level", 2888); finitely many vertices,
  each of size µ (`W.vertex_card`).
- Lists: the stages of a countable strong tower at each vertex (`exists_strong_tower`); each stage
  matched by a structural isomorphism Y ≃ N (one-level diagram criterion, Definition 5.2(3)); the
  stage maps cohere and glue at each vertex (`exists_strong_of_nat_exhaustion`), commute with the
  edges, and the union is permitted by Definition 5.2(4) (`SatisfiesExhaustion`). Fixing X and
  b ↦ b' follow from the Galois identifications (equality is part of the full type).
- `infra_75s_embed_same` (Prop 7.5(1) at one level) is now sorry-free.

### `infra_78s_pair` pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair
- Paper: Prop 7.8 proof, aec.tex 2938-3001 (quoted in each stub header).
- New definitions (`AEC/Section7/infra_78s_matrix.lean`, no proof obligations): `General.Matrix78`
  (continuous pairs `X_i ≤ Y_i`, `i < ρ⁺`, at level κ; arrows `X → X_i`; the fixed mark `b`;
  bookkeeping sets `R_i ⊆ X_i`, `S_i ⊆ Y_i`, increasing, continuous, `≤ ρ`, `R_i ⊆ S_i`,
  `I_p ⊆ R_i`, `b ⊆ S_i`; invariant (5)), `Req1` / `Req2` (the two closure requirements, 2963-2965,
  verbatim), `Dich` (successor dichotomy, 2973: "if some list d of length at most λ from S_i makes
  tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3 ... The new base is the extension
  just chosen"), `Isolated` (2985 "a stage i at which all the required lists are isolated").
- Stubs: `infra_78s_anchors` (2938 I_p), `infra_78s_engine` (levels ρ = ρ^λ, ρ⁺ < κ, seed,
  recursion), `infra_78s_stage` (stationary set / Fodor / local character), `infra_78s_shrink`
  (A ≤ U, freeness, Lemma 7.6 isolation), `infra_78s_return` (A ≃ X). `infra_78s_pair` is proved
  from them.
- Interpretation 1: (5) "tp(b/X_i) = tp(b/X_0)^fr_{X_i}" is carried over the original X along
  `X → X_0 → X_i` (as the single-model `infra_78_stage_transport` does), together with
  `mark_type` ("a realization b of the free lift of p", 2944).
- Interpretation 2: in `infra_78s_pair` the class T' from which κ is drawn is now an eligible
  subclass of T5 (was: merely unbounded; an arbitrary unbounded class need not meet the closure
  levels Lemma 6.9 / Prop 7.3 need at κ). Quote, 2802: "every larger auxiliary sufficiently closed
  level below is chosen in its unbounded refined subclass". The only caller,
  `general_proposition_7_8_scheme`, already had that eligible subclass (`infra_79s_mixed_76`).
- Lists in `Req2`, `Dich`, `Isolated` have length ≤ λ (= μ), as in the paper (not ≤ θ as in the
  single-model `infra_78_candS θ`).
- `infra_610s_tied_at` (Theorem 6.10 for any scheme, the majority placement) pre-decomposed along eventual.pdf p. 45 ("Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the majority answers on every query of size at most τ. For each single query these are realized by some v_i ∈ A ⊆ B, since fewer than κ indices are exceptional. Thus they have local placements. Lemma 6.4 gives a placement realizing all of them in an order enlargement of B") and assembled: the size is the power-closed bound τ = 2^(lam + ℵ₀ + b + σ) below ν ("For a larger desired bounded query size τ′, repeat with a power closed bound at least c(σ, τ′)"), with a Lemma 6.9 sequence at exactly that size; stub `infra_610s_ta_place` (Lemma 6.4 = `General.general_64_wellOrdered` at χ = τ) with stubs `infra_610s_ta_move` ("saturation moves it into A over the entire sequence"), `infra_610s_ta_good` ("fewer than κ indices are exceptional"), `infra_610s_ta_answer` ("this definition is independent of the chosen Z0"), `infra_610s_ta_chart` ("In a well-ordered chart of B"). Theorem 6.6 uniqueness is not needed by this node's statement (it is `infra_610s_unique`). Not an interpretation, not a repair.

### Prop 7.8 (scheme) types at X's level (Dec 8) — interpretation, NOT a repair
- `general_proposition_7_8_scheme`, `infra_78s_pair`, `infra_78s_anchors` now assume `p.ν = μ`.
  Paper, Section 7 preamble (aec.tex 2802): "All objects and extensions in a displayed type are at
  one eligible level, unless a change of level is stated." Prop 7.8 (2931): "let X be an object
  there, and let p = tp(b/X) be a finite-tuple type". Needed by Lemma 6.9 for any scheme
  (`infra_69s_exists_seq`, which takes `p.ν = ν`) for the anchors I_p. The only caller,
  `infra_79s_lift_isolate`, applies 7.8 to a same-level `asTuple` (`rfl`).

### `infra_82_mixed_preserve_lift_list` assembled; Section 7 stub `infra_72s_tied_of_isolated_mixed` (Dec 8) — REPAIR OF STUB DECOMPOSITION, not of the English proof
- Paper (aec.tex 3329): "Their joint types with the marks lift freely by the mixed-level form of
  Lemma 7.2." Lemma 7.2 (2823-2830): "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an
  actual coupling over B satisfies tp(u/B) = tp(u/A)_{B^fr}. Then tp(u, c/B) = q_{B^fr}. ... The
  second assertion also holds when A is at a smaller eligible level than B, provided (u, c) and the
  required uniform bounds are below the level of A."
- Any-scheme mixed Lemma 7.2 did not exist (only the same-level `infra_72_tied_of_isolated_scheme`
  and the single-model `infra_72_tied_of_isolated_mixed`). New Section 7 stub
  `infra_72s_tied_of_isolated_mixed`, same shape as the scheme version with `ν ≤ μ`, both levels in
  the refinement, `#q.idx < ν`. **Waits on the Section 7 port.**
- `lift_list` assembly: u = the mark `b`, c = `t`; isolation relative to `b` is `M.dominated`
  (Definition 7.4, "all-domination quantifies over every tuple of length strictly below the level");
  the extension clause is `infra_82_joint_ext`; the marginal is `infra_82_mark_tied_general`; the
  result is reindexed from `N.b ∘ markMap` to `N.b` by `infra_79s_tiedFreeMixed_right_congr`.
- Stub-shape repair: `infra_82_mixed_preserve_{lift_list,lift_rest,lift}` had the threshold shape
  (`∃ θ`, levels in the given `R` above `θ`), which cannot absorb Lemma 7.2's closure refinement
  (2816 "The following hold at sufficiently closed eligible levels"). They now return
  `∃ T, EligibleSubclass R T` (as the same-level `infra_82_orbit_same_level_joint_pos`), and
  `infra_82_mixed_preserve_above` refines `R` by `lift` before `match`, `compute` and `test`.
  Lemma 8.2's statement is unchanged.
- `infra_610s_ta_move` proved: infra_610s_move_mixed on the concatenated sequence, restricted to each row (as in infra_610s_unique). Not an interpretation, not a repair. Board: the Lemma 6.4 edge into infra_610s_ta_place now comes from general_lemma_6_4 (the scheme form used), not the single-model lemma_6_4.
### `infra_713s_cont_finite` pre-decomposed, restated and assembled (Dec 8) — interpretation, NOT a repair
- aec.tex 3077: "For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of
  the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union
  by local character and transitivity."
- **Interpretation (statement).** The old statement asked for the conclusion at every chain level
  `µ' ∈ Cl.tail`. `Cl.tail` is the closure tail of the K-level data `Cl.P`; it carries no closure for the
  scheme `W` itself, so Proposition 6.13 for `W` is not available there. Paper: Definition 7.7 (2928)
  holds "at every sufficiently closed eligible level to which p is freely lifted", and for finite tuples
  (2938) "This is a direct application of Proposition 6.13". So the chain level is read as sufficiently
  closed for Proposition 6.13 as well: `infra_713s_cont_finite` now also assumes `µ' ∈ T` (its own output
  class). Definition 7.7's tail is existential (`SatisfiesContinuityTied`: `∃ T ⊆ Cl.tail`), and
  `infra_713s_continuity` now chooses it as `testingClosed Cl (fun _ => 0) ∩ T1` (closure-tail levels above
  `ℵ₀`, countably sup-closed by `testingClosed_countablySupClosed`, intersected with the cont_finite
  class; Convention 5.3, 2130 "The intersection with the bound-closure class is still closed under strictly
  increasing countable suprema"). `infra_713s_cont_whole` is unchanged (its levels contain the new tail).
- **Assembly** (port of `infra_713_finite_continuity_level`): for a finite injective selection `ix`, the
  stage hypotheses project to the selection (`infra_713s_cf_project`); Proposition 6.13 local character
  (`infra_613s_local`) gives a stage `X_i` from which the selection is free over the union (`|ix| < ℵ₀ ≤
  cf δ`); transitivity (`infra_613s_trans`) gives freeness from `X_0`.
- **Stubs:** `infra_613s_local` (2746 "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i"; free = tied freeness as in the single-model `proposition_6_13`; bounded `|v| < µ`),
  `infra_613s_trans` (2938 "transitivity gives freeness from X_0"; no level hypothesis), both in
  AEC/Section6 (Proposition 6.13); `infra_713s_cf_project` (3075 "The finite projections of a free lift are
  the free lifts of the finite projections"), in AEC/Section7 (stated in the proof of Theorem 7.13).

### Prop 7.8 (scheme): "I_p determines p" made explicit; V ≤ Y_i is an arrow (Dec 8) — interpretation, NOT a repair
- `General.Determines78 seq` (infra_78s_matrix.lean): test size below the level, long list, and
  diagrams over queries of size ≤ the test size determine the type over X. Paper 2938: "Fix a
  bounded approximation list I_p in X which determines p at a sufficient testing arity." The earlier
  form (test size ≥ `Cl.P.g θ + ls K`) used the single-model testing bound, which is not the
  scheme's testing bound; the scheme's is Theorem 6.6's `g(|v| + ℵ₀)` (`infra_72_differing_test`).
  `infra_78s_anchors` re-proved for the new form (Lemma 6.9 for any scheme at that test size,
  then Theorem 6.6, as in `infra_610s_unique`); axiom-clean.
- `infra_78s_shrink` / `infra_78s_return`: the top inclusion `fu : U → Y_i` is a permitted arrow.
  Paper 2963 (closure requirement 1): "contained in a pair A ≤ V of level-λ subobjects of
  X_i ≤ Y_i" — subobjects are arrows (`Req1` already returns permitted `fv`).
- `infra_78s_return` also takes `p.ν = μ` (2802, as for the other 7.8 nodes).

### `infra_713s_cf_project` proved (Dec 8) — port, not a repair
- aec.tex 3075: "The finite projections of a free lift are the free lifts of the finite projections, by
  Proposition 6.12."; 3077 "Its actual free evaluations at the proper stages".
- Port of `infra_713_tiedFree_reindex` to an arbitrary working scheme at one level: a tied free lift `r` of
  the selection (`infra_610s_exist`, Theorem 6.10); a differing bounded test would separate `r` from the
  selection of `qB` (`infra_72_differing_test`, Theorem 6.6); a long approximation sequence of the whole
  type (`infra_69s_exists_seq`, Lemma 6.9) with a saturation move (`infra_610s_ta_move`) restricts along the
  selection (`infra_713s_seqProject`, `ApproximationSequence.subtuple_uniform`), and both lifts answer the
  test as `p` does; so `r` and the selection have one Galois type and the answers transfer
  (`infra_79s_diagramEq_of_sameGalois`). Levels: testing tail ∩ Lemma 6.9 levels ∩ Theorem 6.10 levels.
  Provisional on the board until `infra_610s_tied_at` (Theorem 6.10 existence) is done.

### `infra_79s_m76_fragment` assembled from Prop 7.3 for a scheme (Dec 8) — interpretation, NOT a repair
- Paper, Lemma 7.6 proof (aec.tex 2914): "By Proposition 7.3, choose a large-base isolating fragment
  W ⊆ B with |W| ≤ h(|u, c| + ℵ_0) < ν." New stub `infra_73s_uniform_fragment`: at sufficiently
  closed levels a relatively isolated q has an isolating fragment of size ≤ h(|q| + ℵ₀), h fixed by
  the scheme (Prop 7.3, 2852: alternative 2 contradicts isolation, so alternative 1 holds). The
  existing `general_proposition_7_3` is the weak dichotomy (untied marginal, extension along the
  tuple's own host) and does not give the uniform fragment; the scheme port of the paper's 7.3
  (single-model `infra_73_uniform_of_block`, block restriction) is what remains.
- `infra_79s_m76_fragment` is proved from it, with ν strictly closed under h (2804 "A source level
  is required to be strictly closed under those bound functions"; `testingClosed`).

### Lemma 7.2 mixed-level form for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_72s_tied_of_isolated_mixed` (aec.tex 2830 "The second assertion also holds when A is at a smaller
eligible level than B, provided (u, c) and the required uniform bounds are below the level of A"). The
statement is unchanged. Proof route, from 2850: "In the mixed-level case, perform these comparisons at the
uniform test bound below the source level. Mixed realization supplies the required sections, and the same
argument applies to those diagrams." Interpretation: "the required sections" are read as a level-ν section
`B₀` of `B` containing `f(A)` and the query, and a level-ν section `C` of the host of `qB` containing `B₀`
and the tuple, both by `infra_79s_tuple_section` (downward Löwenheim–Skolem clause of the working package);
this is the scheme form of the single-model route (`infra_72_level_hull`, `infra_78_same_level_realization`,
`infra_72_tied_of_isolated_mixed`). "the same argument applies" is the proved same-level
`infra_72_tied_of_isolated_scheme` at ν over `A → B₀`; its eligible subclass is used unchanged. Stubs: 
`infra_72s_mixed_ext` (the extension hypothesis in the sections), `infra_72s_mixed_marg` (the marginal
hypothesis tp(u/B) = tp(u/A)_{B^fr} in the sections), `infra_72s_mixed_move` (a query of `B` read in `B₀`),
`infra_72s_mixed_answer` (answer carried back along `C → host(qB)`). No hypothesis added.
- `infra_72s_mixed_ext` proved (Dec 8), not a repair: the witnesses of `hExt` with the second arrow
  precomposed by `C → host(qB)`; the square `B₀ → C → host(qB) = B₀ → B → host(qB)` and `f = f₀ ≫ j`.
- `infra_72s_mixed_marg` proved (Dec 8), not a repair: a move along `f₀` pushed along `j` is a mixed move
  along `f` (diagram preservation along `j`); `hMarg` answers it; diagram preservation along
  `C → host(qB)` identifies the section answer.
- `infra_72s_mixed_move` proved (Dec 8), not a repair: diagram preservation along `B₀ → B`, as in the
  single-model step `hmv0`.
- `infra_72s_mixed_answer` proved (Dec 8), not a repair: diagram preservation along `C → host(qB)`. With
  this `infra_72s_tied_of_isolated_mixed` (Lemma 7.2 mixed-level form, any working scheme) is sorry-free.
- `infra_713s_lift_proj` pre-decomposed and assembled (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH
  PROOF, not a REPAIR OF STUB DECOMPOSITION). 3075 "The finite projections of a free lift are the free lifts of the
  finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types."
  Port of the single-model `infra_713_lift_pi_permitted` / `infra_713_pi_core`: the projections of `q` are tied free
  lifts (`infra_713s_cf_project`, proved); the product given by product independence is read on a level-µ copy
  (new stub `infra_713s_finite_to_level`, port of `infra_712_finiteProduct_toLevel`; copies by mixed downward
  closure, Def 5.2(2), with the Galois identifications pulled back along the copy's host arrow inside one amalgam,
  so no cross-level transitivity); base change of level finite products (new stub `infra_713s_finite_base_change`,
  Prop 6.12 2733 "(p ⊗ q)^B = p_B ⊗ q^B", port of `infra_713_finite_base_change`) makes the projection of `q` the
  product. Assembly helpers proved here: `infra_713s_pi_core`, `infra_713s_tiedFree_base_sameGalois`,
  `infra_713s_level_copy`, `infra_713s_sameGalois_pull`, `infra_713s_productTied_pull_left/_joint`.
- `infra_713s_finite_to_level` proved (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR
  OF STUB DECOMPOSITION). Port of `infra_712_finiteProduct_toLevel`: induction on the number of factors; each
  partial product is replaced by a level-µ copy (`infra_713s_level_copy`, mixed downward closure 5.2(2)), and the
  product relations pull back along the copy's host arrow (`infra_713s_productTied_pull_left/_joint`). Serves 3075
  "by Proposition 6.12": Proposition 6.12's finite clauses are stated for level products (2664 "Types of tuples of
  length less than ν over A obtained in a larger object are actual ν-types").
- `infra_713s_finite_base_change` proved (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH PROOF, not a
  REPAIR OF STUB DECOMPOSITION). Port of `infra_713_finite_base_change` / `infra_713_productTied_base_change`.
  2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B": the binary step (`infra_713s_product_base_change`) realizes the
  product of the lifted factors as `p_B` joined with a Theorem 6.10 lift of `q_B` over the host of `p_B`
  (`infra_610s_exist`), and `infra_612s_base_change` identifies it with the lift of `p ⊗ q`; induction on the
  number of factors with Theorem 6.10 lifts of the partial products.
- `infra_713s_lift_det` proved (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB
  DECOMPOSITION). 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion." Port of
  `infra_713_lift_det_permitted`: the coordinates of `q`, `q'` form lists over `B` indexed like `L`; the first is
  product-independent by `infra_713s_lift_proj`, the second by `infra_713s_pi_core` (its finite projections have
  the types of those of `q`, hence are tied free lifts, `infra_79s_tiedFreeMixed_right_congr`); Theorem 7.13(1a)
  at `B` (`infra_713s_unique`, "witnessed uniqueness") gives the whole type. The proof has no sorry of its own; it
  waits on `infra_713s_witness` / `infra_713s_witness_unique` through `infra_713s_unique` (board edge added).
  Stale todo/infra_713s_lift.lean removed (both pieces of `infra_713s_lift` are filled).

### Proposition 7.3 for every working scheme restated to the paper (Dec 8) — interpretation, NOT a repair

aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed working scheme, with
the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed eligible levels, precisely one of the
following alternatives holds for q = tp(u, c/A): 1. q is isolated relative to u by a fragment of size at most
h(σ); 2. there are an extension A ≤ B at the same level and an extension q_B of q such that q_B ≠ q_{B^fr},
q_B ↾ u = tp(u/A)_{B^fr}." The old `general_proposition_7_3` (GeneralPackage.lean) proved only a weak
dichotomy (second alternative with an untied `IsFreeLift` marginal and the extension to the tuple's own
host, `h = id` at levels depending on σ), which is weaker than the paper and does not give the uniform
fragment. It is deleted and `general_proposition_7_3` is restated in `AEC/Section7/general_proposition_7_3.lean`:
`Xor` of (1) an isolating fragment of size `≤ h(|q| + ℵ₀)` and (2) a same-level extension `qB` (host at the
level of `A`, aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level")
with `SameGaloisType q (qB ↾ f)`, tied-free `u`-marginal and not tied free. `h` and the eligible subclass
of the Convention 5.3 class `T5` do not depend on σ (2866 "These choices are uniform in σ"). Reading
"q_{B^fr}" as the tied free lift is the Section 7 interpretation already recorded. No Lean declaration used the
old statement (board edges only). Stubs: `infra_73s_exclusive` (2880 "Lemma 7.2 excludes the second
alternative when q is isolated, even if an initially given isolating fragment was larger") and
`infra_73s_alt2_exists` (the block restriction, 2868-2878; single-model `infra_73_block_restriction`,
`infra_73_alt2_tied`). `infra_73s_uniform_fragment` (2864 "In particular, every relatively isolated type has
an isolating fragment bounded by h(σ)") is assembled from the two.
- `infra_73s_exclusive` proved (Dec 8), not a repair: the same-level `infra_72_tied_of_isolated_scheme`
  (Lemma 7.2(2)) applied to the second alternative contradicts its failure of tied freeness.
- `infra_713s_cont_whole` pre-decomposed and assembled (Dec 8). aec.tex 3077 "These finite data are precisely the
  finite data of the free lift of the original whole marginal. By the first assertion they determine its whole type
  at the union."; 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion, including its
  mixed-level interpretation." Proof: the restriction p₀ of the mark to C₀ is a tied free lift of L from µ to µ', so
  (new stub `infra_713s_lift_proj_mixed`, from new stubs `infra_713s_cf_project_mixed` and
  `infra_713s_finite_base_change_mixed`, mixed-level forms of the proved one-level pieces — label: interpretation)
  the list L₀ of its coordinates over C₀ is PI at µ'; a tied free lift q of p₀ along C₀ → ⋃ (Thm 6.10) has finite
  projections equal to those of the mark (cf_project + uniqueness of tied free lifts), so by the first assertion
  (`infra_713s_lift_det` at µ') q and the mark have the same type, and the mark is the tied free lift.
  REPAIR OF STUB DECOMPOSITION: the stub quantified over every µ' of the closure tail, but the first assertion and
  Thm 6.10 hold on eligible subclasses, so `µ' ∈ T` is added (as already in `infra_713s_cont_finite`); Definition 7.7
  only asks for a tail ("every larger auxiliary sufficiently closed level below is chosen in its unbounded refined
  subclass", 2802), and `infra_713s_continuity` now takes its tail inside T1 ∩ T2.
- `infra_713s_cf_project_mixed` proved (Dec 8) — label: interpretation. 3075 "The finite projections of a free lift
  are the free lifts of the finite projections ... including its mixed-level interpretation." Same proof as the
  one-level `infra_713s_cf_project`: Theorem 6.10 lift of the selection (`infra_610s_exist`, ν ≤ µ); a differing
  bounded test at the receiving level µ (`infra_72_differing_test`) has size `g(max #ι ℵ₀) < ν` (ν testing-closed),
  so a long approximation sequence of the whole type at ν and a cross-level move (`infra_610s_ta_move`, ν ≤ µ)
  give the contradiction.

### Proposition 7.5(3) product step for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_75s_pf_product` (aec.tex 2904 "use symmetry and the definition of product to choose a model W ≥ X
containing x over which b is free from X. Type-identifying amalgamation brings W and the actual coupling
into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2 says that (b, c)/W
is free from X. Hence x and (b, c) have product over X."). Statement unchanged. Port of the single-model
`infra_75_product_extend`: the tied free lift `y_b` of the marks into the host of `x` is Theorem 6.10
(`general_theorem_6_10_scheme`), the identification of `x ⊗ b` with `(x, y_b)` is Proposition 6.12
independence (`infra_612s_indep`, proved), the common extension is `infra_75s_type_amalgam` (stub; the Galois
witness compressed to the level of `X` by the mixed downward clause, as in `exists_level_copy`), the pushed
marginal is tied free (`infra_75s_target_push`, `infra_75s_base_congr`, stubs), and Lemma 7.2 is the
same-level `infra_72_tied_of_isolated_scheme`, with relative isolation of `tp(b, c/X)` from all-domination
(Definition 7.4). Interpretation of the proof route (the "model W" is the host of `x` with `y_b`), as in the
single-model proof. No hypothesis added.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_lift_proj_mixed` proved (Dec 8) — label: interpretation. 3075 "The finite projections of a free lift
  are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the
  lifted marginal types. ... including its mixed-level interpretation." Mixed form of `infra_713s_lift_proj`: the
  projections are tied free lifts (`infra_713s_cf_project_mixed`); helper `infra_713s_pi_core_mixed` reads the PI
  product on a level copy at the base level µ (`infra_713s_finite_to_level`) and base-changes it to µ'
  (`infra_713s_finite_base_change_mixed`); helper `infra_713s_tiedFree_base_sameGalois_mixed`.
  `infra_713s_cont_whole` now waits only on `infra_713s_lift_det` → `infra_713s_unique` (Lemma 7.12 witnesses).
- `infra_713s_witness` (Lemma 7.12(1), any scheme): board edges added following the citation, no code change.
  aec.tex 3054 "At stage i, finite domination makes the actual b_i free over M_i from A ... Theorem 7.9 supplies an
  all-dominated realization over M_i + b_i. Primeness embeds it into a compatible actual ambient over this tuple" —
  edges `general_theorem_7_9_scheme` → witness and `lemma_7_11` (finite domination) → witness. The any-scheme
  Theorem 7.9 (`infra_79s_*`) is open, so the witness is blocked on it.

### Proposition 7.5(3) free evaluation for every working scheme filled (Dec 8) — interpretation, NOT a repair

`infra_75s_pf_project` (aec.tex 2904 "Symmetry and projection give the free evaluation of x on every bounded
test c from Y."). Statement unchanged. Port of the single-model `infra_75_eval_one`: symmetry of the
level-joint product (Proposition 6.12, `infra_612s_symm`) of `x ↾ X` with the marks `(b, c)`, against the
product built from a tied free lift `y` of `x ↾ X` into the host of `x` (Theorem 6.10), makes `x` the free
side; "projection" is read as restriction of the aligned diagram to the coordinates of `c` (reindexing), as in
the single-model proof; `y` and the given tied free lift `qB` then answer the test alike on one sequence-move
(`infra_69s_exists_seq`, `infra_610s_ta_move`). Interpretation of "projection". No hypothesis added.

### Lemma 7.6 mixed, marginal step for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_79s_m76_marginal` (aec.tex 2920 "Lift q_{A'} freely to B. The marginal on u then agrees with the
marginal of q_B."). Statement unchanged. The paper gives no separate argument for this sentence; the proof is
the single-model one (`infra_78_tied_descent_mixed`, marginal block), read off the same paragraph: if the
`u`-marginals differed, Theorem 6.6 at `l` (`infra_72_differing_test`) gives a separating query `Y` from `B`
of size below `ν` (the uniform test bound, aec.tex 2850); "the majority evaluation of tp(w/A) against the
candidate tuple" (aec.tex 2920) is the new stub `infra_79s_m76_majority` (scheme form of
`infra_78_tied_majority_mixed`; `tp(Y/A)` is the tuple `Y` over `B` hosted at `B`, restricted along `f`, and
its approximation sequence inside `A` is `infra_79s_id_seq`, "computed by taking a level-ν section containing
A and w", aec.tex 2916); "Choose one index outside the two exception sets" is `infra_76_two_good`; the equal
marginals downstairs then give equal answers. Interpretation of the route. No hypothesis added.

### Lemma 7.6 mixed, approximation step for every working scheme (Dec 8) — REPAIR OF STUB DECOMPOSITION

`infra_79s_m76_approx` (aec.tex 2916-2922). The stub chose the fragment `Z ⊆ A` before any bound on the
length of the tuples `q_A` (only `#qA.idx < ν`). The paper chooses the approximation list for the given
`(u, c)`: aec.tex 2916 "Enlarge its testing bound to include the arities of w and (u, c) and choose τ larger
than the two exception bounds that will occur below." The statement now reads `∀ σ < ν, ∃ Z, … #qA.idx ≤ σ
→ …`; the only user, `infra_79s_mixed_76`, has `q_A` in hand and takes `σ = |q_A|` (its own statement is
unchanged). No hypothesis added to any paper statement. Proof: `Z` is the concatenation of an approximation
sequence of `tp(w/A)` inside `A` (`infra_79s_id_seq`, "a level-ν section containing A and w") at query size
`(σ + |w| + ℵ₀)⁺`; sequences of `q_A`, `q_A'` cut to that length (`infra_69s_exists_seq` and the new stub
`infra_79s_seq_shrink`) make both majority exception sets (`infra_79s_m76_majority`) smaller than the
`w`-sequence; "Choose one index outside the two exception sets. The candidates agree on w_i, because w_i lies
in Z, so their free lifts agree on w" (aec.tex 2920) is `infra_76_two_good` and the agreement over `Z`.

### Proposition 7.8 for every working scheme: `infra_78s_stage` pre-decomposed (Dec 8)

`infra_78s_stage` (aec.tex 2977-2985 "Fix a stage i at which all the required lists are isolated") is now
assembled, sorry-free, from six stubs: `infra_78s_st_fodor` (2977-2981 "Fodor's pressing-down argument
[Fod56] makes j(i) constant on a stationary subset ... Partitioning the stationary subset into these ρ
possibilities retains a stationary piece"), `infra_78s_st_free` (2983 "In the final union ... Local character
makes its type free from some X_j. Its restrictions at every later successor are then free from their
preceding base"), its pieces `infra_78s_st_union` (the final union), `infra_78s_tied_restrict` and
`infra_78s_tied_base_mono` (ports of `infra_78_tiedFree_restrict` / `infra_78_tiedFree_base_mono`), and
`infra_78s_tied_reindex`.
- REPAIR OF STUB DECOMPOSITION: `General.Matrix78.Dich` (infra_78s_matrix.lean) asked for a nonfree
  extension at the successor for *every* nonisolated list simultaneously. aec.tex 2973: "if some list d of
  length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a
  same-level extension of X_i in which this joint type has a nonfree extension". Restated: if some list is
  nonisolated, the successor has a nonfree extension for one chosen nonisolated list. Only `infra_78s_engine`
  (stub) produces it and only `infra_78s_stage` consumes it.
- interpretation (not a repair): "at most ρ^λ = ρ possible lists" (2981) counts lists up to reindexing by
  their length (a cardinal ≤ λ); `infra_78s_tied_reindex` makes the nonfree property invariant under it.
- `infra_713s_witness_unique` (Lemma 7.12(2) for any scheme) pre-decomposed and assembled. Interpretation of the proof route, not a repair; statement unchanged. aec.tex 3046 "Two lists supplied with witnessing chains have a unique whole amalgamation type over A, determined by the successive marginal types over A"; 3058 "The final common ambient identifies every mark." Assembly (port of `lemma_7_12_of_marks` / `infra_712u_marks_of_common`): the common object of stub `infra_713s_wu_common` identifies the two chains' marks; each chain's ambient `top` identifies its marks with its list; the three identifications compose at the level µ by Theorem 6.6 amalgamation (`infra_79s_amalgam_subclass`, `infra_79s_trans_at`; aec.tex 2643 "At sufficiently closed levels, C has amalgamation"). Stubs along 3056–3058: `infra_713s_wu_common` (3056 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed"), `infra_713s_wu_succ` (3058 "At a successor, take the free lift over N_i of the next common marginal type over A ... Amalgamate ... Then amalgamate M_{i+1}^1 in the same way"; port of `infra_712u_succ`), `infra_713s_wu_limit` (3058 "At limits, coherent unions give the required arrows"; port of `infra_712u_packed_limit`, with the chain-union bound of aec.tex 2101 "whose union has total cardinality µ" taken as the stub hypothesis `#(Set.Iio k) ≤ µ`; longer chains are handled inside `infra_713s_wu_common` as in `infra_712u_common_long`). Theorem 7.9 is not used.
- `infra_78s_tied_restrict` proved (Dec 8): general-scheme port of `infra_78_tiedFree_restrict` (aec.tex 2983 "Its
  restrictions at every later successor are then free from their preceding base"). Statement unchanged. Not a repair.
### Theorem 7.9, continuity of the lifted mark for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_79s_lift_continuity` (aec.tex 2928 "A bounded marginal type p satisfies the continuity condition used
here if the following holds at every sufficiently closed eligible level to which p is freely lifted."; "The type
at X_0 is required to be the appropriate free lift of p"). Statement unchanged. Port of the single-model
`infra_78_def77_transfer_lift`: on the tail of `p`, a chain mark whose stage-0 restriction is the free lift of
the lifted type along `B → X₀` is the free lift of `p` along `X → B → X₀` by transitivity (aec.tex 2938
"transitivity gives freeness from X_0"), new stub `infra_79s_tied_trans` (scheme form of
`infra_78_tiedFreeMixed_trans_gen2`). No hypothesis added.
- `infra_713s_wu_succ` proved (Lemma 7.12(2) for any scheme, successor of the common objects): port of `infra_712u_succ`. aec.tex 3058 "take the free lift over N_i of the next common marginal type over A, with realization c" (Theorem 6.10 existence, `infra_610s_exist`); "Its restriction to either image of M_i^r is the prescribed type of b, by transitivity" (restriction of tied freeness, new helper `infra_713s_wu_tiedFree_restrict`, port of `infra_712u_tiedFree_restrict`, then Theorem 6.10 uniqueness `infra_610s_unique`; for the second chain the base tuple is changed within its Galois type by `infra_713s_tiedFree_base_sameGalois`); "Amalgamate the next stage ... identifying b_i^0 with c. Then amalgamate M_{i+1}^1 in the same way" (`infra_75s_type_amalgam` twice); "Retain the old common object throughout" (Theorem 6.6 amalgamation of the two over the host of c, `infra_79s_amalgam_subclass`). Not a repair.
- `infra_78s_tied_base_mono` proved (Dec 8): general-scheme port of `infra_78_tiedFree_base_mono` (aec.tex 2983 "Its restrictions at every later successor are then free from their preceding base"): the image of a Lemma 6.9 sequence for `q ↾ X` is an approximation sequence for `q ↾ A`; a common move compares both majorities. Lemma 6.9 at the level is the hypothesis `Hseq` (supplied by `infra_69s_exists_seq` at κ). Not a repair.
- `infra_78s_tied_reindex` proved (Dec 8): aec.tex 2981 ("at most ρ^λ = ρ possible lists"): left congruence (equal joints) and right congruence along the identity Galois identification (`infra_79s_tiedFreeMixed_left_congr` / `_right_congr`). Not a repair.
- `infra_78s_st_union` proved (Dec 8): aec.tex 2973-2983 ("At limits use the working scheme's unions ... All these unions have size κ, since ρ^+ < κ. ... In the final union"): Lemma 5.4 unions (`General.general_54_directed_union`) of both ρ⁺-chains (cover bound ρ⁺·κ = κ), and `X_∞ → Y_∞` from the union property of `X_∞`. Not a repair.
- `infra_78s_st_fodor` proved (Dec 8): aec.tex 2977-2981 ("Because S_i is continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}. Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ... There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. Partitioning the stationary subset into these ρ possibilities retains a stationary piece"): continuity of S_i with the cofinality bound, `infra_78_stationary_high_cof` and `infra_78_stationary_fixed_list`; the count is 2^λ·ρ^λ = ρ. Interpretation (stub restated before filling): the fixed list is indexed by a subset of λ (lists counted up to reindexing; the index type stays in universe u). `infra_78s_stage` adjusted to it.
- `infra_78s_st_free` proved (Dec 8): aec.tex 2983 ("In the final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"): the final union as a `SameLevelChain`, Proposition 6.13 (`infra_613s_local`), base monotonicity, restriction, and the reading of the type over `X_k` in `Y_k` (`infra_78s_tied_host_pull`). Not a repair.

### Proposition 7.3 for every working scheme: `infra_73s_alt2_exists` pre-decomposed (Dec 8)

Route. No any-scheme form of the block presentation existed (the single-model `BlockRestriction.lean` /
`AltTwoTied.lean` run on `SingleModelData` order presentations `P.E`, `Placement.Lifts` and `P.D`). The
General API has everything the paper's construction needs: the well-ordered presentations of Definition
5.2(2) with naturality across moved positions (`TermPresentationData` / `General.NaturalPresentation`:
`pres`, `natural`, `arrow`), Lemma 6.4 (`General.general_64_wellOrdered`), bounded diagram homogeneity
(`W.diagram_iso`), the testing theorem (`infra_72_differing_test`), approximation lists (`infra_69s_exists_seq`)
and Theorem 6.10 (`infra_610s_exist`, `infra_610s_unique`). So the single-model files are ported onto it,
copying their structure; the order combinatorics of `BlockRestriction.lean` (`Infra73MeetsBlock`,
`infra_73_clean_block`, `infra_73_mv`, `infra_73_reservoir`) are order-generic and are reused as they are.

`infra_73s_alt2_exists` (aec.tex 2866-2878) is assembled, sorry-free, from:
- `infra_73s_block_restrict` (2866-2876: "Present A = F (I) on a well-order ... Let Z_0 be the set of all term
  values on J_0 ... Set A_* = F (J_0 ∪ J) ≤ A ... The restrictions of q^0 and q^1 to A_* are equal ... an
  isomorphism f: A_* ≃ A may be chosen to fix those bounded lists"); A_* ≤ A followed by f is one arrow
  g: A → A fixing the approximation list pointwise, as in the single-model `Infra73BlockRestriction`.
- `infra_73s_alt2_of_block` (2878: "Transport the inclusion A_* ≤ A along f ... This is the second
  alternative"), port of `infra_73_alt2_tied`, with its pieces `infra_73s_restrict_fixed` and
  `infra_73s_tied_of_fixed` (2876: "Their majority evaluations show that q^0 and p over A are free from A_*
  ... The transport assertion for free types then gives f q^0 ↾ A_* = q"), ports of `infra_73_restrict_fixed`
  and `infra_73_tied_of_fixed`.
- The competitor q^1 (2870: "Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0") is
  the failure of `IsIsolatingFragment` on Z_0, inline.
- interpretation (not a repair): "Choose an infinite χ large enough for the testing theorem at arity σ, for
  the approximation lists for q and its marginal p, and for the finitely many joint comparisons made below.
  These choices are uniform in σ" (2866) is a bound function `c` produced by `infra_73s_alt2_of_block` (the
  testing / Theorem 6.10 bound) and consumed by `infra_73s_block_restrict`, which for every such `c` gives one
  `h` and one eligible subclass serving every σ below the level, with an approximation list of length at
  least `c(σ)`.
- `infra_713s_wu_limit` proved (Lemma 7.12(2) for any scheme, limit of the common objects): aec.tex 3058 "At limits, coherent unions give the required arrows." The common objects `N_i` (`i < k`) have a chain union (Definition 5.2, aec.tex 2101 "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is an object at that level and the inclusions into it are arrows. If all members of the chain map by the inclusions into one object Z ... then the inclusion of the union into Z is an arrow"); both chain stages `M_k`, `M'_k` are continuous (Definition 7.10 "A witnessing chain is a continuous chain"), so the chain union of the earlier stages maps onto them, its inverse is an arrow by coherence (aec.tex 2101 "They are coherent"), and the universal arrow gives the factor (helpers `infra_713s_wu_factor_continuous`, port of `infra_712u_factor_continuous`; `infra_713s_wu_inverse_arrow`, a copy of the Section 8 helper `infra_82_inverse_arrow_general`; `infra_713s_wu_step_refl`). Not a repair.
- REPAIR OF STUB DECOMPOSITION: `infra_713s_wu_common` (Lemma 7.12(2) for any scheme, the common objects) is assembled from two stubs by the length of the chain, as in `infra_712u_common_of_parts`: `infra_713s_wu_short` (`|δ| ≤ µ`, aec.tex 3036 "In uses at level µ, the chain has total size µ, in particular |δ| ≤ µ"; the recursion of 3056–3058 with `infra_713s_wu_succ` and `infra_713s_wu_limit`) and `infra_713s_wu_long` (`|δ| > µ`; interpretation: the Lean `TupleList` allows empty entries, so a list of total size `< µ` can have more than `µ` entries, and then all but at most `µ` successor steps of each chain are onto and the common object is kept there, as in `infra_712u_common_long`). Statement of `infra_713s_wu_common` unchanged. Edges succ/limit → common moved to succ/limit → short/long. Line reference corrected: the 7.12(2) statement quote "Two lists supplied with witnessing chains have a unique whole amalgamation type over A" is aec.tex 3051 (not 3046).
- `infra_73s_restrict_fixed` proved (Dec 8): port of `infra_73_restrict_fixed`. If q and q ↾ g differed, the
  testing theorem (`infra_72_differing_test`) gives a query Y of size ≤ c(σ) ≤ τ separating them; since g
  fixes the list and preserves diagrams, q's answer on g(Y) is the majority value of the list on Y, hence equals
  q's answer on Y (`infra_72_majority_unique`). aec.tex 2876 "Their majority evaluations show that q^0 and p over
  A are free from A_*". Not a repair.
- `infra_73s_tied_of_fixed` proved (Dec 8): port of `infra_73_tied_of_fixed`, shorter than the single-model
  proof. Take the free lift q^T of Theorem 6.10 along g (`infra_610s_exist`). If q^T and q differed, the testing
  theorem gives a separating query Y of size ≤ c(σ) ≤ τ; because g fixes the list pointwise, Y is its own move
  along g, so tied freeness of q^T answers Y as q does, a contradiction. Hence q^T = q and q is tied free along g
  (`infra_79s_tiedFreeMixed_right_congr`). aec.tex 2876 "Their majority evaluations show that q^0 and p over A
  are free from A_*". Not a repair.

### Proposition 7.8 for every working scheme: `infra_78s_shrink` and `infra_78s_engine` pre-decomposed (Dec 8)

- `infra_78s_shrink` (aec.tex 2987-2999) is now assembled, sorry-free, from two stubs: `infra_78s_sh_build`
  (2987-2995 "Build a θ^+-chain of level-λ pairs A_α ≤ U_α inside X_i ≤ Y_i ... Their union A ≤ U is still
  level λ"; outputs the union, the anchors, b with `fu ∘ b = M.b i`, `range fu ⊆ S_i`, and for every small
  subtuple and every τ < λ a family of copies inside A computing the large-base type on tests of size ≤ τ
  with ≤ |Z| + ℵ₀ exceptions — the content of "Requirement 1 supplies μ copies of every small subtuple in a
  later A_α, with bounded exceptions") and `infra_78s_sh_majority` (2995-2997 "The majority characterization
  of free extension now says that tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}"). The same-type clause is the
  restriction of the type along A ≤ U inside X_i ≤ Y_i; the isolation clause is the choice of i (2999 "The
  large type is isolated by the choice of i"); the Lemma 7.6 transfer to A is downstream
  (`general_proposition_7_8_scheme`). Statement unchanged. Not a repair.
- `infra_78s_engine` (aec.tex 2938-2975) is now assembled, sorry-free, from three stubs:
  `infra_78s_en_levels` (2940-2942 "Choose a much larger eligible level κ and a cardinal ρ such that
  λ < ρ = ρ^λ, ρ^+ < κ ... first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ, and then choose an
  eligible κ above ρ^+"), `infra_78s_en_seed` (2942 "Extend X by a presentation arrow to a level-κ object
  X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p") and `infra_78s_en_build`
  (2948-2975, the ρ⁺ recursion). κ is taken in T' ∩ (the seed's class) ∩ (the recursion's class), an
  eligible subclass by `EligibleSubclass.inter` (2802 "every larger auxiliary sufficiently closed level
  below is chosen in its unbounded refined subclass"). Interpretation: the engine now takes `p.ν = λ`
  (p at X's level), already a hypothesis of `infra_78s_pair` (which now passes it) and of
  `general_proposition_7_8_scheme` (2802 "All objects and extensions in a displayed type are at one
  eligible level"); used for the free lift in the seed. Not a repair.
- REPAIR OF STUB DECOMPOSITION (bookkeeping): all `infra_78s_*` files are now root-imported in AEC.lean
  (earlier 78s commits relied on transitive imports through `infra_78s_pair`).
- `infra_78s_sh_majority` proved (Dec 8): aec.tex 2995-2997 ("move a large-base query into A over the selected copies and over canonical approximations for the small type. Choose an index outside the exception sets for the query and its moved copy. The actual answer therefore equals the small free evaluation. The testing theorem identifies the whole type"): Lemma 6.10's mixed move (`infra_610s_move_mixed`, via the helper `infra_78s_common_move_two` for two raw families at once), an index outside the two exception sets (`infra_78_exists_outside_two`), and transitivity (`infra_613s_trans`). Not a repair.
- `infra_78s_en_levels` proved (Dec 8): aec.tex 2942 ("first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ, and then choose an eligible κ above ρ^+"): ρ = 2^λ (Cantor, (2^λ)^λ = 2^(λ·λ) = 2^λ) and κ ≥ ρ⁺⁺ in the unbounded class. Not a repair.
- `infra_73s_alt2_of_block` proved (Dec 8): port of `infra_73_alt2_tied` with B := A, f := g, q_B := q^1.
  Restriction: `infra_73s_restrict_fixed` and Galois transitivity (`infra_79s_galois_trans`) with the
  hypothesis that the two restrictions agree (2878 "Its restriction is q because the two restrictions to A_*
  agree"). Marginal: `infra_73s_tied_of_fixed` for p = q ↾ u on the u-copies of the list (new
  `infra_73s_marginalSeq`, from Lemma 6.9 (S3) `subtuple_uniform`), moved to q^1 ↾ u by
  `infra_79s_tiedFreeMixed_right_congr` (2878 "Its marginal is the free lift of p"). Joint: Theorem 6.10
  uniqueness (`infra_610s_unique`) against `infra_73s_tied_of_fixed` for q (2878 "Its joint type is not free,
  since the unique free lift before transport was q^0, distinct from q^1"). Not a repair.
- REPAIR OF STUB DECOMPOSITION: `infra_73s_tied_of_fixed` now also exports that its bound `c` is monotone (it is
  the monotone testing bound, aec.tex 2606 "there is a monotone cardinal function g(σ)"), needed to apply it to
  the marginal p, whose arity is at most that of q. Only `infra_73s_alt2_of_block` uses it.
- `infra_73s_block_restrict` pre-decomposed and assembled (Dec 8) from `infra_73s_br_core` (2866-2874: the block
  copy i : A_* → A with a preimage of the approximation list, and equal restrictions of q^0, q^1 to A_*) and
  `infra_73s_br_fix` (2876 "an isomorphism f: A_* ≃ A may be chosen to fix those bounded lists, by bounded
  diagram homogeneity"); g = φ ≫ i, and the equal restrictions move along φ (`infra_79s_restrict_type`). Not a
  repair. `infra_73s_br_core` is the remaining combinatorial core (Lemma 6.4 placements over A ≅ F(Bk ×ₗ M),
  the clean block, the moved-query answer through `TermPresentationData.natural`, the testing theorem over A_*).
- `infra_73s_br_fix` proved (Dec 8): arrows preserve bounded diagrams (Definition 5.2(3)), so the list in A_*
  and its image in A have one diagram; `W.diagram_iso` gives a structural isomorphism A → A_* returning the
  image to the list. aec.tex 2876 "by bounded diagram homogeneity". Not a repair.
- REPAIR OF STUB DECOMPOSITION: `infra_713s_wu_short` (`|δ| ≤ µ`) and `infra_713s_wu_long` (`|δ| > µ`) are both restrictions of one recursion `infra_713s_wu_recursion` (any length of chain; port of `infra_712u_good2`, which subsumes `infra_712u_good`), aec.tex 3056-3060 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. At a successor, take the free lift over N_i of the next common marginal type over A, with realization c. ... Retain the old common object throughout. At limits, coherent unions give the required arrows. The final common ambient identifies every mark." Stubs: `infra_713s_wu_good` (the recursion is valid at every stage, by well-founded induction along `WithTop δ` with the `ChainEngine` objects) from the packed steps in `infra_713s_wu_packed`: `infra_713s_wu_base_R`, `infra_713s_wu_succ_R` (successor, from `infra_713s_wu_succ`), `infra_713s_wu_trivial_R` (interpretation of "Retain the old common object throughout": at an index with empty entry and onto steps on both chains the state is kept), `infra_713s_wu_stable_R` with `infra_713s_wu_stable_side` (a limit where the state is eventually constant keeps it), `infra_713s_wu_cof_R` with `infra_713s_wu_limit_finish` (other limits: the coherent union over the cofinal nontrivial stages), and the counts `infra_713s_wu_nonsurj_card`, `infra_713s_wu_nontriv_card` (a list of total size `< µ` has at most `µ` nontrivial indices). Interpretation: level-`µ` objects of an arbitrary scheme have their own carriers, so a packed arrow is a function on the disjoint union of all level-`µ` occurrences (`infra_713s_wuU`) agreeing on its source's occurrences with a permitted arrow; laws are stated on source occurrences only. Only `#(Σ i, L.indexAt i) < µ` is used, not finiteness of entries (aec.tex 3051 "This assertion also permits bounded, rather than finite, individual tuples"). Edges succ/limit → short/long moved to the nodes that cite them.
- REPAIR OF STUB DECOMPOSITION: `infra_713s_wu_limit` restated: the hypothesis `#(Set.Iio k) ≤ µ` is replaced by the existence of a cofinal set of at most `µ` earlier indices (the earlier form is the special case of the whole of `Set.Iio k`), so the coherent union also serves chains longer than the level; the "total cardinality µ" clause of the chain-union axiom (aec.tex 2101 "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is an object at that level") is met since the union is generated by the cofinal members. Proof updated; still sorry-free.

### Proposition 7.8 for every working scheme: `infra_78s_en_seed` pre-decomposed and assembled (Dec 8)

- `infra_78s_en_seed` (aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p") is now assembled, sorry-free, from
  `infra_78s_es_present` (the presentation arrow X → X_0: chart X ≅ G(λ), then the arrow of the
  initial-segment embedding λ ↪ κ, Definition 5.2(2) "including when the source and target levels differ"),
  Theorem 6.10 existence across levels (`infra_610s_exist`, 2710 "There is a specified actual type p_B over B,
  called its free lift, extending p") and `infra_78s_es_galois` (a tuple over X hosted at κ with the bounded
  diagrams of p has the type p: level-λ copy, the testing theorem at λ, then the Corollary 6.7 placement
  `infra_67s_amalgam_at_mu` to bring the witness up to κ). The level class is the intersection of the two
  subclasses. Interpretation (not a repair): "a realization b of the free lift of p" is read as the tied free
  lift (`General.IsTiedFreeMixed`) realized in Y_0 ≥ X_0, with tp(b/X) = p ("extending p"). Statement
  unchanged.
- `infra_78s_es_present` proved (Dec 8): aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0"; chart X ≅ G(λ) (empty diagram, Lemma 5.4) followed by the presentation arrow of the initial-segment embedding of the level orders λ ↪ κ (Definition 5.2(2) "including when the source and target levels differ"). Not a repair.
- `infra_78s_es_galois` proved (Dec 8): aec.tex 2942 "containing a realization b of the free lift of p" with 2710 "free lift, extending p". A level-λ copy of the κ-hosted tuple (Definition 5.2(2) mixed downward closure, `infra_713s_level_copy`) has the bounded diagrams of p, hence the type p by the testing theorem at λ (`infra_72_differing_test`, aec.tex 2643); the witness is compressed to level λ (`infra_79s_compress`) and amalgamated with the large host over the copy at κ (Corollary 6.7 placement, `infra_67s_amalgam_at_mu`). Interpretation (not a repair): "realization of the free lift of p" includes tp(b/X) = p for b hosted at κ.
- `infra_73s_br_core` pre-decomposed and assembled (Dec 8, aec.tex 2866-2874) over three stubs:
  `infra_73s_br_seq` (2866/2868: a sublist of (τ+ℵ₀)⁺ rows of an approximation list is one, so "Its size has
  a bound depending only on σ"), `infra_73s_br_place` (2870 "By Lemma 6.4, give both types placements over
  the displayed presentation of A": `General.general_64_wellOrdered` over A ≅ F(Bk ×ₗ M)) and
  `infra_73s_br_moved` (2872 "No position of either candidate separates the interior of J, so the move
  preserves the natural diagram with either candidate": port of `infra_73_moved_answer` with
  `natDiag_pattern`). Inline: the chart A ≅ F((σ⁺).ord ×ₗ µ) by `W.diagram_iso` on the empty list, J_0 =
  list supports ∪ a χ⁺ reservoir in every block, Z_0 = term values on J_0, the clean block
  (`infra_73_clean_block`), A_* = F(J_0 ∪ J) with A_* → A by `N.arrow` and the chart, and the testing
  theorem over A_* (`infra_72_differing_test`) with the reservoir move (`infra_73_mv`). Bounds, all
  functions of σ = |q| + ℵ₀: τ = max(c(σ), σ, ℵ₀); χ = 2^max(g(σ), σ, b) (aec.tex 2630 "χ > b + σ, χ^σ = χ";
  2866 "χ large enough for the testing theorem at arity σ"); h = max(|labels|, ℵ₀, (τ+ℵ₀)⁺, χ⁺) (2880
  "Choose h(σ) to bound the size of Z_0 for these uniform choices"); levels: the testing tail ∩ the
  approximation-list class ∩ the levels closed under these (`testingClosed`). interpretation (already noted
  for this node): uniformity in σ as one `h` and one eligible subclass for each bound `c`. Not a repair.
  Design note: the parent plan's six stubs (present/frag/place/clean/moved/testing) were merged into three;
  the presentation, fragment, clean block and testing steps are short enough to run inline.
- `infra_73s_br_seq` proved (Dec 8): a subset of (τ+ℵ₀)⁺ indices (`le_mk_iff_exists_set`) keeps
  `concat_bounded` and `few_exceptions` (the exceptional indices of a query inject into those of the full
  list). aec.tex 2868 "Its size has a bound depending only on σ". Not a repair.
- `infra_73s_br_place` proved (Dec 8): `General.general_64_wellOrdered` with the constant host `q.host`,
  arrow `ψ ; q.incl`, prescription `q.val` (coherence is reflexivity of the reindexed list), and term
  representatives of the placed tuple (`exists_termRep`). aec.tex 2870 "By Lemma 6.4, give both types
  placements over the displayed presentation of A". Not a repair.
- `infra_73s_br_moved` proved (Dec 8): both placed joints are lists of terms over J' (`pushOcc_term`); the
  moved list has the same order pattern against the placement positions (`infra_73_not_meets`, since none
  meets block b) and among itself (`mv` strictly monotone), so `natDiag_pattern` gives equal diagrams in
  F(J'), and the placement transfers both answers to q. aec.tex 2872 "the move preserves the natural
  diagram with either candidate". Not a repair.

### Proposition 7.8 for every working scheme: `infra_78s_sh_build` pre-decomposed and assembled (Dec 8)

- `infra_78s_sh_build` (aec.tex 2987-2995) is now assembled, sorry-free, from three stubs:
  `infra_78s_sb_chain` (2987-2991 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside
  R_i, S_i ... take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in
  R_i ... using the first closure requirement", together with 2994 "Regularity of θ^+ puts (b, c) inside some
  U_α. The next base contains λ copies of its type over X_i, with the exception estimates above"),
  `infra_78s_sb_union` (2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i keeps
  them strong there ... the common upper bound clause gives A ≤ U"; Definition 5.2(1)) and `infra_78s_sb_select`
  (2995 "select a bounded subsequence longer than that arity's exception bound").
- Interpretation (not a repair): the levels λ of `sh_build` are taken in `T5 ∩ Lim T5` (Convention 5.3,
  `EligibleSubclass.lim`: λ = sup(T ∩ λ)), so λ is a limit cardinal and a subsequence of size (τ + θ + ℵ₀)⁺
  has fewer than λ coordinates. Statement unchanged (the output class is still an eligible subclass of T5).
- Interpretation (not a repair) in the `sb_chain` stub: a list with repeated entries is an injective sub-list
  of the enumeration of U_α × Θ (|Θ| = λ), as with the single-model repetition lists (`infra_78_bkRep`).

### Board: remove_arity edges follow citations (Dec 9)
- Edges `infra_79s_galois_trans → infra_83_ra_pullback_general` and `infra_82_finite_realization → infra_83_ra_target_general` dropped: those leaves use only the `RemoveArityLevels83` hypothesis. New node `RemoveArityLevels83.exists` (RemoveArity83.lean, proved), which cites both; edge `RemoveArityLevels83.exists → infra_83_values_general` (its only caller).
- `infra_75s_es_lists → infra_83_ra_union_general` kept: ra_union cites `infra_75s_occ_snd`, stated in that node's file. Added `infra_75s_es_step → infra_83_ra_union_general`: ra_union cites `infra_75s_dEq_sub`, `infra_75s_occ_inj` (es_step file).

### infra_galois_transport_permitted proved (Dec 9)
A permitted arrow `f` of the host is one leg of the amalgam and the identity on the target is the other, so the tuple and its image have the same Galois type over the base. The identity on elements is `Language.Embedding.refl_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### general_lemma_7_2 is single-level (Dec 9)
`general_lemma_7_2` (AEC/Section7/GeneralPackage.lean) requires `q.ν = μ` and `qB.ν = μ` for the same tail level `μ`, and both the base and the extension are objects at that level. It is not a mixed-level comparison. The lift `H' ↪o H''` with `#H'' = μ` is required; it is not skipped. Its conclusion is `IsFreeLift`, whose first conjunct is `SameGaloisType` of a tuple with the restriction of another along a base arrow, together with an isolating fragment. It does not by itself identify two tuples hosted in different objects.

### infra_72s_tiedFree_restrict_factor proved (Dec 9)
A mixed sequence-move along `A → A'` pushes along `A' → B` to a mixed sequence-move along `A → B`, because `f₀ ≫ j = f`. The tied-free diagram over `B` is the anchored joint of the restricted tuple. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_72s_tiedFree_restrict_factor (stub, Dec 9)
General port of the single-model `infra_72_tiedFree_restrict_factor`. Levels `ν ≤ ν' ≤ μ`. Not a paper statement.

### Handoff (Dec 9, after 192e2c25)
- `192e2c25`: `general_lemma_7_2_mixed` proved by packaging `infra_72s_tied_of_isolated_mixed` and `infra_72s_mixed_isolated`. Axioms the standard three. Stubs `infra_84_joint_U`, `infra_84_joint_C`, `infra_84_joint_restrict`, `infra_84_joint_params`.
- `infra_84_built_embed` and `infra_84_built` stay sorry. The testing-tail presentation is not the base copy of `D.template`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are not sorry-free.
- Sorry count 49. Done 1637.
- Next leaf: `infra_84_joint_U` (column 1, Section 8). aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type." Apply `general_lemma_7_2` at level `ν` along `B.aAH`. `infra_85_core` was not started.

### Lemma 7.2 mixed, any scheme (Dec 9)
aec.tex 3112–3118: "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an actual coupling over B satisfies tp(u/B) = tp(u/A)^fr_B. Then tp(u, c/B) = q^fr_B. Moreover this type is isolated relative to u, using the same isolating fragment as q. The second assertion also holds when A is at a smaller eligible level than B, provided (u, c) and the required uniform bounds are below the level of A." aec.tex 3329: "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2."

`TupleOver.restrict`, `SameGaloisType`, and `IsFreeLift` already take a permitted arrow `asSystem hν A → asSystem hμ B`. The general mixed tied-freeness is `General.IsTiedFreeMixed` (`GeneralVocabulary.lean`). The any-scheme pieces `infra_72s_mixed_move`, `infra_72s_mixed_answer`, `infra_72s_mixed_ext`, `infra_72s_mixed_marg`, `infra_72s_tied_of_isolated_mixed`, and `infra_72s_mixed_isolated` are proved. `general_lemma_7_2_mixed` is their packaging: tied freeness of the joint and the isolating fragment pushed along `f`. Restricting a mixed tied-free extension along a level-`ν` factor is the single-model `infra_72_tiedFree_restrict_factor`; the general section form for the marginal is `infra_72s_mixed_marg`. There is no general lemma yet that restricts the whole free lift along `A → A_{H'} → C`. That is `infra_84_joint_restrict`.

### infra_72s_diagonal proved (Dec 9)
The mixed tail `infra_72s_tied_of_isolated_mixed` is an `EligibleSubclass`. `eligibleTail` at `succ (succ ℵ₀)` stays one. `retAmalgamationTail` of that class is a `Tail`. At each of its levels, `General.isolation_free` with `σ := ℵ₀` and `General.isolation_restrict` are the two conjuncts of `Lemma72SameLevel`, as in `general_lemma_7_2` (`GeneralPackage.lean`). The mixed clause is the tied-free conclusion for every pair in the tail and every tuple of size `< ν`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_72s_ret_subclass proved (Dec 9)
The class is `eligibleTail` of `infra_general_tail_closed_under_subclass` at `succ (labelSup fs)`. At each such level the amalgam and the approximate retraction are the argument of `retAmalgamationTail`, with the strip arrow from `general_615_tower_exhaust`. `retAmalgamationTail` is unchanged. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### Same-level 7.2 along an equal cardinal (INTERPRETATION)

INTERPRETATION of Lean bookkeeping only. aec.tex:3118: "Moreover this type is isolated relative to u, using the same isolating fragment as q." The level in that sentence is the cardinal. `Lemma72SameLevel` is the proposition `F.ready.same` returns, and the membership proof is bound inside it. `infra_72s_same_level_congr` is that proposition at `μ` implies the same proposition at `ν`, given `ν = μ`, by `subst h; exact id`. It does not retarget a `W.Object`. `infra_84_joint_U` applies it to `B.hlev' : B.base.μ = F.M.μ` and calls the result on `A_{H'} : W.Object B.base.μ B.base.hμ`. The source tuple is carried by quantifying the level as a free cardinal and substituting `B.hlev'.symm`, then `proof_irrel` on the two membership proofs. No cast of `A_{H'}` to `W.Object F.M.μ`.
