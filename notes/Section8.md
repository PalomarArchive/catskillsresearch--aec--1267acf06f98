## Lemma 8.3 stage 3: cospan refactor and 3g (Dec 2 2026)

**Decision (3f.16).** The paper matches only `u_*` and `X_H` ("The host-order embedding identifies u with u_*
and embeds X_H into X"; "closure of the entire small upper object under these retractions is neither claimed
nor needed here"). The whole-`Y_u` factoring through `F[M.Y]` (`gY_range`) was over-strong Lean and is deleted.
Option (b) (`J ↪o Z` compatible with `F_incl`) is NOT provided by the paper's sample (only "Y ≃ F(Z)" and
`Y` into `L = F(J+W)`), so option (a) was taken: `SameGaloisType` is used through a cospan
(`infra_83_sgt_of_piece_cospan`, `one_match_of_piece`, `ListPieceTail83` asks `gY (d s).2 ∈ range F` only for
the tested entries `d`). The h-based chain (`sgt_of_piece_arrow`, `piece_match_arrows`, `piece_arrow_factor`,
`square_of_F`, `mark_clause`, `marked_of_piece_arrows`, `full_single_of_piece_arrows`) was deleted.

**Paper-driven additions (no new hypotheses on the theorem, only sample/template fields the paper states).**
`SampleData83.mark_val` ("Expand a sample by sorts for the orders and charts, chart evaluation maps, the
inclusions, and the mark"), `Template83Data.hmk` (template mark = class of the mark constant),
`Stage3jData83.hposL` (`e_L` agrees with `κ^L_s` on supports ≤ n+2), `Stage3GData83.{ψY, gY_eq, ψY_canon, ψ_canon}`.

**3g decomposition (all proved).** `gY_hull` (gY on bounded support is the hull match), `entry_support` /
`d_support` (supports ≤ n+1: entries lie in `Piece J`, |J| ≤ n), `mark_support`/`mark_hull_val`/`mark_read`
(mk = markY), `hull_range` (Y-hull image in `F[M.Y]`, from the paper's `Y_closed` and chart-Y/X generators),
retained retractions: `ret_code` (codes at X-chart positions of `base (e a) 0`), `ret_hull_eq` (the image is a
Y-piece hull match on σ ∪ {a}, |σ ∪ {a}| ≤ n+2 ⊆ matched supports), `ret_Xsort` (X_inter on the hull set;
chart positions are matched, "their representing positions were included in the partial matching"),
`ret_avoid` (cardinals), `ret_core`, `ret_X`, `stage3_U`.

## Cycle 102: Lemma 8.4 layout assembly and the fid_67 general port

**Lemma 8.4.** `AEC/Section8/Layout84Assembly.lean`: `Layout84Setup` / `Layout84Layout`, `infra_84_single`
assembled sorry-free modulo the leaves L1 `infra_84_strip_extension`, L2 `infra_84_strip_into_C`, L4
`infra_84_layout_free_amalgam`, `infra_84_layout_amalgam` ((8) for T'), L5 `infra_84_layout_chart`,
L6 `infra_84_layout_arrow(_T)`, `infra_84_layout_exists`, `infra_84_joint_tests_single`. The earlier
"common D" nodes were over-strong against the paper ("The joint bounded diagrams of U and A_{H'} inside T are the
diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}") and were deleted.

**fid_67 port (file-level stubs).** `AEC/Section7/GeneralVocabulary.lean` ports the single-scheme-only vocabulary
(`IsTiedFree`, `IsTiedFreeMixed`, `pushParams`, `IsRestrictIsolatingFragment`, `IsProductTied`,
`IsFiniteProductTied`, `SameLevelChain`, `TiedListWitnessingChain`, `SatisfiesContinuityTied`, ...) to
`WorkingScheme K S` in namespace `AEC.General` (bodies unchanged: `P.scheme ↦ W`, `oneVertexShape ↦ S`).
`AEC/Section7/GeneralPackage.lean` has the 12 statements `general_*` (`IsWorkingPackage W`; 6.15 stated for
`W.template`; vertex equalities `g (b i) = b' i` are `g.mapOcc`), `general_levelClosure`, and the instance
`levelClosure_single` (done, `(levelClosure_single P).tail = infra_78_closedTail P` by `rfl`).
Level closure abstraction (`General.LevelClosure W`): K-level data `P : SingleModelData K` (D, g, E, tester,
used only through those fields) with `W.eligible ⊆ P.eligible` and unboundedly many eligible levels in each
`infra_73_tailSet P σ`. Statements 7.8, 7.9, 7.13 take `Cl : LevelClosure W` because Definition 7.7 quantifies over
`T ⊆ Cl.tail` (cycle-94 ruling). FIDELITY NOTE: existence of such `Cl` for an arbitrary `IsWorkingPackage W`
(`general_levelClosure`) is Convention 5.3; if it does not follow, that is a paper-fidelity decision.

### Lemma 8.4 witness scope

`infra_84_joint_tests_single` proves placement and testing for one bounded reading.
Fix a layout and one bounded `U`-list. Along each reading arrow, take a level-`ν` hull
containing the host image and the candidate. Lemma 6.5 gives a lifting placement in the
hull, and the hull inclusion transports that lift back to the actual ambient. Both lifts
use the same chart, and the arrows work for every bounded strip test with that `U`-list.
A disagreement on such a test now gives a list of at most `bound84 P σ` parameters in
`U_{H′}` by one-object testing.

This is not yet a witness in `U` and `C`: for instance, a term using positions from both
segments need not evaluate in either image. Bounding its support does not turn its value
into an allowed parameter.

`infra_84_single` now also gives a **designated** witness when either leg of the
questioned test has length at most a preassigned `τ < ν`. Freeze that leg alongside
the candidate and run one-object testing on the other leg (over `C` at level `μ`,
or over the specified copy of `U` at level `ν`). The total witness size is at most
`τ + bound84 P (max σ τ) < ν`. The host bound `bound84 P σ` remains available for
every questioned test on the same layout tail. Taking `τ` from the questioned
list would not give the uniform bound of the paper.

**English scope.** [Lemma 8.4, §8.2](AEC/Section8/text.md#82-a-testing-bound-beside-an-old-small-pair)
requires a uniform bound without an extra rigidity hypothesis. For the single-model
scheme, `lemma84Conclusion_iff_thin_witness` proves that it suffices, and is
necessary, to bound the *smaller* leg of a separating designated test uniformly in
`ν, σ`; the total length must still be `< ν`. The old unrestricted proposition is
preserved verbatim as the Lean Prop `infra_84_thin_witness_unrestricted` (not a
board tip). It is unproved. The full English Lemmas 8.4 and 8.5 remain open/blocked
on their remaining Lean obligations.

There is a second way to make a designated witness small, even when **both
queried lists are long**. Suppose two strong maps `U → T′` agreeing on all of
`A` and on `G ⊆ U` must agree on each queried `U`-entry. Then the very same
`G` separates the candidates with some `C`-list of length at most
`bound84 P (max σ #G)` (`infra_84_witness_of_relative_rigidity`, `#G < ν`).
Indeed, test `(v,G)` over `C` at level `μ`: since `#A = ν < μ`, one ambient
isomorphism can match `(v,G)`, **the whole of `A`**, and the queried `C`-list.
Rigidity forces that map to match the original test, contradicting disagreement.
The whole base is an intermediate test, not part of the returned witness.

**What the done tip certifies.** `infra_84_thin_witness` is now a theorem:
on a single tail, suppose every bounded `U`-list has such a determining list
`G` of size at most `t(ν) < ν`. The list may vary by setup and query, but its
bound is chosen before both. Applying the pointwise argument above gives a
designated witness to every disagreement on that tail. In particular, elements
generated by **original-language functions** from `A ∪ G` have this rigidity.
`infra_84_thin_witness_of_relative_generators` proves the
unchanged conclusion on any tail with a uniform relative generator bound.
`infra_84_thin_witness_of_base_marks` applies on a tail where the marks lie in
`A`: primeness embeds `U → A` over `A`, so `A → U` is onto and `G` can be empty.
This includes **every empty prescription** on all eligible levels
(`infra_84_thin_witness_of_empty_marks`).

**What a counterexample would require.** For a fixed `P, Pr` it would have to
defeat *every* proposed tail. On each tail there would be some fixed `ν, σ`
such that, for every `τ < ν`, some setup and candidate pair disagrees but
agrees on all designated tests of total length `< ν` with either leg `≤ τ`.
For each such setup and each `G ⊆ U` of size `≤ τ`, `infra_84_nonrigid_of_no_witness`
then forces two strong maps `U → T′` that coincide on `A ∪ G` and differ on
a queried entry. This is a necessary condition, not a constructed AEC example.
All-domination isolates **types** over the mark; it does not assert pointwise
uniqueness of the images of their realizations. An EM label is preserved by
the presentation’s order maps, not by arbitrary strong maps fixing its
arguments. To discharge that unrestricted Prop by the paper's route, the
placed tester must return parameters in the two designated images, not merely
terms of the whole host. A different proof need not establish rigidity.

### Lemma 8.2 stub `infra_82_mark_push_tied` (Dec 8) — REPAIR OF STUB DECOMPOSITION, not of the English proof
The step is aec.tex Lemma 8.2 proof, "The prescribed type of the mark in the second base is the
free extension of its type in the first base." The stub quantified over arbitrary tuples `b` of
`HA` with no realization hypothesis, which the English step does not cover (it is about marks:
Definition 8.1 "b ∈ Y realizes p_X", and "for every arrow X → X′ ... p_X′ is the free extension of
p_X"). It now also takes the prescription `P`, the realizations of `p_A` by `b` and of `p_B` by
`bN`, and the mark matching `σ` ("taking the mark to the mark"). Its only caller,
`infra_82_orbit_same_level_mark_pos`, already had these from the marked pairs, so nothing above
changes. Lemma 8.2 itself is unchanged.

### Lemma 8.2: Definition 8.1 tied freeness threaded; `infra_82_mark_tied_general` (Dec 8) — interpretation, NOT a repair
- Paper, Definition 8.1 (aec.tex 3303): "The assignment commutes with isomorphisms, and, for every
  arrow X → X′, including an arrow between eligible levels, p_X′ is the free extension of p_X, after
  identifying the base by that arrow." Lemma 8.2 proof (3327): "The prescribed type of the mark in
  the second base is the free extension of its type in the first base"; (3329) "Their joint types
  with the marks lift freely by the mixed-level form of Lemma 7.2."
- The field `StationaryPrescription.along` is the untied `IsFreeLift` (its majority clause does not
  mention the extension), so it cannot give `General.IsTiedFreeMixed`, which `infra_82_mark_push_tied`
  and `infra_82_mixed_mark_pos` conclude. "Free extension" in the paper is Theorem 6.10's (tied)
  free extension (same ruling as Lemma 10.1 and the cycle 97/98 audit of `TiedAlong`).
- Decision: `StationaryPrescription.TiedAlongGeneral` (moved unchanged from ReflectGeneral.lean to
  the new AEC/Section8/TiedAlongGeneral.lean) is a hypothesis of `lemma_8_2` and of the 8.2 chain
  (`infra_82_assemble`, `infra_82_remaining`, `infra_82_orbit_same_level_{general,above,mark,mark_pos}`,
  `infra_82_mixed_preserve_{general,above,lift,lift_rest}`, `infra_82_mixed_mark{,_pos}`,
  `infra_82_mark_push_tied`). It is exactly Definition 8.1's clause (positional extension + tied
  freeness, every permitted arrow, same or mixed level), as the single-model `TiedAlong`.
  `lemma_8_2` has no Lean callers outside Section 8 docstrings.
- Alternative considered: make the tied clause a field of `StationaryPrescription` (definition
  fix). Not done now because the one construction (`zeroPrescription`, Section 9) would need a
  tied-freeness lift through the zero scheme; recorded for the Section 9 pass.
- New node `infra_82_mark_tied_general` (levels ν ≤ μ): realizations of `p_A`, `p_B` by the marks,
  a commuting pair carrying the mark to the mark ⇒ the carried mark is tied free over `A`.
  `mark_push_tied` is the case ν = μ; `mixed_mark_pos` the case `M.μ < N.μ` with θ = 0.

### Lemma 8.2 reflection, mark marginal, any scheme (Dec 8) — REPAIR OF STUB DECOMPOSITION
- `infra_82_mark_reflect_general` (AEC/Section8/ReflectGeneral.lean) restated: it returned levels "in R
  above θ"; it now returns an eligible subclass `T` of `R` (same shape as `infra_82_mixed_preserve_lift_list`,
  96ab7a5), with `[CategoricalUnbounded K]` (as `lemma_8_2`). Reason: the proof needs uniqueness of free
  lifts (Theorem 6.10, 2710 "There is a specified actual type p_B over B, called its free lift", at "a
  sufficiently closed level"; `infra_610s_unique`) and amalgamation (Theorem 6.6, 2643 "At sufficiently
  closed levels, C has amalgamation"; `infra_79s_amalgam_subclass`), both of which narrow the levels.
  Nothing in Lean called the old form. Not a repair of the English proof.
- Assembly (port of `infra_82_mark_reflect_single`): positional step at `N₂` for `β ∘ f₁` and `f₂`,
  Galois transitivity by `General.isolation_trans` at the amalgamation level `N₂.μ`, restriction along
  `f₂.onX` and pull-back along `f₂.onY` (`infra_82_sgt_pull_mark_general`, no amalgamation needed),
  restriction along `e`, the iso step, and a last `isolation_trans` at `M₁.μ`.
- New stubs: `infra_82_mark_positional_general` (both the carried mark, `infra_82_mark_tied_general`, and
  the target mark through the positional matching, Definition 8.1 3303 "p_{X'} is the free extension of
  p_X", are tied free lifts of `tp(b/M.X)`, so they agree by `infra_610s_unique`);
  `infra_82_mark_type_iso_general` (Definition 8.1 3303 "The assignment commutes with isomorphisms";
  interpretation: takes amalgamation at the level, as `infra_82_mark_type_auto`).

### Lemma 8.2 mixed reflection, types step (Dec 8) — REPAIR OF STUB DECOMPOSITION
- `infra_82_mixed_reflect_types` took an arbitrary base isomorphism `e` and only the orbit hypothesis,
  so its conclusion was the whole reflection claim and `e` was unusable. The English (3333) "To check
  that the small isomorphism transports the types ..." uses the small isomorphism of 3331 ("Small-level
  homogeneity extends this match to an isomorphism of the small bases"), which carries the first small
  approximation list (isolating fragment `Z` of `(b₁, t₁)`) to its realized copy `Wcopy` whose diagram
  matches the transported list in `N₂.X` (3331 "realize a copy of this list over the second small
  approximation list"). These, and the large pair isomorphism `β` by components, are now hypotheses;
  the caller `infra_82_mixed_reflect_above` already builds all of them.
- Shape: returns an eligible subclass of `R` (mixed Lemma 7.2 "at sufficiently closed eligible levels",
  2816; `infra_82_mark_reflect_general`), with `[CategoricalUnbounded K]` and `hTA` (Definition 8.1,
  3303). `infra_82_mixed_reflect_above` and `infra_82_mixed_reflect_general` now take the same and
  return the subclass directly; callers `Lemma82Steps` and `infra_82_remaining` pass `hTA` (in scope).
- Board edges by the paper's citations in 3333: Theorem 6.6 (`general_theorem_6_6`), the mixed Lemma 7.2
  (`infra_72s_tied_of_isolated_mixed`, "Each list computes the free extension of its small type there"),
  the small pair isomorphism test (`infra_82_pointed_general`).

## Lemma 8.3 re-split (Dec 8 night) — REPAIR OF STUB DECOMPOSITION

aec.tex 3339: "There is a fixed set-sized finitary term template F^b such that, on a further class of sufficiently closed eligible levels, its values on well-orders are objects of C^b. Order embeddings give the componentwise arrows of Definition 8.1, also between such levels. Every marked pair at a level is isomorphic to a value of this template of that size."

- The old `infra_83_values_general` took an arbitrary template `F` and asked only for marked pairs of size `#I` (true from Lemma 8.2's existence, says nothing about `F`), while `infra_83_from_values` took an arbitrary `val` and had to prove all of Lemma 8.3 (unprovable as split). Now:
  - `Lemma83Values` (new, `Lemma83GeneralBundle.lean`): clause (1) of `Lemma83Conclusion` plus "the order arrow F^b(f) carries the mark to the mark" (Definition 8.1, 3309: "The inclusions and the mark are part of the structure. An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark"; 3351 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark").
  - `infra_83_values_general` (sorry): constructs `F^b`, a tail `T ⊆ R` inside a given eligible subclass `R`, and values satisfying `Lemma83Values` (first sentence).
  - `infra_83_order_arrows` (new, sorry): `Lemma83Values` ⇒ clause (2) (second sentence).
  - `infra_83_value_iso` (new, sorry): an eligible subclass of `R` on which same-level marked pairs are isomorphic, from Lemma 8.2 (3317 "An isomorphism e: X ≃ X' extends to an isomorphism (X, Y, b) ≃ (X', Y', b')") and same-level homogeneity of objects (Definition 5.2).
  - `infra_83_from_values` (now proved): clause (3) takes the value at `M.μ.ord.ToType`.
  - `infra_83_remaining` (proved): `value_iso` with `R := W.eligible`, then `evaluate_on_H` inside it, then `from_values`.
- Threaded `[CategoricalUnbounded K]`, `hTA`, `hord`, `hElig` through `infra_83_remaining`, `infra_83_assemble`, `lemma_8_3`: the standing hypotheses of Lemma 8.2 (aec.tex 3301, 3303), which the proof of 8.3 uses (3351 "Proposition 6.15 ... puts Y over X into L").

### infra_83_value_iso proved (Dec 8 night)
Proved from infra_82_mixed_reflect_homo with empty lists (W.diagram_empty; Definition 5.2 "Consequently all objects at any one eligible level are isomorphic") and infra_82_iso_extend_eligible (Lemma 8.2, aec.tex 3317 "An isomorphism e: X ≃ X' extends to an isomorphism (X, Y, b) ≃ (X', Y', b')"). The class is the extension class cut at the reflect_homo threshold (eligibleTail). No new hypotheses.

### infra_83_order_arrows proved; Lemma83Values third clause (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `Lemma83Values` gains a third clause: the transported `F^b(f)` are `W.permitted` arrows on X and on Y. Under the Section 8 convention (aec.tex 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data") a marked arrow needs distinguished-data preservation, which the old bundle did not mention; in the proof it comes from building F^b over the template of C (3341 "Let F be the template of C"). `infra_83_order_arrows` is then proved: commutation from `F^b(f)` commuting with the inclusion edge of the doubled shape, the mark clause from `Lemma83Values` (Def 8.1, 3309 "An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark"). Board nodes added for infra_83_value_iso and infra_83_order_arrows with citation edges.

### Lemma 8.3 general stages (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_values_general` is now proved from six stage stubs, one per heading of the English proof (aec.tex 3341-3393), each a property of the general bundle `Template83G` in `AEC/Section8/Lemma83GeneralStages.lean` (the any-scheme `Template83Data`: `oneVertexShape`/`SingleModelData` replaced by `W` and its shape `S`):
- `infra_83_samples_language_general`: `Nonempty (SampleLang83G W P R)`: a fixed language with arbitrarily large admissible expansions of samples `Sample83G` ("choose a pair X = F(J) ≤ Y, Y ≃ F(Z) ... L = F(J + W)", "Expand a sample by sorts ...").
- `infra_83_homogeneous_hulls_general`: `Nonempty (Hulls83G SL)`: coherent colours with arbitrarily large homogeneous samples (reuses `Hull83`).
- `infra_83_evaluate_on_H_general`: `Nonempty (Template83G W P R SL Hc)`: values on `H`, `X_H = F(J_H)`, `Y_H ≃ F(Z_H)`, `L_H = F(J_H + W_H)`, `Y_H` carrying the expanded structure whose `H`-sequence has the homogeneous colours (it was a wrapper of `values_general`).
- `infra_83_vertex_ls_general` (new): `D.VertexLS`: inclusions and transported `F^b(f)` are arrows of C.
- `infra_83_bounded_arity_isolation_general`: `D.BoundedArity`: the mark realizes `p_{X_H}`; lists with a common finite horizontal arity per entry are isolated relative to `b` (3385).
- `infra_83_remove_arity_general`: `D.AllDom`: "Thus Y_H is all-dominated."
The four trivially true `_general` support stubs of `Lemma83StepsSupport` are restated as these stages (moved to their own files); `infra_83_preclosure_general` is unchanged. `infra_83_remaining` now cites `infra_83_values_general` directly.
interpretation: chart orders are bundled as `NOrd83` (nonempty linear orders); "many disjoint convex substrips" is a `Wo`-indexed pairwise disjoint family of convex sets of size μ; the order-saturation demand (3343, 3360) is not yet a field and should be added with the samples stage when it is filled.
DESIGN NOTE for the filler: `Template83G` does not yet tie the expanded language `SL.L` to the K-structure of the vertices (the single-model engine does this with `LS83.lsInl` and the admissibility predicates `pairMAdmittedS2/S3`). Stages 4-6 quantify over every `D`; when filling `infra_83_vertex_ls_general`, add to `SampleLang83G`/`Template83G` the per-vertex reduct and the witness-model fields (REPAIR OF STUB DECOMPOSITION) so that the stage follows from the bundle, as `Template83Data.hY`/`hL` do for one vertex.

### infra_83_homogeneous_hulls_general proved (Dec 8 night)
Proved by the model-independent colour extraction Hull83.tpB_coherent_colors applied to SampleLang83G.large (aec.tex 3360 "The finite-arity extraction used in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous samples"). Shared code, no new engine.

### Lemma 8.3 stage-4 repair (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper), so that the stages follow from the bundle (stage 4 was not provable for an arbitrary `Template83G`):
- `SampleLang83G.red : S.Vertex → (K.τ →ᴸ L)` (per-vertex reduct; `expands` now says the sample's vertex K-structures are reducts of the expansion), quoting 3346 "Expand a sample by sorts ..." and 3352 "Finally include finitary LS witness functions for the underlying K-vertices".
- `SampleLang83G.sat` with `large` meeting `κ ≤ sat M` and `expands` giving `OrderSaturated (sat M)` on J, Z, W (3343 "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"); `Hulls83G.hc` now in the joint demand form `Hull83.TpSampleD` (3360 "Treat the requested homogeneous size and the requested order saturation as one cardinal demand"); `homogeneous_hulls` re-proved by `Hull83.tpB_coherent_colors_demand`.
- `Template83G` takes the distinguished data `DD` and gains `hredF`/`hredR` (reduct), `witIncl`/`witL`/`witOrd` (`StrongCover83`, the directed cover by strong witness models, 3352-3354 "these enumerated small submodels form a directed cover of each vertex intersection ... strong by the directed-union axioms"; 3368 "They also prove this for maps induced by order embeddings of H"), and `ddIncl`/`ddL`/`ddOrdX`/`ddOrdY` (3301 "preserving its specified maps and distinguished data"; Definition 5.2(2) "Fixed distinguished data are included in this request").

### infra_83_vertex_ls_general proved (Dec 8 night)
Stage 4 from the repaired bundle: inclusions and Y_H → L_H are arrows of C by Section8Arrows (componentwise strong system arrows + ddIncl/ddL); the transported F^b(f) are built once by the shared helper transport83 (both components; strongness via strong_equiv83, K.transport_strong, K.strong_trans; specified maps via hpres) and carry the distinguished data by ddOrdX/ddOrdY. aec.tex 3368 "Since arrows of C are componentwise, these are underlying arrows." Stage order note: filled before stages 1 and 3, which are the large constructions.

### Lemma 8.3 general stages, step-1 repair (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper), so that stages 5-6 follow from the bundle:
- `SampleLang83G.retFn`/`retSlot` and `expands` gives a Corollary 6.16 family (`ApproximateRetraction` of the sample) evaluated by `retFn` at injectively named indices: 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16. Distinct indices are retained as distinct indices, even if two of their maps happen to be equal."
- `SampleLang83G.markRel` (expands: it names the sample mark) and `Template83G.hmarkRel`/`markSupp` (the mark is named by closed terms): 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark."
- `Template83G.ret`/`hretEval` (r_i on Y_H is the evaluation of retFn at the i-th distinguished retraction index) and `retSupp`: 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i."
- `InSupp83` (support in a finite suborder), `suppJ/suppW/suppZ` and `repX/repY/repL` (representation equalities for horizontal supports): 3364 "The evaluation and representation functions give both directions of generation", 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples", 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position."
- `Template83G.finitary`: every element of Y_H has finite horizontal support: 3387 "Every term has finite arity"; 3374.
interpretation: the r_i on Y_H are recorded as vertexwise functions Y_H → X_H (only images of tested tuples are used, 3383 "closure of the entire small upper object under these retractions is neither claimed nor needed here"), not as arrows. No proved result broke.

### Lemma 8.3 stage 1 split (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_samples_language_general` is proved from two stubs, the two halves of the heading "The samples and their language":
- `infra_83_samples_high_general`: for every κ ≥ ℵ₀ and θ there is μ ∈ R above θ and κ with a `Sample83G` whose J, Z, W are κ-order-saturated and a Corollary 6.16 family for its X ≤ Y (aec.tex 3341-3344 "At arbitrarily high closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z) ... Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"; 3348 "a family r_i: Y → X from Corollary 6.16").
- `infra_83_sample_expansion_general`: from those samples, the fixed expansion `SampleLang83G` (3346-3358 "This is one fixed set-sized finitary expansion").

### infra_83_samples_high_general proved (Dec 8 night)
Assembly of existing pieces (aec.tex 3341-3348). Levels: the testing tail of `infra_72_testing_tail` (its `retract` gives the Corollary 6.16 family, 3348 "a family r_i: Y → X from Corollary 6.16"), refined by Theorem 7.9 (`infra_82_exists_eligible`: "choose a pair X = F(J) ≤ Y ... with Y all-dominated over X + b", taken over X = F(J)); strong limit from `testingClosed_mem_eligible`. J, Z: `OrderSat83.exists_saturated_padded` (3343 "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"; 3345 "padded dense orders"). "Y ≃ F(Z)": all objects at one level are isomorphic (`W.diagram_iso` on the empty list, as in `infra_67s_chart_suborder`). "Proposition 6.15, in its presentation-invariant form, puts Y over X into L = F(J + W)": new `infra_67s_strip_embed_padded`.
REPAIR OF STUB DECOMPOSITION (not of the paper; shared code): `infra_67s_strip_embed_padded` generalises `infra_67s_strip_embed` from a well-ordered `J` with strip `ℕ ×ₗ ν` to a padded `J` with any strip order whose countably many substrips are padded (aec.tex 2761 "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ"); the old lemma is now its instance (no duplicated tower glue).
interpretation: `infra_83_strip_family_order` builds W = (μ ×ₗ μ + 1) ×ₗ J₀ (J₀ small κ-saturated); "W has many disjoint convex substrips, each of the level size" (3345) is read as μ many (the fibres over the first coordinate), each also padded so that they serve as Prop 6.15's substrips.

### Lemma 8.3 general stages, step-1b repair: SampleLang83G per-vertex expansion data (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper), so that stage 3 can rebuild Y_H from the language: `SampleLang83G` gains, all per vertex (the any-scheme form of `LS83.pairLangM3` = LS witnesses + retractions + mark + `Lab83.labLang` + `Lab83.chartLang`):
- `fs` (the finite-support labels of F), chart sorts `isChart s` and orders `chartLt s` for s = 0 (J, chart of X), 1 (Z, chart of Y), 2 (J + W, chart of L), with injective chart maps `cJ, cZ, cL` (`cL ∘ inl = cJ`) in `expands`: 3346 "Expand a sample by sorts for the orders and charts".
- `evalFn s v l` (s = 0, 1): label l of vertex v evaluated on chart positions gives the corresponding element of X (through the inclusion) or Y: 3346 "chart evaluation maps".
- `repTag s v l`, `coord s k`: every element of X, Y and the image of Y in L has a representing label with positions in its chart; coordinates default to the element outside the arity: 3347 "For each element of a chart choose a representing label and its finite list of positions. Representation tags record the label arity; coordinate functions have default values outside their arity."
- `isX`: 3346 "the inclusions".
- `witW v : LS83.lsW K →ᴸ L` with, in `expands`, an LS-closed witness expansion `ws v` of each vertex of Y whose witness functions are those of the language: 3352 "Finally include finitary LS witness functions for the underlying K-vertices ... Perform this in all the finitely many vertex occurrences, including the required inclusion data"; 3354 "Thus the intersection is strong by the directed-union axioms" (`LS83.LSClosed`).
interpretation: the order-saturation demand `sat M` is the cardinality of a dedicated sort `satSort` (`sat_def`): 3343 "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"; 3360 "Treat the requested homogeneous size and the requested order saturation as one cardinal demand".
No proved result broke (the consumers use `large`, `sat`, `red` only).

### infra_83_sample_expansion_general proved (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): the body of `SampleLang83G.expands` is now the predicate `SampleLangData83G.Expands` on the language data `SampleLangData83G` (the old fields minus `Adm`/`large`/`expands`); `SampleLang83G extends SampleLangData83G` with `expands : Adm M → Expands M`. No consumer changed (field names are unchanged).
interpretation: the language is concrete (`SampleExp83.Fn`/`Rel`: per-vertex K.τ symbols, `ret` (arity 2), `eval s v l`, `coord s k`, per-vertex `lsW K` witness symbols; relations per-vertex K.τ, mark, isChart, repTag, isX, sat, chartLt); `Adm M` is exactly `Expands M` (an expanded sample); `sat M` is the size of the saturation sort (`sat_def` by rfl). At a demand κ the sample of `infra_83_samples_high_general` is taken at κ' = max κ ℵ₀ and expanded on the carrier "occurrences of Y + Z + (J + W) + retraction indices + κ'.out" (`SampleExp83.Ctx.str`); interpretations by classical cases with defaults; representing labels chosen by `fs.realize_surjective` (3347 "For each element of a chart choose a representing label and its finite list of positions"); vertex LS witnesses from `LS83.witStr`/`lsClosed_lsStrCh` (3352 "Finally include finitary LS witness functions for the underlying K-vertices"). The distinguished sequence is indexed by `Z` (r = 2): slot 0 the chart `Z`, slot 1 = `retSlot` distinct retraction indices through #Z = μ = #index (3361 "a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices"). 3359 "This is one fixed set-sized finitary expansion."

### Lemma 8.3 stage-5 split (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_bounded_arity_isolation_general` is proved from three pieces, following "Bounded horizontal arity" (aec.tex 3372-3385):
- `infra_83_ba_mark_general`: the mark realizes p_{X_H} (3379 "The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}").
- `infra_83_ba_match_general`: a bounded list u = (b, c) with per-entry horizontal arity ≤ q is matched with an actual sample tuple u_* at a level of R: toA : X_H → X, ν retractions almost fixing X, retraction images of u_* in toA[X_H], tp(u/X_H) = tp(u_*/X) ↾ toA, and tp(u_*/X) isolated relative to b_* (3374-3383 "Take an actual sample homogeneous at these arities ... Extend the partial matches to embeddings of the entire orders J_H, W_H ... The host-order embedding identifies u with u_* and embeds X_H into X ... The images of u_* under the λ selected actual retractions belong to the embedded X_H"; 3385 "The actual sample pair is all-dominated").
- `infra_83_isolation_matched_general`: at the levels of an eligible subclass, `MatchedIsolation83` (Lemma 6.11 majority gives (7), Lemma 7.6 gives isolation: 3383 "That Lemma gives (7)", 3385 "Apply Lemma 7.6 to (7); its fragment bound is below λ by closure"); the any-scheme port of `infra_83_isolation_of_matched_tuple`.
`infra_83_values_general` now runs the stages over R ∩ T5, T5 the closed levels of `infra_83_isolation_matched_general` (3363 "Let H be a well-order of a sufficiently closed input size λ"), and the stage-5 theorem takes `hmatch : MatchedIsolation83 W R` (a proved property of those levels, not a new assumption).

### infra_83_isolation_matched_general proved (Dec 8 night)
New shared lemma `general_tied_from_retractions_tuple83` (Lemma 6.17 for a short tuple, any scheme; the proof of `general_lemma_6_17_at` with U' := U and toU := id, the lower type being tp(u_*/X) ↾ toA): aec.tex 3383 "For each Z ⊆ X with |Z| ≤ χ, all but at most |Z| + ℵ₀ of these retractions fix Z pointwise ... That Lemma gives (7). Only images of the tested tuple have been placed in X_H". Then `infra_79s_tiedFreeMixed_left_congr` along hExt and `infra_79s_mixed_76` (3385 "Apply Lemma 7.6 to (7); its fragment bound is below λ by closure"); the levels are testingClosed C succ ∩ (the Lemma 7.6 levels), as in `infra_79s_descent`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the stub now takes the level class R (`∃ T, EligibleSubclass R T ∧ MatchedIsolation83 W T`), so `infra_83_values_general` needs no extra standing hypothesis. Shared code: `retMoveRows` (Section7/GeneralPackage) is no longer private, so the tuple port reuses it.

### Lemma 8.3 stage-3 split (Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper):
- New `EvalCol83G SL Hc` (in `Lemma83GeneralStages`), which `Template83G` now `extends`: the tail `T` of levels (⊆ R), an `SL.L`-structure `EH I` for each well-order `I` at a level of `T`, the distinguished sequence `seq` (injective in each slot) and `evaluates` (all increasing finite bundles have the homogeneous colours). aec.tex 3362-3363 "Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted term data on H."
- The expanded structure of the evaluation now lives on its own carrier `EH` with an injective `Template83G.occH` from the occurrences of `Y_H` (previously `lstr` lived on the occurrences of `Y_H`, which cannot host the chart, retraction-index and saturation sorts): 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3348 "a sort of retraction indices". This mirrors the `occ` of an expanded sample (`SampleLangData83G.Expands`). `hredF`, `hredR`, `hretEval`, `hmarkRel` are read through `occH`; no proved result used the old fields.
- interpretation: "a sufficiently closed input size λ" (3363) includes ℵ₀ ≤ λ and |L| ≤ λ (`EvalCol83G.hTL`), so that the evaluation on `H` can sit at the level #H.
- `infra_83_evaluate_on_H_general` is proved from `infra_83_eval_colours_general` (`Nonempty (EvalCol83G SL Hc)`; 3360 "The finite-arity extraction used in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous samples") and `infra_83_eval_template_general` (from any evaluation, on a possibly smaller tail of levels, the template whose `EvalCol83G` part is that evaluation; 3364-3370). The template piece is not split further yet: the field groups hpres/hmark, reducts and witness covers, distinguished data, and retractions/supports are only true for the canonical construction of F^b, eX, eY from the charts of `EH`, so splitting them now as separate stubs over an arbitrary previous stage would state false lemmas; they become lemmas once that construction is written as definitions.
- New `infra_83_sample_transfer_general` (stage-5 input, a consequence of `evaluates` + `Hulls83G.hc`, not a new field): for finitely many positions s of H and any demand κ, an admissible sample of size and saturation ≥ κ in which every increasing |s|-tuple has the type of the bundle of s, with the term hull of that bundle embedded preserving the expanded language. 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3374-3377 "Take an actual sample homogeneous at these arities ... Choose the sample with order saturation above λ". Any-scheme analogue of the inputs of `infra_83_sample_toA`/`infra_83_one_match_of_piece`.

### infra_83_sample_transfer_general proved (Dec 9)
From `Hulls83G.hc` at arity |s| (an admissible sample of size and saturation ≥ κ, homogeneous through |s|) and `EvalCol83G.evaluates`: the bundle of s and every increasing |s|-tuple of the sample have the same colour `Hc.c |s|`, hence the same type; the hull embedding is the shared `Hull83.hullEmb ∘ Hull83.hullMapEmb` (no new engine). aec.tex 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3374 "Take an actual sample homogeneous at these arities".

### infra_83_eval_colours_general proved (Dec 9)
T = {μ ∈ R | ℵ₀ ≤ μ ∧ |L| ≤ μ} (unbounded since R is an eligible subclass). For each order I, `evalOn83G_nonempty`: the ultraproduct over an ultrafilter on the finite subsets of I extending the cones {U ⊇ s} of actual homogeneous admissible samples (`Hc.hc` at arity max |U| 2), each U mapped strictly increasingly into the sample index order (`Hull83.exists_strictMonoOn_finset`, `Hull83.bundleOf_comp_strictMonoOn`); Łoś (Mathlib `Ultraproduct.realize_formula_cast`) gives each increasing bundle the colour `Hc.c`, and injectivity per slot from the injective sample sequences. Samples are nonempty via the chart map of `SL.expands`.
interpretation: aec.tex 3360-3363 "The finite-arity extraction ... chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous samples ... evaluate the extracted term data on H" is realized by compactness in the form of an ultraproduct (the colours are full first-order types, so a bare term model / direct limit of finite hulls would only get the quantifier-free part).

### Lemma 8.3 chart slots (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
The evaluation stage needs the chart orders J_H, Z_H, W_H to be nonempty and padded by the distinguished sequence (3366 "The increasing distinguished sequences pad the chart orders"), which the bundle did not record. Following 3361 "In each sample take a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices":
- `SampleLangData83G.jSlot/zSlot/wSlot` and the slot formulas `slotθ` (a `jSlot` entry is a chart-J position, `zSlot` chart-Z, `wSlot` a chart-(J+W) position outside J) and `slotρ` (increasing in the chart order), with `realize_slotθ/ρ`.
- `SampleLang83G.large`: ordinal-indexed (`WellFoundedLT α`), slots satisfy `slotθ`, increasing pairs satisfy `slotρ`.
- `Hulls83G.hcW` (well-ordered homogeneous samples; 3374 "a horizontal index set containing an order copy of H"), `hJ` (witness bundles, `Hull83.witB`), `hθ`, `hρ` (the colours record the slots); `infra_83_homogeneous_hulls_general` re-proved by the shared `Hull83.tpB_coherent_colors_formula2_demand` (no new engine).
- `infra_83_sample_expansion_general` re-proved: r = 4 (slot 0 Z, 1 retraction indices, 2 J, 3 W), indexed by the initial ordinal of μ, embedded increasingly in Z, J, W by their padding (`SampleExp83.padEmb`; 3343 "Padding means that the order has a well-ordered subset of its own cardinality").

### infra_83_eval_template_general decomposed and proved from leaves (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3362-3366: "Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted term data on H. Write the resulting chart orders as J_H, W_H, Z_H, and the underlying objects as X_H, Y_H, L_H. The evaluation and representation functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)."
- Definitions (`Lemma83GeneralCharts`, `Lemma83GeneralChartsObj`): `G t k` = chart sort of kind t (J, Z, W) in the term hull of the witness bundle `Hull83.witB Hc.hJ k`, ordered by `chartLt` (pulled back from the admissible witness structure), transitions the shared `Hull83.hullMap` (coherence `Hc.hcoh`, as `tpFinPiecesB`); `Ch t I` = shared `OCol83.Col` over the nonempty finite subsets of I, order maps `OCol83.colMap`; `F^b` = doubled-shape template with `F^b(I)(inl v) = F(J_I)(v)`, `F^b(I)(inr v) = F(Z_I)(v)`, edge the transport ι (any-scheme `pairTemplate83`); `X_I = N.pres J_I`, `Y_I = N.pres Z_I`, `L_I = N.pres (J_I + W_I)` for the natural presentation N of `infra_72_testing_tail` (so `eX = genX`, `eY = genY`), `incl`, `toLH` from the transports. `hpres`, `genXL` are proved.
- Leaves: `infra_83_chart_order_general` (3346), `infra_83_colMap_functor` (functoriality of the shared colimit), `infra_83_charts_size_general` (3366 padding by the slots), `infra_83_XY_transport_general` (3364-3368; any-scheme `infra_83_XY_incl_transport`), and field groups `infra_83_eval_occ_general` (occH, reducts), `_mark_` (b, hmark, hmarkRel, markSupp), `_ret_` (ret, hretEval, retSupp), `_wit_` (witness covers), `_dd_` (distinguished data), `_supp_` (finitary, supports, repX/Y/L), `_chartlink_`.
- New `Template83G` fields `cJH`, `cWH`, `chartLink` (needed by `infra_83_ba_match_general`): chart positions of J_H, W_H sit in EH as chart elements in the chart order, each the value of a term at the bundle of its support; quoting 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position" and 3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y ... Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders ... The initial partial maps are order embeddings by the recorded comparisons."
interpretation: `Y_I` is taken as `N.pres Z_I` itself (3364 "Y_H ≃ F(Z_H)"; any object at the level is isomorphic to it, `infra_615s_level_iso`); the transports are stated on every nonempty order, since a template is defined on all of them (Definition 5.2).

### infra_83_chart_order_general proved (Dec 9)
From `SL.expands`: the chart sorts are the ranges of the injective chart maps cJ, cZ, cL with `chartLt` matching the orders of J, Z, J + W (3346 "Expand a sample by sorts for the orders and charts"); the relation is pulled back along the chart map (`sto_of_chart`). No new hypotheses.

### infra_83_colMap_functor proved (Dec 9)
On generators `ι_s x` (`OCol83.iota_surj`, `colMap_iota`): the image index sets agree (`Finset.map` of the identity; `imageIndex_trans`) and order embeddings between finite ordinals of equal size are equal (`StrictMono.eq_id`), so `iota_cast83` identifies both sides; composition by `hcomp`. Model-independent, about the shared `OCol83`.

### infra_83_charts_size_general proved (Dec 9)
English 3366: "The increasing distinguished sequences pad the chart orders." Upper bound: `OCol83.card_col_le` with hulls of size at most `|L| + ℵ₀` (term count, `Language.Term.card_le`), times `|Finset I| = |I|`. Lower bound and padding: `OCol83.exists_coord_embedding` on the slot entries (`slotEl`, increasing by `Hc.hρ` via `witB_realize2`), then `General.isPadded_of_embedding` from the well-order `I`; the sum `J_I + W_I` via `inl`. No new decisions.

### infra_83_XY_transport_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3364-3370: "The evaluation and representation functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples. ... The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including mixed sizes."
- Definitions (`Lemma83GeneralXY`): `RelJZ` (a point of F(J_I) and one of F(Z_I) whose chart evaluations, `evalFn 0` on J-positions and `evalFn 1` on Z-positions over one finite support u, agree in the witness structure) and `RelZL` (a point of F(Z_I) and one of F(J_I + W_I) whose label and positions are the chart-2 representation tag and coordinates of its chart evaluation; positions in `G 0 k ⊕ₗ G 2 k`, mapped by `lexSumEmb83`); `IsXYι`/`IsXYlam`: the maps send related points to related points.
- Pieces: (a) `infra_83_XY_embed_general` (the maps exist), (b) `_strong_`, (c) `_natural_` (edges and order maps), (d) `_lam_` (λ∘ι = F(inl)). `infra_83_XY_transport_general` is proved from them.
- REPAIR OF STUB DECOMPOSITION in `SampleLangData83G.Expands`: the `J + W` representation tag of a point is unique, being the chosen label (3347 "For each element of a chart choose a representing label and its finite list of positions"); `infra_83_sample_expansion_general` proves it from `repData` (one chosen label per occurrence). For J and Z no uniqueness is needed: their representations are checked by the chart evaluations.

### infra_83_XY_embed_general proved (Dec 9)
English 3364-3366: "The evaluation and representation functions give both directions of generation ... Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples."
- Finite level (`level_emb`): in the expanded witness sample of level k (`SL.expands` on `Hull83.witB`), the hull chart orders embed in the sample orders (`e0, e1, e2`, by `isChart`/`chartLt`); `X → Y` read through the charts factors as `θ_k : F(G 0 k) → F(G 1 k)` (`OCol83.emb_factor`), and `Y → L` as `F(G 1 k) → F(G 0 k + G 2 k)`; the hull relations `RJZk`/`RZLk` are their graphs (chart evaluations; for L the unique tag of `Expands`).
- Coherence (`RJZk_map`, `RZLk_map`): the relations are carried by the hull maps (L-embeddings `hm`).
- Gluing (new model-independent `TemplateColim83`: `template_cover`, `template_common`, `template_glue`): compatible finite-level embeddings glue to a τ-embedding on F of the chart colimit, by finite support. No new decisions.

### infra_83_XY_strong_general proved (Dec 9)
English 3368-3370: "The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong ... Each witness model is an isomorphic copy of its sample model, and the full component map is a directed union of these strong maps."
Finite levels: `θ_k` is strong by coherence (`K.coherence`), since `ψ ∘ θ_k = φ` with `φ = incl ∘ eJ ∘ F(e0)` and `ψ = eZ ∘ F(e1)` strong (system arrows, `transport_strong`); likewise `λ_k` over `toL`. Gluing: new model-independent `OCol83.template_glue_strong` (`LS83.strong_of_directed_cover` over the directed system of finite supports). `xy_glued` (in the embed file) packages the glued maps; any maps satisfying `IsXYι`/`IsXYlam` equal them (every point has a related image). No new decisions.

### infra_83_XY_natural_general proved (Dec 9)
English 3368-3369: "They also prove this for maps induced by order embeddings of H, including mixed sizes ... Since arrows of C are componentwise, these are underlying arrows."
- Edges: the finite-level factorizations commute with the specified maps (`level_emb` now returns them for all vertices at once, with edge compatibility from the system arrows `incl`, `toL`, `F(e_t)` and the identifications); hence `RJZk_edge`/`RZLk_edge`, and the glued maps commute with edges.
- Order maps: `F(chMap f) ∘ F(ι_u) = F(ι_{f(u)}) ∘ F(hG (indexCast f u))` (`colMap_iota`), with `RJZk_map`.
- REPAIR OF STUB DECOMPOSITION in `Sample83G`: new fields `eJ_edge`, `eZ_edge`, `eL_edge`: the identifications X ≃ F(J), Y ≃ F(Z), L ≃ F(J + W) are isomorphisms of systems (3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; 3343 "L = F(J + W)"). `infra_83_samples_high_general` proves them from `NaturalPresentation.e_edge` and the system arrows of Lemma 8.2 / `infra_615s_level_iso`.

### infra_83_XY_lam_general proved (Dec 9); infra_83_XY_transport_general now sorry-free
English 3364-3368: "L_H = F(J_H + W_H) ... X_H → Y_H → L_H componentwise strong over X_H → L_H." At each finite level `λ_k ∘ ι_k = F(inl)` (`level_emb2`): in the witness sample `toL ∘ incl ∘ eJ = eL ∘ F(inl)` (`Sample83G.overX`) and `e02 ∘ inl = inl ∘ e0`; the glued maps follow from `relJZ_to`/`relZL_of`. No new decisions.

### infra_83_eval_occ_general proved (Dec 9)
English 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3363-3365 "evaluate the extracted term data on H ... Y_H ≃ F(Z_H). Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples."
- Finite level (`level_occ`): in the expanded witness sample of level k (`SL.expands` on `Hull83.witB`), a point of F(G 1 k) goes to the hull element `evalFn 1 v l (positions)` of any representative; its value is `occ ⟨v, eZ (F(e1) ρ)⟩`, so the map is well defined, injective on occurrences, and commutes with `funMap`/`RelMap` through `SL.red`. Carried by the hull maps (`ocL_map`).
- In `EH`: the hull of size |s| embeds by `Es s = hullEmb (bundleOf seq s) ∘ hullMapEmb id` (types agree by `A.evaluates` and `witB.tp`), compatible along supports (`Es_compat`, `infra_83_bundleOf_placeSucc`). New model-independent `OCol83.template_desc` (TemplateColim83): compatible maps of sets on the finite levels descend to F of the chart colimit; this gives `occo`.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_eval_occ_general` is stated for the constructed map `occo` instead of an existential, and `infra_83_eval_mark_general`/`infra_83_eval_ret_general` take `occo` instead of an arbitrary `occH` parameter (their clauses `hmarkRel`, `hretEval` are false for an arbitrary map).
- `infra_83_orderEmbOfFin_placeSucc`, `infra_83_bundleOf_placeSucc` moved unchanged from `Lemma83Isolation` to the new model-independent `BundlePlace83` (the any-scheme file cannot import the single-model assembly). No new hypotheses.

### realEq moved to the bounded-arity stage (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English 3372: "The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}." This is the first place the proof of Lemma 8.3 relates the mark of `Y_H` to `p_{X_H}`; the evaluation (3362-3370) only builds the mark as expansion data. So `Template83G` no longer has the field `realEq`; `Template83G.BoundedArity` asserts `∃ realEq, SameGaloisType (mark) p_{X_H} realEq id`, produced by `infra_83_ba_mark_general`; `infra_83_eval_mark_general` no longer produces it; `Template83G.val` chooses it. No proved result used the old field.

### Designated mark entries and vertex sorts (Dec 9)
English 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3352-3354 "Perform this in all the finitely many vertex occurrences ... Designated entries keep the necessary sorts nonempty"; 497 "adjoining a finite mark".
- interpretation: the finitely many mark entries are designated by constants `markC j` (`j : Fin P.n`, through `Sm.M.realEq` and `P.arity`), and every occurrence carries its vertex sort `vtx v`.
- REPAIR OF STUB DECOMPOSITION (not of the paper): new fields `markC`, `vtx` of `SampleLangData83G` and two new final clauses of `SampleLangData83G.Expands`. Without them the term hulls of the evaluation on H need not contain the mark (only the relation `markRel` named it), nor fix the vertex of a mark entry, and `infra_83_eval_mark_general` / `infra_83_ba_mark_general` would be unprovable. `infra_83_sample_expansion_general` re-proved (new symbols `Fn.markC`, `Rel.vtx` of the concrete language). No hypotheses added.

### infra_83_eval_mark_general proved (Dec 9)
English 3346 "... the inclusions, and the mark"; 3354 "Designated entries keep the necessary sorts nonempty"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3309 "taking the mark to the mark".
- `level_mark`: in the expanded witness sample of level k the constant `markC j` names a mark occurrence; its Z-representation coordinates are hull chart positions, so the hull class of the constant is `ocL` of a point of F(G 1 k). The class is carried by the hull maps (`kap_hullMap`) and goes to the constant of `EH` (`Es_kap`).
- `bo I j`: the unique occurrence of Y_I with `occo = markC j` (injectivity of `occo`); `bIdx = ULift (Fin P.n)`, σ = id for the order maps (`chMap_chι`, from `OCol83.colMap_iota`); `markSupp` from `level_mark` on the finite order `s` itself.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `Template83G.hmarkRel` ("markRel holds in EH exactly at the mark") replaced by `hmarkC` ("the mark entries are the values of the designated constants markC", 3354). `EH` is any structure whose distinguished bundles have the homogeneous colours, so it may contain elements outside every term hull, on which nothing controls `markRel`; no proved result used the old field. No hypotheses added.

### Retraction-index sort and term-defined transports (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16"; 3361 "a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices"; 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i".
- New field `SampleLangData83G.isRet` (the retraction-index sort); `slotθ` records that a `retSlot` entry is a retraction index; `Expands` records `isRet x ↔ x ∈ range ix`. Without it the `retSlot` entries of the homogeneous bundles (hence of the evaluation on H) need not be retraction indices, so `retFn` on them is uncontrolled and `infra_83_eval_ret_general` would be unprovable. `infra_83_sample_expansion_general` re-proved (new symbol `Rel.isRet`, slot 1 entries are the `ix` values). No hypotheses added.
- `infra_83_XY_transport_general` now states `∃ XY, IsXYι Hc XY.ι ∧ IsXYlam Hc XY.lam` (3364 "The evaluation and representation functions give both directions of generation"), and `Charts83G.XY` chooses such transports (`XY_spec`). An arbitrary `XYTrans83G` need not be the term-defined inclusion, so the retraction, support and chart-link leaves (about `inclo`, `toLo`) would be unprovable. Proof unchanged (`infra_83_XY_embed_general` already gave both relations). No hypotheses added.

### infra_83_eval_ret_general proved (Dec 9)
English 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i".
- `level_rep` (shared): a hull element naming an occurrence of X at vertex v is both the X-chart evaluation of hull J-positions and the Y-chart evaluation of hull Z-positions (the representation coordinates of the expanded witness sample are hull terms).
- `retH_rel`: `retFn v (var (a, retSlot), ocL ρ)` names an occurrence of X at v (the `retSlot` entry is a retraction index by `isRet`/`slotθ`).
- `ret_at`: for i ∈ U, the J-representation gives ρ0 over U and `IsXYι` (`XY_spec`) identifies `ι(F(ι_U) ρ0)` with the Z-representation, so `occo(incl x) = retFn(seq i retSlot, occo y)`; `Es_rv` reads the slot variable on the distinguished sequence.
- `ret I hI i v y` is the unique such x (injectivity of `occo` and of the inclusion), so the support clause follows from `ret_at` over `insert i u`, u ⊆ s (`supp_cover`, `supp_of_cover`: finite supports inside s ⇔ values on the suborder s; shared helpers for the support leaves).
- Shared code: `chMap_chι` (in `infra_83_eval_mark_general`) generalised from chart kind 1 to any kind; no copy. No hypotheses added.

### infra_83_eval_wit_general proved (Dec 9)
English 3368 "The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including mixed sizes. Each witness model is an isomorphic copy of its sample model, and the full component map is a directed union of these strong maps".
- The directed union: the finite levels F(G_k) over the finite supports of I (`OCol83.levelSys`, now shared with `OCol83.template_glue_strong`) cover each evaluated value (`OCol83.template_level_cover`, model-independent); on each level the inclusion, `Y_H → L_H` and `F^b(f)` are composites of strong maps (the transports are strong, `infra_83_XY_strong_general`; `F` of an order map is strong). No hypotheses added.

### infra_83_eval_dd_general split; infra_83_eval_dd_maps_general proved (Dec 9)
English 3301 "Throughout this Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) "Substitution of positions along an order embedding induces an arrow ... Fixed distinguished data are included in this request".
- REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_eval_dd_general` now takes the standing assumption `harr : Section8Arrows W DD` (3301; already a hypothesis of `infra_83_eval_template_general`, which now passes it). Without it `DD` is an arbitrary family unrelated to the arrows, and the clauses are false in general (e.g. `DD.idx X_I` empty, `DD.idx Y_I` nonempty).
- REPAIR OF STUB DECOMPOSITION (not of the paper): split into `infra_83_eval_dd_maps_general` (the order maps `F^b(f)` on X and on Y) and `infra_83_eval_dd_incl_general` (the inclusion `X_H → Y_H` and `Y_H → L_H`); the parent is proved from the two.
- `infra_83_eval_dd_maps_general` proved: `F^b(f)` on X (resp. Y) is the presentation arrow `N.arrow` of the chart-order embedding `chMap 0 f` (resp. `chMap 1 f`), which is permitted, so `harr` gives the data bijection.
- Open: `infra_83_eval_dd_incl_general`. Design note: the inclusion is not an order arrow and `DistinguishedData` is an abstract family per object, so the data must reach `X_H`, `Y_H` through the samples (where `X → Y → L` are arrows of C, hence preserve data). That needs the data named in the sample language (3346 expansion; Definition 5.2(2) "Fixed distinguished data"), e.g. constants for the data entries with their labels, carried to `EH` like the mark constants `markC`. To be decided at that leaf (likely a further REPAIR OF STUB DECOMPOSITION of `SampleLangData83G`, or of `DistinguishedData` if the data are fixed across objects).

### Supports as terms over the bundle (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3376 "The positions representing r_i(u) in J_H ... require only the additional index i".
- `Template83G`: the per-position support functions `suppJ`, `suppW`, `suppZ` and the clause `repY` are removed; `repX`/`repL` now say: an element supported in s is generated by chart positions each of which is (in `EH`) the value of a term in the distinguished sequence on s; `chartLink` keeps only the chart-sort and chart-order clauses. The old form ("positions of an element supported in s have supports inside s") needs canonical minimal supports (an intersection-of-supports lemma), which the paper never claims; the old `infra_83_eval_chartlink_general` took an arbitrary support function and was false as stated. `repY` (Z-positions) is dropped: 3374 concerns positions in J_H + W_H.
- New definitions file `Lemma83GeneralChartEls`: `cH t I z` = the value in `EH` (`Es`) of a hull chart element representing z over a finite support; `cH_spec` (independent of the support, from `Es_compat`). `cJH := cH 0`, `cWH := cH 2`. `infra_83_eval_supp_general` and `infra_83_eval_chartlink_general` are restated for `cH`. No proved result used the removed fields; no hypotheses added.

### infra_83_eval_chartlink_general proved (Dec 9)
English 3346 "sorts for the orders and charts"; 3364 "the chart positions are chart elements of E_H". The chart element `cH t z` is the value in `EH` of a hull chart element over a finite support (`cH_spec`); the chart sort and the chart order transfer along the L-embeddings `Es` (into `EH`) and `hullEmb` (into the witness sample), and two points of the colimit are compared at the union of their supports. No new hypotheses.

### infra_83_eval_supp_general proved (Dec 9)
English 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples".
- Finitary: every element of `Y_I` comes from a finite level (`template_cover`), hence is supported in that level (`supp_of_cover`).
- `repX`/`repL`: an element supported in s comes from a level U ⊆ s (`supp_cover`); for `L` its image under λ is the level transport (`level_emb`, `relZL_of`, `XY_spec`). Its positions (plus one padding position, so the support set is nonempty) are chart elements over U, and `cH_term` writes each as a hull term relabelled into the distinguished sequence on s. Shared helper `insupp_of_pos` (positions in Q ⇒ supported in Q). No new hypotheses.

### The samples carry the fixed distinguished data (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English, Definition 5.2(2) (aec.tex 2103): "Fixed distinguished data are included in this request"; aec.tex 4072: "All distinguished data here already belong to the parameter model ... adding them as constants"; 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; 3301 "arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data".
- `DDFixed` (structure) replaced by `DDFixedAt DD N ft` over `ft : FixedTerms fs` (fixed 0-ary labels; `FixedTerms.term`, `eq_term`); `DDFixedPres := ∃ fs N ft, DDFixedAt DD N ft`. Shared lemma `ddfix_agree`: two permitted arrows from presentations into one object agree on the fixed data (preservation + injective labels).
- `SampleLangData83G.ft`, `SampleLangData83G.DDEval` (in an admissible structure `evalFn 0` and `evalFn 1` agree on each fixed term: the data of X and of Y), `SampleLang83G.pres` (the samples' presentation) and `SampleLang83G.dd_eval`. `Adm := Expands ∧ DDEval` in `infra_83_sample_expansion_general` (`ddEval_str`). The decision-2 sample constants were not needed (an equation between the two chart evaluations suffices) and were never added.
- `infra_83_samples_high_general` takes `DDFixedPres`, builds its samples on that presentation (`infra_72_testing_tail_of`), and proves incl(eJ(t_j)) = eZ(t_j) by `ddfix_agree` (`incl ∘ e` permitted, `φZ` a structural isomorphism). `infra_83_samples_language_general` returns `DDFixedAt DD SL.pres SL.ft`; `infra_83_evaluate_on_H_general` and `infra_83_eval_template_general` take it (replacing `hfix`) and evaluate on `N = SL.pres`.

### infra_83_eval_dd_incl_general proved (Dec 9)
English 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) (aec.tex 2103) "Fixed distinguished data are included in this request"; aec.tex 4072 "adding them as constants"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples".
- The data of `X_I = N.pres J_I`, `Y_I = N.pres Z_I`, `L_I = N.pres (J_I + W_I)` (N = `SL.pres`) are the fixed terms (`DDFixedAt DD SL.pres SL.ft`). `ι_fixed`: ι sends each fixed term to itself, since the pair (fixed term over J, fixed term over Z) is `RelJZ`-related: in each witness sample the two chart evaluations agree (`SampleLang83G.dd_eval`). `lam_fixed`: from `ι_fixed` and λ ∘ ι = F(J ↪ J + W) (`lam_ι`). `preserves_of_fixed` (shared): an arrow between presentations with fixed data sending each fixed term to itself preserves the data (index bijection through `ft.ι`).
- Statement now on `SL.pres` with hypothesis `DDFixedAt DD SL.pres SL.ft` (the conclusion of `infra_83_samples_language_general`); `infra_83_eval_dd_general` likewise.

### infra_83_remove_arity_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3387-3393: "Let V be all-dominated over X_H + b', with b' of the prescribed type. We construct an arrow Y_H → V over X_H, taking b to b'. Choose nested bounded lists exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at most a fixed finite number of horizontal indices ... Include also full enumerations of small vertex witness models for finite index sets in the corresponding bounded part of H. ... The constructive primeness argument of Proposition 7.5 realizes the new list over the previous assignment and X_H. ... The included vertex witness models give strongness of the union map. Every bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated."
- Pieces (one per sentence group): `infra_83_ra_target_general` (V, g, b' from Lemma 8.2's existence and the mark clause of `BoundedArity`), `infra_83_ra_exhaust_general` (lists `c n`, sizes `< #I`, `HorizSupport (q n)`, `StageCover83`), `infra_83_ra_step_general` (generic: nested matches `d n` from isolation of each `(b, c n)`; the recursion of `infra_75s_embed_same`, whose step `infra_75s_es_step` uses all-domination only for the new list), `infra_83_ra_union_general` (generic: the union is a permitted arrow over X sending b to b'; any-list form of the union step of `infra_75s_es_lists`), `infra_83_ra_pullback_general` (generic: AllDominated pulls back along an arrow over X taking b to b'). `infra_83_remove_arity_general` is proved from them (mark bounded by `hmarkC`).
- Shared definitions in `RemoveArity83.lean`: `GaloisTransAt83`, `RemoveArityLevels83` (countable cofinality: 3388 "in countably many steps"; Lemma 8.2's existence: 3387; Galois transitivity at the level), its `mono`, and `RemoveArityLevels83.exists` (proved from `infra_82_exists_eligible`, `infra_79s_galois_trans`, `EligibleSubclass.countableCofinality`); `StageCover83` (3390/3392 witness models inside the stages).
- `infra_83_values_general` now also cuts the levels to `RemoveArityLevels83` (3363 "Let H be a well-order of a sufficiently closed input size λ") and passes `hRA` to `infra_83_remove_arity_general`.
- `EvalCol83G.hTL`: `|L| < λ` instead of `|L| ≤ λ` (interpretation of "sufficiently closed", 3363; needed by 3388-3389 "nested bounded lists ... increase a cardinal bound cofinally to λ", since the values of F^b on finite suborders have size ≤ |L| + ℵ₀). `infra_83_eval_colours_general` re-proved with the strict bound.

### infra_83_ra_step_general proved (Dec 9)
English 3391: "At each step the whole new list, the preceding list, and b satisfy the isolation conclusion already proved. The constructive primeness argument of Proposition 7.5 realizes the new list over the previous assignment and X_H." Shared code, no copy: the body of `infra_75s_es_step` is now `infra_75s_es_step_iso`, whose hypothesis is relative isolation of the new list only (it used all-domination exactly once, for that list); `infra_75s_es_step` is a wrapper. The recursion of `infra_75s_embed_same` is now `infra_75s_es_recursion` (nested lists, each isolated), used by `infra_75s_embed_same` (isolation from all-domination) and by `infra_83_ra_step_general` (isolation from `BoundedArity`). REPAIR OF STUB DECOMPOSITION (Section 7 refactor; statements of the Section 7 results unchanged).

### infra_83_ra_pullback_general proved (Dec 9)
English 3392-3393: "Every bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated." For bounded c in Y, h gives SameGaloisType tp(b,c/X) ~ tp(b', h c/X) (witness V, arrows h and id; h∘f = g). The isolating fragment Z of tp(b', h c/X) (from hAll) isolates tp(b, c/X): the diagram of (b, c, Z) moves to that of (b', h c, Z) by `diagram_preserved` (Definition 5.2(3)), and the marginals and full types are compared by `GaloisTransAt83`.
REPAIR OF STUB DECOMPOSITION (not of the paper): new hypothesis `hb : #bIdx < μ` (diagram preservation is for bounded lists, Definition 5.2(3)); `infra_83_remove_arity_general` supplies it (the mark is finite, `hmarkC`).

### infra_83_ra_union_general proved (Dec 9)
English 3387, 3392: "We construct an arrow Y_H → V over X_H, taking b to b'. ... The included vertex witness models give strongness of the union map." Each stage match is a structural isomorphism φ_n (diagram criterion, as in `infra_75s_es_lists`, whose lemmas `infra_75s_dEq_sub`, `infra_75s_occ_snd`, `infra_75s_occ_inj` are reused); the φ_n agree on common entries (nesting of `c`, `d`), so the union is an embedding at each vertex (finitely many elements lie in one stage); it is strong by `LS83.strong_of_directed_cover` applied to the witness cover of `StageCover83` (each witness model lies in one stage, where the union is φ_n); permitted by the exhaustion criterion (Definition 5.2(4)); fixes X and sends b to b' as in `infra_75s_es_lists`.

### infra_83_ra_target_general proved (Dec 9)
English 3387: "Let V be all-dominated over X_H + b', with b' of the prescribed type."
- REPAIR OF STUB DECOMPOSITION (not of the paper): the second clause of `RemoveArityLevels83` is now the finite-realization property (every finite type at the level over any base has an all-dominated realization; `infra_82_finite_realization`, the finite clause of Theorem 7.9 that Lemma 8.2's existence uses) instead of "a marked pair over a bijective copy of the base", which would have needed a base-change lemma for all-domination. `RemoveArityLevels83.exists` uses `infra_82_finite_realization`.
- interpretation: "b' of the prescribed type" is `tp(b'/X_H) = tp(b/X_H)` with `b` the finite mark of `Y_H` (`hmarkC`); by the mark clause of `BoundedArity` (3372 "the mark in Y_H realizes p_{X_H}") this is the prescribed type, and only the equality with `tp(b/X_H)` is used by the recursion (3391).

### Template83G.smallF; leaf infra_83_eval_small_general (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
`infra_83_ra_exhaust_general` was not provable from the fields of an arbitrary `Template83G`: nothing bounded the values of `F^b` on finite suborders, and 3388 "Choose nested bounded lists exhausting Y_H in countably many steps ... increase a cardinal bound cofinally to λ" needs stages (unions of such values over bounded sets of finite supports) of size below λ.
- New field `Template83G.smallF`: for a nonempty finite `s ⊆ I`, each `Y`-vertex of `F^b(s)` has size `< #I`.
- New leaf `infra_83_eval_small_general` (sorry) proves it for the constructed `FbT`; `infra_83_eval_template_general` supplies the field from it.
- interpretation: `EvalCol83G.hTL` now also says `|Lab v| < λ` for the labels of the template of C (`SL.fs`): 3339 "a fixed set-sized finitary term template", 3363 "a sufficiently closed input size λ". `infra_83_eval_colours_general` re-proved (levels above `succ (|L| ⊔ ⨆ v |Lab v|)`).

### infra_83_eval_small_general proved (Dec 9)
English 3339 "a fixed set-sized finitary term template F^b"; 3388 "Choose nested bounded lists exhausting Y_H in countably many steps"; 3363 "a sufficiently closed input size λ". The Y-vertex of F^b(s) at v is F(Z_s)_v, a surjective image (`fs.realize_surjective`) of the support terms: a label of `Lab v` and a finite increasing list from `Z_s`; `Z_s` has size ≤ |L| + ℵ₀ (`OCol83.card_col_le`, `charts83_G_card_le`: finitely many finite supports of s). So the vertex has size ≤ |Lab v| + |L| + ℵ₀ < #I.
- interpretation: `EvalCol83G.hTL` first clause is now `ℵ₀ < λ` (was `ℵ₀ ≤ λ`): "sufficiently closed input size λ" (3363). At λ = ℵ₀ the claim fails (a term model value is infinite while 3388 needs stages below λ). `infra_83_eval_colours_general` chooses levels above succ(ℵ₀ ⊔ |L| ⊔ sup |Lab|); callers use `.le`.

### infra_83_ra_exhaust_general proved (Dec 9)
English 3388-3390: "Choose nested bounded lists exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at most a fixed finite number of horizontal indices: increase a cardinal bound cofinally to λ and the finite index-arity bound at the same time. Every term has finite arity. Include also full enumerations of small vertex witness models for finite index sets in the corresponding bounded part of H."
- `#I` (countable cofinality, `hcof`) is an increasing union of sets `I_n` of size `< #I` (`exists_countable_set_exhaustion`). Piece `J` (finite `J ⊆ I`) = the elements of `Y_H` in the image of `F^b(J)`; stage `n` = the union of the pieces over `J ⊆ I_n`, `|J| ≤ n` (`nestedList83`, `infra_83_nested_lists`), so `q n = n`. Exhaustion: `Template83G.finitary` (3387 "Every term has finite arity"). Witness cover (`StageCover83`): the directed system `F^b(s)` over nonempty finite `s ⊆ I` with maps `F^b(s ⊆ t)`, strong by the template, into `Y_H` through `eY ∘ F^b(s ↪ I)` (`strong_equiv83`); each `F^b(s)` lies in the piece of `s`, hence in one stage.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `Template83G.smallF` now gives one bound `κ < #I` for all nonempty finite `s` (was a bound per `s`). `#I` has countable cofinality, hence is singular, so `< #I` many pieces each of size `< #I` need a common bound; `infra_83_eval_small_general` gives `κ = sup_v |Lab v| ⊔ |L| ⊔ ℵ₀` (finitely many vertices).
- Shared code: `nestedList83` and `infra_83_nested_lists` moved unchanged from `Lemma83PieceMatch.lean` to the new `NestedLists83.lean` (imported by `Lemma83PieceMatch`): importing `Lemma83PieceMatch` here would be an import cycle. Board node `infra_83_nested_lists` now points at the new file.
- Board: edges `infra_83_nested_lists → infra_83_ra_exhaust_general`, `infra_83_vertex_ls_general → infra_83_ra_exhaust_general` (`strong_equiv83`), `infra_83_charts_size_general → infra_83_eval_small_general` (`charts83_G_card_le`, missed in c91c9700).

### infra_83_ba_match_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3374-3383: "Take an actual sample homogeneous at these arities, with a horizontal index set containing an order copy of H. The specified positions match those representing an actual tuple u_* ∈ Y and its images under the corresponding actual retractions. Choose the sample with order saturation above λ. Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders. ... The initial partial maps are order embeddings by the recorded comparisons. ... The host-order embedding identifies u with u_* and embeds X_H into X. ... The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching." 3385: "The actual sample pair is all-dominated."
- Shared data `BAMatch83.lean`: `ExpWit83` (the unpacked witnesses of an expanded sample, `ExpWit83.ofExpands` proved by destructuring), `BMSample83` (admissible sample, saturation ≥ κ, order copy `φ : H ↪ index`, formulas over ≤ N indices transfer), `EvalCol83G.tH`/`BMSample83.tv` (terms over the bundle of `s` read in `EH` / the sample), `BMChartMatch83` (the recorded comparisons).
- Pieces: `infra_83_bm_sample_general`, `infra_83_bm_ret_general`, `infra_83_bm_charts_general`, `infra_83_bm_toA_general`, `infra_83_bm_elem_general`, `infra_83_bm_img_general`, `infra_83_bm_mark_general`. `infra_83_ba_match_general` is proved from them: arity `N = 2(q + 2)` (an entry uses `q` indices, the mark entries one, a retraction image one more, and "Comparing two such positions requires at most twice a fixed finite arity", 3376); saturation demand above `|J_H|, |W_H|, |H|` (3379 "Choose the sample with order saturation above λ"); `ι := H` with `r_i := r_(jdx i)` (`#ι = λ`, almost-identity from `ApproximateRetraction.almost_id`, `jdx` injective); `hExt` through the common target `L` (`G ∘ (Y_H → L_H)` and `Y → L`, the definition of `SameGaloisType`); `hIso` from `MarkedPair.dominated` of the sample reindexed along the mark matching (`infra_82_isolated_reindex_mark_general`).
- interpretation: the brief's separate "galois" and "iso" pieces are proved inline in the assembly (no further sorry): they are the definition of `SameGaloisType` with the arrows of `infra_83_bm_toA_general`, and the sample's all-domination.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `Template83G` gains `occTerm`, `vtxH`, `repLH` (an occurrence of `Y_H` supported in `s` is a term over the bundle of `s` in `EH`; it has its vertex sort; its `J + W` representation tag and coordinates are the label and chart positions of its image in `L_H`), quoting 3364 "The evaluation and representation functions give both directions of generation", 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples", 3347 "For each element of a chart choose a representing label and its finite list of positions", 3352 "Perform this in all the finitely many vertex occurrences". Without them nothing ties an entry of `Y_H` to an element of the sample (3378 "The specified positions match those representing an actual tuple u_* ∈ Y"). Supplied for the canonical construction by the new leaf `infra_83_eval_rep_general` (cited in `infra_83_eval_template_general`).
- DESIGN NOTE for the filler of `infra_83_bm_toA_general`: distinguished-data preservation of `toA` and `G` should come from the fixed data (`DDFixedAt`, `SampleLang83G.dd_eval`, `preserves_of_fixed`; Definition 5.2(2), aec.tex 2103); if the hypothesis is needed, thread it as a labelled repair (it is already a hypothesis of `infra_83_evaluate_on_H_general`).

### infra_83_bm_ret_general proved (Dec 9)
The slot formula slotθ at the retraction slot is in the colour of every 1-bundle (Hulls83G.hθ), so it holds at seq i retSlot in EH (EvalCol83G.evaluates) and, by the transfer of BMSample83 over {i}, at base (φ i) retSlot in the sample; there isRet holds, so it is ix of a retraction index (ExpWit83.isRet; 3348 "Include a sort of retraction indices"). Injective since ix, the slot sequence and φ are. No new hypotheses.

### infra_83_bm_mark_general proved (Dec 9)
σ := hmarkC's e followed by the inverse of the sample's realEq.trans (P.arity ..). A mark entry of Y_H is the constant markC (e k) (Template83G.hmarkC), a closed term; its matched element is that constant in the sample, which is occ of the sample mark entry (ExpWit83.markC, 3346 "Expand a sample by sorts for ... the mark", 3354 "Designated entries"); occ is injective. No new hypotheses.

### infra_83_eval_rep_general proved (Dec 9)
English 3364 "The evaluation and representation functions give both directions of generation"; 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3347 "For each element of a chart choose a representing label and its finite list of positions"; 3352 "Perform this in all the finitely many vertex occurrences".
- occTerm: an occurrence supported in s comes from a level U ⊆ s (supp_cover); occo there is Es U of the level occurrence (occo_spec), a term over the bundle of s (new shared Es_term in infra_83_eval_supp_general; cH_term now uses it).
- vtxH: the level occurrence ocL v ρ is, in the expanded witness sample, an occurrence of Y at v (ExpWit vtx clause; new helper ocL_vtx), and Es / the hull embedding preserve relations.
- repLH: the level transport θ1 (level_emb, RZLk) gives the label l'' and positions q with the repTag/coord equalities in the witness sample; λ is determined by RelZL (XY_spec, relZL_of), and the positions read in EH are cH of the colimit positions (cH_spec). No new hypotheses.

### infra_83_bm_sample_general proved (Dec 9)
English 3377-3379: "Take an actual sample homogeneous at these arities, with a horizontal index set containing an order copy of H. ... Choose the sample with order saturation above λ."
- `Hulls83G.hcW` at arity `N` and demand `max κ (succ #H)`: an admissible sample, well-ordered index of that size, homogeneous through `N`, with `#α ≤ SL.sat` (the chart saturation).
- interpretation: 3377 "a horizontal index set containing an order copy of H" is an order embedding `H ↪o index`. A well-order embeds into any well-order of strictly larger cardinality (`infra_83_bm_ordinal_embed`: order types compare because their cardinals do). The sample index is taken larger than `#H`. 3379 "order saturation above λ" is `SL.sat`, already in `hcW`, not a saturation hypothesis on the index.
- Transfer: the bundle of `s ⊆ H`, `|s| ≤ N`, and the bundle of its image have the same colour (`EvalCol83G.evaluates`, `Homog`), hence the same complete type; formulas in the variables `s × slots` are that type relabelled along the increasing enumeration (`Hull83.orderEmbOfFin_map`). `Hulls83G.hcoh` is not used: homogeneity at arity `|s|` already gives the colour. No new hypotheses.

### infra_83_bm_charts_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3376-3381: "Comparing two such positions requires at most twice a fixed finite arity. ... Choose the sample with order saturation above λ. Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders. In a recursion of at most λ steps, each next position specifies an order pattern over at most λ earlier positions, and sample order saturation realizes it. The initial partial maps are order embeddings by the recorded comparisons. We are not extending a map of the entire expanded term hull."
- `ChartTest83`: the J test is `isChart 0`; the W test is `isChart 2` outside `isChart 0` (the `wSlot` formula, aec.tex 3361). One domain statement and one monotonicity statement serve both chart orders.
- `infra_83_bm_chart_dom_general` (sorry): the domain is the chart positions whose value in `EH` is a term over some `s` with `2|s| ≤ N`, and there is a function to sample chart positions sending each such position to the sample position named by the same term. Well defined by `BMSample83.transfer` of the equality and injectivity of the chart map (`E.cJ_inj`, or `cL` on the `W` summand).
- `infra_83_bm_chart_mono_general` (sorry): that function is strictly monotone (`chartLt` transfers; `ExpWit83.lt0` / `lt2`), hence an order embedding of the domain.
- `infra_83_bm_charts_general` is proved from those two and `OrderSat83.extend_orderEmbedding_linear` (`E.satJ` / `E.satW`, `B.hsat`, `hJ`, `hW`). The W chart map is `cL` on the `W` summand; `infra_83_bm_w_range` (proved helper, not a board node) is the range test. No new hypotheses. Edges: both stubs → `infra_83_bm_charts_general`.

### Handoff (Dec 9, after ba08147f)
- Commit: `ba08147f` Lemma 8.3 `infra_83_bm_sample_general`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. `sorry` tokens in `AEC/`: 44. Board check 0 problems.
- Next leaf: `infra_83_bm_charts_general` (column 1). English 3378-3381: the partial chart matches, then `OrderSat83.extend_orderEmbedding_linear`.
- Plan: a position `z` of `J_H` (resp. `W_H`) in the domain is one with `cJH z = tH s t` for some `s`, `t` with `2|s| ≤ N` (3376 "Comparing two such positions requires at most twice a fixed finite arity"). The sample value `B.tv s t` satisfies `isChart` by transfer of the chart-sort formula, so it is `E.cJ` of a unique sample position (`E.cJ_inj`); two representations agree because their equality is a formula over the union of the supports, and that union has size ≤ N, which `BMSample83.transfer` moves. The chart order likewise transfers (`chartLt`, `ExpWit83.lt0` / `lt2`), so the partial map is an order embedding. Extend by `extend_orderEmbedding_linear` using `E.satJ` / `E.satW` (`OrderSaturated (SL.sat B.M)`) and `κ ≤ SL.sat` (`B.hsat`) with `#J_H < κ`, `#W_H < κ`. The extension agrees on the partial map, which is `BMChartMatch83`. Same argument for `W_H` with `cWH` and `E.cL (inr ·)`. No new hypotheses expected.

### infra_83_bm_chart_dom_general proved (Dec 9)
English 3376-3381: the partial chart map sends a position named by a term to that term in the sample. The domain is those chart positions; `cS` of the image is `B.tv`. The chart test (`isChart 0`, or `isChart 2` outside `isChart 0`) transfers, so the sample value lies in the range of the chart map, and injectivity picks the position. Two representations name one element of `EH`, so their equality transfers over a common support.
- interpretation: `BMSample83.transfer` is stated for a nonempty support. A term over the empty index set is closed; it is read on a singleton (`Nonempty I`), which needs `1 ≤ N`. aec.tex 3376 ("Comparing two such positions requires at most twice a fixed finite arity") and the assembly `N = 2(q + 2)`. Hypothesis `hN : 1 ≤ N` added to `infra_83_bm_chart_dom_general`, `infra_83_bm_chart_mono_general`, and `infra_83_bm_charts_general`; `infra_83_ba_match_general` supplies it. The union of two supports of size at most `N/2` has size at most `N` (`2|s| ≤ N`).

### infra_83_bm_chart_mono_general proved (Dec 9)
English 3376-3381: "Comparing two such positions requires at most twice a fixed finite arity. ... The initial partial maps are order embeddings by the recorded comparisons." `chartLt` on the two terms holds in `EH` by `chartLink`, transfers over the union of the supports (or a singleton, when both terms are closed), and `ExpWit83.lt0` / `lt2` read it as the sample order. `OrderEmbedding.ofStrictMono`. The relabel lemmas are the ones from the domain file; this proof does not cite `infra_83_bm_chart_dom_general`, so there is no board edge between them. With both pieces proved, `infra_83_bm_charts_general` is the extension by `OrderSat83.extend_orderEmbedding_linear`. No further hypotheses.

### Handoff (Dec 9, after caefa0a9)
- Commits: `d4adb0a9` split `infra_83_bm_charts_general` into the two stubs; `030759c7` proved `infra_83_bm_chart_dom_general`; `caefa0a9` proved `infra_83_bm_chart_mono_general`. Axioms of all three, and of `infra_83_bm_charts_general`, are `propext`, `Classical.choice`, `Quot.sound`. `sorry` tokens in `AEC/`: 43. Board check 0 problems. `infra_83_bm_charts_general` is done.
- `infra_83_bm_chart_dom_general`: a chart position whose value in `EH` is a term over `s` with `2|s| ≤ N` is sent to the unique sample chart position with that term as value. The chart test transfers; two representations agree over the union of the supports.
- `infra_83_bm_chart_mono_general`: that function is strictly monotone, by transfer of `chartLt`, hence `Dom ↪o` the sample chart.
- interpretation already recorded: `1 ≤ N`, because `BMSample83.transfer` needs a nonempty support and a closed term is read on a singleton.
- Next leaf: `infra_83_bm_toA_general`. It asks for permitted arrows `toA : X_H → X` and `G : L_H → L` such that `toA` is `E.Sm.eJ` after `W.template.onOrder φJ` on `D.genX`, `G` is `E.Sm.eL` after `onOrder (Charts83G.lexSumEmb83 φJ φW)` on `D.genL`, and `G` commutes with `X_H → L_H` and `X → L` (aec.tex 3382 "The host-order embedding identifies u with u_* and embeds X_H into X"; the docstring's 3368). Build them as in `transport83` from the order embeddings of the charts. Distinguished-data preservation of `toA` and `G` should come from `DDFixedAt`, `SampleLang83G.dd_eval`, `preserves_of_fixed` (Definition 5.2(2), aec.tex 2103). The theorem does not yet take `DDFixedAt`; `infra_83_evaluate_on_H_general` does (`hSL`). If the proof needs it, thread `hSL` as a labelled repair and discharge it in `infra_83_ba_match_general` from the template's existing fixed-data hypothesis.

### infra_83_bm_toA_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3382: "The host-order embedding identifies u with u_* and embeds X_H into X." aec.tex 3368-3370: "Since arrows of C are componentwise, these are underlying arrows." aec.tex 2103 (Definition 5.2(2)): "Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ. ... Fixed distinguished data are included in this request." aec.tex 3301: arrows of C are "precisely the componentwise strong embeddings preserving its specified maps and distinguished data." `Section8Arrows` is that equivalence, so `W.permitted` is componentwise strong plus `DD.Preserves` and nothing further (specified maps are the `SystemArrow` commutation).
- `infra_83_bm_tr_arrow_general` (sorry): one statement for both host orders. A chart embedding `φ` induces a system arrow of the presentations, read through `eX`/`eY`, with `f (eX x) = eY (F(φ) x)`. Built with `transport83`.
- `infra_83_bm_tr_strong_general` (sorry): that arrow is componentwise strong.
- `infra_83_bm_tr_dd_general` (sorry): it preserves the distinguished data.
- `infra_83_bm_tr_comm_general` (sorry): `G ∘ toLH ∘ incl = toL ∘ incl ∘ toA` on vertices.
- `infra_83_bm_toA_general` is proved from the four. Edges: each stub → `infra_83_bm_toA_general`.
- REPAIR OF STUB DECOMPOSITION: `hSL : DDFixedAt DD SL.pres SL.ft` (aec.tex 2103; the hypothesis of `infra_83_evaluate_on_H_general`) is added to the data stub, to `infra_83_bm_toA_general`, to `infra_83_ba_match_general`, and to `infra_83_bounded_arity_isolation_general`. `infra_83_values_general` already has it from `infra_83_samples_language_general` and passes it on. No other hypothesis.

### infra_83_bm_tr_arrow_general proved (Dec 9)
English 3382: "The host-order embedding identifies u with u_* and embeds X_H into X." English 2103: "Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ." `W.template.onOrder φ` is that arrow of the presentations. `conjugate83` reads it through `eX` and `eY`; `transport83` is the same reading on one side of a doubled arrow (`restrictSide83`).
- REPAIR OF STUB DECOMPOSITION (not of the paper): the identifications are isomorphisms of systems, so they commute with the specified maps. aec.tex 3364: "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)." aec.tex 3341: "choose a pair X = F(J)". aec.tex 3343: "L = F(J + W)". The arrow theorem takes `hX` and `hY`. `Template83G` gains `genX_edge` and `genL_edge`, filled in `infra_83_eval_template_general` by `Charts83G.eXo_edge` and `eLo_edge`. The sample side is the existing `Sample83G.eJ_edge` and `eL_edge`. `infra_83_bm_toA_general` passes those four; no new hypothesis on `ba_match`.

### infra_83_bm_tr_strong_general proved (Dec 9)
English 3368-3370: "Since arrows of C are componentwise, these are underlying arrows." A system arrow is componentwise strong (`SystemArrow.onVertex_strong`). interpretation: the vertex LS witnesses are the strongness of `X_H → Y_H → L_H` and of maps induced by order embeddings of `H`. The host-order arrow is induced by an order embedding of the chart, and its strongness is the system-arrow field, so `hLS` is not consulted. It stays in the statement because the assembly passes it.

### infra_83_bm_tr_comm_general proved (Dec 9)
English 3382: "The host-order embedding identifies u with u_* and embeds X_H into X." On generators, `genXL` and `Sample83G.overX` are the two inclusions. `genX` is bijective, so the square on generators is the square on every element. Naturality is `onOrder_comp` together with `lexSumEmb83_left`: the left inclusion of `J_H` followed by `lexSumEmb83 φJ φW` is `φJ` followed by the left inclusion of `J`. Helper only; not a board node.

### Handoff (Dec 9, after b4a5442b)
- Commits: `92e9abe8` split `infra_83_bm_toA_general` into the four stubs and threaded `hSL`; `5f57e9de` proved `infra_83_bm_tr_arrow_general`; `1cfc6f40` proved `infra_83_bm_tr_strong_general`; `b4a5442b` proved `infra_83_bm_tr_comm_general`. Axioms of the three proved stubs are `propext`, `Classical.choice`, `Quot.sound`. Board sorry count 43. Board check 0 problems. `infra_83_bm_toA_general` stays blocked on `infra_83_bm_tr_dd_general`.
- `infra_83_bm_tr_arrow_general`: a chart embedding `φ` induces a system arrow of the presentations, read through edge-commuting identifications `eX`, `eY`, with `f (eX x) = eY (F(φ) x)`. `conjugate83` is that reading; `transport83` is `conjugate83` on one side of a doubled arrow.
- `infra_83_bm_tr_strong_general`: a system arrow is componentwise strong (`SystemArrow.onVertex_strong`).
- `infra_83_bm_tr_comm_general`: `G ∘ toLH ∘ incl = toL ∘ incl ∘ toA` on vertices.
- REPAIR OF STUB DECOMPOSITION already recorded: `hSL` (aec.tex 2103 "Fixed distinguished data are included in this request"); `hX`/`hY` and `Template83G.genX_edge`/`genL_edge` (aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"; aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)").
- interpretation already recorded: `hLS` is not used by the strongness lemma.
- `infra_83_bm_tr_dd_general` is still `sorry`. The statement is too strong to prove: `DDFixedAt` describes only the data of `SL.pres.pres`, and `preserves_of_fixed` needs both objects to be those presentations and the arrow to fix `N.e (ft.term j)`. A 0-ary term is fixed by substitution (`FiniteSupport.realize_map`, `FixedTerms.eq_term`: the position list is empty). The call site cannot yet say that the data of `D.X`, `D.LH`, `E.Sm.M.X`, and `E.Sm.L` are those terms through `genX`, `genL`, `eJ`, and `eL`. In the canonical template, `X = Xo = N.pres` and `genX = eXo = N.e` (and the same for `L`). In `infra_83_samples_high_general`, `L = N.pres` and `eL = N.e`, but `eJ v = equivOfBijective (e.onVertex v) ∘ N.e` for a permitted isomorphism `e : N.pres J → M.X` that is not stored on `Sample83G`. `Sample83G` has no `DistinguishedData` parameter.
- Plan for the data stub, still REPAIR OF STUB DECOMPOSITION (aec.tex 2103, 3364, 3341, 3343): change `infra_83_bm_tr_dd_general` so it takes `hfixX` and `hfixY`, each an equivalence `DD.idx ≃ SL.ft.ι` for one label family from `hSL`, with `DD.dat i = ⟨ft.vtx, e (realize (ft.term))⟩`. Prove `DD.Preserves` as in `preserves_of_fixed`, using `realize_map` on the empty list. Discharge the template side by fields `ddGenX` and `ddGenL` of `Template83G`, filled in `infra_83_eval_template_general` from `hSL`. Discharge the sample side where the sample is built: for `L`, from `hSL` directly; for `X`, transport the `hSL` clause along the permitted iso `e` (`Section8Arrows`) and rewrite by `eJ = e ∘ N.e`. Store those two clauses on the witness `ba_match` already unpacks (`ExpWit83`), not by adding `DD` as a parameter of `Sample83G`. Pass them into `toA`. Do not add a hypothesis that construction cannot fill.

### infra_83_bm_tr_dd_general restated (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 2103: "Fixed distinguished data are included in this request." aec.tex 3341: "choose a pair X = F(J)". aec.tex 3343: "L = F(J + W)". aec.tex 3364: "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)."
- `DDHostClause`: `σ : DD.idx ≃ ft.ι` with `DD.lab i = label (σ i)` and `DD.dat i = ⟨ft.vtx, e (realize (ft.term))⟩`. Fix (after dc0bdd0c): `DDHostClause` took `∃ N hfix`, so the clauses on `X` and `Y` could read labels through different functions and `DistinguishedData.Preserves` (`lab Y (σ i) = lab X i`) was unprovable. The label function is now a parameter; uses pass `hSL.choose`; `ExpWit83` stores one `lab` field, set to `hSL.choose` by `ofExpands`.

### infra_83_bm_tr_dd_general proved (Dec 9)
English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this request." A fixed datum is a 0-ary label, so substitution along an order embedding fixes it (`FiniteSupport.realize_map` on the empty position list; `FixedTerms.eq_term`). The index bijection is `σY.symm ∘ σX`. Both clauses read labels through `hSL.choose`, so `lab Y (σ i) = lab X i`. The data equation is `hf` together with that substitution. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_bm_toA_general` is sorry-free: its four pieces are proved.

### infra_83_eval_ddgen_general proved (Dec 9)
English (aec.tex 3364): "X_H = F(J_H), ... L_H = F(J_H + W_H)." In the canonical template `Xo` is `SL.pres` at the chart order `Ch 0` and `eXo` is `N.e` (and `Lo`, `eLo` at `Ch 0 ⊕ₗ Ch 2`). `DDHostClause` is then `hSL.choose_spec` at that order. Axioms the standard three.

### infra_83_bm_sample_dd_general still sorry (Dec 9)
The statement quantifies over an arbitrary `Sample83G`. `hSL` names the data of `SL.pres` only. A bare sample does not record `L = SL.pres (J ⊕ₗ W)` with `eL = N.e`, nor a permitted isomorphism `e : SL.pres J → M.X` with `eJ = e ∘ N.e` (`Section8Arrows`). Those identifications are present in `infra_83_samples_high_general`, not on `Sample83G`. The clause cannot be filled until the statement asks for them. Sorry left in place; no statement change in this fill.

### Handoff (Dec 9, after 35f978d7)
- `f122fa7e`: `DDHostClause` takes a label parameter; uses pass `hSL.choose`; `ExpWit83.lab` is set to `hSL.choose` by `ofExpands`. Sorry count unchanged at 45.
- `26d40e3b`: `infra_83_bm_tr_dd_general` proved (standard axioms). `infra_83_bm_toA_general` is sorry-free and done. Sorry count 44.
- `35f978d7`: `infra_83_eval_ddgen_general` proved from `hSL.choose_spec` on the chart orders. `infra_83_eval_template_general` and `infra_83_evaluate_on_H_general` are done. Sorry count 43. Board check 0 problems.
- Labelled repair, unchanged: aec.tex 2103 "Fixed distinguished data are included in this request"; aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)"; aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)".
- Superseded next leaf: `infra_83_bm_sample_dd_general` was deleted; the clause moved to `SampleLang83G.expandsDD` / `infra_83_sample_dd_host_general`.
- `infra_83_bm_tr_dd_general` is proved (`26d40e3b`); it takes `hfixX` and `hfixY` through `hSL.choose`.
- `Template83G.ddGenX` / `ddGenL` hold the template clauses. `infra_83_eval_ddgen_general` is proved (`35f978d7`) and supplies them in `infra_83_eval_template_general`. In the canonical template `X = Xo = N.pres` and `genX = eXo = N.e` (and the same for `L`).
- `ExpWit83` has `ddX` and `ddL` (not a `DD` parameter of `Sample83G`) and one `lab` field. `ofExpands` takes `hSL` and `Adm`, and reads the clauses from `expandsDD`.
- `infra_83_bm_toA_general` passes `D.ddGenX` with `E.ddX`, and `D.ddGenL` with `E.ddL`. `infra_83_ba_match_general` passes `hSL` into `ofExpands`. No new hypothesis is left undischarged.
- Next leaf after the data stub: `infra_83_bm_elem_general` (aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"; 3382 "The host-order embedding identifies u with u_*"). Proposed split, one statement each, edges into `infra_83_bm_elem_general`: (1) an entry supported in `s` with `2|s| ≤ N` is a term over the bundle of `s` (`occTerm`, `vtxH`), and the same term in the sample is an occurrence of `Y` (`ExpWit83.vtx`, `B.tv`); (2) the `J_H + W_H` representation of the entry (`repLH`) is sent by `lexSumEmb83 φJ φW` to the representation of that occurrence (`ExpWit83.repL`, `BMChartMatch83`; aec.tex 3374 "the positions representing u in J_H + W_H"); (3) `G` carries `toLH y` to `toL` of that occurrence, from `hGdef` and `realize_map` along the chart embedding.

### Samples carry the fixed data from their construction (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 2103: "Fixed distinguished data are included in this request." aec.tex 3341-3343: "At arbitrarily high closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y all-dominated over X + b. ... L = F(J + W)."
- In `infra_83_samples_high_general`, `L = TT.N.pres (stripAppend J Wo)` and `eL = TT.N.e`. `M.X` is not the presentation: `hex` returns a permitted bijective arrow `e : TT.N.pres J → M.X` (`infra_82_exists_eligible`), and `eJ = equivOfBijective (e.onVertex) ∘ TT.N.e`. `Section8Arrows` makes that arrow preserve the data. `infra_83_sample_expansion_general` sets `SL.pres := N`, the same presentation (`SampleLang83G.mk ... N ...`).
- `SampleLangData83G.ExpandsBy` is the body of `Expands` after `∃ Sm`; `Expands` is `∃ μ ∈ R, ∃ Sm, ExpandsBy`.
- `SampleLang83G.expandsDD` is the fixed-data clause for the sample that witnesses an admissible structure. `infra_83_sample_dd_host_general` (sorry) supplies it. Deleted `infra_83_bm_sample_dd_general`: it quantified over an arbitrary `Sample83G`, and an automorphism of `X` moving a distinguished entry is a counterexample.

### Samples are presented by N (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3341: "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)". aec.tex 3343: "L = F(J + W)". aec.tex 2103: "Fixed distinguished data are included in this request."
- `Sample83G.PresBy N`: `eJ` is an arrow of `W` applied to `N.e` on `J`, and `eL` is an arrow of `W` applied to `N.e` on `J ⊕ₗ W`. No distinguished data.
- `infra_83_samples_high_general` proves `Sm.PresBy TT.N`: `e` is the permitted bijection `N.pres J → M.X`, and `eL` is `N.e` so the `L` arrow is the identity (`W.isStructIso_refl`). The hypothesis `hS` of `infra_83_sample_expansion_general` carries the same conjunct.
- `Adm` is now `(∃ Sm, ExpandsBy ∧ PresBy N) ∧ DDEval`. `expands` forgets `PresBy`. `expandsDD` takes `Section8Arrows W DD`. `ofExpands` and `ba_match` pass `harr`. `infra_83_sample_dd_host_general` takes that arrow hypothesis and a `PresBy` witness. Body still `sorry`.

### infra_83_sample_dd_host_general fill attempted (Dec 9)
The setup is the one in `infra_83_eval_ddgen_general`: `hSL.choose_spec` at `J` (and at `J ⊕ₗ W`) plus `Section8Arrows` giving `DD.Preserves e`. Labels match. The data goal reduces to an index identity `(σY.symm.trans σX) (σY j) = σX j`. After `Equiv.trans_apply` the two sides are `σX (σY.symm (σY (σY.symm i)))` and `σX (σY.symm i)`, and `Equiv.symm_apply_apply` does not make them definitionally equal, so `rfl` fails. Sorry restored.

### Handoff (Dec 9, after 0b6dac1d)
- `0b6dac1d`: `Sample83G.PresBy` (DD-free). Proved for the samples from `infra_83_samples_high_general` (`e` permitted on `J`, identity on `L = N.pres (J ⊕ₗ W)`). `Adm` carries `PresBy`. `expandsDD` and `infra_83_sample_dd_host_general` take `Section8Arrows`. Sorry count 43. Board check 0 problems.
- Fill of `infra_83_sample_dd_host_general` stopped on the index identity above. Sorry restored.
- Quotes: aec.tex 2103 "Fixed distinguished data are included in this request."; aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)".
- Next leaf: close that index step (or avoid `σ.trans` by stating the clause on `σY j`), then `infra_83_bm_elem_general`.

### infra_83_sample_dd_host_general still sorry (Dec 9)
`expandsDD` asks the clause for every `M` with `Adm M`. For the constructed language, `Adm` is `Expands ∧ DDEval`, and `Expands` is some `Sample83G`, not necessarily the one built in `infra_83_samples_high_general`. That construction does have the shape the fill needs: `L = TT.N.pres (stripAppend J Wo)`, `eL = TT.N.e`, and `eJ v = equivOfBijective (e.onVertex v) ∘ TT.N.e` where `e : TT.N.pres J → M.X` is permitted and bijective (`infra_82_exists_eligible`), so `Section8Arrows` gives `DD.Preserves e`. `hSL.choose_spec` is then the clause for `L`, and the `X` clause is that data pushed along `e`. An arbitrary proof of `Expands` does not carry `e`. Sorry left in place.

### Handoff (Dec 9, after 44b0e4f7)
- `44b0e4f7`: `ExpandsBy` factors `Expands`; `SampleLang83G.expandsDD` holds the fixed-data clauses; `infra_83_sample_dd_host_general` is the sorry that fills the field; `infra_83_bm_sample_dd_general` is deleted. Sorry count 43. Board check 0 problems. `infra_83_sample_expansion_general` is blocked on the new stub.
- Earlier fills still stand: `26d40e3b` proved `infra_83_bm_tr_dd_general` and closed `infra_83_bm_toA_general`; `35f978d7` proved `infra_83_eval_ddgen_general`.
- Quotes: aec.tex 2103 "Fixed distinguished data are included in this request."; aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)".
- Next leaf: extend the sample construction's returned data with the permitted arrow `e` (or the two `DDHostClause`s proved there) and consume that in `infra_83_sample_dd_host_general`. Then `infra_83_bm_elem_general` (aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"), proposed three-way split already recorded above.

### Dead-code cleanup (2026-12-09)
Baseline warm `lake build` after touching `AEC/Section8/DDFixed.lean`: **4.7 s** real (`/tmp/aec_build_before.txt`). Reachability: `scratch/reach.lean` + `scratch/reach_roots_gen.py` → `scratch/reach.out` (19 `FILE_DEAD` whole files; Section1–3 paper-definition false positives kept per CLEANUP-PROMPT).

- `AEC/Section8/infra_82_mark_type_auto.lean`: removed `infra_82_mark_type_auto` (general `SystemShape`; superseded by `infra_82_mark_type_auto_single` in `PairOrbitSingle.lean`). Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section7/infra_72_marginal_sequence.lean`: removed short marginal approximation-sequence API (superseded by `infra_72_marginal_sequence_long` used in `infra_72_tied_step_at_level`). Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section8/HullExtract83Section2.lean`: removed Section-2 color-tower reuse check (`infra_83_color_tower_section2`); board node and edges dropped. Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section8/Lemma83PairDemand.lean`: removed R4 saturation-demand layer (`infra_83_saturation_demand`); mark-aware version lives in `Lemma83PairDemandM.lean`. Board node dropped. Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section8/LabRepHull83.lean`: removed sample hull = chart theorems (`infra_83_sample_X_hull_eq_FJ`, `infra_83_sample_Y_hull_eq_FZ`); unused import dropped from `Lemma83SampleLike.lean`. Board nodes dropped. Unreachable from all board nodes and paper results (`scratch/reach.lean`).

**Import trim (`lake shake`, PART 3):** not applied yet. Dry-run on `AEC` wants explicit transitive imports (including many Mathlib tactic modules) on most files; applying only the 27 “remove-only” lines from `scratch/reach.out` broke `CutBalance` / `infra_61s_profile_card` (reverted). Next step: `lake shake --fix` with `--keep-implied --keep-public` in small module subtrees, or hand-trim imports per file with a full rebuild after each batch.

**Build time:** warm `lake build` after cleanup **~4.5 s** real (`/tmp/aec_build_after.txt`) vs baseline **~4.7 s** (`/tmp/aec_build_before.txt`). Five whole files removed from `AEC.lean`; four obsolete board nodes dropped (`done` 1643 → 1639). Remaining `FILE_DEAD` entries in `scratch/reach.out` are mostly Section1–3 paper definitions (kept) plus larger Section4–6 modules left for a later pass with paper-docstring verification.

- **Lemma83PieceMatch.lean pruned:** removed **55** declaration blocks unreachable from the bounded-list stage pipeline (`Lemma83Stages12` → `Lemma83ListStages`) after same-file dependency closure (`scratch/piecematch_downstream_live.lean`; global board reach would have kept almost the whole file). Dropped **53** obsolete done board nodes. **Kept:** `Template83Data`, `Template83`, `PieceSupport83`, `subM83`, `subSystem83`, `infra_83_piece_for_list`, `infra_83_piece_matches_bounded_along`, `infra_83_one_match_of_piece`, `infra_83_toA_arrow`, `infra_83_sample_toA`, `infra_83_sgt_of_piece_cospan`, `infra_83_gY_strong_of_FZ`, `infra_83_eligible_list_data`, `infra_83_pair_template_clauses_small`, `ListPieceTail83`, `ListPieceData83`, `infra_83_full_single_of_template_list_piece_data`, plus internal helpers (list/template assembly, dominated-at chain for `embed_of_lists`, arrow-of-cover lemmas). `infra_83_toA_arrow` kept for the `infra_83_bm_toA_general` handoff. Build time `lake build AEC.Section8.Lemma83PieceMatch` after `touch`: **~4.8 s** → **~5.4 s** warm (4034 → 1795 lines).

### infra_83_sample_dd_host_general proved (Dec 9)
English (aec.tex 3341): "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)". English (aec.tex 3343): "L = F(J + W)". English (aec.tex 2103): "Fixed distinguished data are included in this request." `PresBy` gives the permitted arrows; `hSL.choose_spec` and `DD.Preserves` give the two clauses. The index step is `Equiv.apply_symm_apply` on the inner round-trip (`σY (σY.symm i) = i`), closed by `simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]`. Axioms `propext`, `Classical.choice`, `Quot.sound`.
`infra_83_sample_expansion_general` is sorry-free: axioms `propext`, `Classical.choice`, `Quot.sound`. With it, `infra_83_samples_language_general`, `infra_83_eval_template_general`, `infra_83_evaluate_on_H_general`, `infra_83_eval_dd_general`, and `infra_83_eval_dd_incl_general` are done. Sorry count 42.

### infra_83_bm_elem_general pre-split (Dec 9)
aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3374: "the positions representing u in J_H + W_H." aec.tex 3382: "The host-order embedding identifies u with u_*."
- `infra_83_bm_elem_term_general` (sorry): an entry supported in `s` with `2|s| ≤ N` is a term over the bundle of `s` (`occTerm`, `tH`), and the same term in the sample is an occurrence of `Y` (`ExpWit83.vtx`, `B.tv`).
- `infra_83_bm_elem_rep_general` (sorry): the `J_H + W_H` representation of the entry (`repLH`) is sent by `lexSumEmb83 φJ φW` to the representation of that occurrence (`ExpWit83.repL`, `BMChartMatch83`).
- `infra_83_bm_elem_arrow_general` (sorry): `G` carries `toLH y` to `toL` of that occurrence (`hGdef`, `realize_map`).
- `infra_83_bm_elem_general` is proved from the three. Its statement is unchanged. Edges: each stub → `infra_83_bm_elem_general`.

### infra_83_bm_elem_arrow_general proved (Dec 9)
English (aec.tex 3382): "The host-order embedding identifies u with u_*." `hGdef` reads `G` as substitution along `lexSumEmb83 φJ φW`. `realize_map` commutes that substitution with realization, and the two equations from `infra_83_bm_elem_rep_general` identify `toLH y` with `genL (realize u)` and `toL ys` with `eL (realize (image u))`. The round-trips are `Equiv.apply_symm_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_term_general pre-split (Dec 9)
aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3377: "Take an actual sample homogeneous at these arities, with a horizontal index set containing an order copy of H."
- `infra_83_bm_elem_term_exists_general` (sorry): from `InSupp83` and `2|s| ≤ N`, the entry is a term over the bundle of `s` (`occTerm`, read by `tH`).
- `infra_83_bm_elem_term_transfer_general` (sorry): one fact for both the vertex sort and equality of terms. Any formula over the bundle of `s` holds in the evaluation iff it holds in the sample (`BMSample83.transfer`). `vtxH` plus `ExpWit83.vtx` is the vertex formula; `t = t'` is the equality formula.
- `infra_83_bm_elem_term_general` is proved from the two. Its statement is unchanged. Edges: each stub → `infra_83_bm_elem_term_general`.

### infra_83_bm_elem_term_transfer_general proved (Dec 9)
English (aec.tex 3377-3378): "Take an actual sample homogeneous at these arities... The specified positions match those representing an actual tuple u_* ∈ Y." `2|s| ≤ N` gives `|s| ≤ N`, and `BMSample83.transfer` is the equivalence for every formula over the bundle. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_rep_general pre-split (Dec 9)
aec.tex 3374: "the positions representing u in J_H + W_H." aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3382: "The host-order embedding identifies u with u_*."
- `infra_83_bm_elem_rep_host_general` (sorry): `repLH` for the entry. The tag, the coordinates, and `realize u = genL⁻¹ (toLH y)`.
- `infra_83_bm_elem_rep_image_general` (sorry): that term, sent by `lexSumEmb83 φJ φW`, realizes to `eL⁻¹ (toL ys)`. The hypotheses are the `repLH` data, `BMChartMatch83`, and `ht`/`hys`.
- `infra_83_bm_elem_rep_general` is proved from the two. Its statement is unchanged. Edges: each stub → `infra_83_bm_elem_rep_general`. The image conjunct is the long half, so the fill is the split rather than one proof.

### infra_83_bm_elem_rep_host_general proved (Dec 9)
English (aec.tex 3374): "the positions representing u in J_H + W_H." This is the field `Template83G.repLH`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_rep_image_general pre-split (Dec 9)
aec.tex 3374: "the positions representing u in J_H + W_H." aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3382: "The host-order embedding identifies u with u_*."
- `infra_83_bm_elem_rep_label_general` (sorry): the representation tag of the entry transfers along `t` to `E.occ ⟨y.1, ys⟩`, so `u.label = t'.label` by the uniqueness clause of `ExpWit83.repL`.
- `infra_83_bm_elem_rep_coord_general` (sorry): stated after `u.label = t'.label`, with `Fin.cast` along `hlab.symm`, so `SupportTerm.ext_of_label_eq` applies. Each coordinate, as `coord 2 k` applied to `t`, is a chart position; `BMChartMatch83` and `cL_inj` send it to `lexSumEmb83 φJ φW`.
- `infra_83_bm_elem_rep_image_general` is proved from the two: the pushed term equals `t'`, and `t'.realize` is `eL⁻¹ (toL ys)`. Statement unchanged. Edges into `infra_83_bm_elem_rep_image_general`.

### infra_83_bm_elem_rep_label_general proved (Dec 9)
English (aec.tex 3374, 3378): the representation tag of `occH y` is `u.label`. `ht` reads that as the term `t`, `infra_83_bm_elem_term_transfer_general` carries the tag formula to `B.tv s t`, and `hys` turns that into `E.occ ⟨y.1, ys⟩`. Uniqueness in `ExpWit83.repL` gives `u.label = t'.label`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_rep_coord_general proved (Dec 9)
English (aec.tex 3374, 3378, 3382): each coordinate is `coord 2 k` applied to `t`. In the evaluation that is the chart position `u.pos k` (`hco`). `BMChartMatch83` sends an `inl` position through `cJ` and `cL_inl`, and an `inr` position directly, to `B.tv` of that coordinate term. Realization of `coord` and `hys` turn `B.tv` into `E.cL (t'.pos k)`, and `E.cL_inj` gives the position. Stated with `Fin.cast` along `hlab.symm`. Axioms `propext`, `Classical.choice`, `Quot.sound`. With the label lemma, `infra_83_bm_elem_rep_image_general`, `infra_83_bm_elem_rep_general`, and `infra_83_bm_elem_general` are sorry-free (axioms `propext`, `Classical.choice`, `Quot.sound`).

### infra_83_bm_img_general pre-split (Dec 9)
aec.tex 3383: "The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching." aec.tex 3376: "The positions representing r_i(u) in J_H ... require only the additional index i."
No existing lemma turns `InSupp83` on `Sum.inl` into `InSupp83` on `Sum.inr` along `incl` (grep of `InSupp83` in `AEC/Section8`).
- `infra_83_insupp_incl_general` (sorry): support of `x` on the `X_H` presentation gives support of `(incl).onVertex x` on the `Y_H` presentation, same finite suborder.
- `infra_83_bm_img_sample_general` (sorry): the `Y_H` occurrence of `r_i(y)` is `retFn` at index `i` applied to a term for `y`, and in the sample that term is `r_(jdx i)(y_*)`.
- `infra_83_bm_img_general` is proved from the two, `retSupp`, `infra_83_bm_elem_general`, `hcomm`, and injectivity of `toL.onVertex` and `M.incl.onVertex` (`Language.Embedding`). Statement unchanged. No third stub. Edges into `infra_83_bm_img_general`.

### infra_83_insupp_incl_general proved (Dec 9)
English (aec.tex 3376, 3383): the inclusion `X_H → Y_H` is the specified edge of the presentation (`hpres`), and `onOrder` commutes with that edge. A supported element of `F(J)` therefore stays supported, on the same finite suborder, after the inclusion into `F(Z)`. The round-trip is `Language.Equiv.apply_symm_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_img_sample_general proved (Dec 9)
English (aec.tex 3376, 3383): `hretEval` says the `Y_H` occurrence of `r_i(y)` is `retFn` at the inserted index `i` applied to a term for `y`. Relabeling that term from `s` to `insert i s` does not change its value. In the sample, the new variable is `E.ix (jdx i)` by `hjdx`, the lifted term is `E.occ ⟨y.1, ys⟩` by `hys`, and `ExpWit83.retEval` is the actual retraction. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_bm_img_general` is sorry-free (same three axioms). `infra_83_ba_match_general` was blocked only on this image lemma, so it is done.

### Handoff (Dec 9, after 01ee1b72)
- `76c4aa12`: pre-split `infra_83_bm_img_general`. No existing `InSupp83` lemma carries support along `incl`, so `infra_83_insupp_incl_general` is that fact and `infra_83_bm_img_sample_general` is the `retFn` / `retEval` identity. The parent is proved from them, `retSupp`, `infra_83_bm_elem_general`, `hcomm`, and `Language.Embedding` injectivity of `toL` and `M.incl`. Statement unchanged. No third stub.
- `3e331a4e`: inclusion-support proved from `hpres` and `onOrder.comm`. Round-trip `Language.Equiv.apply_symm_apply`. Axioms the standard three.
- `01ee1b72`: sample retraction proved. Axioms the standard three. `infra_83_bm_img_general` and `infra_83_ba_match_general` are sorry-free and done.
- Sorry count 40. Done 1604. Board check 0 problems.
- Quotes: aec.tex 3383 "The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching"; aec.tex 3376 "The positions representing r_i(u) in J_H ... require only the additional index i."
- Next leaf: `infra_83_ba_mark_general` (now column 1; aec.tex 3379 "The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}"). It produces `realEq : bIdx ≃ assign.idx` and `SameGaloisType` of the mark tuple with `P.assign`.

### Handoff (Dec 9, after 642ab767)
- `c0069dba`: pre-split `infra_83_bm_elem_rep_image_general` into `infra_83_bm_elem_rep_label_general` and `infra_83_bm_elem_rep_coord_general`. The coordinate equality is stated after `u.label = t'.label`, with `Fin.cast` along `hlab.symm`, so `SupportTerm.ext_of_label_eq` applies. Statement of the image lemma unchanged. Edges into it.
- `b0ba3679`: label proved. The tag of `occH y` transfers along `t` by `infra_83_bm_elem_term_transfer_general`; `hys` and the uniqueness clause of `ExpWit83.repL` give `u.label = t'.label`. Axioms the standard three.
- `642ab767`: coordinates proved. `coord 2 k` applied to `t` is the chart position; `BMChartMatch83` (`cL_inl` on the left summand) and `E.cL_inj` send it along `lexSumEmb83 φJ φW`. Axioms the standard three. `infra_83_bm_elem_rep_image_general`, `infra_83_bm_elem_rep_general`, and `infra_83_bm_elem_general` are sorry-free and done.
- Sorry count 41. Done 1600. Board check 0 problems.
- Quotes: aec.tex 3374 "the positions representing u in J_H + W_H"; aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"; aec.tex 3382 "The host-order embedding identifies u with u_*."
- Next leaf: `infra_83_bm_img_general` (column 1; aec.tex 3383 "The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching"). Plan: (1) `retSupp` puts `r_i(y)` in `insert i s`, and `2(|s|+1) ≤ N` bounds that support; (2) `hretEval` and `ExpWit83.retEval`, with `hjdx`, say the sample retraction of `ys` is the transferred `retFn` term; (3) `infra_83_bm_elem_general` on that entry plus `hcomm` puts the retraction in the image of `toA`. `infra_83_ba_mark_general` is column 2.

### Handoff (Dec 9, after a1abdb6a)
- `bcbdfd4c`: pre-split `infra_83_bm_elem_term_general` into `infra_83_bm_elem_term_exists_general` and one transfer lemma `infra_83_bm_elem_term_transfer_general` (the vertex sort and equality of terms are the same fact: any formula over the bundle of `s` transfers). Statement unchanged. Edges into `infra_83_bm_elem_term_general`.
- `bc70eb64`: transfer proved from `BMSample83.transfer` (`2|s| ≤ N` gives `|s| ≤ N`). Axioms the standard three.
- `abcce4ad`: existence proved from `Template83G.occTerm` (`tH` is that term in the evaluation). Axioms the standard three. `infra_83_bm_elem_term_general` is sorry-free and done.
- `84aef27f`: pre-split `infra_83_bm_elem_rep_general`. The second conjunct is the long half. `infra_83_bm_elem_rep_host_general` is `repLH`; `infra_83_bm_elem_rep_image_general` pushes that term along `lexSumEmb83 φJ φW`. Statement unchanged. Edges into `infra_83_bm_elem_rep_general`.
- `a1abdb6a`: host conjunct proved by `exact D.repLH`. Axioms the standard three.
- Sorry count 42. Done 1595. Board check 0 problems. `infra_83_bm_elem_rep_general` and `infra_83_bm_elem_general` stay provisional on `infra_83_bm_elem_rep_image_general`.
- Quotes: aec.tex 3374 "the positions representing u in J_H + W_H"; aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"; aec.tex 3382 "The host-order embedding identifies u with u_*."
- Next leaf: `infra_83_bm_elem_rep_image_general`. Plan: transfer `repTag` and `coord` along `ht`/`hys` by `infra_83_bm_elem_term_transfer_general`; the coordinates are chart positions, sent by `BMChartMatch83`; `ExpWit83.repL` has a unique label and those coordinates, so the image term is that representation and `realize` matches `eL⁻¹ (toL ys)`.

### infra_83_bm_elem_term_exists_general proved (Dec 9)
English (aec.tex 3378): "The specified positions match those representing an actual tuple u_* ∈ Y." `Template83G.occTerm` supplies the term over the bundle of `s`, and `EvalCol83G.tH` is that term read in the evaluation. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_bm_elem_term_general` is then sorry-free.

### Handoff (Dec 9, after 9656484a)
- `1e38f95a`: `infra_83_sample_dd_host_general` proved. The index step is `Equiv.apply_symm_apply` (with `Equiv.symm_apply_apply` on the transported index), closed by `simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]`. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_sample_expansion_general` is sorry-free, same three axioms. `infra_83_samples_language_general`, `infra_83_eval_template_general`, `infra_83_evaluate_on_H_general`, `infra_83_eval_dd_general`, and `infra_83_eval_dd_incl_general` are done.
- `a1964b1d`: pre-split of `infra_83_bm_elem_general`. The statement is unchanged. Three sorry stubs, edges into `infra_83_bm_elem_general`: `infra_83_bm_elem_term_general` (aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"), `infra_83_bm_elem_rep_general` (aec.tex 3374 "the positions representing u in J_H + W_H"), `infra_83_bm_elem_arrow_general` (aec.tex 3382 "The host-order embedding identifies u with u_*"). No REPAIR OF STUB DECOMPOSITION: the parent statement did not change.
- `9656484a`: `infra_83_bm_elem_arrow_general` proved from `hGdef` and `realize_map`, using the representation equations. Axioms the standard three.
- Sorry count 43. Board check 0 problems. Done 1591. `infra_83_bm_elem_general` is provisional on the two remaining stubs.
- Quotes: aec.tex 2103 "Fixed distinguished data are included in this request."; aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)".
- Next leaf: `infra_83_bm_elem_term_general` (occTerm, vtxH, transfer of the term through `B.tv` and `ExpWit83.vtx`). Then `infra_83_bm_elem_rep_general` (repLH, ExpWit83.repL, BMChartMatch83).

### ba_mark route (Dec 9)
aec.tex 3379: "The host-order embedding identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}." aec.tex 3303 (Definition 8.1): "for every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."

(1) `SameGaloisType t1 t2 e1 e2` (`AEC/Section6/TupleOver.lean`) is an amalgam over the common base. It asks for an eligible object `top` and two permitted arrows `f1`, `f2` from the two hosts into `top` such that `f1 ∘ incl1 = f2 ∘ incl2` on every vertex, and such that `f1` and `f2` carry corresponding tuple entries to the same occurrence of `top` (indices matched by `e1`, `e2`). For `infra_83_ba_mark_general` the two tuples are `asTuple (D.incl) (D.b)`, the mark of `Y_H` over `X_H`, and `P.assign (D.X I hI)`, the prescribed type `p_{X_H}`.

(2) The sample half is `MarkedPair.realizes` (`AEC/Section8/MarkedPair.lean`): a marked pair stores `SameGaloisType (asTuple incl b) (P.assign X) realEq refl`. `Sample83G.M` is such a pair. Grep of `assign` in `infra_83_samples*.lean` and `BAMatch83.lean` finds nothing; the fact is on the pair, not on the expansion. `StationaryPrescription.TiedAlongGeneral` (`AEC/Section8/TiedAlongGeneral.lean`) then says that for a permitted arrow `f`, `SameGaloisType (P.assign X) ((P.assign Y).restrict f) (arity X ≃ arity Y) refl`. Applied to `toA : X_H → sample X` from `infra_83_bm_toA_general`, that is "u_* realizes p_{X_H} over toA(X_H)", once the sample's `realizes` is restricted along `toA` (`TupleOver.restrict` in `AEC/Section6/FreeExtension.lean`; symmetry and `SameGaloisType.trans_via` exist).

(3) Nothing supplies `tp(b / X_H) = tp(u_* / toA(X_H))`.
- `D.VertexLS` and aec.tex 3373 "Each witness model is an isomorphic copy of its sample model" are the finite vertex LS models used to prove `X_H → Y_H → L_H` componentwise strong. They are not an arrow of a model containing all of `X_H` and the mark.
- `markSupp` and `hmarkC`: the mark is a closed constant (`markC`), so it lies in the value on every nonempty finite suborder. That places the entries; it does not identify their type over the whole of `X_H` with a sample mark.
- `hmark`: an order embedding of `H` carries the mark to the mark. Naturality between index orders, not a comparison with the sample along `toA`.
- `infra_82_mixed_preserve_lift_mark` is tied freeness of a mark along a `MarkedArrow` between two `MarkedPair`s. `(X_H, Y_H, b)` becomes a `MarkedPair` only in `Template83G.val`, which chooses `realEq` from `BoundedArity`, whose first conjunct is this theorem.
- Grep of `SameGaloisType` with `mark` or `asTuple` in `AEC/Section8` finds no lemma identifying `asTuple D.incl D.b` with a sample tuple. The homogeneous data kept on `Hull83.ColorSample` are colors of finite tuples, not `MarkedPair.realizes`.

### ba_mark route, retracted gap (Dec 9) — INTERPRETATION
The gap note above is retracted. 3379 "The host-order embedding identifies u with u_*" is read as the permitted arrow `G : L_H → Sm.L` from `infra_83_bm_toA_general` (3378 "Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders"). Not a repair of the English proof.
- `infra_galois_transport_permitted` (sorry, Section 7): a permitted arrow of the host preserves the Galois type over the base. No such lemma existed (`infra_82_mark_ext_general` is only for a `MarkedArrow`).
- `infra_83_ba_mark_locate_general` (sorry): `G` sends each `markC` entry of `Y_H` to `toL` of the sample mark.
- `infra_83_ba_mark_transport_general` (sorry): along `toLH`, `G`, and `toL`, with `hcomm` and the location, `tp(b / X_H) = tp(u_* / toA(X_H))`.
- `infra_83_ba_mark_sample_general` (sorry): `MarkedPair.realizes` of the sample, reindexed by `σ` and restricted along `toA`.
- `infra_83_ba_mark_join_general` (sorry): the composite. `SameGaloisType.trans_via` is one-vertex; `infra_79s_trans_at` needs amalgamation at the sample level, which the hypotheses do not give.
- `realEq` is the one-liner `hmarkC.e.trans (P.arity X_H).symm`, passed into the join.
- REPAIR OF STUB DECOMPOSITION: `hSL : DDFixedAt` is added to `infra_83_ba_mark_general`, the hypothesis `infra_83_bm_toA_general` already takes (aec.tex 2103 "Fixed distinguished data are included in this request"). The caller `infra_83_bounded_arity_isolation_general` already has it.
- Edges: the four Section 8 stubs → `infra_83_ba_mark_general`; `infra_galois_transport_permitted` → `infra_83_ba_mark_transport_general`.

### infra_83_ba_mark_sample_general proved (Dec 9)
`MarkedPair.realizes` is reindexed by `σ` and restricted along `toA` (`infra_82_sameGalois_restrict_general`). The index `σ ((σ.trans realEq).symm (realEq k)) = k` is `Equiv.symm_trans_apply`, `Equiv.apply_symm_apply`, and `Equiv.symm_apply_apply`, applied by `congrArg` to the whole occurrence, not by `rw` under the vertex projection. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_ba_mark_transport_general proved (Dec 9)
The amalgam is `toLH` then `G` into `L`, against `toL`. `hcomm` makes the two base inclusions agree and `hloc` makes the mark entries agree. That is the composite of `infra_galois_transport_permitted` along those three arrows: the intermediate arrows are identities on a common top, so the witnesses paste without `infra_79s_trans_at`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_ba_mark_locate_general proved (Dec 9)
English (aec.tex 3379, 3378). On a singleton, `2|s| = 2 ≤ N`. `markSupp` is the support, `infra_83_bm_elem_general` matches the entry through `G`, and `infra_83_bm_mark_general` says that match is the sample mark. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_ba_mark_sample_general fill attempted (Dec 9)
`MarkedPair.realizes` is the right amalgam. Reindexing the mark by `σ` and then `restrict` along `toA` is `infra_82_sameGalois_restrict_general`. The index step `σ ((σ.trans realEq).symm i) = realEq.symm i` is `Equiv.symm_trans_apply` then `Equiv.apply_symm_apply`, and it is not definitional, so `rw` does not see that subterm inside the occurrence equality even though it prints as the pattern. Sorry restored.

### Handoff (Dec 9, after c4261108)
- `282bbd90`: pre-split `infra_83_ba_mark_general`. INTERPRETATION: 3379 "identifies u with u_*" is `G : L_H → L` (3378). Stubs: `infra_galois_transport_permitted`, `infra_83_ba_mark_locate_general`, `infra_83_ba_mark_transport_general`, `infra_83_ba_mark_sample_general`, `infra_83_ba_mark_join_general`. `realEq` is the one-liner `hmarkC.e.trans (P.arity X_H).symm`. REPAIR OF STUB DECOMPOSITION: `hSL` added (aec.tex 2103), already present at the caller.
- `c4261108`: `infra_galois_transport_permitted` proved. Axioms the standard three.
- Sample fill stopped as above. Sorry restored.
- Sorry count 43. Done 1605. Board check 0 problems.
- Next leaf: `infra_83_ba_mark_locate_general` (column 1; aec.tex 3379 "The host-order embedding identifies u with u_*", 3378 "Extend the partial matches to embeddings of the entire orders J_H, W_H"). `infra_83_bm_mark_general` already matches a `markC` entry to the sample mark once `infra_83_bm_elem_general` supplies the term condition on a singleton (`markSupp`, `2 ≤ N`).

### infra_83_ba_mark_join_general stopped (Dec 9)
Sorry left in place. Two separate gaps.

The three identifications are `htr` (the mark in `Y_H` with the reindexed sample mark, both index maps `Equiv.refl`), `hsam` (that sample mark with `(P.assign M.X).restrict toA`, index `σ.trans M.realEq` against `Equiv.refl`), and `htie.symm` (that restricted assignment with `P.assign X_H`, index `Equiv.refl` against `(P.arity X_H).trans (P.arity M).symm`). The hosts of the mark in `Y_H` and of `P.assign X_H` are at level `#I`. The hosts of the sample mark and of `P.assign M.X` are at `E.Sm.M.μ`. `WorkingScheme.vertex_card` and injectivity of `toA` give `#I ≤ E.Sm.M.μ`, so `infra_79s_trans_at` would compose each step at the sample level given `General.AmalgamationAt W E.Sm.M.hμ`. The join statement has no amalgamation hypothesis. Membership `E.μ ∈ R` for an arbitrary eligible subclass does not supply one: `infra_79s_amalgam_subclass` returns a subclass of `R`. `SameGaloisType.trans_via`, `infra_78_trans_via_mixed`, `infra_612_galois_trans_mid_any`, and `infra_712_trans_level` are stated for a one-vertex scheme. `General.isolation_trans` and `GaloisTransAt83` ask for all three hosts at one level.

The index is a second gap. `infra_82_sgt_uncommon_general` would send a composite to `(σ.trans M.realEq).trans (((P.arity X_H).trans (P.arity M).symm).symm)`. That composite equals `e.trans (P.arity X_H).symm` when `σ = e.trans (M.realEq.trans (P.arity M)).symm`, which is the `σ` built inside `infra_83_bm_mark_general` from `hmarkC`. `infra_83_ba_mark_locate_general` returns `∃ σ` and the occurrence equality, and the join's `e` is a separate argument. `SameGaloisType.symm` and the `Equiv` round-trip lemmas do not identify an arbitrary `e : bIdx ≃ Fin P.n` with that composite.

`infra_83_ba_mark_general` and `infra_83_bounded_arity_isolation_general` still carry `sorryAx` from this sorry. `infra_83_ba_match_general` and `infra_83_isolation_matched_general` are `propext`, `Classical.choice`, `Quot.sound`.

### Handoff (Dec 9, after 60f8521c)
- `bb0f3b64`: `infra_83_ba_mark_locate_general` proved. A singleton support, `2 ≤ N`, `infra_83_bm_mark_general`. Axioms the standard three.
- `2721e197`: `infra_83_ba_mark_transport_general` proved. One amalgam, `toLH` then `G` against `toL`. Axioms the standard three.
- `60f8521c`: `infra_83_ba_mark_sample_general` proved. Whole-occurrence `congrArg` for the reindex. Axioms the standard three.
- `infra_83_ba_mark_join_general` stopped as above. Sorry left in place.
- Sorry count 40. Done 1608.
- Next leaf: `infra_83_ba_mark_join_general` (column 1). aec.tex 3379: "The host-order embedding identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}." The missing step is Galois transitivity at the sample level (`General.AmalgamationAt W E.Sm.M.hμ`) together with exporting `σ = e.trans (M.realEq.trans (P.arity M)).symm` from `infra_83_bm_mark_general`.

### infra_83_ba_mark_join_general proved (Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed levels, C has amalgamation." aec.tex 3339: "on a further class of sufficiently closed eligible levels." `infra_83_values_general` replaces its input class by the subclass from `infra_79s_amalgam_subclass` and passes `hamR` through `infra_83_bounded_arity_isolation_general` and `infra_83_ba_mark_general`. Lemma 8.3's statement does not take `R`, and nothing in Section 9+ calls these theorems. The join's conclusion is `∃ realEq`, built as `σ.trans ((M.realEq.trans (P.arity M)).trans (P.arity X_H).symm)`. `infra_79s_trans_at` composes the three identifications at `E.Sm.M.μ`, using `#I ≤ E.Sm.M.μ` from `vertex_card` and injectivity of `toA`. The index equality is `Equiv.symm_trans`, `Equiv.symm_symm`, and `Equiv.trans_assoc`. With no vertices the value clause is vacuous and the witness is the empty-diagram isomorphism of Definition 5.2. Axioms `propext`, `Classical.choice`, `Quot.sound`. The same three axioms for `infra_83_ba_mark_general`, `infra_83_bounded_arity_isolation_general`, and `lemma_8_3`.

### Handoff (Dec 9, after 2a617b7d)
- `abb8d74b`: amalgamation at sample levels; the join index is `∃ realEq` from the located `σ`. Callers updated. Sorry left in the join.
- `2a617b7d`: `infra_83_ba_mark_join_general` proved. Axioms the standard three. `lemma_8_3` and the bounded-arity chain are done.
- Sorry count 39. Done 1617.
- Next leaf: `infra_10_7_st_chain` (column 1). aec.tex 4082: "Take a strong section N ≤_K B of size λ₀ containing M₀, Z, and all the copies. Their finite sublists have product type over M₀. The independent-list and finite-domination conclusions of Theorem 7.13 give a continuous witness chain (A_i: i ≤ θ) inside N, starting at M₀, in which x_i is free over A_i from M₀ and is included in A_{i+1}."

### Lemma 8.4 route (Dec 9)

aec.tex 3399–3419:

Lemma 8.4 (Testing beside an isolated small upper object). Let ν < µ be sufficiently closed levels where Lemma 8.3 holds. Suppose A ≤ U, A ≤ C, C ≤ T, T' are underlying arrows, A, U are at level ν, and C, T, T' are at level µ. Suppose (A, U, b) is a small marked pair inside T, its specified image (A, U', b') is inside T', and the map U ≅ U' fixes A. Suppose further that b/C and b'/C are the prescribed free extensions and corresponding bounded tuples of U, U', jointly with the marks, have equal types over C. For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If v ∈ T and v' ∈ T' have length at most σ, their comparisons on joint tests from U and C of total size at most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U' are read by the specified map.

Proof. Present (A, U, b) as F^b(H) on a well-order of size ν. Given a questioned bounded tuple from C, include it over A in a level-ν subobject V ≤ C. Append a universal strip to H, retaining size ν, to obtain H'. The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V. The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate tuple in either ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U. This is the required small witness. Close ν under the testing and placement costs for this fixed layout. All padded-order repetitions here concern the horizontal top presentation as a functor into C. Its extension to padded orders uses chain closure of C, not of C^b.

`Lemma84Conclusion` (`ResultsSupport.lean`) is this statement. The tail `T` is the class of sufficiently closed levels, `k ν σ` is `k(σ)` at level `ν` (uniform: it does not depend on `M`, `C`, `T`), `#α ≤ σ` is the length of `v, v'`, and `#ιU + #ιC` is the total size of a joint test from `U` and `C`. The marked arrow `iso`, bijective on both components, with `iso.onX` then `aC' = aC`, is "U ≅ U' fixes A". The commuting squares are "the small pair inside T" and "its image inside T'". `SameGaloisType` with `P.assign C` is "b/C is the prescribed type"; the free-extension clause of that type is the prescription's tied reading (aec.tex 3303). interpretation, not a restatement: the statement is not stronger or weaker than the text, so it is not rewritten. The amalgamation subclass is built when the proof chooses `T`, as in `infra_83_values_general`, from `infra_79s_amalgam_subclass` (aec.tex 2643). REPAIR OF STUB DECOMPOSITION (not of the paper): `lemma_8_4` gains Lemma 8.3's standing hypotheses (`[CategoricalUnbounded K]`, `hfix`, `hTA`, `hord`, `hElig`; aec.tex 3301, 3303), because the proof presents the pair by Lemma 8.3 (aec.tex 3407). No Section 9+ caller.

Tools. Present the pair: `lemma_8_3` / `infra_83_remaining` (`Lemma83Conclusion`, clause that every marked pair at a tail level is a value of `F^b`). Level-ν subobject: `HasMixedDownward.downward` (Definition 5.2(2)). Strip `H'`: `stripAppend`, `stripAppend_card`, `stripInl` (`infra_67s_strip_embed.lean`). Embed `V` into `A_{H'}`: `infra_67s_strip_embed` (aec.tex 2761, Proposition 6.15, the presentation-invariant strip). Corollary 6.7: `infra_67s_realize_larger` (aec.tex 2664). Bound `k(σ)`: `testingClosed` on `Infra72TestingTail.g`, from Proposition 6.3 via `general_lemma_6_5_testing` (aec.tex 2606, 3415, 3417). Joint type of the layout: `general_lemma_7_2` (aec.tex 2816). Local realization: `IsSaturated.saturated` (Definition 5.2(3)). Placed comparison: `general_lemma_6_4` and `general_proposition_6_3` (aec.tex 2630, 2606). The any-scheme determination that disagreement of `v, v'` produces a witness inside that bound, read back in `U` and in `C`, is not yet a theorem. The single-model form is `infra_84_thin_witness`. Lemma 8.2 is not used in this proof (it is cited by Theorem 8.6).

### Handoff (Dec 9, after d4fe624b)
- `09f7dd3d`: pre-split of `infra_84_core`. `Lemma84Conclusion` is not restated. `lemma_8_4` takes Lemma 8.3's standing hypotheses (REPAIR OF STUB DECOMPOSITION, aec.tex 3301, 3303, 3407). Stubs: present, subobject, strip, embed, Corollary 6.7, bound, determine. `infra_84_core` is the assembly.
- `8b564ae6`: `infra_84_present_general` is `infra_83_remaining`. Axioms the standard three.
- `52c91c19`: `infra_84_cor67_general` is `infra_67s_realize_larger`. Axioms the standard three.
- `ca988246`: `infra_84_strip_general` is `stripAppend` of `RetFiber` with `stripAppend_card`. Axioms the standard three.
- `a15b26a3`: `infra_84_embed_general` is `infra_72_testing_tail` then `infra_67s_strip_embed`. Axioms the standard three.
- `d4fe624b`: `infra_84_bound_general` reads `g` off that testing tail. Axioms the standard three.
- Sorry count 40. Done 1622.
- Still sorry: `infra_84_subobject_general` (aec.tex 3407 "include it over A in a level-ν subobject V ≤ C"; `HasMixedDownward.downward` places the tuple, and the arrow from `A` still has to factor through that subobject) and `infra_84_determine_general` (aec.tex 3411–3416, the layout comparison; the any-scheme port of `infra_84_thin_witness`).
- Next leaf: `infra_84_subobject_general` (column 1, Section 8). aec.tex 3407: "Given a questioned bounded tuple from C, include it over A in a level-ν subobject V ≤ C."

### infra_84_subobject_general proved (Dec 9)
`HasMixedDownward.downward` places the image of `A → C` together with the questioned tuple. Both lists have size at most `ν`, and `ν` is infinite, so the joint list has size at most `ν`. `General.factorImage` is coherence: it supplies `i : A → V` with `i` then `j` equal to the given arrow. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### Lemma 8.4 determination (aec.tex 3409–3416)
"The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate tuple in either ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U."

Single-model file `Layout84Assembly.lean`. These use `SingleModelData` and `oneVertexShape` (`PUnit`, one carrier, `X.model.carrier`, `Language.Substructure.closure` of that carrier, `diagram_iso` on one vertex, `bound84`): `infra_84_thin_witness_unrestricted`, `infra_84_single_of_thin_witness`, `infra_84_witness_of_relative_rigidity`, `Layout84Setup.determinesOverBase_of_generators`, `infra_84_thin_witness`, `infra_84_thin_witness_of_relative_generators`, `infra_84_thin_witness_of_base_marks`, `infra_84_thin_witness_of_empty_marks`. `lemma84Conclusion_iff_thin_witness` only repackages quantifiers, but it is stated for `Layout84Setup`. `infra_84_thin_witness_general` in `Lemma84Steps.lean` is the old vacuous `∃ T, True`. What carries to an arbitrary scheme is the quantifier order of `Lemma84Conclusion`, the cardinal arithmetic, and the cited tools: `general_lemma_7_2`, `IsSaturated`, `general_lemma_6_4`, `infra_84_bound_general`. The witness that a disagreement produces parameters in `U` and in `A_{H'}` does not carry over unchanged.

### Handoff (Dec 9, after 3d5f0f81)
- `ab036b0e`: `infra_84_subobject_general` proved. Downward closure on the image of `A` plus the tuple, then `General.factorImage`. Axioms the standard three.
- `75958e69`: pre-split of `infra_84_determine_general` into layout type, local saturation, placed comparison, the bound step, the small witness, and the thin-witness assembly.
- `c557b505`: `infra_84_local_sat_general` is `IsSaturated` from the working package.
- `0c75c0af`: `infra_84_bound_step_general` is `infra_84_bound_general`.
- `61a86a3a`: `infra_84_placed_general` is `general_lemma_6_4`.
- `dd35460c`: `infra_84_layout_type_general` is `general_lemma_7_2`.
- `3d5f0f81`: `infra_84_thin_scheme_general` returns the witness it is given. The comparison itself is `infra_84_small_witness_general`, still sorry. Its single-model proof uses one vertex.
- Sorry count 39. Done 1628.
- Next leaf: `infra_84_small_witness_general` (column 1, Section 8). aec.tex 3416: "If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U."

### Lemma 8.4 layout comparison, real split (aec.tex 3409–3416)

REPAIR OF STUB DECOMPOSITION (not of the paper). `infra_84_small_witness_general` concluded `Lemma84Conclusion`, so it was Lemma 8.4 renamed, and `infra_84_determine_general` only passed that proof through. The stubs below conclude the intermediate claims of the proof. Only the assembly, `infra_84_determine_general`, concludes `Lemma84Conclusion`.

aec.tex 3409–3416:

The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate tuple in either ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U. This is the required small witness.

Quantifiers of `Lemma84Conclusion` (`ResultsSupport.lean`). Levels `ν < μ`, with `ν, μ` in a tail `T` of the eligible class. `A` and `U` are the two components of a marked pair `M` at level `ν`; `C`, `T`, and `T'` are objects at level `μ`. The pair `(A, U, b)` sits in `T` along `A → C → T` and `U → T`. Its specified image `(A, U', b')` sits in `T'`, and the marked arrow `U ≃ U'` fixes `A` (`iso.onX` then `A' → C` equals `A → C`) and is bijective on both components. `b/C` and `b'/C` are the prescribed free extensions (`SameGaloisType` with `P.assign C`). Corresponding bounded tuples of `U` and `U'`, jointly with the marks, have equal types over `C`. Then `∀ σ < ν`, the bound satisfies `k ν σ < ν`, and `k` does not depend on `M`, `C`, `T`, or `T'`. For candidates `v ∈ T` and `v' ∈ T'` of length at most `σ`: if `v` and `v'` agree on every joint test from `U` and `C` of total size at most `k(σ)`, then they agree on every such test of total size `< ν`. A test in `U'` is the `U`-part read by the specified map.

One questioned test is one pair of lists, `ZU` from `U` and `ZC` from `C`, of total size `< ν`, on which those candidates are compared. For that test the proof builds `V ≤ C` containing `ZC` over `A` (`Infra84Subobject`), the strip `H'` and its base `A_{H'}`, the embedding `V → A_{H'}` over `A` (`Infra84Embed`), the arrow `A_{H'} → C` over `V` (Corollary 6.7), and layout (8): `U_H ∪ A_{H'}` inside `U_{H'}`, glued over `A`. Those objects are the fields of `Infra84Built`. The five stubs before the assembly conclude, in turn: the joint type of `(u, b)` with a tuple of `A_{H'}` inside `T` equals its type in (8), and the same in `T'` through `U ≃ U'` (one concatenated list, so an overlap is part of the type); a local realization, at the level of `U_{H'}`, of a bounded candidate against a bounded test witnessed in `C`; the well-ordered clause of Lemma 6.4, whose placed tuple is that realization lifted over (8); the Proposition 6.3 function `g(max(σ, ℵ₀))`, independent of `H`, `H'`, and `V`, and strictly below `ν` on the testing tail; and, from a disagreement on the questioned test, one disagreeing joint test of size at most that bound whose first part lies in `U` and whose second part factors through `A_{H'} → C`.

### infra_84_layout_bound_general proved (Dec 9)
The testing tail's `g` (`infra_72_testing_tail`, Proposition 6.3) does not depend on `H`, `H'`, or `V`. On that tail `ℵ₀ < ν`, so for `σ < ν` the argument `max(σ, ℵ₀)` is infinite and still below `ν`, and the tail is closed under `g` there. Thus `k(σ) = g(max(σ, ℵ₀)) < ν`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_local_real_general proved (Dec 9)
A bounded list already placed in `U_{H'}` and a bounded test extending it, witnessed in `C`, are realized at the level of `U_{H'}` by `IsSaturated.saturated` (Definition 5.2(3)). The same clause covers a candidate read in `T` or in `T'`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

Stopped at `infra_84_layout_type_general`. The statement (`AEC/Section8/infra_84_layout_type_general.lean`) is: for every `Infra84Frame` `F` there exists `B : Infra84Built F` such that for every `u` from `U` with `#ι < ν` and every `z` from `A_{H'}` with `#β < ν`,

`SameGaloisType (B.jointT u z) (B.jointUH u z)`, the same for `B.jointT'` through `U ≃ U'`, and `DiagramEq` of both joint lists with the layout list.

`Infra84Built` asks for `V ≤ C` covering the questioned `C`-tuple, `A_{H'}`, `V → A_{H'}` over `A`, `A_{H'} → C` over `V`, and layout (8) inside `U_{H'}` with the marginal of `b` equal to `P.assign` of `A_{H'}`. The frame supplies only the Lemma 8.4 arrows, the prescribed extensions over `C`, and the equal types over `C`. It does not assume a working package, categoricity, Lemma 8.3, or the strip, embedding, and Corollary 6.7 lemmas the paper uses to build that layout. With those hypotheses added, the construction is still the any-scheme port of `infra_84_layout_exists` (one vertex: Lemma 8.3(3), a level-`ν` hull, the strip, Corollary 6.7) followed by `general_lemma_7_2` for every bounded `u`. That port is not a theorem.

### Handoff (Dec 9, after 61cf9c1d)
- `e7ca1f11`: real split of the layout comparison. Only `infra_84_determine_general` concludes `Lemma84Conclusion`; it is the contrapositive of the small witness, with `k(σ) = g(max(σ, ℵ₀))`. `infra_84_placed_general` is the well-ordered clause of Lemma 6.4 (layout (8) has two well-ordered segments). `infra_84_thin_scheme_general` is the comparison `c ≤ k → k < ν → c < ν`.
- `4d0193b1`: `infra_84_layout_bound_general` proved. Axioms the standard three.
- `61cf9c1d`: `infra_84_local_real_general` proved. Axioms the standard three.
- Sorry count 40. Done 1629.
- Next leaf: `infra_84_layout_type_general` (column 1, Section 8). aec.tex 3411–3413: "The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored."

### Lemma 8.4 layout type, split (aec.tex 3407, 3411–3413)

aec.tex 3407: "Present (A, U, b) as F^b(H) on a well-order of size ν. Given a questioned bounded tuple from C, include it over A in a level-ν subobject V ≤ C. Append a universal strip to H, retaining size ν, to obtain H'. The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V."

aec.tex 3411–3413: "The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored."

REPAIR OF STUB DECOMPOSITION (not of the paper). The previous `infra_84_layout_type_general` took only a frame and concluded the layout together with every joint-type comparison. The frame does not carry a working package or Lemma 8.3, and the paper claims the comparison at sufficiently closed levels where Lemma 8.3 holds (aec.tex 3399, 3407). The statement is now those comparisons on a tail, assembled from the construction and the type steps. Only this assembly states all four conjuncts. `grep -n "theorem" ` on `DiagramEq` in `AEC/Section4` and `AEC/Section6` finds no theorem turning `SameGaloisType` into `DiagramEq`; the any-scheme tool is `infra_79s_diagramEq_of_sameGalois` in Section 7. Isolation is the marked pair's `dominated` field (Definition 7.4): `tp(b, u / A)` relative to `b`, mark first.

### infra_84_iso_over_A proved (Dec 9)
`MarkedPair.dominated` is `AllDominated`: for `#ι < M.μ`, `tp(b, u / A)` is isolated relative to `b`. `M.μ = ν`, so the bound `#ι < ν` rewrites along that equality. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_V proved (Dec 9)
`infra_84_subobject_general` is applied at level `M.μ`, which equals `ν`. The questioned `C`-tuple is at most the size of the joint test, hence at most `ν`. The image of `A → C` and the tuple both land in `V`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

`infra_84_joint_diag` was not filled. `SameGaloisType` yields `DiagramEq` through `infra_79s_diagramEq_of_sameGalois`, whose lists are indexed by `idx ⊕ β`, and `diagram_preserved` applies only when that index is shorter than both host levels. The value lists are indexed by `(ι ⊕ bIdx) ⊕ β`. The step needs those two bounds (they follow from `#ι < ν`, `#β < ν`, and finiteness of the mark) and a reindex along `Equiv.sumEmpty`.

### Amalgamation on the Lemma 8.4 tail (Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed levels, C has amalgamation." aec.tex 3399: the levels of Lemma 8.4 are "sufficiently closed levels where Lemma 8.3 holds." The tail in `infra_84_built` was only required to sit inside the Lemma 8.3 tail. Comparing the marginal of `b` over `A_{H'}` with the prescribed type uses `infra_79s_trans_at`, which needs `General.AmalgamationAt` at the level of `T`. The tail is therefore also an amalgamation subclass, the same cut `infra_83_values_general` takes from `infra_79s_amalgam_subclass`. `infra_84_built_marg` takes that amalgamation at `F.μ`.

### infra_84_built_marg proved (Dec 9)
`b/C` is `P.assign C`. Restricting along `A_{H'} → C` and using `P.TiedAlongGeneral` puts both the prescribed type of `A_{H'}` and the restricted mark over `A_{H'}`. `infra_79s_trans_at` composes them at level `μ`, where amalgamation is assumed. The `T'` reading is the same with `b'` through `U ≃ U'`. The reindex of the mark's coordinates uses `Equiv.symm_trans_apply` and `Equiv.symm_apply_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_strip proved (Dec 9)
Lemma 8.3 presents `(A, U, b)` as the value on a well-order `I` of size `ν`. `stripAppend_card` keeps `I` followed by the universal strip at size `ν`, and that order is well-founded, so the order-embedding clause of Lemma 8.3 supplies the marked arrow `F^b(H) → F^b(H')`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_embed proved (Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). The previous statement asked for `V → AH` into an arbitrary `AH`. `Infra84Embed` embeds an extension of the presentation `G(J)` into `G(J)` with the universal strip. On the common tail of that testing tail and Corollary 6.7: `f ≫ emb` is the presentation arrow of `J ↪o J ⊕ strip`, because both arrows agree on the bijective presentation equivalence `e`, and `emb ≫ jAH` is the given `V → C` by Corollary 6.7 with base `V`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_joint_T and infra_84_joint_Tprime left sorry (Dec 9)
Each concludes `SameGaloisType` of `B.jointT u z` (hosted in `T` at level `μ`) with `B.jointUH u z` (hosted in `U_{H'}` at level `ν`), and the same for `T'`. `general_lemma_7_2` identifies tuples whose hosts are at one common level (`q.ν = μ` and `qB.ν = μ`). These two hosts are not at one level, and `Infra84Built` has no arrow `U_{H'} → T` along which to move the layout tuple up to `μ`. Sorry left in place.

### infra_84_joint_diag left sorry (Dec 9)
`infra_79s_diagramEq_of_sameGalois` with an empty parameter list, then `WorkingScheme.diagram_reindex` along `Equiv.sumEmpty`, produces `DiagramEq` of the reindexed concatenated lists. Identifying those lists with `.val` sticks: the sum-empty equivalence is taken at one tuple's index while `alignJoint` on the other tuple is built at the other index, and `rw` will not rewrite `(Equiv.refl).symm` across that mismatch. Sorry restored to the committed statement, which does not yet include the bounds `#ι < ν` and `#β < ν`.

### infra_84_built left sorry (Dec 9)
The statement is: on a tail contained in the Lemma 8.3 tail and in an amalgamation subclass, every frame with both levels in the tail has an `Infra84Built` and the `T`/`T'` marginals. `infra_84_built_V` supplies `V ≤ C` over `A = F.M.X`. `infra_84_built_strip` supplies `A_{H'}` and `U_{H'}` as the Lemma 8.3 value of `H` followed by the universal strip, and the marked arrow from `F.M`. `infra_84_built_embed` supplies `V → G(J ⊕ strip)` and `G(J ⊕ strip) → C`, where `G` is the presentation object `TT.N.pres`, and the triangle `f ≫ emb` starts at `G(J)`. Nothing identifies `G(J)` with `F.M.X`, or `G(J ⊕ strip)` with `(D.val (stripAppend …)).X`. The layout triangle `iAV ≫ emb = aAH` therefore cannot be formed: `iAV` starts at `F.M.X` and the embedding triangle starts at `G(J)`. Sorry left in place. The statement was not restated.

### infra_84_joint_T and infra_84_joint_Tprime left sorry, after the lift (Dec 9)
`infra_84_joint_T` states: for a built layout `B`, the marginals, `#ι < ν`, isolation of `(b, u)` over `A`, and `#β < ν`,
`SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)`.
`infra_84_joint_Tprime` is the same with `B.jointT'`. `general_lemma_7_2` is single-level, so the comparison was routed through `infra_84_lift_mu`. That lemma returns a marked arrow `D.val(H') → D.val(H'')` with `#H'' = μ`. `Infra84Built` does not record that `B.UH` is `D.val(H').Y`, so there is no permitted arrow `B.UH → U_{H''}` to which `infra_galois_transport_permitted` applies, and no arrow was added from `U_{H'}` to `T`. `general_lemma_7_2` concludes `IsFreeLift`, whose Galois conjunct identifies a tuple with the restriction of another along a base arrow; it does not identify `B.jointT` with `B.jointUH`. Sorry left in place. The statements were not restated. `joint_Tprime` is the same gap, read through `U ≃ U'`.

### infra_84_joint_diag proved (Dec 9)
`infra_79s_diagramEq_of_sameGalois` identifies the diagrams of the `alignJoint` lists on one index, the joint index plus an empty parameter list. `infra_84_align_common` says each of those lists, composed with one shared `e`, is the concatenated `.val` list. `infra_79s_dEq_transport` carries the diagram along that `e`. The index is shorter than both host levels: `#ι < ν`, `#β < ν`, the mark is finite, and `ν` is infinite, with `ν < μ` for the host in `T`. Axioms `propext`, `Classical.choice`, `Quot.sound`. The node stays provisional while `infra_84_joint_T` and `infra_84_joint_Tprime` are unfinished.

### infra_84_align_common proved (Dec 9)
One equivalence `e`, built as `Equiv.sumEmpty` at the index `(ι ⊕ bIdx) ⊕ β`, sends each concatenated list to the empty-parameter joint used by `alignJoint`. Both the `T` list and the `T'` list use that same `e`, as does the layout list. `funext` and a case split on the three summands reduce the equality. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_lift_mu proved (Dec 9)
`H''` is `H' ⊕ₗ lvlOrder μ`. Since `ν ≤ μ` and `μ` is infinite, the sum has size `μ`, so it lies on the Lemma 8.3 tail. `Lemma83Data.arrows` along `stripInl` is the marked arrow: permitted on both components, the inclusions commute, and the mark is sent to the mark. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_lift_mu and infra_84_align_common (stubs, Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). `infra_84_lift_mu` extends a well-order `H'` of size `ν` to `H' ⊕ₗ lvlOrder μ` and takes the Lemma 8.3 marked arrow (aec.tex 3369, mixed sizes). `infra_84_align_common` is one equivalence `e : (ι ⊕ bIdx) ⊕ β ≃ ((ι ⊕ bIdx) ⊕ β) ⊕ PEmpty`, shared by the `T`, `T'`, and layout lists.

### infra_84_joint_U and infra_84_joint_C left sorry (Dec 9)
`infra_84_joint_U` states, for every frame, `IsFreeLift` of `tp(b, u/A)` in `U` along `B.aAH` to the tuple in `U_{H'}`. `general_lemma_7_2` returns a tail of sufficiently closed levels and applies only there. Nothing puts `F.ν` on that tail. It also requires `SameGaloisType` of the tuple with its restriction along `B.aAH`, and `IsFreeLift` of the `b`-marginal. The stub assumes only isolation of `(b, u)`. `B.aAH` is not definitionally the template arrow: `hAH` is an `HEq` with `(D.val H').X`. Sorry left in place.

`infra_84_joint_C` states `IsTiedFreeMixed` along `A → C` for every frame. `general_lemma_7_2_mixed` likewise applies only on its tail, and it requires the extension and marginal hypotheses. The frame records that the mark `b/C` is the prescribed type, not that the joint `(b, u)/C` is the mixed free lift of `(b, u)/A`. Sorry left in place.

### Presentation interface for the strip embedding (Dec 9)
aec.tex 3407: "The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result embeds V over A into A_{H'}." aec.tex 3345: "Proposition 6.15, in its presentation-invariant form".

`Infra72TestingTail.N` has type `General.NaturalPresentation W fs (fun J => IsPadded J)`, with `fs : W.template.FiniteSupport`. `infra_84_embed_general` only calls `infra_72_testing_tail` and `infra_67s_strip_embed`. The strip proof uses `N.pres`, `N.e`, `N.adm_mono`, and `general_615_tower_exhaust`, whose arrow equation is `W.template.onOrder`, not an arbitrary template's `onOrder`. `NaturalPresentation.e` identifies `(W.template.present J).obj v` with `N.pres J`. `D.eX` identifies `(D.template.present J).obj (Sum.inl v)` with `(D.val J).X`. Those sources are not the same type, and `(D.val J).X` is an object at `(D.val J).μ`, not a `pres` field of a `NaturalPresentation` of `W.template`. The missing field is a `NaturalPresentation.e` (and the matching `onOrder` equation) whose source is `W.template.present`, which the chart base copy of the doubled template does not provide. Part B stops here.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` each still depend on `sorryAx`.

### Handoff (Dec 9, after 07962b3e)
- `d2643a01`: stub `infra_72s_tiedFree_restrict_factor`.
- `de28fd81`: that restriction proved. Axioms the standard three.
- `07962b3e`: `infra_84_joint_restrict` is the instance along `A → A_{H'} → C`. Provisional on `infra_84_joint_C`. Axioms the standard three.
- `infra_84_joint_U` and `infra_84_joint_C` stay sorry: Lemma 7.2 applies on a closure tail, and the extension and marginal side conditions are not hypotheses of those stubs.
- Part B stopped. The strip proof is tied to `W.template`, not to `D.eX`.
- Sorry count 48. Done 1638.
- Next leaf: `infra_84_joint_U` (column 1, Section 8). aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type." The level `ν` has to lie on the tail `general_lemma_7_2` returns. `infra_85_core` was not started. aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### Handoff (Dec 9, after 67b79fce)
- `e15bc344`: stubs. `Lemma84Conclusion` chooses the tail before `σ`, and `(b, u)` is only `#ι < ν`, so the tail is `infra_72s_diagonal` (every infinite `σ` below the level) chained by `infra_84_tail` from `W.eligible` into `D.T`, then the strip testing tail and Corollary 6.7. `A_{H'}` is `(D.val H').X`. `aAH` is `presIso.onX ≫ step.onX`. `hAH` is deleted. New inputs `infra_84_joint_U_ext`, `infra_84_joint_U_marg`, `infra_84_joint_C_marg`. The frame carries `ν, μ ∈ T` and `Infra84Ready`.
- `67b79fce`: `infra_84_joint_U_ext` proved from `hglue`. Axioms `propext`, `Classical.choice`, `Quot.sound`.
- `infra_72s_diagonal` and `infra_84_tail` stay sorry. `infra_72s_tied_of_isolated_mixed` already returns one tail for every size below the level. The same-level clause needs `retAmalgamationTail`, whose Lean result is a `Tail`. The stub asks for an `EligibleSubclass`, and `CountablySupClosed` of that retraction tail is not a lemma (`general_tail_closed_under` only returns a `Tail`; its docstring says the intersection is closed under countable suprema).
- Sorry count 53. Done 1639.
- Next leaf: `infra_72s_diagonal` (column 1, Section 7). aec.tex 3401: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds." aec.tex 3420: "Close ν under the testing and placement costs for this fixed layout." Package the retraction tail as an eligible subclass, then `isolation_free` at every `σ` with `succ σ < ν`. `infra_84_joint_U_marg` and `infra_84_joint_C_marg` are the other open column-1 nodes. `infra_85_core` was not started. aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### infra_84_joint_U_ext proved (Dec 9)
`hglue` is `M.incl ≫ layU = aAH ≫ layA`, with `aAH = presIso.onX ≫ step.onX`. Reading both tuples in `U_{H'}` by `layU` and the identity identifies them. Axioms checked with the standard three.

### Lemma 8.4 tail against σ (Dec 9)
interpretation of aec.tex 3401 "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds" and aec.tex 3420 "Close ν under the testing and placement costs for this fixed layout."

`Lemma84Conclusion` is `∃ T, ∃ k, ∀ ν ∈ T, ∀ σ, σ < ν → k ν σ < ν ∧ …`. The tail is chosen before `σ`. The Lemma 7.2 tuple `(b, u)` in `infra_84_joint_U` is bounded by `hu : #ι < F.ν`, not by `σ`. `general_lemma_7_2` and `general_lemma_7_2_mixed` each take one `σ` and return a tail on which the lemma applies to tuples of size at most that `σ` (`retAmalgamationTail` of a class closed under `succ (succ σ)`, and the mixed chain through `infra_72s_tied_of_isolated_mixed`). A level `ν` has to lie on that tail for every infinite `σ < ν`.

`infra_84_diagonal_tail` (`Lemma84Single.lean`) closes `recursionClosedLevels` for a single model. `general_tail_closed_under` closes one bound function `g(σ) < μ` for every `σ < μ`. Neither is membership in the `σ`-dependent Lemma 7.2 tail. The any-scheme diagonal is `infra_72s_diagonal`. `D.T` is only a `Tail`, while Lemma 7.2 takes an `EligibleSubclass`, so `infra_84_tail` starts from `W.eligible` and returns a tail contained in `D.T`.

`A_{H'}` is `(D.val H').X`. `aAH` is `presIso.onX ≫ step.onX`. `hAH` is deleted.

### infra_84_joint_restrict proved (Dec 9)
Instance of `infra_72s_tiedFree_restrict_factor` along `A → A_{H'} → C`, using `B.aAH ≫ B.jAH = F.aC`. The mark index is finite, so together with `#ι < ν` the joint index is below `ν`. The conclusion is `IsTiedFreeMixed`, the predicate the general lemma produces. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_embed and infra_84_built left sorry (Dec 9)
`infra_84_built_embed` asks for `V → (D.val (J ⊕ strip)).X` by post-composing `infra_84_built_embed_pres` with `infra_84_strip_iso`. The iso needs a carrier equivalence from the base copy of `D.template.present (J ⊕ strip)` to `TT.N.pres (J ⊕ strip)`. `TT.N.e` identifies `W.template.present` of that order with `TT.N.pres`. `D.template` is a doubled template, and the base copy built for Lemma 8.3 is `W.template` on a chart of the well-order (`FbPresent`), not `W.template.present (J ⊕ strip)`. `Lemma83Data` does not supply the missing equivalence, so the post-composition does not typecheck. Sorry left in place. `infra_84_built` needs that arrow for `emb : V → AH`. Sorry left in place.

### Handoff (Dec 9, after dff124b1)
- `6f524013`: `Infra84Built` records the presentation isomorphism, the strip arrow, and `HEq` identifications of `AH` and `UH` with `(D.val H').X` and `(D.val H').Y`. Stubs `infra_84_strip_iso`; `infra_84_built_embed` restated onto `(D.val (J ⊕ strip)).X`, with the presentation-level proof kept as `infra_84_built_embed_pres`. `infra_84_lift_mu` is unchanged.
- `dff124b1`: `infra_84_strip_iso` proved. Axioms the standard three.
- `infra_84_built_embed`, `infra_84_built`, `infra_84_joint_T`, and `infra_84_joint_Tprime` stay sorry. The testing-tail presentation and `D.template.present` are not identified, and Lemma 7.2's base sits at level `μ` while `A_{H'}` sits at level `ν`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are not sorry-free.
- Sorry count 43. Done 1636.
- Next leaf: `infra_84_built_embed` (column 1, Section 8). aec.tex 3407: "The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V." `infra_85_core` was not started. Its statement is aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### Handoff (Dec 9, after 1b5bcd14)
- `74b422ff`: `infra_84_built_embed` proved for the strip presentation `G(J)`, not an arbitrary `A_{H'}`. Axioms the standard three.
- `23f2ad13`: stubs `infra_84_lift_mu` and `infra_84_align_common`. `general_lemma_7_2` is single-level (`q.ν = μ` and `qB.ν = μ`).
- `5bceea89`: `infra_84_lift_mu` proved. `H'' = H' ⊕ₗ lvlOrder μ`. Axioms the standard three.
- `1b5bcd14`: `infra_84_align_common` and `infra_84_joint_diag` proved. The diagram node is provisional on `infra_84_joint_T` and `infra_84_joint_Tprime`. Axioms the standard three.
- `infra_84_built` stays sorry. `G(J)` is not identified with `F.M.X`, and `G(J ⊕ strip)` is not identified with the Lemma 8.3 value of the strip.
- `infra_84_layout_type_general` is not closed. `infra_84_determine_general` and `lemma_8_4` are not sorry-free; both still depend on `sorryAx`.
- Sorry count 42. Done 1636. Provisional 103.
- Next leaf: `infra_84_joint_T` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_84_built` is the other open column-1 node in Section 8. `infra_85_core` was not started.

### infra_84_built_embed, infra_84_built, and the joint types left sorry (Dec 9)
`infra_84_built_embed` now asks for `V → (D.val (J ⊕ strip)).X` and `(D.val (J ⊕ strip)).X → C` over the presentation arrow `G(J) → V`. `infra_84_built_embed_pres` produces those arrows into `TT.N.pres (J ⊕ strip)`. `infra_84_strip_iso` turns `D.eX` into a permitted arrow only from a scheme object whose carriers are the base copy of `D.template.present`. `TT.N.e` identifies `W.template.present J` with `G(J)`. Lemma 8.3's base copy is `W.template` on a chart of the well-order (`FbPresent`, `Ch 0 I`), and `Lemma83Data` does not identify that term model with `W.template.present J`. The post-composition therefore has no carrier equivalence to apply. Sorry left in place.

`infra_84_built` needs that arrow for `emb : V → AH` with `AH` the base of `D.val H'`. The presentation isomorphism and the strip arrow `D.val H → D.val H'` are recorded on `Infra84Built`, but they do not by themselves embed the hull `V`. Sorry left in place.

`infra_84_joint_T` states `SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)`. `general_lemma_7_2` quantifies over a base object at the same level `μ` as both hosts (`A : W.Object μ`, `q.ν = μ`, `qB.ν = μ`). `B.jointT` is hosted in `T` at level `μ` but its base is `A_{H'}` at level `ν`. `infra_84_lift_mu` moves `U_{H'}` to a host at level `μ`; it does not move the base up to `μ`. `hUH` identifies `B.UH` with `(D.val H').Y`, so the pullback arrow exists as data, and still lands in a tuple over the level-`ν` base. Sorry left in place. `infra_84_joint_Tprime` is the same statement read through `U ≃ U'`.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` each depend on `sorryAx`.

### infra_84_strip_iso proved (Dec 9)
`D.eX` and a scheme object with the same base-copy carriers, both commuting with the specified edges, give a bijective system arrow by `conjugate83` along the identity of the base copy. After rewriting `(D.val J).μ = ν`, the arrow is same-level, so `IsOrdinaryScheme` makes it a structural isomorphism and therefore permitted. Axioms `propext`, `Classical.choice`, `Quot.sound`. The same statement applies to `J` followed by the universal strip.

### Infra84Built pinned to the Lemma 8.3 value (stubs, Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3407: "Present (A, U, b) as F^b(H) on a well-order of size ν. ... Append a universal strip to H, retaining size ν, to obtain H'. The base presentation of the pair template is a natural term presentation into the already working scheme C." `Infra84Built` now records the presentation isomorphism `(A, U, b) ≅ D.val H`, the strip embedding `H ↪o H'`, the template arrow `D.val H → D.val H'`, and `HEq` identifications of `AH` and `UH` with `(D.val H').X` and `(D.val H').Y`. `infra_84_strip_iso` is the bijective arrow from a scheme object with the base-copy carriers to `(D.val J).X`, via `D.eX` and the `X`-edge clause of `D.values`. `infra_84_built_embed` is restated so its codomain is `(D.val (J ⊕ strip)).X`; the presentation-level proof is kept as `infra_84_built_embed_pres`. `infra_84_lift_mu` already starts at `D.val H'`, which `hUH` identifies with `B.UH`, so its statement is unchanged.

### Handoff (Dec 9, after 83978b7e)
- `b9237a9e`: the layout tail is an amalgamation subclass (aec.tex 2643, 3399). `infra_84_built_marg` takes `General.AmalgamationAt` at `μ`.
- `4fda5af0`: `infra_84_built_marg` proved. Axioms the standard three.
- `83978b7e`: `infra_84_built_strip` proved. Axioms the standard three.
- Sorry count 44. Done 1633.
- Next leaf: `infra_84_built_embed` (column 1, Section 8). aec.tex 3407: "The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V." The present statement quantifies over an arbitrary `A_{H'}`; the lemmas apply to the strip presentation produced with `H'`.

### Handoff (Dec 9, after e60924ef)
- `a614f526`: split of `infra_84_layout_type_general`. The comparisons are stated on a tail where Lemma 8.3 holds (aec.tex 3399, 3407). Only the assembly states all four conjuncts.
- `4917f87b`: `infra_84_iso_over_A` proved from `MarkedPair.dominated`. Axioms the standard three.
- `e60924ef`: `infra_84_built_V` proved from `infra_84_subobject_general`. Axioms the standard three.
- Sorry count 46. Done 1631.
- Next leaf: `infra_84_built_marg` (column 1, Section 8). aec.tex 3412: "whereas the marginal of b over A_{H'} is the prescribed free extension." Inside `U_{H'}` this is `Infra84Built.hfree`; inside `T` and `T'` it is `b/C` and `b'/C` restricted along `A_{H'} → C`.

### Lemma 8.4 tails (input and output)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement costs for this fixed layout." aec.tex 2132: "The intersection with the bound-closure class is still closed under strictly increasing countable suprema."

| Tail | Input | Output | How it is built |
|---|---|---|---|
| `D.T` | `EligibleSubclass` | `Tail` | `lemma_8_4` takes `Lemma83Conclusion` from `infra_83_remaining`: `infra_83_value_iso` on `W.eligible` (`EligibleSubclass` to `EligibleSubclass`), then `infra_83_values_general` on that class. The values theorem takes `EligibleSubclass R` and returns `Tail` (`T ⊆ R`). Inside, the class is cut by amalgamation, matched isolation, and arity removal, each `EligibleSubclass` to `EligibleSubclass`, and `infra_83_eval_colours_general` sets `T = {μ ∈ R \| ℵ₀ < μ ∧ \|L\| < μ ∧ ∀ v, \|Lab v\| < μ}`. That is a size filter, not the closure points of a bound function. |
| `retAmalgamationTail` (`GeneralPackage.lean`) | `EligibleSubclass` | `Tail` | Calls `general_proposition_6_15`, then `{μ ∈ T \| labelSup fs < μ}`. Proposition 6.15 takes `EligibleSubclass` and returns `Tail`: `general_levelClosure`, then `general_tail_closed_under` of the Lemma 6.5 testing function. |
| `infra_72s_tied_of_isolated_mixed` | `EligibleSubclass` | `EligibleSubclass` | One tail for every tuple of size `< ν`. It calls `infra_72_tied_of_isolated_scheme`, which calls `infra_72_tied_of_isolated_scheme_pos`, which calls `infra_72_testing_tail`. That testing tail is `testingClosed C g` cut by `eligibleTail` above `succ (labelSup fs)`. It is not `retAmalgamationTail` and it does not call `general_proposition_6_15`. |
| Strip `TT` (`infra_84_embed_general`) | `EligibleSubclass` | `EligibleSubclass` (`TT.subclass`) | `infra_72_testing_tail` on the input class. |
| Corollary 6.7 (`infra_84_cor67_general`, `hE67`) | `EligibleSubclass` | `EligibleSubclass` | `infra_67s_realize_larger`. |
| `general_tail_closed_under` | `EligibleSubclass`, a `LevelClosure`, a function `g` | `Tail` | The set `{μ ∈ C.tail \| ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ}`. The docstring quotes aec.tex 2132: closed under countable suprema. The Lean conclusion does not record `CountablySupClosed`. |

Chain order for `infra_84_tail`. EligibleSubclass to EligibleSubclass first: `W.eligible`, then `TT.subclass`, then Corollary 6.7. Lemma 8.3's input accepts an `EligibleSubclass`, and its output is a `Tail`, so it is not in that prefix. Then `eligibleTail _ (succ (succ ℵ₀))`. Then the Tail-valued steps: `retAmalgamationTail` of that eligible tail, and `D.T`.

Those two `Tail`s cannot be stacked. `retAmalgamationTail` is built as the closure points of a function (`general_tail_closed_under`). `D.T` is not. The stub `infra_general_tail_closed_under_subclass` strengthens that closure from `Tail` to `EligibleSubclass`. `infra_general_tail_closed_under_of_subclass` is the Tail corollary (`⟨h.1, h.2.1⟩`). The proved `general_tail_closed_under` is not routed through the sorry, so Convention 5.3's existing proof does not take on `sorryAx`. `infra_72s_diagonal` returns a `Tail`: same-level Lemma 7.2 does not need the retraction tail to be an `EligibleSubclass`.

### infra_84_tail left sorry (Dec 9)
The statement is unchanged and still `sorry`:

`infra_84_tail` takes `hElig : EligibleSubclass W.eligible W.eligible` and an arbitrary `D : Lemma83Data W P`, and concludes `∃ T, Tail W.eligible T ∧ T ⊆ D.T ∧ Infra84Ready W W.eligible T`.

After the eligible-subclass prefix (`TT.subclass`, Corollary 6.7) and `eligibleTail _ (succ (succ ℵ₀))`, the two Tail-valued pieces are `retAmalgamationTail` of that class and `D.T`. `infra_general_tail_closed_under_subclass` makes the closure points of `general_tail_closed_under` an `EligibleSubclass`, and `retAmalgamationTail` is a threshold of that closure (`general_proposition_6_15`, then `{μ | labelSup fs < μ}`), so that side can be fed to a function that accepts an `EligibleSubclass`. `D.T` cannot. `Lemma83Data.hT` is only a `Tail`. `EvalCol83G.restrict` builds a `Lemma83Data` on any unbounded subset of a real Lemma 8.3 tail, including one that misses the testing class. An `EligibleSubclass` and that `Tail` need not meet in an unbounded set, so `T ⊆ D.T` is not provable from the hypotheses. Sorry left in place.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` each still depend on `sorryAx` (together with `propext`, `Classical.choice`, `Quot.sound`).

No strip steps labelled (s1)–(s4) are in `HOLES-NOTES.md` or `scratch/NEXT-PROMPT.md`.

### Handoff (Dec 9, after 2a43a570)
- `69165db9`: the diagonal returns a `Tail`, and `infra_general_tail_closed_under_subclass` is stubbed. `Lemma72SameLevel` also records `isolation_restrict`.
- `c3d1c71c`: `infra_72s_diagonal` proved. Axioms the standard three.
- `2a43a570`: the bound-closure set is an `EligibleSubclass`. Axioms the standard three. `general_tail_closed_under` stays the proved `Tail` form.
- `infra_84_tail` stays sorry. The statement asks for a subtail of an arbitrary `Lemma83Data.T`.
- Sorry count 52. Done 1641.
- Next leaf: `infra_84_joint_U_marg` (column 1, Section 8, no hard predecessor). aec.tex 3412: "the marginal of b over A_{H'} is the prescribed free extension." `MarkedPair.realizes` identifies `b/A` with `P.assign` of `A`, `StationaryPrescription.along` is the free lift of that assignment along `B.aAH`, and `Infra84Built.hfree` identifies the marginal in `U_{H'}` with `P.assign` of `A_{H'}`. The missing step is transport of `IsFreeLift` along those two `SameGaloisType`s, including the approximation sequence. `infra_85_core` was not started. aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### Ready subclass before Lemma 8.3 (stubs, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement costs for this fixed layout." (The prompt's lines 3401 and 3420 are these two sentences.)

Read-only check of the pieces:

| Piece | Output now | Eligible subclass? |
|---|---|---|
| `retAmalgamationTail` | `Tail` | The set is not `testingClosed` cut by `T5`. `general_proposition_6_15` returns exactly the set of `general_tail_closed_under`, which is `testingClosed C g` for the testing function of its presentation, and that set is already contained in `T5`. `retAmalgamationTail` then cuts by `labelSup fs < μ` (`GeneralPackage.lean` 227). That cut is `eligibleTail` at `succ (labelSup)`. `infra_general_tail_closed_under_subclass` plus `EligibleSubclass.tail` make the set an `EligibleSubclass`. The amalgam and retraction clauses are the existing proof. `retAmalgamationTail`'s statement stays a `Tail`. |
| `infra_72s_tied_of_isolated_mixed` | `EligibleSubclass` | Already. It is the testing tail of `infra_72_testing_tail`, not a call of `general_tail_closed_under`. |
| Strip `TT.subclass` | `EligibleSubclass` | Already (`infra_72_testing_tail`). |
| Corollary 6.7 | `EligibleSubclass` | Already (`infra_67s_realize_larger`, from `infra_67s_amalgam_at_mu`). |

None of the four is a `Tail` that cannot be an eligible subclass. `infra_84_ready_subclass` asks for `Infra84Ready` on the whole eligible subclass. `infra_84_tail` builds `D` by `infra_83_values_general` on that class, so `D.T ⊆ E`, and readiness is on `D.T`. `infra_84_determine_general` uses that `D` instead of `Lemma83Data.of hpres`.

`infra_freeLift_congr_src` and `infra_freeLift_congr_tgt` live next to `IsFreeLift` (`AEC/Section6/FreeExtension.lean`). Each concludes one free lift, not the marginal of Lemma 8.4. `joint_U_marg` is `MarkedPair.realizes`, `StationaryPrescription.along`, `Infra84Built.hfree`, and these two. `IsTiedFreeMixed` is a different predicate. No mixed transport is added in this stub; `joint_C_marg` adds one only if the fill cannot read the marginal off `IsFreeLift`.

### infra_84_ready_subclass proved (Dec 9)
The class is the retraction subclass of the mixed tail of Corollary 6.7's subclass of the strip testing tail, cut by `eligibleTail` at `succ (succ ℵ₀)`. Same-level Lemma 7.2 is `isolation_free` at `ℵ₀` and `isolation_restrict`. The mixed clause is `infra_72s_tied_of_isolated_mixed`. Readiness is the whole class. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_tail proved (Dec 9)
`infra_84_ready_subclass` is the eligible class `E`. `infra_83_value_iso` cuts it to a subclass on which marked pairs at one level are isomorphic, and `infra_83_values_general` builds the template there, so `D.T ⊆ E`. Readiness restricts from `E` to `D.T`. The order arrows are `infra_83_order_arrows`, and the presentation clause is the one in `infra_83_from_values`. `infra_84_determine_general` uses this `D`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` still depend on `sorryAx`, because the joint-type steps are unfinished. The other axioms are the standard three.

### Handoff (Dec 9, after e492e26c)
- `46d2087a`: stubs. Ready subclass before Lemma 8.3; free-lift transport. The prompt is `scratch/NEXT-PROMPT-84.md`.
- `6e8aff1c`: `infra_72s_ret_subclass` proved. Axioms the standard three.
- `e492e26c`: `infra_84_ready_subclass` proved. Axioms the standard three.
- `98a038da`: `infra_84_tail` proved. `D` is `infra_83_values_general` on the ready class. Axioms the standard three.
- Sorry count 53. Done 1644.
- Next leaf: `infra_freeLift_congr_src` (column 1, Section 6). Move `ApproximationSequence` and `IsMajorityValue` across `SameGaloisType p p' e' (Equiv.refl _)`, and reindex the free-lift equivalence by `e'.symm.trans e`. Then `infra_freeLift_congr_tgt`. `joint_U_marg` is `MarkedPair.realizes`, `StationaryPrescription.along`, `Infra84Built.hfree`, and these two. No mixed transport was added. The strip steps (s1)–(s4) are in `scratch/NEXT-PROMPT-84.md`. `infra_85_core` was not started.

### infra_84_joint_C_marg proved (Dec 9)
`Infra84Frame.hb` is `SameGaloisType` of the image mark with `P.assign` of `C`. `StationaryPrescription.along` is an untied `IsFreeLift` of the assignment, so it does not give `General.IsTiedFreeMixed`. The mixed transports `infra_79s_tiedFreeMixed_left_congr` and `infra_79s_tiedFreeMixed_right_congr` already exist, and `infra_82_mark_tied_general` assembles them with `P.TiedAlongGeneral`. That hypothesis is aec.tex 3303 ("for every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension of p_X") and is already a hypothesis of `lemma_8_4`. The commuting square is `hsq`, the source realization is `MarkedPair.realizes`, and the image realization is `hb`. The `T'` form matches `iso.onY` of `b` with `M'.b` by `iso.preserves_mark` and `iso.markMap`. No new mixed-transport stub. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_joint_U_marg left sorry (Dec 9)
The planned assembly is `MarkedPair.realizes`, `StationaryPrescription.along`, `Infra84Built.hfree`, and the two free-lift congruences. Those congruences stay sorry, for the reason above. A direct reading of the Galois conjunct is `infra_galois_transport_permitted` along `layU`: `hglue` says `incl ≫ layU = aAH ≫ layA`, so the mark in `Y` and the marginal in `U_{H'}` read over `A` have the same type. The approximation-sequence conjunct is not part of that transport. `IsFreeLift` asks for an `ApproximationSequence` of the mark whose majority lists live in `U_{H'}`. Lemma 6.9 (`infra_69s_exists_seq`) produces one on an eligible subclass, from `IsWorkingPackage`, with `τ < ν`. `infra_84_joint_U_marg` assumes neither the package nor that subclass. Sorry left in place.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are provisional. Each still has axiom `sorryAx`, together with `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) in `scratch/NEXT-PROMPT-84.md` were not started.

### Handoff (Dec 9, after d1d6f810)
- `d11a98cd`: `infra_freeLift_congr_src` stays sorry. The Galois conjunct needs amalgamation, and the approximation sequence has no host-level bound for diagram transport.
- `a914ec24`: `infra_freeLift_congr_tgt` stays sorry. The target host of the majority list need not be the new host.
- `d1d6f810`: `infra_84_joint_C_marg` and `infra_84_joint_C_marg_prime` proved from `infra_82_mark_tied_general` and `P.TiedAlongGeneral`. Axioms the standard three.
- `infra_84_joint_U_marg` stays sorry. `infra_84_joint_C` is open.
- Sorry count 51. Done 1645.
- Next leaf: `infra_84_joint_C` (column 1, Section 8). aec.tex 3405 and 3412: inside `T`, the joint with the mark is the mixed free lift over `C`. `F.ready.mixed` is mixed Lemma 7.2. The extension type is the host arrow `uT` (`hsq`). `infra_85_core` was not started.

### Push uses same-level amalgamation (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed levels, C has amalgamation."

Read-only check of `layU`. `Infra84Built.UH` is a `W.Object F.M.μ F.M.hμ`, and `layU` is a `SystemArrow` from `W.asSystem F.M.hμ F.M.Y` to `W.asSystem F.M.hμ UH`. Both ends are at level `F.M.μ`. `Infra84Frame.hM` says `M.μ = ν`. The arrow is same-level, so `General.AmalgamationAt` at `q.hν` is the right hypothesis, not a mixed amalgamation. `infra_84_joint_U_marg` already takes that hypothesis at `F.M.hμ` and passes it to the push. The push also records `ρ = q.ν` and `p.ν ≤ q.ν`, which `infra_79s_trans_at` uses at that level.

### infra_84_joint_U_marg proved (Dec 9)

interpretation (aec.tex 3409–3412). "The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension."

The free-lift witness for `b` over `A` is the mark, read along the identity. `infra_freeLift_push_tgt` sends that witness along `layU`. The push does not change the base: the resulting tuple still sits over `A`, with inclusion `M.incl ≫ layU`. `hglue` is `congrArg` on that whole inclusion, and `Language.Embedding.comp_refl` drops the identity, so the inclusion is `aAH ≫ layA`. That is the inclusion of the `A_{H'}`-tuple read back along `aAH`, which is the Galois conjunct of the stated free lift. The length-zero sequence has an empty row index. `IsFreeLift`'s majority clause does not read the query list, so the same sequence is a majority witness for queries from `A_{H'}`. `infra_freeLift_congr_src` is not used: the source is already the mark, and the base change is this restriction identity. The edge from `infra_freeLift_congr_src` is removed. Axioms the standard three.

### infra_84_joint_C proved (Dec 9)

interpretation (aec.tex 3405 "b/C and b'/C are the prescribed free extensions", and 3412 "each bounded tuple of U, together with b, is isolated over A"). `F.ready.mixed` is Lemma 7.2 with `A` at `M.μ` and `C` at `μ`. The extension is `infra_galois_transport_permitted` along `uT`, and `hsq` rewrites the inclusion by `congrArg`. The mark is finite because it realizes a finite prescription, so `#(b ⊕ u) < M.μ`. The marginal hypothesis is the mark, matched to the first summand by `cases` on the tuple equality. Axioms the standard three.

`infra_84_joint_Cprime` stays sorry. Its isolation hypothesis is `IsRelativelyIsolated` of the joint in `U`, and the conclusion is the mixed free lift of the image joint in `U'`. Lemma 7.2 needs the fragment of that image joint. The isomorphism `U ≃ U'` is not applied to the fragment in the statement.

### Handoff (Dec 9, after dd380322)
- `de25479f`: `infra_84_joint_U_marg` proved. The mark pushes along `layU`, and `hglue` is the reading back along `aAH`. Axioms the standard three.
- `dd380322`: `infra_84_joint_C` proved by `F.ready.mixed`. `infra_84_joint_restrict` moved from provisional to done because that dependency closed. `infra_84_joint_Cprime` stays sorry: its fragment is the joint in `U`, not the image joint in `U'`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.
- Sorry count 47. Done 1650.
- Next leaf: `infra_84_joint_U` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `F.ready.same` asks for a `σ` with `ℵ₀ ≤ σ < M.μ` and `# (b ⊕ u) ≤ σ`. The statement does not give `ℵ₀ < M.μ`, so there is no such `σ` when the level is `ℵ₀`. `A_{H'}` is an object at `B.base.hμ`, and `hlev'` only equates the cardinal with `M.μ`. `infra_85_core` was not started.

### Joint bound and image isolation (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper).

(a) aec.tex 2088, Convention 5.1: "An eligible level is an infinite cardinal belonging to the class of cardinals on which the particular construction under consideration has been established." That is `WorkingScheme.eligible_infinite`: `ℵ₀ ≤ μ`, not `ℵ₀ < μ`. The strict bound is already on the frame. `testingClosed` is "Levels of a closure tail strictly above `ℵ₀`", and `Infra84Ready.hembed` supplies a testing tail containing `F.T`. Since `F.ν ∈ F.T`, `(TT.mem).2.1` is `ℵ₀ < F.ν`, and `hM` rewrites it to `ℵ₀ < M.μ`. `infra_84_joint_U` keeps its statement.

(b) aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A." aec.tex 3413: "The argument applies both to (8) and to the specified image inside T'." `infra_84_iso_isolated` sends that isolation along `F.iso : U ≃ U'` over `A`. `infra_84_joint_Cprime` will apply `F.ready.mixed` to the image fragment, with parameters carried by `iso.onX` and entries by `iso.onY`. The stub does not conclude the mixed free lift.

### Handoff (Dec 9, after 1207e675)
- `1207e675`: stub. `infra_84_joint_U` is unchanged. `ℵ₀ < M.μ` is derived from `F.ready.hembed` and `testingClosed` (`(TT.mem).2.1`), not added as a hypothesis. `infra_84_iso_isolated` is the new open leaf; `infra_84_joint_Cprime` is blocked on it.
- `infra_84_joint_U` stays sorry. `F.ready.same` at `σ = #(b ⊕ u) + ℵ₀` is available once `ℵ₀ < M.μ` is read off the testing tail, and the marginal matches by `cases` on the tuple equality. The call still needs `A_{H'}` as a `W.Object F.M.μ F.M.hμ`. It is a `W.Object B.base.μ B.base.hμ`, and `B.hlev' : B.base.μ = F.M.μ` does not let `▸` retarget `W.Object`.
- `infra_84_iso_isolated` stays sorry. A vertexwise inverse is permitted by coherence (`K.coherence` on each vertex, then `W.coherent`), and `diagram_preserved` along `iso.onY` moves the isolating diagram. The last square, from the original host to `U'`, does not elaborate: `iso.onY` is typed at `F.M.Y`, while the Galois witness's host is `asTuple.host`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.
- Sorry count 48. Done 1650.
- Next leaf: `infra_84_iso_isolated` (column 1, Section 8). aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A." `infra_85_core` was not started.

### infra_84_joint_T and infra_84_joint_Tprime stay sorry

aec.tex 3412: "Lemma 7.2 determines its joint type." aec.tex 3413: "The argument applies both to (8) and to the specified image inside T'." The stated conclusion is `SameGaloisType` of `jointT` (resp. `jointT'`) with `jointUH`. `infra_84_joint_params` turns that into an equality of the `(b, u)` readings over `A_{H'}`. Those readings are not the same proposition: `infra_84_joint_U` concludes `IsFreeLift` along `aAH` (Galois type of the source with the layout tuple read back over `A`, plus a majority sequence), and `infra_84_joint_restrict` concludes `IsTiedFreeMixed` along `aAH` only after `aAH ≫ jAH = aC`, which is not a field of `Infra84Built`. `infra_610s_unique` identifies two `IsTiedFreeMixed` lifts, on a tail it constructs, and the layout side is not an `IsTiedFreeMixed`. The frame does not place `ν` on that uniqueness tail. The image in `T'` has the same gap. Sorry restored; nothing in the statements was changed.

The strip steps (s1)–(s4) were not started.

### Handoff (Dec 9, after 1e0d2b79)
- `885bd282`: `infra_84_iso_isolated` proved. Isolation of `(b, u)` passes along `U ≃ U'` by `diagram_preserved`, with parameters under `iso.onX` and entries under `iso.onY`. Axioms the standard three.
- `fdc966ec`: `infra_72s_same_level_congr`. INTERPRETATION, aec.tex 3118. `subst` on the cardinal; membership proofs agree by proof irrelevance.
- `f0801632`: `infra_84_joint_U` proved at `B.base.μ` with `σ = #(b ⊕ u) + ℵ₀`. `8e1d26a1` records the edge.
- `f50ac08c`: `infra_84_joint_Cprime` proved. The image fragment is `infra_84_iso_isolated`; `F.ready.mixed` is Lemma 7.2 for it.
- `1e0d2b79`: `infra_84_joint_params` and the `T'` twin. The amalgam of the `(b, u)` equality identifies the coordinates of `z` by the commuting square.
- `infra_84_joint_T` and `infra_84_joint_Tprime` stay sorry (see above).
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`.
- Sorry count 43. Done 1655.
- Next leaf: `infra_84_joint_T` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_85_core` was not started.

### Ready uniqueness (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION. aec.tex 3412: "Lemma 7.2 determines its joint type." aec.tex 3413: "The argument applies both to (8) and to the specified image inside T'." aec.tex 2710: "There is a specified actual type p_B over B, called its free lift, extending p." `Infra84Ready.unique` is the uniqueness half of `infra_610s_unique` on the ready class: two `IsTiedFreeMixed` lifts along one permitted arrow, at levels `ν ≤ μ` in `T`, are one `SameGaloisType`. `infra_84_ready_subclass` stays proved. Its class is cut by that theorem's tail with `EligibleSubclass.inter`, and the older clauses restrict along the inclusion. `infra_84_tail` restricts `unique` the same way. `infra_84_layout_tiedFree` is the layout tuple as `IsTiedFreeMixed` along `aAH`, the arrow of the `T` reading from `infra_84_joint_restrict` (which uses `B.aAH ≫ B.jAH = F.aC`). It does not conclude the joint with `z`. `infra_84_joint_T` and `infra_84_joint_Tprime` will apply `F.ready.unique` to that pair and then adjoin `z`.

### infra_84_layout_tiedFree stays sorry

The stated conclusion is `General.IsTiedFreeMixed B.aAH` of `(b, u)` in `U_{H'}`. `infra_84_joint_U` concludes `IsFreeLift` along `aAH`. That clause does not yield tied freeness: `AEC/Audit/FreeFromVacuous.lean` records that the majority witness need not read the query, and `infra_84_joint_C_marg` (aec.tex 3405 "b/C and b'/C are the prescribed free extensions") already says the untied `IsFreeLift` of an assignment does not give `General.IsTiedFreeMixed`. The tied marginal uses `P.TiedAlongGeneral`, which this statement does not assume. `infra_84_joint_restrict` is tied freeness of the `T` reading, not of the layout tuple. Sorry kept; the statement was not changed.

### infra_84_joint_T and infra_84_joint_Tprime stay sorry

aec.tex 3412: "Lemma 7.2 determines its joint type." `F.ready.unique` asks `qB.ν = μ` and `qB'.ν = μ` for the common base level `μ`. The layout tuple is hosted at `F.M.μ`, and `B.hlev'` makes that the level of `A_{H'}`. The `T` reading from `infra_84_joint_restrict` is `(⟨F.μ, …, F.Tt, …⟩).restrict B.jAH`, so its host level stays `F.μ`. The frame has `ν < μ` (`F.hνμ`) and `M.μ = ν`, so `F.μ` is not the level of `A_{H'}`. The two lifts are not a pair `unique` can be applied to. The image in `T'` has the same host. Sorry kept.

### Section of the T reading (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION. aec.tex 2802: "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section." aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_84_layout_tiedFree` now takes `hTA : P.TiedAlongGeneral`, the hypothesis already on `infra_84_built` (line 39), passed through `infra_84_layout_type_general` into `infra_84_joint_T` and `infra_84_joint_Tprime`. `infra_84_T_section` says the reading of `(b, u)` in `Tt` over `A_{H'}`, hosted at `F.μ`, has the same Galois type as a tuple over `A_{H'}` hosted at level `B.base.μ`, and the same for `Tt'` through `iso`. The index equiv is `Equiv.refl`. `F.ready.unique` will be applied to that section and the layout tuple, both hosted at the base level, and `infra_79s_trans_at` carries the equality back to the reading in `Tt`.

### infra_84_built_embed proved (Dec 10)

The proof now composes the universal-strip embedding with Corollary 6.7 and targets
`(D.val (stripAppend J (RetFiber ν)) hJs).X`. The level equality is eliminated inside a local
helper polymorphic in an independent strip index `I`; this avoids dependent elimination over an
index expression that itself contains `ν`. At the common level, `diagram_empty` and `diagram_iso`
give a structural isomorphism from the testing-tail presentation to the Lemma 8.3 value. The
composed arrow is permitted, and Corollary 6.7 gives its extension into `C`.

Verified with `lake build AEC.Section8.infra_84_built_embed`; `#print axioms` reports only
`propext`, `Classical.choice`, and `Quot.sound`. The separate `infra_84_built` theorem still has
its own `sorry`. The board now marks this node done, marks `infra_615T_scheme_arrow_glue` done,
and reopens `infra_84_built` now that its dependency is complete.

