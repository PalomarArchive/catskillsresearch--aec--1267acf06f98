### Definition 11.8: jointly fresh lists are distinct occurrences (Dec 8) — interpretation, NOT a repair

`JointlyFreshIndexed` now also requires `i ↦ ⟨label i, val i⟩` to be injective. aec.tex 4458:
"A list of coordinates in an extension Y of X, with individual active labels, is jointly fresh
over X if it is a sublist of the complementary pieces for some such extension of the pieces of
X. ... Coordinates are regarded as occurrences in their designated vertex sorts." A sublist of
the complementary pieces has no repeated occurrences. Without it Claim 11.10 (`FreshUniqueness`)
was false: `b⁰ = (a, a)` and a distinct `b¹ = (c, d)` from a complement of size ≥ 2 would both be
fresh, and no pair of injective arrows identifies them. Proved users fixed: `infra_11_12_finite_chain`
(the sequence comes from an embedding ℕ ↪ C_s), two audit witnesses (singleton / empty index).

### Claim 11.10 restated for the zero-axis base change (Dec 8) — interpretation, NOT a repair

Three statement changes, so that the zero-axis case is what aec.tex 4486 says it is ("At zero
axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a
whole pointed base are the underlying K-types: an amalgam or type identification over that base
already fixes the point."):
1. **Types use the paper's arrows.** `SamePointedGeometricType` / `DiagramsDiffer` now amalgamate
   by `PointedSystemMap` (new, PointedSystem.lean): "An arrow X → Y is a commuting family of
   pointed strong embeddings for which a witnessing partition for X extends to a witnessing
   partition for Y" (aec.tex 4338), with `GeometricSystem.IsWitnessingPartition`; aec.tex 4332:
   "The basis partition witnesses the definition; it is not named in the system structure." The
   old form used `GeometricArrow`, which carries the *named* pieces into the *named* pieces of
   the amalgam; that made a type identification demand a free amalgam of two whole bases, which
   the zero-axis argument (an ordinary K-amalgam) does not give. `GeometricArrow` itself is
   unchanged (it is the arrow once pieces are chosen, Theorem 11.9(2) "Choose pieces of X, extend
   them to pieces of Y and Z").
2. **Levels.** "at all sufficiently closed uniform levels µ" (aec.tex 4466): `claim_11_10` and its
   chain now give `∃ T, (∀ κ, ∃ μ ≥ κ, μ ∈ T ∧ μ.IsStrongLimit) ∧ ∀ μ ∈ T, ...` instead of all
   strong limits above a threshold; at zero axes `T` comes from Proposition 10.7. For that,
   10.7's class is now `StrongTail W.eligible T` (Tail + strong limits cofinal): `st_tail` closes
   the closure tail also under `σ ↦ 2^σ` (`general_closedTail_under`), aec.tex 4074 "a
   sufficiently closed level". Threaded through the 10.7 chain with no proof changes.
3. **Standing hypotheses.** The 11.10 chain takes `hD0 : D.LamClosed` and `hls0 : ls K ≤ D.lam0`:
   D is the minimal data of Proposition 10.2 (aec.tex 3990 "There is a sufficiently closed
   single-model level λ₀"), which 10.7 requires.
Pre-decomposed: `infra_11_10_zero` (assembled, no own sorry) = `infra_11_10_zero_ktype` (K-amalgam
of the roots over X_∅ identifying the tuples, from 10.7 at its levels) + `infra_11_10_zero_lift`
(that amalgam is a pointed zero-axis type identification: copy, Δ, basis of the point set, both
maps extend bases).

### `infra_11_10_zero_lift` DONE (Dec 8); `MinimalData.Delta_strong` — interpretation, NOT a repair

`MinimalData` gains `Delta_strong`: strong embeddings retain Δ. aec.tex 4140: "The enumeration of
its distinguished M₀ retains the fixed stabilized diagram ∆ under the strong colimit
embeddings"; 4064 "Fix the stabilized diagram ∆ of this entire enumeration" (a diagram of the
enumeration, so an invariant of its type, preserved by strong embeddings). Without it Δ was an
arbitrary predicate and a K-amalgam of pointed models need not be pointed, contradicting 4486
"an amalgam or type identification over that base already fixes the point". Supplied by
`infra_10_2_delta` (still proved) and the audit witnesses (Δ = True).
`infra_11_10_zero_lift` proved: the amalgam N with copy `h₀ ∘ copy`, and a basis of `P(N)`
extending each image of named pieces (`exists_point_basis`, new PointBasis.lean: Zorn + finite
character + `infra_10_5_indep_subset`; images independent by `infra_10_7_image`), is a pointed
zero-axis system and both maps are `PointedSystemMap`s. The lift takes `hls0` and `λ₀ ≤ ‖Y_t‖`
(from the uniform level μ > λ₀, which `zero_ktype` now also states for its class T).

### `infra_11_10_zero_ktype` — what remains (Dec 8, notes for the next fill)

Paper: aec.tex 4486 "At zero axes this is the base-change calculation of Proposition 10.7 ...
All objects at the level have full P-rank by Corollary 10.10." The fill needs, in order:
1. **Root size = μ.** aec.tex 4316: "All model sizes exceed the threshold of Corollary 10.10.
   ... At an eligible uniform level µ, all vertices have size µ." This is a *consequence* of
   Cor 10.10's rank clause ("|P(M)| = rk(P(M)) = ‖M‖"), not part of Definition 11.1. Lean's
   `corollary_10_10` gives only `#P(M) = ‖M‖` (and carries an extra `DiagramRestricts`
   hypothesis), and `UniformAt` does not bound vertex sizes. Tried adding "every vertex has size
   μ" to `UniformAt`: it breaks the proved `infra_14_3_base` (pieces of size γ, vertex sizes not
   given), so it was reverted. The right fix is Cor 10.10's rank clause plus the Section 11
   standing hypothesis "All model sizes exceed the threshold of Corollary 10.10".
2. **Freshness ⇒ independence over the base.** Zero-axis fresh `b` lies in `H_Y \ f(H_X)`, so
   for every finite independent `F ⊆ P(X_∅)`, `F.map f ++ b` is independent (exchange in the
   pregeometry of Theorem 10.5; `infra_10_5_exch_finite`, `infra_10_5_indep_subset`).
3. **Transport to a 10.7 object.** `PointedCopies.IsLargeObject` asks `B = C.toPointed X`
   literally; use Prop 10.6's clause "every pointed model of size μ is copy-isomorphic to an
   object" and transport along the isomorphism.
4. **Product types are unique.** 10.7 (forward) makes both tuples `IsProductOverBase`; the
   K-amalgam identifying two products over the same base is the same core fact as
   `infra_10_7_st_uniq` / `infra_10_6_pB` uniqueness (successive applications of 10.6's unique
   nonalgebraic extension). Fill those first.

### Claim 11.11 restated: tied notions, bounded clause at 7.13's levels (Dec 8) — interpretation, NOT a repair
- Paper: "Theorem 7.13. Let b = (b_i)_{i < δ} be a bounded product-independent list of finite tuples
  over X at a sufficiently closed eligible level." (aec.tex 3270); Claim 11.11 proof (4520): "Realize a
  finite product successively by free lifts along a chain of extensions ... A bounded jointly fresh list
  is consequently product-independent in the sense of Theorem 7.13."
- `infra_11_11_dominated` asserted the bounded clause on the arbitrary tail of the free-lift step. Now it
  returns a subtail `T' ⊆ T` (Theorem 7.13's eligible subclass ∩ the fresh-singleton levels); the
  free-lift and product clauses pass to `T'` (`FreeLiftFresh.mono`, `FiniteFreshProduct.mono`).
  `infra_11_11_free_lift` (open) now also says its tail is an eligible subclass (Theorem 6.10's
  "sufficiently closed" levels), so the intersection is still unbounded.
- `FreeLiftFresh` / `FiniteFreshProduct` used the untied `IsFreeLift` / `IsFiniteProduct`, which are
  degenerate (`AEC/Audit/FreeFromVacuous.lean`). They now use the repo's tied Theorem 6.10 / Prop 6.12
  (`General.IsTiedFree`, `General.IsFiniteProductTied`); the finite clause is stated on the singleton
  types of `freshList` ("Finite jointly fresh tuples have the product of their singleton types", 4506).
  `[CategoricalUnbounded K]` added to claim_11_11 / assemble / remaining / dominated (aec.tex 489,
  needed by Theorem 7.13).
- Decomposition: `infra_11_11_fresh_pi` (the list is `General.ProductIndependentTied`),
  `infra_11_11_fresh_one` (fresh singleton type unique per label, aec.tex 4504 "the unique fresh
  singleton type given by the claim"), `infra_74_alldom_reindex` (Def 7.4 under reindexing).
  `infra_11_11_dominated` is proved from these and `general_theorem_7_13_scheme` (1a) and (3).
- OPEN fidelity question (not changed here): Claim 11.11 is stated for an arbitrary `WorkingScheme`
  with arbitrary `SchemeFace` bijections, while the paper's claim sits inside Theorem 11.9's proof
  for the Section 11 scheme (pointed systems, Claim 11.10). `infra_11_11_fresh_one` (uniqueness of
  the fresh singleton type) may be unprovable at that generality; it is the paper's use of Claim
  11.10 (11.10's nodes belong to the other agent).
- `infra_10_10_rank` DONE: a basis consists of points; P(M) ⊆ cl_M(Q) so ‖M‖ = |P(M)| ≤ |Q| + λ₀
  (`infra_10_5_card`, Theorem 10.5(3)); |Q| ≤ |P(M)|; and ‖M‖ > λ > λ₀ forces |Q| = ‖M‖.

### Claim 11.11 restated for the scheme G_L of Theorem 11.9's proof (Dec 8) — interpretation, NOT a repair
- Paper: Theorem 11.9's proof, aec.tex 4482 "Refine the levels using Proposition 11.7. All the
  one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the
  proof is given in four claims."; 4504 "For each active s, let p_{s^X} denote the unique fresh
  singleton type given by the claim"; Prop 11.7 (4426) "with its actual system isomorphisms and its
  arrows from Definition 11.1".
- Claim 11.11 was stated for an arbitrary working scheme and arbitrary `SchemeFace` bijections, where
  uniqueness of fresh singleton types has no source. New `GLSchemeData W D n L` (Claim1111.lean): the
  scheme's own faces (`GLFace`, uniform at the level), permitted arrows ↔ pointed geometric arrows
  with agreeing faces (the `proposition_11_7` fields), and Claim 11.10 (`FreshUniqueness`) at its
  levels — the refined levels on which 11.9's claims are proved in order. `FreeLiftFresh`,
  `FiniteFreshProduct`, `BoundedFreshHull` now read X, Y, hosts through these faces, and the
  geometric arrows are pointed (Def 11.1 arrows).
- `infra_11_11_fresh_one` now holds at every level of G_L (no tail), proved from Claim 11.10 for the
  one-coordinate tuple and the new stub `infra_11_11_type_bridge` (4486: pointed type
  identifications are G_L Galois types). `infra_11_11_dominated` uses only Theorem 7.13's levels.
- Open (for the 11.9 assembly, not touched here): the levels of G_L must lie inside Claim 11.10's
  level set; `claim_11_10`'s output set is unbounded but not stated as an eligible subclass.

### `infra_11_10_zero_ktype` — decomposition (Dec 8)
INTERPRETATION, not a repair of the English proof. aec.tex 4486: "At zero axes this is the base-change calculation of Proposition 10.7 ... an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10." The levels T are the strong-limit levels of Prop 10.7's class above its thresholds and Cor 10.10's. The root `X_∅` (size μ by `infra_11_10_zero_card`) is copy-isomorphic to an object of the pointed scheme (IsPointedScheme clause 3), giving a large base `B`; each jointly fresh tuple is a list of points independent over `B` (`infra_11_10_zk_fresh_indep`, moved along the isomorphism by `infra_11_10_zk_transport`), so `infra_10_7_same_type` identifies it with the known product of `infra_10_7_known_product`; the two amalgams are glued over that product at the closed level μ (`infra_11_10_zk_glue`; amalgamation is only used at closed levels, aec.tex 457).

### Claim 11.10's type read in G_L; Prop 11.7's arrows are Definition 11.1's (Dec 8) — interpretation, NOT a repair
- Stumped point: `infra_11_11_type_bridge` had to turn Claim 11.10's `SamePointedGeometricType`
  (a common *arbitrary* pointed system Z, maps `PointedSystemMap`) into a Galois type of the
  working scheme, whose objects are uniform systems and whose arrows were the piece-preserving
  `GeometricArrow`s. Neither obstacle is in the paper.
- (a) aec.tex 4332 "At uniform level µ we require |H_s| = µ for every s ∈ L. The resulting scheme is
  denoted G_L"; Claim 11.10 (4484) "all jointly fresh tuples with those labels have the same type
  over X" is a type of `G_L`, proved "at level µ" (4494 "Build a tree of extensions of X at level
  µ"). `SamePointedGeometricType D μ …` now asks the common system to be uniform at `μ`. At zero
  axes the K-amalgam is cut to size `µ` by Löwenheim–Skolem and coherence (new stub
  `infra_11_10_zero_shrink`), and the vertex sizes come from Corollary 10.10's rank clause (new stub
  `infra_11_10_zero_card`; 4316 "All model sizes exceed the threshold of Corollary 10.10. … At an
  eligible uniform level µ, all vertices have size µ"); the zero-axis levels are cut above that
  threshold. At positive axes `infra_11_10_separating` now starts from "different types in `G_L`",
  as in the paper (4488 "suppose two finite jointly fresh tuples b⁰, b¹ have different types over X").
- (b) aec.tex 4338 "An arrow X → Y is a commuting family of pointed strong embeddings for which a
  witnessing partition for X extends to a witnessing partition for Y"; 4332 "The basis partition
  witnesses the definition; it is not named in the system structure"; Prop 11.7 (4426) "with its
  actual system isomorphisms and its arrows from Definition 11.1". `proposition_11_7` (and
  `infra_11_7_objects`/`_remaining`) and `GLSchemeData` now say: permitted arrows ↔
  `PointedSystemMap`s through the faces (`SchemeFacesAgreeP`); every Definition 11.1 arrow between
  objects is a scheme arrow; every pointed system uniform at an eligible level is literally the face
  of an object (the objects of `G_L` are the systems). The old object clause (some object with an
  unrelated carrier bijection) did not connect a system to the scheme's own face.
- `GeometricArrow` stays as the arrow "once pieces have been chosen" (Theorem 11.9(2)), and is
  still what Def 11.8 freshness and Claim 11.11's hypotheses are stated with.

### `infra_11_10_zk_fresh_indep` proved (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4486 "At zero axes this is the base-change calculation of Proposition 10.7. Types in
  the pointed scheme over a whole pointed base are the underlying K-types"; 4332 "The basis partition
  witnesses the definition"; 4026 (Theorem 10.5) "the preceding finite independence is the
  independence relation of a finitary pregeometry"; 4031 strong embeddings over M₀ "preserve and
  reflect finite closure"; 4012 "Products are permutation invariant, so independence is a property
  of the finite set".
- Proof: on zero axes the only face is ∅; `Y`'s root piece is independent in the point matroid of
  `Y_∅` (reflected from the top along `Y.le`); it is `f[H_∅(X)] ⊔ C_∅` with the fresh entries in
  `C_∅`; `P(X_∅) = cl(H_∅(X))` (Def 11.1 span) maps into `cl(f[H_∅(X)])` (`infra_pm_closure_map`),
  so `infra_pm_skew` keeps `f[F] ∪ {b_i}` independent; permutation invariance (`ProductAxioms.perm`)
  gives the listed order. The statement gains Claim 11.10's standing `hls0 : ls K ≤ λ₀` (already a
  hypothesis of `claim_11_10` and `infra_11_10_zero_ktype`; Theorem 10.5's pregeometry needs it).
- `general_proposition_7_5_scheme_embed` (aec.tex 2900) pre-decomposed: `infra_75s_embed_section`
  (mixed downward section of the larger target through which `X → N` factors, 2103/2114),
  `infra_75s_embed_down` (type of `b'` computed in the section), `infra_75s_embed_same` (the
  recursive copy construction at one level). Interpretation: "also into a larger target" (2900)
  is read through the mixed downward clause of Def 5.2(2).

### Duplicate merged: `infra_11_10_zk_root_card` deleted, `infra_11_10_zero_card` kept (Dec 8) — bookkeeping, not a repair
- Both proved "the root of a zero-axis pointed system uniform at µ has size µ" from Corollary 10.10's
  rank clause (aec.tex 4146 "for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖";
  4316 "At an eligible uniform level µ, all vertices have size µ"; 4486 "All objects at the level
  have full P-rank by Corollary 10.10"). `infra_11_10_zero_card` is the more general one (every
  vertex, no `LamClosed` hypothesis), so `infra_11_10_zero_ktype` now cites it and the node and file
  `infra_11_10_zk_root_card` are deleted. (The `infra_11_10_zero_ktype` decomposition note above
  that mentions `zk_root_card` now refers to `infra_11_10_zero_card`.)

## Claim 11.13 restated for G_L (Dec 8) — interpretation, not a repair

- `claim_11_13`, `infra_11_13_assemble`, `infra_11_13_remaining` now take `GLSchemeData W D n L` and return an
  `EligibleSubclass W.eligible T` on which both clauses hold (`ComplementsAllDominated`, `ComplementsEmbed`,
  `AEC/Section11/Claim1113.lean`). aec.tex 4482 "Refine the levels using Proposition 11.7 ... The rest of the proof
  is given in four claims"; 4546 "The list b is product-independent by Claim 11.11"; 4548 "A prescribed matching of b
  into another extension gives the same whole type over X, by Claim 11.11. Primeness of the all-dominated object
  therefore gives the desired arrow fixing X and realizing that matching."
- The embedding is a permitted scheme arrow (Definition 11.1 arrow, 4338), not a piece-preserving `GeometricArrow`.
- `EnumeratesComplements` lists each complementary coordinate once (injective on label/value), as "enumerating"
  (4544) and Claim 11.11's "jointly fresh" lists (4458) require. Interpretation.
- `infra_11_11_remaining` / `claim_11_11` now also return `EligibleSubclass W.eligible T` (needed to refine further).
- `infra_11_13_above` (θ-threshold form) deleted as obsolete. New stubs: `infra_11_13_enum_fresh`,
  `infra_11_13_dom_hull_embed` (Claim 11.11 hull + Theorem 7.9 embedding), `infra_11_13_dom_onto` (4546 V = U),
  `infra_11_13_dom_transport` (all-domination along the onto arrow).

### Claim 11.10's levels are an eligible subclass of the strong limits (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4466 (Theorem 11.9) "at all sufficiently closed uniform levels µ"; 4482 "Refine the levels
  using Proposition 11.7"; 2130 (Convention 5.3) eligible subclasses are unbounded and "closed under suprema
  of strictly increasing countable sequences"; the proof of 11.10 uses strong limits (tree of extensions,
  4494).
- `claim_11_10`, `infra_11_10_assemble`, `infra_11_10_remaining`, `infra_11_10_zero`, `infra_11_10_zero_ktype`
  now output `EligibleSubclass {μ | μ.IsStrongLimit} T` instead of "unboundedly many strong limits in T";
  the redundant hypothesis `μ.IsStrongLimit →` is dropped (it follows from `T ⊆ S`). Built from Prop 10.7's
  class (now countably sup-closed, previous entry) by the threshold refinement (`EligibleSubclass.tail`),
  with new helpers `infra_11_10_strongLimit_sup` and `infra_11_10_level_eligible` in
  `infra_11_10_zero_ktype.lean`. No other consumer of `claim_11_10`.

## Theorem 11.9 restructured along the paper's induction (Dec 8) — interpretation, not a repair

- `theorem_11_9` / `infra_11_9_assemble` / `infra_11_9_remaining`: levels are `EligibleSubclass Set.univ T`
  (unbounded and countably-sup-closed, Convention 5.3) instead of merely unbounded; aec.tex 4466 "at all
  sufficiently closed uniform levels µ", 4549 "We prove the two assertions in order, by the number of axes", 4553
  "Refine the levels using Proposition 11.7". Intersections of merely unbounded classes can be empty, so the
  induction needs closed classes. Standing hypotheses `D.LamClosed`, `ls K ≤ D.lam0` (4316, as in Claims
  11.10/11.13) added.
- `infra_11_9_remaining` is now proved by induction on `Admissible` from three stubs:
  `infra_11_9_first_zero` (4549 root), `infra_11_9_first_step` (4551, lower shape's two assertions give the first
  assertion for `extendFamily n L Q`), `infra_11_9_second` (4553–4557, first assertion ⇒ second, on a refined
  class: Prop 11.7 on the categoricity levels ∩ Claim 11.10's, then Claims 11.12/11.13 and the back-and-forth).
- Deleted: `infra_11_9_extend` (no induction, arbitrary `L`), `infra_11_9_amalgam` (was stated for an
  arbitrary unbounded `T`, i.e. at every unbounded class — false as stated relative to the paper's "refine").
- `ClassifyExtend` / `ClassifyAmalgam` (`AEC/Section11/Theorem119.lean`) name the two assertions at one level.

## Theorem 11.9 first assertion: isomorphism of G_L, not piece-preserving (Dec 8) — interpretation

- `ClassifyExtend` and `theorem_11_9` (1) output a `PointedSystemMap` (Definition 11.1 arrow, aec.tex 4338)
  with bijective vertex maps, root map `e_∅`, realizing the prescribed nonroot piece bijections. The former
  `GeometricArrow` output also had to carry the chosen root piece into the chosen root piece, which an arbitrary
  prescribed `e_∅` need not do; the paper replaces the target root basis instead: 4551 "If an auxiliary root basis
  has been chosen, replace the target root basis by its image under the prescribed root isomorphism; Lemma 11.4
  permits that replacement without changing any prescribed nonroot piece"; 4332 "The basis partition witnesses
  the definition; it is not named in the system structure".
- `infra_11_9_first_zero` takes the standing `hD`, `ls K ≤ D.lam0` (independence transfer along `e_∅`).

### Claim 11.10 positive axes: fidelity check of `orbit_bound` / `separating` / `tree` (Dec 8) — finding, no change yet
- Paper (4488–4501): "Bounded testing gives a bounded tuple f from X such that D(f, b⁰) ≠ D(f, b¹)";
  "Choose a cardinal χ < µ large enough for the orbit bound at arity |f|, for the finite tuple lengths, and for
  the template labels"; "the 2^ϵ images of f lie in different orbits over the fixed set of at most χ reserved
  coordinates. The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities";
  4482 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are
  then available for G_L"; Lemma 6.1 (2578) "at every sufficiently closed level greater than χ, there are at most
  χ diagrams of σ-tuples over a fixed parameter tuple of length at most χ".
- `infra_11_10_orbit_bound` is over-strong as stated: (a) it bounds `SameOrbit` classes (pointed, piece-preserving
  *automorphisms* of `U` fixing the parameters), while the paper counts *diagrams* of the working scheme `G_L`;
  (b) `TreeScale.χ` is any χ with `χ^(|f|+ℵ₀) = χ`, not "large enough for the orbit bound" (`χ > b + σ`); (c) `μ` is
  only a strong limit with `G_L` categorical, not a sufficiently closed level of the scheme `G_L` (Prop 11.7).
- `infra_11_10_separating` is bounded testing (Theorem 6.6, 2643) *in `G_L`*; it too needs `μ` to be a
  sufficiently closed level of the `G_L` scheme.
- Obstacle: the repo's `lemma_6_1` (`WorkingScheme.exists_parameter_orbit_reps`) has the extra hypothesis
  `hedge : ∀ i j, ¬ S.specified i j` (no specified maps) and `AssemblesStructIso W b`; `G_L` has the inclusion maps
  of its systems, and vertexwise Lemma 4.5 automorphisms need not commute with them. A paper-faithful Lemma 6.1
  "for a scheme" (orbits through the scheme's presentation, so the automorphisms commute) is not in the repo.
- Planned restatement (interpretation): the positive-axis part of Claim 11.10 takes Prop 11.7's `G_L` scheme
  (`proposition_11_7` output, i.e. `GLSchemeData` without `fresh`) with `μ ∈ W.eligible`; `SameOrbit` becomes
  `W.DiagramEq` over the reserved parameters (an equivalence, so `infra_11_10_orbit_equiv` is trivial);
  `exists_treeScale_of_strongLimit` takes a lower bound for χ; `orbit_bound` is then general Lemma 6.1 for `W` and
  `separating` is general Theorem 6.6 for `W`.

### `GLCategoricalAt` is categoricity by isomorphisms of G_L (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 447 "The class is categorical in κ if it has a model of cardinality κ and all its models of that
  cardinality are isomorphic"; Theorem 11.9(1), 4471 "an isomorphism e_∅ : X_∅ ≃ Y_∅ and arbitrary bijections between
  the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y. In particular G_L is categorical at these
  levels"; 4426 (Prop 11.7) "with its actual system isomorphisms and its arrows from Definition 11.1"; 4332 "The basis
  partition witnesses the definition; it is not named in the system structure"; 4338 arrows.
- Old: `GLCategoricalAt` asked for a vertex-bijective piece-preserving `GeometricArrow` (named pieces into named
  pieces). That is stronger than categoricity of `G_L`: Theorem 11.9(1) only yields a `PointedSystemMap` and the proof
  replaces the target root basis (4480 "If an auxiliary root basis has been chosen, replace the target root basis by its
  image under the prescribed root isomorphism; Lemma 11.4 permits that replacement").
- New: `∃ f : PointedSystemMap PX PY, ∀ t, Function.Bijective (f.onVertex t)` (`AEC/Section11/PointedSystem.lean`).
- Users: Prop 11.7 (`infra_11_7_objects`/`_remaining`/`proposition_11_7`/`infra_11_7_assemble`), Claim 11.10
  (`infra_11_10_zero`, `_remaining`, `_separating`, `_tree`, `_orbit_bound`), Claim 11.12 (all `infra_11_12_*`) take it as
  a hypothesis and only pass it on; no proof unfolded it, so no call site changed. Note for the 11.10 positive-axis
  work: `hcat` now yields a `PointedSystemMap` iso.

### Claim 11.10's positive axes restated on Proposition 11.7's `G_L` (Dec 8) — interpretation, NOT a repair
Carries out the plan of the fidelity check above (618b9e7).
- Paper: aec.tex 4482 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and
  dominated-hull results are then available for G_L"; 4488 "Bounded testing gives a bounded tuple f from X such
  that D(f, b^0) ≠ D(f, b^1)"; 4490 "Choose a cardinal χ < µ large enough for the orbit bound at arity |f|, for
  the finite tuple lengths, and for the template labels, with χ^{|f|+ℵ₀} = χ"; 4502 "Thus the 2^ϵ images of f
  lie in different orbits over the fixed set of at most χ reserved coordinates. The parameter-orbit bound of
  Lemma 6.1, applied to the working scheme, is χ at these arities"; 4553 "It remains to prove the second
  assertion for a fixed shape L whose first assertion has now been established".
- `GLSchemeBase` (new, `AEC/Section11/GLSchemeBase.lean`): the Proposition 11.7 fields of `GLSchemeData`
  (faces, uniformity, every pointed uniform system an object, arrows = Definition 11.1 arrows). `GLSchemeData`
  now `extends GLSchemeBase` by `fresh`; its users are unchanged. The positive-axis proof uses the base, so it
  does not presuppose Claim 11.10.
- `claim_11_10` (and `infra_11_10_assemble`, `infra_11_10_remaining`) is now a conjunction: zero axes as before
  (levels of Proposition 10.7, `GLCategoricalAt`), and for every working package `W` with a `GLSchemeBase` at
  `n ≠ 0` an eligible subclass `T` of `W.eligible` on which `ClassifyExtend D n L μ` (Theorem 11.9's first
  assertion for the shape, the induction hypothesis of 4553, used by the tree at 4500) gives
  `FreshUniqueness`. No consumer of `claim_11_10` itself exists yet; 11.11/11.13 use `GLSchemeData.fresh`.
- Orbits are `W.DiagramEq` of `f_W ⌢ c` in the common object `U` (`OrbitFamily`, `Claim1110Pos.lean`).
  `SameOrbit` (piece-preserving pointed automorphisms), its arrow algebra (`GeometricArrow.refl/comp/symm`),
  `DiagramsDiffer`, `BaseTuple/ParamTuple/MarkTuple` are removed; `infra_11_10_orbit_equiv` is deleted
  (obsolete: symmetry/transitivity are `W.diagram_symm/diagram_trans`, used in `orbitFamily_overflow`).
- `TreeScale` has a bounded infinite arity `σ = |f| + ℵ₀` (f from bounded testing need not be finite) and
  `exists_treeScale_of_strongLimit` takes a lower bound `lo < μ` for `χ` (4490 "large enough").
- `infra_11_10_orbit_bound`: Lemma 6.1 for `W` at an eligible level, `χ > |labels| + σ` (Lemma 6.1's
  `χ > b + σ`, b = the template labels of the presentation `TermPresentationData`).
- `infra_11_10_separating`: Theorem 6.6 in `W`: on an eligible subclass, a bounded `τ0 < μ` such that different
  `G_L` types of finite tuples over `X` (objects and scheme arrows agreeing with the pointed geometric arrows)
  are told apart by the `D`-diagrams `typeJoint` with some query of size `≤ τ0`. Will cite
  `infra_79s_id_testing` (Section 7 agent's node).
- `infra_11_10_tree`: same objects; outputs an `OrbitFamily` with `2^ε` branches separated by `W`-diagrams.
- New stub `infra_11_10_strong_part`: the strong limits of an eligible subclass are an eligible subclass of it
  (the tree needs `2^χ < µ`, 4490).
- Pointed geometric arrows are Definition 11.1 arrows: `GeometricArrow.toPointedSystemMap` (named pieces are a
  witnessing partition).

### Lemma 11.5 restated with all its clauses (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4362–4364 "Arrows compose and satisfy coherence. Same-level chains of total size the level have
  unions in G_L, with the common-upperbound clause also for arrows into a larger eligible level. Restriction to any
  subset of axes preserves systems and arrows. If L' = L ∪ {s ∪ {k}: s ∈ Q}, splitting off the last axis identifies a
  system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is
  empty for s ∉ Q." Proof 4366–4373.
- Old Lean `lemma_11_5`: composition of piece-preserving `GeometricArrow`s only (kept, renamed
  `GeometricArrow.exists_comp`). Theorem 11.9's step (4480 "This produces the desired isomorphism of the two-layer
  systems by Lemma 11.5") needs the last-axis clause, which was missing.
- New `lemma_11_5 … : ∃ θ, ∀ μ ≥ θ, …` (4316 "All model sizes exceed the threshold of Corollary 10.10"), objects of
  `G_L` = pointed systems uniform at µ (4332), arrows = `PointedSystemMap` (4338). Clauses (`AEC/Section11/Lemma115.lean`):
  `Lemma115Comp`, `Lemma115Coherence`, `Lemma115Union` (well-ordered chain of size ≤ µ; union uniform at µ, covered by
  the stages; common upper bound at any ν ≥ µ), `Lemma115Restrict` (axes = image of an order embedding, "with the
  inherited order", Lemma 11.2), `Lemma115Split` / `Lemma115Glue` (the two directions of the identification; layers
  `lowerLayer` X_s = Z_s, `upperLayer` Y_s = Z_{s∪{k}}, pieces "combining H_s with H_{s∪{k}} when s ∈ Q", 4372), and
  `Lemma115Maps` (the identification on maps with chosen pieces, as Theorem 11.9(2) chooses them, 4473).
- Stubs: `infra_11_5_comp`, `_coherence`, `_union`, `_restrict`, `_split`, `_glue`, `_maps`.

### Claim 11.10 positive axes: Convention 5.3 supply hypothesis added (Dec 8, interpretation, not a repair)
- The positive-axis part of `claim_11_10` / `infra_11_10_assemble` / `infra_11_10_remaining` asserts an eligible
  subclass of `W.eligible` for `G_L`. That is impossible for an arbitrary unbounded `W.eligible` (e.g. only
  successor cardinals), so the restatement of 5270a04 was unprovable as it stood. Added the paper's standing
  hypothesis `∃ T5, EligibleSubclass W.eligible T5`: aec.tex 2130 "The input eligible class S must contain a
  fixed definable unbounded subclass T closed under suprema of strictly increasing countable sequences ...
  arbitrary unboundedness of S does not imply it"; 2555/2802 "We retain the eligible-subclass hypothesis of
  Convention 5.3". Section 8 and Proposition 10.7 take the same hypothesis (`hElig`, `hT5`).
- `infra_11_10_separating` is now assembled (no own sorry): same-level Theorem 6.6 (`infra_79s_testing_level`, in
  `infra_79s_id_testing.lean`, not edited) gives an amalgam at `μ` identifying the fresh tuples when all bounded
  queries agree; the new stub `infra_11_10_sep_bridge` reads that amalgam as a common pointed geometric type in
  `G_L` (`permitted_iff`: permitted arrows are Definition 11.1 arrows; `uniform`).

### Claim 11.12 restated for G_L; `infra_11_12_finite_bound` per aec.tex 4528–4534 (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4524 "Claim 11.12 (Bounded rank cost and chosen coordinates). Let X → Y be an arrow. A finite tuple d
  of Y is contained in a subextension X → U → Y whose complementary pieces have finite sizes ..."; proof 4528 "For
  finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5. Call its image U. Suppose
  one complementary piece of U is infinite. ... Therefore every complementary piece of U is finite"; 4482 "Refine the
  levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available for
  G_L. The rest of the proof is given in four claims".
- Old: `claim_11_12` and its stubs were stated for all levels `μ ≥ μ0` with only `GLCategoricalAt`, over bare
  `GeometricSystem`s, not for the scheme `G_L`; `infra_11_12_finite_bound` assumed the conclusion of the chain step
  (an infinite piece has a fresh sequence) and concluded finiteness, with no tuple `d` and no all-dominated `U`
  (under-stated: nothing in it can yield the contradiction).
- New (`AEC/Section11/Claim1112.lean`): as Claims 11.11/11.13, `claim_11_12` takes `GLSchemeData W D n L` and returns
  an `EligibleSubclass W.eligible T` on which `FiniteRankCost`, `BoundedRankCost`, `ChosenRankCost` hold. Objects are
  scheme objects at level `μ ∈ T` with their pointed faces; a subextension `X → U → Y` is `GLSubextension`: scheme arrows
  composing to the given one, faces agreeing with geometric arrows, pointed, `U → Y` reflects the chosen pieces,
  `extra` the complementary pieces of `X → U`. `UniformAt` hypotheses dropped (objects of `G_L` at level `μ`).
- `infra_11_12_finite_bound` (`FiniteComplementBound`): `X → U → Y`, a finite tuple `dU` in `U` with `U` all-dominated
  over `X + d` (`AllDominated sg hsg ι dU`) ⇒ every complementary piece of `U` is finite. Proved by contradiction from:
  `infra_11_12_finite_chain` (re-stated as the pure geometric step "Choose a sequence (a_i : i < ω) from that piece.
  It is jointly fresh", still proved), `infra_11_12_fb_product` (4530–4534: Theorem 7.13 chain inside `U`, Prop 6.13
  at cofinality ω, Prop 6.12 base change ⇒ `General.IsProductTied` of `a_k` and `d` over `X`),
  `infra_11_12_fb_dominated` (4534 "Domination of U over X + d now makes tp(a_n/U) free from X": the realized type
  `selfTuple U a_k` is `General.IsTiedFree` over `singleOver X a_k`), `infra_11_12_fb_contra` (4534 "This is
  impossible by Claim 11.11": `FreeLiftFresh` along `X → U`).
- `infra_11_12_finite_hull` (`FiniteHullEmbeds`): the hull of Proposition 7.5 / Theorem 7.9 in `G_L` with `dU` over `d`.
  `infra_11_12_finite` = hull + bound (proved glue). `infra_11_12_bounded` takes the first assertion
  (4536 "include its entries successively by this finite construction"), `infra_11_12_chosen` the second (4538
  "Starting with a bounded-rank subextension containing d"). `infra_11_12_remaining` refines Claim 11.11's levels in
  that order (proved glue).
- Board: paper citations added: `general_proposition_7_5_scheme_embed → infra_11_12_finite_hull`;
  `general_theorem_7_13_scheme`, `proposition_6_13`, `proposition_6_12 → infra_11_12_fb_product`.

### `infra_11_10_tree` pre-decomposed (Dec 8)
- `infra_11_10_tree` is assembled (no own sorry) from the stub `infra_11_10_tree_leaves`: aec.tex 4502 "Two different
  branches first separate at a level η; preservation of diagrams along their arrows gives different values of
  D(f_W, c_η) after the two leaf isomorphisms. Thus the 2^ϵ images of f lie in different orbits over the fixed set of
  at most χ reserved coordinates." Branches are `ε.out → Bool` (2^ε of them); the reserved parameters are
  `ε.out × Fin k` (at most χ); separation restricts a `D`-diagram to `(c_η, f)` (`diagramEq_precomp`).
- `infra_11_10_tree_leaves` (open) carries 4494-4500: the tree of extensions at level µ, rich leaves, the common U
  with reserved `c_η`, and the leaf isomorphisms W ≃ U; its conclusion is what the leaf isomorphism gives on
  diagrams: for each branch b and level η, `D(c_η, f_b) = D(b^{b η}, f)` (4494 "their diagrams with f have the two
  specified different values"). Interpretation, not a repair. Further split (tree build 4494-4496; common U 4498;
  leaf isomorphism 4500) still to do.


### claim_11_12 second restatement (Dec 8) — REPAIR OF ENGLISH PROOF formalization (statement fidelity)
aec.tex 4524: "Let X → Y be an arrow. A finite tuple d of Y is contained in a subextension X → U → Y whose complementary pieces have finite sizes." The arrows of G_L are those of Definition 11.1 (aec.tex 4338), which do not name partitions (`PointedSystemMap`). The previous statement made `X → Y` and `U → Y` piece-preserving `GeometricArrow`s with `U → Y` reflecting pieces; then the proof's "Call its image U" (4528) would need Y's pieces restricted to the hull to span it, which the paper does not claim (it only claims that, with specified pieces, the subextension *can be chosen* inside them, 4526/4538–4542, proved from the first two assertions). Interpretation now: `f`, `h` are `PointedSystemMap`s agreeing with the scheme arrows (`SchemeFacesAgreeP`); `g : X → U` is a pointed `GeometricArrow` and `extra` its complementary pieces; `U → Y` factors `f`. Clause 3: "specified pieces of Y extend those of X" = a witnessing partition `Q` of `Y` with `f '' pieces(X) ⊆ Q`; conclusion `h '' extra ⊆ Q \ f '' pieces(X)`.
### infra_11_12_finite_hull decomposition (Dec 8)
Glue of `infra_11_12_fh_scheme` (4528 "take an all-dominated object over X + d and embed it into Y by Proposition 7.5") and `infra_11_12_fh_image` (4528 "Call its image U"; interpretation: U is the G_L object (4332 realize) on Z's system with pieces extending those of X).

### Lemma 11.5 glue: plan for `infra_11_5_glue_pointed` (Dec 8) — not yet filled

`infra_11_5_glue_system` (281d021) builds the glued system `Z` (lower layer = image of `X` in `Y`,
identified with `X` by `a s`; upper layer `Y` via `b s`), aec.tex 4372. The remaining stub
`infra_11_5_glue_pointed` should be filled as follows (fill only, no statement change):
- copies: `copy t := (Z.le (castUp n ∅ ⊆ t)).comp ((a ∅).toEmbedding.comp (PX.copy ∅))`.
  `copy_strong`: `PX.copy_strong ∅`, `strong_of_equiv K (a ∅) (X.inK ∅)`, `Z.le_strong`.
  `copy_delta`: `D.Delta_strong` twice from `PX.copy_delta ∅`. `copy_comm`: `Z.le_trans`.
- identities: `copy (castUp s) = (a s).toEmbedding.comp (PX.copy s)` (from the `a`/`le`
  compatibility and `PX.copy_comm`); `copy (withLast s) = (b s).toEmbedding.comp (PY.copy s)` (from
  `hfP`, the layer-map identity `b s (f x) = Z.layerMap (a s x)`, and `Z.le_trans`). The first gives
  the conclusion `a s (PX.copy s c) = PZ.copy (castUp n s) c`.
- every `t` is `castUp n (toOld n t)` or `withLast n (toOld n t)`; `inP_eq`/`indep_eq` transport
  along the isomorphisms with `point_image` (both directions, via `e.symm`) and
  `pointIndep_map_iff` (aec.tex 4031 relative closedness; `hcard : D.lam0 ≤ card` from the copy of
  `M₀` being injective and `D.card_eq`).
- top: `withLast n univ = univ`; `ι := (Z.le _).comp (b univ).toEmbedding : Y_univ ≅ Z_univ`
  (bijective by `Glue115.le_surjective`). Pieces of `Z` in the top are `ι '' (Y.le _ '' (f '' H_s))`
  at `castUp s` and `ι '' (Y.le _ '' C_s)` at `withLast s`. `piece_disjoint` then follows from
  `PY.piece_disjoint`, `f.extends_piece` and `(hC s hs).1`; `piece_indep` from `PY.piece_indep`
  pulled back along `ι` and `pointIndep_map_iff` (with `ι ∘ PY.copy univ = copy univ`).

### Lemma 11.4 restated with all three assertions (Dec 8) — interpretation, NOT a repair
- Paper (aec.tex 4354–4356): "Suppose X is a geometric system. For each active s, choose any basis
  B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X. A componentwise strong
  system embedding is an arrow precisely when it preserves the relative independence in Definition
  11.1. For an arrow, every witnessing partition of its domain extends to one of its codomain."
- The Lean `lemma_11_4` only said that a piece-preserving `GeometricArrow` maps pieces into pieces
  and relative spans into relative spans (kept as `GeometricArrow.image_relativeSpan`).
- New `AEC/Section11/Lemma114.lean`: `GeometricSystem.IndepOver` (F ⊆ P(X_t), disjoint from D_t(X),
  every finite part independent together with every finite independent part of D_t(X): relative
  independence in the pregeometry of Theorem 10.5), `IsRelBasis` (relatively independent and spans
  P(X_t) with D_t(X)), `replacePiece`, `PointedSystemEmb` ("componentwise strong system embedding",
  pointed), `IsArrow` (4338: a witnessing partition extends), `PreservesRelIndep` (4338 "each finite
  tuple from P(X_t) independent over D_t(X) remains independent over D_t(Y)"), and the three clauses
  `Lemma114Replace`, `Lemma114Criterion`, `Lemma114Extend`, for pointed systems whose vertices have
  size ≥ λ₀ (4316 "All model sizes exceed the threshold of Corollary 10.10").
- Stubs, following the proof (4358–4364): `infra_11_4_lower_span` (D_s = cl of lower pieces),
  `infra_11_4_replace_one` (one replacement), `infra_11_4_assemble` (first assertion),
  `infra_11_4_piece_relbasis`, `infra_11_4_extend_relbasis`, `infra_11_4_criterion_fwd`,
  `infra_11_4_extend_of_preserves`. `lemma_11_4` is assembled from them (the converse of the
  criterion and the third assertion both come from `extend_of_preserves`).

### `infra_11_10_tree_leaves` pre-decomposed; rich extension and complementary rank defined (Dec 8)
- New definitions (interpretation, not a repair): `GeometricArrow.complementaryPiece/complementaryRank/RootRich`
  (AEC/Section11/GLComplementaryRank.lean) and `GeometricArrow.IsRichExtension` (AEC/Section11/GLRichExtension.lean).
  aec.tex has no separate definition of "rich"; grep finds only 4496 "At every leaf make a further rich extension by
  Proposition 11.6, so that the root has complementary rank µ over the original X_∅", 4498 "make a rich extension",
  4504 "the rich extensions of Proposition 11.6", and Lemma 5.5's unrelated "rich padded orders". A rich extension is
  Proposition 11.6(3) (4399 "an extension by an arrow gaining µ independent complementary coordinates at every active
  label simultaneously"); complementary pieces are Proposition 11.6(4) (4400 "H_s^Y = H_s^X ∪˙ C_s^Y. The sets C_s^Y
  are its complementary pieces"); "complementary rank µ" at the root is `#C_∅^Y = µ` (pieces are independent, so
  the size is the rank). ∅ is active (Lemma 11.2, 4342 "An admissible family contains ∅").
- `infra_11_10_tree_leaves` is assembled (no own sorry) from three stubs: `infra_11_10_tb_build` (4494-4496),
  `infra_11_10_tb_common` (4498), `infra_11_10_tb_leaf_iso` (4500). The leaf isomorphisms are permitted arrows,
  which preserve diagrams (Definition 5.2(3)).
- Hypothesis `hamal0 : ClassifyAmalgam D 0 {∅} μ` added to the positive part of Claim 11.10 (and the tree nodes):
  4500 "The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅"; like `hext`
  (4553 "a fixed shape L whose first assertion has now been established") it is an earlier stage of the induction
  on axes of Theorem 11.9 (4549-4557). Interpretation, not a repair.

### Claim 11.10 positive axes: G_L categoricity hypothesis; rich extensions threaded (Dec 8, interpretation, not a repair)
- Positive part now assumes `GLCategoricalAt D n L μ`, the same form as its zero-axis part and Proposition 11.7's
  `hcat`. Ambient assumption of Section 11: aec.tex 4318 "We first prove structural and presentation assertions
  without assuming categoricity of systems. The classification argument then proceeds by the number of axes. Its
  first assertion extends a root isomorphism and prescribed bijections of the other basis pieces; this gives
  categoricity for the current shape. That categoricity supplies the working package used to prove the second
  assertion"; 4471 "In particular G_L is categorical at these levels"; Claim 11.10's own use, 4498 "present any
  system and make a rich extension, transporting it over X using categoricity".
- New def `RichExtensionsAt D n L μ` (GLRichExtension.lean): every pointed system uniform at µ has a rich extension
  at µ. New stub `infra_11_10_tbc_rich` (∃ µ0, at µ ≥ µ0 with G_L categorical, `RichExtensionsAt`), citing
  Proposition 11.6(3) (4399) and the transport of 4498; `infra_11_10_remaining` tails its levels above that µ0
  and passes `hrich` to the tree, the leaves, `tb_build` and `tb_common`.
- `infra_75s_pf_tests` DONE modulo `infra_610s_exist` (aec.tex 2904 "The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)"): take the tied free lift qB of q↾A (Theorem 6.10, 2710), test size τ0 = g(max σ ℵ₀) of the testing tail; agreement on tests ≤ τ0 gives SameGaloisType qB q by same-level Theorem 6.6 (`infra_79s_testing_level`, 2643), and tied freeness moves along the Galois identification (`infra_79s_tiedFreeMixed_right_congr`). Interpretation only, no repair.

### `infra_11_12_bounded` pre-decomposed (Dec 8) — interpretation, NOT a repair
- aec.tex 4536: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total. All objects continue to have size µ, and their unions have total size µ."
- New `Claim1112Bounded.lean`: a stage is a `G_L` subextension `X → U → Y` (`GLSubext`); a later stage
  (`GLSubext.Le`) is a piece-preserving arrow `U → U'` over `Y` carrying the earlier complementary
  pieces into the later ones ("with the preceding subextension as base").
- Stubs: `infra_11_12_bd_succ` (the finite assertion applied to `U → Y` and the next entry; new
  complementary pieces finite), `infra_11_12_bd_limit` (a well-ordered chain of fewer than µ stages
  has an upper stage whose complementary pieces are the union of the earlier ones; cites Lemma 11.5's
  union clause, edge from `infra_11_5_union`, 4362/4368/4370), `infra_11_12_bd_recursion` (recursion
  along a well-order of the entries, union before each entry, then the entry; finitely many labels
  bound the total by κ). `infra_11_12_bounded` is assembled from them.
- Note for `infra_11_5_union`'s owner: `Lemma115Union` names no pieces of the union; the limit step
  needs the union's pieces to be the union of the stages' pieces (4368 "take their unions at limit
  stages"), so `infra_11_12_bd_limit` keeps that clause itself.

### Proposition 11.6 restated with all its clauses (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4388 "Proposition 11.6 (Tiled presentations). ... The order template E gives a
  presentation in G_L as follows. Choose a fixed initial order carrying the whole enumeration of
  M_0. For each active label t, choose a tile T_t, preceded by a buffer B_t, and concatenate these
  finitely many pairs after the initial order, in any fixed order. Every tile and buffer is a dense
  linear order without endpoints of size µ. In vertex s retain the initial order, all buffers, and
  just the tiles with labels t ⊆ s."; clauses 4396–4400 "1. Each active relative piece has rank µ.
  2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data,
  induce arrows, including between different eligible levels. 3. A presentation has an extension by
  an arrow gaining µ independent complementary coordinates at every active label simultaneously.
  4. Tiles may be chosen with µ pairwise disjoint convex substrips, each of size µ. ..."; 4402 "No
  categoricity assumption about G_L is used here."
- The former statement only said a pointed uniform system exists. New definitions, each in its own
  file: `TiledOrders` (tiles, buffers, fixed concatenation order σ, retained suborders `I_s`,
  `IsAt µ`), `TiledOrders.Embedding` (order embeddings of tiles and buffers, induced `I_s ↪ I'_s`),
  `PointedOrderTemplate` (Theorem 2.6's `OrderPresentation` with an initial order `J₀` carrying a
  pointed strong copy of `M₀`, 4406 "The initial order was chosen to contain the supports of the
  fixed enumeration of M_0"), `TiledPresentation` (vertex isos `X_s ≅ E(I_s)` commuting with the
  inclusions `E(I_s ⊆ I_t)` and with the pointed copies). Clauses: `Prop116Presents`, `Prop116Rank`,
  `Prop116Arrows`, `Prop116Rich`, `Prop116Strips` (`Proposition116Clauses.lean`).
- Interpretations: "X_s = E(I_s)" up to vertex isomorphisms commuting with inclusions and copies;
  "relative piece" = basis of P(X_s) over D_s(X) (Lemma 11.4, 4356); clause (3) holds for any
  chosen old pieces (4420 "The preceding arrow assertion allows any old pieces to extend") and the
  arrow is induced by an enlargement of the tiles (4420 "enlarge all tiles with µ fresh points");
  clause (4)'s "Further insertions ... preserve the preceding assertions" is automatic because
  (1)–(3) are stated for every tiled datum at µ, and naturalness is built into `TiledPresentation`
  (4422 "the entire system was obtained by designated term subcollections of the single template E").
- `proposition_11_6` moved to `AEC/Section11/Proposition116.lean` (so Claim 11.10 can cite it);
  pre-decomposed into stubs `infra_11_6_template`, `infra_11_6_presents`, `infra_11_6_rank`,
  `infra_11_6_arrows`, `infra_11_6_rich`, `infra_11_6_strips`. Deleted obsolete nodes: the five
  `True` placeholders, `infra_11_6_remaining`, `infra_11_6_pointed`, and the degenerate
  `infra_11_6_realize` (constant system). Citation edges moved to the stubs: Thm 2.6 → template;
  Thm 10.5, Lemma 11.2 → presents; Cor 10.10 → rank (4414); Lemma 11.4 → arrows (4418), rich (4420);
  arrows → rich (4420).

### infra_11_10_tbc_rich proved from Proposition 11.6 and G_L categoricity (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4496 "There is a common system U with the same property: present any system and
  make a rich extension, transporting it over X using categoricity."; 4399 Prop 11.6(3) "A
  presentation has an extension by an arrow gaining µ independent complementary coordinates at every
  active label simultaneously."; 4420 "The preceding arrow assertion allows any old pieces to
  extend".
- Proof: tiles and buffers from Prop 11.6(4) give a tiled datum at µ, which presents an object P of
  G_L at µ (`Prop116Presents`); `GLCategoricalAt` gives a vertex-bijective `PointedSystemMap X → P`,
  whose vertex maps are K-isomorphisms, so X (with its own pieces) is itself a `TiledPresentation`
  of the datum; `Prop116Rich` for X gives the rich extension. The former note (re-choosing pieces of
  the image by Lemma 11.4) is not needed because clause (3) is stated for any chosen pieces.
- `infra_610s_exist` (Theorem 6.10, any scheme) pre-decomposed along the single-model `infra_78_tied_free_lift_mixed` (aec.tex 2710 "it is computed by transporting sufficiently long approximations in A"): new stubs `infra_610s_tied_at` (majority placement over B on moves of every covered query, with Lemma 6.9 sequences, 2701) and `infra_610s_move_mixed` (a bounded query from B moves into A over a bounded list, Definition 5.2(3) saturation). The identification of two placements uses the existing any-scheme differing test `infra_72_differing_test` (Theorem 6.6, 2643). Interpretation, not a repair.

### `infra_11_12_chosen` pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair
- aec.tex 4538–4542 ("fix the target partition H_{s^X} ∪˙ C_{s^Y}. Starting with a bounded-rank
  subextension containing d, repeat the following construction countably many times ... In the union
  let C_s consist of the requested coordinates of label s").
- New `Claim1112Chosen.lean`: `targetComplement` (C_{s^Y} = Q_s minus the old coordinates),
  `targetLower`, `GLSubext.SupportedBy` (each gained basis element is in the closure, in `Y`, of the
  old coordinates and the requested ones below its label).
- Stubs: `infra_11_12_ch_support` (4540 finite target supports, at most κ requested),
  `infra_11_12_ch_include` (4540 "include them in the next subextension using the bounded
  construction just proved"), `infra_11_12_ch_union` (4542, the union of the ω rounds by the limit
  step, re-pieced by the requested coordinates). `infra_11_12_chosen` is proved from them by
  recursion on ℕ.
- Interpretation: aec.tex 4536 "κ = max(τ, ℵ₀) < µ" — the levels are refined to µ > ℵ₀ (tail of the
  limit step's levels above ℵ₁), so κ < µ also for finite d.
- `BoundedLimitStep` now takes chains of at most µ stages (Lemma 11.5, 4362 "Same-level chains of
  total size the level"), so the ω-chain of rounds is covered at every level.

### Lemma 11.4 finished (Dec 8) — fills only, no statement change (not an interpretation, not a repair)
- `infra_11_4_extend_relbasis` (4364 "Extend it to a relative basis"): base of the matroid contracted by D_t.
- `infra_11_4_piece_relbasis` (4358 "D_s(X) = cl(⋃_{u⊊s} H_u)"): a piece is a relative basis.
- `infra_11_4_criterion_fwd` (4362 "any finite independence calculation in a vertex over its lower
  span is the same calculation using the corresponding pieces in the larger independent set"):
  contraction by the pieces strictly below t, then `infra_pm_skew`.
- `infra_11_4_extend_of_preserves` (4364): preserve, extend, assemble. `lemma_11_4` has no sorry.
- `infra_610s_move_mixed` DONE, sorry-free (aec.tex 2710 "computed by transporting sufficiently long approximations in A"): Definition 5.2(3) saturation ("A joint diagram of bounded length that extends the diagram of an actual bounded list ... is realized over that list at its own level", `IsSaturated`) realizes (f xs, Z) over xs in an extension of A at level ν; the one-level criterion `diagram_iso` gives a structural isomorphism A ≃ that extension matching xs, and Z is pulled back. Port of `infra_78_move_mixed`. No repair.
- `infra_610s_exist` DONE modulo `infra_610s_tied_at` (aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p. ... it is computed by transporting sufficiently long approximations in A"): a placement answers every covered query, on every move into A, as p (common moves from `infra_610s_move_mixed`, `infra_72_moves_agree_scheme`, majority uniqueness); two placements with testing size g(|v| + ℵ₀) have one type over B by the any-scheme differing test (`infra_72_differing_test`, Theorem 6.6, 2643 "if and only if their diagrams agree on all parameter queries in A of size at most g(|v_i| + ℵ_0)"); so the first placement is tied free, and its restriction to A extends p (trivial move f Z). Board edge general_theorem_6_6 → infra_610s_exist. Interpretation only.

### Claim 11.10 leaf isomorphism: standing threshold hls0 threaded (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4500 "The already proved second assertion for zero axes gives an isomorphism
  W_∅ ≃ U_∅ over X_∅ carrying all root marked coordinates correctly." The zero-axis systems are the
  restrictions to no axes (Lemma 11.5, 4364 "Restriction to any subset of axes preserves systems and
  arrows"), which are pointed under the standing threshold (4316 "All model sizes exceed the
  threshold of Corollary 10.10"; `GeometricSystem.IsPointed.restrictAxes` takes `ls K ≤ λ₀`).
- `hls0 : ls K ≤ D.lam0` (already a hypothesis of `claim_11_10` and `infra_11_10_remaining`) is now a
  hypothesis of `infra_11_10_li_root`, `infra_11_10_tb_leaf_iso`, `infra_11_10_tree_leaves`,
  `infra_11_10_tree`.
- New stub `infra_69s_exists_seq` (Lemma 6.9 for a working scheme, aec.tex 2701 "At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ"): long sequences at any bounded size, type hosted at A's level (2802). Feeds `infra_610s_unique` and `infra_610s_tied_at`. Interpretation, not a repair.
- `infra_610s_unique` DONE modulo `infra_69s_exists_seq` (aec.tex 2710 "There is a specified actual type p_B over B"): if two tied free lifts differed, Theorem 6.6's differing test at the level of B (2643, `infra_72_differing_test`) gives a separating query of size at most g(|v| + ℵ₀), bounded at ν; both lifts answer it as p on one move into A (`infra_610s_move_mixed`) of a long approximation sequence (Lemma 6.9, `infra_69s_exists_seq`). No repair.
- `infra_11_12_bd_limit` proved from Lemma 11.5's union clause as decomposed by its owner
  (`infra_11_5_union_system`, the componentwise union with the union of the given pieces, 4376;
  `infra_11_5_union_upper`, the common upper bound, 4378). Edge from the composite `infra_11_5_union`
  replaced by edges from these two nodes. Levels refined to µ ≥ λ₀ (4316 "All model sizes exceed
  the threshold", required by both). The union is an object of `G_L` (4332), its arrows scheme
  arrows (4338); the stage maps preserve independence (Theorem 10.5, point independence along strong
  pointed maps). Not an interpretation, not a repair.
- `general_theorem_7_9_scheme` (embedding clause) and `general_proposition_7_5_scheme_embed`: added `p.ν = μ` — **interpretation**: aec.tex 3008 "every finite-tuple type p = tp(b/X)" with 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated". Needed because the proof of 7.5(1) (2900, "Suppose the image of c_n has already been chosen with the correct full type over X") starts from tp(b/X) = tp(b'/X), which is transitivity through p and requires amalgamation at p's level (available only at closed levels, `infra_79s_galois_trans`). `infra_75s_embed_same` now states clause 1 literally (2888 "If an extension N of X contains a tuple b' of the same type over X"), with no intermediate p. Call sites in 11.13 pass `rfl` (asTuple is at level μ by definition).
- `infra_75s_embed_same` decomposed (aec.tex 2900) and assembled by ω-recursion: `infra_75s_es_lists` (stub: the exhausting lists c_n, "include ... exhaustions of every vertex by smaller strong submodels", together with the union-to-arrow criterion "Taking the union gives a map on all of Y fixing X ... the map criterion in the working package show that this map is an arrow") and `infra_75s_es_step` (stub: "Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X) ... Saturation in N extends this bounded match ... Relative isolation makes its full type over X correct"). Stage 0 is "a tuple b' of the same type over X" (2888). No repair; interpretation only in packaging the lists and the union criterion as one statement (the lists are chosen before N, as in the paper).

### `infra_11_12_ch_union` pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair
- aec.tex 4542: "In the union let C_s consist of the requested coordinates of label s. These sets are
  independent, together with the pieces of X, because they are subsets of the target partition. They
  span every union vertex over its old pieces ... Thus the span identities hold in both directions.
  The C_s are precisely complementary pieces of the union, have total size at most κ, and are subsets
  of the prescribed C_{s^Y}."
- Assembly: the ω-chain of rounds (indexed by `ULift ℕ`) has a union stage by the limit step
  (`BoundedLimitStep`, 4536 "take unions"); `C_s` = elements of the union vertex mapped into the
  requested coordinates of label s (every requested coordinate is in the image: it was included at
  the next round); the union is re-pieced by `g(H_X) ∪ C` (`GeometricSystem.repiece`), which is a
  witnessing partition, has pieces of size µ (`|C_s| ≤ ℵ₀·κ = κ < µ`), and is realized in `G_L`
  (4332, helper `infra_11_12_cu_realize`, proved).
- Stubs: `infra_11_12_cu_indep` (4542 "because they are subsets of the target partition"),
  `infra_11_12_cu_reflect` (spans computed in Y read back in the union vertex, 4012 "preserve and
  reflect"), `infra_11_12_cu_span` (4542 "the span identities hold in both directions").
- Interpretation: `ls K ≤ λ₀` and `λ₀ ≤ µ` are hypotheses of `infra_11_12_ch_union` (aec.tex 4316
  "All model sizes exceed the threshold of Corollary 10.10"); `infra_11_12_chosen` now takes the tail
  of the limit step's levels above `max(ℵ₁, λ₀)` (it already assumed `ls K ≤ λ₀`).
- File move only (no proof or statement change): the any-scheme Section 6 ports `general_theorem_6_10_scheme`, `infra_610s_{exist,unique,tied_at,move_mixed}`, `infra_67s_realize_larger`, `infra_69s_exists_seq` moved from AEC/Section7 to AEC/Section6 (Lars t319u: Section 6 results belong in Section 6). Imports updated in AEC.lean and in the importers `infra_75s_pf_tests`, `infra_79s_id_testing`, `infra_79s_lift_free`; board file paths updated. All future Section 6 ports go in AEC/Section6. Not an interpretation, not a repair.
- `infra_69s_exists_seq` (Lemma 6.9 for any scheme) proved (81e97a2). **Interpretation of the proof route only** (relabelled; the earlier label "REPAIR OF ENGLISH PROOF" was wrong: aec.tex omits the proof, but the source eventual.pdf p. 44 has it). The English proof: "By the rich-order and padding constructions of Lemmas 5.5 and 5.4, present A on a padded dense order sufficiently saturated for every support size used below ... Lemma 6.5, or its compact-placement proof in the padded chart, places p correctly at size τ ... In each such anchor slot, choose κ pairwise disjoint convex regions in the old order and, in the ith region, put a copy of the corresponding cluster". The Lean proof instead uses Corollary 6.16 ("Approximate retractions", via `infra_72_testing_tail`) at limit levels of the testing-closed tail (Convention 5.3 "{µ ∈ T: sup(T ∩ µ) = µ > 0}"): the rows are images of v under a bounded subsequence of the retractions (`General.retractionSequence`). No circularity: the Lean Cor 6.16 (`general_corollary_6_16`, Prop 6.15) does not use Lemma 6.9. Board edge general_corollary_6_16 → infra_69s_exists_seq. Board metadata: the moved Section 6 port nodes now carry section 6.
- `infra_69s_exists_seq` statement refined: adds `seq.τ = max lam ℵ₀`. **Interpretation**: aec.tex 2701 "there are approximation sequences for p = tp(v/A) at size τ" -- at the prescribed size, not merely some size ≥ lam; needed by Theorem 6.10's construction (eventual.pdf p. 45 "Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the majority answers on every query of size at most τ"). Proof unchanged (it already produced this size); callers unaffected.

### Claim 11.10: plan for `infra_11_10_tb_build` (Dec 8, parked under the section-by-section order) — plan only, no statement change
- Paper: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X
  preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V
  fixing f. Transport the two witness extensions along this isomorphism to form the children of V.
  ... At limit nodes take unions along the branch. Extend chosen basis pieces at every step."; 4496
  "At every leaf make a further rich extension by Proposition 11.6".
- Planned stubs (one file each):
  `infra_11_10_tb_iso` (homogeneity: `diagram_preserved` + `diagram_iso` give a structural iso
  V → X fixing f, read as a vertex-bijective `PointedSystemMap`);
  `infra_11_10_tb_image_witness` (a vertex-bijective G_L arrow carries a witnessing partition to one);
  `infra_11_10_tb_swap` (for a pointed piece-preserving g : X → Y and a witnessing partition R of X,
  g(R_s) ∪ C_s^Y is a witnessing partition of Y, disjoint unions — matroid exchange via
  `IsPointed.mat`, `Indep.contract_indep_iff`);
  `infra_11_10_tb_transport` (child of a node: Y re-pieced by g_Y(φ(H^V)) ∪ C^Y, realized by
  `Gb.realize`; marked tuple fresh over V; diagram with f preserved);
  `infra_11_10_tb_node` (assembled from tb_iso + tb_transport);
  `infra_11_10_tb_limit` (unions at limit nodes from `infra_11_5_union_system`, pieces = union of
  images, `pointIndep_map_iff` for `indep_image`);
  `infra_11_10_tb_leaf_rich` (hrich + `Gb.realize`).
- Assembly: each branch separately (the paper compares branches only at the leaves, 4502), as a
  chain on `WithTop` of a well-order of the levels via `infra_78_coherent_chain_engine`; stage and
  map bookkeeping drafted (uncommitted) in `AEC/Section11/Claim1110Tree.lean` in worktree
  `~/.grokbot-scratch/wt1110x` (builds sorry-free).
- Planned statement change (interpretation, not a repair): add `hls0 : ls K ≤ D.lam0` to
  `infra_11_10_tb_build` and update its call in `infra_11_10_tree_leaves` (4316 "All model sizes
  exceed the threshold of Corollary 10.10"; needed by `pointIndep_map_iff` and Lemma 11.5 unions).


### Claim 11.10 tree build: split of infra_11_10_tb_build (Dec 14)

aec.tex 4490: "Choose a cardinal χ < µ large enough ... Let ϵ be the least cardinal for which 2^ϵ > χ." aec.tex 4494: "Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. ... At limit nodes take unions along the branch. Extend chosen basis pieces at every step. ... The total size along a branch is µ, so all unions are allowed. Notice that the return isomorphism fixing f uses diagram homogeneity, not categoricity alone." aec.tex 4496: "At every leaf make a further rich extension by Proposition 11.6".

INTERPRETATION: the conclusion of `infra_11_10_tb_build` is per branch `b : treeLevels sc → Bool`, with no coherence between branches. The proof builds each branch on its own (a chain of length ε along `b`) and reads its leaf. The shared prefixes of the paper's tree are not used. The statement is unchanged. The levels are well-ordered through an equivalence with `(#(treeLevels sc)).ord.ToType`.

REPAIR OF STUB DECOMPOSITION: `infra_11_10_tb_build` is now the assembly of `infra_11_10_tb_branch` and `infra_11_10_tb_leaf_rich`. The stage invariant is `AEC/Section11/infra_11_10_tb_stage.lean` (definitions only: `TbWitness`, the two witnesses as a `Bool` family; `TbDiag`, the diagram clause of the conclusion; `TbStage`; `TbLe`, an arrow of stages). New stubs, each in its own file:
- `infra_11_10_tb_return_iso` (4494): a structural isomorphism V → X taking the image of f back to f.
- `infra_11_10_tb_exchange` (4494, Lemma 11.4): g(R) ∪ extra is a witnessing partition of Y for any witnessing partition R of X. This is needed because the return isomorphism need not carry the named pieces of V onto those of X.
- `infra_11_10_tb_transport` (4494): the child of V for the witness c.
- `infra_11_10_tb_fresh_stack` (4494): complementary pieces stack along a composite.
- `infra_11_10_tb_le_refl`, `infra_11_10_tb_le_trans`, `infra_11_10_tb_base`: identity, composition, root stage.
- `infra_11_10_tb_succ`, `infra_11_10_tb_limit` (4494; Lemma 11.5): successor and limit steps. The limit step takes a coherent chain (geometric arrows composing) of fewer than µ stages.
- `infra_11_10_tb_branch` (4494): a stage that has passed every level.
- `infra_11_10_tb_leaf_rich` (4496): the rich leaf.
No hypothesis beyond `infra_11_10_tb_build`'s own.

Board hygiene: the placeholder theorems `infra_11_{7,9,10,11,12,13}_{setup,main_construction,key_estimate,coherence,closure} : True := trivial` in `AEC/Section11/ResultsSupport.lean` are deleted (obsolete goals), with their `have :=` uses in `AEC/Section11/Results.lean` and their board nodes and edges.


### infra_11_10_tb_return_iso proved (Dec 14)

aec.tex 4494: "Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f." The permitted arrow X → V preserves the diagram of f (`diagram_preserved`, #β < µ); `diagram_symm` and `diagram_iso` at µ give a structural isomorphism V → X taking the image of f to f.


### infra_11_10_tb_le_refl proved (Dec 14)

The identity: `SystemArrow.refl` (permitted by `isStructIso_refl` and `structural_iso`) with `GeometricArrow.idArrow`. (`infra_11_10_tb_fresh_stack` was proved in the previous commit `2f43d41f` together with the return isomorphism: the pieces of X → V and of V → V' stack by injectivity of the vertex maps.)


### infra_11_10_tb_le_trans proved (Dec 14)

Composite scheme arrow (`W.comp`) and geometric arrow (`compArrow`); faces agree through `onVertex_castCarrier` and `castCarrier_trans`, as in `infra_11_12_bd_succ`.


### infra_11_10_tb_base proved (Dec 14)

REPAIR OF STUB DECOMPOSITION: the stub now takes `hls0 : ls K ≤ D.lam0` (a hypothesis of `infra_11_10_tb_build`), only to see that vertices are nonempty (λ₀ ≥ LS(K) ≥ ℵ₀) for the unused marks of levels not yet passed. The root stage is X with identity arrows, empty complementary pieces and no level passed.


### infra_11_10_tb_leaf_rich proved (Dec 14)

aec.tex 4496: "At every leaf make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over the original X_∅." `hrich` gives a rich extension of the end stage, `Gb.realize` makes it an object, and `arrow_exists` gives the scheme arrow. The complementary pieces over X are the old ones carried forward plus the new complementary pieces (`infra_11_10_tb_fresh_stack`). The root rank is µ: it contains the new root complement (rank µ) and lies in the root piece (size µ). The diagrams of every level move along the permitted arrow (`diagram_preserved`, `infra_11_11_occ_map`).


### Handoff (Dec 14, after d5c6b621)

Commits this session (all on origin/main):
- `2ca4da0e`: split of `infra_11_10_tb_build` (INTERPRETATION: per-branch construction; REPAIR OF STUB DECOMPOSITION: stage definitions in `infra_11_10_tb_stage.lean`, eleven stubs, `tb_build` is now the assembly of `tb_branch` and `tb_leaf_rich`). The 30 placeholder goals `infra_11_{7,9,10,11,12,13}_{setup,...,closure} : True := trivial` were deleted, along with their board nodes. The pending board refresh from e0a02f6a went into this commit.
- `2f43d41f`: `infra_11_10_tb_return_iso` (and `infra_11_10_tb_fresh_stack`, in the same commit).
- `513b9783`: `infra_11_10_tb_le_refl`. `1eff2291`: `infra_11_10_tb_le_trans`. `155f7dcf`: `infra_11_10_tb_base` (REPAIR OF STUB DECOMPOSITION: adds `hls0`, a hypothesis of tb_build). `d5c6b621`: `infra_11_10_tb_leaf_rich`.

Board: sorryCount 16, done 1784, open 8, blocked 15, provisional 45. Frontier: `infra_11_10_tb_exchange`.

Open Claim 11.10 tree stubs and the plan for each:
- `infra_11_10_tb_exchange` (frontier): show each `g(R_s) ∪ extra_s` is a relative basis of Y at s, then `infra_11_4_assemble` (Lemma114Replace). Work in `(PY.mat hD hls0 hY s).contract (piecesStrictBelow Q s)` with Q the named pieces of Y (`indepOver_iff_strict`, `relativeSpan_eq_closure`, `inP_eq_closure` in `infra_11_4_criterion_fwd.lean` / `infra_11_4_lower_span.lean`). R_s and the named piece of X at s are both relative bases of X at s (`infra_11_4_piece_relbasis`), so their images have the same closure in the contraction (`f.mat_comap`). Then `Matroid.contract_closure_eq` gives (N／g(R_s)).Indep extra_s, and `Indep.contract_indep_iff` gives independence of the union; the span is the same closure. LargeVertices of a pointed system: `D.lam0 ≤ card` via `(P.copy t).injective` and `D.card_eq` (as in `infra_11_10_li_root`).
- `infra_11_10_tb_transport`: the return isomorphism d : V → X (`tb_return_iso`), then h = d ; w.sf c (`W.comp`, permitted). The face of h is a PointedSystemMap q = (w.g c) ∘ d' (`Gb.permitted_iff`). Take R = d'(pieces of V) (a witnessing partition of X: `GLObjectCode.imageWitness`) and repiece G (Y c) by `tb_exchange` (`GeometricSystem.repiece`, `infra_11_12_repiecePointed`). Then realize (`Gb.realize`), as `infra_11_12_cu_realize` does. The diagram clause is `diagram_refl` in Y c transported along the realizing isomorphism, since h(sf(f j)) = (w.sf c)(f j).
- `infra_11_10_tb_succ`: if η ∈ a.done use `tb_le_refl`. Otherwise use `tb_transport` with c = b η and `tb_fresh_stack`. The new marks are `fun p => if p.1 = η then m' p.2 else kg (a.m p)`, with no cast since the type depends only on p.2. Old diagrams move along the permitted child arrow exactly as in the proof of `tb_leaf_rich`.
- `infra_11_10_tb_limit`: copy `infra_11_12_bd_limit`. The chain maps are the given coherent `kg`, so no common upper bound is needed. Use `infra_11_5_union_system` (needs D.lam0 ≤ μ: μ is a vertex size via uniformity and copies, or record if not derivable) and `Gb.realize`. Marks and diagrams come from any stage where the level was passed, and are well defined by coherence and `TbLe`'s marks clause.
- `infra_11_10_tb_branch`: a coherent-chain recursion over `WithTop J`. `infra_78_coherent_chain_engine` (AEC/Section7/ChainEngine.lean) needs exact function equalities of non-dependent maps, which fails off-domain when stages share objects. So copy-modify it with on-domain equality, or carry the coherent geometric arrows in a custom well-founded recursion. Successor at β ⋖ k adds level β via `tb_succ`; limits use `tb_limit`; the root is `tb_base` (now takes `hls0`). Pass `hls0` to `tb_base`.

Nodes with their own sorry outside the tree (from `grep`): 11.9 `infra_11_9_second`; 11.11 `infra_11_11_product_pos`, `infra_11_11_free_lift`; 11.12 `infra_11_12_fb_product`, `infra_11_12_fh_image`; Section 12 `infra_12_2_step`, `infra_12_3_above`, `infra_12_5_raw`, `infra_12_6_above`; Section 14 `infra_14_3_step`, `infra_14_5_point`. Provisional nodes need no work and turn done when their dependencies are proved.

Next leaf: `infra_11_10_tb_exchange`.


### infra_11_10_tb_exchange proved (Dec 14)

aec.tex 4360: "Replacing H_s by any basis of the same flat over its lower span". Closure algebra in the point matroids, with no use of `Lemma114Replace`: along the pointed arrow g each vertex matroid of X is the comap of Y's (`PointedSystemEmb.mat_comap`), so the images of two witnessing partitions of X (R and the named pieces) have the same closure at every vertex of Y. Hence, at each t, the closure of g(R below t) ∪ (extra below t) is P(Y_t) (Equation (12) for the new family). At the top vertex, the complementary pieces are independent after contracting g(named pieces); contracting a set and contracting its closure differ only by deleting loops (`contract_closure_eq_contract_delete`), so they stay independent after contracting g(R). This gives independence of the union and its disjointness from g(R), which yields the label-disjointness and the second conclusion. LargeVertices of both systems comes from the copies of M₀ (`D.card_eq`), as in `infra_11_10_li_root`.


### infra_11_10_tb_transport proved (Dec 14)

aec.tex 4494: "Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V ... Extend chosen basis pieces at every step." The return isomorphism d : V → X (`tb_return_iso`) is permitted (`structural_iso`), and its face dP is bijective at every vertex because the face carriers are equivalences. So the image R of the named pieces of V is a witnessing partition of X (`GLObjectCode.imageWitness`), and `tb_exchange` re-pieces Y c by g_c(R_s) ∪ extra_s, where extra is the complementary partition from the witness's joint freshness. The re-pieced system is uniform at µ (each new piece has size µ), so `Gb.realize` gives V' with a pointed bijective φ carrying pieces onto pieces. The geometric arrow is φ ∘ g_c ∘ dP, which carries the pieces of V into those of V'. The scheme arrow is d ; sf_c ; e, where e comes from `arrow_exists` for φ, and its faces agree by composing the three agreements. The new marks φ(m_c) lie in φ(extra), and their diagram with f is the witness's own diagram carried along the permitted e (`diagram_preserved`, `infra_11_11_occ_map`), because d(sf(f j)) = f j.


### infra_11_10_tb_succ proved (Dec 14)

aec.tex 4494: "Transport the two witness extensions along this isomorphism to form the children of V." If η has already been passed, use `tb_le_refl`. Otherwise `tb_transport` with c = b η gives the child V'. The new stage composes the scheme arrows (`W.comp`) and the geometric arrows (`exists_comp`; the face agreements compose through the casts). Its complementary pieces over X are the old ones carried forward plus the new ones (`tb_fresh_stack`). The marks are `if p.1 = η then m' p.2 else kg (a.m p)`, and they are distinct because the old and new complementary pieces are disjoint. Old diagrams move along the permitted child arrow as in `tb_leaf_rich`.


### infra_11_5_union_system_inf added (Dec 14)

REPAIR OF STUB DECOMPOSITION, for the limit step of Claim 11.10. aec.tex 4362 (Lemma 11.5): "Same-level chains of total size the level have unions in G_L". `infra_11_5_union_system` assumes `D.lam0 ≤ μ`, but `infra_11_10_tb_build` has no such hypothesis, and it does not follow from the frame: a uniform level only fixes the piece sizes. The bound was used for two things only. One is large vertices, which a pointed system already has through its copies of M₀ (`D.card_eq`). The other is `ℵ₀ ≤ μ`, which holds because eligible levels are infinite (aec.tex 2088, Convention 5.1). `infra_11_5_union_system_inf` is a copy of that proof with `ℵ₀ ≤ μ` in place of `λ₀ ≤ μ`, with provenance in the file note. The original is unchanged.


### infra_11_10_tb_limit proved (Dec 14)

aec.tex 4494: "At limit nodes take unions along the branch. ... The total size along a branch is µ, so all unions are allowed." This follows `infra_11_12_bd_limit`, with the given coherent maps kg as the chain maps, so no common upper bound is needed. The union is taken by `infra_11_5_union_system_inf` (#I < µ), realized by `Gb.realize`, and the stages map into it by φ ∘ g0_i, which carry pieces into pieces. One scheme arrow sk_i comes from `arrow_exists` for each stage. All the composites sf_i ; sk_i are equal, because they agree with the same geometric arrow X → union and face carriers are injective. Passed levels are the union of the stages' passed levels. Marks are read at any stage where the level was passed, which is well defined by the marks clause of `TbLe` and coherence. Complementary pieces are the union of the images. Diagrams move along sk_i as in `tb_succ`.



### infra_11_10_tb_engine added (Dec 14)
- New node AEC/Section11/infra_11_10_tb_engine.lean: copy of infra_78_coherent_chain_engine (AEC/Section7/ChainEngine.lean) whose associativity hypothesis is only required on composable arrows (Arr s t f, Arr t u g, Arr u v h). REPAIR OF STUB DECOMPOSITION: the branch recursion of Claim 11.10 (aec.tex 4494, "Build a tree of extensions of X at level µ. ... At limit nodes take unions along the branch") tags arrows with their end stages, and that composition is associative only on composable pairs, so the Section 7 engine (global associativity) does not apply verbatim.



### infra_11_10_tb_branch proved (Dec 14)
- Coherent chain of stages over WithTop J by infra_11_10_tb_engine: root tb_base, successor tb_succ (passes the level b eta), limit tb_limit along Set.Iio k (#(Iio k) <= #J + 1 < mu). Arrows are tagged with their end stages (TbTagged, none = identity); helper defs TbTagged.comp / Arr / toArr live in the same file. Every eta : J is done at its successor and stays done (TbLe is monotone in done), so the top stage has done = univ. Statement unchanged; no new hypotheses.



### Handoff (Dec 14, after 814f5bab)
Claim 11.10 is finished: tb_exchange, tb_transport, tb_succ, union_system_inf, tb_limit, tb_engine and tb_branch are proved. tb_build, tree_leaves, tree, remaining, assemble and claim_11_10 are now done (axioms: propext, Classical.choice, Quot.sound). todo/infra_11_10_tree.lean and todo/infra_11_10_zero_ktype.lean are deleted. Plan for each remaining sorry node, in paper order:
- infra_11_11_product_pos (open, col 1). aec.tex: "Realize a finite product successively by free lifts along a chain of extensions ... Claim 11.10 then says that every jointly fresh finite tuple has this product type." Before filling, split it into stubs (its own commit):
  (a) product_exists: induction on k with general_proposition_6_12_scheme (existence of General.IsProductTied), giving joint plus the IsFiniteProductTied chain for the singleton list. CHECK FIRST: 6.12 only gives products at levels in its own subclass T of T5, but product_pos takes an arbitrary Tail T with hfree. If mu in T does not guarantee 6.12 at mu, the stub is unprovable as stated. In that case restore sorry, record the exact statement and the reason, and see how infra_11_11_remaining picks T (it could pick T inside 6.12's subclass, an INTERPRETATION of "eventually").
  (b) chain_fresh: each new coordinate is fresh over the preceding host by hfree (FreeLiftFresh), and pieces extend along the chain, so the whole tuple is JointlyFreshIndexed over X.
  (c) type_transfer: Gd.fresh mu (FreshUniqueness) gives SamePointedGeometricType for b and the product tuple. Convert this to SameGaloisType of freshList.subConcat with joint; this needs the working-package bridge from equal G_L diagrams to a system isomorphism, as in the proof text "The established working package therefore gives a system isomorphism".
  (d) assembly.
- infra_11_11_free_lift (open, col 1): the freshness argument of Claim 11.11 (finite character, Lemma 6.9 approximations, majority estimate, rank count m > |c|). It is coarse, so decompose into stubs following the paragraphs at text.md:191-197 before filling.
- infra_11_12_fb_product, infra_11_12_fh_image (open, col 2): read their headers. fb_product uses general_theorem_7_13_scheme and Propositions 6.12/6.13.
- 11.13 (dominated, embed; blocked on claim_11_11 and the dom_* stubs), then infra_11_9_second (blocked on 11.10-11.13 and 11.7).
- infra_12_2_step, infra_12_3_above, infra_12_5_raw (open, col 4); infra_12_6_above (needs lemma_12_5); infra_14_3_step (needs theorem_12_2); infra_14_5_point.
- Finally confirm that theorem_1_2 and theorem_1_3 go done.

### Claim 11.11 product clause split (Dec 14)
REPAIR OF STUB DECOMPOSITION. `infra_11_11_product_pos` took any tail `T` with `FreeLiftFresh`, but "Realize a finite product successively by free lifts along a chain of extensions" (aec.tex 4462) needs Theorem 6.10 free lifts to exist at the level, which `general_theorem_6_10_scheme` gives only on its refined subclass. aec.tex 2773: "We use the refinements of the eligible levels required in Section 6."; 4424: "Refine the levels using Proposition 11.7." So product_pos and `infra_11_11_product` now take `hlift : TiedLiftLevels W T` (same-level existence clause of 6.10), and `infra_11_11_remaining` refines the free-lift tail by `infra_11_11_pp_levels` (EligibleSubclass) before the product and bounded clauses. claim_11_11's statement is unchanged.
New nodes (AEC/Section11): `infra_11_11_pp_levels` (6.10 refinement), `infra_11_11_ppChain` (definition: chain invariant, the c-tuple is jointly fresh and is the tied product of b's singleton types), `infra_11_11_pp_step` (one free-lift link), `infra_11_11_pp_chain` (induction on k), `infra_11_11_pp_transfer` (Claim 11.10: two jointly fresh k-tuples with the same labels have one type, the k-coordinate `fresh_one`). product_pos becomes the assembly: joint := the c-tuple, E := identity.
REPAIR OF STUB DECOMPOSITION (Dec 14): `infra_11_11_pp_step` split into `infra_11_11_pp_lift` (a tied free lift of the next fresh singleton to Y', fresh over Y', as a coordinate d; hlift + hfree + permitted_iff), `infra_11_11_pp_fresh_extend` (pure geometry: stacked pieces, tb_fresh_stack), `infra_11_11_pp_prod_extend` (one more factor of IsFiniteProductTied: x = old c-tuple, y = lift); pp_step is their assembly.

### Handoff (Dec 15, after 403b29f1)
Commits this session: 6409ca63 (split product_pos; level refinement), 52adb92a (pp_levels), 288ce90d (board nodes), cb6c15c0 (pp_transfer), b7d37fa5 (pp_chain), a9179d11 (product_pos assembly), aa86f8c7 (split pp_step), 7c59e44b (pp_fresh_extend), c2453bf4 (pp_prod_extend), 403b29f1 (pp_step assembly).
Counts: sorry 11; done 1801; open 7; blocked 11; provisional 42. Labels used: REPAIR OF STUB DECOMPOSITION (product_pos/product take hlift : TiedLiftLevels W T; remaining refines levels by pp_levels; aec.tex 2773 "We use the refinements of the eligible levels required in Section 6.", 4424 "Refine the levels using Proposition 11.7.").
Next leaf: infra_11_11_pp_lift (the only sorry under the Claim 11.11 product clause; product_pos, product, pp_step, pp_chain are provisional on it).
- infra_11_11_pp_lift, finding: FreeLiftFresh needs a pointed GeometricArrow geoVQ : G_{Y'} → G_{qB.host} whose faces agree with qB.incl. hlift gives qB with permitted qB.incl, but GLSchemeBase.permitted_iff only yields a PointedSystemMap (Definition 11.1: pointed, witnessing partitions extend). That has no extends_piece / indep_image, so it is not a GeometricArrow, and the repo has no conversion. Plan: (a) stub infra_11_11_pp_present: for permitted s : V → H there is H' (Gd.realize of G_H with pieces re-chosen to extend the image of V's pieces, via infra_11_4_extend_relbasis), a structural iso H ≃ H', and a pointed GeometricArrow V → H' agreeing with the composite (Gd.arrow_exists). First check whether indep_image follows from strong embeddings of the vertex models (Definition 11.1 text, aec.tex 4338) and quote it. (b) stub infra_11_11_pp_tied_iso: IsTiedFree is invariant under a structural iso of the lift's host. (c) pp_lift: cases qB, subst ν = μ, apply (a) and (b), then hfree, and set d := castCarrier hvt (carrier of the value). PUnit ≃ PUnit reindexing goes by Subsingleton.elim. If (a) is false (pieces can't be re-chosen while keeping the face of Y'), record it and look at whether FreeLiftFresh should take a PointedSystemMap (fidelity check against aec.tex 4448-4460 first).
- infra_11_11_free_lift (open): unchanged from the previous handoff. Decompose by the proof paragraphs at aec.tex 4450-4460 (finite character witness c; diagram invariance; m = |c|+1 jointly fresh b with Lemma 6.9 approximations; majority estimate with a common index; working-package isomorphism F_i fixing c; rank contradiction).
- Then infra_11_12_fb_product, infra_11_12_fh_image, 11.13, infra_11_9_second, and Sections 12 and 14, as in the previous handoff.

- Dec 15, Claim 11.11 pp_lift split (REPAIR OF STUB DECOMPOSITION). Quotes: aec.tex 4280 (Definition 11.1) "An arrow X → Y is a commuting family of pointed strong embeddings for which a witnessing partition for X extends to a witnessing partition for Y."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."; 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system." The Theorem 6.10 lift's host is reached by a permitted arrow (a PointedSystemMap), while FreeLiftFresh reads freshness against named pieces through a GeometricArrow. New stubs: infra_11_11_pp_present (re-present the host with pieces f(named pieces of V) ∪ (Q \ f(R)), Lemma 11.4 exchange via infra_11_10_tb_exchange, then Gd.realize / Gd.arrow_exists) and infra_11_11_pp_push (tied freeness survives pushing the host along a permitted arrow: diagram_preserved + diagram_trans). FreeLiftFresh is not changed: by 4332/4280 freshness over V is read in a presentation whose pieces extend those of V, which is what pp_present supplies. pp_lift, pp_step, pp_chain, product_pos, product now take hD, hls0, passed down from infra_11_11_remaining (already a hypothesis there; not a new paper hypothesis). Difficulty entries added for pp_lift, pp_step, pp_chain, pp_present, pp_push.

- Dec 15, FreeLiftFresh restated to Definition 11.8 as stated (INTERPRETATION). Quote aec.tex 4608: "A list of coordinates in an extension Y of X, with individual active labels, is jointly fresh over X if it is a sublist of the complementary pieces for some such extension of the pieces of X. At a single label s, the corresponding condition is independence over cl(P(X_s) ∪ D_s(Y))."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."; 4637 "The free lift of p^X_s along an arrow X → V is fresh over V." Finding: the old conclusion asked the free lift's coordinate to lie in the complement of the NAMED pieces of an arbitrary host q.host. That is stronger than the paper's claim and is not what its proof gives (the proof shows independence over cl(P(V_s) ∪ D_s(Y)); a coordinate fresh in that sense need not be a member of a basis chosen for the host beforehand, and by Gd.realize every re-choice of basis is the named basis of some object). New def JointlyFreshSome (AEC/Section11/JointFreshSome.lean): some witnessing partition Q of Y extends the image of X's pieces and the list lies in its complementary pieces; JointlyFreshIndexed.some gives it from the named form. FreeLiftFresh's conclusion is now JointlyFreshSome; its hypothesis (a realization of p^X_s fresh against the named pieces of p.host) is unchanged. Users adapted: infra_11_12_fb_contra (same contradiction: Q's complement is still disjoint from U's own piece), infra_11_11_pp_lift (new stub infra_11_11_pp_refresh, REPAIR OF STUB DECOMPOSITION: re-present the host by Q, then pp_push again). JointlyFreshIndexed itself is unchanged in this commit; where it is a hypothesis (Claims 11.10, 11.11 product/hull, 11.12) the Lean statements ask for the named-piece form, which is a special case of the paper's; recorded here as an open fidelity note, not changed.

- Dec 15, infra_11_11_free_lift split (REPAIR OF STUB DECOMPOSITION) by the proof paragraphs aec.tex 4650-4656: fl_finite_char (4650 "finite character gives a finite tuple c ⊆ P(V_s) with a ∈ cl(c ∪ D_s(Y))"), fl_approx (4652-4656: m = |c|+1 jointly fresh tuple, Claim 11.10 marginals, Lemma 6.9 approximations, majority with a common index, "Since X → V is an arrow, this tuple remains independent modulo D_s(V)", working-package isomorphisms F_i fixing c; the hard core, to be split further), fl_iso_closure (4656 "F_i[D_s(Y)] = D_s(V). Transporting the dependence witness"), fl_rank (4656 relative rank), fl_indep (assembly: the coordinate is independent over cl(P(V_s) ∪ D_s(Y))), fl_some_of_indep (4608 "At a single label s, the corresponding condition is independence over cl(P(X_s) ∪ D_s(Y)). For several labels these relative conditions assemble into joint freshness by Lemma 11.4"). free_lift is now the assembly; its todo/ file is dropped.

### infra_11_12_fh_image split (Dec 15)

REPAIR OF STUB DECOMPOSITION. aec.tex 4528 "Call its image U." The hull step is now an assembly of four stubs: `infra_11_12_fh_present` (the re-pieced hull Z realized as an object U, with permitted arrows k : Z → U and kinv : U → Z inverse to each other and a pointed arrow G_X → G_U agreeing with sz ; k), `infra_11_12_fh_dominated` (all-domination over X + b moves along k), `infra_11_12_fh_occ` (reading an occurrence through agreeing faces) and `infra_11_12_fh_faces` (face agreement and composition). The assembly is proved. The earlier note on this node said the realized object might not share the vertex bijection of X; `GLSchemeBase.arrow_exists` answers that, since its `SchemeFacesAgreeP` includes equality of the face vertex maps. No statement of a paper result changed.

### infra_11_11_fl_approx: blocker (Dec 15)

aec.tex 4654 "Take a sufficiently long bounded family of approximations, inside X, for tp(b/X), as in Lemma 6.9. By the support-copy construction in that Lemma, every approximating tuple has the same diagram as b without parameters". The repo's Lemma 6.9 (`lemma_6_9`, Section 6) is proved only for single-model schemes (`SingleModelData`, one-vertex shape). Claim 11.11 applies it to the scheme G_L, a general `WorkingScheme` on a multi-vertex shape, and `General.IsTiedFree` (the free-lift hypothesis) quantifies over approximation sequences, so it gives nothing until one exists. Also missing: the support-copy property (every approximating tuple has b's parameter-free diagram), which `ApproximationSequence` does not record. Plan: (1) a general-scheme Lemma 6.9 for G_L at a tail of levels, with support copies; (2) a fresh m-tuple at label s over X (Proposition 11.6 rich extensions, `infra_11_10_tb_fresh_stack`); (3) majority with a common index outside the finitely many exception sets (`few_exceptions`, m finite); (4) diagram equality to a system isomorphism fixing c (`W.diagram_iso`); (5) independence modulo D_s carried along X → V (`infra_11_4_criterion_fwd`). Left sorry.

### FiniteHullImage gains the finiteness of d (Dec 15)

INTERPRETATION. aec.tex 4524: "A finite tuple d of Y is contained in a subextension X → U → Y whose complementary pieces have finite sizes." The internal abbrev `FiniteHullImage` (Claim1112.lean) now takes `#ι < ℵ₀`, which its only caller `infra_11_12_finite_hull` already has (`hd`). `infra_11_12_fh_dominated` takes `#ι < μ`: all-domination moves along the isomorphism Z ≅ U through `W.diagram_preserved`, which is stated for bounded lists. No paper-result statement changed.

### Handoff (Dec 15, after 533dee1c)

Remaining `sorry` (9 tokens; the word in Section7/MixedLevel.lean is only a comment):
- `infra_11_11_fl_approx` (open): needs Lemma 6.9 for the scheme G_L. The repo's `lemma_6_9` covers single-model schemes only, and it also needs the support-copy property. Plan: see "infra_11_11_fl_approx: blocker" above. Split it first into (1) general-scheme approximation sequences with support copies for G_L, (2) a fresh m-tuple at label s, (3) a common majority index, (4) diagram equality giving an isomorphism fixing c, (5) independence modulo D_s along X → V. When it is done, `fl_indep`, `free_lift` and `claim_11_11` close, since their assemblies are proved.
- `infra_11_12_fb_product` (open): see the proof notes in its file. It needs a scheme-level witnessing chain for an ω-list inside a given object U (Theorem 7.13's chain clause exists for single-model schemes only), plus local character (`infra_613s_local`) at cofinality ω and base change (`general_proposition_6_12_scheme`). Split it along aec.tex 4530-4534.
- `infra_11_9_second`: blocked on claim_11_12 / claim_11_13, which wait on fb_product and claim_11_11.
- Section 12 (`infra_12_2_step`, `infra_12_3_above`, `infra_12_5_raw`, `infra_12_6_above`) and Section 14 (`infra_14_3_step`, `infra_14_5_point`): unchanged. See the in-file notes (the occurrence-tagged splitting tree, the tagged frozen layout, and the mutual induction package).

### infra_11_11_fl_approx split (Dec 15)

REPAIR OF STUB DECOMPOSITION. aec.tex 4454 "Put m = |c| + 1, and choose an m-tuple b jointly fresh over X, all at label s. ... Take a sufficiently long bounded family of approximations, inside X, for tp(b/X), as in Lemma 6.9. ... For each coordinate, the majority estimate gives the diagram of (a, c) outside a uniformly bounded set of approximation indices. Choose the family longer than the union of these finitely many exceptional sets."; 4456 "Since X → V is an arrow, this tuple remains independent modulo D_s(V). The comparison just obtained is an equality of G_L-diagrams ... The established working package therefore gives a system isomorphism F_i: Y ≃ V taking a to a_i and fixing the displayed tuple c. It carries every lower vertex onto its counterpart and preserves the pointed closure". Finding: Lemma 6.9 for an arbitrary working scheme already exists (`infra_69s_exists_seq`, Section 6, approximation sequences at size `max lam ℵ₀` and length above it, on an eligible subclass), so the blocker recorded above was only the single-model `lemma_6_9`; no copy is needed. New stubs (all Section 11, Claim 11.11 internal): `infra_11_11_fl_iso_of_diag` (equal bounded diagrams at one level give a vertexwise bijective pointed map of the faces), `fl_majority` (majority estimate for the tied free lift on a query in V), `fl_value_diag` (the lift has the type's parameter-free diagram), `fl_point_map` (pointed maps keep points), `fl_closure_reflect` (bijective pointed maps reflect cl(A ∪ D_s)), `fl_fresh_free` (a fresh coordinate is a point outside cl(g[A] ∪ D_s(Y)) for every set A of points of X_s), `fl_indep_insert` (exchange step), `fl_choose` (greedy choice of m indices avoiding a countable set), `fl_push_indep` (independence over D_s along an arrow). `fl_approx` is now their assembly (still sorry until they are filled).

REPAIR OF ENGLISH PROOF (fl_choose). The paper approximates tp(b/X) for a jointly fresh m-tuple b. Its existence needs Proposition 11.6 rich extensions ("Such types exist by the rich extensions of Proposition 11.6 and categoricity", aec.tex 4446), which are not among the hypotheses of Claim 11.11 in Lean (no `D.LamClosed`, no `RichExtensionsAt`). The same conclusion is reached from approximations of tp(a/X) itself: over any finite set A of points of X_s, all but ℵ₀ approximating entries have the diagram of a with A, so (by `fl_iso_of_diag`, `fl_closure_reflect`, `fl_fresh_free`) are points outside cl(A ∪ D_s(X)); choosing the m entries one at a time gives an m-tuple independent modulo D_s(X), and the finitely many majority exception sets for (a, c) are avoided as in the paper.

INTERPRETATION (levels). `FreeLiftFresh`, `FreeLiftIndep`, `FreeLiftApprox` take `p.ν = μ` and `q.ν = μ`: aec.tex 2773 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated." The working package's isomorphism F_i : Y ≃ V (`W.diagram_iso`) is stated at one level. Both callers (`infra_11_11_pp_lift`, `infra_11_12_fb_contra`) pass `rfl`.

INTERPRETATION (eligible subclass). `claim_11_11`, `claim_11_12`, `claim_11_13`, their assemblies and remaining nodes, `infra_11_11_free_lift`, `fl_indep` and `fl_approx` take `hT5 : ∃ T5, EligibleSubclass W.eligible T5`, as `claim_11_10` already does: aec.tex 2773 "We retain the eligible-subclass hypothesis of Convention 5.3". Lemma 6.9 (`infra_69s_exists_seq`) needs it, and without it no eligible subclass of the levels exists, so the conclusion `∃ T, EligibleSubclass W.eligible T` could not be proved. This restates over-strong statements to the paper's standing convention; no other change.

### Handoff (Dec 15, after 83bd5e4b)

Commits this session: 7f7f7d37 (split fl_approx into nine stubs; hT5 for Claims 11.11-11.13; one-level hosts in FreeLiftFresh/Indep/Approx), 540ffc4c (board nodes and edges for the stubs), 3750671e (fl_point_map), 0416d8ea (fl_iso_of_diag), 1df5e15e (fl_majority), c6eeb8ac (fl_indep_insert), 3c5bccfa (fl_choose), a83f16df (fl_push_indep), 6f024bc3 (fl_closure_reflect), eee138e9 (fl_value_diag), 83bd5e4b (fl_fresh_free). All nine stubs are proved; only the assembly `infra_11_11_fl_approx` is left in Claim 11.11.

Next leaf: `infra_11_11_fl_approx` (assembly). Plan:
1. T: `obtain ⟨T5, hT5⟩ := hT5`; `obtain ⟨T, hTT5, hseq⟩ := infra_69s_exists_seq W hpack T5 hT5`; return T (EligibleSubclass.trans hTT5 hT5) with Tail ⟨hTe.1, hTe.2.1⟩.
2. intro; `cases p`/`cases q` and `subst` the level equations (p.ν = μ, q.ν = μ) so p.host, q.host are at μ.
3. seq for p from hseq with lam := ℵ₀ (#p.idx = 1 < μ from ep): τ = ℵ₀, τ + ℵ₀ < #κIndex, so #κIndex > ℵ₀.
4. hvt and point: `fl_value_diag` gives DiagramEq p.val (q.val ∘ e); `fl_iso_of_diag` (p.host → q.host) gives sf, E with the value going to the value (same vertex v). Vertex: face agreement (h6, h7: SchemeFacesAgree includes (Gd.F X).vertex v = (Gd.F p.host).vertex v and likewise V, q.host; h5 gives X = V) turns the given hvt for p into one for q. Point: `fl_fresh_free` with A = ∅ gives the p-value in P, `fl_point_map` moves it (E agrees with sf through the faces: SchemeFacesAgreeP).
5. Comparison tuple for j, c: Zc : Fin j → occurrences of V, Zc l := (Gd.F V).toOccurrence ⟨s, hs, c l⟩. `fl_majority` with Z = Zc (#Fin j ≤ ℵ₀ = τ) gives the countable bad set B. Rows: I := {i // (Gd.F X).vertex (seq.family i pt).1 = s}, r i := castCarrier of the carrier; its complement in κIndex is inside the empty-query exception set (few_exceptions, ≤ ℵ₀), so #I > ℵ₀. hgood for a finite A ⊆ P(X_s): enumerate A as occurrences ZA of X (finite, ≤ τ); few_exceptions ZA gives ≤ ℵ₀ bad i; for a good i, `fl_iso_of_diag` (p.host → X) gives E with value ↦ r i and geoXP-images of A ↦ A (faces, `infra_11_11_occ_map`), then `fl_point_map` (point) and `fl_closure_reflect` + `fl_fresh_free` (not in cl(A ∪ D_s(X))).
6. `fl_choose` with m = j + 1 and B (pulled back to I) gives g; a k := geoXV.onVertex s (r (g k)); injective (geoXV injective), IndepOver by `fl_push_indep`; for each k, g k ∉ B gives DiagramEq (anchored q Zc) (pushed row, Zc) in q.host vs V, and `fl_iso_of_diag` gives E : q.host → V with the q-value ↦ a k and q.incl(Zc) ↦ Zc; translate to geoVQ (c l) ↦ c l by h7 and `infra_11_11_occ_map`.
When this is proved, fl_indep, free_lift, claim_11_11 close.

Then: `infra_11_12_fb_product` (scheme-level witnessing chain for an ω-list, Theorem 7.13 chain clause for G_L; split along aec.tex 4530-4534), `infra_11_9_second`, Claim 11.13, Section 12 (`infra_12_2_step`, `infra_12_3_above`, `infra_12_5_raw`, `infra_12_6_above`), Section 14 (`infra_14_3_step`, `infra_14_5_point`), then theorem_1_2 / theorem_1_3, as in the previous handoff.


### Dec 15: infra_11_11_fl_approx proved; infra_11_12_fb_product split

- infra_11_11_fl_approx (e7bb040e) is proved from the nine fl_ stubs: tail = the Lemma 6.9 tail of infra_69s_exists_seq at query size ℵ₀; rows are the approximations of p whose value sits at label s (all but countably many, by the empty query); fl_choose picks j+1 rows avoiding the countable fl_majority exceptions for c; fl_iso_of_diag turns each diagram equality into the pointed isomorphism. fl_indep, free_lift, infra_11_11_remaining and claim_11_11 went done. No new hypotheses.
- infra_11_12_fb_product: REPAIR OF STUB DECOMPOSITION, split along aec.tex 4470-4478 into infra_11_12_fb_local (Prop 6.13 on an ω-witnessing chain, 4476 "Proposition 6.13 at the limit of cofinality ω makes the actual type tp(d/V_ω; U) free from some V_n"), fb_join (4476 "Hence d and a_n have product over V_n"), fb_swap (2688 "Binary products are symmetric, with the indicated permutation of coordinates"), fb_descend (4478 "together with the freeness of a_n over V_n from X, gives that a_n and d have product over X"), fb_congr (2688 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices"). The general-scheme witnessing chain already exists (infra_713s_witness); it is built in a common extension of U, which the paper allows (4470 "Equivalently, the witnessing-chain amalgamation may retain all of these data in a common extension").
- REPAIR OF ENGLISH PROOF (fb_swap, fb_descend): the paper's "base-change rule of Proposition 6.12" ((p ⊗ q)^B = p_B ⊗ q^B, 2690) as formalized (infra_612s_base_change) needs both factors to be free lifts over B; tp(d/V_n) is not one. The descent swaps the factors over V_n, restricts the base along X → V_n by transitivity of tied free lifts (a_n is tied free over V_n from X, the chain's free clause), and swaps back over X.
- Assembly plan is in the note of AEC/Section11/infra_11_12_fb_product.lean.


### Handoff (Dec 15, after 2987cd12)

Commits this session: e7bb040e (infra_11_11_fl_approx assembly; fl_indep, free_lift, infra_11_11_remaining, claim_11_11 now done), d0eb961a (split infra_11_12_fb_product into fb_local, fb_join, fb_swap, fb_descend, fb_congr; board nodes, edges, difficulty entries), 63f7ebed (fb_join), 3507425c (fb_descend), 2987cd12 (fb_swap).

REPAIR OF STUB DECOMPOSITION (fb_descend): the stub takes Nonempty S.Vertex (so the host of the realization x has level ≥ μ, W.vertex_card, for infra_79s_tied_trans); the assembly discharges it from the G_L scheme face: ⟨(Gd.F X).vertex.symm ∅⟩.

Open in Claim 11.12 (only these have their own sorry): infra_11_12_fb_congr, infra_11_12_fb_local, then the assembly infra_11_12_fb_product (plan in its file note).
- fb_congr plan. Galois transitivity (infra_79s_galois_trans) needs the middle tuple at the top level, and the realization x of an IsProductTied witness has an unknown level, so do not chain through x. Instead: (a) free lift y2 of q' over p.host (general_theorem_6_10_scheme existence, level μ); (b) the missing piece is that tied freeness depends only on the Galois type of the source: IsTiedFreeMixed f q' y e', SameGaloisType q q' eq refl ⟹ IsTiedFreeMixed f q y (eq.trans e'). Prove it from the definition: an approximation sequence of q is one of q' (few_exceptions transfers because typeJoint q Z and typeJoint q' Z have equal diagrams, from the Galois equality), and the conclusion DiagramEq (typeJoint q Z0) (anchored ..) follows by DiagramEq transitivity. Consider making (b) its own stub node first. (c) prod2: IsProductTied p q (p.join y2) via (b); the uniqueness clause of general_proposition_6_12_scheme gives joint ≈ p.join y2 (both at level μ); (d) conclude with x' := p (ex' := ep.symm, from SameGaloisType.symm and fbs_reindex/fbs_congr in fb_swap), y' := y2, joint' ≈ joint ≈ p.join y2 with p.join y2 at level μ as the middle (infra_79s_galois_trans).
- fb_local plan: build General.SameLevelChain with δ = ω, obj i := C.stage (eω.symm i.toNat) (coe into WithTop), le := C.step, unionObj := C.stage ⊤, toUnion i := C.step le_top, joint from C.continuous at ⊤ (⊤ is no successor in WithTop L.δ since ℕ has no maximum; it has predecessors); then infra_613s_local with #p.idx < ℵ₀ = cof ω.
- Assembly: see the note in AEC/Section11/infra_11_12_fb_product.lean. Extra tail needed: ℵ₀ < μ (for #(Σ i : ℕ, PUnit) < μ in infra_713s_witness); {μ ∈ T | ℵ₀ < μ} is an eligible subclass of T.

Then, in paper order: Claim 11.13 nodes (none currently own a sorry), infra_11_9_second (blocked on claim_11_12), Section 12 (infra_12_2_step, infra_12_3_above, infra_12_5_raw, infra_12_6_above), Section 14 (infra_14_3_step, infra_14_5_point), then theorem_1_2 / theorem_1_3.

### infra_11_12_fb_source_congr (stub, Dec 15)

REPAIR OF STUB DECOMPOSITION: step (b) of the fb_congr plan is its own node, AEC/Section11/infra_11_12_fb_source_congr.lean: tied freeness of a lift depends only on the Galois type of the tuple it lifts (IsTiedFreeMixed f q' y e' and SameGaloisType q q' eq refl give IsTiedFreeMixed f q y (eq.trans e')). aec.tex 2688: "realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices." It reached the board through the header mechanism (no catalog hand edit).
- infra_11_12_fb_source_congr proved (Dec 15): infra_79s_tiedFreeMixed_left_congr, with the diagram hypothesis from infra_79s_diagramEq_of_sameGalois reindexed along Equiv.sumCongr eq refl (round trip by Equiv.symm_apply_apply). sorryAx-free.
- todo/: deleted the 21 standalone hole files whose nodes are solved (done, or provisional with no sorry of their own: infra_11_12_finite_bound), and their .index.json entries.
- infra_11_12_fb_congr proved (Dec 15), sorryAx-free. Route (the handoff plan, without Galois transitivity): free lift y2 of q' over p.host (general_theorem_6_10_scheme, level μ); infra_11_12_fb_source_congr makes y2 a tied free lift of q, so IsProductTied p q (p.join y2); the uniqueness clause of general_proposition_6_12_scheme gives SameGaloisType joint' (p.join y2); then IsProductTied p' q' joint' with realization p (ep.symm, from SameGaloisType.swap_refl/symm) and lift y2. Coordinate bookkeeping via fbs_reindex/fbs_congr with Equiv.symm_trans_apply and simp (no rfl on casts). No label needed: no statement changed.
- infra_11_12_fb_local proved (Dec 15), sorryAx-free: General.SameLevelChain with δ = ω, obj n := C.stage (eω.symm n) (the natural number of a finite ordinal via Ordinal.lt_omega0), union C.stage ⊤, joint from C.continuous at ⊤ (no a ⋖ ⊤ because eω.symm (eω a + 1) lies between); infra_613s_local with #p.idx < ℵ₀ = cof ω (Ordinal.cof_omega0). No statement changed.
- infra_11_12_fb_product (assembly) proved (Dec 15), sorryAx-free; claim_11_12, infra_11_12_finite_bound and claim_11_13 now show done. Route, aec.tex 4470-4478: the ω-list (a_i) is product-independent over X by Claim 11.11 (infra_11_11_fresh_pi with FiniteFreshProduct from infra_11_11_remaining; 4470 "It is jointly fresh and hence product-independent over X"); infra_713s_witness gives the witnessing chain V_0 → ⋯ → V_ω in a common extension (4470 "Equivalently, the witnessing-chain amalgamation may retain all of these data in a common extension"); d read in the chain's ambient is tied free over some V_k (fb_local); a_k and d have product over V_k (fb_join), swap (fb_swap), base change to X with a_k free over V_k from X (C.free, fb_descend), swap back, and fb_congr moves the product onto the tuples of U (Galois types through the chain's ambient: comm_A, into_step, mark_spec).
  - INTERPRETATION: the levels are cut to ℵ₀ < μ (eligibleTail _ (Order.succ ℵ₀), an eligible subclass of T) so the ω-list is bounded at level μ, as Theorem 7.13 requires; aec.tex 3233 "Let $ b = (b\_i)_{i < \delta}$ be a bounded product-independent list of finite tuples over $ X $ at a sufficiently closed eligible level." The statement already asserts the conclusion on an eligible subclass T' of T, so no statement changed.
  - The list is indexed by ULift ℕ (TupleList indices live in Type u); JointlyFreshIndexed.comp along ULift.down transfers freshness. The case of a shape with no vertex is vacuous (the G_L face gives a vertex (Gd.F X).vertex.symm ∅).

### Handoff (Dec 15, after 2cf4e99c)

Commits this session: 1e3b5ac2 (board scripts: own sorry computed from each node's declaration; new nodes registered from file headers; axioms_check runs the same discovery), 61e14fdc (split infra_11_12_fb_source_congr off fb_congr), 548768e5 (fb_source_congr proved; todo/ files of 21 solved nodes deleted), fc766635 (fb_congr), 3a151cd2 (fb_local), 2cf4e99c (fb_product assembly). Claim 11.12 and Claim 11.13 are now done on the board; claim_11_11 was already done.

Board: 7 sorry; 4 open / 3 blocked / 1854 done / 31 provisional. Own-sorry nodes left: infra_11_9_second (open, next in paper order), infra_12_2_step, infra_12_3_above, infra_12_5_raw (open), infra_12_6_above, infra_14_3_step, infra_14_5_point (blocked). theorem_1_2 / theorem_1_3 are provisional (waiting on infra_1_2_assemble / infra_1_3_assemble, which wait on Sections 11-14).

New nodes now reach the board on their own: give the file a "- result:" / "- step:" header, declare theorem <id> in AEC/SectionN/<id>.lean, and import it from the parent's file (or mention it in the parent's proof). Only the difficulty entry is still added by hand (holes-difficulty.json).

Plan for infra_11_9_second (aec.tex 4492-4496; not yet split, split it into stubs first):
1. Levels. ClassifyAmalgam asks the back-and-forth at μ, and the paper says "Choose countable exhaustions of the two targets by bounded lists; these exist because the eligible level µ has cofinality ω". Take T' ⊆ the intersection of the categoricity levels with the Proposition 11.7 / Claim 11.10-11.13 levels, cut to μ with cof μ.ord = ℵ₀ (sups of ω-sequences: still unbounded and countably sup closed, so an eligible subclass). Label INTERPRETATION with that quote.
2. Transport (stub): realize X, Y, Z as G_L objects (proposition_11_7 / GLSchemeBase.realize) and fY, fZ as permitted arrows with pieces carried onto pieces ("Identify the two bases with X").
3. Exhaustion (stub): each target is the union of countably many bounded lists (cof ω, finitely many vertex sorts).
4. Invariant (new def, own file): a partial isomorphism between subextensions U1 → Y and U2 → Z over X, complementary pieces inside CY / CZ, agreeing with the prescribed e.
5. Forth step (stub): ChosenRankCost (Claim 11.12) over U1 with Q := CY to take in the next list using only remaining specified coordinates; the e-images on the Z side are jointly fresh over U2 (a separate stub: specified coordinates outside the current pieces are jointly fresh); ComplementsEmbed (Claim 11.13) transported by the current isomorphism embeds the enlargement into Z realizing the matching; span identities give the invariant ("The span identities show that its complementary pieces are exactly the specified images of the new pieces").
6. Back step: the forth step with Y and Z exchanged (same stub, applied symmetrically).
7. Union (stub): the union of the ω-chain of coherent isomorphisms is a pointed bijective geometric arrow Y → Z over X realizing e ("The union of these countably many coherent isomorphisms covers both targets").
8. Assembly.

Sections 12 and 14 (after 11.9): search the repo for splitting-tree / tagged-layout machinery before building it, as the earlier handoffs say.

### infra_11_9_second split (Dec 15)

REPAIR OF STUB DECOMPOSITION. `infra_11_9_second` is now the assembly of eleven stubs (AEC/Section11/infra_11_9_sc_*.lean), along aec.tex 4413, 4424 and 4492-4496:
- sc_root_iso, sc_categorical: 4413 "In particular G_L is categorical at these levels." The first assertion needs a root isomorphism e_∅; INTERPRETATION: it comes from the categoricity of the pointed working scheme (4017 "Proposition 10.6 (Pointed working levels) ... form a categorical working scheme").
- sc_scheme: 4424 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available for G_L." Proposition 11.7, Claim 11.10 (GLSchemeData), Claims 11.12/11.13 levels. INTERPRETATION: levels cut to countable cofinality, 541 "Eligible working levels have countable cofinality", used at 4492 "these exist because the eligible level µ has cofinality ω".
- sc_transport: 4492 "Identify the two bases with X" (systems realized as objects of G_L).
- sc_exhaust: 4492 "Choose countable exhaustions of the two targets by bounded lists".
- sc_init: 4492 "Initially use id_X."; sc_forth / sc_back: 4494; sc_reflect: 4494 "The span identities show that its complementary pieces are exactly the specified images of the new pieces"; sc_union: 4496; sc_core: the alternation.
- INTERPRETATION (sc_defs): the current isomorphism U1 ≅ U2 between subextensions of Y and Z is one object U of G_L with arrows to Y and Z over X (`infra_11_9_Stage`); no new hypothesis.
- The zero-axis second assertion is proved first inside the assembly, since Claim 11.10 uses it for n ≠ 0 (4500 "The already proved second assertion for zero axes").
- No paper-result statement changed.
- sc_forth proved (Dec 15): 4494 "apply Claim 11.12 over the current subextension on the first side ... Claim 11.13, transported by the current isomorphism, embeds the enlarged subextension into the second target". The joint freshness of the e-images is proved inline from the stage's matching and injectivity of e (no separate stub needed).
- sc_back, sc_union, sc_core proved (Dec 15). sc_back: the forth step on the swapped stage (Y, Z exchanged, e inverted). sc_union: 4496 "The union of these countably many coherent isomorphisms covers both targets ... It realizes all prescribed basis bijections". sc_core: rounds of forth on the k-th list of Y then back on the k-th list of Z.
- sc_root_iso left sorry (Dec 15): Proposition 10.6's categoricity in the repo needs the fixed diagram (4017 "whose enumeration has diagram ∆"; `C.RealizesDiagram`) or a strong map between the two pointed roots; `GeometricSystem.IsPointed` has only the legacy `D.Delta`. Needs the fixed diagram added to pointed systems (definitional change), not done. This is now the only sorry under `infra_11_9_second`.

### Handoff (Dec 15, after 744c5970)

- Done this session: infra_11_9_second split into 11 stubs (bdd3411c); proved sc_categorical, sc_scheme, sc_transport, sc_exhaust, sc_init, sc_reflect, sc_forth, sc_back, sc_union, sc_core. infra_11_9_second has no own sorry; its only open leaf is sc_root_iso.
- sc_root_iso (open): needs the fixed diagram on pointed systems (4017 "whose enumeration has diagram ∆"). GeometricSystem.IsPointed has only the legacy D.Delta; Proposition 10.6's categoricity in the repo (PointedCopies.IsPointedScheme, infra_10_9_compare) needs C.RealizesDiagram or a strong map between the pointed roots. The same gap blocks the zero-axis case of infra_12_2_step (ExactBoundaryLiftingAt at n = 0 is exactly a root isomorphism over the copies). Suggested fix: add the fixed diagram to GeometricSystem.IsPointed (a definitional change touching Section 11/12/14 constructions), then root_iso follows from IsPointedScheme's third clause.
- Remaining open: infra_12_2_step, infra_12_3_above, infra_12_5_raw (massive; Section12/ResultsSupport has only True placeholders for 12.2-12.6); blocked: infra_12_6_above, infra_14_3_step, infra_14_5_point.
- Board: 7 sorry; 4 open / 3 blocked / 1864 done / 32 provisional; check_board 0 problems. theorem_1_2, theorem_1_3, infra_1_2_assemble, infra_1_3_assemble remain provisional (upstream of Sections 12/14).
- Next leaf: infra_11_9_sc_root_iso after the IsPointed diagram change; otherwise split infra_12_2_step into stubs.


### Fixed diagram ∆ on pointed systems (Dec 15)

- INTERPRETATION (definition, aec.tex 4015 "Choose an enumeration m̄₀ of M₀ and place it as a strong model in a sufficiently large well-ordered presentation of K. ... Fix the stabilized diagram ∆ of this entire enumeration. The initial supporting positions of this placement will be held fixed in later order presentations."; 4017 "models with a distinguished strong copy of M₀ whose enumeration has diagram ∆"; 529 "We retain a distinguished strong copy of its base model M₀, with a fixed diagram for its enumeration, in the later models; these are the pointed models used below."; 4268 "a family (X_t : t ⊆ A) of pointed models"). New file `AEC/Section10/FixedDiagram.lean`: `MinimalData.Placement` (order presentation E, initial order J₀, strong copy of M₀ in E(J₀)), its large presentation E(J₀ + λ) with λ the well-order of the stable-diagram threshold `D.diagramBound = t(|M₀| + ℵ₀)`, and `MinimalData.HasDiagram M c`: the list c has in M the stable diagram (`StableDiagram.SameD`, Prop 4.2) of the enumeration in one fixed placement chosen by `Classical.choice`. Lemmas: preserved by strong maps (5304 "the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models"), restricts to strong submodels above the threshold, two ∆-copies have equal stable diagrams, and presentations extending the placement after J₀ carry ∆.
- `GeometricSystem.IsPointed` gains `root_diagram : D.HasDiagram (X.vertex ∅) (copy ∅)`; every vertex then has ∆ (`IsPointed.diagram`). The legacy `copy_delta` (`MinimalData.Delta`, constructed as `True` in Prop 10.2) is kept only for the Section 10 `PointedModel` interface. Section 10 is unchanged (its scheme already uses `PointedCopies.RealizesDiagram`).
- `PointedOrderTemplate` gains `copy_diagram` (its large presentation has ∆; 4388 "Choose a fixed initial order carrying the whole enumeration of M₀"); `infra_11_6_template` builds it from the fixed placement. `tsysP` takes `D.diagramBound ≤ µ` and `infra_11_6_presents` raises µ₀ accordingly (Prop 11.6's µ₀ is existential: no statement change).
- Repaired constructions (root_diagram from the source system): restrictAxes, union_system(_inf), split, glue_pointed, repiece (three copies), 11_10 zero_lift, 14_3_base.
- Section 14, INTERPRETATION with quotes: aec.tex 5188 "Fix a common uniform level γ ... Choose it strictly above the no-growth threshold λ of Corollary 10.10, and above all fixed point and single-model thresholds." Lemma 14.2 (`lemma_14_2`, `infra_14_2_assemble`, `infra_14_2_remaining`, `infra_14_2_subcubes`) gains `hγΔ : D.diagramBound ≤ γ`, the paper's "above all fixed point ... thresholds", next to the existing `hγ0` (γ > λ₀) and `hγbasis` (Cor 10.10). It is not implied by γ > λ₀: the stable-diagram threshold t(λ₀) exceeds λ₀. The subcube roots contain ≥ γ seeded coordinates, so `infra_14_2_su_system` (new hypothesis `hUbig`) restricts ∆ to them. Corollary 14.4 (`corollary_14_4`, `infra_14_4_assemble/remaining/zero/zero_system`): restated to "any two models of cardinality κ carrying the fixed point pattern" (5292), i.e. both pointed models carry ∆; the former form used the vacuous legacy invariant. `infra_14_5_point` (open) now also concludes ∆ (5306 "The fixed diagram on its whole enumeration is preserved by the strong inclusion, so M has the required point pattern").
