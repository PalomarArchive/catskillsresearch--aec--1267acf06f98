# Proof plan: Lemma 9.7 (`infra_9_7_above`)

**Target:** the unchanged declaration in [infra_9_7_above.lean](AEC/Section9/infra_9_7_above.lean).
**Witness:** take a smaller object `X` containing the given tuple `z` and list the
image of its **entire proper boundary** in `J`. The boundary of `X` is small in
`J` even when it has the full cardinality of `X`. The claim to prove is that
this *one* list works simultaneously for every boundary automorphism fixing it
and every test of arity at most `σ`.

## Why use the 9.5 type claim, not just Theorem 9.6?

[The paper](AEC/Section9/text.md) proves 9.7 by extracting bad tests along a
continuous chain, closing sections under the face automorphisms and their
inverses, and building a second binary tree. The usable result of the **first**
return tree is [CubeScheme.boundary_type_of_completion](AEC/Section9/ReturnTreeBuild.lean).
At a good level `ν` with completion it says: if `a : X → Y`, `b : X → Z` are
permitted and `d : ∂Y → ∂Z` preserves marks with `d ∘ ∂a = ∂b`, then **every
bounded proper-boundary tuple of `Y` has the same Galois type over the whole
of `X` as its image under `d`**. This is stronger than equality of diagrams
on the boundary alone: `X` can contain the non-boundary entries of `z`.
The helper takes a boundary **map**; it does not require `Y = Z`, that `d`
be onto, or that `d` extend to a map `Y → Z`.

The proposal is to put each test into exactly that configuration. It uses
completion already proved for the **same dimension `n`**, not an induction
hypothesis for `n - 1`. It never uses Theorem 9.8.

## 1. Select the levels, before selecting any test

1. From [infra_9_5_9_6_paired](AEC/Section9/PairedInduction.lean) with `hIter`
   and `hC`, take its eligible subclass `R₁`. On this subclass the `.2`
   component supplies `C.BoundaryCompletionAt hν`.
2. Independently take the eligible subclass `R₂` returned by
   `C.boundary_type_of_completion hC`. Set `R = R₁ ∩ R₂`. Use
   [EligibleSubclass.inter and .lim](AEC/Section5/EligibleSubclass.lean).
   Return `T = R ∩ Lim R`; forget countable-sup closure when returning
   `Tail`, not before forming `T`. An unbounded `Tail` by itself does not
   provide smaller good levels below each of its members.
3. Given `μ ∈ T`, `J`, `z : α → Occ J` and `σ`, choose **one**
   `ν ∈ R` with `max (#α) σ < ν < μ`. Use `max_lt` and the `small`
   argument in [Lemma85Spanning.lean](AEC/Section8/Lemma85Spanning.lean):
   `R ∩ Iio μ` is nonempty since its supremum is `μ > 0`, and
   `exists_lt_of_lt_csSup` gives the strict inequalities. Bind a single
   `hν : ν ∈ C.W.eligible` for all small objects.
4. Record once that `#ι ≤ σ` implies `#ι < ν`, and both `#(ι ⊕ α)` and
   `#(α ⊕ ι)` are `< ν` and hence `< μ`. Use `mk_sum`, `lift_id` and
   `Cardinal.add_lt_of_lt` at the infinite `ν`; no regularity or cofinality
   assumption on either cardinal is needed. No new orbit-counting cardinal
   is needed outside the previously proved type claim.

## 2. Choose the fixing list, once and for all

1. Apply [HasMixedDownward.downward](AEC/Section5/PackageClauses.lean) to `J`
   with the request `z`, using `ν ≤ μ` and `#α ≤ ν`. Obtain `X` at `ν`, a
   permitted `i : X → J` and `zX : α → Occ X` with `i.mapOcc (zX k) = z k`.
   The clause returns the entry equality the other way round; orient it now.
2. Use `β := BoundaryElt (C.faces hν X)` and
   `fixing := (C.boundaryMap i).mapBoundary`. This is a face-tagged list, not
   a subset of the top vertex. Its size is at most `ν`: forgetting the
   properness certificate injects `BoundaryElt` into `Occurrence` (inverse
   on its image by matching the vertex, proof irrelevance for properness).
   Apply [General.cardOcc](AEC/Section7/GeneralIsolation.lean), then `ν < μ`.
3. Return `⟨β, fixing, size, …⟩` **before** introducing `h`, `t` or `ι`.
   Fixing this list says, pointwise on *every* proper face `s`,
   `h_s (i_s x) = i_s x`. No claim that `h` acts on the top of `X` or fixes
   `z` is either available or necessary.

## 3. Build the small commuting triangle for one test

This is the main new construction. Keep `X`, `i` and `ν` from step 2 fixed.
Now take `h : ∂J → ∂J` fixing the list and `t : ι → ∂J` with `#ι ≤ σ`.
In this diagram `j`, `k` and `i` embed into the **given** `J`:

```text
X --a--> Y --j--> J       j ∘ a = i
X --b--> Z --k--> J       k ∘ b = i

∂Y --d--> ∂Z             ∂k ∘ d = h ∘ ∂j
                          d ∘ ∂a = ∂b
```

1. **Source section.** Turn `t` into the corresponding list of occurrences
   of `J` and call [infra_79s_tuple_section](AEC/Section7/infra_79s_id_testing.lean)
   with the base inclusion `i`. Obtain `Y`, permitted `j` and `a`,
   `a.comp j = i`, and a lift `tY : ι → Occ Y`. Keep
   `j.mapOcc (tY l) = occ(t l)`. Its first projection proves
   `IsProper (tY l).1.down`; do not assert this for an arbitrary tuple.
2. **Target section.** For **every** `y : BoundaryElt (C.faces hν Y)`,
   request the occurrence of `J` represented by `h(∂j(y))`. This list has
   size `≤ ν` by the same boundary injection as in step 2. Call
   `infra_79s_tuple_section` again, with the **original** base inclusion `i`,
   not with `j`. Obtain `Z`, permitted `k` and `b`, `b.comp k = i`, and
   lifts of those requests. Do not request only `h(t)`; that would give no
   map on the other elements of `∂Y`. The downward clause allows size
   **equal** to `ν`; these requests need not be strictly bounded in `Y`.
3. **Facewise factor.** Set `F := (C.boundaryMap j).comp h` and
   `G := C.boundaryMap k`. For each proper `s` and `x ∈ Y_s`, the target
   lift says `∃ y ∈ Z_s, G_s y = F_s x`. To extract this from equality
   of sigma-tagged occurrences, destruct the lift and identify the vertex
   *first*, then the carrier component. The analogous dependent elimination
   in [ProjectionSurjectivity.lean](AEC/Section9/ProjectionSurjectivity.lean)
   is useful; no scheme projection is required here.
4. Define `d_s := factorEmbedding F_s G_s rangeProof`. Use
   [strongFactorEmbedding](AEC/Section4/Results.lean) for strength and
   `factorEmbedding_apply` for `G_s (d_s x) = F_s x`. For compatibility
   at `s ⊆ r`, apply injectivity of `G_r`, rewrite by the factor equations,
   and use `F.compat` and `G.compat`. This constructs a `BoundaryMap`.
5. **Base agreement.** Apply injectivity of `k_s` and compute
   `k_s(d_s(a_s x)) = h_s(j_s(a_s x)) = h_s(i_s x) = i_s x = k_s(b_s x)`.
   This is exactly the `hover` required by `boundary_type_of_completion`.
   Remember [SystemArrow.comp](AEC/Section5/SystemArrow.lean) is written in
   travel order in Lean.
6. **Mark preservation without a new hypothesis.** `IsBoundaryIso h`
   only says that the face maps are bijective, whereas 9.5 needs
   `d.PreservesMarks C`. Obtain mark preservation of `∂a` and `∂b` from
   [boundaryMap_preservesMarks](AEC/Section9/BoundaryMarks.lean) using
   `(hC.arrows _ _ _).1 ha` and its counterpart for `b` (take the `.2`
   mark clause). If their equivalences on proper mark indices are
   `e : marks X ≃ marks Y`, `f : marks X ≃ marks Z`, use `e.symm.trans f`
   for `d`. Write any source index as `e m`. Its label is unchanged by the
   two label equalities; its occurrence is carried to the occurrence of
   `f m` by base agreement on the marked entry. This uses all **indices**,
   even if distinct entries have the same value.

**Acceptance test for the construction:** from the data above, produce
`d`, both commuting boundary equations, and `d.PreservesMarks C`.
No inverse for `h`, no surjectivity of `d`, and no full lift of `h` are needed.
Leave `IsBoundaryIso h` in the public statement even though this proof does
not need it. Keep the two face-level lemmas private unless another caller
actually needs them.

## 4. Read the diagram back in `J`

1. At `ν`, apply the type lemma from `R₂` with completion from `R₁`, the
   three objects `X,Y,Z`, the arrows `a,b`, the marked map `d`, the base
   equation, `tY`, its properness proof and `#ι < ν`. Write `tZ` for the
   resulting occurrence list `d(tY)` in `Z`. The conclusion is equality
   of the types of `tY` and `tZ` **over `X`**.
2. Apply [infra_79s_diagramEq_of_sameGalois](AEC/Section7/infra_79s_tied_congr.lean)
   to this equality with parameter list `zX` and both copies of
   `#(ι ⊕ α) < ν`. It gives the diagram in **test-first** order. Use
   [General.diagEq_sumComm](AEC/Section6/General615.lean) to obtain
   `D_Y(a(zX),tY) = D_Z(b(zX),tZ)`.
   In Lean, first identify the two `alignJoint (Equiv.refl _) (typeJoint …)`
   functions with their `Sum.elim` forms by `funext l; cases l <;> rfl`.
   Transport with `congrArg₂ (fun xs ys => C.W.DiagramEq (X := Y) (Y := Z)
   xs ys)` and then apply `diagEq_sumComm`. This avoids dependent `rw` on
   the host fields of `asTuple`.
3. Use `C.W.diagram_preserved` for `j` and `k` on these *whole* sums, with
   both the `ν` and the `μ` bounds. The left image is `(z,t)` because
   `a.comp j = i` and `j(tY) = t`. The right image is `(z,h(t))` because
   `b.comp k = i` and `∂k ∘ d = h ∘ ∂j`. Combine `diagram_symm` on the
   left transport, the small-level comparison, and the forward right
   transport using `diagram_trans`. This returns precisely the two
   `Sum.elim` lists of the target, including vertex tags and repetitions.

## Implementation order and verification

* **First milestone:** implement the face-factor lemma and the mark-triangle
  lemma; then assemble step 3 at fixed `μ,ν` without any tail arithmetic.
  The face-factor lemma, the mark-triangle lemma, and the type-to-diagram
  conversion in step 4 were each checked as standalone Lean examples while
  making this plan. The two-section construction and end-to-end assembly
  have **not** been checked. The first untested seam is unpacking the
  `tuple_section` lifts as same-face range witnesses.
* **Second milestone:** compose that fixed-level construction with the type
  lemma and both transports. Test `n = 0` (no proper faces: the test index
  must be empty if a test exists), `α` empty, and `#ι = σ`. None requires
  a nonempty test, a chosen default boundary entry, or a stronger public
  hypothesis.
* **Last:** add the level selection and the witness. Keep direct imports
  of the proof modules, not the parent `AEC.Section9.Results`, which
  imports this hole through its wrapper. Replace the stale Proposition
  9.1 header on the hole with the Lemma 9.7 reference and actual proof route.
  No downstream statement should change.
* Run `lake build AEC.Section9.infra_9_7_above AEC.Section9.Results`.
  Check all three layers, not just whether the build tolerates admissions:

  ```sh
  printf 'import AEC.Section9.Results\n#print axioms AEC.infra_9_7_above\n#print axioms AEC.infra_9_7_remaining\n#print axioms AEC.lemma_9_7\n' |
    lake env lean --stdin
  ```

  The target currently reports `sorryAx`; the paired theorem, the return-tree
  type lemma, the small-section lemma, the strong factor lemma, and the
  type-to-diagram lemma do not. Accept only if the three 9.7 declarations
  use no axioms beyond `propext`, `Classical.choice`, `Quot.sound` and no
  new assumptions have been added to the statement. A hole elsewhere,
  such as 9.8, is not a reason to weaken this criterion.

## What this would and would not validate

The proposed proof validates the stated fixing-list conclusion using earlier
results from the paper. It does **not** separately verify the paper's second
tree or its claim about closing one subpresentation under an automorphism
and its inverse. If implemented, record this reuse under Lemma 9.7 in the
companion paper and in the Palomar fidelity disclosure, distinct from the
already recorded larger-host variation in 9.5. Do not count 9.7 as a third
Palomar comparison target.

If a literal check of that passage is required, the next deliverable is
different: for a given bad automorphism, build one size-`ν` section
containing the old section and both test tuples, close it *in both
directions* by countably many downward steps, and prove that the union
restriction is bijective and fixes the old boundary. Then form the paper's
continuous chain of such bad steps and its common level-`ν` accumulator.
At each split retain only the boundary restrictions of `G` and `G ∘ h⁻¹`;
the common test is `G(u)`. At limits prove coverage and boundary coherence,
then complete the leaves. For the final orbit count the tests may have
different index types, so bound the cardinality of their dependent sum by
`χ · σ ≤ χ`, or explicitly reindex and pad the nonempty bad tests before
using a fixed-arity orbit helper. This is a separate fidelity check, not an
assumption needed for the two-section proof.
