module

public import AEC.Section8.Results
public import AEC.Section8.MarkedPair
public import AEC.Section7.RetractionPair
public import AEC.Section7.Results
public import AEC.Section7.IsolationBound
public import AEC.Section7.RelativeIsolationTransfer
public import AEC.Section7.Lemma72Mixed
public import AEC.Section6.GaloisCrossLevel
public import AEC.Section8.Lemma83Stages12
public import AEC.Section8.Lemma83Stage3F
public import AEC.Section8.Lemma83SampleData

@[expose] public section

/-!
# Lemma 8.4 for the Prop 5.6 scheme: assembly of the layout argument (cycle 102)

English (Lemma 8.4): "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds. Suppose
A ≤ U, A ≤ C, C ≤ T, T′ are underlying arrows, A, U are at level ν, and C, T, T′ are at level µ.
Suppose (A, U, b) is a small marked pair inside T, its specified image (A, U′, b′) is inside T′, and
the map U ≃ U′ fixes A. Suppose further that b/C and b′/C are the prescribed free extensions and
corresponding bounded tuples of U, U′, jointly with the marks, have equal types over C. For each
σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If v ∈ T
and v′ ∈ T′ have length at most σ, their comparisons on joint tests from U and C of total size at
most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U′ are read by
the specified map."

Proof (paper). "Present (A, U, b) as F^b(H) on a well-order of size ν. Given a questioned bounded
tuple from C, include it over A in a level-ν subobject V ≤ C. Append a universal strip to H,
retaining size ν, to obtain H′. The base presentation of the pair template is a natural term
presentation into the already working scheme C. The presentation-invariant universal-strip result
embeds V over A into A_{H′}. Corollary 6.7 then embeds A_{H′} into C over this copy of V. The joint
bounded diagrams of U and A_{H′} inside T are the diagrams of the natural layout U_H ∪ A_{H′} inside
U_{H′}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the
marginal of b over A_{H′} is the prescribed free extension. Lemma 7.2 determines its joint type. The
argument applies both to (8) and to the specified image inside T′. It includes equalities between
the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate
tuple in either ambient, each bounded test over the layout has a local realization in U_{H′}, by
mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over
(8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3
gives a bound depending on the candidate arity and the fixed template, not on H, H′ or V. If the
two candidates disagree on the questioned test, their placed comparisons disagree and yield a
witness within that bound. Its second-part parameters lie in A_{H′}, already embedded into C; its
first-part parameters lie in the original U. This is the required small witness."

Fidelity note (cycle 102). The paper never builds a *common object* `D` below `T` and `T′`: it only
matches *bounded joint diagrams* of the layout `U_H ∪ A_{H′}` inside `U_{H′}` with those inside `T`
and inside `T′` ((8)). So the old node wording "common object D" was over-strong; the diagram-level
statement is `infra_84_layout_amalgam` below. The structures `Layout84Setup` / `Layout84Layout` record
the objects of the paper's proof.
-/

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}


/-- The cut-off `k(σ)` of Lemma 8.4 for the Prop 5.6 scheme: the template-only bound `g` of
Proposition 6.3 at the candidate arity `max σ ℵ₀`, plus `LS(K)`. It is `< ν` for eligible `ν > σ`
(`infra_84_C_tests_single`), and it does not depend on `H`, `H′`, `V`, or the objects. -/
noncomputable def bound84 (P : SingleModelData K) (σ : Cardinal.{u}) : Cardinal.{u} :=
  P.g (max σ ℵ₀) + ls K

/-! ## Leaves of `infra_84_layout_amalgam` -/


/-- `bound84 P σ < ν` for an eligible `ν > σ` (Prop 6.3's `g` is below every eligible level above
its argument). -/
theorem bound84_lt (P : SingleModelData K) {ν σ : Cardinal.{u}} (hν : ν ∈ P.eligible)
    (hσ : σ < ν) : bound84 P σ < ν := by
  have hσ' : max σ ℵ₀ < ν := max_lt hσ (P.aleph0_lt hν)
  have hg : P.g (max σ ℵ₀) < ν :=
    (hν.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below (max σ ℵ₀) (le_max_right _ _) hσ'
  exact add_lt_of_lt (P.aleph0_le hν) hg hν.2


end AEC
