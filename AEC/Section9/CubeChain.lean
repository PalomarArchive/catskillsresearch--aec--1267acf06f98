module

public import AEC.Section9.infra_9_3_succ

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: AEC/Section9/text.md:58
- step: For each finite n, the n-fold marked increment construction gives a working scheme $ C_{n} $
  at sufficiently closed levels.
- note: Theorem 9.3 gives a separate existential for each `n`. Theorem 10.9 uses one sequence
  `C_0, C_1, …` in which each `C_{n+1}` is a marked increment of the given `C_n`. A `CubeChain`
  records such a sequence together with its increments, and `CubeChain.exists_of_zero` builds
  one from any marked zero stage by the successor step `infra_9_3_succ_step`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- **One compatible sequence of finite marked systems** (Theorem 9.3, used by Theorem 10.9:
"Write `C_n` for its `n`-fold marked iteration with the root prescription `r`"). Every stage is a
marked cube of the iteration over `W` and `r`, and `step n` presents `C_{n+1}` as the marked
increment of `C_n`. -/
structure CubeChain (W : WorkingScheme K oneVertexShape) (r : StationaryPrescription K _ W) where
  C : ∀ n, CubeScheme K n
  p : ∀ n, StationaryPrescription K _ (C n).W
  marked : ∀ n, (C n).IsMarked
  iter : ∀ n, CubeScheme.IteratedIncrement W r n (C n) (p n)
  step : ∀ n, CubeScheme.Increment (C n) (C (n + 1)) (p n)

namespace CubeChain

variable [CategoricalUnbounded K] {W : WorkingScheme K oneVertexShape}
  {r : StationaryPrescription K _ W}

/-- A marked stage of the iteration at depth `n`. -/
def Stage (W : WorkingScheme K oneVertexShape) (r : StationaryPrescription K _ W) (n : ℕ) :=
  {x : Σ C : CubeScheme K n, StationaryPrescription K _ C.W //
    x.1.IsMarked ∧ CubeScheme.IteratedIncrement W r n x.1 x.2}

/-- The successor stage chosen by `infra_9_3_succ_step`. -/
noncomputable def Stage.next {n : ℕ} (s : Stage W r n) : Stage W r (n + 1) :=
  let h := infra_9_3_succ_step K s.1.1 s.1.2 s.2.1 s.2.2
  ⟨⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩,
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2.2⟩

theorem Stage.next_increment {n : ℕ} (s : Stage W r n) :
    Nonempty (CubeScheme.Increment s.1.1 s.next.1.1 s.1.2) :=
  let h := infra_9_3_succ_step K s.1.1 s.1.2 s.2.1 s.2.2
  (Classical.choose_spec (Classical.choose_spec h)).2.1

/-- The stages obtained from a zero stage by repeated marked increments. -/
noncomputable def stages (s0 : Stage W r 0) : ∀ n, Stage W r n
  | 0 => s0
  | n + 1 => (stages s0 n).next

/-- **A compatible chain from any marked zero stage.** -/
theorem exists_of_zero (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : CubeScheme.IteratedIncrement W r 0 C0 p0) :
    Nonempty (CubeChain W r) := by
  let s := stages (W := W) (r := r) ⟨⟨C0, p0⟩, h0, it0⟩
  exact ⟨⟨fun n => (s n).1.1, fun n => (s n).1.2, fun n => (s n).2.1, fun n => (s n).2.2,
    fun n => Classical.choice (Stage.next_increment (s n))⟩⟩

/-- A chain built from a marked zero stage, retaining that stage definitionally. -/
noncomputable def ofZero (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : CubeScheme.IteratedIncrement W r 0 C0 p0) :
    CubeChain W r :=
  let s := stages (W := W) (r := r) ⟨⟨C0, p0⟩, h0, it0⟩
  ⟨fun n => (s n).1.1, fun n => (s n).1.2, fun n => (s n).2.1, fun n => (s n).2.2,
    fun n => Classical.choice (Stage.next_increment (s n))⟩

@[simp] theorem ofZero_C_zero (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : CubeScheme.IteratedIncrement W r 0 C0 p0) :
    (ofZero (W := W) (r := r) C0 p0 h0 it0).C 0 = C0 := rfl

end CubeChain

end
end AEC
