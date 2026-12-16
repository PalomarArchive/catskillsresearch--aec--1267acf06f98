module

public import AEC.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-173
- step: (t3c) a nonempty chain of stages (ordered by agreement), of bounded heights, has an upper bound: the stage of strict height the supremum of the heights whose level i is that of any member of height > i.
- excerpt: aec.tex 4716 "take unions along each branch and in the reference chain"; 4698 "Those images will be retained at all later stages."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_union {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    (S : Set (Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f))
    (hS : IsChain StrictTree.Agrees S) (hne : S.Nonempty) (B : Ordinal.{u})
    (hB : ∀ a ∈ S, a.1 ≤ B) :
    ∃ v : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f, ∀ a ∈ S, StrictTree.Agrees a v := by
  classical
  have trans : ∀ {a b c : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f},
      StrictTree.Agrees a b → StrictTree.Agrees b c → StrictTree.Agrees a c := by
    rintro ⟨la, a⟩ ⟨lb, b⟩ ⟨lc, c⟩ ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨h1.trans h2, ?_⟩
    simp only at h1 h2 e1 e2 ⊢
    rw [← StrictTree.restrict_restrict h1 h2 c, e2, e1]
  have upper2 : ∀ a ∈ S, ∀ b ∈ S, ∃ m ∈ S, StrictTree.Agrees a m ∧ StrictTree.Agrees b m := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; exact ⟨a, ha, ⟨le_rfl, rfl⟩, ⟨le_rfl, rfl⟩⟩
    rcases hS ha hb hab with h | h
    · exact ⟨b, hb, h, ⟨le_rfl, rfl⟩⟩
    · exact ⟨a, ha, ⟨le_rfl, rfl⟩, h⟩
  have upper3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∃ m ∈ S, StrictTree.Agrees a m ∧
      StrictTree.Agrees b m ∧ StrictTree.Agrees c m := by
    intro a ha b hb c hc
    obtain ⟨m1, hm1, h1, h2⟩ := upper2 a ha b hb
    obtain ⟨m, hm, h3, h4⟩ := upper2 m1 hm1 c hc
    exact ⟨m, hm, trans h1 h3, trans h2 h3, h4⟩
  have hbdd : BddAbove (Sigma.fst '' S) := ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hB a ha⟩
  have hle : ∀ a ∈ S, a.1 ≤ sSup (Sigma.fst '' S) := fun a ha => le_csSup hbdd ⟨a, ha, rfl⟩
  by_cases hatt : ∃ a ∈ S, a.1 = sSup (Sigma.fst '' S)
  · obtain ⟨⟨la, A⟩, ha, hal⟩ := hatt
    refine ⟨⟨la, A⟩, fun b hb => ?_⟩
    obtain ⟨⟨lm, M⟩, hm, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 b hb _ ha
    obtain ⟨lb, B'⟩ := b
    dsimp only at h1 h2 e1 e2 hal
    obtain rfl : lm = la := le_antisymm (hal ▸ hle _ hm) h2
    subst e1 e2
    exact ⟨h1, rfl⟩
  have hex : ∀ i : Ordinal.{u}, ∃ a, a ∈ S ∧ (i < sSup (Sigma.fst '' S) → i < a.1) := by
    intro i
    by_cases hi : i < sSup (Sigma.fst '' S)
    · obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne.image _) hi
      exact ⟨a, ha, fun _ => h⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, fun h => (hi h).elim⟩
  obtain ⟨sel⟩ : Nonempty (∀ i : Ordinal.{u},
      {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f // a ∈ S ∧ (i < sSup (Sigma.fst '' S) → i < a.1)}) :=
    ⟨fun i => ⟨_, Classical.choose_spec (hex i)⟩⟩
  have eC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1)
      (η : Set.Iio i → Bool), p.2.C i hpi η = q.2.C i hqi η := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq i hpi hqi η
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    rfl
  have eR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1),
      p.2.R i hpi = q.2.R i hqi := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq i hpi hqi
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    rfl
  have gPC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool), HEq (p.2.PC i hpi η) (q.2.PC i hqi η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gPR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1), HEq (p.2.PR i hpi) (q.2.PR i hqi) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gcopy : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool), HEq (p.2.copyF i hpi η) (q.2.copyF i hqi η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gb : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool), HEq (p.2.b i hpi η) (q.2.b i hqi η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gtf : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : Order.succ i < p.1) (hqi : Order.succ i < q.1), p.2.testFace i hpi = q.2.testFace i hqi := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gtest : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : Order.succ i < p.1) (hqi : Order.succ i < q.1) (η : Set.Iio i → Bool) (c : Bool) (j : β), HEq (p.2.test i hpi η c j) (q.2.test i hqi η c j) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gincC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hpj : j < p.1) (hqj : j < q.1) (η : Set.Iio j → Bool), HEq (p.2.incC hij hpj η) (q.2.incC hij hqj η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gincR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hpj : j < p.1) (hqj : j < q.1), HEq (p.2.incR hij hpj) (q.2.incR hij hqj) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  refine ⟨⟨sSup (Sigma.fst '' S),
    { C := fun i hi η => (sel i).1.2.C i ((sel i).2.2 hi) η
      R := fun i hi => (sel i).1.2.R i ((sel i).2.2 hi)
      PC := fun i hi η => (sel i).1.2.PC i ((sel i).2.2 hi) η
      PR := fun i hi => (sel i).1.2.PR i ((sel i).2.2 hi)
      C_uniform := fun i hi η => (sel i).1.2.C_uniform i ((sel i).2.2 hi) η
      R_uniform := fun i hi => (sel i).1.2.R_uniform i ((sel i).2.2 hi)
      incC := fun {i j} hij hj η => cast (congrArg
        (fun Z => GeometricArrow K Z ((sel j).1.2.C j ((sel j).2.2 hj) η))
        (eC (sel j).1 (sel i).1 (sel j).2.1 (sel i).2.1 i (hij.trans_lt ((sel j).2.2 hj))
          ((sel i).2.2 (hij.trans_lt hj)) (branchRestrict hij η)))
        ((sel j).1.2.incC hij ((sel j).2.2 hj) η)
      incR := fun {i j} hij hj => cast (congrArg
        (fun Z => GeometricArrow K Z ((sel j).1.2.R j ((sel j).2.2 hj)))
        (eR (sel j).1 (sel i).1 (sel j).2.1 (sel i).2.1 i (hij.trans_lt ((sel j).2.2 hj))
          ((sel i).2.2 (hij.trans_lt hj))))
        ((sel j).1.2.incR hij ((sel j).2.2 hj))
      incC_pointed := by
        intro i j hij hj η
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.incC_pointed hij _ η
      incR_pointed := by
        intro i j hij hj
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.incR_pointed hij _
      incC_refl := by
        intro j hj η
        try dsimp only
        generalize sel j = p
        obtain ⟨⟨lp, M⟩, hp, hpi⟩ := p
        exact M.incC_refl _ η
      incR_refl := by
        intro j hj
        try dsimp only
        generalize sel j = p
        obtain ⟨⟨lp, M⟩, hp, hpi⟩ := p
        exact M.incR_refl _
      incC_comp := by
        intro i j k hij hjk hk η
        try dsimp only
        generalize sel i = p; generalize sel j = q; generalize sel k = r
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lr, P''⟩, hr, hri⟩ := r
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := upper3 _ hp _ hq _ hr
        dsimp only at h1 h2 h3 e1 e2 e3; subst e1 e2 e3
        exact M.incC_comp hij hjk _ η
      incR_comp := by
        intro i j k hij hjk hk
        try dsimp only
        generalize sel i = p; generalize sel j = q; generalize sel k = r
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lr, P''⟩, hr, hri⟩ := r
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := upper3 _ hp _ hq _ hr
        dsimp only at h1 h2 h3 e1 e2 e3; subst e1 e2 e3
        exact M.incR_comp hij hjk _
      R_step := by
        intro i hi
        try dsimp only
        generalize sel i = p; generalize sel (Order.succ i) = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.R_step i _
      copyF := fun i hi η => (sel i).1.2.copyF i ((sel i).2.2 hi) η
      copyF_inc := by
        intro i j hij hj η
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.copyF_inc hij _ η
      b := fun i hi η => (sel i).1.2.b i ((sel i).2.2 hi) η
      b_pointed := fun i hi η => (sel i).1.2.b_pointed i ((sel i).2.2 hi) η
      b_comm := by
        intro i j hij hj η
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.b_comm hij _ η
      testFace := fun i hi => (sel (Order.succ i)).1.2.testFace i ((sel (Order.succ i)).2.2 hi)
      test := fun i hi => (sel (Order.succ i)).1.2.test i ((sel (Order.succ i)).2.2 hi)
      test_same := fun i hi => (sel (Order.succ i)).1.2.test_same i ((sel (Order.succ i)).2.2 hi)
      splits := fun i hi => (sel (Order.succ i)).1.2.splits i ((sel (Order.succ i)).2.2 hi)
      C_root := fun h => (sel 0).1.2.C_root ((sel 0).2.2 h)
      R_root := fun h => (sel 0).1.2.R_root ((sel 0).2.2 h)
      PC_root := fun h => (sel 0).1.2.PC_root ((sel 0).2.2 h)
      PR_root := fun h => (sel 0).1.2.PR_root ((sel 0).2.2 h)
      copyF_root := fun h => (sel 0).1.2.copyF_root ((sel 0).2.2 h)
      b_root := fun h => (sel 0).1.2.b_root ((sel 0).2.2 h) }⟩, fun a ha => ?_⟩
  obtain ⟨la, A⟩ := a
  refine ⟨hle _ ha, StrictTree.ext_pt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi η
    exact eC _ _ (sel i).2.1 ha i _ hi η
  · intro i hi
    exact eR _ _ (sel i).2.1 ha i _ hi
  · intro i hi η
    exact gPC _ _ (sel i).2.1 ha i _ hi η
  · intro i hi
    exact gPR _ _ (sel i).2.1 ha i _ hi
  · intro i j hij hj η
    exact (cast_heq _ _).trans (gincC _ _ (sel j).2.1 ha i j hij _ hj η)
  · intro i j hij hj
    exact (cast_heq _ _).trans (gincR _ _ (sel j).2.1 ha i j hij _ hj)
  · intro i hi η
    exact gcopy _ _ (sel i).2.1 ha i _ hi η
  · intro i hi η
    exact gb _ _ (sel i).2.1 ha i _ hi η
  · intro i hi
    exact gtf _ _ (sel (Order.succ i)).2.1 ha i _ hi
  · intro i hi η c j
    exact gtest _ _ (sel (Order.succ i)).2.1 ha i _ hi η c j
end
end AEC
