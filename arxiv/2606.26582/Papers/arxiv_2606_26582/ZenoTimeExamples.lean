module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.ContinuumTimeExamples

/-!
# Section 10.3: Zeno Accumulation and Sawtooth Continuum Tree Examples

Formalization of Section 10.3 of Shravan Luckraz, "Time Structure in
Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Sections 10.1–10.2 are in
`Papers/arxiv_2606_26582/ContinuumTimeExamples.lean`.

## Main declarations

- `zenoTime`, `ZenoTimeOrder`, `zenoTimeOf`, `zenoTimeOrder_not_isIntervalFinite`,
  `zenoTimeOrder_not_exists_nat_rank`, `zenoTimeOrder_not_covBy_top`,
  `zenoTimeOrder_not_exists_isTransitiveReduction`: Zeno accumulation sequence $t_n = 1 - 2^{-n}$
  with limit $t_\infty = 1$, failure of interval-finiteness `(H)`, absence of discrete ranks and
  covers above `top`, and nonexistence of a transitive reduction.
- `twoPeak_zeno_distinct_limits`: two disjoint Zeno sequences on `twoPeakExcursion` converging to
  distinct classes `twoPeakA ≠ twoPeakB` with equal `treeHeight` equal to `1`.
- `zenoCombPeak`, `zenoCombNotch`, `zenoSawExcursion`, `zenoSawPoint`,
  `zenoSaw_distinct_equal_height_tendsto`: Zeno comb excursion on `[0, 1]` whose plateau on
  `[1/4, 1/2]` carries infinitely many dyadic notches accumulating at `1/2`, yielding infinitely
  many distinct classes converging to `[1/2]` with identical `treeHeight` equal to `1`.

## Source correspondence

- `newtreeinfinite.tex`, lines 664–681.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

/-! ## Section 10.3: Zeno accumulation (`t_n = 1 - 2^{-n}`, `t_∞ = 1`) -/

section ZenoAccumulation

private noncomputable def ptQuarter : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def ptHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def ptThreeQuarter : Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩

private lemma twoPeak_at_quarter : twoPeakExcursion ptQuarter = 1 := by
  rw [twoPeakExcursion_apply]; dsimp [ptQuarter]; norm_num

private lemma twoPeak_at_threeQuarter : twoPeakExcursion ptThreeQuarter = 1 := by
  rw [twoPeakExcursion_apply]; dsimp [ptThreeQuarter]; norm_num

/-- Zeno sequence $t_n = 1 - 2^{-n}$ in $[0, 1)$. -/
noncomputable def zenoTime (n : ℕ) : ℝ := 1 - (2⁻¹ : ℝ) ^ n

/-- Definitional expansion of `zenoTime`. -/
theorem zenoTime_def (n : ℕ) : zenoTime n = 1 - (2⁻¹ : ℝ) ^ n := by unfold zenoTime; rfl

/-- Characterization of `zenoTime n`. -/
@[simp, grind =]
theorem zenoTime_apply (n : ℕ) : zenoTime n = 1 - (2⁻¹ : ℝ) ^ n := by unfold zenoTime; rfl

/-- Every `zenoTime n` lies strictly below `1`. -/
theorem zenoTime_lt_one (n : ℕ) : zenoTime n < 1 := by
  rw [zenoTime_apply]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]

/-- Every `zenoTime n` lies in `[0, 1]`. -/
theorem zenoTime_mem_Icc (n : ℕ) : zenoTime n ∈ Icc (0 : ℝ) 1 := by
  rw [zenoTime_apply]
  exact ⟨by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n)],
    by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]⟩

/-- `zenoTime : ℕ → ℝ` is strictly increasing. -/
theorem zenoTime_strictMono : StrictMono zenoTime := fun _ _ hmn ↦ by
  simp only [zenoTime_apply]
  linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) hmn]

/-- `zenoTime n → 1` as `n → ∞`. -/
theorem zenoTime_tendsto_one : Tendsto zenoTime atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [show zenoTime = fun n : ℕ ↦ 1 - (2⁻¹ : ℝ) ^ n from funext zenoTime_def]
  simpa only [sub_zero] using tendsto_const_nhds.sub hpow

/-- Order type of Zeno classes `some n` ($t_n$) together with limit class `none` ($t_\infty = 1$).
-/
@[ext]
structure ZenoTimeOrder where
  /-- Underlying `Option ℕ`: `some n` represents $t_n$, and `none` represents $t_\infty$. -/
  toOption : Option ℕ

namespace ZenoTimeOrder

/-- The $n$-th Zeno class $t_n = 1 - 2^{-n}$. -/
def step (n : ℕ) : ZenoTimeOrder := ⟨some n⟩
/-- Definitional expansion of `ZenoTimeOrder.step`. -/
theorem step_def (n : ℕ) : step n = ⟨some n⟩ := by unfold step; rfl
/-- The limit class $t_\infty = 1$. -/
def top : ZenoTimeOrder := ⟨none⟩
/-- Definitional expansion of `ZenoTimeOrder.top`. -/
theorem top_def : top = ⟨none⟩ := by unfold top; rfl

/-- Extraction of `toOption` at `step n`. -/
@[simp, grind =] theorem toOption_step (n : ℕ) : (step n).toOption = some n := by
  rw [step_def]

/-- Extraction of `toOption` at `top`. -/
@[simp, grind =] theorem toOption_top : top.toOption = none := by
  rw [top_def]

/-- Exhaustion of `ZenoTimeOrder` into finite steps `step n` and the limit element `top`. -/
theorem eq_step_or_top (x : ZenoTimeOrder) : (∃ n : ℕ, x = step n) ∨ x = top := by
  rcases x with ⟨_ | n⟩
  · exact Or.inr (top_def.symm)
  · exact Or.inl ⟨n, (step_def n).symm⟩

/-- Injectivity of `ZenoTimeOrder.step`. -/
theorem step_injective : Function.Injective step := fun _ _ h ↦
  Option.some.inj (congrArg ZenoTimeOrder.toOption h)

/-- `step n` is never equal to `top`. -/
theorem step_ne_top (n : ℕ) : step n ≠ top := fun h ↦ by
  have := congrArg ZenoTimeOrder.toOption h; simp [step_def, top_def] at this

/-- Explicit order relation on `ZenoTimeOrder`. -/
def leRel (x y : ZenoTimeOrder) : Prop :=
  match x.toOption, y.toOption with
  | some m, some n => m ≤ n
  | some _, none => True
  | none, some _ => False
  | none, none => True

instance instPartialOrder : PartialOrder ZenoTimeOrder where
  le := leRel
  le_refl x := by
    unfold leRel; cases x.toOption
    · trivial
    · exact Nat.le_refl _
  le_trans x y z hxy hyz := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    unfold leRel at hxy hyz ⊢
    cases x <;> cases y <;> cases z
    · trivial
    · exact hyz
    · trivial
    · exact False.elim hxy
    · trivial
    · exact False.elim hyz
    · trivial
    · exact Nat.le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    unfold leRel at hxy hyx
    cases x <;> cases y
    · rfl
    · exact False.elim hxy
    · exact False.elim hyx
    · exact congrArg (fun k ↦ (⟨some k⟩ : ZenoTimeOrder)) (Nat.le_antisymm hxy hyx)

/-- Definitional characterization of `≤` via `leRel`. -/
theorem le_iff_leRel (x y : ZenoTimeOrder) : x ≤ y ↔ leRel x y := Iff.rfl

/-- Characterization of `step m ≤ step n`. -/
@[simp, grind =] theorem step_le_step_iff {m n : ℕ} : step m ≤ step n ↔ m ≤ n := by
  rw [le_iff_leRel]; simp [leRel, step_def]

/-- Every element is below `top`. -/
@[simp] theorem le_top (x : ZenoTimeOrder) : x ≤ top := by
  rw [le_iff_leRel]; rcases x with ⟨_ | _⟩ <;> simp [leRel, top_def]

/-- `top` is never below `step n`. -/
@[simp] theorem not_top_le_step (n : ℕ) : ¬ top ≤ step n := by
  rw [le_iff_leRel]; simp [leRel, top_def, step_def]

/-- Characterization of `step m < step n`. -/
@[simp, grind =] theorem step_lt_step_iff {m n : ℕ} : step m < step n ↔ m < n := by
  rw [lt_iff_le_not_ge, step_le_step_iff, step_le_step_iff]; omega

/-- Every `step n` is strictly below `top`. -/
@[simp] theorem step_lt_top (n : ℕ) : step n < top :=
  lt_of_le_not_ge (le_top (step n)) (not_top_le_step n)

/-- No element is strictly above `top`. -/
@[simp] theorem not_top_lt (x : ZenoTimeOrder) : ¬ top < x := fun h ↦ not_le_of_gt h (le_top x)

end ZenoTimeOrder

/-- Time coordinate in `[0, 1]` attached to each element of `ZenoTimeOrder`. -/
noncomputable def zenoTimeOf (x : ZenoTimeOrder) : Icc (0 : ℝ) 1 :=
  match x.toOption with
  | some n => ⟨zenoTime n, zenoTime_mem_Icc n⟩
  | none => 1

/-- Evaluation of `zenoTimeOf` at `step n`. -/
@[simp, grind =]
theorem zenoTimeOf_step (n : ℕ) : (zenoTimeOf (ZenoTimeOrder.step n)).1 = zenoTime n := by
  unfold zenoTimeOf ZenoTimeOrder.step; rfl

/-- Evaluation of `zenoTimeOf` at `top`. -/
@[simp, grind =]
theorem zenoTimeOf_top : (zenoTimeOf ZenoTimeOrder.top).1 = 1 := by
  unfold zenoTimeOf ZenoTimeOrder.top; rfl

/-- `zenoTimeOf : ZenoTimeOrder → Set.Icc (0 : ℝ) 1` is strictly increasing. -/
theorem zenoTimeOf_strictMono : StrictMono zenoTimeOf := fun x y hxy ↦ by
  rcases x with ⟨_ | m⟩ <;> rcases y with ⟨_ | n⟩
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (ZenoTimeOrder.not_top_lt (ZenoTimeOrder.step n))
  · change (zenoTimeOf (ZenoTimeOrder.step m)).1 < (zenoTimeOf ZenoTimeOrder.top).1
    rw [zenoTimeOf_step, zenoTimeOf_top]; exact zenoTime_lt_one m
  · change (zenoTimeOf (ZenoTimeOrder.step m)).1 < (zenoTimeOf (ZenoTimeOrder.step n)).1
    rw [zenoTimeOf_step, zenoTimeOf_step]
    exact zenoTime_strictMono (ZenoTimeOrder.step_lt_step_iff.mp hxy)

/-- `ZenoTimeOrder` fails interval-finiteness because `[step 0, top]` is infinite. -/
theorem zenoTimeOrder_not_isIntervalFinite : ¬ IsIntervalFinite ZenoTimeOrder := by
  rw [isIntervalFinite_iff]; intro hfin
  have hIcc := hfin (ZenoTimeOrder.step 0) ZenoTimeOrder.top (ZenoTimeOrder.step_lt_top 0)
  have hmem : ∀ n : ℕ,
      ZenoTimeOrder.step n ∈ Icc (ZenoTimeOrder.step 0) ZenoTimeOrder.top := fun n ↦
    ⟨ZenoTimeOrder.step_le_step_iff.mpr (Nat.zero_le n), ZenoTimeOrder.le_top _⟩
  exact Set.infinite_of_injective_forall_mem ZenoTimeOrder.step_injective hmem hIcc

/-- Discrete `ℕ`-valued ranks fail on `ZenoTimeOrder`. -/
theorem zenoTimeOrder_not_exists_nat_rank : ¬ ∃ r : ZenoTimeOrder → ℕ, StrictMono r := by
  rintro ⟨r, hr⟩
  have hstrict : StrictMono (fun n : ℕ ↦ r (ZenoTimeOrder.step n)) :=
    fun _ _ hmn ↦ hr (ZenoTimeOrder.step_lt_step_iff.mpr hmn)
  have htop : ∀ n : ℕ, n < r ZenoTimeOrder.top := fun n ↦
    lt_of_le_of_lt (hstrict.id_le n) (hr (ZenoTimeOrder.step_lt_top n))
  exact lt_irrefl (r ZenoTimeOrder.top) (htop (r ZenoTimeOrder.top))

/-- No element of `ZenoTimeOrder` is covered by `top`. -/
theorem zenoTimeOrder_not_covBy_top : ∀ x : ZenoTimeOrder, ¬ (x ⋖ ZenoTimeOrder.top) := by
  intro x hcov; rcases x with ⟨_ | n⟩
  · exact lt_irrefl _ hcov.lt
  · exact hcov.2 (ZenoTimeOrder.step_lt_step_iff.mpr (Nat.lt_succ_self n))
      (ZenoTimeOrder.step_lt_top (n + 1))

/-- `ZenoTimeOrder` admits no transitive reduction of `(· < ·)`. -/
theorem zenoTimeOrder_not_exists_isTransitiveReduction :
    ¬ ∃ F : ZenoTimeOrder → ZenoTimeOrder → Prop, IsTransitiveReduction (· < ·) F := by
  rintro ⟨F, hF⟩
  have hcov := (isTransitiveReduction_iff_covBy_and_transGen.mp hF).2
  have htr : Relation.TransGen (· ⋖ · : ZenoTimeOrder → ZenoTimeOrder → Prop)
      (ZenoTimeOrder.step 0) ZenoTimeOrder.top :=
    (iff_of_eq (congrFun (congrFun hcov _) _)).mpr (ZenoTimeOrder.step_lt_top 0)
  obtain ⟨z, _, hzt⟩ := Relation.TransGen.tail'_iff.mp htr
  exact zenoTimeOrder_not_covBy_top z hzt

private lemma twoPeak_eq_left {u : Icc (0 : ℝ) 1} (hu : u.1 ≤ 1 / 4) :
    twoPeakExcursion u = 4 * u.1 := by
  rw [twoPeakExcursion_apply, abs_of_nonpos (by linarith)]
  exact min_eq_left (le_min (by linarith) (by linarith))

private lemma twoPeak_eq_right {u : Icc (0 : ℝ) 1} (hu : 3 / 4 ≤ u.1) :
    twoPeakExcursion u = 4 * (1 - u.1) := by
  rw [twoPeakExcursion_apply, abs_of_nonneg (by linarith)]
  exact (min_eq_right (min_le_of_right_le (by linarith))).trans (min_eq_right (by linarith))

private lemma excursionMin_twoPeak_left {a b : Icc (0 : ℝ) 1} (ha : a ≤ b) (hb : b.1 ≤ 1 / 4) :
    excursionMin twoPeakExcursion a b = twoPeakExcursion a := by
  refine le_antisymm (excursionMin_le_left _ _ _) (le_excursionMin _ fun u hu ↦ ?_)
  rw [uIcc_of_le ha] at hu
  rw [twoPeak_eq_left ((show u.1 ≤ b.1 from hu.2).trans hb),
    twoPeak_eq_left ((show a.1 ≤ b.1 from ha).trans hb)]; linarith [show a.1 ≤ u.1 from hu.1]

private lemma excursionMin_twoPeak_right {a b : Icc (0 : ℝ) 1} (ha : 3 / 4 ≤ a.1) (hb : a ≤ b) :
    excursionMin twoPeakExcursion a b = twoPeakExcursion b := by
  refine le_antisymm (excursionMin_le_right _ _ _) (le_excursionMin _ fun u hu ↦ ?_)
  rw [uIcc_of_le hb] at hu
  rw [twoPeak_eq_right (ha.trans (show a.1 ≤ u.1 from hu.1)),
    twoPeak_eq_right (ha.trans (show a.1 ≤ b.1 from hb))]; linarith [show u.1 ≤ b.1 from hu.2]

private lemma twoPeak_proj_ne_of_height {s t : Icc (0 : ℝ) 1}
    (h : twoPeakExcursion s ≠ twoPeakExcursion t) :
    excursionProj twoPeakExcursion s ≠ excursionProj twoPeakExcursion t := fun hp ↦ by
  have hd := congrArg (treeHeight twoPeakExcursion) hp
  rw [treeHeight_excursionProj, treeHeight_excursionProj] at hd; exact h hd

/-- On `twoPeakExcursion`, two disjoint Zeno sequences strictly increase along `TreePrefix` to
distinct limit classes `twoPeakA ≠ twoPeakB` that receive identical height `1`. -/
theorem twoPeak_zeno_distinct_limits :
    ∃ zL zR : ℕ → ExcursionTree twoPeakExcursion,
      StrictMono zL ∧ StrictMono zR ∧
      (∀ n, zL n < twoPeakA) ∧ (∀ n, zR n < twoPeakB) ∧
      Tendsto zL atTop (𝓝 twoPeakA) ∧ Tendsto zR atTop (𝓝 twoPeakB) ∧
      twoPeakA ≠ twoPeakB ∧
      treeHeight twoPeakExcursion twoPeakA = 1 ∧
      treeHeight twoPeakExcursion twoPeakB = 1 := by
  let sL : ℕ → Icc (0 : ℝ) 1 := fun n ↦
    ⟨zenoTime n / 4, by linarith [(zenoTime_mem_Icc n).1], by linarith [(zenoTime_mem_Icc n).2]⟩
  let sR : ℕ → Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 - zenoTime n / 4, by linarith [(zenoTime_mem_Icc n).2],
      by linarith [(zenoTime_mem_Icc n).1]⟩
  have hsL : ∀ n, twoPeakExcursion (sL n) = zenoTime n := fun n ↦ by
    rw [twoPeak_eq_left (show (sL n).1 ≤ 1 / 4 by
      change zenoTime n / 4 ≤ _; linarith [(zenoTime_mem_Icc n).2])]
    change 4 * (zenoTime n / 4) = zenoTime n; ring
  have hsR : ∀ n, twoPeakExcursion (sR n) = zenoTime n := fun n ↦ by
    rw [twoPeak_eq_right (show 3 / 4 ≤ (sR n).1 by
      change _ ≤ 1 - zenoTime n / 4; linarith [(zenoTime_mem_Icc n).2])]
    change 4 * (1 - (1 - zenoTime n / 4)) = zenoTime n; ring
  have hlimL : Tendsto sL atTop (𝓝 ptQuarter) := by
    rw [tendsto_subtype_rng]; simpa [sL, ptQuarter] using zenoTime_tendsto_one.div_const 4
  have hlimR : Tendsto sR atTop (𝓝 ptThreeQuarter) := by
    rw [tendsto_subtype_rng]
    simpa only [sR, ptThreeQuarter, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (zenoTime_tendsto_one.div_const 4)
  refine ⟨fun n ↦ excursionProj twoPeakExcursion (sL n),
    fun n ↦ excursionProj twoPeakExcursion (sR n), ?_, ?_, ?_, ?_, ?_, ?_,
    twoPeak_AVB_distinct.2.2, ?_, ?_⟩
  · intro m n hmn; rw [excursionTree_lt_iff, treePrefix_excursionProj_iff]
    refine ⟨twoPeak_proj_ne_of_height (by rw [hsL, hsL]; exact (zenoTime_strictMono hmn).ne),
      excursionMin_twoPeak_left (Subtype.coe_le_coe.mp (show zenoTime m / 4 ≤ zenoTime n / 4 by
        linarith [zenoTime_strictMono.monotone hmn.le]))
        (show zenoTime n / 4 ≤ 1 / 4 by linarith [(zenoTime_mem_Icc n).2])⟩
  · intro m n hmn; rw [excursionTree_lt_iff, treePrefix_excursionProj_iff]
    refine ⟨twoPeak_proj_ne_of_height (by rw [hsR, hsR]; exact (zenoTime_strictMono hmn).ne),
      (excursionMin_comm _ _ _).trans <| excursionMin_twoPeak_right
        (show 3 / 4 ≤ 1 - zenoTime n / 4 by linarith [(zenoTime_mem_Icc n).2])
        (Subtype.coe_le_coe.mp (show 1 - zenoTime n / 4 ≤ 1 - zenoTime m / 4 by
          linarith [zenoTime_strictMono.monotone hmn.le]))⟩
  · intro n; rw [excursionTree_lt_iff, twoPeakA_def, treePrefix_excursionProj_iff]
    refine ⟨twoPeak_proj_ne_of_height (by
        rw [hsL]; exact fun h ↦ (zenoTime_lt_one n).ne (h.trans twoPeak_at_quarter)),
      excursionMin_twoPeak_left (Subtype.coe_le_coe.mp (show zenoTime n / 4 ≤ 1 / 4 by
        linarith [(zenoTime_mem_Icc n).2])) (by norm_num [ptQuarter])⟩
  · intro n; rw [excursionTree_lt_iff, twoPeakB_def, treePrefix_excursionProj_iff]
    refine ⟨twoPeak_proj_ne_of_height (by
        rw [hsR]; exact fun h ↦ (zenoTime_lt_one n).ne (h.trans twoPeak_at_threeQuarter)),
      (excursionMin_comm _ _ _).trans <| excursionMin_twoPeak_right (by norm_num [ptThreeQuarter])
        (Subtype.coe_le_coe.mp (show 3 / 4 ≤ 1 - zenoTime n / 4 by
          linarith [(zenoTime_mem_Icc n).2]))⟩
  · rw [twoPeakA_def]
    exact (continuous_excursionProj twoPeakExcursion).continuousAt.tendsto.comp hlimL
  · rw [twoPeakB_def]
    exact (continuous_excursionProj twoPeakExcursion).continuousAt.tendsto.comp hlimR
  · rw [twoPeakA_def, treeHeight_excursionProj]; exact twoPeak_at_quarter
  · rw [twoPeakB_def, treeHeight_excursionProj]; exact twoPeak_at_threeQuarter

/-- Peak coordinates $r_n = 1/2 - 2^{-(n+2)}$ for the Zeno comb excursion. -/
noncomputable def zenoCombPeak (n : ℕ) : ℝ := 1 / 2 - (2⁻¹ : ℝ) ^ n / 4

/-- Definitional expansion of `zenoCombPeak`. -/
theorem zenoCombPeak_def (n : ℕ) : zenoCombPeak n = 1 / 2 - (2⁻¹ : ℝ) ^ n / 4 := by
  unfold zenoCombPeak; rfl

/-- Dyadic notch subtracted on $(r_n, r_{n+1})$ to separate `[r_n]` from `[r_{n+1}]`. -/
noncomputable def zenoCombNotch (n : ℕ) (t : ℝ) : ℝ :=
  max 0 ((2⁻¹ : ℝ) ^ n / 16 - |t - (zenoCombPeak n + zenoCombPeak (n + 1)) / 2|)

/-- Definitional expansion of `zenoCombNotch`. -/
theorem zenoCombNotch_def (n : ℕ) (t : ℝ) :
    zenoCombNotch n t =
      max 0 ((2⁻¹ : ℝ) ^ n / 16 - |t - (zenoCombPeak n + zenoCombPeak (n + 1)) / 2|) := by
  unfold zenoCombNotch; rfl

private lemma zenoComb_geom (n : ℕ) :
    (zenoCombPeak n + zenoCombPeak (n + 1)) / 2 = zenoCombPeak n + (2⁻¹ : ℝ) ^ n / 16 ∧
      zenoCombPeak (n + 1) =
        (zenoCombPeak n + zenoCombPeak (n + 1)) / 2 + (2⁻¹ : ℝ) ^ n / 16 := by
  rw [zenoCombPeak_def, zenoCombPeak_def, pow_succ]; exact ⟨by ring, by ring⟩

private lemma zenoCombNotch_bound (n : ℕ) (t : ℝ) :
    ‖zenoCombNotch n t‖ ≤ (2⁻¹ : ℝ) ^ n / 16 := by
  rw [zenoCombNotch_def, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le (by positivity) (sub_le_self _ (abs_nonneg _))

private lemma summable_zenoCombWidth : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n / 16) := by
  have h : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n / 16) = fun n ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; norm_num; ring
  rw [h]; exact summable_geometric_two.mul_left (1 / 16 : ℝ)

private lemma zenoCombNotch_eq_zero_of_outside {n : ℕ} {t : ℝ}
    (ht : t ≤ zenoCombPeak n ∨ zenoCombPeak (n + 1) ≤ t) : zenoCombNotch n t = 0 := by
  obtain ⟨hm1, hm2⟩ := zenoComb_geom n
  have hw : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n / 16 := by positivity
  rw [zenoCombNotch_def, max_eq_left_iff]
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private lemma zenoCombPeak_mono {m n : ℕ} (hmn : m ≤ n) : zenoCombPeak m ≤ zenoCombPeak n := by
  rw [zenoCombPeak_def, zenoCombPeak_def]
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hmn]

private lemma zenoCombPeak_bounds (n : ℕ) : 1 / 4 ≤ zenoCombPeak n ∧ zenoCombPeak n ≤ 1 / 2 := by
  rw [zenoCombPeak_def]
  exact ⟨by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n)],
    by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]⟩

/-- Membership of `zenoCombPeak n` in `[0, 1]`. -/
theorem zenoCombPeak_mem_Icc (n : ℕ) : zenoCombPeak n ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [(zenoCombPeak_bounds n).1], by linarith [(zenoCombPeak_bounds n).2]⟩

private lemma zenoSawBase_eq_one {x : ℝ} (hx1 : 1 / 4 ≤ x) (hx2 : x ≤ 1 / 2) :
    min (4 * x) (min (1 : ℝ) (2 * (1 - x))) = 1 :=
  (min_eq_right (min_le_of_left_le (by linarith))).trans (min_eq_left (by linarith))

/-- Zeno comb excursion on `[0, 1]` whose plateau on `[1/4, 1/2]` carries infinitely many dyadic
notches accumulating at `1/2`, producing infinitely many distinct classes converging to `[1/2]`
with identical `treeHeight` equal to `1`. -/
noncomputable def zenoSawExcursion : ExcursionFn where
  toFun t := min (4 * t.1) (min 1 (2 * (1 - t.1))) - ∑' n : ℕ, zenoCombNotch n t.1
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).min (continuous_const.min
      (continuous_const.mul (continuous_const.sub continuous_subtype_val)))).sub
      (continuous_tsum (fun n ↦ by
        simp only [zenoCombNotch_def]
        exact continuous_const.max (continuous_const.sub
          (continuous_abs.comp (continuous_subtype_val.sub continuous_const))))
        summable_zenoCombWidth (fun n t ↦ zenoCombNotch_bound n t.1))
  nonneg t := by
    have hbase : 0 ≤ min (4 * t.1) (min (1 : ℝ) (2 * (1 - t.1))) :=
      le_min (mul_nonneg (by norm_num) t.2.1)
        (le_min zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.mpr t.2.2)))
    by_cases hmid : t.1 ≤ 1 / 4 ∨ 1 / 2 ≤ t.1
    · have hzero : ∀ n, zenoCombNotch n t.1 = 0 := fun n ↦ zenoCombNotch_eq_zero_of_outside <|
        hmid.elim (fun h ↦ Or.inl (h.trans (zenoCombPeak_bounds n).1))
          (fun h ↦ Or.inr ((zenoCombPeak_bounds (n + 1)).2.trans h))
      simp only [hzero, tsum_zero, sub_zero]; exact hbase
    · rw [not_or, not_le, not_le] at hmid
      have hbase1 := zenoSawBase_eq_one hmid.1.le hmid.2.le
      have hsum_le := (Summable.of_norm_bounded summable_zenoCombWidth
        (fun n ↦ zenoCombNotch_bound n t.1)).tsum_le_tsum
          (fun n ↦ le_trans (le_abs_self _) (zenoCombNotch_bound n t.1)) summable_zenoCombWidth
      have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ) ^ n / 16 = 1 / 8 := by
        rw [show (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n / 16) = fun n ↦ (1 / 16 : ℝ) * (2⁻¹ : ℝ) ^ n by
          ext n; ring, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
  map_zero := by
    have h0 : ∀ n, zenoCombNotch n 0 = 0 := fun n ↦
      zenoCombNotch_eq_zero_of_outside (Or.inl (zenoCombPeak_mem_Icc n).1)
    change min (4 * (0 : ℝ)) (min 1 (2 * (1 - 0))) - ∑' n : ℕ, zenoCombNotch n 0 = 0; simp [h0]
  map_one := by
    have h1 : ∀ n, zenoCombNotch n 1 = 0 := fun n ↦
      zenoCombNotch_eq_zero_of_outside (Or.inr (zenoCombPeak_mem_Icc (n + 1)).2)
    change min (4 * (1 : ℝ)) (min 1 (2 * (1 - 1))) - ∑' n : ℕ, zenoCombNotch n 1 = 0; simp [h1]

/-- Evaluation of `zenoSawExcursion`. -/
@[simp, grind =]
theorem zenoSawExcursion_apply (t : Icc (0 : ℝ) 1) :
    zenoSawExcursion t =
      min (4 * t.1) (min 1 (2 * (1 - t.1))) - ∑' n : ℕ, zenoCombNotch n t.1 := by
  unfold zenoSawExcursion; rfl

/-- Sequence of peak coordinates $r_n = 1/2 - 2^{-(n+2)}$ in `[0, 1]`. -/
noncomputable def zenoSawPoint (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨zenoCombPeak n, zenoCombPeak_mem_Icc n⟩

/-- Definitional expansion of `zenoSawPoint`. -/
theorem zenoSawPoint_def (n : ℕ) :
    zenoSawPoint n = ⟨zenoCombPeak n, zenoCombPeak_mem_Icc n⟩ := by unfold zenoSawPoint; rfl

private lemma zenoSawPoint_mono {m n : ℕ} (hmn : m ≤ n) : zenoSawPoint m ≤ zenoSawPoint n :=
  Subtype.coe_le_coe.mp (zenoCombPeak_mono hmn)

private lemma zenoSawExcursion_peak (k : ℕ) : zenoSawExcursion (zenoSawPoint k) = 1 := by
  rw [zenoSawExcursion_apply]
  have hzero : ∀ n, zenoCombNotch n (zenoSawPoint k).1 = 0 := fun n ↦
    zenoCombNotch_eq_zero_of_outside <| (le_or_gt k n).elim
      (fun h ↦ Or.inl (zenoCombPeak_mono h)) (fun h ↦ Or.inr (zenoCombPeak_mono h))
  simp only [hzero, tsum_zero, sub_zero]
  exact zenoSawBase_eq_one (zenoCombPeak_bounds k).1 (zenoCombPeak_bounds k).2

private lemma zenoSawExcursion_half : zenoSawExcursion ptHalf = 1 := by
  rw [zenoSawExcursion_apply]
  have hzero : ∀ n, zenoCombNotch n ptHalf.1 = 0 := fun n ↦
    zenoCombNotch_eq_zero_of_outside (Or.inr (zenoCombPeak_bounds (n + 1)).2)
  simp only [hzero, tsum_zero, sub_zero]; dsimp [ptHalf]; norm_num

private lemma zenoSawExcursion_mid_lt_one (k : ℕ) :
    ∃ m : Icc (0 : ℝ) 1,
      zenoSawPoint k < m ∧ m < zenoSawPoint (k + 1) ∧ zenoSawExcursion m < 1 := by
  obtain ⟨hm1, hm2⟩ := zenoComb_geom k
  have hw : (0 : ℝ) < (2⁻¹ : ℝ) ^ k / 16 := by positivity
  let mid : ℝ := (zenoCombPeak k + zenoCombPeak (k + 1)) / 2
  have hm_ge : 1 / 4 ≤ mid := by have := (zenoCombPeak_bounds k).1; dsimp [mid]; linarith
  have hm_le : mid ≤ 1 / 2 := by have := (zenoCombPeak_bounds (k + 1)).2; dsimp [mid]; linarith
  let m : Icc (0 : ℝ) 1 := ⟨mid, by linarith, by linarith⟩
  refine ⟨m, show zenoCombPeak k < mid by dsimp [mid]; linarith,
    show mid < zenoCombPeak (k + 1) by dsimp [mid]; linarith, ?_⟩
  rw [zenoSawExcursion_apply, zenoSawBase_eq_one hm_ge hm_le]
  have hsum : ∑' n : ℕ, zenoCombNotch n m.1 = zenoCombNotch k m.1 := by
    refine tsum_eq_single k fun n hn ↦ zenoCombNotch_eq_zero_of_outside ?_
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Or.inr ((zenoCombPeak_mono hlt).trans
        (show zenoCombPeak k ≤ mid by dsimp [mid]; linarith))
    · exact Or.inl ((show mid ≤ zenoCombPeak (k + 1) by dsimp [mid]; linarith).trans
        (zenoCombPeak_mono hgt))
  have hnotch_k : zenoCombNotch k m.1 = (2⁻¹ : ℝ) ^ k / 16 := by
    rw [zenoCombNotch_def, show m.1 - (zenoCombPeak k + zenoCombPeak (k + 1)) / 2 = 0 from
      sub_self _, abs_zero, sub_zero, max_eq_right hw.le]
  rw [hsum, hnotch_k]; linarith

private lemma zenoSawProj_ne_of_between {k : ℕ} {a b : Icc (0 : ℝ) 1}
    (ha : zenoSawExcursion a = 1) (hb : zenoSawExcursion b = 1)
    (h1 : a ≤ zenoSawPoint k) (h2 : zenoSawPoint (k + 1) ≤ b) :
    excursionProj zenoSawExcursion a ≠ excursionProj zenoSawExcursion b := by
  obtain ⟨w, hkw, hwk, hgw⟩ := zenoSawExcursion_mid_lt_one k
  have hw_mem : w ∈ uIcc a b := by
    rw [uIcc_of_le (h1.trans ((zenoSawPoint_mono (Nat.le_succ k)).trans h2))]
    exact ⟨h1.trans hkw.le, hwk.le.trans h2⟩
  have hmin_lt := lt_of_le_of_lt (excursionMin_le_of_mem_uIcc _ hw_mem) hgw
  rw [ne_eq, excursionProj_eq_iff, excursionDist_def, ha, hb]; linarith

/-- Infinitely many distinct classes `[zenoSawPoint n]` in `ExcursionTree zenoSawExcursion` all
converge to `[1/2]` and all receive the identical height `1` under `treeHeight`. -/
theorem zenoSaw_distinct_equal_height_tendsto :
    (∀ m n : ℕ, m ≠ n →
      excursionProj zenoSawExcursion (zenoSawPoint m) ≠
        excursionProj zenoSawExcursion (zenoSawPoint n)) ∧
    (∀ n : ℕ,
      excursionProj zenoSawExcursion (zenoSawPoint n) ≠
        excursionProj zenoSawExcursion ⟨1 / 2, by norm_num, by norm_num⟩) ∧
    (∀ n : ℕ,
      treeHeight zenoSawExcursion (excursionProj zenoSawExcursion (zenoSawPoint n)) = 1) ∧
    treeHeight zenoSawExcursion
      (excursionProj zenoSawExcursion ⟨1 / 2, by norm_num, by norm_num⟩) = 1 ∧
    Tendsto (fun n ↦ excursionProj zenoSawExcursion (zenoSawPoint n)) atTop
      (𝓝 (excursionProj zenoSawExcursion ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  have hlt : ∀ m n : ℕ, m < n → excursionProj zenoSawExcursion (zenoSawPoint m) ≠
      excursionProj zenoSawExcursion (zenoSawPoint n) := fun m n hmn ↦
    zenoSawProj_ne_of_between (zenoSawExcursion_peak m) (zenoSawExcursion_peak n)
      le_rfl (zenoSawPoint_mono hmn)
  refine ⟨fun m n hne ↦ (lt_or_gt_of_ne hne).elim (hlt m n) (fun h ↦ (hlt n m h).symm),
    fun n ↦ zenoSawProj_ne_of_between (zenoSawExcursion_peak n) zenoSawExcursion_half le_rfl
      (Subtype.coe_le_coe.mp (zenoCombPeak_bounds (n + 1)).2),
    fun n ↦ (treeHeight_excursionProj zenoSawExcursion (zenoSawPoint n)).trans
      (zenoSawExcursion_peak n),
    (treeHeight_excursionProj zenoSawExcursion ptHalf).trans zenoSawExcursion_half, ?_⟩
  have hlim : Tendsto zenoSawPoint atTop (𝓝 ptHalf) := by
    rw [tendsto_subtype_rng]
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n / 4) atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
          Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0)).div_const 4
    simpa only [zenoSawPoint_def, zenoCombPeak_def, ptHalf, sub_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hpow
  exact (continuous_excursionProj zenoSawExcursion).continuousAt.tendsto.comp hlim

end ZenoAccumulation

end Papers.arxiv_2606_26582
