module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11539.Asymptotics
public import Papers.arxiv_2605_11539.LowDegreeInterval
public import Papers.arxiv_2605_11539.StabilityBootstrap

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic

/-!
# Main Convergence, Tightness, and Fixed-Point Synthesis

This module synthesizes the headline theorems of Section 1 of Angel, Ray, and Spinka
(`arXiv:2605.11539v1`) across all degrees under standard Lean axioms, combining the $d = 2$
tightness and continuum fixed-point analysis (`CdfFixedPoints`, `Tightness`), the $3 \le d \le 15$
computer-assisted derivative contraction (`DerivativeBounds`, `ConjugationContraction`,
`LowDegreeInterval`), and the $d \ge 15$ almost-sure stabilization, reflection symmetry, endogeny,
stability, and large-$d$ asymptotics (`DefectSets`, `LargeDegree`, `LargeDegreeSymmetry`,
`Stability`, `StabilityBootstrap`, `AsymptoticsDefect`, `Asymptotics`).

## Main declarations

* `Papers.arxiv_2605_11539.thm_distributional_convergence`: Theorem 1.2
  (`thm:distributional-convergence`) — weak convergence of the law of $V_n$ in
  `ProbabilityMeasure ℝ` for every $d \ge 3$.
* `Papers.arxiv_2605_11539.prop_double_exp_tails`: Proposition 3.1 (`prop:double-exp-tails`) —
  upper and lower tail propagation inequalities and double-exponential tail decay under tightness.
* `Papers.arxiv_2605_11539.isTightMeasureSet_gameValue`,
  `Papers.arxiv_2605_11539.thm_tightness`: Theorem 1.1 (`thm:tightness`) — tightness of
  $\{V_n\}_{n \ge 1}$ and double-exponential tail decay $\sup_n \Pr(|V_n| \ge 2k) \le e^{-c d^k}$
  for every $d \ge 2$.
* `Papers.arxiv_2605_11539.thm_almost_sure_convergence`: Theorem 1.3
  (`thm:almost-sure-convergence`) — almost-sure convergence of $V_n$ for every $d \ge 15$.
* `Papers.arxiv_2605_11539.thm_fixed_points`,
  `Papers.arxiv_2605_11539.thm_fixed_points_existential`: Theorem 1.4 (`thm:fixed-points`) —
  unified classification, limiting-law identification, and stability of fixed points across
  $d = 2$, $d \ge 3$, and $d \ge 15$.
* `Papers.arxiv_2605_11539.counterexample_thm_fixed_points_i_non_even`,
  `Papers.arxiv_2605_11539.not_thm_fixed_points_i_without_even`,
  `Papers.arxiv_2605_11539.not_lem_conjugation_condition`: explicit counterexamples and negated
  universal statements for the two source-manuscript discrepancies.
* `Papers.arxiv_2605_11539.fig_tree_eg_values`: exact verification of the 2-round binary-tree
  configuration in Figure 1 (`fig:tree_eg`, `binary_tree_subgame.pdf`).
* `Papers.arxiv_2605_11539.witness_invariant_endogenous_rtp`,
  `Papers.arxiv_2605_11539.witness_thm_stability2`,
  `Papers.arxiv_2605_11539.witness_thm_stability`,
  `Papers.arxiv_2605_11539.witness_thm_fixed_points_two`: unconditional non-degenerate
  joint-hypothesis witness theorems.

## Source correspondence

* Section 1 (`fig:tree_eg`, `thm:tightness`, `thm:distributional-convergence`,
  `thm:almost-sure-convergence`, `thm:fixed-points`, `thm:asymptotics`, Background Corollary;
  `minmax_tree.tex`, lines 54–226) and Section 3 (`prop:double-exp-tails`, lines 399–403).
-/

public section

namespace Papers.arxiv_2605_11539

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- **Theorem 1.2 (`thm:distributional-convergence`)**: for every degree $d \ge 3$, the law of the
$n$-round root game value $V_n$ converges weakly in `ProbabilityMeasure ℝ` as $n \to \infty$. -/
theorem thm_distributional_convergence {d : ℕ} (hd : 3 ≤ d) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦
        @Measure.toProbabilityMeasure ℝ _
          (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
          ((Measure.isProbabilityMeasure_map_iff
            ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
              (measurable_gameValue n)).aemeasurable).mpr inferInstance))
        atTop (𝓝 μ) := by
  by_cases h15 : d ≤ 15
  · exact tendsto_gameLaw_of_three_le_of_le_fifteen hd h15
  · have hd15 : 15 ≤ d := by omega
    refine ⟨probMeasureRealOfIntCdf (limitGameCdf d) (isEvenIntCdf_limitGameCdf hd15).isIntCdf, ?_⟩
    have hweak : Tendsto
        (fun n ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
          (isEvenIntCdf_limitGameCdf hd15).isIntCdf)) :=
      (tendsto_probMeasureRealOfIntCdf_iff (fun n ↦ isIntCdf_gameCdf d n)
        (isEvenIntCdf_limitGameCdf hd15).isIntCdf).mpr (tendsto_gameCdf_limitGameCdf hd15)
    simpa only [show (fun n : ℕ ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) =
        fun n ↦ @Measure.toProbabilityMeasure ℝ _
          (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
          ((Measure.isProbabilityMeasure_map_iff
            ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
              (measurable_gameValue n)).aemeasurable).mpr inferInstance) from
        funext fun n ↦ probMeasureRealOfIntCdf_gameCdf_eq d n] using hweak

private lemma exists_pointwise_limit_gameCdf_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ (F_lim : ℤ → ℝ), IsIntCdf F_lim ∧
      ∀ k : ℤ, Tendsto (fun n : ℕ ↦ gameCdf d n k) atTop (𝓝 (F_lim k)) := by
  by_cases h15 : d ≤ 15
  · obtain ⟨F_lim, hF_lim, _, hweak⟩ :=
      tendsto_gameCdf_and_law_of_three_le_of_le_fifteen hd h15
    exact ⟨F_lim, hF_lim.isIntCdf,
      (tendsto_probMeasureRealOfIntCdf_iff (fun n ↦ isIntCdf_gameCdf d n)
        hF_lim.isIntCdf).mp hweak⟩
  · have hd15 : 15 ≤ d := by omega
    exact ⟨limitGameCdf d, (isEvenIntCdf_limitGameCdf hd15).isIntCdf,
      tendsto_gameCdf_limitGameCdf hd15⟩

private lemma isTightMeasureSet_gameValue_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) := by
  obtain ⟨F_lim, hF_lim, hpt⟩ := exists_pointwise_limit_gameCdf_of_three_le hd
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hε4 : 0 < ε.toReal / 4 := by linarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    hF_lim.tendsto_atTop.eventually (lt_mem_nhds (by linarith : 1 - ε.toReal / 4 < 1))
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp <|
    hF_lim.tendsto_atBot.eventually (gt_mem_nhds hε4)
  let M₀ : ℕ := max (Int.toNat M₁) (Int.toNat (-M₂) + 1)
  have hF_hi : 1 - ε.toReal / 4 < F_lim (M₀ : ℤ) := hM₁ (M₀ : ℤ) (by dsimp [M₀]; omega)
  have hF_lo : F_lim (-(M₀ : ℤ) - 1) < ε.toReal / 4 := hM₂ (-(M₀ : ℤ) - 1) (by dsimp [M₀]; omega)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    (hpt (M₀ : ℤ)).eventually (lt_mem_nhds (by linarith : 1 - ε.toReal / 2 < F_lim (M₀ : ℤ)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <|
    (hpt (-(M₀ : ℤ) - 1)).eventually
      (gt_mem_nhds (by linarith : F_lim (-(M₀ : ℤ) - 1) < ε.toReal / 2))
  let N : ℕ := max N₁ N₂
  have hfin_bound : ∀ n : ℕ, ∃ R : ℕ,
      1 - ε.toReal / 2 < gameCdf d n (R : ℤ) ∧
      gameCdf d n (-(R : ℤ) - 1) < ε.toReal / 2 := fun n ↦ by
    obtain ⟨A, hA⟩ := eventually_atTop.mp <|
      (isIntCdf_gameCdf d n).tendsto_atTop.eventually
        (lt_mem_nhds (by linarith : 1 - ε.toReal / 2 < 1))
    obtain ⟨B, hB⟩ := eventually_atBot.mp <|
      (isIntCdf_gameCdf d n).tendsto_atBot.eventually (gt_mem_nhds (by linarith : 0 < ε.toReal / 2))
    let R : ℕ := max (Int.toNat A) (Int.toNat (-B) + 1)
    exact ⟨R, hA (R : ℤ) (by dsimp [R]; omega), hB (-(R : ℤ) - 1) (by dsimp [R]; omega)⟩
  choose Rfun hRfun using hfin_bound
  let M : ℕ := max M₀ ((Finset.range N).sup Rfun)
  let K : Set ℝ := Icc (-(M : ℝ)) (M : ℝ)
  refine ⟨K, isCompact_Icc, ?_⟩
  rintro ν ⟨n, rfl⟩
  let f : CookieSpace d → ℝ := fun ω ↦ (gameValue n ω : ℝ)
  have hf : Measurable f :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_gameValue n)
  rw [Measure.map_apply hf isClosed_Icc.measurableSet.compl]
  have hsub : f ⁻¹' Kᶜ ⊆
      {ω : CookieSpace d | gameValue n ω ≤ -(M : ℤ) - 1} ∪
        {ω : CookieSpace d | (M : ℤ) < gameValue n ω} := by
    intro ω hω
    simp only [K, mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hω
    rcases hω with hlt | hgt
    · left
      have hlt_int : gameValue n ω < -(M : ℤ) := by
        dsimp only [f] at hlt; exact_mod_cast hlt
      change gameValue n ω ≤ -(M : ℤ) - 1; omega
    · right
      have hgt_int : (M : ℤ) < gameValue n ω := by
        dsimp only [f] at hgt; exact_mod_cast hgt
      exact hgt_int
  have hhi_n : 1 - ε.toReal / 2 ≤ gameCdf d n (M : ℤ) := by
    by_cases hn : N ≤ n
    · exact (hN₁ n (le_trans (le_max_left _ _) hn)).le.trans
        ((isIntCdf_gameCdf d n).monotone (by exact_mod_cast le_max_left M₀ _))
    · have hlt : n < N := not_le.mp hn
      have hRle : Rfun n ≤ M :=
        (Finset.le_sup (f := Rfun) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      exact (hRfun n).1.le.trans ((isIntCdf_gameCdf d n).monotone (by exact_mod_cast hRle))
  have hlo_n : gameCdf d n (-(M : ℤ) - 1) ≤ ε.toReal / 2 := by
    by_cases hn : N ≤ n
    · exact ((isIntCdf_gameCdf d n).monotone (by
        have : M₀ ≤ M := le_max_left _ _; omega)).trans
        (hN₂ n (le_trans (le_max_right _ _) hn)).le
    · have hlt : n < N := not_le.mp hn
      have hRle : Rfun n ≤ M :=
        (Finset.le_sup (f := Rfun) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      exact ((isIntCdf_gameCdf d n).monotone (by omega)).trans (hRfun n).2.le
  have hupper : (cookieMeasure d).real {ω : CookieSpace d | (M : ℤ) < gameValue n ω} =
      1 - gameCdf d n (M : ℤ) := by
    have hcompl : {ω : CookieSpace d | (M : ℤ) < gameValue n ω} =
        {ω : CookieSpace d | gameValue n ω ≤ (M : ℤ)}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    have hm : MeasurableSet {ω : CookieSpace d | gameValue n ω ≤ (M : ℤ)} :=
      measurable_gameValue n (MeasurableSet.of_discrete (s := Iic (M : ℤ)))
    rw [hcompl, probReal_compl_eq_one_sub hm, gameCdf_apply]
  have hreal_le : (cookieMeasure d).real (f ⁻¹' Kᶜ) ≤ ε.toReal := by
    calc (cookieMeasure d).real (f ⁻¹' Kᶜ)
      _ ≤ (cookieMeasure d).real
            ({ω : CookieSpace d | gameValue n ω ≤ -(M : ℤ) - 1} ∪
              {ω : CookieSpace d | (M : ℤ) < gameValue n ω}) := measureReal_mono hsub
      _ ≤ (cookieMeasure d).real {ω : CookieSpace d | gameValue n ω ≤ -(M : ℤ) - 1} +
            (cookieMeasure d).real {ω : CookieSpace d | (M : ℤ) < gameValue n ω} :=
          measureReal_union_le _ _
      _ = gameCdf d n (-(M : ℤ) - 1) + (1 - gameCdf d n (M : ℤ)) := by
          rw [gameCdf_apply, hupper]
      _ ≤ ε.toReal / 2 + ε.toReal / 2 := by linarith
      _ = ε.toReal := add_halves _
  calc (cookieMeasure d) (f ⁻¹' Kᶜ)
    _ = ENNReal.ofReal ((cookieMeasure d).real (f ⁻¹' Kᶜ)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal_le
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Tightness of $\{V_n\}_{n \ge 0}$ for every degree $d \ge 2$. -/
theorem isTightMeasureSet_gameValue {d : ℕ} (hd : 2 ≤ d) :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) := by
  by_cases h2 : d = 2
  · subst h2; exact isTightMeasureSet_gameValue_two
  · exact isTightMeasureSet_gameValue_of_three_le (by omega)

/-- **Theorem 1.1 (`thm:tightness`)**: for every $d \ge 2$, the sequence $\{V_n\}_{n \ge 1}$ is
tight and enjoys uniform double-exponential tail decay
$\sup_n \Pr(|V_n| \ge 2k) \le e^{-c d^k}$ for some $c > 0$ and all sufficiently large $k$. -/
theorem thm_tightness {d : ℕ} (hd : 2 ≤ d) :
    IsTightMeasureSet
      (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
        (cookieMeasure d).map (fun ω ↦ (gameValue n.1 ω : ℝ))) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (⨆ n : ℕ, (cookieMeasure d).real {ω | (2 * k : ℤ) ≤ |gameValue n ω|}) ≤
        Real.exp (-c * (d : ℝ) ^ k) :=
  ⟨(isTightMeasureSet_gameValue_iff_one_le d).mp (isTightMeasureSet_gameValue hd),
    exists_double_exp_tail_of_isTightMeasureSet hd (isTightMeasureSet_gameValue hd)⟩

/-- **Theorem 1.3 (`thm:almost-sure-convergence`)**: for every $d \ge 15$, the $n$-round root
game value $V_n$ converges almost surely as $n \to \infty$ (to `limitGameValue`). -/
theorem thm_almost_sure_convergence {d : ℕ} (hd : 15 ≤ d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      Tendsto (fun n : ℕ ↦ gameValue n ω) atTop (𝓝 (limitGameValue ω)) :=
  tendsto_gameValue_limitGameValue_ae hd

/-- **Theorem 1.4 (`thm:fixed-points`)**: unified classification of fixed points of $\Psi$:
(i) for $d = 2$, a continuous one-parameter family `(evenFixedPointCdfTwo α)` on `(0, 1)` of
unique even integer CDF fixed points of $\Psi$ with $F(0) = \alpha$ and $\Phi' F = S F$
(equivalently $\Phi F = S^{-1} F$);
(ii) for $d \ge 3$, no integer CDF satisfies $\Psi F = F$ and $\Phi' F = S F$;
(iii) for $d \ge 15$, `limitGameCdf d` is an even fixed point of $\Psi$ satisfying
$\Phi' F_\infty = R F_\infty$, and for all sufficiently large $d$ it is sup-norm stable
(and hence isolated). -/
theorem thm_fixed_points :
    ((∀ i : ℤ, ContinuousOn (fun α : ℝ ↦ evenFixedPointCdfTwo α i) (Ioo 0 1)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
        ∃! F : ℤ → ℝ, IsEvenIntCdf F ∧ F 0 = α ∧ psiOp 2 F = F ∧
          phiPrimeOp 2 F = shiftOp F ∧ phiOp 2 F = invShiftOp F) ∧
    (∀ d : ℕ, 3 ≤ d →
      ¬ ∃ F : ℤ → ℝ, IsIntCdf F ∧ psiOp d F = F ∧ phiPrimeOp d F = shiftOp F) ∧
    ((∀ d : ℕ, 15 ≤ d →
        IsEvenIntCdf (limitGameCdf d) ∧ psiOp d (limitGameCdf d) = limitGameCdf d ∧
        phiPrimeOp d (limitGameCdf d) = reflectOp (limitGameCdf d)) ∧
      ∃ D₀ : ℕ, ∃ hD₀ : 15 ≤ D₀, ∀ d : ℕ, ∀ hd : D₀ ≤ d,
        ∃ δ : ℝ, 0 < δ ∧
          (∀ F : ℤ → ℝ, ∀ hF : IsEvenIntCdf F, (∀ i : ℤ, |F i - limitGameCdf d i| ≤ δ) →
            Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
                (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
              (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
                (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf))) ∧
          (∀ F : ℤ → ℝ, IsEvenIntCdf F → psiOp d F = F →
            (∀ i : ℤ, |F i - limitGameCdf d i| ≤ δ) → F = limitGameCdf d)) := by
  refine ⟨⟨fun i ↦ (continuousOn_evenFixedPointCdfTwo i).mono Ioo_subset_Icc_self,
      fun α hα ↦ ?_⟩,
    fun d hd ↦ not_exists_intCdf_fixedPoint_shift_of_three_le hd,
    ⟨fun d hd ↦ ⟨isEvenIntCdf_limitGameCdf hd, psiOp_limitGameCdf_eq hd,
      phiPrimeOp_limitGameCdf_eq_reflectOp hd⟩, ?_⟩⟩
  · obtain ⟨F, ⟨hFe, hF0, hpsi, hphi'⟩, huniq⟩ := existsUnique_evenIntCdf_fixedPoint_two hα
    refine ⟨F, ⟨hFe, hF0, hpsi, hphi', (phiPrimeOp_two_eq_shiftOp_iff F).mp hphi'⟩, ?_⟩
    rintro G ⟨hGe, hG0, hGpsi, hGphi', -⟩
    exact huniq G ⟨hGe, hG0, hGpsi, hGphi'⟩
  · obtain ⟨D₀, hD₀, hst⟩ := thm_fixed_points_iii_stable
    exact ⟨D₀, hD₀, fun d hd ↦ (hst d hd).2.2.2⟩

/-- **Counterexample to non-even uniqueness in Theorem 1.4(i)**: if `IsEvenIntCdf` is omitted,
uniqueness of `F` with `F 0 = α`, `Ψ F = F`, and `Φ' F = S F` fails for `d = 2`: at `α = 1/4`,
both `evenFixedPointCdfTwo (1 / 4)` and `twoParamFixedPointCdfTwo (1 / 4) (1 / 2)` satisfy all
hypotheses yet disagree at `i = 1` (`1 / 4 ≠ 1 / 2`). -/
theorem counterexample_thm_fixed_points_i_non_even :
    ∃ F₁ F₂ : ℤ → ℝ,
      IsIntCdf F₁ ∧ IsIntCdf F₂ ∧
      F₁ 0 = 1 / 4 ∧ F₂ 0 = 1 / 4 ∧
      psiOp 2 F₁ = F₁ ∧ psiOp 2 F₂ = F₂ ∧
      phiPrimeOp 2 F₁ = shiftOp F₁ ∧ phiPrimeOp 2 F₂ = shiftOp F₂ ∧
      F₁ ≠ F₂ := by
  have hα : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hfwd : forwardIterTwo (1 / 4 : ℝ) = 3 / 4 := by
    rw [forwardIterTwo_apply]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h1 := isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo hα
    (show (1 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) (forwardIterTwo (1 / 4)) by rw [hfwd]; norm_num)
  have h2 := isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo hα
    (show (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (forwardIterTwo (1 / 4)) by rw [hfwd]; norm_num)
  refine ⟨twoParamFixedPointCdfTwo (1 / 4) (1 / 4), twoParamFixedPointCdfTwo (1 / 4) (1 / 2),
    h1.1, h2.1, twoParamFixedPointCdfTwo_zero _ _, twoParamFixedPointCdfTwo_zero _ _,
    h1.2.2.2, h2.2.2.2, h1.2.2.1, h2.2.2.1, fun heq ↦ ?_⟩
  have h1eq := congrFun heq 1
  simp only [twoParamFixedPointCdfTwo_one] at h1eq
  norm_num at h1eq

/-- **Proposition 3.1 (`prop:double-exp-tails`)**: for every $d \ge 2$, upper and lower tail
suprema propagate doubly exponentially across shifts by $k \ge 1$, and tightness of $\{V_n\}$
implies $\sup_n \Pr(|V_n| \ge 2k) \le e^{-c d^k}$ for some $c > 0$ and all sufficiently large
$k$. -/
theorem prop_double_exp_tails {d : ℕ} (hd : 2 ≤ d) :
    (∀ (m : ℤ) {k : ℕ}, 1 ≤ k →
      upperTailSup d (m + (k : ℤ)) ≤ (1 / 2 : ℝ) * (2 * upperTailSup d m) ^ (d ^ k)) ∧
    (∀ (m : ℤ) {k : ℕ}, 1 ≤ k →
      lowerTailSup d (m - (k : ℤ)) ≤
        (1 / (2 * (d : ℝ))) * (2 * (d : ℝ) * lowerTailSup d m) ^ (d ^ k)) ∧
    (IsTightMeasureSet
        (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
        (⨆ n : ℕ, (cookieMeasure d).real {ω | (2 * k : ℤ) ≤ |gameValue n ω|}) ≤
          Real.exp (-c * (d : ℝ) ^ k)) :=
  ⟨fun m {k} hk ↦ upperTailSup_add_le hd m hk,
    fun m {k} hk ↦ lowerTailSup_sub_le (by omega) m hk,
    exists_double_exp_tail_of_isTightMeasureSet hd⟩

/-- **Theorem 1.4 (`thm:fixed-points`, existential & limiting-law form)**:
(i) for $d = 2$, there exists a continuous one-parameter family $(F_\alpha)_{\alpha \in (0, 1)}$
of unique even integer CDF fixed points of $\Psi$ with $F_\alpha(0) = \alpha$ and
$\Phi' F_\alpha = S F_\alpha$ (equivalently $\Phi F_\alpha = S^{-1} F_\alpha$);
(iii) for $d \ge 15$, there exists an even integer CDF $F$ satisfying $\Psi F = F$ and
$\Phi' F = R F$, namely the limiting distribution of $V_n$. -/
theorem thm_fixed_points_existential :
    (∃ F : ℝ → ℤ → ℝ,
      (∀ i : ℤ, ContinuousOn (fun α : ℝ ↦ F α i) (Ioo 0 1)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
        IsEvenIntCdf (F α) ∧ F α 0 = α ∧ psiOp 2 (F α) = F α ∧
        phiPrimeOp 2 (F α) = shiftOp (F α) ∧ phiOp 2 (F α) = invShiftOp (F α) ∧
        ∀ G : ℤ → ℝ, IsEvenIntCdf G → G 0 = α → psiOp 2 G = G →
          phiPrimeOp 2 G = shiftOp G → G = F α) ∧
    (∀ d : ℕ, 15 ≤ d →
      ∃ (F : ℤ → ℝ) (hF : IsEvenIntCdf F),
        psiOp d F = F ∧ phiPrimeOp d F = reflectOp F ∧
        Tendsto (fun n ↦
          @Measure.toProbabilityMeasure ℝ _
            (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
            ((Measure.isProbabilityMeasure_map_iff
              ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
                (measurable_gameValue n)).aemeasurable).mpr inferInstance))
          atTop (𝓝 (probMeasureRealOfIntCdf F hF.isIntCdf))) := by
  refine ⟨⟨evenFixedPointCdfTwo, thm_fixed_points.1.1, fun α hα ↦ ?_⟩, fun d hd ↦ ?_⟩
  · obtain ⟨F, ⟨hFe, hF0, hpsi, hphi', hphi⟩, huniq⟩ := thm_fixed_points.1.2 α hα
    have hle_fwd : α ≤ forwardIterTwo α := by
      rw [forwardIterTwo_apply]
      nlinarith [Real.mul_self_sqrt hα.1.le, Real.sqrt_nonneg α, Real.sqrt_le_one.mpr hα.2.le]
    have hparam := isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo hα ⟨le_rfl, hle_fwd⟩
    rw [← evenFixedPointCdfTwo_def] at hparam
    have heq : evenFixedPointCdfTwo α = F :=
      huniq (evenFixedPointCdfTwo α)
        ⟨(isEvenIntCdf_def _).mpr ⟨hparam.1, fun m ↦ by
          rw [evenFixedPointCdfTwo_two_mul, evenFixedPointCdfTwo_two_mul_add_one]⟩,
          evenFixedPointCdfTwo_zero α, hparam.2.2.2, hparam.2.2.1,
          (phiPrimeOp_two_eq_shiftOp_iff (evenFixedPointCdfTwo α)).mp hparam.2.2.1⟩
    refine ⟨heq ▸ hFe, heq ▸ hF0, heq ▸ hpsi, heq ▸ hphi', heq ▸ hphi,
      fun G hGe hG0 hGpsi hGphi' ↦ ?_⟩
    exact (huniq G ⟨hGe, hG0, hGpsi, hGphi', (phiPrimeOp_two_eq_shiftOp_iff G).mp hGphi'⟩).trans
      heq.symm
  · refine ⟨limitGameCdf d, isEvenIntCdf_limitGameCdf hd, psiOp_limitGameCdf_eq hd,
      phiPrimeOp_limitGameCdf_eq_reflectOp hd, ?_⟩
    have hweak : Tendsto
        (fun n ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
          (isEvenIntCdf_limitGameCdf hd).isIntCdf)) :=
      (tendsto_probMeasureRealOfIntCdf_iff (fun n ↦ isIntCdf_gameCdf d n)
        (isEvenIntCdf_limitGameCdf hd).isIntCdf).mpr (tendsto_gameCdf_limitGameCdf hd)
    simpa only [show (fun n : ℕ ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) =
        fun n ↦ @Measure.toProbabilityMeasure ℝ _
          (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
          ((Measure.isProbabilityMeasure_map_iff
            ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
              (measurable_gameValue n)).aemeasurable).mpr inferInstance) from
        funext fun n ↦ probMeasureRealOfIntCdf_gameCdf_eq d n] using hweak

/-- **Negated universal uniqueness for Theorem 1.4(i) without `IsEvenIntCdf`**:
uniqueness over all integer CDFs `IsIntCdf` is false. -/
theorem not_thm_fixed_points_i_without_even :
    ¬ (∀ α ∈ Ioo (0 : ℝ) 1,
      ∃! F : ℤ → ℝ, IsIntCdf F ∧ F 0 = α ∧ psiOp 2 F = F ∧ phiPrimeOp 2 F = shiftOp F) := by
  intro hall
  obtain ⟨F₁, F₂, hF₁, hF₂, h0₁, h0₂, hpsi₁, hpsi₂, hphi₁, hphi₂, hne⟩ :=
    counterexample_thm_fixed_points_i_non_even
  obtain ⟨_, _, huniq⟩ := hall (1 / 4) (by norm_num)
  exact hne ((huniq F₁ ⟨hF₁, h0₁, hpsi₁, hphi₁⟩).trans
    (huniq F₂ ⟨hF₂, h0₂, hpsi₂, hphi₂⟩).symm)

/-- **Negated universal statement for unpatched Lemma 5.4 (`lem:conjugation_condition`)**:
under all standing and local hypotheses (`3 ≤ d`, invertible $5 \times 5$ matrix $\tilde{E}$,
even integer CDF $x$, $0 \le a$, $b \le 1$, $a \le x(4)$, $x(-4) \le b$), the unpatched
inequality $\|E^{-1} D\Psi|_x E\|_\infty \le \|\tilde{E}^{-1} D\Psi|_x^{\mathrm{approx}}
\tilde{E}\|_\infty +
5 E_{\max} \varepsilon_{a,b}$ fails. -/
theorem not_lem_conjugation_condition :
    ¬ (∀ (d : ℕ) (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
        (h1 : E * Einv = 1) (h2 : Einv * E = 1)
        (x : BoundedContinuousFunction ℤ ℝ) (a b : ℝ),
        3 ≤ d → d ≤ 15 →
        (∃ (F : ℤ → ℝ) (hF : IsEvenIntCdf F), x = evenSeqOfCdf F hF.isIntCdf) →
        0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a ≤ x 2 → x (-2) ≤ b →
        ‖((extendMatrix5Equiv E Einv h1 h2).symm :
              BoundedContinuousFunction ℤ ℝ →L[ℝ] BoundedContinuousFunction ℤ ℝ) ∘L
            dPsiOp d x ∘L
            (extendMatrix5Equiv E Einv h1 h2 :
              BoundedContinuousFunction ℤ ℝ →L[ℝ] BoundedContinuousFunction ℤ ℝ)‖ ≤
          matrixInfNorm (Einv * dPsiApprox5 d x * E) +
            5 * matrixPairMax E Einv *
              ((d : ℝ) ^ 2 * (1 - a) ^ (d - 1) +
                (d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1))) := by
  intro hall
  let x₀ : BoundedContinuousFunction ℤ ℝ :=
    evenSeqOfCdf diracNegTwoCdf isEvenIntCdf_diracNegTwoCdf.isIntCdf
  have hce := counterexample_lem_conjugation_condition
  dsimp only at hce
  obtain ⟨ha, hb, -, -, hstrict⟩ := hce
  have hmax1 : matrixPairMax (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 = 1 := by
    apply le_antisymm
    · rw [matrixPairMax_def]
      refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [matrixPairMax_def]
      have h00 : (1 : ℝ) ≤
          max |(1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0| |(1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0| := by
        simp
      exact h00.trans
        (Finset.le_sup' (fun p : Fin 5 × Fin 5 ↦
            max |(1 : Matrix (Fin 5) (Fin 5) ℝ) p.1 p.2|
              |(1 : Matrix (Fin 5) (Fin 5) ℝ) p.1 p.2|)
          (Finset.mem_univ ((0 : Fin 5), (0 : Fin 5))))
  have hinst := hall 3 1 1 (mul_one 1) (mul_one 1) x₀ 1 0 (by decide) (by decide)
    ⟨diracNegTwoCdf, isEvenIntCdf_diracNegTwoCdf, rfl⟩ zero_le_one le_rfl le_rfl zero_le_one ha hb
  rw [coe_extendMatrix5Equiv, coe_extendMatrix5Equiv_symm, one_mul, mul_one, hmax1] at hinst
  norm_num only [Nat.reduceSub] at hinst
  dsimp only [x₀] at hinst
  linarith

/-! ### Figure 1 (`fig:tree_eg`) Concrete Verification -/

private def fig1CookieVal : TreeVertex 2 → ℤ
  | [0] => 1 | [1] => -1
  | [0, 0] => 1 | [0, 1] => -1 | [1, 0] => 1 | [1, 1] => -1
  | [0, 0, 0] => 1 | [0, 0, 1] => -1 | [0, 1, 0] => -1 | [0, 1, 1] => 1
  | [1, 0, 0] => 1 | [1, 0, 1] => -1 | [1, 1, 0] => -1 | [1, 1, 1] => 1
  | [0, 0, 0, 0] => 1 | [0, 0, 0, 1] => -1 | [0, 0, 1, 0] => -1 | [0, 0, 1, 1] => 1
  | [0, 1, 0, 0] => 1 | [0, 1, 0, 1] => -1 | [0, 1, 1, 0] => 1 | [0, 1, 1, 1] => -1
  | [1, 0, 0, 0] => -1 | [1, 0, 0, 1] => 1 | [1, 0, 1, 0] => 1 | [1, 0, 1, 1] => -1
  | [1, 1, 0, 0] => -1 | [1, 1, 0, 1] => 1 | [1, 1, 1, 0] => 1 | [1, 1, 1, 1] => 1
  | _ => 1

/-- The exact 2-round ($n = 2$, depth $4$) binary-tree cookie assignment from Figure 1
(`fig:tree_eg`, `binary_tree_subgame.pdf`). -/
def fig1Cookies : CookieSpace 2 := fun e ↦ fig1CookieVal e.1

private lemma binary_horizonGameValue_four_even (ω : CookieSpace 2) {v : TreeVertex 2}
    (hv : v.length < 4) (heven : IsEvenVertex v) :
    horizonGameValue (fun _ ↦ 0) 4 ω v =
      max (childCookie ω v 0 + horizonGameValue (fun _ ↦ 0) 4 ω (treeChild v 0))
        (childCookie ω v 1 + horizonGameValue (fun _ ↦ 0) 4 ω (treeChild v 1)) := by
  rw [horizonGameValue_even_eq_sup (by decide : 1 ≤ 2) _ ω hv heven]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

private lemma binary_horizonGameValue_four_odd (ω : CookieSpace 2) {v : TreeVertex 2}
    (hv : v.length < 4) (hodd : IsOddVertex v) :
    horizonGameValue (fun _ ↦ 0) 4 ω v =
      min (childCookie ω v 0 + horizonGameValue (fun _ ↦ 0) 4 ω (treeChild v 0))
        (childCookie ω v 1 + horizonGameValue (fun _ ↦ 0) 4 ω (treeChild v 1)) := by
  rw [horizonGameValue_odd_eq_inf (by decide : 1 ≤ 2) _ ω hv hodd]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

private lemma isCookieVal_fig1CookieVal (v : TreeVertex 2) : IsCookieVal (fig1CookieVal v) := by
  rw [isCookieVal_def]
  dsimp only [fig1CookieVal]
  split <;> decide

/-- **Figure 1 (`fig:tree_eg`, `binary_tree_subgame.pdf`, `minmax_tree.tex:54-61`)**:
exact verification of the 2-round ($n = 2$, depth $4$) binary-tree configuration: all cookies lie
in `{-1, 1}`, $V_2([1,1,1]) = 1$, $V_2([1,1]) = 2$, $V_2([1]) = 1$, $V_2([0]) = -1$, and the root
value is $V_2(\rho) = 0$. -/
theorem fig_tree_eg_values :
    (∀ v : TreeVertex 2, IsCookieVal (edgeCookie fig1Cookies v)) ∧
    gameValueAt 2 fig1Cookies [1, 1, 1] = 1 ∧
    gameValueAt 2 fig1Cookies [1, 1] = 2 ∧
    gameValueAt 2 fig1Cookies [1] = 1 ∧
    gameValueAt 2 fig1Cookies [0] = -1 ∧
    gameValue 2 fig1Cookies = 0 := by
  have hval : ∀ v : TreeVertex 2, IsCookieVal (edgeCookie fig1Cookies v) := fun v ↦ by
    by_cases hv : v = treeRoot 2
    · simp [edgeCookie_def, hv, isCookieVal_def]
    · simpa [edgeCookie_def, hv, fig1Cookies] using isCookieVal_fig1CookieVal v
  have h_d3 : ∀ (a b c : Fin 2),
      gameValueAt 2 fig1Cookies [a, b, c] =
        min (fig1CookieVal [a, b, c, 0]) (fig1CookieVal [a, b, c, 1]) := fun a b c ↦ by
    rw [gameValueAt_def, show 2 * 2 = 4 by rfl,
      binary_horizonGameValue_four_odd fig1Cookies (by simp)
        (isOddVertex_iff.mpr (by
          rw [vertexHeight_def]; simp only [List.length_cons, List.length_nil]; decide))]
    simp [treeChild_def, childCookie_def, fig1Cookies, horizonGameValue_of_le]
  have h_d2 : ∀ (a b : Fin 2),
      gameValueAt 2 fig1Cookies [a, b] =
        max (fig1CookieVal [a, b, 0] + gameValueAt 2 fig1Cookies [a, b, 0])
          (fig1CookieVal [a, b, 1] + gameValueAt 2 fig1Cookies [a, b, 1]) := fun a b ↦ by
    rw [gameValueAt_def, show 2 * 2 = 4 by rfl,
      binary_horizonGameValue_four_even fig1Cookies (by simp)
        (isEvenVertex_iff.mpr (by rw [vertexHeight_def]; simp))]
    simp [treeChild_def, childCookie_def, fig1Cookies, gameValueAt_def]
  have h_d1 : ∀ (a : Fin 2),
      gameValueAt 2 fig1Cookies [a] =
        min (fig1CookieVal [a, 0] + gameValueAt 2 fig1Cookies [a, 0])
          (fig1CookieVal [a, 1] + gameValueAt 2 fig1Cookies [a, 1]) := fun a ↦ by
    rw [gameValueAt_def, show 2 * 2 = 4 by rfl,
      binary_horizonGameValue_four_odd fig1Cookies (by simp)
        (isOddVertex_iff.mpr (by rw [vertexHeight_def]; simp))]
    simp [treeChild_def, childCookie_def, fig1Cookies, gameValueAt_def]
  have h_root :
      gameValue 2 fig1Cookies =
        max (fig1CookieVal [0] + gameValueAt 2 fig1Cookies [0])
          (fig1CookieVal [1] + gameValueAt 2 fig1Cookies [1]) := by
    rw [gameValue_def, gameValueAt_def, show 2 * 2 = 4 by rfl,
      binary_horizonGameValue_four_even fig1Cookies (by rw [treeRoot_def]; decide)
        (isEvenVertex_treeRoot 2)]
    simp only [treeRoot_def, treeChild_def, childCookie_def, gameValueAt_def]
    rfl
  refine ⟨hval, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_d3]; simp [fig1CookieVal]
  · rw [h_d2, h_d3, h_d3]; simp [fig1CookieVal]
  · rw [h_d1, h_d2, h_d2, h_d3, h_d3, h_d3, h_d3]; simp [fig1CookieVal]
  · rw [h_d1, h_d2, h_d2, h_d3, h_d3, h_d3, h_d3]; simp [fig1CookieVal]
  · rw [h_root, h_d1, h_d1, h_d2, h_d2, h_d2, h_d2,
      h_d3, h_d3, h_d3, h_d3, h_d3, h_d3, h_d3, h_d3]
    simp [fig1CookieVal]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- **Non-degenerate witness for Invariant Min-Max RTP and Endogeny (`d = 20`)**:
at $d = 20 \ge 15$, `(CookieSpace 20, cookieMeasure 20, id, limitGameValueAt)` satisfies both
`IsInvariantMinMaxRTP` and `IsEndogenousRTP`, with non-trivial cookie configurations and
strictly positive root probability $\Pr(V_\infty = 0) > 0$. -/
theorem witness_invariant_endogenous_rtp :
    IsInvariantMinMaxRTP 20 (cookieMeasure 20) id
      (fun (v : {v : TreeVertex 20 // IsEvenVertex v}) ω ↦ limitGameValueAt ω v.1)
      ((cookieMeasure 20).map (@limitGameValue 20)) ∧
    IsEndogenousRTP (cookieMeasure 20) id
      (fun (v : {v : TreeVertex 20 // IsEvenVertex v}) ω ↦ limitGameValueAt ω v.1) ∧
    (∃ ω₁ ω₂ : CookieSpace 20, ω₁ ≠ ω₂) ∧
    0 < (cookieMeasure 20).real {ω : CookieSpace 20 | limitGameValue ω = 0} ∧
    (cookieMeasure 20).real {ω : CookieSpace 20 | limitGameValue ω = 0} < 1 := by
  have hd : 15 ≤ 20 := by decide
  refine ⟨isInvariantMinMaxRTP_limitGameValueAt hd, isEndogenousRTP_limitGameValueAt hd,
    ⟨fun _ ↦ 1, fun _ ↦ -1, fun h ↦ by
      have h0 := congrFun h ⟨[0], by simp [treeRoot_def]⟩
      simp at h0⟩, ?_, ?_⟩
  · have hcdf := limitGameCdf_atom_zero_ge hd
    have hlt := defectCluster_ratio_lt_one hd
    set r : ℝ := (3 * Real.exp 1 * (20 : ℝ)) * (2 : ℝ) ^ (-((20 : ℝ) - 1) / 2)
    have hcdf' : 1 - r / (1 - r) ≤ limitGameCdf 20 0 - limitGameCdf 20 (-1) := hcdf
    have hr_lt : r < 1 := hlt
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
    have hr_half : r < 1 / 2 := by
      have hpow_le : (2 : ℝ) ^ (-((20 : ℝ) - 1) / 2) ≤ (2 : ℝ) ^ (-9 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hpow9 : (2 : ℝ) ^ (-9 : ℝ) = 1 / 512 := by norm_num
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc r = (3 * Real.exp 1 * (20 : ℝ)) * (2 : ℝ) ^ (-((20 : ℝ) - 1) / 2) := rfl
        _ ≤ (3 * Real.exp 1 * (20 : ℝ)) * (1 / 512) :=
            mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow9) (by positivity)
        _ ≤ (3 * 3 * (20 : ℝ)) * (1 / 512) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp.le (by norm_num)) (by norm_num))
              (by norm_num)
        _ < 1 / 2 := by norm_num
    have hdiff : limitGameCdf 20 0 - limitGameCdf 20 (-1) =
        (cookieMeasure 20).real {ω : CookieSpace 20 | limitGameValue ω = 0} := by
      rw [limitGameCdf_def, intCdf_apply, intCdf_apply]
      have hsub : {ω : CookieSpace 20 | limitGameValue ω ≤ -1} ⊆
          {ω : CookieSpace 20 | limitGameValue ω ≤ 0} := fun _ h ↦
        Int.le_trans h (by decide)
      have hset : {ω : CookieSpace 20 | limitGameValue ω ≤ 0} \
          {ω : CookieSpace 20 | limitGameValue ω ≤ -1} =
          {ω : CookieSpace 20 | limitGameValue ω = 0} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact le_antisymm h1 (not_lt.mp fun hlt ↦ h2 (Int.le_sub_one_of_lt hlt))
        · intro h0; rw [h0]; exact ⟨le_rfl, by decide⟩
      rw [← measureReal_sdiff hsub
        (measurable_limitGameValue 20 (MeasurableSet.of_discrete : MeasurableSet (Iic (-1 : ℤ)))),
        hset]
    have hpos : 0 < 1 - r / (1 - r) :=
      sub_pos.mpr ((div_lt_one h1mr).mpr (by linarith [hr_half]))
    exact hpos.trans_le (hcdf'.trans_eq hdiff)
  · by_contra hge
    have hle1 : (cookieMeasure 20).real {ω : CookieSpace 20 | limitGameValue ω = 0} ≤ 1 :=
      measureReal_le_one
    have heq1 : (cookieMeasure 20).real {ω : CookieSpace 20 | limitGameValue ω = 0} = 1 := by
      linarith
    have hcompl : {ω : CookieSpace 20 | limitGameValue ω ≠ 0} =
        (limitGameValue ⁻¹' {0})ᶜ := by
      ext ω; simp
    have hne0 : limitDefectProb 20 = 0 := by
      rw [limitDefectProb_def, hcompl,
        probReal_compl_eq_one_sub (measurable_limitGameValue 20 (measurableSet_singleton 0))]
      change 1 - (cookieMeasure 20).real {ω : CookieSpace 20 | limitGameValue ω = 0} = 0
      rw [heq1, sub_self]
    have hk1 := prob_limitDefectRootComp_ncard_eq_one hd
    rw [hne0, sub_zero, one_pow, mul_one] at hk1
    have hk1_le : (cookieMeasure 20).real {ω | (limitDefectRootComp ω).ncard = 1} ≤
        limitDefectProb 20 := by
      rw [limitDefectProb_def]
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := limitDefectRootComp ω) (by
        rw [Set.mem_ofPred_eq] at hω; omega)
      have hroot := mem_limitDefectRootComp_iff.mp hv (treeRoot 20)
        (by rw [treeRoot_def]; exact List.nil_prefix)
      rw [mem_limitDefectSet_iff, ← limitGameValue_def] at hroot
      change limitGameValue ω ≠ 0
      rcases hroot with h | h <;> omega
    have hpos20 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 20 := by positivity
    linarith

private noncomputable def witnessStabP2 : Measure (EvenTreeVertex 15 → Bool) :=
  Measure.infinitePi fun _ : EvenTreeVertex 15 ↦ bernoulliBoolMeasure (stabilityEps 15)

private lemma isProbabilityMeasure_witnessStabP2 :
    IsProbabilityMeasure witnessStabP2 := by
  have hd : 15 ≤ 15 := le_rfl
  have _ : IsProbabilityMeasure (bernoulliBoolMeasure (stabilityEps 15)) :=
    isProbabilityMeasure_bernoulliBoolMeasure
      ⟨(stabilityEps_pos hd).le, (stabilityEps_le_one hd).trans le_rfl⟩
  dsimp only [witnessStabP2]
  infer_instance

private noncomputable def witnessStabP :
    Measure (CookieSpace 15 × (EvenTreeVertex 15 → Bool)) :=
  (cookieMeasure 15).prod witnessStabP2

private lemma isProbabilityMeasure_witnessStabP :
    IsProbabilityMeasure witnessStabP := by
  have _ := isProbabilityMeasure_witnessStabP2
  dsimp only [witnessStabP]
  infer_instance

private lemma hasLaw_fst_witnessStabP :
    HasLaw (Prod.fst : CookieSpace 15 × (EvenTreeVertex 15 → Bool) → CookieSpace 15)
      (cookieMeasure 15) witnessStabP := by
  have hprob_P2 := isProbabilityMeasure_witnessStabP2
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  dsimp only [witnessStabP]
  rw [Measure.map_fst_prod, hprob_P2.measure_univ, one_smul]

private lemma map_snd_witnessStabP :
    witnessStabP.map Prod.snd = witnessStabP2 := by
  have _ := isProbabilityMeasure_witnessStabP2
  dsimp only [witnessStabP]
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma iIndepFun_witnessStabP :
    iIndepFun (fun (v : EvenTreeVertex 15)
      (ω : CookieSpace 15 × (EvenTreeVertex 15 → Bool)) ↦ ω.2 v) witnessStabP := by
  have hprob_P2 := isProbabilityMeasure_witnessStabP2
  have : IsProbabilityMeasure (bernoulliBoolMeasure (stabilityEps 15)) :=
    isProbabilityMeasure_bernoulliBoolMeasure
      ⟨(stabilityEps_pos (by decide : 15 ≤ 15)).le, stabilityEps_le_one (by decide : 15 ≤ 15)⟩
  have hY_pi :
      iIndepFun (fun (v : EvenTreeVertex 15) (η : EvenTreeVertex 15 → Bool) ↦ η v)
        witnessStabP2 := by
    dsimp only [witnessStabP2]
    exact iIndepFun_infinitePi (P := fun _ ↦ bernoulliBoolMeasure (stabilityEps 15))
      (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY_pi ⊢
  intro S sets hsets
  have heq : (⋂ i ∈ S, (fun ω : CookieSpace 15 × (EvenTreeVertex 15 → Bool) ↦ ω.2 i) ⁻¹'
      sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, (fun η : EvenTreeVertex 15 → Bool ↦ η i) ⁻¹' sets i) := by
    ext ω; simp
  rw [heq]
  have hmeas : MeasurableSet (⋂ i ∈ S, (fun η : EvenTreeVertex 15 → Bool ↦ η i) ⁻¹' sets i) :=
    S.measurableSet_biInter fun i his ↦ (measurable_pi_apply i) (hsets i his)
  rw [← Measure.map_apply measurable_snd hmeas, map_snd_witnessStabP, hY_pi S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have heqi :
      (fun ω : CookieSpace 15 × (EvenTreeVertex 15 → Bool) ↦ ω.2 i) ⁻¹' sets i =
        Prod.snd ⁻¹' ((fun η : EvenTreeVertex 15 → Bool ↦ η i) ⁻¹' sets i) := rfl
  rw [heqi, ← Measure.map_apply measurable_snd ((measurable_pi_apply i) (hsets i hi)),
    map_snd_witnessStabP]

private lemma hasLaw_eval_witnessStabP (v : EvenTreeVertex 15) :
    HasLaw (fun ω : CookieSpace 15 × (EvenTreeVertex 15 → Bool) ↦ ω.2 v)
      (bernoulliBoolMeasure (stabilityEps 15)) witnessStabP := by
  have _ : IsProbabilityMeasure (bernoulliBoolMeasure (stabilityEps 15)) :=
    isProbabilityMeasure_bernoulliBoolMeasure
      ⟨(stabilityEps_pos (by decide : 15 ≤ 15)).le, stabilityEps_le_one (by decide : 15 ≤ 15)⟩
  refine ⟨((measurable_pi_apply v).comp measurable_snd).aemeasurable, ?_⟩
  have hcomp :
      (fun ω : CookieSpace 15 × (EvenTreeVertex 15 → Bool) ↦ ω.2 v) =
        (fun η : EvenTreeVertex 15 → Bool ↦ η v) ∘ Prod.snd := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (measurable_pi_apply v).aemeasurable measurable_snd.aemeasurable, map_snd_witnessStabP]
  exact (measurePreserving_eval_infinitePi
    (fun _ : EvenTreeVertex 15 ↦ bernoulliBoolMeasure (stabilityEps 15)) v).map_eq

private lemma indepFun_witnessStabP :
    IndepFun (Prod.fst : CookieSpace 15 × (EvenTreeVertex 15 → Bool) → CookieSpace 15)
      (fun ω v ↦ ω.2 v) witnessStabP := by
  have _ := isProbabilityMeasure_witnessStabP
  have hprob_P2 := isProbabilityMeasure_witnessStabP2
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, hasLaw_fst_witnessStabP.map_eq, map_snd_witnessStabP]
  change witnessStabP.map id = witnessStabP
  exact Measure.map_id

/-- **Non-degenerate witness for Random Bernoulli Boundary Stability (`thm:stability2`, `d = 15`)**:
there exist a probability space $(\Omega, P)$ and independent processes $X$ and $(Y_v)$ with
$q = \mathrm{stabilityEps}(15) \in (0, 1)$ satisfying all joint hypotheses of `thm_stability2_of_le`
and almost-sure stabilization of perturbed boundary games. -/
theorem witness_thm_stability2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → CookieSpace 15) (Y : EvenTreeVertex 15 → Ω → Bool),
      let q : ℝ := stabilityEps 15
      0 < q ∧ q < 1 ∧
      HasLaw X (cookieMeasure 15) P ∧
      iIndepFun Y P ∧
      (∀ v : EvenTreeVertex 15, HasLaw (Y v) (bernoulliBoolMeasure q) P) ∧
      IndepFun X (fun ω v ↦ Y v ω) P ∧
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ τ : TreeVertex 15 → ℤ,
        (∀ v : TreeVertex 15, IsEvenVertex v → Even (τ v)) →
        (∀ v : TreeVertex 15, ∀ hv : IsEvenVertex v, Y ⟨v, hv⟩ ω = false → τ v = 0) →
        boundaryGameValueAt τ n (X ω) (treeRoot 15) = gameValue N (X ω) := by
  have hd : 15 ≤ 15 := le_rfl
  have hq_pos : 0 < stabilityEps 15 := stabilityEps_pos hd
  have hq_lt1 : stabilityEps 15 < 1 := (stabilityEps_le_inv 15).trans_lt (by norm_num)
  have hprob := isProbabilityMeasure_witnessStabP
  refine ⟨CookieSpace 15 × (EvenTreeVertex 15 → Bool), inferInstance, witnessStabP, hprob,
    Prod.fst, (fun v ω ↦ ω.2 v), ?_⟩
  dsimp only
  exact ⟨hq_pos, hq_lt1, hasLaw_fst_witnessStabP, iIndepFun_witnessStabP,
    hasLaw_eval_witnessStabP, indepFun_witnessStabP,
    thm_stability2_of_le hd hq_pos.le le_rfl hasLaw_fst_witnessStabP iIndepFun_witnessStabP
      hasLaw_eval_witnessStabP indepFun_witnessStabP⟩

/-- **Non-degenerate witness for Basin Stability (`thm:stability`, `d = 15`)**:
the non-trivial two-point even CDF `F := bernoulliZeroTwoCdf (1 - stabilityEps 15 / 2)`
satisfies `IsEvenIntCdf F`, `0 < F 0 ∧ F 0 < 1`, and $\Psi^n F \to F_\infty$ weakly. -/
theorem witness_thm_stability :
    let F : ℤ → ℝ := bernoulliZeroTwoCdf (1 - stabilityEps 15 / 2)
    IsEvenIntCdf F ∧ 0 < F 0 ∧ F 0 < 1 ∧
      Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp 15)^[n] F)
          (isEvenIntCdf_psiOp_iterate (by decide)
            (isEvenIntCdf_bernoulliZeroTwoCdf ⟨by
              have := stabilityEps_le_one (by decide : 15 ≤ 15); linarith, by
              have := stabilityEps_pos (by decide : 15 ≤ 15); linarith⟩) n).isIntCdf)
        atTop
        (𝓝 (probMeasureRealOfIntCdf (limitGameCdf 15)
          (isEvenIntCdf_limitGameCdf (by decide)).isIntCdf)) := by
  dsimp only
  have hd : 15 ≤ 15 := le_rfl
  have hpos : 0 < stabilityEps 15 := stabilityEps_pos hd
  have hle1 : stabilityEps 15 ≤ 1 := stabilityEps_le_one hd
  have hp : 1 - stabilityEps 15 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨isEvenIntCdf_bernoulliZeroTwoCdf hp, by simp; linarith, by simp; linarith, ?_⟩
  exact thm_stability_of_le hd (isEvenIntCdf_bernoulliZeroTwoCdf hp) (by simp; linarith)

/-- **Non-degenerate witness for $d = 2$ Fixed Points (`thm:fixed-points`(i), $\alpha = 1/4$)**:
`evenFixedPointCdfTwo (1 / 4)` is a non-trivial even integer CDF (`F 0 = 1 / 4`, `F 2 = 3 / 4`,
`(1 - (F (-2) + 1 / 4) / 2) ^ 2 = 3 / 4`) satisfying $\Psi F = F$, $\Phi' F = S F$, and
$\Phi F = S^{-1} F$. -/
theorem witness_thm_fixed_points_two :
    let F : ℤ → ℝ := evenFixedPointCdfTwo (1 / 4)
    IsEvenIntCdf F ∧ F 0 = 1 / 4 ∧ F 2 = 3 / 4 ∧ (1 - (F (-2) + 1 / 4) / 2) ^ 2 = 3 / 4 ∧
      psiOp 2 F = F ∧ phiPrimeOp 2 F = shiftOp F ∧ phiOp 2 F = invShiftOp F := by
  dsimp only
  have hα : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨F, ⟨hFe, hF0, hpsi, hphi', hphi⟩, huniq⟩ := thm_fixed_points.1.2 (1 / 4) hα
  have hsq_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
  have hle_fwd : (1 / 4 : ℝ) ≤ forwardIterTwo (1 / 4) := by
    rw [forwardIterTwo_apply, hsq_quarter]; norm_num
  have hparam := isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo hα ⟨le_rfl, hle_fwd⟩
  rw [← evenFixedPointCdfTwo_def] at hparam
  have heq : evenFixedPointCdfTwo (1 / 4) = F :=
    huniq (evenFixedPointCdfTwo (1 / 4))
      ⟨(isEvenIntCdf_def _).mpr ⟨hparam.1, fun m ↦ by
        rw [evenFixedPointCdfTwo_two_mul, evenFixedPointCdfTwo_two_mul_add_one]⟩,
        evenFixedPointCdfTwo_zero (1 / 4), hparam.2.2.2, hparam.2.2.1,
        (phiPrimeOp_two_eq_shiftOp_iff (evenFixedPointCdfTwo (1 / 4))).mp hparam.2.2.1⟩
  have hFe' : IsEvenIntCdf (evenFixedPointCdfTwo (1 / 4)) := heq ▸ hFe
  have hphi_at1 := congrFun (heq ▸ hphi) 1
  simp only [phiOp_apply, invShiftOp_apply] at hphi_at1
  norm_num only [Int.reduceSub, Int.reduceAdd] at hphi_at1
  rw [evenFixedPointCdfTwo_zero] at hphi_at1
  have h2 : evenFixedPointCdfTwo (1 / 4) 2 = 3 / 4 := by
    have hmono : (1 / 4 : ℝ) ≤ evenFixedPointCdfTwo (1 / 4) 2 := by
      simpa [evenFixedPointCdfTwo_zero] using hFe'.isIntCdf.monotone (by decide : (0 : ℤ) ≤ 2)
    nlinarith
  have hphi'_atm1 := congrFun (heq ▸ hphi') (-1)
  simp only [phiPrimeOp_apply, shiftOp_apply] at hphi'_atm1
  norm_num only [Int.reduceSub, Int.reduceAdd, Int.reduceNeg] at hphi'_atm1
  rw [evenFixedPointCdfTwo_zero] at hphi'_atm1
  have hm2 : (1 - (evenFixedPointCdfTwo (1 / 4) (-2) + 1 / 4) / 2) ^ 2 = 3 / 4 := by
    linarith
  exact ⟨hFe', evenFixedPointCdfTwo_zero (1 / 4), h2, hm2,
    heq ▸ hpsi, heq ▸ hphi', heq ▸ hphi⟩

end Papers.arxiv_2605_11539
