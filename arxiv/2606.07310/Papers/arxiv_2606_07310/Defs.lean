module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Foundations, Asymptotics, Densities, and Sumset Growth Conjectures

Core definitions and foundational APIs for growth rates of infinite and finite sumsets:

1. **Asymptotic little-omega (`IsLittleOmega`)**: eventually positive comparison with
   `f n / g n → +∞`, bridge to `Asymptotics.IsLittleO`, and real power comparisons.
2. **Densities (`intervalDensity`, `upperBanachDensity`)**: interval density on `[M, N)`, upper
   Banach density `d^*(A)`, `[0, 1]` bounds, monotonicity, and comparisons with
   `Dynamics.upperNaturalDensity` and `ProbabilityTheory.lowerAsymptoticDensity`.
3. **Finite Schnirelmann density (`finiteSchnirelmannDensity`) and block concatenation**:
   `σ_N(A)` on `[0, N)`, cyclic shifts `shiftedModSet` with the discrete Raney cyclic-shift
   lemma, finite concatenation `concatSet`, and infinite block concatenation `concatBlocks`
   attaining lower asymptotic density `1`.
4. **Binary words and shift avoidance**: `wordSupport`, `HasModShift`, `HasIntShift`, and lift
   of modular shift avoidance to integer shift avoidance.
5. **Sumset growth functions (`subsetsOfCeilCard`, `maxSumsetMinSize`, `phiK`, `phi`)**:
   subsets of `[1, N]` of cardinality `⌈α⌉` and extremal `k`-fold sumset growth `ϕ_k(δ, N)`,
   `ϕ_δ(N)`.
6. **Questions and conjectures**: `InfiniteDensityQuestion`, `FiniteGrowthRateConjLower`,
   `FiniteGrowthRateConjUpper`, `FiniteGrowthRateConj`, `StrongInfiniteDensityQuestion`, and
   `StrongInfiniteColoringQuestion`.

## Main declarations

* `Papers.arxiv_2606_07310.IsLittleOmega`, `IsLittleOmega.isLittleO`,
  `IsLittleOmega.eventually_pos_left`, `IsLittleOmega.eventually_mul_le`,
  `Papers.arxiv_2606_07310.isLittleOmega_rpow_of_lt`.
* `Papers.arxiv_2606_07310.lowerAsymptoticDensity_eq_liminf_prefixCard`,
  `Papers.arxiv_2606_07310.lowerAsymptoticDensity_eq_liminf_prefixCardIcc`,
  `Papers.arxiv_2606_07310.isBoundedUnder_ge_prefixCardIcc_div`,
  `Papers.arxiv_2606_07310.isCoboundedUnder_ge_prefixCardIcc_div`,
  `Papers.arxiv_2606_07310.intervalDensity`,
  `Papers.arxiv_2606_07310.upperBanachDensity`, `Papers.arxiv_2606_07310.intervalDensity_nonneg`,
  `Papers.arxiv_2606_07310.intervalDensity_le_one`,
  `Papers.arxiv_2606_07310.upperBanachDensity_nonneg`,
  `Papers.arxiv_2606_07310.upperBanachDensity_le_one`,
  `Papers.arxiv_2606_07310.upperBanachDensity_mono`,
  `Papers.arxiv_2606_07310.upperNaturalDensity_le_upperBanachDensity`.
* `Papers.arxiv_2606_07310.finiteSchnirelmannDensity`,
  `Papers.arxiv_2606_07310.finiteSchnirelmannDensity_nonneg`,
  `Papers.arxiv_2606_07310.finiteSchnirelmannDensity_le_one`,
  `Papers.arxiv_2606_07310.le_finiteSchnirelmannDensity_iff`,
  `Papers.arxiv_2606_07310.finiteSchnirelmannDensity_mul_le_prefixCard`,
  `Papers.arxiv_2606_07310.finiteSchnirelmannDensity_mono`,
  `Papers.arxiv_2606_07310.finiteSchnirelmannDensity_congr_inter_Iio`,
  `Papers.arxiv_2606_07310.shiftedModSet`,
  `Papers.arxiv_2606_07310.prefixCard_shiftedModSet_self`,
  `Papers.arxiv_2606_07310.exists_shift_le_finiteSchnirelmannDensity`,
  `Papers.arxiv_2606_07310.concatSet`, `Papers.arxiv_2606_07310.prefixCard_concatSet_of_le`,
  `Papers.arxiv_2606_07310.prefixCard_concatSet_of_gt`,
  `Papers.arxiv_2606_07310.le_finiteSchnirelmannDensity_concatSet`,
  `Papers.arxiv_2606_07310.prefixLen`, `Papers.arxiv_2606_07310.concatBlocks`,
  `Papers.arxiv_2606_07310.prefixCard_concatBlocks_prefixLen`,
  `Papers.arxiv_2606_07310.lowerAsymptoticDensity_concatBlocks_eq_one`.
* `Papers.arxiv_2606_07310.wordSupport`, `Papers.arxiv_2606_07310.wordSupport_subset_Iio`,
  `Papers.arxiv_2606_07310.wordSupport_append`, `Papers.arxiv_2606_07310.wordSupport_replicate`,
  `Papers.arxiv_2606_07310.HasModShift`, `Papers.arxiv_2606_07310.HasIntShift`,
  `Papers.arxiv_2606_07310.hasModShift_shiftedModSet_iff`,
  `Papers.arxiv_2606_07310.not_hasIntShift_of_not_hasModShift`.
* `Papers.arxiv_2606_07310.subsetsOfCeilCard`, `Papers.arxiv_2606_07310.card_subsetsOfCeilCard`,
  `Papers.arxiv_2606_07310.nonempty_subsetsOfCeilCard`,
  `Papers.arxiv_2606_07310.le_card_of_mem_subsetsOfCeilCard`,
  `Papers.arxiv_2606_07310.maxSumsetMinSize`, `Papers.arxiv_2606_07310.phiK`,
  `Papers.arxiv_2606_07310.phi`, `Papers.arxiv_2606_07310.le_maxSumsetMinSize_iff`,
  `Papers.arxiv_2606_07310.le_phiK_iff`, `Papers.arxiv_2606_07310.le_phi_iff`.
* `Papers.arxiv_2606_07310.InfiniteDensityQuestion`,
  `Papers.arxiv_2606_07310.FiniteGrowthRateConjLower`,
  `Papers.arxiv_2606_07310.FiniteGrowthRateConjUpper`,
  `Papers.arxiv_2606_07310.FiniteGrowthRateConj`,
  `Papers.arxiv_2606_07310.StrongInfiniteDensityQuestion`,
  `Papers.arxiv_2606_07310.StrongInfiniteColoringQuestion`.

## Source correspondence

Corresponds to `main.tex`: Question 1.1 (`main.tex:250-256`), Conjecture 1.3 (Eqs. (1)–(2),
`main.tex:278-287`), Section 2 (`main.tex:317-339`), Question 3.5 (`main.tex:422-428`),
Question 3.6 (`main.tex:429-435`), and Section 4.3 (`main.tex:694-704`).
-/

public section

namespace Papers.arxiv_2606_07310

open Filter Set
open scoped Pointwise Topology

/-! ### Part 1: Asymptotic little-omega comparison -/

section Asymptotics

/-- Asymptotic little-omega relation `f = ω(g)`: `f` and `g` are eventually positive and
`f n / g n → +∞` along `Filter.atTop`. -/
def IsLittleOmega (f g : ℕ → ℝ) : Prop :=
  (∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) ∧
    Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop Filter.atTop
lemma isLittleOmega_def (f g : ℕ → ℝ) :
    IsLittleOmega f g = ((∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) ∧
      Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop Filter.atTop) := by rfl
@[grind =]
lemma isLittleOmega_iff {f g : ℕ → ℝ} :
    IsLittleOmega f g ↔ (∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) ∧
      Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop Filter.atTop := by exact Iff.rfl

/-- If `f = ω(g)`, then `g = o(f)` along `Filter.atTop`. -/
theorem IsLittleOmega.isLittleO {f g : ℕ → ℝ} (h : IsLittleOmega f g) :
    g =o[Filter.atTop] f := Asymptotics.IsLittleO.of_tendsto_div_atTop h.2

/-- If `f = ω(g)`, then `f` is eventually positive along `Filter.atTop`. -/
theorem IsLittleOmega.eventually_pos_left {f g : ℕ → ℝ} (h : IsLittleOmega f g) :
    ∀ᶠ n in Filter.atTop, 0 < f n := h.1.mono fun _ hn ↦ hn.1

/-- If `f = ω(g)`, then `g` is eventually positive along `Filter.atTop`. -/
theorem IsLittleOmega.eventually_pos_right {f g : ℕ → ℝ} (h : IsLittleOmega f g) :
    ∀ᶠ n in Filter.atTop, 0 < g n := h.1.mono fun _ hn ↦ hn.2

/-- If `f = ω(g)`, then for every real constant `c`, `c * g n ≤ f n` holds eventually along
`Filter.atTop`. -/
theorem IsLittleOmega.eventually_mul_le {f g : ℕ → ℝ} (h : IsLittleOmega f g) (c : ℝ) :
    ∀ᶠ n in Filter.atTop, c * g n ≤ f n := by
  filter_upwards [h.eventually_pos_right, h.2.eventually (Filter.eventually_ge_atTop c)]
    with n hgn hdiv
  exact (le_div_iff₀ hgn).mp hdiv

/-- For real exponents `α < β`, `N ^ β` grows strictly faster than `N ^ α` in the little-omega
sense: `(fun N ↦ (N : ℝ) ^ β) = ω(fun N ↦ (N : ℝ) ^ α)`. -/
theorem isLittleOmega_rpow_of_lt {α β : ℝ} (hαβ : α < β) :
    IsLittleOmega (fun N : ℕ ↦ (N : ℝ) ^ β) (fun N : ℕ ↦ (N : ℝ) ^ α) := by
  refine ⟨(Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_, ?_⟩
  · have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact ⟨Real.rpow_pos_of_pos hpos β, Real.rpow_pos_of_pos hpos α⟩
  · refine ((tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop).congr'
      ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ Real.rpow_sub (Nat.cast_pos.mpr hN) β α)

end Asymptotics

/-! ### Part 2: Lower asymptotic, upper natural, and upper Banach densities -/

section Densities

/-- Lower-boundedness guard for `Filter.liminf` of `(Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)`
along `Filter.atTop`. -/
theorem isBoundedUnder_ge_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg A⟩
/-- Upper-coboundedness guard for `Filter.liminf` of
`(Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (Dynamics.prefixCardIcc_div_le_one A)
/-- Lower asymptotic density equals the `Filter.liminf` of zero-based prefix ratios. -/
theorem lowerAsymptoticDensity_eq_liminf_prefixCard (A : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity A =
      Filter.liminf (fun n : ℕ ↦ (Dynamics.prefixCard A n : ℝ) / (n : ℝ)) Filter.atTop := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_def]; congr 1; funext n
  rw [ProbabilityTheory.natInitialDensity_def]
  congr 1; rw [Nat.cast_inj]
  classical
  unfold ProbabilityTheory.natInitialCount
  rw [Dynamics.prefixCard_eq_card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Set.indicator_apply, Pi.one_apply]
private lemma tendsto_prefixCard_div_sub_prefixCardIcc_div (A : Set ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCard A N : ℝ) / (N : ℝ) -
        (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ ?_) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [Real.norm_eq_abs, ← sub_div, abs_div, hN]
  exact div_le_div_of_nonneg_right
    (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one A N) (Nat.cast_nonneg N)
/-- Lower asymptotic density equals the `Filter.liminf` of one-based prefix ratios. -/
theorem lowerAsymptoticDensity_eq_liminf_prefixCardIcc (A : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity A =
      Filter.liminf (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop := by
  rw [lowerAsymptoticDensity_eq_liminf_prefixCard]
  let f : ℕ → ℝ := fun N ↦ (Dynamics.prefixCard A N : ℝ) / (N : ℝ)
  let g : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)
  have hf_le : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
    Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCard_div_nonneg A⟩
  have hf_co : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop (Dynamics.prefixCard_div_le_one A)
  have hdiff := tendsto_prefixCard_div_sub_prefixCardIcc_div A
  have hdiff' : Filter.Tendsto (fun N ↦ g N - f N) Filter.atTop (𝓝 0) := by
    simpa only [neg_zero, neg_sub] using hdiff.neg
  refine le_antisymm ?_ ?_
  · have hle := liminf_add_le hdiff.isBoundedUnder_ge hdiff.isBoundedUnder_le
      (isBoundedUnder_ge_prefixCardIcc_div A) (isCoboundedUnder_ge_prefixCardIcc_div A)
    rw [hdiff.limsup_eq, zero_add] at hle
    rwa [show (fun N ↦ f N - g N) + g = f by funext N; simp [f, g]] at hle
  · have hle := liminf_add_le hdiff'.isBoundedUnder_ge hdiff'.isBoundedUnder_le hf_le hf_co
    rw [hdiff'.limsup_eq, zero_add] at hle
    rwa [show (fun N ↦ g N - f N) + f = g by funext N; simp [f, g]] at hle
/-- Empirical interval density `|A ∩ [M, N)| / (N - M)` on `[M, N)`, totalized to `0` if
`N ≤ M`. -/
noncomputable def intervalDensity (A : Set ℕ) (M N : ℕ) : ℝ :=
  if M < N then ((A ∩ Set.Ico M N).ncard : ℝ) / ((N - M : ℕ) : ℝ) else 0
lemma intervalDensity_def (A : Set ℕ) (M N : ℕ) : intervalDensity A M N =
    if M < N then ((A ∩ Set.Ico M N).ncard : ℝ) / ((N - M : ℕ) : ℝ) else 0 := by rfl
lemma intervalDensity_eq_div_of_lt {A : Set ℕ} {M N : ℕ} (h : M < N) :
    intervalDensity A M N = ((A ∩ Set.Ico M N).ncard : ℝ) / ((N - M : ℕ) : ℝ) := by
  simp [intervalDensity_def, h]
@[simp, grind =]
lemma intervalDensity_of_ge {A : Set ℕ} {M N : ℕ} (h : N ≤ M) :
    intervalDensity A M N = 0 := by simp [intervalDensity_def, not_lt_of_ge h]
@[simp, grind =]
lemma intervalDensity_empty (M N : ℕ) : intervalDensity ∅ M N = 0 := by
  rw [intervalDensity_def]; split_ifs <;> simp
/-- Every interval density is nonnegative: `0 ≤ intervalDensity A M N`. -/
theorem intervalDensity_nonneg (A : Set ℕ) (M N : ℕ) : 0 ≤ intervalDensity A M N := by
  rw [intervalDensity_def]; split_ifs <;> positivity
/-- Every interval density is at most `1`: `intervalDensity A M N ≤ 1`. -/
theorem intervalDensity_le_one (A : Set ℕ) (M N : ℕ) : intervalDensity A M N ≤ 1 := by
  rw [intervalDensity_def]; split_ifs with hMN
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN))]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Ico M N)).trans_eq
      (by rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico])
  · exact zero_le_one
/-- Monotonicity of `Papers.arxiv_2606_07310.intervalDensity` under set inclusion. -/
theorem intervalDensity_mono {A B : Set ℕ} (h : A ⊆ B) (M N : ℕ) :
    intervalDensity A M N ≤ intervalDensity B M N := by
  rw [intervalDensity_def, intervalDensity_def]; split_ifs
  · exact div_le_div_of_nonneg_right (mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ h) ((Set.finite_Ico M N).subset Set.inter_subset_right))
      (Nat.cast_nonneg _)
  · exact le_rfl
lemma intervalDensity_zero_left (A : Set ℕ) (L : ℕ) :
    intervalDensity A 0 L = (Dynamics.prefixCard A L : ℝ) / (L : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [intervalDensity_eq_div_of_lt hL, Nat.sub_zero, Dynamics.prefixCard_def,
      show Set.Ico 0 L = Set.Iio L by ext x; simp]
/-- Upper Banach density `d^*(A) = limsup_{L → ∞} sup_{M ∈ ℕ} |A ∩ [M, M + L)| / L`. -/
noncomputable def upperBanachDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun L : ℕ ↦ ⨆ M : ℕ, intervalDensity A M (M + L)) Filter.atTop
lemma upperBanachDensity_def (A : Set ℕ) : upperBanachDensity A =
    Filter.limsup (fun L : ℕ ↦ ⨆ M : ℕ, intervalDensity A M (M + L)) Filter.atTop := by rfl
/-- Upper-boundedness guard for `⨆ M, intervalDensity A M (M + L)`. -/
theorem bddAbove_range_intervalDensity (A : Set ℕ) (L : ℕ) :
    BddAbove (Set.range fun M : ℕ ↦ intervalDensity A M (M + L)) :=
  ⟨1, by rintro _ ⟨M, rfl⟩; exact intervalDensity_le_one A M (M + L)⟩
/-- Upper-boundedness guard for `Filter.limsup` of `⨆ M, intervalDensity A M (M + L)`. -/
theorem isBoundedUnder_le_sup_intervalDensity (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℕ ↦ ⨆ M : ℕ, intervalDensity A M (M + L)) :=
  Filter.isBoundedUnder_of ⟨1, fun L ↦ ciSup_le fun M ↦ intervalDensity_le_one A M (M + L)⟩
/-- Coboundedness guard for `Filter.limsup` of `⨆ M, intervalDensity A M (M + L)`. -/
theorem isCoboundedUnder_le_sup_intervalDensity (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℕ ↦ ⨆ M : ℕ, intervalDensity A M (M + L)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun L ↦
    le_ciSup_of_le (bddAbove_range_intervalDensity A L) 0 (intervalDensity_nonneg A 0 (0 + L))
/-- Upper Banach density is nonnegative: `0 ≤ upperBanachDensity A`. -/
theorem upperBanachDensity_nonneg (A : Set ℕ) : 0 ≤ upperBanachDensity A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun L ↦
    le_ciSup_of_le (bddAbove_range_intervalDensity A L) 0 (intervalDensity_nonneg A 0 (0 + L)))
    (isBoundedUnder_le_sup_intervalDensity A)
/-- Upper Banach density is at most `1`: `upperBanachDensity A ≤ 1`. -/
theorem upperBanachDensity_le_one (A : Set ℕ) : upperBanachDensity A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_sup_intervalDensity A)
    (Filter.Eventually.of_forall fun L ↦ ciSup_le fun M ↦ intervalDensity_le_one A M (M + L))
/-- Monotonicity of `Papers.arxiv_2606_07310.upperBanachDensity` under set inclusion. -/
theorem upperBanachDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    upperBanachDensity A ≤ upperBanachDensity B :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L ↦
    ciSup_mono (bddAbove_range_intervalDensity B L) fun M ↦ intervalDensity_mono h M (M + L))
    (isCoboundedUnder_le_sup_intervalDensity A) (isBoundedUnder_le_sup_intervalDensity B)
/-- Upper natural density never exceeds upper Banach density. -/
theorem upperNaturalDensity_le_upperBanachDensity (A : Set ℕ) :
    Dynamics.upperNaturalDensity A ≤ upperBanachDensity A := by
  rw [Dynamics.upperNaturalDensity_eq_limsup_prefixCard, upperBanachDensity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L ↦ ?_)
    (Dynamics.isCoboundedUnder_prefixCard_div A) (isBoundedUnder_le_sup_intervalDensity A)
  have h0 := le_ciSup (bddAbove_range_intervalDensity A L) 0
  rwa [zero_add, intervalDensity_zero_left] at h0
end Densities

/-! ### Part 3: Finite Schnirelmann density, cyclic shifts, and block concatenation -/

section FiniteSchnirelmann

/-- Finite Schnirelmann density `σ_N(A) = min_{1 ≤ k ≤ N} |A ∩ [0, k)| / k` on `[0, N)`,
totalized to `0` at `N = 0`. -/
noncomputable def finiteSchnirelmannDensity (N : ℕ) (A : Set ℕ) : ℝ :=
  if hN : 0 < N then (Finset.Icc 1 N).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    (fun k ↦ (Dynamics.prefixCard A k : ℝ) / (k : ℝ)) else 0
lemma finiteSchnirelmannDensity_def (N : ℕ) (A : Set ℕ) :
    finiteSchnirelmannDensity N A = if hN : 0 < N then
      (Finset.Icc 1 N).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
        (fun k ↦ (Dynamics.prefixCard A k : ℝ) / (k : ℝ)) else 0 := by rfl
@[simp, grind =]
lemma finiteSchnirelmannDensity_zero (A : Set ℕ) : finiteSchnirelmannDensity 0 A = 0 := by
  simp [finiteSchnirelmannDensity_def]

/-- Finite Schnirelmann density is nonnegative: `0 ≤ finiteSchnirelmannDensity N A`. -/
theorem finiteSchnirelmannDensity_nonneg (N : ℕ) (A : Set ℕ) :
    0 ≤ finiteSchnirelmannDensity N A := by
  rw [finiteSchnirelmannDensity_def]; split_ifs
  · exact Finset.le_inf' _ _ fun k _ ↦ Dynamics.prefixCard_div_nonneg A k
  · exact le_rfl
/-- Finite Schnirelmann density is at most `1`: `finiteSchnirelmannDensity N A ≤ 1`. -/
theorem finiteSchnirelmannDensity_le_one (N : ℕ) (A : Set ℕ) :
    finiteSchnirelmannDensity N A ≤ 1 := by
  rw [finiteSchnirelmannDensity_def]; split_ifs with hN
  · exact (Finset.inf'_le (fun k ↦ (Dynamics.prefixCard A k : ℝ) / (k : ℝ))
      (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).trans (Dynamics.prefixCard_div_le_one A 1)
  · exact zero_le_one
/-- Characterization of `α ≤ finiteSchnirelmannDensity N A` for `0 < N`. -/
theorem le_finiteSchnirelmannDensity_iff {N : ℕ} (hN : 0 < N) {A : Set ℕ} {α : ℝ} :
    α ≤ finiteSchnirelmannDensity N A ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ N → α ≤ (Dynamics.prefixCard A k : ℝ) / (k : ℝ) := by
  simp only [finiteSchnirelmannDensity_def, hN, ↓reduceDIte]
  exact ⟨fun h k hk1 hkN ↦ h.trans (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)),
    fun h ↦ Finset.le_inf' _ _ fun k hk ↦ h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩
/-- For every `k ≤ N`, `finiteSchnirelmannDensity N A * k ≤ |A ∩ [0, k)|`. -/
theorem finiteSchnirelmannDensity_mul_le_prefixCard {N k : ℕ} (hk : k ≤ N) (A : Set ℕ) :
    finiteSchnirelmannDensity N A * (k : ℝ) ≤ (Dynamics.prefixCard A k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · exact (le_div_iff₀ (Nat.cast_pos.mpr hkpos)).mp
      ((le_finiteSchnirelmannDensity_iff (lt_of_lt_of_le hkpos hk) (A := A)).mp le_rfl k hkpos hk)
/-- Monotonicity of `Papers.arxiv_2606_07310.finiteSchnirelmannDensity` under set inclusion. -/
theorem finiteSchnirelmannDensity_mono {N : ℕ} {A B : Set ℕ} (h : A ⊆ B) :
    finiteSchnirelmannDensity N A ≤ finiteSchnirelmannDensity N B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [le_finiteSchnirelmannDensity_iff hN]; intro k hk1 hkN
    exact ((le_finiteSchnirelmannDensity_iff hN (A := A)).mp le_rfl k hk1 hkN).trans
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Dynamics.prefixCard_mono h k)) (Nat.cast_nonneg k))
/-- Finite Schnirelmann density on `[0, N)` depends only on `A ∩ Set.Iio N`. -/
theorem finiteSchnirelmannDensity_congr_inter_Iio {N : ℕ} {A B : Set ℕ}
    (h : A ∩ Set.Iio N = B ∩ Set.Iio N) :
    finiteSchnirelmannDensity N A = finiteSchnirelmannDensity N B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hcard : ∀ k ≤ N, Dynamics.prefixCard A k = Dynamics.prefixCard B k := fun k hkN ↦ by
      have hsub : Set.Iio k ⊆ Set.Iio N := Set.Iio_subset_Iio hkN
      rw [Dynamics.prefixCard_def, Dynamics.prefixCard_def,
        ← Set.inter_eq_self_of_subset_right hsub, ← Set.inter_assoc, h, Set.inter_assoc,
        Set.inter_eq_self_of_subset_right hsub]
    refine le_antisymm ?_ ?_ <;> rw [le_finiteSchnirelmannDensity_iff hN] <;> intro k hk1 hkN
    · rw [← hcard k hkN]; exact (le_finiteSchnirelmannDensity_iff hN (A := A)).mp le_rfl k hk1 hkN
    · rw [hcard k hkN]; exact (le_finiteSchnirelmannDensity_iff hN (A := B)).mp le_rfl k hk1 hkN

/-- Cyclic modular shift `{x < N | (x + t) % N ∈ A}` of `A` inside `[0, N)`. -/
def shiftedModSet (N t : ℕ) (A : Set ℕ) : Set ℕ := {x : ℕ | x < N ∧ (x + t) % N ∈ A}
lemma shiftedModSet_def (N t : ℕ) (A : Set ℕ) :
    shiftedModSet N t A = {x : ℕ | x < N ∧ (x + t) % N ∈ A} := by rfl
@[simp, grind =]
lemma mem_shiftedModSet_iff {N t : ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ shiftedModSet N t A ↔ x < N ∧ (x + t) % N ∈ A := by exact Iff.rfl

private lemma prefixCard_add_of_congr (a r : ℕ) (S A B : Set ℕ)
    (h1 : ∀ x < a, x ∈ S ↔ x ∈ A) (h2 : ∀ z < r, a + z ∈ S ↔ z ∈ B) :
    Dynamics.prefixCard S (a + r) = Dynamics.prefixCard A a + Dynamics.prefixCard B r := by
  classical
  rw [Dynamics.prefixCard_eq_card_filter, Dynamics.prefixCard_eq_card_filter,
    Dynamics.prefixCard_eq_card_filter]
  have hdisj : Disjoint ((Finset.range a).filter (· ∈ A))
      (((Finset.range r).filter (· ∈ B)).image (fun z ↦ a + z)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter, Finset.mem_range] at hx1
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx2; omega
  have hunion : ((Finset.range a).filter (· ∈ A)) ∪
      (((Finset.range r).filter (· ∈ B)).image (fun z ↦ a + z)) =
      (Finset.range (a + r)).filter (· ∈ S) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨?_, fun ⟨hx, hxS⟩ ↦ ?_⟩
    · rintro (⟨hx, hxA⟩ | ⟨z, ⟨hz, hzB⟩, rfl⟩)
      · exact ⟨by omega, (h1 x hx).mpr hxA⟩
      · exact ⟨by omega, (h2 z hz).mpr hzB⟩
    · rcases lt_or_ge x a with hxa | hax
      · exact Or.inl ⟨hxa, (h1 x hxa).mp hxS⟩
      · exact Or.inr ⟨x - a, ⟨by omega, (h2 (x - a) (by omega)).mp
          (by rwa [Nat.add_sub_cancel' hax])⟩, Nat.add_sub_cancel' hax⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_right_injective a)]

private lemma prefixCard_shiftedModSet_of_add_le {N t k : ℕ} (htk : t + k ≤ N) (A : Set ℕ) :
    Dynamics.prefixCard (shiftedModSet N t A) k + Dynamics.prefixCard A t =
      Dynamics.prefixCard A (t + k) := by
  have h2 : ∀ z < k, t + z ∈ A ↔ z ∈ shiftedModSet N t A := fun z hz ↦ by
    rw [mem_shiftedModSet_iff, Nat.mod_eq_of_lt (by omega : z + t < N), add_comm t z]
    exact ⟨fun hzA ↦ ⟨by omega, hzA⟩, And.right⟩
  rw [add_comm, prefixCard_add_of_congr t k A A (shiftedModSet N t A) (fun _ _ ↦ Iff.rfl) h2]

private lemma prefixCard_shiftedModSet_of_lt_add {N t k : ℕ} (ht : t < N) (hk : k ≤ N)
    (hgt : N < t + k) (A : Set ℕ) :
    Dynamics.prefixCard (shiftedModSet N t A) k + Dynamics.prefixCard A t =
      Dynamics.prefixCard A N + Dynamics.prefixCard A (t + k - N) := by
  have hleft : Dynamics.prefixCard (shiftedModSet N t A) (N - t + (t + k - N)) =
      Dynamics.prefixCard (shiftedModSet N t A) (N - t) + Dynamics.prefixCard A (t + k - N) := by
    refine prefixCard_add_of_congr (N - t) (t + k - N) _ _ A (fun _ _ ↦ Iff.rfl) fun z hz ↦ ?_
    rw [mem_shiftedModSet_iff, show (N - t + z + t) % N = z from by
      calc (N - t + z + t) % N = (z + N) % N := by congr 1; omega
        _ = z % N := Nat.add_mod_right z N
        _ = z := Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun ⟨_, hzA⟩ ↦ hzA, fun hzA ↦ ⟨by omega, hzA⟩⟩
  rw [show N - t + (t + k - N) = k by omega] at hleft
  have hsum := prefixCard_shiftedModSet_of_add_le (N := N) (t := t) (k := N - t) (by omega) A
  rw [Nat.add_sub_cancel' ht.le] at hsum; omega

/-- Cyclic shifting preserves the total prefix count on `[0, N)`. -/
theorem prefixCard_shiftedModSet_self {N t : ℕ} (hN : 0 < N) (A : Set ℕ) :
    Dynamics.prefixCard (shiftedModSet N t A) N = Dynamics.prefixCard A N := by
  rw [show shiftedModSet N t A = shiftedModSet N (t % N) A by ext x; simp [Nat.add_mod_mod]]
  rcases Nat.eq_zero_or_pos (t % N) with h0 | _
  · rw [h0, Dynamics.prefixCard_def, Dynamics.prefixCard_def]; congr 1; ext x
    simp only [Set.mem_inter_iff, mem_shiftedModSet_iff, Set.mem_Iio, add_zero]
    exact ⟨fun ⟨⟨_, hxA⟩, hxN⟩ ↦ ⟨by rwa [Nat.mod_eq_of_lt hxN] at hxA, hxN⟩,
      fun ⟨hxA, hxN⟩ ↦ ⟨⟨hxN, by rwa [Nat.mod_eq_of_lt hxN]⟩, hxN⟩⟩
  · have h := prefixCard_shiftedModSet_of_lt_add (Nat.mod_lt t hN) le_rfl (by omega) A
    rw [Nat.add_sub_cancel] at h; omega

/-- **Discrete Raney cyclic-shift lemma**: if `0 < N` and `α * N ≤ |A ∩ [0, N)|`, then there is
a cyclic shift `t < N` such that `α ≤ finiteSchnirelmannDensity N (shiftedModSet N t A)`. -/
theorem exists_shift_le_finiteSchnirelmannDensity {N : ℕ} (hN : 0 < N) {A : Set ℕ} {α : ℝ}
    (hA : α * (N : ℝ) ≤ (Dynamics.prefixCard A N : ℝ)) :
    ∃ t < N, α ≤ finiteSchnirelmannDensity N (shiftedModSet N t A) := by
  let P : ℕ → ℝ := fun m ↦ (Dynamics.prefixCard A m : ℝ) - α * (m : ℝ)
  obtain ⟨t, ht_mem, ht_min⟩ :=
    Finset.exists_min_image (Finset.range N) P ⟨0, Finset.mem_range.mpr hN⟩
  have ht_lt : t < N := Finset.mem_range.mp ht_mem
  have hPN : 0 ≤ P N := sub_nonneg.mpr hA
  refine ⟨t, ht_lt, (le_finiteSchnirelmannDensity_iff hN).mpr fun k hk1 hkN ↦ ?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]
  rcases le_or_gt (t + k) N with htk | hgt
  · have hPm : P t ≤ P (t + k) := (eq_or_lt_of_le htk).elim
      (fun heq ↦ (ht_min 0 (Finset.mem_range.mpr hN)).trans (by simpa [P, heq] using hPN))
      (fun hlt ↦ ht_min (t + k) (Finset.mem_range.mpr hlt))
    have hcard : (Dynamics.prefixCard (shiftedModSet N t A) k : ℝ) +
        (Dynamics.prefixCard A t : ℝ) = (Dynamics.prefixCard A (t + k) : ℝ) := by
      exact_mod_cast prefixCard_shiftedModSet_of_add_le htk A
    dsimp only [P] at hPm; push_cast at hPm; linarith
  · have hPm : P t ≤ P (t + k - N) := ht_min (t + k - N) (Finset.mem_range.mpr (by omega))
    have hcard : (Dynamics.prefixCard (shiftedModSet N t A) k : ℝ) +
        (Dynamics.prefixCard A t : ℝ) = (Dynamics.prefixCard A N : ℝ) +
          (Dynamics.prefixCard A (t + k - N) : ℝ) := by
      exact_mod_cast prefixCard_shiftedModSet_of_lt_add ht_lt hkN hgt A
    dsimp only [P] at hPm hPN
    rw [show ((t + k - N : ℕ) : ℝ) = (t : ℝ) + (k : ℝ) - (N : ℝ) by
      rw [Nat.cast_sub hgt.le, Nat.cast_add]] at hPm
    linarith

/-- Finite concatenation `(A ∩ [0, N₁)) ∪ (B + N₁)` of `A` on `[0, N₁)` followed by `B` shifted
by `N₁`. -/
def concatSet (N₁ : ℕ) (A B : Set ℕ) : Set ℕ := (A ∩ Set.Iio N₁) ∪ (· + N₁) '' B
lemma concatSet_def (N₁ : ℕ) (A B : Set ℕ) :
    concatSet N₁ A B = (A ∩ Set.Iio N₁) ∪ (· + N₁) '' B := by rfl
@[simp, grind =]
lemma mem_concatSet_iff {N₁ : ℕ} {A B : Set ℕ} {x : ℕ} :
    x ∈ concatSet N₁ A B ↔ (x ∈ A ∧ x < N₁) ∨ (N₁ ≤ x ∧ x - N₁ ∈ B) := by
  simp only [concatSet_def, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_image]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨y, hy, hyx⟩ ↦
      Or.inr ⟨hyx ▸ Nat.le_add_left N₁ y, by subst hyx; simpa⟩,
    fun h ↦ h.elim Or.inl fun ⟨hx, hxB⟩ ↦ Or.inr ⟨x - N₁, hxB, Nat.sub_add_cancel hx⟩⟩

/-- Prefix count of `concatSet N₁ A B` at any `k ≤ N₁`. -/
theorem prefixCard_concatSet_of_le {N₁ k : ℕ} (hk : k ≤ N₁) (A B : Set ℕ) :
    Dynamics.prefixCard (concatSet N₁ A B) k = Dynamics.prefixCard A k := by
  have heq : concatSet N₁ A B ∩ Set.Iio k = A ∩ Set.Iio k := by
    ext x; simp only [Set.mem_inter_iff, mem_concatSet_iff, Set.mem_Iio]
    exact ⟨fun ⟨h, hxk⟩ ↦ ⟨h.elim And.left (fun ⟨hN, _⟩ ↦ by omega), hxk⟩,
      fun ⟨hxA, hxk⟩ ↦ ⟨Or.inl ⟨hxA, lt_of_lt_of_le hxk hk⟩, hxk⟩⟩
  rw [Dynamics.prefixCard_def, Dynamics.prefixCard_def, heq]

/-- Prefix count of `concatSet N₁ A B` at any `k > N₁`. -/
theorem prefixCard_concatSet_of_gt {N₁ k : ℕ} (hk : N₁ < k) (A B : Set ℕ) :
    Dynamics.prefixCard (concatSet N₁ A B) k =
      Dynamics.prefixCard A N₁ + Dynamics.prefixCard B (k - N₁) := by
  have h1 : ∀ x < N₁, x ∈ concatSet N₁ A B ↔ x ∈ A := fun x hx ↦ by
    simp only [mem_concatSet_iff, hx, and_true]
    exact ⟨fun h ↦ h.elim id (fun h ↦ by omega), Or.inl⟩
  have h2 : ∀ z < k - N₁, N₁ + z ∈ concatSet N₁ A B ↔ z ∈ B := fun z _ ↦ by
    simp only [mem_concatSet_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ by omega) (fun ⟨_, hz⟩ ↦ by
      simpa only [Nat.add_sub_cancel_left] using hz),
      fun hz ↦ Or.inr ⟨Nat.le_add_right N₁ z, by simpa⟩⟩
  simpa only [Nat.add_sub_cancel' hk.le] using
    prefixCard_add_of_congr N₁ (k - N₁) (concatSet N₁ A B) A B h1 h2

/-- Lower bound preservation for finite Schnirelmann density under `concatSet`. -/
theorem le_finiteSchnirelmannDensity_concatSet {N₁ N₂ : ℕ} {A B : Set ℕ} {α : ℝ}
    (hA : α ≤ finiteSchnirelmannDensity N₁ A) (hB : α ≤ finiteSchnirelmannDensity N₂ B) :
    α ≤ finiteSchnirelmannDensity (N₁ + N₂) (concatSet N₁ A B) := by
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · exact (by simpa using hA : α ≤ 0).trans (finiteSchnirelmannDensity_nonneg _ _)
  rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
  · exact (by simpa using hB : α ≤ 0).trans (finiteSchnirelmannDensity_nonneg _ _)
  rw [le_finiteSchnirelmannDensity_iff (Nat.add_pos_left hN₁ N₂)]
  intro k hk1 hkN; rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]
  rcases le_or_gt k N₁ with hk_le | hk_gt
  · rw [prefixCard_concatSet_of_le hk_le]
    exact (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k)).trans
      (finiteSchnirelmannDensity_mul_le_prefixCard hk_le A)
  · rw [prefixCard_concatSet_of_gt hk_gt, Nat.cast_add]
    have h1 := (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg N₁)).trans
      (finiteSchnirelmannDensity_mul_le_prefixCard le_rfl A)
    have h2 := (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (k - N₁))).trans
      (finiteSchnirelmannDensity_mul_le_prefixCard (by omega) B)
    rw [show (k : ℝ) = (N₁ : ℝ) + ((k - N₁ : ℕ) : ℝ) by rw [Nat.cast_sub hk_gt.le]; ring, mul_add]
    exact add_le_add h1 h2
/-- Cumulative length `∑ i ∈ Finset.range k, len i` of the first `k` blocks. -/
def prefixLen (len : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, len i
lemma prefixLen_def (len : ℕ → ℕ) (k : ℕ) :
    prefixLen len k = ∑ i ∈ Finset.range k, len i := by rfl
@[simp, grind =]
lemma prefixLen_zero (len : ℕ → ℕ) : prefixLen len 0 = 0 := by simp [prefixLen_def]
@[simp, grind =]
lemma prefixLen_succ (len : ℕ → ℕ) (k : ℕ) :
    prefixLen len (k + 1) = prefixLen len k + len k := by
  simp [prefixLen_def, Finset.sum_range_succ]
lemma prefixLen_mono (len : ℕ → ℕ) : Monotone (prefixLen len) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)
lemma prefixLen_strictMono {len : ℕ → ℕ} (hlen : ∀ i, 0 < len i) : StrictMono (prefixLen len) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [prefixLen_succ]; exact Nat.lt_add_of_pos_right (hlen k)
lemma tendsto_prefixLen_atTop {len : ℕ → ℕ} (hlen : ∀ i, 0 < len i) :
    Filter.Tendsto (prefixLen len) Filter.atTop Filter.atTop :=
  (prefixLen_strictMono hlen).tendsto_atTop
/-- Infinite block concatenation `⋃ i, (block i ∩ [0, len i)) + prefixLen len i`. -/
def concatBlocks (len : ℕ → ℕ) (block : ℕ → Set ℕ) : Set ℕ :=
  ⋃ i : ℕ, (· + prefixLen len i) '' (block i ∩ Set.Iio (len i))
lemma concatBlocks_def (len : ℕ → ℕ) (block : ℕ → Set ℕ) :
    concatBlocks len block = ⋃ i : ℕ, (· + prefixLen len i) '' (block i ∩ Set.Iio (len i)) := by rfl
@[simp, grind =]
lemma mem_concatBlocks_iff {len : ℕ → ℕ} {block : ℕ → Set ℕ} {x : ℕ} :
    x ∈ concatBlocks len block ↔ ∃ i : ℕ, prefixLen len i ≤ x ∧ x - prefixLen len i < len i ∧
        x - prefixLen len i ∈ block i := by
  simp only [concatBlocks_def, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff, Set.mem_Iio]
  exact ⟨fun ⟨i, y, ⟨hb, hl⟩, hyx⟩ ↦ ⟨i, hyx ▸ Nat.le_add_left _ _, by subst hyx; simpa,
      by subst hyx; simpa⟩,
    fun ⟨i, hle, hlt, hb⟩ ↦ ⟨i, x - prefixLen len i, ⟨hb, hlt⟩, Nat.sub_add_cancel hle⟩⟩
lemma prefixLen_add_mem_concatBlocks_iff {len : ℕ → ℕ} {block : ℕ → Set ℕ} {i r : ℕ}
    (hr : r < len i) : prefixLen len i + r ∈ concatBlocks len block ↔ r ∈ block i := by
  rw [mem_concatBlocks_iff]; constructor
  · rintro ⟨j, hjle, hjlt, hjb⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hle1 := prefixLen_mono len hji; rw [prefixLen_succ] at hle1; omega
    · simpa only [Nat.add_sub_cancel_left] using hjb
    · have hle2 := prefixLen_mono len hij; rw [prefixLen_succ] at hle2; omega
  · intro hrb; refine ⟨i, Nat.le_add_right _ _, ?_, ?_⟩ <;> simpa only [Nat.add_sub_cancel_left]
lemma prefixCard_concatBlocks_prefixLen_add (len : ℕ → ℕ) (block : ℕ → Set ℕ) {k r : ℕ}
    (hr : r ≤ len k) :
    Dynamics.prefixCard (concatBlocks len block) (prefixLen len k + r) =
      Dynamics.prefixCard (concatBlocks len block) (prefixLen len k) +
        Dynamics.prefixCard (block k) r :=
  prefixCard_add_of_congr (prefixLen len k) r _ _ (block k) (fun _ _ ↦ Iff.rfl)
    fun _ hz ↦ prefixLen_add_mem_concatBlocks_iff (lt_of_lt_of_le hz hr)
/-- Prefix count of `concatBlocks len block` at the block boundary `prefixLen len k`. -/
theorem prefixCard_concatBlocks_prefixLen (len : ℕ → ℕ) (block : ℕ → Set ℕ) (k : ℕ) :
    Dynamics.prefixCard (concatBlocks len block) (prefixLen len k) =
      ∑ i ∈ Finset.range k, Dynamics.prefixCard (block i) (len i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixLen_succ, prefixCard_concatBlocks_prefixLen_add len block le_rfl, ih,
      Finset.sum_range_succ]
private lemma exists_prefixLen_interval {len : ℕ → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ}
    (hn : 0 < n) : ∃ k : ℕ, prefixLen len k < n ∧ n ≤ prefixLen len (k + 1) := by
  classical
  have hex : ∃ m : ℕ, n ≤ prefixLen len (m + 1) := by
    obtain ⟨M, hM⟩ := ((tendsto_prefixLen_atTop hlen).eventually_ge_atTop n).exists
    exact ⟨M, hM.trans (prefixLen_mono len (Nat.le_succ M))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, prefixLen_zero]; exact hn
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos zero_lt_one)
    have hk_eq : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hk_eq] at hmin; exact lt_of_not_ge hmin

/-- **Density-1 block concatenation theorem**: if all block lengths are positive and each
`block i` has finite Schnirelmann density at least `c i` with `c i → 1`, then `concatBlocks len
block` has lower asymptotic density `1`. -/
theorem lowerAsymptoticDensity_concatBlocks_eq_one {len : ℕ → ℕ} (hlen : ∀ i, 0 < len i)
    (block : ℕ → Set ℕ) {c : ℕ → ℝ}
    (hc : ∀ i, c i ≤ finiteSchnirelmannDensity (len i) (block i))
    (hlim : Filter.Tendsto c Filter.atTop (𝓝 1)) :
    ProbabilityTheory.lowerAsymptoticDensity (concatBlocks len block) = 1 := by
  refine le_antisymm (ProbabilityTheory.lowerAsymptoticDensity_le_one _) ?_
  by_contra! hlt
  let b : ℝ := (1 + ProbabilityTheory.lowerAsymptoticDensity (concatBlocks len block)) / 2
  have hb : b < 1 := by dsimp [b]; linarith
  suffices hle : b ≤ ProbabilityTheory.lowerAsymptoticDensity (concatBlocks len block) by
    dsimp [b] at hle; linarith
  rw [lowerAsymptoticDensity_eq_liminf_prefixCard]
  refine Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop
    (Dynamics.prefixCard_div_le_one (concatBlocks len block))) ?_
  let ε : ℝ := min ((1 - b) / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hb)) zero_lt_one
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Ici_mem_nhds (sub_lt_self 1 hε_pos)))
  obtain ⟨M, hM⟩ := exists_nat_gt ((prefixLen len K : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨max (prefixLen len K + 1) M, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hnK : prefixLen len K < n := by omega
  obtain ⟨k, hkn, hnk⟩ := exists_prefixLen_interval hlen hn_pos
  have hk_ge_K : K ≤ k := by
    by_contra! hlt_k
    have hle_k := prefixLen_mono len (Nat.succ_le_of_lt hlt_k)
    rw [Nat.succ_eq_add_one] at hle_k; omega
  let r := n - prefixLen len k
  have hr_le : r ≤ len k := by rw [prefixLen_succ] at hnk; omega
  have hcard_eq : Dynamics.prefixCard (concatBlocks len block) n =
      (∑ i ∈ Finset.range k, Dynamics.prefixCard (block i) (len i)) +
        Dynamics.prefixCard (block k) r := by
    rw [show n = prefixLen len k + r from (Nat.add_sub_cancel' hkn.le).symm,
      prefixCard_concatBlocks_prefixLen_add len block hr_le, prefixCard_concatBlocks_prefixLen]
  have hlen_Ico : ∑ i ∈ Finset.Ico K k, len i = prefixLen len k - prefixLen len K := by
    have hsum := Finset.sum_range_add_sum_Ico len hk_ge_K
    rw [← prefixLen_def, ← prefixLen_def] at hsum; omega
  have hsum_Ico : (1 - ε) * ((prefixLen len k - prefixLen len K : ℕ) : ℝ) ≤
      ((∑ i ∈ Finset.Ico K k, Dynamics.prefixCard (block i) (len i) : ℕ) : ℝ) := by
    rw [← hlen_Ico, Nat.cast_sum, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun i hi ↦ (mul_le_mul_of_nonneg_right
      ((hK i (Finset.mem_Ico.mp hi).1).trans (hc i)) (Nat.cast_nonneg _)).trans
      (finiteSchnirelmannDensity_mul_le_prefixCard le_rfl (block i))
  have htail : (1 - ε) * (r : ℝ) ≤ (Dynamics.prefixCard (block k) r : ℝ) :=
    (mul_le_mul_of_nonneg_right ((hK k hk_ge_K).trans (hc k)) (Nat.cast_nonneg _)).trans
      (finiteSchnirelmannDensity_mul_le_prefixCard hr_le (block k))
  have hlow_real : (1 - ε) * ((n : ℝ) - (prefixLen len K : ℝ)) ≤
      (Dynamics.prefixCard (concatBlocks len block) n : ℝ) := by
    have hle_nat : (∑ i ∈ Finset.Ico K k, Dynamics.prefixCard (block i) (len i)) +
        Dynamics.prefixCard (block k) r ≤ Dynamics.prefixCard (concatBlocks len block) n :=
      hcard_eq ▸ Nat.add_le_add_right (Finset.sum_le_sum_of_subset
        fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) _
    have hleK := prefixLen_mono len hk_ge_K
    rw [← Nat.cast_sub hnK.le, show ((n - prefixLen len K : ℕ) : ℝ) =
        ((prefixLen len k - prefixLen len K : ℕ) : ℝ) + (r : ℝ) by
      rw [show n - prefixLen len K = (prefixLen len k - prefixLen len K) + r by omega,
        Nat.cast_add], mul_add]
    exact (add_le_add hsum_Ico htail).trans (by exact_mod_cast hle_nat)
  have hdiv_K : (prefixLen len K : ℝ) ≤ ε * (n : ℝ) := by
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    nlinarith [(div_lt_iff₀ hε_pos).mp (hM.trans_le hMn)]
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr (min_le_right _ _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
  have hlin : b * (n : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left ((1 - b) / 2) 1]) (Nat.cast_nonneg n)
  nlinarith

end FiniteSchnirelmann

/-! ### Part 4: Binary words and shift avoidance -/

section WordsAndShifts

/-- Support `{i < w.length | w[i] = true}` of a binary word `w : List Bool`. -/
def wordSupport (w : List Bool) : Set ℕ := {i : ℕ | ∃ hi : i < w.length, w[i] = true}
lemma wordSupport_def (w : List Bool) :
    wordSupport w = {i : ℕ | ∃ hi : i < w.length, w[i] = true} := by rfl
@[simp, grind =]
lemma mem_wordSupport_iff {w : List Bool} {i : ℕ} :
    i ∈ wordSupport w ↔ ∃ hi : i < w.length, w[i] = true := by exact Iff.rfl
@[simp, grind =]
lemma wordSupport_nil : wordSupport [] = ∅ := by ext i; simp
@[simp, grind =]
theorem wordSupport_replicate (n : ℕ) (b : Bool) :
    wordSupport (List.replicate n b) = if b then Set.Iio n else ∅ := by ext i; cases b <;> simp

/-- Every index in `wordSupport w` lies in `[0, w.length)`. -/
theorem wordSupport_subset_Iio (w : List Bool) : wordSupport w ⊆ Set.Iio w.length :=
  fun _ ⟨hi, _⟩ ↦ hi

/-- Support of a concatenation `u ++ v` splits as `wordSupport u` union shifted
`wordSupport v`. -/
theorem wordSupport_append (u v : List Bool) :
    wordSupport (u ++ v) = wordSupport u ∪ (· + u.length) '' wordSupport v := by
  ext i; simp only [mem_wordSupport_iff, List.length_append, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hi, hval⟩
    rcases lt_or_ge i u.length with hiu | hiu
    · rw [List.getElem_append_left hiu] at hval; exact Or.inl ⟨hiu, hval⟩
    · rw [List.getElem_append_right hiu] at hval
      exact Or.inr ⟨i - u.length, ⟨by omega, hval⟩, Nat.sub_add_cancel hiu⟩
  · rintro (⟨hi, hval⟩ | ⟨j, ⟨hj, hval⟩, rfl⟩)
    · refine ⟨by omega, ?_⟩; rwa [List.getElem_append_left hi]
    · refine ⟨by omega, ?_⟩
      rw [List.getElem_append_right (Nat.le_add_left _ _)]
      simpa only [Nat.add_sub_cancel] using hval

lemma exists_word_wordSupport_eq (S : Set ℕ) (N : ℕ) :
    ∃ w : List Bool, w.length = N ∧ wordSupport w = S ∩ Set.Iio N := by
  classical
  refine ⟨List.ofFn fun i : Fin N ↦ decide (i.1 ∈ S), by simp, ?_⟩
  ext i; simp only [mem_wordSupport_iff, List.length_ofFn, List.getElem_ofFn, decide_eq_true_eq,
    Set.mem_inter_iff, Set.mem_Iio]
  exact ⟨fun ⟨hi, hiS⟩ ↦ ⟨hiS, hi⟩, fun ⟨hiS, hi⟩ ↦ ⟨hi, hiS⟩⟩

/-- Existence of a modular shift `t < N` placing `(t + p) % N ∈ A` for every `p ∈ P`. -/
def HasModShift (N : ℕ) (P A : Set ℕ) : Prop := ∃ t : ℕ, t < N ∧ ∀ p ∈ P, (t + p) % N ∈ A
lemma hasModShift_def (N : ℕ) (P A : Set ℕ) :
    HasModShift N P A = (∃ t : ℕ, t < N ∧ ∀ p ∈ P, (t + p) % N ∈ A) := by rfl
@[simp, grind =]
lemma hasModShift_iff {N : ℕ} {P A : Set ℕ} :
    HasModShift N P A ↔ ∃ t : ℕ, t < N ∧ ∀ p ∈ P, (t + p) % N ∈ A := by exact Iff.rfl

/-- Existence of an integer shift `t : ℤ` placing `t + p ∈ S` (as natural numbers) for every
`p ∈ P`. -/
def HasIntShift (P S : Set ℕ) : Prop := ∃ t : ℤ, ∀ p ∈ P, ∃ y ∈ S, (y : ℤ) = t + (p : ℤ)
lemma hasIntShift_def (P S : Set ℕ) :
    HasIntShift P S = (∃ t : ℤ, ∀ p ∈ P, ∃ y ∈ S, (y : ℤ) = t + (p : ℤ)) := by rfl
@[simp, grind =]
lemma hasIntShift_iff {P S : Set ℕ} :
    HasIntShift P S ↔ ∃ t : ℤ, ∀ p ∈ P, ∃ y ∈ S, (y : ℤ) = t + (p : ℤ) := by exact Iff.rfl

/-- Modular shift containment is invariant under cyclic shifting `shiftedModSet N s A`. -/
theorem hasModShift_shiftedModSet_iff (N s : ℕ) (P A : Set ℕ) :
    HasModShift N P (shiftedModSet N s A) ↔ HasModShift N P A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  simp only [hasModShift_iff, mem_shiftedModSet_iff]
  constructor
  · rintro ⟨t, _, hmem⟩
    refine ⟨(t + s) % N, Nat.mod_lt _ hN, fun p hp ↦ ?_⟩
    rw [show ((t + s) % N + p) % N = ((t + p) % N + s) % N by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega]
    exact (hmem p hp).2
  · rintro ⟨t, _, hmem⟩
    refine ⟨(t + (N - s % N)) % N, Nat.mod_lt _ hN, fun p hp ↦ ⟨Nat.mod_lt _ hN, ?_⟩⟩
    have hdiv := Nat.div_add_mod s N; have hlt := Nat.mod_lt s hN
    have hmul : N * (1 + s / N) = N + N * (s / N) := by ring
    rw [show (((t + (N - s % N)) % N + p) % N + s) % N = (t + p) % N from by
      calc (((t + (N - s % N)) % N + p) % N + s) % N
          = (((t + (N - s % N)) % N + p) + s) % N := Nat.mod_add_mod _ _ _
        _ = ((t + (N - s % N)) % N + (p + s)) % N := by rw [Nat.add_assoc]
        _ = (t + (N - s % N) + (p + s)) % N := Nat.mod_add_mod _ _ _
        _ = (t + p + N * (1 + s / N)) % N := by congr 1; rw [hmul]; omega
        _ = (t + p) % N := Nat.add_mul_mod_self_left _ _ _]
    exact hmem p hp

/-- Avoiding modular shifts of `P` mod `N` in `A` prevents integer shifts of `P` inside any
subset `S ⊆ (· + k) '' (A ∩ [0, N))`. -/
theorem not_hasIntShift_of_not_hasModShift {N k : ℕ} (hN : 0 < N) {P A S : Set ℕ}
    (hno : ¬ HasModShift N P A) (hS : S ⊆ (· + k) '' (A ∩ Set.Iio N)) :
    ¬ HasIntShift P S := by
  intro ⟨t, ht⟩; apply hno
  let r : ℤ := (t - (k : ℤ)) % (N : ℤ)
  have hN_pos_z : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hN_pos_z.ne'
  have hrN : r < (N : ℤ) := Int.emod_lt_of_pos _ hN_pos_z
  refine ⟨r.toNat, by omega, fun p hp ↦ ?_⟩
  obtain ⟨y, hyS, hy_eq⟩ := ht p hp; obtain ⟨a, ⟨haA, haN⟩, rfl⟩ := hS hyS
  have ha_int : (a : ℤ) = (t - (k : ℤ)) + (p : ℤ) := by push_cast at hy_eq; linarith
  have hmod_eq : (((r.toNat + p) % N : ℕ) : ℤ) = (a : ℤ) := by
    calc (((r.toNat + p) % N : ℕ) : ℤ)
        = ((r.toNat : ℤ) + (p : ℤ)) % (N : ℤ) := by push_cast; rfl
      _ = (r + (p : ℤ)) % (N : ℤ) := by rw [Int.toNat_of_nonneg hr0]
      _ = ((t - (k : ℤ)) + (p : ℤ)) % (N : ℤ) := by simp [r, Int.add_emod]
      _ = (a : ℤ) % (N : ℤ) := by rw [ha_int]
      _ = (a : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg a) (Int.ofNat_lt.mpr haN)
  exact (by exact_mod_cast hmod_eq : (r.toNat + p) % N = a) ▸ haA

end WordsAndShifts

/-! ### Part 5: Subsets of cardinality `⌈α⌉` -/

section SubsetsOfCeilCard

/-- The finset of all subsets of `{1, ..., N}` of cardinality `⌈α⌉`. -/
noncomputable def subsetsOfCeilCard (N : ℕ) (α : ℝ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powersetCard (Nat.ceil α)
lemma subsetsOfCeilCard_def (N : ℕ) (α : ℝ) :
    subsetsOfCeilCard N α = (Finset.Icc 1 N).powersetCard (Nat.ceil α) := by rfl
@[simp, grind =]
lemma mem_subsetsOfCeilCard_iff {N : ℕ} {α : ℝ} {B : Finset ℕ} :
    B ∈ subsetsOfCeilCard N α ↔ B ⊆ Finset.Icc 1 N ∧ B.card = Nat.ceil α :=
  Finset.mem_powersetCard

/-- Cardinality of `subsetsOfCeilCard N α` equals `Nat.choose N ⌈α⌉`. -/
theorem card_subsetsOfCeilCard (N : ℕ) (α : ℝ) :
    (subsetsOfCeilCard N α).card = Nat.choose N (Nat.ceil α) := by
  rw [subsetsOfCeilCard_def, Finset.card_powersetCard, Nat.card_Icc]; simp

/-- Nonemptiness of `subsetsOfCeilCard N α` whenever `α ≤ N`. -/
theorem nonempty_subsetsOfCeilCard {N : ℕ} {α : ℝ} (hα : α ≤ (N : ℝ)) :
    (subsetsOfCeilCard N α).Nonempty := by
  exact Finset.powersetCard_nonempty.mpr (by rw [Nat.card_Icc]; simpa using Nat.ceil_le.mpr hα)

/-- Every member of `subsetsOfCeilCard N α` has cardinality at least `α`. -/
theorem le_card_of_mem_subsetsOfCeilCard {N : ℕ} {α : ℝ} {B : Finset ℕ}
    (hB : B ∈ subsetsOfCeilCard N α) : α ≤ (B.card : ℝ) := by
  rw [(mem_subsetsOfCeilCard_iff.mp hB).2]; exact Nat.le_ceil α

end SubsetsOfCeilCard

/-! ### Part 6: Finite sumset growth functions `phiK` and `phi` -/

section SumsetGrowthFunctions

/-- Maximum over `B₁, ..., B_k ⊆ {1, ..., N}` with `B₁ + ... + B_k ⊆ A` of
`min(|B₁|, ..., |B_k|)`, guarded on `1 ≤ k` (defaulting to `0` at `k = 0`). -/
noncomputable def maxSumsetMinSize (k N : ℕ) (A : Finset ℕ) : ℕ :=
  if 1 ≤ k then sSup {m : ℕ | ∃ B : Fin k → Finset ℕ,
    (∀ i, B i ⊆ Finset.Icc 1 N) ∧ (∑ i : Fin k, B i) ⊆ A ∧ ∀ i, m ≤ (B i).card} else 0
lemma maxSumsetMinSize_def (k N : ℕ) (A : Finset ℕ) : maxSumsetMinSize k N A =
    if 1 ≤ k then sSup {m : ℕ | ∃ B : Fin k → Finset ℕ,
      (∀ i, B i ⊆ Finset.Icc 1 N) ∧ (∑ i : Fin k, B i) ⊆ A ∧ ∀ i, m ≤ (B i).card} else 0 := by rfl
@[simp, grind =]
lemma maxSumsetMinSize_zero_left (N : ℕ) (A : Finset ℕ) : maxSumsetMinSize 0 N A = 0 := by
  simp [maxSumsetMinSize_def]
private lemma maxSumsetMinSize_set_nonempty {k N : ℕ} (hk : 1 ≤ k) (A : Finset ℕ) :
    ({m : ℕ | ∃ B : Fin k → Finset ℕ, (∀ i, B i ⊆ Finset.Icc 1 N) ∧ (∑ i : Fin k, B i) ⊆ A ∧
      ∀ i, m ≤ (B i).card}).Nonempty := by
  refine ⟨0, fun _ ↦ ∅, fun _ ↦ Finset.empty_subset _, ?_, fun _ ↦ Nat.zero_le _⟩
  rw [← Finset.add_sum_erase Finset.univ (fun _ ↦ (∅ : Finset ℕ)) (Finset.mem_univ ⟨0, hk⟩),
    Finset.empty_add]
  exact Finset.empty_subset _
private lemma maxSumsetMinSize_set_bddAbove {k N : ℕ} (hk : 1 ≤ k) (A : Finset ℕ) :
    BddAbove {m : ℕ | ∃ B : Fin k → Finset ℕ, (∀ i, B i ⊆ Finset.Icc 1 N) ∧
      (∑ i : Fin k, B i) ⊆ A ∧ ∀ i, m ≤ (B i).card} := by
  refine ⟨N, fun m ⟨B, hBsub, _, hm⟩ ↦ (hm ⟨0, hk⟩).trans ?_⟩
  have hcard : (B ⟨0, hk⟩).card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (hBsub ⟨0, hk⟩)
  rw [Nat.card_Icc] at hcard; omega
/-- Characterization of `m ≤ maxSumsetMinSize k N A` for `1 ≤ k`. -/
theorem le_maxSumsetMinSize_iff {k N : ℕ} (hk : 1 ≤ k) {A : Finset ℕ} {m : ℕ} :
    m ≤ maxSumsetMinSize k N A ↔ ∃ B : Fin k → Finset ℕ,
      (∀ i, B i ⊆ Finset.Icc 1 N) ∧ (∑ i : Fin k, B i) ⊆ A ∧ ∀ i, m ≤ (B i).card := by
  simp only [maxSumsetMinSize_def, hk, ↓reduceIte]
  refine ⟨fun hm ↦ ?_, fun ⟨B, hBsub, hBsum, hBcard⟩ ↦
      le_csSup (maxSumsetMinSize_set_bddAbove hk A) ⟨B, hBsub, hBsum, hBcard⟩⟩
  obtain ⟨B, hBsub, hBsum, hBcard⟩ :=
    Nat.sSup_mem (maxSumsetMinSize_set_nonempty hk A) (maxSumsetMinSize_set_bddAbove hk A)
  exact ⟨B, hBsub, hBsum, fun i ↦ hm.trans (hBcard i)⟩
/-- Upper bound `maxSumsetMinSize k N A ≤ N`. -/
theorem maxSumsetMinSize_le (k N : ℕ) (A : Finset ℕ) : maxSumsetMinSize k N A ≤ N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨B, hBsub, _, hBcard⟩ := (le_maxSumsetMinSize_iff hk).mp le_rfl
    have hcard : (B ⟨0, hk⟩).card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (hBsub ⟨0, hk⟩)
    rw [Nat.card_Icc] at hcard; exact (hBcard ⟨0, hk⟩).trans (by omega)
/-- Monotonicity of `Papers.arxiv_2606_07310.maxSumsetMinSize` in `A`. -/
theorem maxSumsetMinSize_mono {k N : ℕ} {A A' : Finset ℕ} (h : A ⊆ A') :
    maxSumsetMinSize k N A ≤ maxSumsetMinSize k N A' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨B, hBsub, hBsum, hBcard⟩ := (le_maxSumsetMinSize_iff hk).mp le_rfl
    exact (le_maxSumsetMinSize_iff hk).mpr ⟨B, hBsub, hBsum.trans h, hBcard⟩
/-- Extremal `k`-fold sumset growth function `ϕ_k(δ, N)`: the minimum of `maxSumsetMinSize k N A`
over all `A ⊆ {1, ..., N}` with `|A| ≥ δ N`, guarded by `1 ≤ k ∧ δ ≤ 1`. -/
noncomputable def phiK (k : ℕ) (δ : ℝ) (N : ℕ) : ℕ :=
  if 1 ≤ k ∧ δ ≤ 1 then sInf {m : ℕ | ∃ A ⊆ Finset.Icc 1 N,
    δ * (N : ℝ) ≤ (A.card : ℝ) ∧ maxSumsetMinSize k N A = m} else 0
lemma phiK_def (k : ℕ) (δ : ℝ) (N : ℕ) : phiK k δ N =
    if 1 ≤ k ∧ δ ≤ 1 then sInf {m : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      δ * (N : ℝ) ≤ (A.card : ℝ) ∧ maxSumsetMinSize k N A = m} else 0 := by rfl
@[simp, grind =]
lemma phiK_zero_left (δ : ℝ) (N : ℕ) : phiK 0 δ N = 0 := by simp [phiK_def]
private lemma phiK_Icc_mem (k N : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    maxSumsetMinSize k N (Finset.Icc 1 N) ∈ {m : ℕ | ∃ A ⊆ Finset.Icc 1 N,
        δ * (N : ℝ) ≤ (A.card : ℝ) ∧ maxSumsetMinSize k N A = m} := by
  refine ⟨Finset.Icc 1 N, Finset.Subset.rfl, ?_, rfl⟩
  rw [show (Finset.Icc 1 N).card = N by rw [Nat.card_Icc]; simp]
  exact mul_le_of_le_one_left (Nat.cast_nonneg N) hδ
/-- Characterization of `m ≤ phiK k δ N` under `1 ≤ k` and `δ ≤ 1`. -/
theorem le_phiK_iff {k N : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hδ : δ ≤ 1) {m : ℕ} :
    m ≤ phiK k δ N ↔ ∀ A ⊆ Finset.Icc 1 N, δ * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ B : Fin k → Finset ℕ,
        (∀ i, B i ⊆ Finset.Icc 1 N) ∧ (∑ i : Fin k, B i) ⊆ A ∧ ∀ i, m ≤ (B i).card := by
  simp only [phiK_def, hk, hδ, and_self, ↓reduceIte]
  refine ⟨fun hm A hAsub hAcard ↦ (le_maxSumsetMinSize_iff hk).mp
      (hm.trans (Nat.sInf_le ⟨A, hAsub, hAcard, rfl⟩)), fun hforall ↦ ?_⟩
  refine le_csInf ⟨maxSumsetMinSize k N (Finset.Icc 1 N), phiK_Icc_mem k N hδ⟩ ?_
  rintro x ⟨A, hAsub, hAcard, rfl⟩; exact (le_maxSumsetMinSize_iff hk).mpr (hforall A hAsub hAcard)
/-- Upper bound `phiK k δ N ≤ N`. -/
theorem phiK_le (k : ℕ) (δ : ℝ) (N : ℕ) : phiK k δ N ≤ N := by
  rw [phiK_def]; split_ifs with h
  · exact (Nat.sInf_le (phiK_Icc_mem k N h.2)).trans (maxSumsetMinSize_le k N (Finset.Icc 1 N))
  · exact Nat.zero_le N
@[simp, grind =]
lemma phiK_zero_right (k : ℕ) (δ : ℝ) : phiK k δ 0 = 0 := Nat.eq_zero_of_le_zero (phiK_le k δ 0)
/-- Monotonicity of `Papers.arxiv_2606_07310.phiK` in the density parameter `δ`. -/
theorem phiK_mono_delta {k N : ℕ} {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) :
    phiK k δ₁ N ≤ phiK k δ₂ N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (le_phiK_iff hk h2).mpr fun A hAsub hAcard ↦ (le_phiK_iff hk (h12.trans h2)).mp le_rfl
      A hAsub ((mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg N)).trans hAcard)
/-- Two-summand sumset growth function `ϕ_δ(N) = ϕ_2(δ, N)`. -/
noncomputable def phi (δ : ℝ) (N : ℕ) : ℕ := phiK 2 δ N
lemma phi_def (δ : ℝ) (N : ℕ) : phi δ N = phiK 2 δ N := by rfl
@[simp, grind =]
lemma phi_zero (δ : ℝ) : phi δ 0 = 0 := by rw [phi_def, phiK_zero_right]
/-- Upper bound `phi δ N ≤ N`. -/
theorem phi_le (δ : ℝ) (N : ℕ) : phi δ N ≤ N := by rw [phi_def]; exact phiK_le 2 δ N
/-- Monotonicity of `Papers.arxiv_2606_07310.phi` in the density parameter `δ`. -/
theorem phi_mono {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) (N : ℕ) : phi δ₁ N ≤ phi δ₂ N := by
  rw [phi_def, phi_def]; exact phiK_mono_delta h12 h2
/-- Characterization of `m ≤ phi δ N` for `δ ≤ 1`, bridging to `Set` pointwise sumsets
`((B : Set ℕ) + (C : Set ℕ)) ⊆ (A : Set ℕ)`. -/
theorem le_phi_iff {N : ℕ} {δ : ℝ} (hδ : δ ≤ 1) {m : ℕ} :
    m ≤ phi δ N ↔
      ∀ A ⊆ Finset.Icc 1 N, δ * (N : ℝ) ≤ (A.card : ℝ) →
        ∃ B C : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ C ⊆ Finset.Icc 1 N ∧
          ((B : Set ℕ) + (C : Set ℕ)) ⊆ (A : Set ℕ) ∧ m ≤ B.card ∧ m ≤ C.card := by
  rw [phi_def, le_phiK_iff (by decide : 1 ≤ 2) hδ]
  constructor
  · intro h A hAsub hAcard
    obtain ⟨B, hBsub, hBsum, hBcard⟩ := h A hAsub hAcard
    refine ⟨B 0, B 1, hBsub 0, hBsub 1, ?_, hBcard 0, hBcard 1⟩
    rw [Fin.sum_univ_two] at hBsum; simpa only [Finset.coe_add] using Finset.coe_subset.mpr hBsum
  · intro h A hAsub hAcard
    obtain ⟨B, C, hBsub, hCsub, hsum, hmB, hmC⟩ := h A hAsub hAcard
    refine ⟨![B, C], fun i ↦ by fin_cases i <;> simpa, ?_, fun i ↦ by fin_cases i <;> simpa⟩
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Finset.coe_subset.mp (by simpa only [Finset.coe_add] using hsum)
end SumsetGrowthFunctions

/-! ### Part 7: Questions and conjectures -/

section QuestionsAndConjectures
/-- Kra–Moreira–Richter–Robertson infinite sumset growth question at lower density `δ`. -/
def InfiniteDensityQuestion (δ : ℝ) : Prop :=
  ∃ H : ℕ → ℕ, Monotone H ∧ Filter.Tendsto H Filter.atTop Filter.atTop ∧
    ∀ A : Set ℕ, A ⊆ Set.Ici 1 → δ ≤ ProbabilityTheory.lowerAsymptoticDensity A →
      ∃ B C : Set ℕ, B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧ (B : Set ℕ) + (C : Set ℕ) ⊆ A ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          H N ≤ min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N)
lemma infiniteDensityQuestion_def (δ : ℝ) : InfiniteDensityQuestion δ =
    (∃ H : ℕ → ℕ, Monotone H ∧ Filter.Tendsto H Filter.atTop Filter.atTop ∧
      ∀ A : Set ℕ, A ⊆ Set.Ici 1 → δ ≤ ProbabilityTheory.lowerAsymptoticDensity A →
        ∃ B C : Set ℕ, B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧ (B : Set ℕ) + (C : Set ℕ) ⊆ A ∧
          ∀ᶠ N : ℕ in Filter.atTop,
            H N ≤ min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N)) := by rfl
@[simp, grind =]
lemma infiniteDensityQuestion_iff {δ : ℝ} : InfiniteDensityQuestion δ ↔
    ∃ H : ℕ → ℕ, Monotone H ∧ Filter.Tendsto H Filter.atTop Filter.atTop ∧
      ∀ A : Set ℕ, A ⊆ Set.Ici 1 → δ ≤ ProbabilityTheory.lowerAsymptoticDensity A →
        ∃ B C : Set ℕ, B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧ (B : Set ℕ) + (C : Set ℕ) ⊆ A ∧
          ∀ᶠ N : ℕ in Filter.atTop,
            H N ≤ min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) := by exact Iff.rfl
/-- Lower-rate part of the Kra–Moreira–Richter–Robertson finite sumset growth conjecture in
`EReal`: `0 < liminf_{N → ∞} (ϕ_δ(N) / log N)`. -/
def FiniteGrowthRateConjLower (δ : ℝ) : Prop := (0 : EReal) <
  Filter.liminf (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal)) Filter.atTop
lemma finiteGrowthRateConjLower_def (δ : ℝ) : FiniteGrowthRateConjLower δ = ((0 : EReal) <
    Filter.liminf (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal))
      Filter.atTop) := by rfl
@[simp, grind =]
lemma finiteGrowthRateConjLower_iff {δ : ℝ} : FiniteGrowthRateConjLower δ ↔ (0 : EReal) <
  Filter.liminf (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal))
    Filter.atTop := by exact Iff.rfl
/-- Upper-rate part of the Kra–Moreira–Richter–Robertson finite sumset growth conjecture in
`EReal`: `limsup_{N → ∞} (ϕ_δ(N) / log N) < ∞`. -/
def FiniteGrowthRateConjUpper (δ : ℝ) : Prop := Filter.limsup
  (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal)) Filter.atTop < (⊤ : EReal)
lemma finiteGrowthRateConjUpper_def (δ : ℝ) : FiniteGrowthRateConjUpper δ = (Filter.limsup
    (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal)) Filter.atTop <
      (⊤ : EReal)) := by rfl
@[simp, grind =]
lemma finiteGrowthRateConjUpper_iff {δ : ℝ} : FiniteGrowthRateConjUpper δ ↔ Filter.limsup
  (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal))
    Filter.atTop < (⊤ : EReal) := by exact Iff.rfl
/-- Full Kra–Moreira–Richter–Robertson finite sumset growth conjecture at density `δ`. -/
def FiniteGrowthRateConj (δ : ℝ) : Prop :=
  FiniteGrowthRateConjLower δ ∧ FiniteGrowthRateConjUpper δ
lemma finiteGrowthRateConj_def (δ : ℝ) :
    FiniteGrowthRateConj δ = (FiniteGrowthRateConjLower δ ∧ FiniteGrowthRateConjUpper δ) := by rfl
@[grind =]
lemma finiteGrowthRateConj_iff {δ : ℝ} :
    FiniteGrowthRateConj δ ↔ FiniteGrowthRateConjLower δ ∧ FiniteGrowthRateConjUpper δ := by
  exact Iff.rfl
/-- Strong cofinite/max version of the infinite sumset density problem for growth rate `H`. -/
def StrongInfiniteDensityQuestion (H : ℕ → ℕ) : Prop :=
  ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧
    ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
      (B : Set ℕ) + (C : Set ℕ) ⊆ A → ∀ᶠ N : ℕ in Filter.atTop,
        max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N
lemma strongInfiniteDensityQuestion_def (H : ℕ → ℕ) : StrongInfiniteDensityQuestion H =
    (∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        (B : Set ℕ) + (C : Set ℕ) ⊆ A → ∀ᶠ N : ℕ in Filter.atTop,
          max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N) := by rfl
@[simp, grind =]
lemma strongInfiniteDensityQuestion_iff {H : ℕ → ℕ} : StrongInfiniteDensityQuestion H ↔
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        (B : Set ℕ) + (C : Set ℕ) ⊆ A → ∀ᶠ N : ℕ in Filter.atTop,
          max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N := by exact Iff.rfl
/-- Strong cofinite/max version of the infinite sumset 2-coloring problem for growth rate `H`. -/
def StrongInfiniteColoringQuestion (H : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → Bool, ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
    (∃ k : Bool, ∀ x ∈ (B : Set ℕ) + (C : Set ℕ), c x = k) →
    ∀ᶠ N : ℕ in Filter.atTop,
      max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N
lemma strongInfiniteColoringQuestion_def (H : ℕ → ℕ) : StrongInfiniteColoringQuestion H =
    (∃ c : ℕ → Bool, ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
      (∃ k : Bool, ∀ x ∈ (B : Set ℕ) + (C : Set ℕ), c x = k) →
      ∀ᶠ N : ℕ in Filter.atTop,
        max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N) := by rfl
@[simp, grind =]
lemma strongInfiniteColoringQuestion_iff {H : ℕ → ℕ} : StrongInfiniteColoringQuestion H ↔
    ∃ c : ℕ → Bool, ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
      (∃ k : Bool, ∀ x ∈ (B : Set ℕ) + (C : Set ℕ), c x = k) →
      ∀ᶠ N : ℕ in Filter.atTop,
        max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N := by exact Iff.rfl
end QuestionsAndConjectures
end Papers.arxiv_2606_07310
