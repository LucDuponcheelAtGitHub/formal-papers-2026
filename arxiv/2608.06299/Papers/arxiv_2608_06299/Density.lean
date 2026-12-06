module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BernoulliLil
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_06299.Renewal
public import Papers.arxiv_2608_06299.Slope

import Mathlib.Data.Nat.Nth

/-!
# Bernoulli Fluctuations, Attained-Length Density, and Joint Asymptotic Non-Vacuity

This module establishes the finite-time binomial law and asymptotic fluctuations (strong law of
large numbers, De Moivre–Laplace central limit theorem, and Khintchine law of the iterated
logarithm) for the depth-indexed distinct-length counting process $C_N^{(r)}$, derives the
almost-sure density and spacing laws for attained minimal common-denominator lengths
$d_1^{(r)} < d_2^{(r)} < \cdots$ via the random time-change identity $\mathcal{A}_r(D) =
C_{M_D^{(r)}}^{(r)}$ and the best-depth slope $M_D^{(r)} / D \to 1 / r$, packages the introductory
marked-renewal statement, and constructs a joint intended-domain witness in
$\mathfrak{p}^2$ over $\mathbb{F}_2$, adapted from Sanghoon Kwon, *Exact Renewal Laws for Minimal
Common-Denominator Profiles in Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Finite-time binomial law and Bernoulli fluctuations**: `one_le_profileCount`,
  `profileCount_sub_one`, `cast_profileCount_sub_one`, `measurable_profileCount`,
  `hasLaw_profileCount_sub_one`, `ae_tendsto_profileCount_div`, `measurable_profileCount_clt`,
  `tendstoInDistribution_profileCount`, `tendsto_map_profileCount_gaussianReal`,
  `profileLilRatio`, `profileLilRatio_def`, `profileLilRatio_apply`, `profileLilRatio_zero`,
  `profileLilRatio_toLaurentVec_eq_bernoulliLilRatio`, `ae_isBoundedUnder_profileCount_lil`,
  `ae_isCoboundedUnder_profileCount_lil`, `ae_limsup_profileCount_lil`, and
  `ae_liminf_profileCount_lil`.
- **Density and spacing of attained minimal denominator lengths**:
  `le_attainedLen_of_infinite`, `tendsto_attainedLen_atTop_of_infinite`,
  `setOf_attainedLen_le_eq_coe_filter`, `finite_setOf_attainedLen_le`,
  `ncard_attainedLen_le_eq_attainedCount`,
  `tendsto_attainedCount_div_of_tendsto_profileCount_and_bestDepth`,
  `tendsto_div_attainedLen_of_tendsto_attainedCount_div`,
  `tendsto_attainedLen_div_of_tendsto_attainedCount_div`, `spacing_eq_mul_pow_div`,
  `ae_tendsto_attainedCount_div`, `ae_finite_setOf_attainedLen_le`,
  `ae_tendsto_ncard_attainedLen_le_div`, `ae_tendsto_div_attainedLen`,
  `ae_tendsto_attainedLen_div`, `ae_tendsto_attainedLen_div_mul_pow`,
  `ae_tendsto_attainedCount_div_two`, and `ae_tendsto_attainedLen_div_two`.
- **Combined marked renewal and joint non-vacuity over $\mathbb{F}_2$**:
  `exact_marked_renewal_intro` and `exists_joint_nonvacuous_zmodTwo_two`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 1 (`\label{thm:intro-renewal}`): `exact_marked_renewal_intro`.
- Section 1 (`\label{thm:intro-density}`): `ae_tendsto_ncard_attainedLen_le_div`,
  `ae_tendsto_attainedLen_div`, `ae_tendsto_attainedLen_div_mul_pow`, `spacing_eq_mul_pow_div`,
  `ae_tendsto_attainedCount_div_two`, and `ae_tendsto_attainedLen_div_two`.
- Section 4 (`\label{cor:fluctuations}`): `hasLaw_profileCount_sub_one`,
  `ae_tendsto_profileCount_div`, `tendstoInDistribution_profileCount`,
  `tendsto_map_profileCount_gaussianReal`, `profileLilRatio`,
  `profileLilRatio_toLaurentVec_eq_bernoulliLilRatio`, `ae_isBoundedUnder_profileCount_lil`,
  `ae_limsup_profileCount_lil`, and `ae_liminf_profileCount_lil`.
- Section 5 (`\label{sec:density}`, `\label{thm:density}`):
  `tendsto_attainedCount_div_of_tendsto_profileCount_and_bestDepth`,
  `tendsto_attainedLen_div_of_tendsto_attainedCount_div`, `ae_tendsto_attainedCount_div`, and
  `ae_tendsto_attainedLen_div`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2608_06299

section BernoulliFluctuations

section DeterministicProfileCount

variable {F : Type*} [Field F] {r : ℕ}

/-- Every depth-indexed distinct-length count satisfies $1 \le C_N^{(r)}$. -/
theorem one_le_profileCount (α : Fin r → LaurentSeries F) (N : ℕ) :
    1 ≤ profileCount α N := by
  rw [profileCount_def]
  exact Nat.le_add_right 1 _

/-- Shifted jump-sum identity $C_N^{(r)} - 1 = \sum_{n=0}^{N-1} J_n^{(r)}$. -/
theorem profileCount_sub_one (α : Fin r → LaurentSeries F) (N : ℕ) :
    profileCount α N - 1 = ∑ n ∈ Finset.range N, jumpInd α n := by
  rw [profileCount_def, Nat.add_sub_cancel_left]

/-- Real-cast shifted jump-sum identity $(C_N^{(r)} : \mathbb{R}) - 1 =
\sum_{n=0}^{N-1} (J_n^{(r)} : \mathbb{R})$. -/
theorem cast_profileCount_sub_one (α : Fin r → LaurentSeries F) (N : ℕ) :
    (profileCount α N : ℝ) - 1 = ∑ n ∈ Finset.range N, (jumpInd α n : ℝ) := by
  rw [profileCount_def]
  push_cast
  ring

/-- Measurability of the depth-indexed distinct-length count $C_N^{(r)}$ on $\mathfrak{p}^r$ over
a finite field. -/
theorem measurable_profileCount [Finite F] (N : ℕ) :
    Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦ profileCount (toLaurentVec α) N) := by
  have hfun :
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ profileCount (toLaurentVec α) N) =
        fun α ↦ 1 + ∑ n ∈ Finset.range N, jumpInd (toLaurentVec α) n :=
    funext fun α ↦ profileCount_def (toLaurentVec α) N
  rw [hfun]
  exact measurable_const.add
    (Finset.measurable_sum (Finset.range N) fun n _ ↦ measurable_jumpInd n)

/-- Normalized iterated-logarithm fluctuation ratio for the depth-indexed distinct-length count
$C_N^{(r)}$ at Bernoulli parameter $p_r = 1 - q^{-r}$:
$((C_N^{(r)} - 1 - N p_r) / \sqrt{2 N p_r (1 - p_r) \log \log N})$. -/
noncomputable def profileLilRatio [Fintype F] (α : Fin r → LaurentSeries F) (N : ℕ) : ℝ :=
  ((profileCount α N : ℝ) - 1 - (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
    Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
      (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ)))

/-- Unapplied definitional formula for `profileLilRatio`. -/
theorem profileLilRatio_def [Fintype F] (α : Fin r → LaurentSeries F) :
    profileLilRatio α = fun N : ℕ ↦
      ((profileCount α N : ℝ) - 1 - (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
        Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
          (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ))) := by
  rfl

/-- Pointwise evaluation of `profileLilRatio`. -/
@[simp, grind =]
theorem profileLilRatio_apply [Fintype F] (α : Fin r → LaurentSeries F) (N : ℕ) :
    profileLilRatio α N =
      ((profileCount α N : ℝ) - 1 - (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
        Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
          (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ))) := by
  rfl

/-- At horizon $N = 0$, `profileLilRatio` vanishes. -/
theorem profileLilRatio_zero [Fintype F] (α : Fin r → LaurentSeries F) :
    profileLilRatio α 0 = 0 := by
  simp

end DeterministicProfileCount

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- Exact agreement between `profileLilRatio` on $\mathfrak{p}^r$ and
`ProbabilityTheory.bernoulliLilRatio` applied to the Bernoulli jump-indicator sequence
$(J_n^{(r)})_{n \ge 0}$ at parameter $p_r = 1 - q^{-r}$. -/
theorem profileLilRatio_toLaurentVec_eq_bernoulliLilRatio
    (α : Fin r → LaurentSeries.FracIdeal F) (N : ℕ) :
    profileLilRatio (toLaurentVec α) N =
      ProbabilityTheory.bernoulliLilRatio ((jumpProb F r : unitInterval) : ℝ)
        (fun n β ↦ jumpInd (toLaurentVec β) n) N α := by
  rw [profileLilRatio_apply, ProbabilityTheory.bernoulliLilRatio_apply,
    cast_profileCount_sub_one, coe_jumpProb]

/-- Exact finite-horizon binomial law: for every $N \ge 0$, the shifted distinct-length count
$C_N^{(r)} - 1$ has law $\mathrm{Bin}(N, p_r)$ with $p_r = 1 - q^{-r}$ under `haarProd F r`. -/
theorem hasLaw_profileCount_sub_one (N : ℕ) :
    HasLaw (fun α ↦ profileCount (toLaurentVec α) N - 1)
      (ProbabilityTheory.binomial N (jumpProb F r)) (haarProd F r) := by
  have hfun :
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ profileCount (toLaurentVec α) N - 1) =
        fun α ↦ ∑ n ∈ Finset.range N, jumpInd (toLaurentVec α) n :=
    funext fun α ↦ profileCount_sub_one (toLaurentVec α) N
  rw [hfun]
  exact (iIndepFun_jumpInd (F := F) (r := r)).hasLaw_sum_range_bernoulli hasLaw_jumpInd N

/-- Strong law of large numbers for the distinct-length count: almost surely under `haarProd F r`,
$C_N^{(r)} / N \to 1 - q^{-r}$ as $N \to \infty$. -/
theorem ae_tendsto_profileCount_div :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun N : ℕ ↦ (profileCount (toLaurentVec α) N : ℝ) / (N : ℝ))
        atTop (𝓝 (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) := by
  have hae :=
    (iIndepFun_jumpInd (F := F) (r := r)).ae_tendsto_one_add_sum_range_bernoulli_div hasLaw_jumpInd
  rw [coe_jumpProb] at hae
  filter_upwards [hae] with α hα
  refine hα.congr fun N ↦ ?_
  rw [profileCount_def]
  push_cast
  rfl

/-- Measurability of the standardized De Moivre–Laplace fluctuation ratio for $C_N^{(r)}$ on
$\mathfrak{p}^r$. -/
theorem measurable_profileCount_clt (N : ℕ) :
    Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦
      ((profileCount (toLaurentVec α) N : ℝ) - 1 -
          (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
        Real.sqrt ((N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
          (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)))) := by
  have hcast :
      Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦
        (profileCount (toLaurentVec α) N : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_profileCount N)
  exact ((hcast.sub measurable_const).sub measurable_const).div_const _

/-- De Moivre–Laplace central limit theorem for $C_N^{(r)}$: for $r \ge 1$ and
$p_r = 1 - q^{-r}$, the standardized count $(C_N^{(r)} - 1 - N p_r) / \sqrt{N p_r (1 - p_r)}$
converges in distribution to $\mathcal{N}(0, 1)$ under `haarProd F r`. -/
theorem tendstoInDistribution_profileCount (hr : 1 ≤ r) :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (α : Fin r → LaurentSeries.FracIdeal F) ↦
        ((profileCount (toLaurentVec α) N : ℝ) - 1 -
            (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
          Real.sqrt ((N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
            (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹))))
      atTop (id : ℝ → ℝ) (fun _ ↦ haarProd F r) (ProbabilityTheory.gaussianReal 0 1) := by
  have hclt :=
    (iIndepFun_jumpInd (F := F) (r := r)).tendstoInDistribution_bernoulli_sum_id
      hasLaw_jumpInd (jumpProb_pos (F := F) hr) (jumpProb_lt_one (F := F) (r := r))
  have hfun :
      (fun (N : ℕ) (α : Fin r → LaurentSeries.FracIdeal F) ↦
        ((∑ n ∈ Finset.range N, (jumpInd (toLaurentVec α) n : ℝ)) -
            (N : ℝ) * ((jumpProb F r : unitInterval) : ℝ)) /
          Real.sqrt ((N : ℝ) * ((jumpProb F r : unitInterval) : ℝ) *
            (1 - ((jumpProb F r : unitInterval) : ℝ)))) =
      (fun (N : ℕ) (α : Fin r → LaurentSeries.FracIdeal F) ↦
        ((profileCount (toLaurentVec α) N : ℝ) - 1 -
            (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
          Real.sqrt ((N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
            (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)))) := by
    ext N α
    rw [cast_profileCount_sub_one, coe_jumpProb]
  rwa [hfun] at hclt

/-- Weak-convergence pushforward-law form of the central limit theorem for $C_N^{(r)}$ ($r \ge 1$):
the pushforward probability measures of $(C_N^{(r)} - 1 - N p_r) / \sqrt{N p_r (1 - p_r)}$ under
`haarProd F r` converge weakly in `ProbabilityMeasure ℝ` to $\mathcal{N}(0, 1)$. -/
theorem tendsto_map_profileCount_gaussianReal (hr : 1 ≤ r) :
    Tendsto
      (fun N : ℕ ↦
        (Measure.map
          (fun α : Fin r → LaurentSeries.FracIdeal F ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt ((N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹))))
          (haarProd F r)).toProbabilityMeasure)
      atTop (𝓝 (ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure) := by
  have htd := (tendstoInDistribution_profileCount (F := F) hr).tendsto
  have hlim :
      (⟨(ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ :
          ProbabilityMeasure ℝ) =
        (ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure := by
    apply Subtype.ext
    exact Measure.map_id
  simpa [Measure.toProbabilityMeasure, hlim] using htd

private theorem bernoulliLilRatio_jumpInd_fun_eq (α : Fin r → LaurentSeries.FracIdeal F) :
    (fun N : ℕ ↦
      ProbabilityTheory.bernoulliLilRatio ((jumpProb F r : unitInterval) : ℝ)
        (fun n β ↦ jumpInd (toLaurentVec β) n) N α) =
    fun N : ℕ ↦
      ((profileCount (toLaurentVec α) N : ℝ) - 1 -
          (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
        Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
          (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ))) := by
  ext N
  rw [← profileLilRatio_toLaurentVec_eq_bernoulliLilRatio, profileLilRatio_apply]

/-- Almost-sure upper and lower order boundedness of the iterated-logarithm ratio for $C_N^{(r)}$
($r \ge 1$), guarding `Filter.limsup` and `Filter.liminf` on $\mathbb{R}$ against unbounded
defaults. -/
theorem ae_isBoundedUnder_profileCount_lil (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ)))) ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ)))) := by
  have hae :=
    (iIndepFun_jumpInd (F := F) (r := r)).ae_isBoundedUnder_bernoulliLilRatio
      hasLaw_jumpInd (jumpProb_pos (F := F) hr) (jumpProb_lt_one (F := F) (r := r))
  filter_upwards [hae] with α ⟨hbdd_le, _, hbdd_ge, _⟩
  rw [bernoulliLilRatio_jumpInd_fun_eq] at hbdd_le hbdd_ge
  exact ⟨hbdd_le, hbdd_ge⟩

/-- Almost-sure upper and lower coboundedness of the iterated-logarithm ratio for $C_N^{(r)}$
($r \ge 1$). -/
theorem ae_isCoboundedUnder_profileCount_lil (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Filter.IsCoboundedUnder (· ≤ ·) atTop
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ)))) ∧
        Filter.IsCoboundedUnder (· ≥ ·) atTop
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ)))) := by
  filter_upwards [ae_isBoundedUnder_profileCount_lil (F := F) hr] with α ⟨hbdd_le, hbdd_ge⟩
  exact ⟨hbdd_ge.isCoboundedUnder_le, hbdd_le.isCoboundedUnder_ge⟩

/-- Upper law of the iterated logarithm for $C_N^{(r)}$: for $r \ge 1$ and $p_r = 1 - q^{-r}$,
almost surely under `haarProd F r`,
$\limsup_{N \to \infty} (C_N^{(r)} - 1 - N p_r) / \sqrt{2 N p_r (1 - p_r) \log \log N} = 1$. -/
theorem ae_limsup_profileCount_lil (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Filter.limsup
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ))))
          atTop = 1 := by
  have hae :=
    (iIndepFun_jumpInd (F := F) (r := r)).ae_limsup_bernoulliLilRatio_eq_one
      hasLaw_jumpInd (jumpProb_pos (F := F) hr) (jumpProb_lt_one (F := F) (r := r))
  filter_upwards [hae] with α hα
  rwa [bernoulliLilRatio_jumpInd_fun_eq] at hα

/-- Lower law of the iterated logarithm for $C_N^{(r)}$: for $r \ge 1$ and $p_r = 1 - q^{-r}$,
almost surely under `haarProd F r`,
$\liminf_{N \to \infty} (C_N^{(r)} - 1 - N p_r) / \sqrt{2 N p_r (1 - p_r) \log \log N} = -1$. -/
theorem ae_liminf_profileCount_lil (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Filter.liminf
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 -
                (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) /
              Real.sqrt (2 * (N : ℝ) * (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) *
                (1 - (1 - ((Fintype.card F : ℝ) ^ r)⁻¹)) * Real.log (Real.log (N : ℝ))))
          atTop = -1 := by
  have hae :=
    (iIndepFun_jumpInd (F := F) (r := r)).ae_liminf_bernoulliLilRatio_eq_neg_one
      hasLaw_jumpInd (jumpProb_pos (F := F) hr) (jumpProb_lt_one (F := F) (r := r))
  filter_upwards [hae] with α hα
  rwa [bernoulliLilRatio_jumpInd_fun_eq] at hα

end BernoulliFluctuations

section AttainedLengthDensity

section DeterministicTransfer

variable {F : Type*} [Field F] {r : ℕ}

/-- When infinitely many minimal denominator lengths are attained, the $j$-th attained length
satisfies $j \le d_j^{(r)}$ for every $j \ge 1$. -/
theorem le_attainedLen_of_infinite {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) {j : ℕ} (hj : 1 ≤ j) :
    j ≤ attainedLen α j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  clear hj
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt :=
      strictMonoOn_attainedLen hinf
        (Set.mem_Ici.mpr (by omega : 1 ≤ k + 1))
        (Set.mem_Ici.mpr (by omega : 1 ≤ k + 1 + 1))
        (by omega : k + 1 < k + 1 + 1)
    omega

/-- When infinitely many minimal denominator lengths are attained, $d_j^{(r)} \to \infty$ as
$j \to \infty$. -/
theorem tendsto_attainedLen_atTop_of_infinite {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) :
    Tendsto (attainedLen α) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  refine eventually_atTop.mpr ⟨max b 1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right b 1) hj
  have hbj : b ≤ j := le_trans (le_max_left b 1) hj
  exact hbj.trans (le_attainedLen_of_infinite hinf hj1)

/-- Under infinitely many attained lengths, the unbounded index set
$\{j \ge 1 : d_j^{(r)} \le D\}$ coincides with the filtered finite interval
$\{1 \le j \le D : d_j^{(r)} \le D\}$. -/
theorem setOf_attainedLen_le_eq_coe_filter {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) (D : ℕ) :
    {j : ℕ | 1 ≤ j ∧ attainedLen α j ≤ D} =
      ↑((Finset.Icc 1 D).filter (fun j ↦ attainedLen α j ≤ D)) := by
  ext j
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hj1, hle⟩ ↦ ⟨⟨hj1, (le_attainedLen_of_infinite hinf hj1).trans hle⟩, hle⟩,
    fun ⟨⟨hj1, _⟩, hle⟩ ↦ ⟨hj1, hle⟩⟩

/-- Under infinitely many attained lengths, $\{j \ge 1 : d_j^{(r)} \le D\}$ is finite for every
$D \ge 0$, guarding `Set.ncard` against its infinite-set default. -/
theorem finite_setOf_attainedLen_le {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) (D : ℕ) :
    {j : ℕ | 1 ≤ j ∧ attainedLen α j ≤ D}.Finite := by
  rw [setOf_attainedLen_le_eq_coe_filter hinf D]
  exact Finset.finite_toSet _

/-- Under infinitely many attained lengths, `# {j ≥ 1 : d_j^{(r)} ≤ D}` (via `Set.ncard`) equals
`attainedCount α D` for every $D \ge 0$. -/
theorem ncard_attainedLen_le_eq_attainedCount {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) (D : ℕ) :
    {j : ℕ | 1 ≤ j ∧ attainedLen α j ≤ D}.ncard = attainedCount α D := by
  rw [setOf_attainedLen_le_eq_coe_filter hinf D, Set.ncard_coe_finset,
    attainedCount_eq_card_attainedLen_le hinf D]

/-- Deterministic random time-change density transfer: if $M_D^{(r)} < \infty$ for all $D$,
$M_D^{(r)} \to \infty$, $C_N^{(r)} / N \to p$, and $M_D^{(r)} / D \to \mu$, then
$\mathcal{A}_r(D) / D = (C_{M_D^{(r)}}^{(r)} / M_D^{(r)}) \cdot (M_D^{(r)} / D) \to p \mu$. -/
theorem tendsto_attainedCount_div_of_tendsto_profileCount_and_bestDepth
    {α : Fin r → LaurentSeries F} {p μ : ℝ}
    (hfin : ∀ D : ℕ, bestDepth α D ≠ ⊤)
    (htop : Tendsto (fun D : ℕ ↦ (bestDepth α D).toNat) atTop atTop)
    (hprof : Tendsto (fun N : ℕ ↦ (profileCount α N : ℝ) / (N : ℝ)) atTop (𝓝 p))
    (hslope : Tendsto (fun D : ℕ ↦ ((bestDepth α D).toNat : ℝ) / (D : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun D : ℕ ↦ (attainedCount α D : ℝ) / (D : ℝ)) atTop (𝓝 (p * μ)) := by
  have hprod :
      Tendsto
        (fun D : ℕ ↦
          ((profileCount α (bestDepth α D).toNat : ℝ) / ((bestDepth α D).toNat : ℝ)) *
            (((bestDepth α D).toNat : ℝ) / (D : ℝ)))
        atTop (𝓝 (p * μ)) :=
    (hprof.comp htop).mul hslope
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, htop.eventually (eventually_ge_atTop 1)] with D hD1 hM1
  have hM_ne : ((bestDepth α D).toNat : ℝ) ≠ 0 := by
    exact_mod_cast (show (bestDepth α D).toNat ≠ 0 by omega)
  rw [div_mul_div_cancel₀ hM_ne, attainedCount_eq_profileCount_bestDepth α hD1 (hfin D)]

/-- Deterministic inverse-density evaluation along $d_j^{(r)}$: if the range of $L_r$ is infinite
and $\mathcal{A}_r(D) / D \to \lambda$, then $j / d_j^{(r)} = \mathcal{A}_r(d_j^{(r)}) / d_j^{(r)}
\to \lambda$ as $j \to \infty$. -/
theorem tendsto_div_attainedLen_of_tendsto_attainedCount_div
    {α : Fin r → LaurentSeries F} {lam : ℝ}
    (hinf : (Set.range (minDenomLen α)).Infinite)
    (hdens : Tendsto (fun D : ℕ ↦ (attainedCount α D : ℝ) / (D : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) / (attainedLen α j : ℝ)) atTop (𝓝 lam) := by
  refine (hdens.comp (tendsto_attainedLen_atTop_of_infinite hinf)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  dsimp only [Function.comp_apply]
  rw [attainedCount_attainedLen hinf hj]

/-- Deterministic spacing transfer: if the range of $L_r$ is infinite and
$\mathcal{A}_r(D) / D \to \lambda$ with $\lambda \neq 0$, then $d_j^{(r)} / j \to \lambda^{-1}$
as $j \to \infty$. -/
theorem tendsto_attainedLen_div_of_tendsto_attainedCount_div
    {α : Fin r → LaurentSeries F} {lam : ℝ}
    (hinf : (Set.range (minDenomLen α)).Infinite)
    (hdens : Tendsto (fun D : ℕ ↦ (attainedCount α D : ℝ) / (D : ℝ)) atTop (𝓝 lam))
    (hlam : lam ≠ 0) :
    Tendsto (fun j : ℕ ↦ (attainedLen α j : ℝ) / (j : ℝ)) atTop (𝓝 lam⁻¹) := by
  have hinv := (tendsto_div_attainedLen_of_tendsto_attainedCount_div hinf hdens).inv₀ hlam
  exact hinv.congr fun j ↦ inv_div (j : ℝ) (attainedLen α j : ℝ)

end DeterministicTransfer

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- Algebraic equivalence $r / (1 - q^{-r}) = r q^r / (q^r - 1)$ for $r \ge 1$ over a finite field,
where both denominators are strictly positive. -/
theorem spacing_eq_mul_pow_div (hr : 1 ≤ r) :
    (r : ℝ) / (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) =
      ((r : ℝ) * (Fintype.card F : ℝ) ^ r) / ((Fintype.card F : ℝ) ^ r - 1) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hqr : (1 : ℝ) < (Fintype.card F : ℝ) ^ r := one_lt_pow₀ hq (by omega)
  have hqr_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ r := by linarith
  have hsub_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ r - 1 := by linarith
  have h1_sub : 1 - ((Fintype.card F : ℝ) ^ r)⁻¹ =
      ((Fintype.card F : ℝ) ^ r - 1) / (Fintype.card F : ℝ) ^ r := by
    field_simp [hqr_pos.ne']
  rw [h1_sub, div_div_eq_mul_div]

private theorem ae_forall_bestDepth_toLaurentVec_ne_top (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r), ∀ D : ℕ, bestDepth (toLaurentVec α) D ≠ ⊤ := by
  filter_upwards [ae_forall_bestDepth_ne_top (F := F) hr] with α hα D
  rw [toLaurentVec_def]
  exact hα D

private theorem ae_tendsto_toNat_bestDepth_toLaurentVec_atTop (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun D : ℕ ↦ (bestDepth (toLaurentVec α) D).toNat) atTop atTop := by
  filter_upwards [ae_tendsto_toNat_bestDepth_atTop (F := F) hr] with α hα
  simpa only [← toLaurentVec_def] using hα

private theorem ae_tendsto_bestDepth_toLaurentVec_div (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun D : ℕ ↦ ((bestDepth (toLaurentVec α) D).toNat : ℝ) / (D : ℝ))
        atTop (𝓝 (1 / (r : ℝ))) := by
  filter_upwards [ae_tendsto_bestDepth_div (F := F) hr] with α hα
  simpa only [← toLaurentVec_def] using hα

private theorem ae_infinite_range_minDenomLen_toLaurentVec (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r), (Set.range (minDenomLen (toLaurentVec α))).Infinite := by
  filter_upwards [ae_infinite_range_minDenomLen (F := F) hr] with α hα
  simpa only [← toLaurentVec_def] using hα

/-- Almost-sure asymptotic density of attained minimal denominator lengths: for $r \ge 1$ and
Haar-almost every $\alpha \in \mathfrak{p}^r$, $\mathcal{A}_r(D) / D \to (1 - q^{-r}) / r$ as
$D \to \infty$. -/
theorem ae_tendsto_attainedCount_div (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun D : ℕ ↦ (attainedCount (toLaurentVec α) D : ℝ) / (D : ℝ))
        atTop (𝓝 ((1 - ((Fintype.card F : ℝ) ^ r)⁻¹) / (r : ℝ))) := by
  filter_upwards [ae_forall_bestDepth_toLaurentVec_ne_top (F := F) hr,
    ae_tendsto_toNat_bestDepth_toLaurentVec_atTop (F := F) hr,
    ae_tendsto_profileCount_div (F := F) (r := r),
    ae_tendsto_bestDepth_toLaurentVec_div (F := F) hr] with α hfin htop hprof hslope
  have h := tendsto_attainedCount_div_of_tendsto_profileCount_and_bestDepth hfin htop hprof hslope
  rwa [mul_one_div] at h

/-- Almost surely under `haarProd F r` ($r \ge 1$), the index set $\{j \ge 1 : d_j^{(r)} \le D\}$
is finite for every $D \ge 0$. -/
theorem ae_finite_setOf_attainedLen_le (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r), ∀ D : ℕ, {j : ℕ | 1 ≤ j ∧ attainedLen (toLaurentVec α) j ≤ D}.Finite := by
  filter_upwards [ae_infinite_range_minDenomLen_toLaurentVec (F := F) hr] with α hinf D
  exact finite_setOf_attainedLen_le hinf D

/-- Set-cardinality form of attained-length density: for $r \ge 1$ and Haar-almost every
$\alpha \in \mathfrak{p}^r$, $\#\{j \ge 1 : d_j^{(r)} \le D\} / D \to (1 - q^{-r}) / r$ as
$D \to \infty$. -/
theorem ae_tendsto_ncard_attainedLen_le_div (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto
        (fun D : ℕ ↦
          (({j : ℕ | 1 ≤ j ∧ attainedLen (toLaurentVec α) j ≤ D}.ncard : ℕ) : ℝ) / (D : ℝ))
        atTop (𝓝 ((1 - ((Fintype.card F : ℝ) ^ r)⁻¹) / (r : ℝ))) := by
  filter_upwards [ae_infinite_range_minDenomLen_toLaurentVec (F := F) hr,
    ae_tendsto_attainedCount_div (F := F) hr] with α hinf hdens
  refine hdens.congr fun D ↦ ?_
  rw [ncard_attainedLen_le_eq_attainedCount hinf D]

/-- Almost-sure inverse-spacing limit along attained lengths: for $r \ge 1$ and Haar-almost every
$\alpha \in \mathfrak{p}^r$, $j / d_j^{(r)} \to (1 - q^{-r}) / r$ as $j \to \infty$. -/
theorem ae_tendsto_div_attainedLen (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun j : ℕ ↦ (j : ℝ) / (attainedLen (toLaurentVec α) j : ℝ))
        atTop (𝓝 ((1 - ((Fintype.card F : ℝ) ^ r)⁻¹) / (r : ℝ))) := by
  filter_upwards [ae_infinite_range_minDenomLen_toLaurentVec (F := F) hr,
    ae_tendsto_attainedCount_div (F := F) hr] with α hinf hdens
  exact tendsto_div_attainedLen_of_tendsto_attainedCount_div hinf hdens

/-- Almost-sure asymptotic spacing of attained minimal denominator lengths: for $r \ge 1$ and
Haar-almost every $\alpha \in \mathfrak{p}^r$, $d_j^{(r)} / j \to r / (1 - q^{-r})$ as
$j \to \infty$. -/
theorem ae_tendsto_attainedLen_div (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun j : ℕ ↦ (attainedLen (toLaurentVec α) j : ℝ) / (j : ℝ))
        atTop (𝓝 ((r : ℝ) / (1 - ((Fintype.card F : ℝ) ^ r)⁻¹))) := by
  have hp_pos : 0 < 1 - ((Fintype.card F : ℝ) ^ r)⁻¹ := by
    simpa only [coe_jumpProb] using jumpProb_pos (F := F) hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlam_ne : (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) / (r : ℝ) ≠ 0 :=
    (div_pos hp_pos hr_pos).ne'
  filter_upwards [ae_infinite_range_minDenomLen_toLaurentVec (F := F) hr,
    ae_tendsto_attainedCount_div (F := F) hr] with α hinf hdens
  have h := tendsto_attainedLen_div_of_tendsto_attainedCount_div hinf hdens hlam_ne
  rwa [inv_div] at h

/-- Rational-quotient form of attained-length spacing: for $r \ge 1$ and Haar-almost every
$\alpha \in \mathfrak{p}^r$, $d_j^{(r)} / j \to r q^r / (q^r - 1)$ as $j \to \infty$. -/
theorem ae_tendsto_attainedLen_div_mul_pow (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r),
      Tendsto (fun j : ℕ ↦ (attainedLen (toLaurentVec α) j : ℝ) / (j : ℝ))
        atTop (𝓝 (((r : ℝ) * (Fintype.card F : ℝ) ^ r) / ((Fintype.card F : ℝ) ^ r - 1))) := by
  rw [← spacing_eq_mul_pow_div (F := F) hr]
  exact ae_tendsto_attainedLen_div (F := F) hr

/-- Two-series attained-length density specialization ($r = 2$): for Haar-almost every pair
$\alpha \in \mathfrak{p}^2$, $\mathcal{A}_2(D) / D \to (q^2 - 1) / (2 q^2)$ as $D \to \infty$. -/
theorem ae_tendsto_attainedCount_div_two :
    ∀ᵐ α ∂(haarProd F 2),
      Tendsto (fun D : ℕ ↦ (attainedCount (toLaurentVec α) D : ℝ) / (D : ℝ))
        atTop (𝓝 (((Fintype.card F : ℝ) ^ 2 - 1) / (2 * (Fintype.card F : ℝ) ^ 2))) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hlim_eq :
      (1 - ((Fintype.card F : ℝ) ^ 2)⁻¹) / ((2 : ℕ) : ℝ) =
        ((Fintype.card F : ℝ) ^ 2 - 1) / (2 * (Fintype.card F : ℝ) ^ 2) := by
    push_cast
    field_simp [hq_pos.ne']
  rw [← hlim_eq]
  exact ae_tendsto_attainedCount_div (F := F) (r := 2) (by omega)

/-- Two-series attained-length spacing specialization ($r = 2$): for Haar-almost every pair
$\alpha \in \mathfrak{p}^2$, $d_j^{(2)} / j \to 2 q^2 / (q^2 - 1)$ as $j \to \infty$. -/
theorem ae_tendsto_attainedLen_div_two :
    ∀ᵐ α ∂(haarProd F 2),
      Tendsto (fun j : ℕ ↦ (attainedLen (toLaurentVec α) j : ℝ) / (j : ℝ))
        atTop (𝓝 ((2 * (Fintype.card F : ℝ) ^ 2) / ((Fintype.card F : ℝ) ^ 2 - 1))) := by
  simpa using ae_tendsto_attainedLen_div_mul_pow (F := F) (r := 2) (by omega)

end AttainedLengthDensity

section IntroRenewalAndNonVacuity

/-- Exact marked renewal at the stopping horizons for $r \ge 1$ independent Haar-random fractional
Laurent series in $\mathfrak{p}^r$: the residual vectors $(\rho_n^{(r)})_{n \ge 0}$ are mutually
independent and uniformly distributed on $F^r$, the jump indicators satisfy
$J_n^{(r)} = \mathbf{1}_{\{L_r(n+1) > L_r(n)\}} = \mathbf{1}_{\{\rho_n^{(r)} \neq 0\}}$ and are
mutually independent Bernoulli variables with $\mathbb{P}(J_n^{(r)} = 1) = 1 - q^{-r}$, and the
projective mark $[\rho_n^{(r)}] \in \mathbb{P}^{r-1}(F)$ is conditionally uniform given
$J_n^{(r)} = 1$. -/
theorem exact_marked_renewal_intro {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] {r : ℕ} (hr : 1 ≤ r) :
    iIndepFun (fun (n : ℕ) α ↦ residualVec (toLaurentVec α) n) (haarProd F r) ∧
      (∀ n : ℕ,
        HasLaw (fun α ↦ residualVec (toLaurentVec α) n)
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin r → F))) (haarProd F r)) ∧
      (∀ (α : Fin r → LaurentSeries.FracIdeal F) (n : ℕ),
        jumpInd (toLaurentVec α) n =
            (if minDenomLen (toLaurentVec α) n < minDenomLen (toLaurentVec α) (n + 1)
              then 1 else 0) ∧
          (jumpInd (toLaurentVec α) n = 1 ↔ residualVec (toLaurentVec α) n ≠ 0) ∧
          (jumpInd (toLaurentVec α) n = 0 ↔ residualVec (toLaurentVec α) n = 0)) ∧
      iIndepFun (fun (n : ℕ) α ↦ jumpInd (toLaurentVec α) n) (haarProd F r) ∧
      (∀ n : ℕ,
        HasLaw (fun α ↦ jumpInd (toLaurentVec α) n)
            (bernoulliMeasure 1 0 (jumpProb F r)) (haarProd F r) ∧
          (haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1} =
            1 - ((Fintype.card F : ℝ) ^ r)⁻¹) ∧
      (∀ (n : ℕ) (ξ : Projectivization F (Fin r → F)),
        (ProbabilityTheory.cond (haarProd F r) {α | jumpInd (toLaurentVec α) n = 1})
            {α | ∃ h : residualVec (toLaurentVec α) n ≠ 0,
              Projectivization.mk F (residualVec (toLaurentVec α) n) h = ξ} =
          (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹) :=
  ⟨iIndepFun_residualVec,
    hasLaw_residualVec,
    fun α n ↦ ⟨jumpInd_def (toLaurentVec α) n, jumpInd_eq_one_iff, jumpInd_eq_zero_iff⟩,
    iIndepFun_jumpInd,
    fun n ↦ ⟨hasLaw_jumpInd n, haarProd_real_jumpInd_eq_one n⟩,
    cond_residualVec_projectivization_eq hr⟩

/-- Joint intended-domain non-vacuity over $F = \mathbb{F}_2$ (`ZMod 2`) and $r = 2$: there exists
a pair $\alpha \in \mathfrak{p}^2$ simultaneously having finite common cancellation depth for every
nonzero polynomial $Q \in \mathbb{F}_2[t]$, infinitely many distinct minimal common-denominator
lengths, best-depth asymptotic slope $1 / 2$, profile-count strong law $3 / 4$, upper and lower
iterated-logarithm boundedness with exact limits $\limsup = 1$ and $\liminf = -1$, attained-length
asymptotic density $3 / 8$, and attained-length asymptotic spacing $8 / 3$. -/
theorem exists_joint_nonvacuous_zmodTwo_two :
    ∃ α : Fin 2 → LaurentSeries.FracIdeal (ZMod 2),
      (∀ Q : Polynomial (ZMod 2), Q ≠ 0 → commonCancelDepth (toLaurentVec α) Q ≠ ⊤) ∧
        (Set.range (minDenomLen (toLaurentVec α))).Infinite ∧
        Tendsto (fun D : ℕ ↦ ((bestDepth (toLaurentVec α) D).toNat : ℝ) / (D : ℝ))
          atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun N : ℕ ↦ (profileCount (toLaurentVec α) N : ℝ) / (N : ℝ))
          atTop (𝓝 (3 / 4)) ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
              Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ)))) ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
              Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ)))) ∧
        Filter.limsup
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
              Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ))))
          atTop = 1 ∧
        Filter.liminf
          (fun N : ℕ ↦
            ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
              Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ))))
          atTop = -1 ∧
        Tendsto (fun D : ℕ ↦ (attainedCount (toLaurentVec α) D : ℝ) / (D : ℝ))
          atTop (𝓝 (3 / 8)) ∧
        Tendsto (fun j : ℕ ↦ (attainedLen (toLaurentVec α) j : ℝ) / (j : ℝ))
          atTop (𝓝 (8 / 3)) := by
  have hr : 1 ≤ (2 : ℕ) := by omega
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by
    rw [ZMod.card 2]
    norm_num
  have hp2 : 1 - ((Fintype.card (ZMod 2) : ℝ) ^ 2)⁻¹ = 3 / 4 := by
    rw [hcard]
    norm_num
  have hslope2 : 1 / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  have hdens2 :
      ((Fintype.card (ZMod 2) : ℝ) ^ 2 - 1) / (2 * (Fintype.card (ZMod 2) : ℝ) ^ 2) = 3 / 8 := by
    rw [hcard]
    norm_num
  have hspac2 :
      (2 * (Fintype.card (ZMod 2) : ℝ) ^ 2) / ((Fintype.card (ZMod 2) : ℝ) ^ 2 - 1) = 8 / 3 := by
    rw [hcard]
    norm_num
  have hae_fin :
      ∀ᵐ α ∂(haarProd (ZMod 2) 2),
        ∀ Q : Polynomial (ZMod 2), Q ≠ 0 → commonCancelDepth (toLaurentVec α) Q ≠ ⊤ := by
    filter_upwards [ae_forall_commonCancelDepth_ne_top (F := ZMod 2) hr] with α hα Q hQ
    rw [toLaurentVec_def]
    exact hα Q hQ
  have hae_all :
      ∀ᵐ α ∂(haarProd (ZMod 2) 2),
        (∀ Q : Polynomial (ZMod 2), Q ≠ 0 → commonCancelDepth (toLaurentVec α) Q ≠ ⊤) ∧
          (Set.range (minDenomLen (toLaurentVec α))).Infinite ∧
          Tendsto (fun D : ℕ ↦ ((bestDepth (toLaurentVec α) D).toNat : ℝ) / (D : ℝ))
            atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun N : ℕ ↦ (profileCount (toLaurentVec α) N : ℝ) / (N : ℝ))
            atTop (𝓝 (3 / 4)) ∧
          Filter.IsBoundedUnder (· ≤ ·) atTop
            (fun N : ℕ ↦
              ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
                Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ)))) ∧
          Filter.IsBoundedUnder (· ≥ ·) atTop
            (fun N : ℕ ↦
              ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
                Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ)))) ∧
          Filter.limsup
            (fun N : ℕ ↦
              ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
                Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ))))
            atTop = 1 ∧
          Filter.liminf
            (fun N : ℕ ↦
              ((profileCount (toLaurentVec α) N : ℝ) - 1 - (N : ℝ) * (3 / 4)) /
                Real.sqrt (2 * (N : ℝ) * (3 / 4) * (1 - 3 / 4) * Real.log (Real.log (N : ℝ))))
            atTop = -1 ∧
          Tendsto (fun D : ℕ ↦ (attainedCount (toLaurentVec α) D : ℝ) / (D : ℝ))
            atTop (𝓝 (3 / 8)) ∧
          Tendsto (fun j : ℕ ↦ (attainedLen (toLaurentVec α) j : ℝ) / (j : ℝ))
            atTop (𝓝 (8 / 3)) := by
    filter_upwards [hae_fin,
      ae_infinite_range_minDenomLen_toLaurentVec (F := ZMod 2) hr,
      ae_tendsto_bestDepth_toLaurentVec_div (F := ZMod 2) hr,
      ae_tendsto_profileCount_div (F := ZMod 2) (r := 2),
      ae_isBoundedUnder_profileCount_lil (F := ZMod 2) hr,
      ae_limsup_profileCount_lil (F := ZMod 2) hr,
      ae_liminf_profileCount_lil (F := ZMod 2) hr,
      ae_tendsto_attainedCount_div_two (F := ZMod 2),
      ae_tendsto_attainedLen_div_two (F := ZMod 2)] with
      α hfin hinf hslope hslln ⟨hbdd_le, hbdd_ge⟩ hlsup hlinf hdens hspac
    rw [hslope2] at hslope
    rw [hp2] at hslln hbdd_le hbdd_ge hlsup hlinf
    rw [hdens2] at hdens
    rw [hspac2] at hspac
    exact ⟨hfin, hinf, hslope, hslln, hbdd_le, hbdd_ge, hlsup, hlinf, hdens, hspac⟩
  exact hae_all.exists

end IntroRenewalAndNonVacuity

end Papers.arxiv_2608_06299
