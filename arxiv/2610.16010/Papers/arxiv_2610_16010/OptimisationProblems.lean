module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.WeightExpansions
public import Papers.arxiv_2610_16010.PrimeKernelCalculus

/-!
# Optimisation Problems and Implication Diagram

This module formalizes the four optimisation problems (Problems A, B, C, and D) and the full
implication diagram connecting them in Section 1 and Section 5 of Trudgian and Zuniga-Alterman
(`arXiv:2610.16010v2`).

## Main declarations

* `Papers.«arxiv-2610.16010».ProblemA`, `problemA_iff`, `ProblemA.min_sigma_gt_one`,
  `ProblemA.sigma1_gt_one`, `ProblemA.omega_nonpos_Icc`, `ProblemA.omega_nonpos_Icc_zero_one`,
  `ProblemA.omega_nonpos_abs`, `ProblemA.anti_T`: Optimisation Problem A and its boundary,
  symmetry, and threshold-monotonicity consequences.
* `Papers.«arxiv-2610.16010».ProblemB`, `problemB_iff`, `ProblemB.min_sigma_gt_one`,
  `ProblemB.T₀_pos`, `ProblemB.J4_nonneg`, `ProblemB.omega_nonpos_tail`,
  `ProblemB.omega_nonpos_Icc`, `ProblemB.anti_T`, `ProblemB.toProblemA`: Optimisation Problem B
  and the reduction `ProblemB → ProblemA`.
* `Papers.«arxiv-2610.16010».ProblemC`, `problemC_iff`, `ProblemC.min_sigma_gt_one`,
  `ProblemC.sigma0_lt_sigma2`, `ProblemC.xi_nonneg`, `ProblemC.anti_T`, `ProblemC.toProblemB`,
  `ProblemC.toProblemA`: Optimisation Problem C ($\theta(\boldsymbol{\sigma}) \ge 1/3$) and the
  reductions `ProblemC → ProblemB → ProblemA`.
* `Papers.«arxiv-2610.16010».ProblemD`, `problemD_iff`, `ProblemD.mkOfUpperBound`,
  `ProblemD.min_sigma_gt_one`, `ProblemD.sigma0_lt_sigma2`, `ProblemD.sigma2_lt_sigma1`,
  `ProblemD.xi_nonneg`, `ProblemD.anti_T`, `ProblemD.mono_K`, `ProblemD.toProblemB`,
  `ProblemD.toProblemA`: Optimisation Problem D ($0 < \theta(\boldsymbol{\sigma}) < 1/3$ with
  finite partial-sum certification) and the reductions `ProblemD → ProblemB → ProblemA`.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §1 (`tikzcd` implication diagram): `ProblemB.toProblemA`, `ProblemC.toProblemB`,
  `ProblemD.toProblemB`, `ProblemC.toProblemA`, `ProblemD.toProblemA`.
* §5 `\label{Optimisation:A}`: `ProblemA`, `problemA_iff`, `ProblemA.min_sigma_gt_one`,
  `ProblemA.omega_nonpos_Icc`, `ProblemA.anti_T`.
* §5.1 `\label{Optimisation:B}`: `ProblemB`, `problemB_iff`, `ProblemB.omega_nonpos_tail`,
  `ProblemB.toProblemA`.
* §5.2 `\label{Optimisation:C}`: `ProblemC`, `problemC_iff`, `ProblemC.toProblemB`,
  `ProblemC.toProblemA`.
* §5.2 `\label{Optimisation:D}`: `ProblemD`, `problemD_iff`, `ProblemD.mkOfUpperBound`,
  `ProblemD.anti_T`, `ProblemD.mono_K`, `ProblemD.toProblemB`, `ProblemD.toProblemA`.

## Formalization notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2610_16010

private lemma sigma0_lt_sigma2_of_thetaParam_pos {σ : ℝ × ℝ × ℝ}
    (h01 : σ.1 < σ.2.1) (hθ : 0 < thetaParam σ) : σ.1 < σ.2.2 := by
  rw [thetaParam_def, div_pos_iff_of_pos_right (sub_pos.mpr h01)] at hθ
  linarith

/-! ### Optimisation Problem A (`\label{Optimisation:A}`) -/

/-- **Optimisation Problem A** (`\label{Optimisation:A}`): admissibility conditions on
$(\boldsymbol{\sigma}, h, \eta, T)$ guaranteeing that the symmetrised zero weight is non-positive
above height $T$, the prime ideal kernel $\Xi_{\boldsymbol{\sigma}, h, \eta}(u)$ is non-negative
for all $u \ge 2$, and the archimedean coefficients $\Delta_{\mathbb{R}}$ and
$\Delta_{\mathbb{C}}$ are strictly positive. -/
structure ProblemA (σ : ℝ × ℝ × ℝ) (h η T : ℝ) : Prop where
  /-- Positivity margin $\sigma_0 > 1$. -/
  sigma0_gt_one : 1 < σ.1
  /-- Positivity margin $\sigma_2 > 1$. -/
  sigma2_gt_one : 1 < σ.2.2
  /-- Parameter ordering $\sigma_1 > \sigma_0$. -/
  sigma1_gt_sigma0 : σ.1 < σ.2.1
  /-- Lower bound $\eta \ge 0$ on the Stechkin weight. -/
  eta_nonneg : 0 ≤ η
  /-- Upper bound $\eta < 1$ on the Stechkin weight. -/
  eta_lt_one : η < 1
  /-- Non-negativity $h \ge 0$ of the Stechkin shift. -/
  h_nonneg : 0 ≤ h
  /-- Positivity $T > 0$ of the low-lying zero threshold. -/
  T_pos : 0 < T
  /-- Pointwise non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$ for
  $\beta \in [1/2, 1)$ and $\gamma \ge T$. -/
  omega_nonpos : ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0
  /-- Non-negativity $\Xi_{\boldsymbol{\sigma}, h, \eta}(u) \ge 0$ for all $u \ge 2$. -/
  xi_nonneg : ∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u
  /-- Strict positivity $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaR_pos : 0 < deltaR σ h η
  /-- Strict positivity $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaC_pos : 0 < deltaC σ h η

/-- Characterization of `ProblemA` as a conjunction of its admissibility conditions. -/
theorem problemA_iff (σ : ℝ × ℝ × ℝ) (h η T : ℝ) :
    ProblemA σ h η T ↔
      1 < σ.1 ∧ 1 < σ.2.2 ∧ σ.1 < σ.2.1 ∧ 0 ≤ η ∧ η < 1 ∧ 0 ≤ h ∧ 0 < T ∧
      (∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0) ∧
      (∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u) ∧
      0 < deltaR σ h η ∧ 0 < deltaC σ h η :=
  ⟨fun hA ↦ ⟨hA.sigma0_gt_one, hA.sigma2_gt_one, hA.sigma1_gt_sigma0, hA.eta_nonneg, hA.eta_lt_one,
      hA.h_nonneg, hA.T_pos, hA.omega_nonpos, hA.xi_nonneg, hA.deltaR_pos, hA.deltaC_pos⟩,
    fun ⟨h0, h2, h01, hη0, hη1, hh, hT, homega, hxi, hΔR, hΔC⟩ ↦
      ⟨h0, h2, h01, hη0, hη1, hh, hT, homega, hxi, hΔR, hΔC⟩⟩

/-- Combined margin $\min\{\sigma_0, \sigma_2\} > 1$ for any solution of `ProblemA`. -/
theorem ProblemA.min_sigma_gt_one {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    1 < min σ.1 σ.2.2 :=
  lt_min hA.sigma0_gt_one hA.sigma2_gt_one

/-- Positivity margin $\sigma_1 > 1$ for any solution of `ProblemA`. -/
theorem ProblemA.sigma1_gt_one {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    1 < σ.2.1 :=
  lt_trans hA.sigma0_gt_one hA.sigma1_gt_sigma0

/-- Extension of `ProblemA.omega_nonpos` to the closed strip $\beta \in [1/2, 1]$ by continuity
of $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$. -/
theorem ProblemA.omega_nonpos_Icc {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0 := by
  intro β hβ γ hγ
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt
  · have hcont2d :
        ContinuousOn (fun p : ℝ × ℝ ↦ omegaWeight σ p.1 p.2 h η)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) :=
      continuousOn_omegaWeight hA.sigma0_gt_one hA.sigma1_gt_sigma0 hA.sigma2_gt_one hA.h_nonneg
    have hcont : ContinuousOn (fun x : ℝ ↦ omegaWeight σ x γ h η) (Set.Icc (1 / 2 : ℝ) 1) :=
      hcont2d.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, Set.mem_univ γ⟩
    have hf_at : ContinuousWithinAt (fun x : ℝ ↦ omegaWeight σ x γ h η)
        (Set.Ico (1 / 2 : ℝ) 1) 1 :=
      (hcont 1 ⟨by norm_num, le_rfl⟩).mono Set.Ico_subset_Icc_self
    have : (𝓝[Set.Ico (1 / 2 : ℝ) 1] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ico (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        exact ⟨by norm_num, le_rfl⟩)
    exact le_of_tendsto hf_at.tendsto
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hA.omega_nonpos x hx γ hγ)
  · exact hA.omega_nonpos β ⟨hβ.1, hβ_lt⟩ γ hγ

/-- Extension of `ProblemA.omega_nonpos` to the full critical strip $\beta \in [0, 1]$ via the
reflection symmetry $\Omega_{\boldsymbol{\sigma}}(1 - \beta, \gamma; h, \eta) =
\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$. -/
theorem ProblemA.omega_nonpos_Icc_zero_one {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0 := by
  intro β hβ γ hγ
  rcases le_or_gt (1 / 2 : ℝ) β with hβhalf | hβhalf
  · exact hA.omega_nonpos_Icc β ⟨hβhalf, hβ.2⟩ γ hγ
  · rw [← omegaWeight_one_sub]
    exact hA.omega_nonpos_Icc (1 - β) ⟨by linarith, by linarith [hβ.1]⟩ γ hγ

/-- Extension of `ProblemA.omega_nonpos` to $|\gamma| \ge T$ and $\beta \in [0, 1]$ using evenness
in $\gamma$ and reflection symmetry in $\beta$. -/
theorem ProblemA.omega_nonpos_abs {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, T ≤ |γ| → omegaWeight σ β γ h η ≤ 0 := by
  intro β hβ γ hγ
  rcases le_or_gt 0 γ with h0 | h0
  · rw [abs_of_nonneg h0] at hγ
    exact hA.omega_nonpos_Icc_zero_one β hβ γ hγ
  · rw [abs_of_neg h0] at hγ
    rw [← omegaWeight_neg_gamma]
    exact hA.omega_nonpos_Icc_zero_one β hβ (-γ) hγ

/-- Threshold monotonicity for `ProblemA`: raising $T$ to $T' \ge T$ preserves admissibility. -/
theorem ProblemA.anti_T {σ : ℝ × ℝ × ℝ} {h η T T' : ℝ}
    (hA : ProblemA σ h η T) (hT : T ≤ T') : ProblemA σ h η T' :=
  { hA with
    T_pos := lt_of_lt_of_le hA.T_pos hT
    omega_nonpos := fun β hβ γ hγ ↦ hA.omega_nonpos β hβ γ (hT.trans hγ) }

/-! ### Optimisation Problem B (`\label{Optimisation:B}`) -/

/-- **Optimisation Problem B** (`\label{Optimisation:B}`): reduction of the unbounded height
condition in `ProblemA` to an analytic tail inequality at $T_0 > T$ plus non-positivity of
$\Omega_{\boldsymbol{\sigma}}$ on the compact rectangle $[1/2, 1] \times [T, T_0]$. -/
structure ProblemB (σ : ℝ × ℝ × ℝ) (h η T T₀ : ℝ) : Prop where
  /-- Positivity margin $\sigma_0 > 1$. -/
  sigma0_gt_one : 1 < σ.1
  /-- Positivity margin $\sigma_2 > 1$. -/
  sigma2_gt_one : 1 < σ.2.2
  /-- Parameter ordering $\sigma_1 > \sigma_0$. -/
  sigma1_gt_sigma0 : σ.1 < σ.2.1
  /-- Lower bound $\eta \ge 0$ on the Stechkin weight. -/
  eta_nonneg : 0 ≤ η
  /-- Upper bound $\eta < 1$ on the Stechkin weight. -/
  eta_lt_one : η < 1
  /-- Non-negativity $h \ge 0$ of the Stechkin shift. -/
  h_nonneg : 0 ≤ h
  /-- Positivity $T > 0$ of the low-lying zero threshold. -/
  T_pos : 0 < T
  /-- Separation $T < T_0$ between the low-zero and asymptotic tail thresholds. -/
  T_lt_T₀ : T < T₀
  /-- Analytic tail criterion
  $\max(0, J_6^* / T_0^2 + J_8^* / ((\sigma_1 - \sigma_0) T_0^4)) \le J_4$. -/
  tail_le_J4 : max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
      coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η
  /-- Compact-rectangle non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$
  for $\beta \in [1/2, 1]$ and $\gamma \in [T, T_0]$. -/
  omega_nonpos_compact : ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀,
      omegaWeight σ β γ h η ≤ 0
  /-- Non-negativity $\Xi_{\boldsymbol{\sigma}, h, \eta}(u) \ge 0$ for all $u \ge 2$. -/
  xi_nonneg : ∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u
  /-- Strict positivity $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaR_pos : 0 < deltaR σ h η
  /-- Strict positivity $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaC_pos : 0 < deltaC σ h η

/-- Characterization of `ProblemB` as a conjunction of its admissibility conditions. -/
theorem problemB_iff (σ : ℝ × ℝ × ℝ) (h η T T₀ : ℝ) :
    ProblemB σ h η T T₀ ↔
      1 < σ.1 ∧ 1 < σ.2.2 ∧ σ.1 < σ.2.1 ∧ 0 ≤ η ∧ η < 1 ∧ 0 ≤ h ∧ 0 < T ∧ T < T₀ ∧
      max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
        coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η ∧
      (∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀, omegaWeight σ β γ h η ≤ 0) ∧
      (∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u) ∧
      0 < deltaR σ h η ∧ 0 < deltaC σ h η :=
  ⟨fun hB ↦ ⟨hB.sigma0_gt_one, hB.sigma2_gt_one, hB.sigma1_gt_sigma0, hB.eta_nonneg, hB.eta_lt_one,
      hB.h_nonneg, hB.T_pos, hB.T_lt_T₀, hB.tail_le_J4, hB.omega_nonpos_compact, hB.xi_nonneg,
      hB.deltaR_pos, hB.deltaC_pos⟩,
    fun ⟨h0, h2, h01, hη0, hη1, hh, hT, hTT₀, htail, homega, hxi, hΔR, hΔC⟩ ↦
      ⟨h0, h2, h01, hη0, hη1, hh, hT, hTT₀, htail, homega, hxi, hΔR, hΔC⟩⟩

/-- Combined margin $\min\{\sigma_0, \sigma_2\} > 1$ for any solution of `ProblemB`. -/
theorem ProblemB.min_sigma_gt_one {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hB : ProblemB σ h η T T₀) :
    1 < min σ.1 σ.2.2 :=
  lt_min hB.sigma0_gt_one hB.sigma2_gt_one

/-- Positivity $T_0 > 0$ of the tail threshold in `ProblemB`. -/
theorem ProblemB.T₀_pos {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hB : ProblemB σ h η T T₀) : 0 < T₀ :=
  lt_trans hB.T_pos hB.T_lt_T₀

/-- Non-negativity $J_4(\boldsymbol{\sigma}; h, \eta) \ge 0$ implied by `ProblemB.tail_le_J4`. -/
theorem ProblemB.J4_nonneg {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hB : ProblemB σ h η T T₀) :
    0 ≤ coeffJ4Closed σ h η :=
  le_trans (le_max_left _ _) hB.tail_le_J4

/-- Tail non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$ for all
$\beta \in [1/2, 1]$ and $\gamma \ge T_0$ from `ProblemB`. -/
theorem ProblemB.omega_nonpos_tail {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hB : ProblemB σ h η T T₀) :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ : ℝ, T₀ ≤ γ → omegaWeight σ β γ h η ≤ 0 :=
  fun _ hβ _ hγ ↦ omegaWeight_nonpos_of_tail hB.sigma0_gt_one hB.sigma1_gt_sigma0 hB.sigma2_gt_one
    hB.h_nonneg hB.eta_nonneg hB.T₀_pos hB.tail_le_J4 hβ.1 hβ.2 hγ

/-- Combined non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$ for all
$\beta \in [1/2, 1]$ and $\gamma \ge T$ from `ProblemB`. -/
theorem ProblemB.omega_nonpos_Icc {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hB : ProblemB σ h η T T₀) :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0 := by
  intro β hβ γ hγ
  rcases le_or_gt γ T₀ with hle | hgt
  · exact hB.omega_nonpos_compact β hβ γ ⟨hγ, hle⟩
  · exact hB.omega_nonpos_tail β hβ γ hgt.le

/-- Threshold monotonicity for `ProblemB`: raising $T$ to $T' \in [T, T_0)$ preserves
admissibility. -/
theorem ProblemB.anti_T {σ : ℝ × ℝ × ℝ} {h η T T' T₀ : ℝ}
    (hB : ProblemB σ h η T T₀) (hT : T ≤ T') (hT' : T' < T₀) : ProblemB σ h η T' T₀ :=
  { hB with
    T_pos := lt_of_lt_of_le hB.T_pos hT
    T_lt_T₀ := hT'
    omega_nonpos_compact := fun β hβ γ hγ ↦
      hB.omega_nonpos_compact β hβ γ ⟨hT.trans hγ.1, hγ.2⟩ }

/-- Implication `ProblemB → ProblemA`: combining the compact verification on $[T, T_0]$ with the
analytic tail bound on $[T_0, \infty)$ yields `ProblemA`. -/
theorem ProblemB.toProblemA {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hB : ProblemB σ h η T T₀) :
    ProblemA σ h η T :=
  ⟨hB.sigma0_gt_one, hB.sigma2_gt_one, hB.sigma1_gt_sigma0, hB.eta_nonneg, hB.eta_lt_one,
    hB.h_nonneg, hB.T_pos, fun β hβ γ hγ ↦ hB.omega_nonpos_Icc β ⟨hβ.1, hβ.2.le⟩ γ hγ,
    hB.xi_nonneg, hB.deltaR_pos, hB.deltaC_pos⟩

/-! ### Optimisation Problem C (`\label{Optimisation:C}`) -/

/-- **Optimisation Problem C** (`\label{Optimisation:C}`): specialization of `ProblemB` replacing
the prime-kernel positivity condition $\Xi_{\boldsymbol{\sigma}, h, \eta}(u) \ge 0$ by the
sufficient closed-form parameter inequality $\theta(\boldsymbol{\sigma}) \ge 1/3$. -/
structure ProblemC (σ : ℝ × ℝ × ℝ) (h η T T₀ : ℝ) : Prop where
  /-- Positivity margin $\sigma_0 > 1$. -/
  sigma0_gt_one : 1 < σ.1
  /-- Positivity margin $\sigma_2 > 1$. -/
  sigma2_gt_one : 1 < σ.2.2
  /-- Parameter ordering $\sigma_1 > \sigma_0$. -/
  sigma1_gt_sigma0 : σ.1 < σ.2.1
  /-- Lower bound $\eta \ge 0$ on the Stechkin weight. -/
  eta_nonneg : 0 ≤ η
  /-- Upper bound $\eta < 1$ on the Stechkin weight. -/
  eta_lt_one : η < 1
  /-- Non-negativity $h \ge 0$ of the Stechkin shift. -/
  h_nonneg : 0 ≤ h
  /-- Positivity $T > 0$ of the low-lying zero threshold. -/
  T_pos : 0 < T
  /-- Separation $T < T_0$ between the low-zero and asymptotic tail thresholds. -/
  T_lt_T₀ : T < T₀
  /-- Analytic tail criterion
  $\max(0, J_6^* / T_0^2 + J_8^* / ((\sigma_1 - \sigma_0) T_0^4)) \le J_4$. -/
  tail_le_J4 : max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
      coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η
  /-- Compact-rectangle non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$
  for $\beta \in [1/2, 1]$ and $\gamma \in [T, T_0]$. -/
  omega_nonpos_compact : ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀,
      omegaWeight σ β γ h η ≤ 0
  /-- Interpolation threshold $\theta(\boldsymbol{\sigma}) \ge 1/3$ ensuring $W_\theta > 0$ on
  $(0, \infty)$. -/
  one_third_le_theta : 1 / 3 ≤ thetaParam σ
  /-- Strict positivity $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaR_pos : 0 < deltaR σ h η
  /-- Strict positivity $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaC_pos : 0 < deltaC σ h η

/-- Characterization of `ProblemC` as a conjunction of its admissibility conditions. -/
theorem problemC_iff (σ : ℝ × ℝ × ℝ) (h η T T₀ : ℝ) :
    ProblemC σ h η T T₀ ↔
      1 < σ.1 ∧ 1 < σ.2.2 ∧ σ.1 < σ.2.1 ∧ 0 ≤ η ∧ η < 1 ∧ 0 ≤ h ∧ 0 < T ∧ T < T₀ ∧
      max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
        coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η ∧
      (∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀, omegaWeight σ β γ h η ≤ 0) ∧
      1 / 3 ≤ thetaParam σ ∧ 0 < deltaR σ h η ∧ 0 < deltaC σ h η :=
  ⟨fun hC ↦ ⟨hC.sigma0_gt_one, hC.sigma2_gt_one, hC.sigma1_gt_sigma0, hC.eta_nonneg, hC.eta_lt_one,
      hC.h_nonneg, hC.T_pos, hC.T_lt_T₀, hC.tail_le_J4, hC.omega_nonpos_compact,
      hC.one_third_le_theta, hC.deltaR_pos, hC.deltaC_pos⟩,
    fun ⟨h0, h2, h01, hη0, hη1, hh, hT, hTT₀, htail, homega, hθ, hΔR, hΔC⟩ ↦
      ⟨h0, h2, h01, hη0, hη1, hh, hT, hTT₀, htail, homega, hθ, hΔR, hΔC⟩⟩

/-- Combined margin $\min\{\sigma_0, \sigma_2\} > 1$ for any solution of `ProblemC`. -/
theorem ProblemC.min_sigma_gt_one {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hC : ProblemC σ h η T T₀) :
    1 < min σ.1 σ.2.2 :=
  lt_min hC.sigma0_gt_one hC.sigma2_gt_one

/-- Parameter ordering $\sigma_0 < \sigma_2$ implied by $\theta(\boldsymbol{\sigma}) \ge 1/3$ in
`ProblemC`. -/
theorem ProblemC.sigma0_lt_sigma2 {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hC : ProblemC σ h η T T₀) :
    σ.1 < σ.2.2 :=
  sigma0_lt_sigma2_of_thetaParam_pos hC.sigma1_gt_sigma0
    (lt_of_lt_of_le (by norm_num) hC.one_third_le_theta)

/-- Non-negativity of the prime-ideal kernel $\Xi_{\boldsymbol{\sigma}, h, \eta}(u) \ge 0$ for
all $u \ge 2$ from `ProblemC`. -/
theorem ProblemC.xi_nonneg {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hC : ProblemC σ h η T T₀) :
    ∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u := by
  intro u hu
  have hu_pos : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
  rw [← primeTermXiStar_log hu_pos]
  exact primeTermXiStar_nonneg_of_one_third_le (by linarith [hC.sigma0_gt_one]) hC.sigma1_gt_sigma0
    hC.h_nonneg hC.eta_lt_one.le hC.one_third_le_theta hlog_pos

/-- Threshold monotonicity for `ProblemC`: raising $T$ to $T' \in [T, T_0)$ preserves
admissibility. -/
theorem ProblemC.anti_T {σ : ℝ × ℝ × ℝ} {h η T T' T₀ : ℝ}
    (hC : ProblemC σ h η T T₀) (hT : T ≤ T') (hT' : T' < T₀) : ProblemC σ h η T' T₀ :=
  { hC with
    T_pos := lt_of_lt_of_le hC.T_pos hT
    T_lt_T₀ := hT'
    omega_nonpos_compact := fun β hβ γ hγ ↦
      hC.omega_nonpos_compact β hβ γ ⟨hT.trans hγ.1, hγ.2⟩ }

/-- Implication `ProblemC → ProblemB`: when $\theta(\boldsymbol{\sigma}) \ge 1/3$, every summand
of $\Xi^*_{\boldsymbol{\sigma}, h, \eta}$ is non-negative, yielding `ProblemB`. -/
theorem ProblemC.toProblemB {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hC : ProblemC σ h η T T₀) :
    ProblemB σ h η T T₀ :=
  ⟨hC.sigma0_gt_one, hC.sigma2_gt_one, hC.sigma1_gt_sigma0, hC.eta_nonneg, hC.eta_lt_one,
    hC.h_nonneg, hC.T_pos, hC.T_lt_T₀, hC.tail_le_J4, hC.omega_nonpos_compact, hC.xi_nonneg,
    hC.deltaR_pos, hC.deltaC_pos⟩

/-- Composite implication `ProblemC → ProblemA` through `ProblemB`. -/
theorem ProblemC.toProblemA {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} (hC : ProblemC σ h η T T₀) :
    ProblemA σ h η T :=
  hC.toProblemB.toProblemA

/-! ### Optimisation Problem D (`\label{Optimisation:D}`) -/

/-- **Optimisation Problem D** (`\label{Optimisation:D}`): reduction of `ProblemB` in the regime
$0 < \theta(\boldsymbol{\sigma}) < 1/3$ by certifying non-negativity of a finite partial prime sum
$S_{Kv}(t)$ on the compact interval $[\log 2, x_\theta^{\mathrm{u}} / (\sigma_1 - \sigma_0)]$ for
some upper enclosure $x_\theta^{\mathrm{u}} > x_\theta$ and positive truncation multiplier
$K \ge 1$. -/
structure ProblemD (σ : ℝ × ℝ × ℝ) (h η T T₀ : ℝ) (K : ℕ) : Prop where
  /-- Positivity margin $\sigma_0 > 1$. -/
  sigma0_gt_one : 1 < σ.1
  /-- Positivity margin $\sigma_2 > 1$. -/
  sigma2_gt_one : 1 < σ.2.2
  /-- Parameter ordering $\sigma_1 > \sigma_0$. -/
  sigma1_gt_sigma0 : σ.1 < σ.2.1
  /-- Lower bound $\eta \ge 0$ on the Stechkin weight. -/
  eta_nonneg : 0 ≤ η
  /-- Upper bound $\eta < 1$ on the Stechkin weight. -/
  eta_lt_one : η < 1
  /-- Non-negativity $h \ge 0$ of the Stechkin shift. -/
  h_nonneg : 0 ≤ h
  /-- Positivity $T > 0$ of the low-lying zero threshold. -/
  T_pos : 0 < T
  /-- Separation $T < T_0$ between the low-zero and asymptotic tail thresholds. -/
  T_lt_T₀ : T < T₀
  /-- Positive truncation multiplier $K \ge 1$. -/
  K_pos : 1 ≤ K
  /-- Analytic tail criterion
  $\max(0, J_6^* / T_0^2 + J_8^* / ((\sigma_1 - \sigma_0) T_0^4)) \le J_4$. -/
  tail_le_J4 : max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
      coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η
  /-- Compact-rectangle non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$
  for $\beta \in [1/2, 1]$ and $\gamma \in [T, T_0]$. -/
  omega_nonpos_compact : ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀,
      omegaWeight σ β γ h η ≤ 0
  /-- Positivity $0 < \theta(\boldsymbol{\sigma})$ of the interpolation parameter. -/
  theta_pos : 0 < thetaParam σ
  /-- Upper bound $\theta(\boldsymbol{\sigma}) < 1/3$ placing $W_\theta$ in the unique-root
  regime. -/
  theta_lt_one_third : thetaParam σ < 1 / 3
  /-- Existence of an upper enclosure $x_\theta^{\mathrm{u}} > x_\theta$ such that
  $S_{Kv}(t) \ge 0$ for all $t \in [\log 2, x_\theta^{\mathrm{u}} / (\sigma_1 - \sigma_0)]$. -/
  partialPrimeSum_nonneg : ∃ xu : ℝ, xTheta (thetaParam σ) < xu ∧
      ∀ t ∈ Set.Icc (Real.log 2) (xu / (σ.2.1 - σ.1)),
        0 ≤ partialPrimeSum σ h η (K * primeTruncIdx σ xu) t
  /-- Strict positivity $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaR_pos : 0 < deltaR σ h η
  /-- Strict positivity $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
  deltaC_pos : 0 < deltaC σ h η

/-- Characterization of `ProblemD` as a conjunction of its admissibility conditions. -/
theorem problemD_iff (σ : ℝ × ℝ × ℝ) (h η T T₀ : ℝ) (K : ℕ) :
    ProblemD σ h η T T₀ K ↔
      1 < σ.1 ∧ 1 < σ.2.2 ∧ σ.1 < σ.2.1 ∧ 0 ≤ η ∧ η < 1 ∧ 0 ≤ h ∧ 0 < T ∧ T < T₀ ∧ 1 ≤ K ∧
      max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
        coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η ∧
      (∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀, omegaWeight σ β γ h η ≤ 0) ∧
      0 < thetaParam σ ∧ thetaParam σ < 1 / 3 ∧
      (∃ xu : ℝ, xTheta (thetaParam σ) < xu ∧
        ∀ t ∈ Set.Icc (Real.log 2) (xu / (σ.2.1 - σ.1)),
          0 ≤ partialPrimeSum σ h η (K * primeTruncIdx σ xu) t) ∧
      0 < deltaR σ h η ∧ 0 < deltaC σ h η :=
  ⟨fun hD ↦ ⟨hD.sigma0_gt_one, hD.sigma2_gt_one, hD.sigma1_gt_sigma0, hD.eta_nonneg, hD.eta_lt_one,
      hD.h_nonneg, hD.T_pos, hD.T_lt_T₀, hD.K_pos, hD.tail_le_J4, hD.omega_nonpos_compact,
      hD.theta_pos, hD.theta_lt_one_third, hD.partialPrimeSum_nonneg, hD.deltaR_pos, hD.deltaC_pos⟩,
    fun ⟨h0, h2, h01, hη0, hη1, hh, hT, hTT₀, hK, htail, homega, hθ0, hθ1, hS, hΔR, hΔC⟩ ↦
      ⟨h0, h2, h01, hη0, hη1, hh, hT, hTT₀, hK, htail, homega, hθ0, hθ1, hS, hΔR, hΔC⟩⟩

/-- Constructor for `ProblemD` from an explicit positive upper enclosure $x_u > 0$ certified via
$W_{\theta(\boldsymbol{\sigma})}(x_u) > 0$ and compact non-negativity of $S_{Kv}(t)$. The margin
$\sigma_2 > 1$ is deduced automatically from $\sigma_0 > 1$, $\sigma_1 > \sigma_0$, and
$\theta(\boldsymbol{\sigma}) > 0$. -/
theorem ProblemD.mkOfUpperBound {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ} {xu : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hh : 0 ≤ h)
    (hT : 0 < T) (hTT₀ : T < T₀) (hK : 1 ≤ K)
    (htail : max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
      coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η)
    (homega : ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc T T₀,
      omegaWeight σ β γ h η ≤ 0)
    (hθ0 : 0 < thetaParam σ) (hθ1 : thetaParam σ < 1 / 3)
    (hxu_pos : 0 < xu) (hw : 0 < wTheta (thetaParam σ) xu)
    (hS : ∀ t ∈ Set.Icc (Real.log 2) (xu / (σ.2.1 - σ.1)),
      0 ≤ partialPrimeSum σ h η (K * primeTruncIdx σ xu) t)
    (hΔR : 0 < deltaR σ h η) (hΔC : 0 < deltaC σ h η) :
    ProblemD σ h η T T₀ K :=
  ⟨h0, lt_trans h0 (sigma0_lt_sigma2_of_thetaParam_pos h01 hθ0), h01, hη0, hη1, hh, hT, hTT₀, hK,
    htail, homega, hθ0, hθ1, ⟨xu, xTheta_lt_of_wTheta_pos hθ0 hθ1 hxu_pos hw, hS⟩, hΔR, hΔC⟩

/-- Combined margin $\min\{\sigma_0, \sigma_2\} > 1$ for any solution of `ProblemD`. -/
theorem ProblemD.min_sigma_gt_one {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) : 1 < min σ.1 σ.2.2 :=
  lt_min hD.sigma0_gt_one hD.sigma2_gt_one

/-- Parameter ordering $\sigma_0 < \sigma_2$ implied by $\theta(\boldsymbol{\sigma}) > 0$ in
`ProblemD`. -/
theorem ProblemD.sigma0_lt_sigma2 {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) : σ.1 < σ.2.2 :=
  sigma0_lt_sigma2_of_thetaParam_pos hD.sigma1_gt_sigma0 hD.theta_pos

/-- Parameter ordering $\sigma_2 < \sigma_1$ implied by $\theta(\boldsymbol{\sigma}) < 1/3$ in
`ProblemD`. -/
theorem ProblemD.sigma2_lt_sigma1 {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) : σ.2.2 < σ.2.1 := by
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr hD.sigma1_gt_sigma0
  have hθ := hD.theta_lt_one_third
  rw [thetaParam_def, div_lt_iff₀ hd] at hθ
  linarith

/-- Non-negativity of the prime-ideal kernel $\Xi_{\boldsymbol{\sigma}, h, \eta}(u) \ge 0$ for
all $u \ge 2$ from `ProblemD`. -/
theorem ProblemD.xi_nonneg {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) : ∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u := by
  obtain ⟨xu, hxu_lt, hS⟩ := hD.partialPrimeSum_nonneg
  intro u hu
  have hu_pos : 0 < u := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  rw [← primeTermXiStar_log hu_pos]
  rcases le_or_gt (Real.log u) (xu / (σ.2.1 - σ.1)) with hle | hgt
  · exact (hS (Real.log u) ⟨hlog_ge, hle⟩).trans
      (partialPrimeSum_le_primeTermXiStar (by linarith [hD.sigma0_gt_one]) hD.sigma1_gt_sigma0
        hD.h_nonneg hD.eta_lt_one.le hD.theta_pos hD.theta_lt_one_third hxu_lt.le hD.K_pos hlog_ge)
  · exact primeTermXiStar_nonneg_of_ge_div (by linarith [hD.sigma0_gt_one]) hD.sigma1_gt_sigma0
      hD.h_nonneg hD.eta_lt_one.le hD.theta_pos hD.theta_lt_one_third hxu_lt.le hgt.le

/-- Threshold monotonicity for `ProblemD`: raising $T$ to $T' \in [T, T_0)$ preserves
admissibility. -/
theorem ProblemD.anti_T {σ : ℝ × ℝ × ℝ} {h η T T' T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) (hT : T ≤ T') (hT' : T' < T₀) : ProblemD σ h η T' T₀ K :=
  { hD with
    T_pos := lt_of_lt_of_le hD.T_pos hT
    T_lt_T₀ := hT'
    omega_nonpos_compact := fun β hβ γ hγ ↦
      hD.omega_nonpos_compact β hβ γ ⟨hT.trans hγ.1, hγ.2⟩ }

/-- Truncation monotonicity for `ProblemD`: increasing the multiplier $K$ to $K' \ge K$ adds only
non-negative tail terms and preserves admissibility. -/
theorem ProblemD.mono_K {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K K' : ℕ}
    (hD : ProblemD σ h η T T₀ K) (hKK' : K ≤ K') : ProblemD σ h η T T₀ K' := by
  obtain ⟨xu, hxu_lt, hS⟩ := hD.partialPrimeSum_nonneg
  refine { hD with K_pos := le_trans hD.K_pos hKK', partialPrimeSum_nonneg := ⟨xu, hxu_lt, ?_⟩ }
  intro t ht
  set v : ℕ := primeTruncIdx σ xu
  have hmul : K' * v = K * v + (K' - K) * v := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hKK']
  have hle : partialPrimeSum σ h η (K * v) t ≤ partialPrimeSum σ h η (K' * v) t := by
    rw [partialPrimeSum_def, partialPrimeSum_def, hmul, Finset.sum_range_add]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
    have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr hD.sigma1_gt_sigma0
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htpos : 0 < t := lt_of_lt_of_le hlog2 ht.1
    have hv_le : xu / ((σ.2.1 - σ.1) * Real.log 2) ≤ (v : ℝ) := by
      dsimp [v]; rw [primeTruncIdx_def]; exact Nat.le_ceil _
    have hkv : (v : ℝ) ≤ ((K * v + k : ℕ) : ℝ) + 1 := by
      have hcast : (v : ℝ) ≤ ((K * v + k : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_left v hD.K_pos) (Nat.le_add_right _ _)
      linarith
    have harg : xTheta (thetaParam σ) ≤ (σ.2.1 - σ.1) * (((K * v + k : ℕ) : ℝ) + 1) * t := by
      have h1 : xu ≤ (σ.2.1 - σ.1) * Real.log 2 * (v : ℝ) := by
        linarith [(div_le_iff₀ (mul_pos hd hlog2)).mp hv_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) v, mul_le_mul_of_nonneg_left hkv hd.le,
        mul_le_mul_of_nonneg_left ht.1 hd.le]
    have hshift_nonneg :
        0 ≤ 1 - η * Real.exp (-h * (((K * v + k : ℕ) : ℝ) + 1) * t) := by
      have hprod : 0 ≤ h * (((K * v + k : ℕ) : ℝ) + 1) * t :=
        mul_nonneg (mul_nonneg hD.h_nonneg (by positivity)) htpos.le
      have hexp1 : Real.exp (-h * (((K * v + k : ℕ) : ℝ) + 1) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [hD.eta_nonneg, hD.eta_lt_one, Real.exp_pos (-h * (((K * v + k : ℕ) : ℝ) + 1) * t)]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_pos _).le hshift_nonneg) (by positivity))
      (wTheta_nonneg_of_xTheta_le hD.theta_pos hD.theta_lt_one_third harg)
  exact (hS t ht).trans hle

/-- Implication `ProblemD → ProblemB`: combining the compact finite-sum verification on
$[\log 2, x_\theta^{\mathrm{u}} / (\sigma_1 - \sigma_0)]$ with the tail criterion on
$[x_\theta^{\mathrm{u}} / (\sigma_1 - \sigma_0), \infty)$ yields `ProblemB`. -/
theorem ProblemD.toProblemB {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) : ProblemB σ h η T T₀ :=
  ⟨hD.sigma0_gt_one, hD.sigma2_gt_one, hD.sigma1_gt_sigma0, hD.eta_nonneg, hD.eta_lt_one,
    hD.h_nonneg, hD.T_pos, hD.T_lt_T₀, hD.tail_le_J4, hD.omega_nonpos_compact, hD.xi_nonneg,
    hD.deltaR_pos, hD.deltaC_pos⟩

/-- Composite implication `ProblemD → ProblemA` through `ProblemB`. -/
theorem ProblemD.toProblemA {σ : ℝ × ℝ × ℝ} {h η T T₀ : ℝ} {K : ℕ}
    (hD : ProblemD σ h η T T₀ K) : ProblemA σ h η T :=
  hD.toProblemB.toProblemA

end Papers.arxiv_2610_16010
