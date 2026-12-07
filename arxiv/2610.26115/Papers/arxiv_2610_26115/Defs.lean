module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Ivanchenko, Rostyslav Yamnenko,
   "Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional
   reduction of multivariate-t integrals", arXiv:2610.26115v1, https://arxiv.org/abs/2610.26115v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Core Definitions and Integral Representations (`arXiv:2610.26115`)

Defines the standard normal density and distribution function, the chi-square root-scale
density `f_ν(w)` (`eq:wdensity`), Dunnett's unreduced and dimension-reduced multivariate-`t`
integrals (`eq:6`, `eq:7`, `eq:reduced`, `eq:reduced-one`, `eq:mm-one`, `eq:mm-two`, `eq:mvt`,
`eq:mvt-lambda`), the Pearson--Hartley and Tukey studentized-range integrals
(`eq:pearson-hartley`, `eq:tukey-student`), and the `N`-way block integrals (`eq:mm-blocks`,
`eq:tukey-blocks`).
-/

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2610_26115

public section

/-- Standard normal probability density function `φ(u)` on `ℝ`. -/
noncomputable def stdNormalPDF (u : ℝ) : ℝ :=
  gaussianPDFReal 0 1 u

/-- Standard normal cumulative distribution function `Φ(x)` on `ℝ`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Density `f_ν(w)` of the standardized chi-square scale `w = √(χ²_ν / ν)` for `w > 0`,
and `0` for `w ≤ 0` (`eq:wdensity`). -/
noncomputable def chiSqScalePDF (ν w : ℝ) : ℝ :=
  if 0 < w then
    ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) *
      w ^ (ν - 1) * Real.exp (-ν * w ^ 2 / 2)
  else
    0

/-- One-sided Dunnett scale-mixture integral `∫₀^∞ F(d' s, ..., d' s) p(s) ds` (`eq:6`). -/
noncomputable def dunnettOneSidedIntegral (F : ℝ → ℝ) (p : ℝ → ℝ) (d' : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), F (d' * s) * p s

/-- Two-sided Dunnett scale-mixture integral `∫₀^∞ G(d'' s, ..., d'' s) p(s) ds` (`eq:7`). -/
noncomputable def dunnettTwoSidedIntegral (G : ℝ → ℝ) (p : ℝ → ℝ) (d'' : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), G (d'' * s) * p s

/-- Reduced double integral `P(d')` for one-sided equicorrelated Dunnett contrasts
with correlation `ρ ∈ [0, 1)` and `ν` degrees of freedom (`eq:reduced-one`). -/
noncomputable def dunnettReducedOneSided (p : ℕ) (ρ ν d' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ u : ℝ, (stdNormalCDF ((d' * w - √ρ * u) / √(1 - ρ))) ^ p * stdNormalPDF u) *
      chiSqScalePDF ν w

/-- Reduced double integral `P(d'')` for two-sided equicorrelated Dunnett contrasts
with correlation `ρ ∈ [0, 1)` and `ν` degrees of freedom (`eq:reduced`). -/
noncomputable def dunnettReducedTwoSided (p : ℕ) (ρ ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ u : ℝ,
      (stdNormalCDF ((d'' * w + √ρ * u) / √(1 - ρ)) -
        stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - ρ))) ^ p * stdNormalPDF u) *
      chiSqScalePDF ν w

/-- Balanced mixed-model one-sided Dunnett double integral (`eq:mm-one`, i.e. `ρ = 1/2`). -/
noncomputable def mixedModelOneSided (p : ℕ) (ν d' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ v : ℝ, (stdNormalCDF (v + d' * w * √2)) ^ p * stdNormalPDF v) *
      chiSqScalePDF ν w

/-- Balanced mixed-model two-sided Dunnett double integral (`eq:mm-two`, i.e. `ρ = 1/2`). -/
noncomputable def mixedModelTwoSided (p : ℕ) (ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ v : ℝ,
      (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ p *
        stdNormalPDF v) *
      chiSqScalePDF ν w

/-- Product-correlation one-sided Dunnett double integral with loadings `λ_i`
(`eq:mvt-lambda` one-sided / `eq:reduced-lambda`). -/
noncomputable def productLoadingOneSided {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (ν d' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ u : ℝ,
      (∏ i ∈ s, stdNormalCDF ((d' * w - lam i * u) / √(1 - lam i ^ 2))) *
        stdNormalPDF u) *
      chiSqScalePDF ν w

/-- Product-correlation two-sided Dunnett double integral with loadings `λ_i`
(`eq:mvt-lambda` two-sided). -/
noncomputable def productLoadingTwoSided {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ u : ℝ,
      (∏ i ∈ s,
        (stdNormalCDF ((d'' * w + lam i * u) / √(1 - lam i ^ 2)) -
          stdNormalCDF ((-d'' * w + lam i * u) / √(1 - lam i ^ 2)))) *
        stdNormalPDF u) *
      chiSqScalePDF ν w

/-- Pearson--Hartley integral `P(W ≤ q)` for the range `W = max_i Z_i - min_i Z_i` of
`k` independent standard normal variables (`eq:pearson-hartley`). -/
noncomputable def pearsonHartleyIntegral (k : ℕ) (q : ℝ) : ℝ :=
  (k : ℝ) * ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (x + q) - stdNormalCDF x) ^ (k - 1)

/-- Studentized-range double integral `P(Q ≤ q)` on `ν` degrees of freedom
(`eq:tukey-student`). -/
noncomputable def tukeyStudentizedRangeIntegral (k : ℕ) (ν q : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), pearsonHartleyIntegral k (q * w) * chiSqScalePDF ν w

/-- `N`-way mixed-model Dunnett block integral across `K` independent slices of `q`
equicorrelated comparisons at correlation `1/2` (`eq:mm-blocks`). -/
noncomputable def nWayDunnettBlockIntegral (K q : ℕ) (ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ v : ℝ,
      (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ q *
        stdNormalPDF v) ^ K *
      chiSqScalePDF ν w

/-- `N`-way mixed-model one-sided Dunnett block integral (`eq:mm-blocks` one-sided). -/
noncomputable def nWayDunnettOneSidedBlockIntegral (K q : ℕ) (ν d' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ v : ℝ, (stdNormalCDF (v + d' * w * √2)) ^ q * stdNormalPDF v) ^ K *
      chiSqScalePDF ν w

/-- `N`-way mixed-model Tukey studentized-range block integral across `K` independent slices
of `k` levels (`eq:tukey-blocks`). -/
noncomputable def nWayTukeyBlockIntegral (K k : ℕ) (ν dT : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), (pearsonHartleyIntegral k (dT * w * √2)) ^ K * chiSqScalePDF ν w

theorem stdNormalPDF_def (u : ℝ) :
    stdNormalPDF u = gaussianPDFReal 0 1 u := by
  unfold stdNormalPDF
  rfl

@[simp]
theorem stdNormalPDF_apply (u : ℝ) :
    stdNormalPDF u = (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [stdNormalPDF_def, gaussianPDFReal_def]
  simp

theorem stdNormalPDF_nonneg (u : ℝ) : 0 ≤ stdNormalPDF u := by
  rw [stdNormalPDF_def]
  exact gaussianPDFReal_nonneg 0 1 u

theorem stdNormalPDF_pos (u : ℝ) : 0 < stdNormalPDF u := by
  rw [stdNormalPDF_def]
  exact gaussianPDFReal_pos 0 1 u one_ne_zero

theorem stdNormalPDF_neg (u : ℝ) : stdNormalPDF (-u) = stdNormalPDF u := by
  simp

theorem measurable_stdNormalPDF : Measurable stdNormalPDF := by
  have h : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [h]
  exact measurable_gaussianPDFReal 0 1

theorem integrable_stdNormalPDF : Integrable stdNormalPDF := by
  have h : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [h]
  exact integrable_gaussianPDFReal 0 1

theorem integral_stdNormalPDF_eq_one : ∫ u : ℝ, stdNormalPDF u = 1 := by
  simp_rw [stdNormalPDF_def]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = cdf (gaussianReal 0 1) x := by
  unfold stdNormalCDF
  rfl

@[simp]
theorem stdNormalCDF_neg (x : ℝ) :
    stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x :=
  (stdNormalCDF_pos x).le

theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 :=
  (stdNormalCDF_lt_one x).le

theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := by
  intro x y hxy
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy

theorem monotone_stdNormalCDF : Monotone stdNormalCDF :=
  strictMono_stdNormalCDF.monotone

theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have h : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [h, stdNormalPDF_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

theorem measurable_stdNormalCDF : Measurable stdNormalCDF :=
  monotone_stdNormalCDF.measurable

/-- Symmetry of symmetric-interval standard normal probability:
`Φ(a + b) - Φ(-a + b) = Φ(a - b) - Φ(-a - b)` (used between `eq:cond-two` and
`eq:reduced`). -/
theorem stdNormalCDF_twoSided_symm (a b : ℝ) :
    stdNormalCDF (a + b) - stdNormalCDF (-a + b) =
      stdNormalCDF (a - b) - stdNormalCDF (-a - b) := by
  have h1 : -a + b = -(a - b) := by ring
  have h2 : a + b = -(-a - b) := by ring
  rw [h1, h2, stdNormalCDF_neg, stdNormalCDF_neg]
  ring

theorem chiSqScalePDF_def (ν w : ℝ) :
    chiSqScalePDF ν w =
      if 0 < w then
        ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) *
          w ^ (ν - 1) * Real.exp (-ν * w ^ 2 / 2)
      else
        0 := by
  unfold chiSqScalePDF
  rfl

@[simp]
theorem chiSqScalePDF_of_pos {ν w : ℝ} (hw : 0 < w) :
    chiSqScalePDF ν w =
      ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) *
        w ^ (ν - 1) * Real.exp (-ν * w ^ 2 / 2) := by
  rw [chiSqScalePDF_def]
  exact ite_eq_left_iff.mpr fun h => (h hw).elim

@[simp]
theorem chiSqScalePDF_of_nonpos {ν w : ℝ} (hw : w ≤ 0) :
    chiSqScalePDF ν w = 0 := by
  rw [chiSqScalePDF_def]
  exact ite_eq_right_iff.mpr fun h => (not_lt.mpr hw h).elim

theorem chiSqScalePDF_nonneg {ν : ℝ} (hν : 0 ≤ ν) (w : ℝ) :
    0 ≤ chiSqScalePDF ν w := by
  by_cases hw : 0 < w
  · rw [chiSqScalePDF_of_pos hw]
    positivity
  · simp [not_lt.mp hw]

theorem measurable_chiSqScalePDF (ν : ℝ) : Measurable (chiSqScalePDF ν) := by
  have h : chiSqScalePDF ν = fun w =>
      if 0 < w then
        ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) *
          w ^ (ν - 1) * Real.exp (-ν * w ^ 2 / 2)
      else
        0 := funext (chiSqScalePDF_def ν)
  rw [h]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- Relation between the scale density `f_ν(w)` (`eq:wdensity`) and the chi-square PDF
`chiSquaredPDFReal ν (ν * w ^ 2)` for `w > 0` and `ν > 0`. -/
theorem chiSqScalePDF_eq_two_mul_nu_mul_chiSquaredPDFReal {ν w : ℝ} (hν : 0 < ν) (hw : 0 < w) :
    chiSqScalePDF ν w = 2 * ν * w * TauCeti.Probability.chiSquaredPDFReal ν (ν * w ^ 2) := by
  have hxw : 0 ≤ ν * w ^ 2 := by positivity
  rw [chiSqScalePDF_of_pos hw, TauCeti.Probability.chiSquaredPDFReal_of_nonneg hxw]
  have hmul : (ν * w ^ 2) ^ (ν / 2 - 1) = ν ^ (ν / 2 - 1) * (w ^ 2) ^ (ν / 2 - 1) :=
    Real.mul_rpow hν.le (sq_nonneg w)
  have hwpow : (w ^ 2) ^ (ν / 2 - 1) = w ^ (ν - 2) := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le]
    congr 1
    ring
  have hnu1 : ν * ν ^ (ν / 2 - 1) = ν ^ (ν / 2) := by
    calc
      ν * ν ^ (ν / 2 - 1) = ν ^ (1 : ℝ) * ν ^ (ν / 2 - 1) := by rw [Real.rpow_one]
      _ = ν ^ (1 + (ν / 2 - 1)) := (Real.rpow_add hν 1 (ν / 2 - 1)).symm
      _ = ν ^ (ν / 2) := by congr 1; ring
  have hw1 : w * w ^ (ν - 2) = w ^ (ν - 1) := by
    calc
      w * w ^ (ν - 2) = w ^ (1 : ℝ) * w ^ (ν - 2) := by rw [Real.rpow_one]
      _ = w ^ (1 + (ν - 2)) := (Real.rpow_add hw 1 (ν - 2)).symm
      _ = w ^ (ν - 1) := by congr 1; ring
  have h2 : (2 : ℝ) ^ (ν / 2) = (2 : ℝ) * (2 : ℝ) ^ (ν / 2 - 1) := by
    calc
      (2 : ℝ) ^ (ν / 2) = (2 : ℝ) ^ (1 + (ν / 2 - 1)) := by congr 1; ring
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (ν / 2 - 1) :=
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (ν / 2 - 1)
      _ = (2 : ℝ) * (2 : ℝ) ^ (ν / 2 - 1) := by rw [Real.rpow_one]
  rw [hmul, hwpow, ← hnu1, ← hw1, h2]
  field_simp

theorem dunnettReducedOneSided_def (p : ℕ) (ρ ν d' : ℝ) :
    dunnettReducedOneSided p ρ ν d' =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ, (stdNormalCDF ((d' * w - √ρ * u) / √(1 - ρ))) ^ p * stdNormalPDF u) *
          chiSqScalePDF ν w := by
  unfold dunnettReducedOneSided; rfl

theorem dunnettReducedTwoSided_def (p : ℕ) (ρ ν d'' : ℝ) :
    dunnettReducedTwoSided p ρ ν d'' =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ,
          (stdNormalCDF ((d'' * w + √ρ * u) / √(1 - ρ)) -
            stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - ρ))) ^ p * stdNormalPDF u) *
          chiSqScalePDF ν w := by
  unfold dunnettReducedTwoSided; rfl

theorem nWayTukeyBlockIntegral_def (K k : ℕ) (ν dT : ℝ) :
    nWayTukeyBlockIntegral K k ν dT =
      ∫ w in Ioi (0 : ℝ), (pearsonHartleyIntegral k (dT * w * √2)) ^ K * chiSqScalePDF ν w := by
  unfold nWayTukeyBlockIntegral; rfl

theorem pearsonHartleyIntegral_def (k : ℕ) (q : ℝ) :
    pearsonHartleyIntegral k q =
      (k : ℝ) * ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (x + q) - stdNormalCDF x) ^ (k - 1) := by
  unfold pearsonHartleyIntegral; rfl

end

end Papers.arxiv_2610_26115
