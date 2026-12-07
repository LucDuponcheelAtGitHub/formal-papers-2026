module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions for the Eco-Evolutionary SIR Model (`arXiv:2609.30515v1`)

Defines the cross-immunity kernel predicates, exponential cross-immunity kernel, dimensional and
non-dimensional eco-evolutionary SIR PDE systems, traveling pulse ODEs, WKB Gaussian and
recovered asymptotic profiles, small-`m` integral functionals, and large-`m` total infected
population and optimal virulence functions.

## Main declarations

* `Papers.arxiv_2609_30515.IsCrossImmunityKernel`, `IsNormalizedKernel`, `expKernel`:
  Cross-immunity kernel assumptions and the explicit exponential kernel.
* `Papers.arxiv_2609_30515.IsDimSIRSolution`, `IsNonDimSIRSolution`:
  Dimensional and non-dimensional nonlocal reaction-diffusion SIR systems.
* `Papers.arxiv_2609_30515.IsTravelingPulse`, `endemicN`, `endemicS`, `pulseG1`, `pulseG2`:
  Traveling pulse ODE system and steady-state population proportions.
* `Papers.arxiv_2609_30515.infectedAsy`, `recoveredAsy`, `SolvesAsyClosureSystem`:
  Asymptotic WKB Gaussian infected distribution, recovered profile, and closure equations.
* `Papers.arxiv_2609_30515.smallMFuncK`, `smallMFuncH`, `totalInfected`,
  `optimalVirulenceLargeM`: Small-`m` regime functionals and large-`m` virulence optimization.

## Source correspondence

Definitions correspond to `arxiv-submission-01.tex` (§1.1–1.2, §2, §2.2, §2.4–2.5, §3.3,
`arXiv:2609.30515v1`).

## Formalization Notes

None in the core definitions; downstream minor display discrepancies are handled in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Cross-Immunity Kernels -/

/-- A cross-immunity kernel `K : ℝ → ℝ` with positive linear slope `a > 0` at `0⁺`:
(i) lifelong immunity `K z = 0` for `z ≤ 0`;
(ii) monotone increasing on `ℝ` with `0 < K z ≤ 1` for `z > 0`;
(iii) right derivative `K z / z → a` as `z → 0⁺` with `0 < a`. -/
def IsCrossImmunityKernel (K : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ z ≤ 0, K z = 0) ∧ (∀ z > 0, 0 < K z ∧ K z ≤ 1) ∧ Monotone K ∧
    0 < a ∧ Tendsto (fun z ↦ K z / z) (𝓝[>] 0) (𝓝 a)

/-- Characterization of `IsCrossImmunityKernel`. -/
theorem isCrossImmunityKernel_iff (K : ℝ → ℝ) (a : ℝ) :
    IsCrossImmunityKernel K a ↔
      (∀ z ≤ 0, K z = 0) ∧ (∀ z > 0, 0 < K z ∧ K z ≤ 1) ∧ Monotone K ∧
        0 < a ∧ Tendsto (fun z ↦ K z / z) (𝓝[>] 0) (𝓝 a) := by
  exact Iff.rfl

/-- A normalized non-dimensional cross-immunity kernel with unit slope at `0⁺`. -/
def IsNormalizedKernel (K : ℝ → ℝ) : Prop :=
  IsCrossImmunityKernel K 1

/-- Characterization of `IsNormalizedKernel`. -/
theorem isNormalizedKernel_iff (K : ℝ → ℝ) :
    IsNormalizedKernel K ↔ IsCrossImmunityKernel K 1 := by
  exact Iff.rfl

/-- `K z = 0` for `z ≤ 0` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.eq_zero_of_nonpos {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) {z : ℝ} (hz : z ≤ 0) : K z = 0 :=
  hK.1 z hz

/-- `0 < K z` for `z > 0` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.pos_of_pos {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) {z : ℝ} (hz : 0 < z) : 0 < K z :=
  (hK.2.1 z hz).1

/-- `K z ≤ 1` for all `z : ℝ` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.le_one {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) (z : ℝ) : K z ≤ 1 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [hK.eq_zero_of_nonpos hz]; norm_num
  · exact (hK.2.1 z hz).2

/-- `0 ≤ K z` for all `z : ℝ` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.nonneg {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) (z : ℝ) : 0 ≤ K z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [hK.eq_zero_of_nonpos hz]
  · exact (hK.pos_of_pos hz).le

/-- Monotonicity of `K` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.monotone {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : Monotone K :=
  hK.2.2.1

/-- Measurability of `K` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.measurable {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : Measurable K :=
  hK.monotone.measurable

/-- Positivity of slope `a` under `IsCrossImmunityKernel`. -/
lemma IsCrossImmunityKernel.a_pos {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : 0 < a :=
  hK.2.2.2.1

/-- Right-hand slope limit `K z / z → a` as `z → 0⁺`. -/
lemma IsCrossImmunityKernel.tendsto_slope {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) :
    Tendsto (fun z ↦ K z / z) (𝓝[>] 0) (𝓝 a) :=
  hK.2.2.2.2

/-- The exponential cross-immunity kernel `K z = 1 - exp (-z)` for `z > 0` and `0` for
`z ≤ 0`. -/
noncomputable def expKernel (z : ℝ) : ℝ :=
  if 0 < z then 1 - Real.exp (-z) else 0

/-- Unfolding formula for `expKernel`. -/
theorem expKernel_def : expKernel = fun z ↦ if 0 < z then 1 - Real.exp (-z) else 0 := by
  rfl

/-- Pointwise evaluation formula for `expKernel`. -/
@[simp]
theorem expKernel_apply (z : ℝ) :
    expKernel z = if 0 < z then 1 - Real.exp (-z) else 0 := by
  rfl

/-- Value of `expKernel` for positive argument. -/
theorem expKernel_of_pos {z : ℝ} (hz : 0 < z) : expKernel z = 1 - Real.exp (-z) := by
  rw [expKernel_apply, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]

/-- Value of `expKernel` for nonpositive argument. -/
theorem expKernel_of_nonpos {z : ℝ} (hz : z ≤ 0) : expKernel z = 0 := by
  rw [expKernel_apply, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hz h).elim)]

/-- Nonnegativity of `expKernel`. -/
theorem expKernel_nonneg (z : ℝ) : 0 ≤ expKernel z := by
  rw [expKernel_apply]
  split_ifs with hz
  · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)]
  · exact le_rfl

/-- Upper bound `expKernel z ≤ 1`. -/
theorem expKernel_le_one (z : ℝ) : expKernel z ≤ 1 := by
  rw [expKernel_apply]
  split_ifs with hz
  · linarith [Real.exp_pos (-z)]
  · norm_num

/-- Monotonicity of `expKernel`. -/
theorem monotone_expKernel : Monotone expKernel := by
  intro x y hxy
  rw [expKernel_apply, expKernel_apply]
  split_ifs with hx hy hy
  · linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  · linarith
  · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)]
  · exact le_rfl

/-- Far-field limit `expKernel z → 1` as `z → +∞`. -/
theorem tendsto_expKernel_atTop : Tendsto expKernel atTop (𝓝 1) := by
  have h_eq : ∀ᶠ z in atTop, expKernel z = 1 - Real.exp (-z) :=
    eventually_atTop.mpr ⟨1, fun z hz ↦ expKernel_of_pos (lt_of_lt_of_le zero_lt_one hz)⟩
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Derivative `exp(-z)` of `expKernel` at `z > 0`. -/
theorem hasDerivAt_expKernel_of_pos {z : ℝ} (hz : 0 < z) :
    HasDerivAt expKernel (Real.exp (-z)) z := by
  have hev : expKernel =ᶠ[𝓝 z] fun u ↦ 1 - Real.exp (-u) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hz) fun u hu ↦ expKernel_of_pos hu
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-z)) z := by
    simpa using h1.const_sub 1
  exact hderiv.congr_of_eventuallyEq hev

/-- `expKernel` satisfies `IsNormalizedKernel`. -/
theorem isNormalizedKernel_expKernel : IsNormalizedKernel expKernel := by
  refine ⟨fun z hz ↦ expKernel_of_nonpos hz, fun z hz ↦ ?_, monotone_expKernel,
    zero_lt_one, ?_⟩
  · rw [expKernel_of_pos hz]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)),
      by linarith [Real.exp_pos (-z)]⟩
  · have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1 : ℝ) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    have h_deriv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
      simpa using h1.const_sub 1
    have hslope := h_deriv.tendsto_slope_zero_right
    have h_eq : (fun z : ℝ ↦ expKernel z / z) =ᶠ[𝓝[>] 0]
        fun z ↦ z⁻¹ • ((1 - Real.exp (-(0 + z))) - (1 - Real.exp (-0))) := by
      refine eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_
      simp only [Set.mem_Ioi] at hz
      dsimp only
      rw [expKernel_of_pos hz]
      simp [smul_eq_mul, div_eq_inv_mul]
    exact hslope.congr' (EventuallyEq.symm h_eq)

/-! ### Birth Rate, Incidence Rate, and Dimensional/Non-Dimensional SIR Systems -/

/-- Logistic per-capita birth rate `b(N) = b₀ (1 - N / Q)`. -/
noncomputable def logisticBirth (b₀ Q N : ℝ) : ℝ :=
  b₀ * (1 - N / Q)

/-- Unfolding formula for `logisticBirth`. -/
theorem logisticBirth_def : logisticBirth = fun b₀ Q N ↦ b₀ * (1 - N / Q) := by
  rfl

/-- Pointwise evaluation formula for `logisticBirth`. -/
@[simp]
theorem logisticBirth_apply (b₀ Q N : ℝ) : logisticBirth b₀ Q N = b₀ * (1 - N / Q) := by
  rfl

/-- Standard incidence per-capita contact rate `β(N) = β₀ / N`. -/
noncomputable def stdIncidence (β₀ N : ℝ) : ℝ :=
  β₀ / N

/-- Unfolding formula for `stdIncidence`. -/
theorem stdIncidence_def : stdIncidence = fun β₀ N ↦ β₀ / N := by
  rfl

/-- Pointwise evaluation formula for `stdIncidence`. -/
@[simp]
theorem stdIncidence_apply (β₀ N : ℝ) : stdIncidence β₀ N = β₀ / N := by
  rfl

/-- Total infected population `I(t) = ∫ x, i(x, t) dx`. -/
noncomputable def dimTotalInfected (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, i x t

/-- Unfolding formula for `dimTotalInfected`. -/
theorem dimTotalInfected_def : dimTotalInfected = fun i t ↦ ∫ x, i x t := by
  rfl

/-- Pointwise evaluation formula for `dimTotalInfected`. -/
@[simp]
theorem dimTotalInfected_apply (i : ℝ → ℝ → ℝ) (t : ℝ) :
    dimTotalInfected i t = ∫ x, i x t := by
  rfl

/-- Total recovered population `R(t) = ∫ x, r(x, t) dx`. -/
noncomputable def dimTotalRecovered (r : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, r x t

/-- Unfolding formula for `dimTotalRecovered`. -/
theorem dimTotalRecovered_def : dimTotalRecovered = fun r t ↦ ∫ x, r x t := by
  rfl

/-- Pointwise evaluation formula for `dimTotalRecovered`. -/
@[simp]
theorem dimTotalRecovered_apply (r : ℝ → ℝ → ℝ) (t : ℝ) :
    dimTotalRecovered r t = ∫ x, r x t := by
  rfl

/-- Total population `N(t) = S(t) + I(t) + R(t)`. -/
noncomputable def dimTotalPop (S : ℝ → ℝ) (i r : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  S t + dimTotalInfected i t + dimTotalRecovered r t

/-- Unfolding formula for `dimTotalPop`. -/
theorem dimTotalPop_def :
    dimTotalPop = fun S i r t ↦ S t + dimTotalInfected i t + dimTotalRecovered r t := by
  rfl

/-- Pointwise evaluation formula for `dimTotalPop`. -/
@[simp]
theorem dimTotalPop_apply (S : ℝ → ℝ) (i r : ℝ → ℝ → ℝ) (t : ℝ) :
    dimTotalPop S i r t = S t + dimTotalInfected i t + dimTotalRecovered r t := by
  rfl

/-- Classical solution predicate for the dimensional eco-evolutionary SIR PDE system with
explicit derivative functions `S'`, `i_t`, `i_x`, `i_xx`, `r_t`. -/
def IsDimSIRSolution (D μ ν ω : ℝ) (b β K : ℝ → ℝ)
    (S : ℝ → ℝ) (i r : ℝ → ℝ → ℝ)
    (S' : ℝ → ℝ) (i_t i_x i_xx r_t : ℝ → ℝ → ℝ) : Prop :=
  ∀ t,
    let N := dimTotalPop S i r t
    HasDerivAt S (S' t) t ∧
    S' t = N * b N - μ * S t - β N * S t * dimTotalInfected i t ∧
    ∀ x,
      HasDerivAt (fun s ↦ i x s) (i_t x t) t ∧
      HasDerivAt (fun y ↦ i y t) (i_x x t) x ∧
      HasDerivAt (fun y ↦ i_x y t) (i_xx x t) x ∧
      HasDerivAt (fun s ↦ r x s) (r_t x t) t ∧
      i_t x t = D * i_xx x t +
        β N * i x t * ((∫ y in Set.Iic x, K (x - y) * r y t) + S t) -
        (μ + ν + ω) * i x t ∧
      r_t x t = -β N * r x t * (∫ y in Set.Ici x, K (y - x) * i y t) +
        ν * i x t - μ * r x t

/-- Characterization of `IsDimSIRSolution`. -/
theorem isDimSIRSolution_iff (D μ ν ω : ℝ) (b β K : ℝ → ℝ)
    (S : ℝ → ℝ) (i r : ℝ → ℝ → ℝ) (S' : ℝ → ℝ) (i_t i_x i_xx r_t : ℝ → ℝ → ℝ) :
    IsDimSIRSolution D μ ν ω b β K S i r S' i_t i_x i_xx r_t ↔
      ∀ t,
        let N := dimTotalPop S i r t
        HasDerivAt S (S' t) t ∧
        S' t = N * b N - μ * S t - β N * S t * dimTotalInfected i t ∧
        ∀ x,
          HasDerivAt (fun s ↦ i x s) (i_t x t) t ∧
          HasDerivAt (fun y ↦ i y t) (i_x x t) x ∧
          HasDerivAt (fun y ↦ i_x y t) (i_xx x t) x ∧
          HasDerivAt (fun s ↦ r x s) (r_t x t) t ∧
          i_t x t = D * i_xx x t +
            β N * i x t * ((∫ y in Set.Iic x, K (x - y) * r y t) + S t) -
            (μ + ν + ω) * i x t ∧
          r_t x t = -β N * r x t * (∫ y in Set.Ici x, K (y - x) * i y t) +
            ν * i x t - μ * r x t := by
  exact Iff.rfl

/-- Non-dimensional infected growth rate coupling function `G₁(x, t)`. -/
noncomputable def nondimG1 (R₀ m w : ℝ) (b K : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  R₀ * ((∫ y in Set.Iic x, K (x - y) * r y t) + S t) +
    m + w * dimTotalInfected i t - b (N t) - 1

/-- Unfolding formula for `nondimG1`. -/
theorem nondimG1_def :
    nondimG1 = fun R₀ m w b K N S i r x t ↦
      R₀ * ((∫ y in Set.Iic x, K (x - y) * r y t) + S t) +
        m + w * dimTotalInfected i t - b (N t) - 1 := by
  rfl

/-- Pointwise evaluation formula for `nondimG1`. -/
@[simp]
theorem nondimG1_apply (R₀ m w : ℝ) (b K : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) (x t : ℝ) :
    nondimG1 R₀ m w b K N S i r x t =
      R₀ * ((∫ y in Set.Iic x, K (x - y) * r y t) + S t) +
        m + w * dimTotalInfected i t - b (N t) - 1 := by
  rfl

/-- Non-dimensional recovered decay rate coupling function `G₂(x, t)`. -/
noncomputable def nondimG2 (R₀ w : ℝ) (b K : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  R₀ * (∫ y in Set.Ici x, K (y - x) * i y t) + b (N t) - w * dimTotalInfected i t

/-- Unfolding formula for `nondimG2`. -/
theorem nondimG2_def :
    nondimG2 = fun R₀ w b K N i x t ↦
      R₀ * (∫ y in Set.Ici x, K (y - x) * i y t) + b (N t) - w * dimTotalInfected i t := by
  rfl

/-- Pointwise evaluation formula for `nondimG2`. -/
@[simp]
theorem nondimG2_apply (R₀ w : ℝ) (b K : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) (x t : ℝ) :
    nondimG2 R₀ w b K N i x t =
      R₀ * (∫ y in Set.Ici x, K (y - x) * i y t) + b (N t) - w * dimTotalInfected i t := by
  rfl

/-- Classical solution predicate for the non-dimensional eco-evolutionary SIR PDE system. -/
def IsNonDimSIRSolution (ε R₀ m w : ℝ) (b K : ℝ → ℝ)
    (N S : ℝ → ℝ) (i r : ℝ → ℝ → ℝ)
    (N' S' : ℝ → ℝ) (i_t i_x i_xx r_t : ℝ → ℝ → ℝ) : Prop :=
  ∀ t,
    HasDerivAt N (N' t) t ∧
    HasDerivAt S (S' t) t ∧
    N' t = (b (N t) - m - w * dimTotalInfected i t) * N t ∧
    S' t = b (N t) - (b (N t) + R₀ * dimTotalInfected i t -
      w * dimTotalInfected i t) * S t ∧
    ∀ x,
      HasDerivAt (fun s ↦ i x s) (i_t x t) t ∧
      HasDerivAt (fun y ↦ i y t) (i_x x t) x ∧
      HasDerivAt (fun y ↦ i_x y t) (i_xx x t) x ∧
      HasDerivAt (fun s ↦ r x s) (r_t x t) t ∧
      i_t x t = ε ^ 2 * i_xx x t + nondimG1 R₀ m w b K N S i r x t * i x t ∧
      r_t x t = -nondimG2 R₀ w b K N i x t * r x t + (1 - m - w) * i x t

/-- Characterization of `IsNonDimSIRSolution`. -/
theorem isNonDimSIRSolution_iff (ε R₀ m w : ℝ) (b K : ℝ → ℝ)
    (N S : ℝ → ℝ) (i r : ℝ → ℝ → ℝ)
    (N' S' : ℝ → ℝ) (i_t i_x i_xx r_t : ℝ → ℝ → ℝ) :
    IsNonDimSIRSolution ε R₀ m w b K N S i r N' S' i_t i_x i_xx r_t ↔
      ∀ t,
        HasDerivAt N (N' t) t ∧
        HasDerivAt S (S' t) t ∧
        N' t = (b (N t) - m - w * dimTotalInfected i t) * N t ∧
        S' t = b (N t) - (b (N t) + R₀ * dimTotalInfected i t -
          w * dimTotalInfected i t) * S t ∧
        ∀ x,
          HasDerivAt (fun s ↦ i x s) (i_t x t) t ∧
          HasDerivAt (fun y ↦ i y t) (i_x x t) x ∧
          HasDerivAt (fun y ↦ i_x y t) (i_xx x t) x ∧
          HasDerivAt (fun s ↦ r x s) (r_t x t) t ∧
          i_t x t = ε ^ 2 * i_xx x t + nondimG1 R₀ m w b K N S i r x t * i x t ∧
          r_t x t = -nondimG2 R₀ w b K N i x t * r x t + (1 - m - w) * i x t := by
  exact Iff.rfl

/-! ### Traveling Pulse Solutions -/

/-- Endemic steady-state total population size `N_e = (1 - (m + w I_e) / b₀) Q`. -/
noncomputable def endemicN (Q b₀ m w I_e : ℝ) : ℝ :=
  (1 - (m + w * I_e) / b₀) * Q

/-- Unfolding formula for `endemicN`. -/
theorem endemicN_def : endemicN = fun Q b₀ m w I_e ↦ (1 - (m + w * I_e) / b₀) * Q := by
  rfl

/-- Pointwise evaluation formula for `endemicN`. -/
@[simp]
theorem endemicN_apply (Q b₀ m w I_e : ℝ) :
    endemicN Q b₀ m w I_e = (1 - (m + w * I_e) / b₀) * Q := by
  rfl

/-- Endemic steady-state susceptible proportion `S_e = (m + w I_e) / (m + R₀ I_e)`. -/
noncomputable def endemicS (R₀ m w I_e : ℝ) : ℝ :=
  (m + w * I_e) / (m + R₀ * I_e)

/-- Unfolding formula for `endemicS`. -/
theorem endemicS_def : endemicS = fun R₀ m w I_e ↦ (m + w * I_e) / (m + R₀ * I_e) := by
  rfl

/-- Pointwise evaluation formula for `endemicS`. -/
@[simp]
theorem endemicS_apply (R₀ m w I_e : ℝ) :
    endemicS R₀ m w I_e = (m + w * I_e) / (m + R₀ * I_e) := by
  rfl

/-- Moving-frame infected growth rate `g₁(u)`. -/
noncomputable def pulseG1 (R₀ S_e : ℝ) (K r_e : ℝ → ℝ) (u : ℝ) : ℝ :=
  R₀ * ((∫ v in Set.Iic u, K (u - v) * r_e v) + S_e) - 1

/-- Unfolding formula for `pulseG1`. -/
theorem pulseG1_def :
    pulseG1 = fun R₀ S_e K r_e u ↦
      R₀ * ((∫ v in Set.Iic u, K (u - v) * r_e v) + S_e) - 1 := by
  rfl

/-- Pointwise evaluation formula for `pulseG1`. -/
@[simp]
theorem pulseG1_apply (R₀ S_e : ℝ) (K r_e : ℝ → ℝ) (u : ℝ) :
    pulseG1 R₀ S_e K r_e u =
      R₀ * ((∫ v in Set.Iic u, K (u - v) * r_e v) + S_e) - 1 := by
  rfl

/-- Moving-frame recovered decay rate `g₂(u)`. -/
noncomputable def pulseG2 (R₀ m : ℝ) (K i_e : ℝ → ℝ) (u : ℝ) : ℝ :=
  R₀ * (∫ v in Set.Ici u, K (v - u) * i_e v) + m

/-- Unfolding formula for `pulseG2`. -/
theorem pulseG2_def :
    pulseG2 = fun R₀ m K i_e u ↦
      R₀ * (∫ v in Set.Ici u, K (v - u) * i_e v) + m := by
  rfl

/-- Pointwise evaluation formula for `pulseG2`. -/
@[simp]
theorem pulseG2_apply (R₀ m : ℝ) (K i_e : ℝ → ℝ) (u : ℝ) :
    pulseG2 R₀ m K i_e u = R₀ * (∫ v in Set.Ici u, K (v - u) * i_e v) + m := by
  rfl

/-- Traveling pulse ODE system in the moving coordinate `u = x - c t`. -/
def IsTravelingPulse (ε c R₀ m w S_e : ℝ) (K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ) : Prop :=
  ∀ u,
    HasDerivAt i_e (i_e' u) u ∧
    HasDerivAt i_e' (i_e'' u) u ∧
    HasDerivAt r_e (r_e' u) u ∧
    ε ^ 2 * i_e'' u + c * i_e' u + pulseG1 R₀ S_e K r_e u * i_e u = 0 ∧
    c * r_e' u - pulseG2 R₀ m K i_e u * r_e u + (1 - m - w) * i_e u = 0

/-- Characterization of `IsTravelingPulse`. -/
theorem isTravelingPulse_iff (ε c R₀ m w S_e : ℝ)
    (K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ) :
    IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e' ↔
      ∀ u,
        HasDerivAt i_e (i_e' u) u ∧
        HasDerivAt i_e' (i_e'' u) u ∧
        HasDerivAt r_e (r_e' u) u ∧
        ε ^ 2 * i_e'' u + c * i_e' u + pulseG1 R₀ S_e K r_e u * i_e u = 0 ∧
        c * r_e' u - pulseG2 R₀ m K i_e u * r_e u + (1 - m - w) * i_e u = 0 := by
  exact Iff.rfl

/-- Rescaled marginal wave speed `c₀ = 2 √(R₀ (1 - I_e) - 1)`. -/
noncomputable def minWaveSpeedBase (R₀ I_e : ℝ) : ℝ :=
  2 * Real.sqrt (R₀ * (1 - I_e) - 1)

/-- Unfolding formula for `minWaveSpeedBase`. -/
theorem minWaveSpeedBase_def :
    minWaveSpeedBase = fun R₀ I_e ↦ 2 * Real.sqrt (R₀ * (1 - I_e) - 1) := by
  rfl

/-- Pointwise evaluation formula for `minWaveSpeedBase`. -/
@[simp]
theorem minWaveSpeedBase_apply (R₀ I_e : ℝ) :
    minWaveSpeedBase R₀ I_e = 2 * Real.sqrt (R₀ * (1 - I_e) - 1) := by
  rfl

/-- Marginal stability traveling pulse speed `c_asy = 2 ε √(R₀ (1 - I_asy) - 1)`. -/
noncomputable def asySpeed (ε R₀ I_asy : ℝ) : ℝ :=
  ε * minWaveSpeedBase R₀ I_asy

/-- Unfolding formula for `asySpeed`. -/
theorem asySpeed_def : asySpeed = fun ε R₀ I_asy ↦ ε * minWaveSpeedBase R₀ I_asy := by
  rfl

/-- Pointwise evaluation formula for `asySpeed`. -/
@[simp]
theorem asySpeed_apply (ε R₀ I_asy : ℝ) :
    asySpeed ε R₀ I_asy = ε * minWaveSpeedBase R₀ I_asy := by
  rfl

/-! ### Asymptotic Profiles, Special Functions, and Virulence Optimization -/

/-- WKB Gaussian asymptotic approximation `i_asy(u)` defined via `gaussianPDFReal`. -/
noncomputable def infectedAsy (I_asy σ_asy u : ℝ) : ℝ :=
  I_asy * ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ_asy ^ 2)) u

/-- Unfolding formula for `infectedAsy`. -/
theorem infectedAsy_def :
    infectedAsy = fun I_asy σ_asy u ↦
      I_asy * ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ_asy ^ 2)) u := by
  rfl

/-- Pointwise evaluation formula for `infectedAsy`. -/
@[simp]
theorem infectedAsy_apply (I_asy σ_asy u : ℝ) :
    infectedAsy I_asy σ_asy u =
      I_asy * ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ_asy ^ 2)) u := by
  rfl

/-- Explicit Gaussian density formula for `infectedAsy` when `0 < σ_asy`. -/
theorem infectedAsy_eq {I_asy σ_asy u : ℝ} (hσ : 0 < σ_asy) :
    infectedAsy I_asy σ_asy u =
      I_asy / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)) := by
  rw [infectedAsy_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg σ_asy)]
  have hsq : Real.sqrt (2 * Real.pi * σ_asy ^ 2) = σ_asy * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  rw [hsq]
  ring

/-- Scaled complementary error function `U(z) = √π exp(z) erfc(√z)`. -/
noncomputable def erfcU (z : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.exp z * TauCeti.Real.erfc (Real.sqrt z)

/-- Unfolding formula for `erfcU`. -/
theorem erfcU_def :
    erfcU = fun z ↦ Real.sqrt Real.pi * Real.exp z * TauCeti.Real.erfc (Real.sqrt z) := by
  rfl

/-- Pointwise evaluation formula for `erfcU`. -/
@[simp]
theorem erfcU_apply (z : ℝ) :
    erfcU z = Real.sqrt Real.pi * Real.exp z * TauCeti.Real.erfc (Real.sqrt z) := by
  rfl

/-- Exact integral solution `r_asy(u)` to the asymptotic recovered ODE. -/
noncomputable def recoveredAsy (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) : ℝ :=
  (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy *
    ∫ v in Set.Ioi u,
      Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))

/-- Unfolding formula for `recoveredAsy`. -/
theorem recoveredAsy_def :
    recoveredAsy = fun K R₀ m w c_asy I_asy σ_asy u ↦
      (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy *
        ∫ v in Set.Ioi u,
          Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
            R₀ * I_asy / c_asy * ∫ z in u..v, K (-z)) := by
  rfl

/-- Pointwise evaluation formula for `recoveredAsy`. -/
@[simp]
theorem recoveredAsy_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    recoveredAsy K R₀ m w c_asy I_asy σ_asy u =
      (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy *
        ∫ v in Set.Ioi u,
          Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
            R₀ * I_asy / c_asy * ∫ z in u..v, K (-z)) := by
  rfl

/-- Closure nonlinear algebraic system for `(I_asy, σ_asy)`. -/
def SolvesAsyClosureSystem (K K' : ℝ → ℝ) (ε R₀ m w I_asy σ_asy : ℝ) : Prop :=
  let c_asy := asySpeed ε R₀ I_asy
  (∫ u in Set.Ioi 0, K u * recoveredAsy K R₀ m w c_asy I_asy σ_asy (-u)) +
      endemicS R₀ m w I_asy - 1 / R₀ = 0 ∧
    σ_asy ^ 2 * R₀ *
      (∫ u in Set.Ioi 0, K' u * recoveredAsy K R₀ m w c_asy I_asy σ_asy (-u)) - c_asy = 0

/-- Characterization of `SolvesAsyClosureSystem`. -/
theorem solvesAsyClosureSystem_iff (K K' : ℝ → ℝ) (ε R₀ m w I_asy σ_asy : ℝ) :
    SolvesAsyClosureSystem K K' ε R₀ m w I_asy σ_asy ↔
      let c_asy := asySpeed ε R₀ I_asy
      (∫ u in Set.Ioi 0, K u * recoveredAsy K R₀ m w c_asy I_asy σ_asy (-u)) +
          endemicS R₀ m w I_asy - 1 / R₀ = 0 ∧
        σ_asy ^ 2 * R₀ *
          (∫ u in Set.Ioi 0, K' u * recoveredAsy K R₀ m w c_asy I_asy σ_asy (-u)) -
          c_asy = 0 := by
  exact Iff.rfl

/-- Small-`m` kernel integral `K(ζ) = ∫₀^∞ exp (-ζ ∫₀^u K(z) dz) du`. -/
noncomputable def smallMFuncK (K : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z)

/-- Unfolding formula for `smallMFuncK`. -/
theorem smallMFuncK_def :
    smallMFuncK = fun K ζ ↦
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
  rfl

/-- Pointwise evaluation formula for `smallMFuncK`. -/
@[simp]
theorem smallMFuncK_apply (K : ℝ → ℝ) (ζ : ℝ) :
    smallMFuncK K ζ = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
  rfl

/-- Small-`m` kernel derivative integral `H(ζ) = ∫₀^∞ K'(u) exp (-ζ ∫₀^u K(z) dz) du`. -/
noncomputable def smallMFuncH (K' K : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), K' u * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z)

/-- Unfolding formula for `smallMFuncH`. -/
theorem smallMFuncH_def :
    smallMFuncH = fun K' K ζ ↦
      ∫ u in Set.Ioi (0 : ℝ), K' u * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
  rfl

/-- Pointwise evaluation formula for `smallMFuncH`. -/
@[simp]
theorem smallMFuncH_apply (K' K : ℝ → ℝ) (ζ : ℝ) :
    smallMFuncH K' K ζ =
      ∫ u in Set.Ioi (0 : ℝ), K' u * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
  rfl

/-- Total infected population size `I_tot = I_asy N_e`. -/
noncomputable def totalInfected (I_asy m w b₀ Q : ℝ) : ℝ :=
  I_asy * (1 - (m + w * I_asy) / b₀) * Q

/-- Unfolding formula for `totalInfected`. -/
theorem totalInfected_def :
    totalInfected = fun I_asy m w b₀ Q ↦ I_asy * (1 - (m + w * I_asy) / b₀) * Q := by
  rfl

/-- Pointwise evaluation formula for `totalInfected`. -/
@[simp]
theorem totalInfected_apply (I_asy m w b₀ Q : ℝ) :
    totalInfected I_asy m w b₀ Q = I_asy * (1 - (m + w * I_asy) / b₀) * Q := by
  rfl

/-- Leading-order large-`m` total infected population size as a function of virulence `w`. -/
noncomputable def totalInfectedLargeM (R₀ m w b₀ Q : ℝ) : ℝ :=
  m * Q / ((1 - w) * b₀) * (1 - 1 / R₀) * (b₀ - m - m * w / (1 - w) * (1 - 1 / R₀))

/-- Unfolding formula for `totalInfectedLargeM`. -/
theorem totalInfectedLargeM_def :
    totalInfectedLargeM = fun R₀ m w b₀ Q ↦
      m * Q / ((1 - w) * b₀) * (1 - 1 / R₀) *
        (b₀ - m - m * w / (1 - w) * (1 - 1 / R₀)) := by
  rfl

/-- Pointwise evaluation formula for `totalInfectedLargeM`. -/
@[simp]
theorem totalInfectedLargeM_apply (R₀ m w b₀ Q : ℝ) :
    totalInfectedLargeM R₀ m w b₀ Q =
      m * Q / ((1 - w) * b₀) * (1 - 1 / R₀) *
        (b₀ - m - m * w / (1 - w) * (1 - 1 / R₀)) := by
  rfl

/-- Optimal virulence `w_max ∈ [0, 1 - m]` maximizing `I_tot` in the large-`m` regime. -/
noncomputable def optimalVirulenceLargeM (R₀ m b₀ : ℝ) : ℝ :=
  if b₀ ≤ m * (2 - 1 / R₀) then 0
  else if b₀ ≤ m / R₀ + 2 * (1 - 1 / R₀) then (b₀ - m * (2 - 1 / R₀)) / (b₀ - m / R₀)
  else 1 - m

/-- Unfolding formula for `optimalVirulenceLargeM`. -/
theorem optimalVirulenceLargeM_def :
    optimalVirulenceLargeM = fun R₀ m b₀ ↦
      if b₀ ≤ m * (2 - 1 / R₀) then 0
      else if b₀ ≤ m / R₀ + 2 * (1 - 1 / R₀) then (b₀ - m * (2 - 1 / R₀)) / (b₀ - m / R₀)
      else 1 - m := by
  rfl

/-- Pointwise value of `optimalVirulenceLargeM` in the low-birth-rate regime. -/
theorem optimalVirulenceLargeM_of_le {R₀ m b₀ : ℝ} (hb : b₀ ≤ m * (2 - 1 / R₀)) :
    optimalVirulenceLargeM R₀ m b₀ = 0 := by
  rw [optimalVirulenceLargeM_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ (h hb).elim

/-- Pointwise value of `optimalVirulenceLargeM` in the intermediate-birth-rate regime. -/
theorem optimalVirulenceLargeM_of_mem {R₀ m b₀ : ℝ} (hb₁ : m * (2 - 1 / R₀) < b₀)
    (hb₂ : b₀ ≤ m / R₀ + 2 * (1 - 1 / R₀)) :
    optimalVirulenceLargeM R₀ m b₀ = (b₀ - m * (2 - 1 / R₀)) / (b₀ - m / R₀) := by
  rw [optimalVirulenceLargeM_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hb₁ h).elim]
  exact ite_eq_left_iff.mpr fun h ↦ (h hb₂).elim

/-- Pointwise value of `optimalVirulenceLargeM` in the high-birth-rate regime. -/
theorem optimalVirulenceLargeM_of_gt {R₀ m b₀ : ℝ} (hb₁ : m * (2 - 1 / R₀) < b₀)
    (hb₂ : m / R₀ + 2 * (1 - 1 / R₀) < b₀) :
    optimalVirulenceLargeM R₀ m b₀ = 1 - m := by
  rw [optimalVirulenceLargeM_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hb₁ h).elim]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hb₂ h).elim

end

end Papers.arxiv_2609_30515
