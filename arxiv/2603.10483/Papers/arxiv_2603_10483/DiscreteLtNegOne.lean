module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2603_10483.RefractorMeasure

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete Refractors and Section 6.1 Lemmas for $\kappa < -1$

This module formalizes the discrete polyhedral-oval near-field refractor theory for
$\kappa < -1$ from Section 6.1 of Feida Jiang and Haokun Sui, *Near Field Refraction Problem With
Loss of Energy in Negative Refractive Index Material*, `arXiv:2603.10483v1`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2603_10483.ovalUpperCapBoundLtNegOne`,
  `Papers.arxiv_2603_10483.ovalMaxHeightLtNegOne`,
  `Papers.arxiv_2603_10483.ovalMaxCeilingLtNegOne`,
  `Papers.arxiv_2603_10483.ovalLowerBoxBoundLtNegOne`: upper cap bound ensuring
  $h_\kappa(x, P, b) \le r_0$, oval maximum height, uniform ceiling height on $\overline{D}$, and
  box lower bound for discrete initialization.
* `Papers.arxiv_2603_10483.discreteRefractorProfileLtNegOne_isNearFieldRefractor`,
  `Papers.arxiv_2603_10483.strictMono_ovalProfileLtNegOne_b`,
  `Papers.arxiv_2603_10483.discreteRefractorLtNegOne_trace_single_point`: near-field
  refractor admissibility, strict monotonicity in $b$, and discrete trace/measure identities
  (`Remark 6.1`).
* `Papers.arxiv_2603_10483.lem6_1_lt_neg_one`,
  `Papers.arxiv_2603_10483.lem6_2_uniform_convergence_lt_neg_one`,
  `Papers.arxiv_2603_10483.lem6_3_continuousOn_refractorMeasureVal_singleton_lt_neg_one`:
  nonemptiness and parameter bounds on $W$ (`Lemma 6.1`), uniform convergence
  (`Lemma 6.2`), and continuity of singleton refractor measures (`Lemma 6.3`).
* `Papers.arxiv_2603_10483.erratum_thm6_1_alpha_gt_norm`,
  `Papers.arxiv_2603_10483.counterexample_lem6_1_cap_exceeds_r0`,
  `Papers.arxiv_2603_10483.erratum_lem6_2_factor_lt_one`: verification that the lower bound on
  $b_1$ in `Theorem 6.1` yields an empty interval, a concrete $\mathbb{R}^2$ witness showing
  that $\kappa \|P\| < b \le (\tau + \kappa^{-1}) \|P\|$ in `Lemma 6.1` does not keep
  $\Gamma(P, b) \subseteq \mathcal{C}_{r_0}$, and proof that the multiplier
  $\sqrt{\kappa^2 + 1} / (\kappa^2 - 1)$ in `Lemma 6.2` is strictly less than $1$ for all
  $\kappa < -\sqrt{3}$.

## Source correspondence

* `Remark 6.1`, `(6.2)`:
  `discreteRefractorProfileLtNegOne_isNearFieldRefractor`,
  `discreteRefractorLtNegOne_trace_single_point`.
* `Lemma 6.1`, `Lemma 6.2`, `Lemma 6.3`:
  `lem6_1_lt_neg_one`, `lem6_2_uniform_convergence_lt_neg_one`,
  `lem6_3_continuousOn_refractorMeasureVal_singleton_lt_neg_one` (with compact admissible box
  domain, repaired cap threshold `ovalUpperCapBoundLtNegOne`, and corrected upper bound in
  `Lemma 6.1(b)`).
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Cap bounds, oval maximum heights, and ceiling estimates -/

/-- Upper cap threshold $-\sqrt{\kappa^2 \|P\|^2 - (\kappa^2 - 1) r_0^2}$ ensuring that an
oval $\Gamma(P, b)$ with $\kappa \|P\| < b \le -\sqrt{\kappa^2 \|P\|^2 - (\kappa^2 - 1) r_0^2}$
has maximum height at most $r_0$. -/
def ovalUpperCapBoundLtNegOne (κ r₀ : ℝ) {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2)

theorem ovalUpperCapBoundLtNegOne_def (κ r₀ : ℝ) {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) :
    ovalUpperCapBoundLtNegOne κ r₀ P =
      -Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) := by
  rw [ovalUpperCapBoundLtNegOne]

/-- Maximum radial height $\sqrt{\kappa^2 \|P\|^2 - b^2} / \sqrt{\kappa^2 - 1}$ of the
refracting oval $\Gamma(P, b)$ for $\kappa < -1$. -/
def ovalMaxHeightLtNegOne (κ : ℝ) {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1)

theorem ovalMaxHeightLtNegOne_def (κ : ℝ) {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ovalMaxHeightLtNegOne κ P b =
      Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) := by
  rw [ovalMaxHeightLtNegOne]

/-- Uniform ceiling height $(-\kappa - 1) r_0^2 / (-2 \kappa \sup_{P \in \overline{D}} \|P\|)$
for the first oval so that all shifted bounds $\kappa \|P_j\| + (1 - \kappa) H_1$ remain below
`ovalUpperCapBoundLtNegOne κ r₀ (P_j)`. -/
def ovalMaxCeilingLtNegOne (κ r₀ : ℝ) {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (-κ - 1) * r₀ ^ 2 / (-2 * κ * sSup (norm '' closure D))

theorem ovalMaxCeilingLtNegOne_def (κ r₀ : ℝ) {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) :
    ovalMaxCeilingLtNegOne κ r₀ D =
      (-κ - 1) * r₀ ^ 2 / (-2 * κ * sSup (norm '' closure D)) := by
  rw [ovalMaxCeilingLtNegOne]

private lemma ovalUpperCapBoundLtNegOne_bounds_aux {n : ℕ} {κ r₀ : ℝ}
    (hκ : κ < -1) (hr₀ : 0 < r₀) {P : EuclideanSpace ℝ (Fin n)} (hrP : r₀ < ‖P‖) :
    κ * ‖P‖ < ovalUpperCapBoundLtNegOne κ r₀ P ∧
      ovalUpperCapBoundLtNegOne κ r₀ P < 0 ∧
      0 < ‖P‖ ∧
      ovalUpperCapBoundLtNegOne κ r₀ P - κ * ‖P‖ < (1 - κ) * r₀ := by
  have hP_pos : 0 < ‖P‖ := hr₀.trans hrP
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hS_pos : 0 < κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 := by
    have h1 : 0 < ‖P‖ ^ 2 - r₀ ^ 2 := by nlinarith
    have h2 : κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 =
        ‖P‖ ^ 2 + (κ ^ 2 - 1) * (‖P‖ ^ 2 - r₀ ^ 2) := by ring
    nlinarith [sq_pos_of_pos hP_pos]
  have hsqrt_pos : 0 < Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) :=
    Real.sqrt_pos.mpr hS_pos
  have hsqrt_lt : Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) < -κ * ‖P‖ := by
    refine (Real.sqrt_lt' (mul_pos (by linarith) hP_pos)).mpr ?_
    have hdiff : 0 < (κ ^ 2 - 1) * r₀ ^ 2 := mul_pos hk2 (sq_pos_of_pos hr₀)
    nlinarith [show (-κ * ‖P‖) ^ 2 = κ ^ 2 * ‖P‖ ^ 2 by ring]
  have hdiff_lt : -κ * ‖P‖ - (1 - κ) * r₀ <
      Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hid : (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) - (-κ * ‖P‖ - (1 - κ) * r₀) ^ 2 =
        2 * (-κ) * (1 - κ) * r₀ * (‖P‖ - r₀) := by ring
    have hprod : 0 < 2 * (-κ) * (1 - κ) * r₀ * (‖P‖ - r₀) := by
      have h1 : 0 < -κ := by linarith
      have h2 : 0 < 1 - κ := by linarith
      have h3 : 0 < ‖P‖ - r₀ := sub_pos.mpr hrP
      positivity
    linarith
  rw [ovalUpperCapBoundLtNegOne_def]
  exact ⟨by linarith, by linarith, hP_pos, by linarith⟩

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D` and $P \in \overline{D}$, the upper cap bound
satisfies $\kappa \|P\| < u(P) < 0 < \|P\|$ and $u(P) - \kappa \|P\| < (1 - \kappa) r_0$. -/
theorem ovalUpperCapBoundLtNegOne_bounds {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n)}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) (hP : P ∈ closure D) :
    κ * ‖P‖ < ovalUpperCapBoundLtNegOne κ r₀ P ∧
      ovalUpperCapBoundLtNegOne κ r₀ P < 0 ∧
      0 < ‖P‖ ∧
      ovalUpperCapBoundLtNegOne κ r₀ P - κ * ‖P‖ < (1 - κ) * r₀ := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hr₀ : 0 < r₀ :=
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.1
  have hrP : r₀ < ‖P‖ := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P hP).2.2.2
  exact ovalUpperCapBoundLtNegOne_bounds_aux hκ hr₀ hrP

/-- Whenever $\kappa < -1$, $0 < r_0 < \|P\|$, and
$\kappa \|P\| < b \le \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P$, both the oval maximum
height and all values of $h_\kappa(x, P, b)$ are bounded above by $r_0$. -/
theorem ovalProfileLtNegOne_le_r0_of_le_upperCapBound {n : ℕ} {κ r₀ : ℝ}
    (hκ : κ < -1) (hr₀ : 0 < r₀) {P : EuclideanSpace ℝ (Fin n)} (hrP : r₀ < ‖P‖)
    {b : ℝ} (hb₁ : κ * ‖P‖ < b) (hb₂ : b ≤ ovalUpperCapBoundLtNegOne κ r₀ P) :
    ovalMaxHeightLtNegOne κ P b ≤ r₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ovalProfileLtNegOne κ x P b ≤ r₀ := by
  obtain ⟨-, hu_neg, hP_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds_aux hκ hr₀ hrP
  have hb_lt_norm : b < ‖P‖ := hb₂.trans_lt (hu_neg.trans hP_pos)
  have hP_ne : P ≠ 0 := norm_pos_iff.mp hP_pos
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hS_nn : 0 ≤ κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 := by
    have : 0 < ‖P‖ ^ 2 - r₀ ^ 2 := by nlinarith
    have : κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 =
        ‖P‖ ^ 2 + (κ ^ 2 - 1) * (‖P‖ ^ 2 - r₀ ^ 2) := by ring
    nlinarith [sq_pos_of_pos hP_pos]
  have hsqrt_le : Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) ≤ -b := by
    rw [ovalUpperCapBoundLtNegOne_def] at hb₂
    linarith
  have hsq : κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 ≤ b ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt hS_nn, neg_sq] at h1
    exact h1
  have hmax_le : ovalMaxHeightLtNegOne κ P b ≤ r₀ := by
    rw [ovalMaxHeightLtNegOne_def, div_le_iff₀ (Real.sqrt_pos.mpr hk2),
      show r₀ * Real.sqrt (κ ^ 2 - 1) = Real.sqrt (r₀ ^ 2 * (κ ^ 2 - 1)) by
        rw [Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq hr₀.le]]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨hmax_le, fun x ↦ ?_⟩
  exact ((ovalProfileLtNegOne_le_max hκ x hP_ne hb₁ hb_lt_norm).1).trans
    (by simpa [ovalMaxHeightLtNegOne_def] using hmax_le)

/-- Algebraic identity $(1 - \kappa) \mathrm{ovalMaxHeightLtNegOne}\;\kappa\;P_1\;b_1 =
\sqrt{\frac{\kappa - 1}{\kappa + 1}(\kappa^2 \|P_1\|^2 - b_1^2)}$ for $\kappa < -1$. -/
theorem one_sub_kappa_mul_ovalMaxHeightLtNegOne {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    (P₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) :
    (1 - κ) * ovalMaxHeightLtNegOne κ P₁ b₁ =
      Real.sqrt ((κ - 1) / (κ + 1) * (κ ^ 2 * ‖P₁‖ ^ 2 - b₁ ^ 2)) := by
  have h1mk : 0 < 1 - κ := by linarith
  have hm1k : 0 < -κ - 1 := by linarith
  have hratio : (κ - 1) / (κ + 1) = (1 - κ) / (-κ - 1) := by
    field_simp [show κ + 1 ≠ 0 by linarith, hm1k.ne']; ring
  have hk2_eq : κ ^ 2 - 1 = (1 - κ) * (-κ - 1) := by ring
  rw [ovalMaxHeightLtNegOne_def, hratio, hk2_eq, Real.sqrt_mul h1mk.le,
    Real.sqrt_mul (div_nonneg h1mk.le hm1k.le), Real.sqrt_div h1mk.le]
  have hsqrt_1mk : Real.sqrt (1 - κ) ≠ 0 := (Real.sqrt_pos.mpr h1mk).ne'
  have hsqrt_m1k : Real.sqrt (-κ - 1) ≠ 0 := (Real.sqrt_pos.mpr hm1k).ne'
  have hsq_1mk : Real.sqrt (1 - κ) * Real.sqrt (1 - κ) = 1 - κ := Real.mul_self_sqrt h1mk.le
  rw [mul_div_assoc', ← div_mul_eq_mul_div]
  congr 1
  rw [div_eq_div_iff (mul_ne_zero hsqrt_1mk hsqrt_m1k) hsqrt_m1k]
  calc
    (1 - κ) * Real.sqrt (-κ - 1)
        = (Real.sqrt (1 - κ) * Real.sqrt (1 - κ)) * Real.sqrt (-κ - 1) := by rw [hsq_1mk]
    _ = Real.sqrt (1 - κ) * (Real.sqrt (1 - κ) * Real.sqrt (-κ - 1)) := by ring

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`, the ceiling height satisfies
$0 < \mathrm{ovalMaxCeilingLtNegOne}\;\kappa\;r_0\;D < r_0$. -/
theorem ovalMaxCeilingLtNegOne_pos_lt_r0 {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) :
    0 < ovalMaxCeilingLtNegOne κ r₀ D ∧ ovalMaxCeilingLtNegOne κ r₀ D < r₀ := by
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, -, ⟨P₀, hP₀⟩, -, -, -, -, hr₀, -, -⟩
  obtain ⟨-, -, hP_all⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨-, hP₀_le, -, hr₀_lt_P₀⟩ := hP_all P₀ hP₀
  set M := sSup (norm '' closure D)
  have hr₀_lt_M : r₀ < M := hr₀_lt_P₀.trans_le hP₀_le
  have hM_pos : 0 < M := hr₀.trans hr₀_lt_M
  have hnum_pos : 0 < (-κ - 1) * r₀ ^ 2 := by nlinarith [sq_pos_of_pos hr₀]
  have hden_pos : 0 < -2 * κ * M := by nlinarith
  rw [ovalMaxCeilingLtNegOne_def]
  refine ⟨div_pos hnum_pos hden_pos, (div_lt_iff₀ hden_pos).mpr ?_⟩
  have hmk : -κ - 1 < -2 * κ := by linarith
  have h1 : (-κ - 1) * r₀ < (-2 * κ) * M := by nlinarith
  nlinarith

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D` and $P_1 \in \overline{D}$, there exists
$b_1 \in (\kappa \|P_1\|, \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_1)$ with
$\mathrm{ovalMaxHeightLtNegOne}\;\kappa\;P_1\;b_1 \le \mathrm{ovalMaxCeilingLtNegOne}\;\kappa\;
r_0\;D$. -/
theorem exists_b1_lt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₁ : EuclideanSpace ℝ (Fin n)}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) (hP₁ : P₁ ∈ closure D) :
    ∃ b₁ : ℝ, κ * ‖P₁‖ < b₁ ∧ b₁ < ovalUpperCapBoundLtNegOne κ r₀ P₁ ∧
      ovalMaxHeightLtNegOne κ P₁ b₁ ≤ ovalMaxCeilingLtNegOne κ r₀ D := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hr₀ : 0 < r₀ :=
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.1
  have hrP₁ : r₀ < ‖P₁‖ := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P₁ hP₁).2.2.2
  obtain ⟨hc_pos, hc_lt⟩ := ovalMaxCeilingLtNegOne_pos_lt_r0 hadm
  set c := ovalMaxCeilingLtNegOne κ r₀ D
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hc_lt_P₁ : c < ‖P₁‖ := hc_lt.trans hrP₁
  have hS_pos : 0 < κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2 := by
    have : 0 < ‖P₁‖ ^ 2 - c ^ 2 := by nlinarith
    have : κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2 =
        ‖P₁‖ ^ 2 + (κ ^ 2 - 1) * (‖P₁‖ ^ 2 - c ^ 2) := by ring
    nlinarith [sq_pos_of_pos (hc_pos.trans hc_lt_P₁)]
  have hR_nn : 0 ≤ κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 := by
    have : 0 < ‖P₁‖ ^ 2 - r₀ ^ 2 := by nlinarith
    have : κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 =
        ‖P₁‖ ^ 2 + (κ ^ 2 - 1) * (‖P₁‖ ^ 2 - r₀ ^ 2) := by ring
    nlinarith [sq_pos_of_pos (hr₀.trans hrP₁)]
  set b₁ := -Real.sqrt (κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2)
  have hlt_norm : Real.sqrt (κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2) < -κ * ‖P₁‖ := by
    refine (Real.sqrt_lt' (mul_pos (by linarith) (hr₀.trans hrP₁))).mpr ?_
    have : 0 < (κ ^ 2 - 1) * c ^ 2 := mul_pos hk2 (sq_pos_of_pos hc_pos)
    nlinarith [show (-κ * ‖P₁‖) ^ 2 = κ ^ 2 * ‖P₁‖ ^ 2 by ring]
  have hgt_r₀ : Real.sqrt (κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) <
      Real.sqrt (κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2) := by
    refine Real.sqrt_lt_sqrt hR_nn ?_
    have : c ^ 2 < r₀ ^ 2 := by nlinarith
    nlinarith
  refine ⟨b₁, by linarith, by rw [ovalUpperCapBoundLtNegOne_def]; linarith, ?_⟩
  rw [ovalMaxHeightLtNegOne_def]
  have hb₁_sq : b₁ ^ 2 = κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2 := by
    dsimp [b₁]; rw [neg_sq, Real.sq_sqrt hS_pos.le]
  rw [hb₁_sq, show κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 * ‖P₁‖ ^ 2 - (κ ^ 2 - 1) * c ^ 2) =
    (κ ^ 2 - 1) * c ^ 2 by ring, Real.sqrt_mul hk2.le, Real.sqrt_sq hc_pos.le,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hk2).ne']

/-- If `ovalMaxHeightLtNegOne κ P₁ b₁ ≤ ovalMaxCeilingLtNegOne κ r₀ D`, then for every
$P \in \overline{D}$, $\kappa \|P\| + (1 - \kappa) H_1 <
\mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P$, and $(1 - \kappa) H_1 =
\sqrt{\frac{\kappa - 1}{\kappa + 1}(\kappa^2 \|P_1\|^2 - b_1^2)}$. -/
theorem lt_ovalUpperCapBound_of_maxHeight_le_ceiling {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₁ P : EuclideanSpace ℝ (Fin n)} {b₁ : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP₁ : P₁ ∈ closure D) (hP : P ∈ closure D)
    (hb₁_gt : κ * ‖P₁‖ < b₁) (hb₁_lt : b₁ < ‖P₁‖)
    (hh_le : ovalMaxHeightLtNegOne κ P₁ b₁ ≤ ovalMaxCeilingLtNegOne κ r₀ D) :
    κ * ‖P‖ + (1 - κ) * ovalMaxHeightLtNegOne κ P₁ b₁ <
        ovalUpperCapBoundLtNegOne κ r₀ P ∧
      (1 - κ) * ovalMaxHeightLtNegOne κ P₁ b₁ =
        Real.sqrt ((κ - 1) / (κ + 1) * (κ ^ 2 * ‖P₁‖ ^ 2 - b₁ ^ 2)) := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hr₀ : 0 < r₀ :=
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hP_all⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨-, hP_sup, hP_ne, hrP⟩ := hP_all P hP
  obtain ⟨-, -, hP₁_ne, -⟩ := hP_all P₁ hP₁
  have hP₁_pos : 0 < ‖P₁‖ := norm_pos_iff.mpr hP₁_ne
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have h1mk : 0 < 1 - κ := by linarith
  have hm1k : 0 < -κ - 1 := by linarith
  have hkb₁ : 0 < κ ^ 2 * ‖P₁‖ ^ 2 - b₁ ^ 2 := by
    have hlt := sq_lt_sq' (by linarith : -(-κ * ‖P₁‖) < b₁) (by nlinarith : b₁ < -κ * ‖P₁‖)
    linarith [show (-κ * ‖P₁‖) ^ 2 = κ ^ 2 * ‖P₁‖ ^ 2 by ring]
  set H := ovalMaxHeightLtNegOne κ P₁ b₁
  have hH_pos : 0 < H := by
    rw [show H = ovalMaxHeightLtNegOne κ P₁ b₁ from rfl, ovalMaxHeightLtNegOne_def]
    exact div_pos (Real.sqrt_pos.mpr hkb₁) (Real.sqrt_pos.mpr hk2)
  have hM_pos : 0 < sSup (norm '' closure D) := (hr₀.trans hrP).trans_le hP_sup
  have hH_mul : 2 * (-κ) * ‖P‖ * H ≤ (-κ - 1) * r₀ ^ 2 := by
    have h1 : 2 * (-κ) * ‖P‖ ≤ -2 * κ * sSup (norm '' closure D) := by nlinarith
    have h2 : H ≤ (-κ - 1) * r₀ ^ 2 / (-2 * κ * sSup (norm '' closure D)) := by
      simpa [ovalMaxCeilingLtNegOne_def] using hh_le
    have hden_pos : 0 < -2 * κ * sSup (norm '' closure D) := by nlinarith
    calc
      2 * (-κ) * ‖P‖ * H ≤ (-2 * κ * sSup (norm '' closure D)) * H := by gcongr
      _ ≤ (-2 * κ * sSup (norm '' closure D)) *
            ((-κ - 1) * r₀ ^ 2 / (-2 * κ * sSup (norm '' closure D))) := by gcongr
      _ = (-κ - 1) * r₀ ^ 2 := mul_div_cancel₀ _ hden_pos.ne'
  have hB_pos : 0 < (-κ) * ‖P‖ - (1 - κ) * H := by
    have h1 : 2 * (-κ) * ‖P‖ * ((1 - κ) * H) ≤ (κ ^ 2 - 1) * r₀ ^ 2 := by
      have heq1 : 2 * (-κ) * ‖P‖ * ((1 - κ) * H) = (1 - κ) * (2 * (-κ) * ‖P‖ * H) := by ring
      have heq2 : (1 - κ) * ((-κ - 1) * r₀ ^ 2) = (κ ^ 2 - 1) * r₀ ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hH_mul h1mk.le]
    have h2 : (κ ^ 2 - 1) * r₀ ^ 2 < 2 * (-κ) * ‖P‖ * ((-κ) * ‖P‖) := by
      have hsq_lt : r₀ ^ 2 < ‖P‖ ^ 2 := by nlinarith [hr₀, hrP]
      have h3 : (κ ^ 2 - 1) * r₀ ^ 2 < κ ^ 2 * ‖P‖ ^ 2 := by
        nlinarith [sq_pos_of_pos hr₀, sq_pos_of_pos (hr₀.trans hrP)]
      nlinarith [sq_pos_of_pos (hr₀.trans hrP)]
    have hmul_lt : 2 * (-κ) * ‖P‖ * ((1 - κ) * H) < 2 * (-κ) * ‖P‖ * ((-κ) * ‖P‖) :=
      h1.trans_lt h2
    have hfac_pos : 0 < 2 * (-κ) * ‖P‖ := by nlinarith [hr₀.trans hrP]
    linarith [lt_of_mul_lt_mul_left hmul_lt hfac_pos.le]
  have hlt_sqrt : Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) <
      (-κ) * ‖P‖ - (1 - κ) * H := by
    refine (Real.sqrt_lt' hB_pos).mpr ?_
    have hid : ((-κ) * ‖P‖ - (1 - κ) * H) ^ 2 - (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) =
        (1 - κ) * ((-κ - 1) * r₀ ^ 2 - 2 * (-κ) * ‖P‖ * H) + (1 - κ) ^ 2 * H ^ 2 := by ring
    have hsq_pos : 0 < (1 - κ) ^ 2 * H ^ 2 := by positivity
    nlinarith
  exact ⟨by rw [ovalUpperCapBoundLtNegOne_def]; linarith,
    one_sub_kappa_mul_ovalMaxHeightLtNegOne hκ P₁ b₁⟩

/-- Box lower bound $-\sqrt{\kappa^2 \|P\|^2 - (\kappa^2 - 1) h_{\mathrm{lo}}^2}$ where
$h_{\mathrm{lo}} = (b_1 - \kappa \|P_1\|) / (2 (1 - \kappa))$, giving a parameter strictly inside
$(\kappa \|P\|, \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P)$ whose oval maximum height
is strictly smaller than $(b_1 - \kappa \|P_1\|) / (1 - \kappa)$. -/
def ovalLowerBoxBoundLtNegOne (κ : ℝ) {n : ℕ}
    (P₁ P : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) : ℝ :=
  let h_lo := (b₁ - κ * ‖P₁‖) / (2 * (1 - κ));
  -Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * h_lo ^ 2)

theorem ovalLowerBoxBoundLtNegOne_def (κ : ℝ) {n : ℕ}
    (P₁ P : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) :
    ovalLowerBoxBoundLtNegOne κ P₁ P b₁ =
      -Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 -
        (κ ^ 2 - 1) * ((b₁ - κ * ‖P₁‖) / (2 * (1 - κ))) ^ 2) := by
  rw [ovalLowerBoxBoundLtNegOne]

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`, $P_1, P \in \overline{D}$, and
$\kappa \|P_1\| < b_1 \le \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_1$,
`ovalLowerBoxBoundLtNegOne κ P₁ P b₁` lies strictly between $\kappa \|P\|$ and
`ovalUpperCapBoundLtNegOne κ r₀ P`, and its oval maximum height is strictly smaller than
$(b_1 - \kappa \|P_1\|) / (1 - \kappa)$. -/
theorem ovalLowerBoxBoundLtNegOne_bounds {n : ℕ} {κ τ r₀ b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₁ P : EuclideanSpace ℝ (Fin n)}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP₁ : P₁ ∈ closure D) (hP : P ∈ closure D)
    (hb₁_lb : κ * ‖P₁‖ < b₁) (hb₁_ub : b₁ ≤ ovalUpperCapBoundLtNegOne κ r₀ P₁) :
    κ * ‖P‖ < ovalLowerBoxBoundLtNegOne κ P₁ P b₁ ∧
      ovalLowerBoxBoundLtNegOne κ P₁ P b₁ < ovalUpperCapBoundLtNegOne κ r₀ P ∧
      ovalMaxHeightLtNegOne κ P (ovalLowerBoxBoundLtNegOne κ P₁ P b₁) <
        (b₁ - κ * ‖P₁‖) / (1 - κ) := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hr₀ : 0 < r₀ :=
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hP_all⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨-, -, hP₁_ne, hrP₁⟩ := hP_all P₁ hP₁
  obtain ⟨-, -, hP_ne, hrP⟩ := hP_all P hP
  obtain ⟨-, hu₁_neg, hP₁_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm hP₁
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hb₁_lt : b₁ < ‖P₁‖ := hb₁_ub.trans_lt (hu₁_neg.trans hP₁_pos)
  have h1mk : 0 < 1 - κ := by linarith
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hmin_le_max : (b₁ - κ * ‖P₁‖) / (1 - κ) ≤ ovalMaxHeightLtNegOne κ P₁ b₁ := by
    have heq : (b₁ - κ * ‖P₁‖) / (1 - κ) = (κ * ‖P₁‖ - b₁) / (κ - 1) := by
      field_simp [h1mk.ne', show κ - 1 ≠ 0 by linarith]; ring
    rw [heq, ← (ovalProfileLtNegOne_axis hκ hP₁_ne hb₁_lb hb₁_lt).2.2]
    simpa [ovalMaxHeightLtNegOne_def] using
      (ovalProfileLtNegOne_le_max hκ (‖P₁‖⁻¹ • P₁) hP₁_ne hb₁_lb hb₁_lt).1
  have hmax_le_r₀ : ovalMaxHeightLtNegOne κ P₁ b₁ ≤ r₀ :=
    (ovalProfileLtNegOne_le_r0_of_le_upperCapBound hκ hr₀ hrP₁ hb₁_lb hb₁_ub).1
  set h_min := (b₁ - κ * ‖P₁‖) / (1 - κ)
  set h_lo := (b₁ - κ * ‖P₁‖) / (2 * (1 - κ))
  have hhmin_pos : 0 < h_min := div_pos (by linarith) h1mk
  have hhlo_pos : 0 < h_lo := div_pos (by linarith) (by linarith)
  have hhlo_eq : h_lo = h_min / 2 := by
    dsimp [h_lo, h_min]; rw [div_div, mul_comm (1 - κ) 2]
  have hhlo_lt_min : h_lo < h_min := by linarith
  have hhlo_lt_r₀ : h_lo < r₀ := hhlo_lt_min.trans_le (hmin_le_max.trans hmax_le_r₀)
  set S_r₀ := κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2
  set S_lo := κ ^ 2 * ‖P‖ ^ 2 - (κ ^ 2 - 1) * h_lo ^ 2
  have hSr₀_pos : 0 < S_r₀ := by
    have h1 : 0 < ‖P‖ ^ 2 - r₀ ^ 2 := by nlinarith
    have h2 : S_r₀ = ‖P‖ ^ 2 + (κ ^ 2 - 1) * (‖P‖ ^ 2 - r₀ ^ 2) := by dsimp [S_r₀]; ring
    nlinarith [sq_pos_of_pos hP_pos]
  have hSr₀_lt_Slo : S_r₀ < S_lo := by
    have hsq : h_lo ^ 2 < r₀ ^ 2 := by nlinarith
    dsimp [S_r₀, S_lo]; nlinarith
  have hSlo_nn : 0 ≤ S_lo := (hSr₀_pos.trans hSr₀_lt_Slo).le
  have hsqrt_lt_norm : Real.sqrt S_lo < -κ * ‖P‖ := by
    refine (Real.sqrt_lt' (mul_pos (by linarith) hP_pos)).mpr ?_
    have hdiff : 0 < (κ ^ 2 - 1) * h_lo ^ 2 := mul_pos hk2 (sq_pos_of_pos hhlo_pos)
    dsimp [S_lo]; nlinarith [show (-κ * ‖P‖) ^ 2 = κ ^ 2 * ‖P‖ ^ 2 by ring]
  have hsqrt_r₀_lt_lo : Real.sqrt S_r₀ < Real.sqrt S_lo :=
    Real.sqrt_lt_sqrt hSr₀_pos.le hSr₀_lt_Slo
  rw [ovalLowerBoxBoundLtNegOne_def, ovalUpperCapBoundLtNegOne_def]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [ovalMaxHeightLtNegOne_def, neg_sq, Real.sq_sqrt hSlo_nn]
  have hid : κ ^ 2 * ‖P‖ ^ 2 - S_lo = (κ ^ 2 - 1) * h_lo ^ 2 := by dsimp [S_lo]; ring
  rw [hid, Real.sqrt_mul hk2.le, Real.sqrt_sq hhlo_pos.le,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hk2).ne']
  exact hhlo_lt_min

/-! ### Section 2: Discrete refractors and strict monotonicity in $b$ -/

private lemma discreteLtNegOne_cap_all {n m : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ j, P j ∈ closure D)
    (hb_gt : ∀ j, κ * ‖P j‖ < b j)
    (hb_le : ∀ j, b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) :
    ∀ j, ∀ x ∈ closure Ω,
      ovalCapThreshold κ (P j) (b j) * ‖P j‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P j⟫_ℝ ∧
        ovalCapThreshold κ (P j) (b j) ≤
          ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P j‖⁻¹ • P j⟫_ℝ := by
  obtain ⟨δ, hδ_pos, hstrict⟩ := strict_cap_of_sub_le_admissibleLtNegOne hadm
  intro j x hx
  obtain ⟨-, hu_neg, hPj_pos, hu_sub⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem j)
  have hPj_ne : P j ≠ 0 := norm_pos_iff.mp hPj_pos
  have hbj_lt : b j < ‖P j‖ := (hb_le j).trans_lt (hu_neg.trans hPj_pos)
  have hsub_le : b j - κ * ‖P j‖ ≤ (1 - κ) * r₀ := by linarith [hb_le j]
  have h1 := hstrict (P j) (hP_mem j) (b j) (hb_gt j) hbj_lt hsub_le x hx
  have hmul_le : ovalCapThreshold κ (P j) (b j) * ‖P j‖ ≤
      ⟪(x : EuclideanSpace ℝ (Fin n)), P j⟫_ℝ := by
    linarith [mul_pos hδ_pos hPj_pos]
  have hdiv_le : ovalCapThreshold κ (P j) (b j) ≤
      ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P j‖⁻¹ • P j⟫_ℝ := by
    refine le_of_mul_le_mul_right ?_ hPj_pos
    rwa [real_inner_smul_right, inv_mul_eq_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hPj_ne)]
  exact ⟨hmul_le, hdiv_le⟩

private lemma exists_supporting_index_discreteLtNegOne {n m : ℕ} [NeZero m] {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ j, P j ∈ closure D)
    (hb_gt : ∀ j, κ * ‖P j‖ < b j)
    (hb_le : ∀ j, b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ j : Fin m,
      P j ∈ refractorMapLtNegOne κ Ω D (discreteRefractorProfileLtNegOne κ P b) x := by
  have hcap_all := discreteLtNegOne_cap_all hadm hP_mem hb_gt hb_le
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P i) (b i))
  obtain ⟨-, hu_neg, hPj_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem j)
  refine ⟨j, mem_refractorMapLtNegOne_iff.mpr ⟨hP_mem j, b j, ?_⟩⟩
  rw [isSupportingOvalLtNegOne_iff]
  exact ⟨hb_gt j, (hb_le j).trans_lt (hu_neg.trans hPj_pos), fun y hy ↦ (hcap_all j y hy).2,
    fun y _ ↦ by
      rw [discreteRefractorProfileLtNegOne_def]
      exact Finset.le_sup' (fun i ↦ ovalProfileLtNegOne κ y.1 (P i) (b i)) (Finset.mem_univ j),
    by rw [discreteRefractorProfileLtNegOne_def, hj]⟩

/-- A discrete oval-envelope profile $\rho_{\mathbf{b}}(x) = \max_j h_\kappa(x, P_j, b_j)$ with
$P_j \in \overline{D}$ and $\kappa \|P_j\| < b_j \le \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;
r_0\;P_j$ defines a near-field refractor satisfying the uniform cone bounds
$0 < (b_0 - \kappa \|P_0\|) / (1 - \kappa) \le \rho_{\mathbf{b}}(x) \le r_0$ on
$\overline{\Omega}$. -/
theorem discreteRefractorProfileLtNegOne_isNearFieldRefractor {n m : ℕ} [NeZero m]
    {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ j, P j ∈ closure D)
    (hb_gt : ∀ j, κ * ‖P j‖ < b j)
    (hb_le : ∀ j, b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) :
    0 < (b 0 - κ * ‖P 0‖) / (1 - κ) ∧
      (∀ x ∈ closure Ω,
        (b 0 - κ * ‖P 0‖) / (1 - κ) ≤ discreteRefractorProfileLtNegOne κ P b x ∧
          discreteRefractorProfileLtNegOne κ P b x ≤ r₀) ∧
      IsNearFieldRefractorLtNegOne κ r₀ Ω D (discreteRefractorProfileLtNegOne κ P b) := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hr₀ : 0 < r₀ :=
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.1
  have h1mk : 0 < 1 - κ := by linarith
  have hcap_all := discreteLtNegOne_cap_all hadm hP_mem hb_gt hb_le
  obtain ⟨-, -, hP_all⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  have hC₁_pos : 0 < (b 0 - κ * ‖P 0‖) / (1 - κ) := div_pos (by linarith [hb_gt 0]) h1mk
  have hbounds : ∀ x ∈ closure Ω,
      (b 0 - κ * ‖P 0‖) / (1 - κ) ≤ discreteRefractorProfileLtNegOne κ P b x ∧
        discreteRefractorProfileLtNegOne κ P b x ≤ r₀ := fun x hx ↦ by
    rw [discreteRefractorProfileLtNegOne_def]
    constructor
    · obtain ⟨-, hu₀_neg, hP₀_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem 0)
      have hP₀_ne : P 0 ≠ 0 := norm_pos_iff.mp hP₀_pos
      have hb₀_lt : b 0 < ‖P 0‖ := (hb_le 0).trans_lt (hu₀_neg.trans hP₀_pos)
      have hmin := ovalProfileLtNegOne_ge_min hκ x.2 hP₀_ne (hb_gt 0) hb₀_lt
        (hcap_all 0 x hx).1
      have heq : (b 0 - κ * ‖P 0‖) / (1 - κ) = (κ * ‖P 0‖ - b 0) / (κ - 1) := by
        field_simp [h1mk.ne', show κ - 1 ≠ 0 by linarith]; ring
      exact (heq ▸ hmin).trans
        (Finset.le_sup' (fun i ↦ ovalProfileLtNegOne κ x.1 (P i) (b i)) (Finset.mem_univ 0))
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hrPj : r₀ < ‖P j‖ := (hP_all (P j) (hP_mem j)).2.2.2
      exact (ovalProfileLtNegOne_le_r0_of_le_upperCapBound hκ hr₀ hrPj
        (hb_gt j) (hb_le j)).2 (x : EuclideanSpace ℝ (Fin n))
  refine ⟨hC₁_pos, hbounds, isNearFieldRefractorLtNegOne_iff.mpr ⟨fun x hx ↦ ?_, fun x₀ _ ↦ ?_⟩⟩
  · exact ⟨hC₁_pos.trans_le (hbounds x hx).1, (hbounds x hx).2⟩
  · obtain ⟨j₀, hj₀⟩ := exists_supporting_index_discreteLtNegOne hadm hP_mem hb_gt hb_le x₀
    have h := mem_refractorMapLtNegOne_iff.mp hj₀
    exact ⟨P j₀, h.1, h.2⟩

/-- Strict monotonicity of $b \mapsto h_\kappa(x, P, b)$ in $b$ on the oval cap
$\langle x, P \rangle \ge I_\kappa(P, b_i) \|P\|$ for $\kappa < -1$ and $x \in S^{n-1}$. -/
theorem strictMono_ovalProfileLtNegOne_b {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hP : P ≠ 0) {b₁ b₂ : ℝ} (hb₁ : κ * ‖P‖ < b₁) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ < ‖P‖)
    (hcap₁ : ovalCapThreshold κ P b₁ * ‖P‖ ≤ ⟪x, P⟫_ℝ)
    (hcap₂ : ovalCapThreshold κ P b₂ * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    ovalProfileLtNegOne κ x P b₁ < ovalProfileLtNegOne κ x P b₂ := by
  by_contra hnot
  push Not at hnot
  set h₁ := ovalProfileLtNegOne κ x P b₁
  set h₂ := ovalProfileLtNegOne κ x P b₂
  obtain ⟨hcart₁, hu₁_ne⟩ :=
    ovalProfileLtNegOne_cartesian hκ hx hP hb₁ (hb₁₂.trans hb₂) hcap₁
  obtain ⟨hcart₂, hu₂_ne⟩ :=
    ovalProfileLtNegOne_cartesian hκ hx hP (hb₁.trans hb₁₂) hb₂ hcap₂
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hk2_pos : 0 < κ ^ 2 := by nlinarith
  have hk_neg : κ < 0 := by linarith
  have hbranch : ∀ b h : ℝ, h = ovalProfileLtNegOne κ x P b →
      h + κ * ‖P - h • x‖ = b → κ⁻¹ * ‖P - h • x‖ ≤ ⟪x, P⟫_ℝ - h := by
    intro b h hh hcart
    have hle : (κ ^ 2 - 1) * h ≤ κ ^ 2 * ⟪x, P⟫_ℝ - b := by
      rw [hh, ovalProfileLtNegOne_def, mul_div_cancel₀ _ hk2.ne']
      linarith [Real.sqrt_nonneg
        ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))]
    have hmul : κ * ‖P - h • x‖ ≤ κ ^ 2 * (⟪x, P⟫_ℝ - h) := by linarith
    have hcancel : κ ^ 2 * (κ⁻¹ * ‖P - h • x‖) = κ * ‖P - h • x‖ := by
      field_simp [hk_neg.ne]
    exact le_of_mul_le_mul_left (hcancel.symm ▸ hmul) hk2_pos
  have hbr₁ := hbranch b₁ h₁ rfl hcart₁
  have hbr₂ := hbranch b₂ h₂ rfl hcart₂
  have hsum_br : κ⁻¹ * (‖P - h₁ • x‖ + ‖P - h₂ • x‖) ≤ 2 * ⟪x, P⟫_ℝ - h₁ - h₂ := by linarith
  have hdiff_nn : 0 ≤ h₁ - h₂ := sub_nonneg.mpr hnot
  have hmul_diff := mul_le_mul_of_nonneg_left hsum_br hdiff_nn
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hsq_id : ‖P - h₂ • x‖ ^ 2 - ‖P - h₁ • x‖ ^ 2 = (h₁ - h₂) * (2 * ⟪x, P⟫_ℝ - h₁ - h₂) := by
    have hsq : ∀ t : ℝ, ‖P - t • x‖ ^ 2 = ‖P‖ ^ 2 - 2 * t * ⟪x, P⟫_ℝ + t ^ 2 := fun t ↦ by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx_norm, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm P x]
      ring
    rw [hsq h₂, hsq h₁]; ring
  have hnorm_sum_pos : 0 < ‖P - h₁ • x‖ + ‖P - h₂ • x‖ :=
    add_pos (norm_pos_iff.mpr hu₁_ne) (norm_pos_iff.mpr hu₂_ne)
  have hdiv_le : κ⁻¹ * (h₁ - h₂) ≤ ‖P - h₂ • x‖ - ‖P - h₁ • x‖ := by
    refine le_of_mul_le_mul_right ?_ hnorm_sum_pos
    have hsq_factor : (‖P - h₂ • x‖ - ‖P - h₁ • x‖) * (‖P - h₁ • x‖ + ‖P - h₂ • x‖) =
        ‖P - h₂ • x‖ ^ 2 - ‖P - h₁ • x‖ ^ 2 := by ring
    linarith
  have hmul_k := mul_le_mul_of_nonpos_left hdiv_le hk_neg.le
  have hcancel : κ * (κ⁻¹ * (h₁ - h₂)) = h₁ - h₂ := by field_simp [hk_neg.ne]
  linarith

/-! ### Section 3: Trace and measure identities (`Remark 6.1`) -/

/-- Trace and measure identities (`Remark 6.1`) for discrete refractors with injective target
points $P_0, \ldots, P_{m-1} \in \overline{D}$: open-complement trace agreement modulo $E$,
singleton additivity, and vanishing off $\{P_0, \ldots, P_{m-1}\}$. -/
theorem discreteRefractorLtNegOne_trace_single_point {n m : ℕ} [NeZero m]
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hb_gt : ∀ j, κ * ‖P j‖ < b j)
    (hb_le : ∀ j, b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let ρ := discreteRefractorProfileLtNegOne κ P b
    let E := refractorSingularSet Ω ρ
    (∀ j : Fin m,
      let G := (P '' {k | k ≠ j})ᶜ
      IsOpen G ∧
        traceMapLtNegOne κ Ω D ρ {P j} \ E = traceMapLtNegOne κ Ω D ρ G \ E ∧
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ G =
          refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j}) ∧
      ∑ j : Fin m, refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j} =
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ∧
      ∀ ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet ω → (∀ j, P j ∉ ω) →
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = 0 := by
  intro μ_sph ρ E
  have hρ := (discreteRefractorProfileLtNegOne_isNearFieldRefractor hadm hP_mem hb_gt hb_le).2.2
  have hE_null : μ_sph E = 0 := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · intro G
    have htrace_eq : traceMapLtNegOne κ Ω D ρ {P j} \ E = traceMapLtNegOne κ Ω D ρ G \ E := by
      ext x
      simp only [Set.mem_sdiff, mem_traceMapLtNegOne_iff, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨fun ⟨⟨hx_cl, hPj⟩, hx_ns⟩ ↦ ⟨⟨hx_cl, P j, ?_, hPj⟩, hx_ns⟩, ?_⟩
      · rintro ⟨k, hkj, hk_eq⟩; exact hkj (hP_inj hk_eq)
      · rintro ⟨⟨hx_cl, Q, hQG, hQ⟩, hx_ns⟩
        obtain ⟨k, hk⟩ := exists_supporting_index_discreteLtNegOne hadm hP_mem hb_gt hb_le x
        have hQ_eq := subsingleton_refractorMapLtNegOne_of_notMem_singularSet
          hadm hρ ⟨hx_cl, hx_ns⟩ hQ hk
        have hkj : k = j := by by_contra hne; exact hQG ⟨k, hne, hQ_eq.symm⟩
        exact ⟨⟨hx_cl, hkj ▸ hk⟩, hx_ns⟩
    have hae : traceMapLtNegOne κ Ω D ρ G =ᵐ[μ_sph] traceMapLtNegOne κ Ω D ρ {P j} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [compl_mem_ae_iff.mpr hE_null] with x hxE
      have hiff := Set.ext_iff.mp htrace_eq x
      simp only [Set.mem_sdiff] at hiff
      exact ⟨fun hx ↦ (hiff.mpr ⟨hx, hxE⟩).1, fun hx ↦ (hiff.mp ⟨hx, hxE⟩).1⟩
    exact ⟨(Set.toFinite _).isClosed.isOpen_compl, htrace_eq,
      refractorMeasureValLtNegOne_congr_ae κ z₁ z₂ A_par A_perp Ω D f ρ hae⟩
  · have hsum := refractorMeasureValLtNegOne_biUnion_finset hadm hρ hz₁ hz₂ hA hf_int hf_nn
      Finset.univ (fun j ↦ ({P j} : Set (EuclideanSpace ℝ (Fin n))))
      (fun _ _ ↦ measurableSet_singleton _)
      (fun _ _ _ _ hij ↦ disjoint_singleton.mpr (hP_inj.ne hij))
    have htrace_range :
        traceMapLtNegOne κ Ω D ρ (⋃ j ∈ (Finset.univ : Finset (Fin m)), {P j}) = closure Ω := by
      ext x
      simp only [mem_traceMapLtNegOne_iff, Set.mem_iUnion, Finset.mem_univ,
        Set.mem_singleton_iff, exists_prop, true_and]
      refine ⟨And.left, fun hx ↦ ?_⟩
      obtain ⟨j, hj⟩ := exists_supporting_index_discreteLtNegOne hadm hP_mem hb_gt hb_le x
      exact ⟨hx, P j, ⟨j, rfl⟩, hj⟩
    rw [← hsum, refractorMeasureValLtNegOne_def, htrace_range]
  · intro ω _ hω_disj
    have hsub : traceMapLtNegOne κ Ω D ρ ω ⊆ E := fun x hx ↦ by
      by_contra hxE
      rcases mem_traceMapLtNegOne_iff.mp hx with ⟨hx_cl, Q, hQω, hQ⟩
      obtain ⟨j, hj⟩ := exists_supporting_index_discreteLtNegOne hadm hP_mem hb_gt hb_le x
      exact hω_disj j (subsingleton_refractorMapLtNegOne_of_notMem_singularSet
        hadm hρ ⟨hx_cl, hxE⟩ hQ hj ▸ hQω)
    rw [refractorMeasureValLtNegOne_def]
    exact setIntegral_measure_zero _ (measure_mono_null hsub hE_null)

/-! ### Section 4: Lemma 6.1 — Nonemptiness and upper bounds on $W$ -/

private lemma integrableOn_mul_refractorTransmission_lt_neg_one {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    IntegrableOn (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x)
      (closure Ω) μ_sph ∧
      ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ≤
        ∫ x in closure Ω, f x ∂μ_sph := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  obtain ⟨_, _, _, _, _, htrans⟩ := exists_refractor_fresnel_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA
  have hae : ∀ᵐ x ∂(μ_sph.restrict (closure Ω)),
      0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
        refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr
        (measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ))] with x hx₁ hx₂
    obtain ⟨hlb, hub⟩ := htrans x ⟨hx₁, hx₂⟩
    exact ⟨by linarith, hub⟩
  have hft_int : IntegrableOn
      (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x) (closure Ω) μ_sph := by
    refine hf_int.mono' (hf_int.aestronglyMeasurable.mul
      (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ hz₁ hz₂).1) ?_
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, hae] with x hx₁ ⟨h0, h1⟩
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (hf_nn x hx₁), abs_of_nonneg h0]
    exact mul_le_of_le_one_right (hf_nn x hx₁) h1
  refine ⟨hft_int, integral_mono_ae hft_int hf_int ?_⟩
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, hae] with x hx₁ ⟨_, h1⟩
  exact mul_le_of_le_one_right (hf_nn x hx₁) h1

/-- Core `Lemma 6.1` assuming an integral transmission lower bound on
discrete near-field refractors directly. -/
theorem lem6_1_lt_neg_one_of_integral_ge {n m : ℕ} [NeZero m]
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : Fin m → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (_hm : 2 ≤ m) (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hg_pos : ∀ j, 0 < g j)
    (h_int_ge : ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ →
      ∑ j : Fin m, g j ≤
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ ovalUpperCapBoundLtNegOne κ r₀ (P 0)) :
    (let b₀ : Fin m → ℝ :=
      fun j ↦ if j = 0 then b₁ else ovalLowerBoxBoundLtNegOne κ (P 0) (P j) b₁
    (∀ j, κ * ‖P j‖ < b₀ j ∧ b₀ j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) ∧
      ∀ j ≠ 0,
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileLtNegOne κ P b₀) {P j} = 0 ∧ 0 ≤ g j) ∧
      ∀ b : Fin m → ℝ, b 0 = b₁ → (∀ j, κ * ‖P j‖ < b j) →
        (∀ j, b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) →
        (∀ j ≠ 0,
          refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
            (discreteRefractorProfileLtNegOne κ P b) {P j} ≤ g j) →
        g 0 ≤ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileLtNegOne κ P b) {P 0} ∧
          ∀ j,
            b j ≤ κ * ‖P j‖ + (1 - κ) * ovalMaxHeightLtNegOne κ (P 0) b₁ ∧
              b j ≤ κ * ‖P j‖ +
                Real.sqrt ((κ - 1) / (κ + 1) * (κ ^ 2 * ‖P 0‖ ^ 2 - b₁ ^ 2)) := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have h1mk : 0 < 1 - κ := by linarith
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  obtain ⟨-, -, hP_all⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  constructor
  · intro b₀
    have hb₀_0 : b₀ 0 = b₁ := by simp [b₀]
    have hb₀_prop :
        ∀ j, κ * ‖P j‖ < b₀ j ∧ b₀ j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j) := fun j ↦ by
      by_cases hj : j = 0
      · subst hj; rw [hb₀_0]; exact ⟨hb₁_lb, hb₁_ub⟩
      · simp only [b₀, hj, ↓reduceIte]
        have hb := ovalLowerBoxBoundLtNegOne_bounds hadm (hP_mem 0) (hP_mem j) hb₁_lb hb₁_ub
        exact ⟨hb.1, hb.2.1.le⟩
    refine ⟨hb₀_prop, fun j hj ↦ ?_⟩
    set ρ₀ := discreteRefractorProfileLtNegOne κ P b₀
    have hb₀_gt : ∀ i, κ * ‖P i‖ < b₀ i := fun i ↦ (hb₀_prop i).1
    have hb₀_le : ∀ i, b₀ i ≤ ovalUpperCapBoundLtNegOne κ r₀ (P i) := fun i ↦ (hb₀_prop i).2
    have hρ₀ := (discreteRefractorProfileLtNegOne_isNearFieldRefractor hadm hP_mem
      hb₀_gt hb₀_le).2.2
    have hcap₀ := discreteLtNegOne_cap_all hadm hP_mem hb₀_gt hb₀_le
    obtain ⟨-, hu₀_neg, hP₀_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem 0)
    have hP₀_ne : P 0 ≠ 0 := norm_pos_iff.mp hP₀_pos
    have hb₀_lt_0 : b₀ 0 < ‖P 0‖ := (hb₀_le 0).trans_lt (hu₀_neg.trans hP₀_pos)
    have hρ₀_eq : ∀ x ∈ closure Ω, ρ₀ x = ovalProfileLtNegOne κ x.1 (P 0) (b₀ 0) := fun x hx ↦ by
      rw [show ρ₀ x = discreteRefractorProfileLtNegOne κ P b₀ x from rfl,
        discreteRefractorProfileLtNegOne_def]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (Finset.le_sup' (fun j ↦ ovalProfileLtNegOne κ x.1 (P j) (b₀ j)) (Finset.mem_univ 0))
      by_cases hi : i = 0
      · subst hi; exact le_rfl
      · obtain ⟨-, hui_neg, hPi_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem i)
        have hPi_ne : P i ≠ 0 := norm_pos_iff.mp hPi_pos
        have hb₀_lt_i : b₀ i < ‖P i‖ := (hb₀_le i).trans_lt (hui_neg.trans hPi_pos)
        have h1 : ovalProfileLtNegOne κ x.1 (P i) (b₀ i) ≤
            ovalMaxHeightLtNegOne κ (P i) (b₀ i) := by
          simpa [ovalMaxHeightLtNegOne_def] using
            (ovalProfileLtNegOne_le_max hκ x.1 hPi_ne (hb₀_gt i) hb₀_lt_i).1
        have h2 : ovalMaxHeightLtNegOne κ (P i) (b₀ i) < (b₁ - κ * ‖P 0‖) / (1 - κ) := by
          simpa [b₀, hi] using
            (ovalLowerBoxBoundLtNegOne_bounds hadm (hP_mem 0) (hP_mem i) hb₁_lb hb₁_ub).2.2
        have h3 : (b₁ - κ * ‖P 0‖) / (1 - κ) ≤ ovalProfileLtNegOne κ x.1 (P 0) (b₀ 0) := by
          have hmin := ovalProfileLtNegOne_ge_min hκ x.2 hP₀_ne (hb₀_gt 0) hb₀_lt_0
            (hcap₀ 0 x hx).1
          have heq : (b₁ - κ * ‖P 0‖) / (1 - κ) = (κ * ‖P 0‖ - b₀ 0) / (κ - 1) := by
            rw [hb₀_0]; field_simp [h1mk.ne', show κ - 1 ≠ 0 by linarith]; ring
          exact heq ▸ hmin
        exact (h1.trans_lt h2).le.trans h3
    have hP0_map : ∀ x ∈ closure Ω, P 0 ∈ refractorMapLtNegOne κ Ω D ρ₀ x := fun x hx ↦
      mem_refractorMapLtNegOne_iff.mpr ⟨hP_mem 0, b₀ 0, isSupportingOvalLtNegOne_iff.mpr
        ⟨hb₀_gt 0, hb₀_lt_0, fun y hy ↦ (hcap₀ 0 y hy).2,
          fun y _ ↦ by
            rw [show ρ₀ y = discreteRefractorProfileLtNegOne κ P b₀ y from rfl,
              discreteRefractorProfileLtNegOne_def]
            exact Finset.le_sup' (fun j ↦ ovalProfileLtNegOne κ y.1 (P j) (b₀ j))
              (Finset.mem_univ 0),
          hρ₀_eq x hx⟩⟩
    have hsub : traceMapLtNegOne κ Ω D ρ₀ {P j} ⊆ refractorSingularSet Ω ρ₀ := fun x hx ↦ by
      by_contra hxE
      rcases mem_traceMapLtNegOne_iff.mp hx with ⟨hx_cl, Q, hQ, hQ_map⟩
      rw [Set.mem_singleton_iff] at hQ; subst hQ
      exact hj (hP_inj (subsingleton_refractorMapLtNegOne_of_notMem_singularSet
        hadm hρ₀ ⟨hx_cl, hxE⟩ hQ_map (hP0_map x hx_cl)))
    rw [refractorMeasureValLtNegOne_def]
    exact ⟨setIntegral_measure_zero _
      (measure_mono_null hsub (measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ₀)),
      (hg_pos j).le⟩
  · intro b hb0 hb_gt hb_le hble
    set ρ := discreteRefractorProfileLtNegOne κ P b
    have hρ := (discreteRefractorProfileLtNegOne_isNearFieldRefractor hadm hP_mem hb_gt hb_le).2.2
    obtain ⟨_, hsum_eq, _⟩ := discreteRefractorLtNegOne_trace_single_point hadm hP_mem hP_inj
      hb_gt hb_le hz₁ hz₂ hA hf_int hf_nn
    have hnull := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ
    have hsum_le : ∑ j : Fin m, g j ≤
        ∑ j : Fin m, refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j} :=
      (h_int_ge ρ hρ).trans hsum_eq.symm.le
    have hsplit_g := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0)).symm
    have hsplit_G := (Finset.add_sum_erase Finset.univ
      (fun j ↦ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j})
      (Finset.mem_univ 0)).symm
    have herase_le := Finset.sum_le_sum fun j (hj : j ∈ Finset.univ.erase 0) ↦
      hble j (Finset.ne_of_mem_erase hj)
    have hg₀_le : g 0 ≤ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P 0} := by
      linarith
    have hx₀_ex : ∃ x₀ ∈ traceMapLtNegOne κ Ω D ρ {P 0}, x₀ ∉ refractorSingularSet Ω ρ := by
      by_contra hnot; push Not at hnot
      have h0 : refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P 0} = 0 := by
        rw [refractorMeasureValLtNegOne_def]
        exact setIntegral_measure_zero _ (measure_mono_null hnot hnull)
      linarith [hg_pos 0]
    obtain ⟨x₀, hx₀_trace, hx₀_nsing⟩ := hx₀_ex
    rcases mem_traceMapLtNegOne_iff.mp hx₀_trace with ⟨hx₀_cl, Q, hQ, hQ_map⟩
    rw [Set.mem_singleton_iff] at hQ; subst hQ
    obtain ⟨k, -, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ ovalProfileLtNegOne κ x₀.1 (P i) (b i))
    have hcap_all := discreteLtNegOne_cap_all hadm hP_mem hb_gt hb_le
    have hρ_ge : ∀ i y, ovalProfileLtNegOne κ y.1 (P i) (b i) ≤ ρ y := fun i y ↦ by
      rw [show ρ y = discreteRefractorProfileLtNegOne κ P b y from rfl,
        discreteRefractorProfileLtNegOne_def]
      exact Finset.le_sup' (fun j ↦ ovalProfileLtNegOne κ y.1 (P j) (b j)) (Finset.mem_univ i)
    obtain ⟨-, huk_neg, hPk_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem k)
    have hk_map : P k ∈ refractorMapLtNegOne κ Ω D ρ x₀ :=
      mem_refractorMapLtNegOne_iff.mpr ⟨hP_mem k, b k, isSupportingOvalLtNegOne_iff.mpr
        ⟨hb_gt k, (hb_le k).trans_lt (huk_neg.trans hPk_pos), fun y hy ↦ (hcap_all k y hy).2,
          fun y _ ↦ hρ_ge k y,
          by rw [show ρ x₀ = discreteRefractorProfileLtNegOne κ P b x₀ from rfl,
            discreteRefractorProfileLtNegOne_def, hk_eq]⟩⟩
    have hk0 : k = 0 := hP_inj <|
      subsingleton_refractorMapLtNegOne_of_notMem_singularSet hadm hρ ⟨hx₀_cl, hx₀_nsing⟩
        hk_map hQ_map
    have hρx₀_eq : ρ x₀ = ovalProfileLtNegOne κ x₀.1 (P 0) b₁ := by
      rw [show ρ x₀ = discreteRefractorProfileLtNegOne κ P b x₀ from rfl,
        discreteRefractorProfileLtNegOne_def, hk_eq, hk0, hb0]
    refine ⟨hg₀_le, fun j ↦ ?_⟩
    obtain ⟨-, hu₀_neg, hP₀_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem 0)
    obtain ⟨-, huj_neg, hPj_pos, -⟩ := ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem j)
    have hP₀_ne : P 0 ≠ 0 := norm_pos_iff.mp hP₀_pos
    have hPj_ne : P j ≠ 0 := norm_pos_iff.mp hPj_pos
    have hb₁_lt : b₁ < ‖P 0‖ := hb₁_ub.trans_lt (hu₀_neg.trans hP₀_pos)
    have hbj_lt : b j < ‖P j‖ := (hb_le j).trans_lt (huj_neg.trans hPj_pos)
    have hmin_j : (b j - κ * ‖P j‖) / (1 - κ) ≤ ovalProfileLtNegOne κ x₀.1 (P j) (b j) := by
      have hmin := ovalProfileLtNegOne_ge_min hκ x₀.2 hPj_ne (hb_gt j) hbj_lt
        (hcap_all j x₀ hx₀_cl).1
      have heq : (b j - κ * ‖P j‖) / (1 - κ) = (κ * ‖P j‖ - b j) / (κ - 1) := by
        field_simp [h1mk.ne', show κ - 1 ≠ 0 by linarith]; ring
      exact heq ▸ hmin
    have hmax_0 : ovalProfileLtNegOne κ x₀.1 (P 0) b₁ ≤ ovalMaxHeightLtNegOne κ (P 0) b₁ := by
      simpa [ovalMaxHeightLtNegOne_def] using
        (ovalProfileLtNegOne_le_max hκ x₀.1 hP₀_ne hb₁_lb hb₁_lt).1
    have hle_H : (b j - κ * ‖P j‖) / (1 - κ) ≤ ovalMaxHeightLtNegOne κ (P 0) b₁ :=
      hmin_j.trans ((hρ_ge j x₀).trans (hρx₀_eq ▸ hmax_0))
    have hmul_H : b j ≤ κ * ‖P j‖ + (1 - κ) * ovalMaxHeightLtNegOne κ (P 0) b₁ := by
      have h1 := (div_le_iff₀ h1mk).mp hle_H
      linarith
    exact ⟨hmul_H, by rwa [← one_sub_kappa_mul_ovalMaxHeightLtNegOne hκ (P 0) b₁]⟩

/-- Lemma 6.1: nonemptiness of the admissible parameter set $W$ and uniform
upper bounds $b_j \le \kappa \|P_j\| + (1 - \kappa) H_1 = \kappa \|P_j\| +
\sqrt{\frac{\kappa - 1}{\kappa + 1}(\kappa^2 \|P_0\|^2 - b_1^2)}$ for every $\mathbf{b} \in W$. -/
theorem lem6_1_lt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : Fin m → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hm : 2 ≤ m) (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hg_pos : ∀ j, 0 < g j)
    (hA5 : ∑ j : Fin m, g j ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ ovalUpperCapBoundLtNegOne κ r₀ (P 0)) :
    (let b₀ : Fin m → ℝ :=
      fun j ↦ if j = 0 then b₁ else ovalLowerBoxBoundLtNegOne κ (P 0) (P j) b₁
    (∀ j, κ * ‖P j‖ < b₀ j ∧ b₀ j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) ∧
      ∀ j ≠ 0,
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileLtNegOne κ P b₀) {P j} = 0 ∧ 0 ≤ g j) ∧
      ∀ b : Fin m → ℝ, b 0 = b₁ → (∀ j, κ * ‖P j‖ < b j) →
        (∀ j, b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) →
        (∀ j ≠ 0,
          refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
            (discreteRefractorProfileLtNegOne κ P b) {P j} ≤ g j) →
        g 0 ≤ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileLtNegOne κ P b) {P 0} ∧
          ∀ j,
            b j ≤ κ * ‖P j‖ + (1 - κ) * ovalMaxHeightLtNegOne κ (P 0) b₁ ∧
              b j ≤ κ * ‖P j‖ +
                Real.sqrt ((κ - 1) / (κ + 1) * (κ ^ 2 * ‖P 0‖ ^ 2 - b₁ ^ 2)) := by
  refine lem6_1_lt_neg_one_of_integral_ge hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hm hP_mem hP_inj
    hg_pos (fun ρ hρ ↦ ?_) hb₁_lb hb₁_ub
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  obtain ⟨_, _, htrans⟩ := refractor_fresnel_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA hε hmargin
  have hnull := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ
  have hft_int := (integrableOn_mul_refractorTransmission_lt_neg_one hadm hρ hz₁ hz₂ hA
    hf_int hf_nn).1
  refine hA5.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hf_int.const_mul _) hft_int ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (htrans x ⟨hx₁, hx₂⟩).2.2.1 (hf_nn x hx₁)

/-! ### Section 5: Uniform convergence (`Lemma 6.2`) and continuity (`Lemma 6.3`) -/

private lemma sup'_abs_sub_lt {m : ℕ} [NeZero m] {u v : Fin m → ℝ} {ε : ℝ}
    (huv : ∀ j : Fin m, |u j - v j| < ε) :
    |Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.sup' Finset.univ_nonempty v| < ε := by
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  obtain ⟨j₂, -, hj₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have h1 : Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.sup' Finset.univ_nonempty v < ε :=
    by linarith [Finset.le_sup' v (Finset.mem_univ j₁), (abs_lt.mp (huv j₁)).2, hj₁]
  have h2 : Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.sup' Finset.univ_nonempty u < ε :=
    by linarith [Finset.le_sup' u (Finset.mem_univ j₂), (abs_lt.mp (huv j₂)).1, hj₂]
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Lemma 6.2: if $\mathbf{b}_k \to \mathbf{b}_0$ in a compact box inside
$\prod_j (\kappa \|P_j\|, \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_j]$, then
$\rho_{\mathbf{b}_k} \to \rho_{\mathbf{b}_0}$ uniformly on $\overline{\Omega}$. -/
theorem lem6_2_uniform_convergence_lt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {δ_lo δ_hi : Fin m → ℝ} {b_seq : ℕ → Fin m → ℝ} {b_lim : Fin m → ℝ}
    (_hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (_hP_mem : ∀ j, P j ∈ closure D)
    (_hlo : ∀ j, κ * ‖P j‖ < δ_lo j)
    (_hhi : ∀ j, δ_hi j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j))
    (hb_mem : ∀ k j, δ_lo j ≤ b_seq k j ∧ b_seq k j ≤ δ_hi j)
    (hb_lim : Tendsto b_seq atTop (𝓝 b_lim)) :
    TendstoUniformlyOn (fun k ↦ discreteRefractorProfileLtNegOne κ P (b_seq k))
      (discreteRefractorProfileLtNegOne κ P b_lim) atTop (closure Ω) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcoord : ∀ j : Fin m, Tendsto (fun k ↦ b_seq k j) atTop (𝓝 (b_lim j)) :=
    tendsto_pi_nhds.mp hb_lim
  have hlim_mem : ∀ j : Fin m, b_lim j ∈ Icc (δ_lo j) (δ_hi j) := fun j ↦
    isClosed_Icc.mem_of_tendsto (hcoord j) (Eventually.of_forall fun k ↦ hb_mem k j)
  have hev_j : ∀ j : Fin m, ∀ᶠ k in atTop, ∀ x ∈ closure Ω,
      |ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b_lim j) -
        ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b_seq k j)| < ε := by
    intro j
    let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ :=
      fun p ↦ κ ^ 2 * ⟪(p.1 : EuclideanSpace ℝ (Fin n)), P j⟫_ℝ - p.2
    let C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ :=
      fun p ↦ (κ ^ 2 - 1) * (κ ^ 2 * ‖P j‖ ^ 2 - p.2 ^ 2)
    let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ :=
      fun p ↦ ovalProfileLtNegOne κ (p.1 : EuclideanSpace ℝ (Fin n)) (P j) p.2
    have hA : Continuous A := (continuous_const.mul
      ((continuous_subtype_val.comp continuous_fst).inner continuous_const)).sub continuous_snd
    have hC : Continuous C := continuous_const.mul (continuous_const.sub (continuous_snd.pow 2))
    have hΦ_cont : Continuous Φ := by
      have hfun : Φ = fun p ↦ (A p - Real.sqrt (A p ^ 2 - C p)) / (κ ^ 2 - 1) := by
        ext p; simp only [Φ, A, C]; rw [ovalProfileLtNegOne_def]
      rw [hfun]
      exact (hA.sub ((hA.pow 2).sub hC).sqrt).div_const (κ ^ 2 - 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
      ((isClosed_closure.isCompact.prod isCompact_Icc).uniformContinuousOn_of_continuous
        hΦ_cont.continuousOn)) ε hε
    have hev_dist : ∀ᶠ k in atTop, dist (b_seq k j) (b_lim j) < δ :=
      (tendsto_iff_dist_tendsto_zero.mp (hcoord j)).eventually (gt_mem_nhds hδ_pos)
    refine hev_dist.mono fun k hk x hx ↦ ?_
    have hp_dist : dist (x, b_seq k j) (x, b_lim j) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hk
    rw [dist_comm] at hp_dist
    simpa only [Real.dist_eq, Φ] using
      hδ (x, b_lim j) ⟨hx, hlim_mem j⟩ (x, b_seq k j) ⟨hx, hb_mem k j⟩ hp_dist
  refine (Filter.eventually_all.mpr hev_j).mono fun k hk x hx ↦ ?_
  rw [Real.dist_eq, discreteRefractorProfileLtNegOne_def, discreteRefractorProfileLtNegOne_def]
  exact sup'_abs_sub_lt fun j ↦ hk j x hx

/-- Lemma 6.3: continuity of
$\mathbf{b} \mapsto G_{\mathcal{R}(\mathbf{b})}(\{P_j\})$ on the compact box
$\{\mathbf{b} : b_0 = b_1 \wedge \forall i,\, \delta_{\mathrm{lo}, i} \le b_i \le
\mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_i\}$. -/
theorem lem6_3_continuousOn_refractorMeasureVal_singleton_lt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ z₁ z₂ A_par A_perp b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {δ_lo : Fin m → ℝ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ i, P i ∈ closure D) (hP_inj : Function.Injective P)
    (hlo : ∀ i, κ * ‖P i‖ < δ_lo i)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (_hb₁_ub : b₁ ≤ ovalUpperCapBoundLtNegOne κ r₀ (P 0))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) (j : Fin m) :
    ContinuousOn
      (fun b : Fin m → ℝ ↦
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileLtNegOne κ P b) {P j})
      {b : Fin m → ℝ |
        b 0 = b₁ ∧ ∀ i, δ_lo i ≤ b i ∧ b i ≤ ovalUpperCapBoundLtNegOne κ r₀ (P i)} := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have h1mk : 0 < 1 - κ := by linarith
  let δ_hi : Fin m → ℝ := fun i ↦ ovalUpperCapBoundLtNegOne κ r₀ (P i)
  refine continuousOn_iff_continuous_domRestrict.mpr <| continuous_iff_seqContinuous.mpr ?_
  intro b_s b_l hlim_sub
  set b_seq : ℕ → Fin m → ℝ := fun k ↦ (b_s k).1
  set b_lim : Fin m → ℝ := b_l.1
  have hb_seq : ∀ k, b_seq k 0 = b₁ ∧ ∀ i, δ_lo i ≤ b_seq k i ∧ b_seq k i ≤ δ_hi i :=
    fun k ↦ (b_s k).2
  have hb_lim : b_lim 0 = b₁ ∧ ∀ i, δ_lo i ≤ b_lim i ∧ b_lim i ≤ δ_hi i := b_l.2
  have hlim : Tendsto b_seq atTop (𝓝 b_lim) := (continuous_subtype_val.tendsto b_l).comp hlim_sub
  set ρ := fun k ↦ discreteRefractorProfileLtNegOne κ P (b_seq k)
  set ρ₀ := discreteRefractorProfileLtNegOne κ P b_lim
  set C₁ := (b₁ - κ * ‖P 0‖) / (1 - κ)
  have hC₁_pos : 0 < C₁ := div_pos (by linarith) h1mk
  have hb_gt_k : ∀ k i, κ * ‖P i‖ < b_seq k i := fun k i ↦
    (hlo i).trans_le ((hb_seq k).2 i).1
  have hb_le_k : ∀ k i, b_seq k i ≤ ovalUpperCapBoundLtNegOne κ r₀ (P i) := fun k i ↦
    ((hb_seq k).2 i).2
  have hb_gt_0 : ∀ i, κ * ‖P i‖ < b_lim i := fun i ↦ (hlo i).trans_le (hb_lim.2 i).1
  have hb_le_0 : ∀ i, b_lim i ≤ ovalUpperCapBoundLtNegOne κ r₀ (P i) := fun i ↦
    (hb_lim.2 i).2
  have hρ_k : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k) := fun k ↦
    (discreteRefractorProfileLtNegOne_isNearFieldRefractor hadm hP_mem
      (hb_gt_k k) (hb_le_k k)).2.2
  have hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x := fun k x hx ↦ by
    have h1 := ((discreteRefractorProfileLtNegOne_isNearFieldRefractor hadm hP_mem
      (hb_gt_k k) (hb_le_k k)).2.1 x hx).1
    simpa [C₁, (hb_seq k).1] using h1
  have hpt : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)) := fun _ hx ↦
    (lem6_2_uniform_convergence_lt_neg_one hadm hP_mem hlo (fun _ ↦ le_rfl)
      (fun k i ↦ (hb_seq k).2 i) hlim).tendsto_at hx
  have hls := limsup_refractorMeasureValLtNegOne_le hadm hρ_k hC₁_pos hρ_lb hpt hz₁ hz₂ hA
    hf_int hf_nn isCompact_singleton (singleton_subset_iff.mpr (hP_mem j))
  obtain ⟨hG_open, -, hG_eq_0⟩ := (discreteRefractorLtNegOne_trace_single_point hadm hP_mem hP_inj
    hb_gt_0 hb_le_0 hz₁ hz₂ hA hf_int hf_nn).1 j
  have hG_eq_k : ∀ k,
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) (P '' {i | i ≠ j})ᶜ =
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j} := fun k ↦
    ((discreteRefractorLtNegOne_trace_single_point hadm hP_mem hP_inj
      (hb_gt_k k) (hb_le_k k) hz₁ hz₂ hA hf_int hf_nn).1 j).2.2
  have hli := refractorMeasureValLtNegOne_le_liminf hadm hρ_k hC₁_pos hρ_lb hpt hz₁ hz₂ hA
    hf_int hf_nn (isClosed_closure.sdiff hG_open)
  rw [hG_eq_0] at hli
  have hli' : refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ₀ {P j} ≤
      liminf (fun k ↦ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j}) atTop :=
    by simpa only [hG_eq_k] using hli
  let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hu_nn : ∀ k, 0 ≤ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j} :=
    fun k ↦ refractorMeasureValLtNegOne_nonneg hadm (hρ_k k) hz₁ hz₂ hA hf_nn {P j}
  have hu_ub : ∀ k,
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j} ≤
        ∫ x in closure Ω, f x ∂μ_sph := fun k ↦ by
    refine (refractorMeasureValLtNegOne_mono hadm (hρ_k k) hz₁ hz₂ hA hf_int hf_nn
      (measurableSet_singleton _) isClosed_closure.measurableSet
      (singleton_subset_iff.mpr (hP_mem j))).trans ?_
    rw [refractorMeasureValLtNegOne_def, traceMapLtNegOne_closure_eq (hρ_k k)]
    exact (integrableOn_mul_refractorTransmission_lt_neg_one hadm (hρ_k k) hz₁ hz₂ hA
      hf_int hf_nn).2
  exact tendsto_of_le_liminf_of_limsup_le hli' hls
    (isBoundedUnder_of ⟨∫ x in closure Ω, f x ∂μ_sph, hu_ub⟩) (isBoundedUnder_of ⟨0, hu_nn⟩)

/-! ### Section 6: Errata and counterexamples (`Theorem 6.1`, `Lemma 6.1`,
  `Lemma 6.2`) -/

/-- Erratum to `Theorem 6.1`: for $\kappa < -1$ and $0 < \|P_1\| \le M$,
$\|P_1\| < \kappa \|P_1\| + (-\kappa \sqrt{(\kappa - 1) / (\kappa + 1)} \, M)$, so the assumed
parameter interval $\{b_1 : \kappa \|P_1\| + \alpha \le b_1 < \|P_1\|\}$ is empty. -/
theorem erratum_thm6_1_alpha_gt_norm {n : ℕ} {κ M : ℝ} (hκ : κ < -1)
    (P₁ : EuclideanSpace ℝ (Fin n)) (hP₁ : 0 < ‖P₁‖) (hM : ‖P₁‖ ≤ M) :
    ‖P₁‖ < κ * ‖P₁‖ + (-κ * Real.sqrt ((κ - 1) / (κ + 1)) * M) ∧
      {b₁ : ℝ |
        κ * ‖P₁‖ + (-κ * Real.sqrt ((κ - 1) / (κ + 1)) * M) ≤ b₁ ∧ b₁ < ‖P₁‖} = ∅ := by
  have h1mk : 0 < 1 - κ := by linarith
  have hm1k : 0 < -κ - 1 := by linarith
  have hratio : (κ - 1) / (κ + 1) = (1 - κ) / (-κ - 1) := by
    field_simp [show κ + 1 ≠ 0 by linarith, hm1k.ne']; ring
  have hlt_sq : (1 - κ) ^ 2 < (-κ) ^ 2 * ((κ - 1) / (κ + 1)) := by
    rw [hratio, mul_div_assoc', lt_div_iff₀ hm1k]
    have hid : (-κ) ^ 2 * (1 - κ) - (1 - κ) ^ 2 * (-κ - 1) = 1 - κ := by ring
    linarith
  have hlt_sqrt : 1 - κ < -κ * Real.sqrt ((κ - 1) / (κ + 1)) := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt (hratio ▸ div_nonneg h1mk.le hm1k.le)]
    exact hlt_sq
  have hmul : (1 - κ) * ‖P₁‖ < (-κ * Real.sqrt ((κ - 1) / (κ + 1))) * M := by
    have h1 : (1 - κ) * ‖P₁‖ < (-κ * Real.sqrt ((κ - 1) / (κ + 1))) * ‖P₁‖ :=
      mul_lt_mul_of_pos_right hlt_sqrt hP₁
    have h2 : (-κ * Real.sqrt ((κ - 1) / (κ + 1))) * ‖P₁‖ ≤
        (-κ * Real.sqrt ((κ - 1) / (κ + 1))) * M :=
      mul_le_mul_of_nonneg_left hM (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    exact h1.trans_le h2
  refine ⟨by linarith, Set.eq_empty_iff_forall_notMem.mpr fun b₁ ⟨h1, h2⟩ ↦ by linarith⟩

/-- Concrete $\mathbb{R}^2$ witness showing that the `Lemma 6.1` parameter condition
$\kappa \|P\| < b \le (\tau + \kappa^{-1}) \|P\|$ under full standing domain admissibility does
not guarantee $h_\kappa(x, P, b) \le r_0$ or $\Gamma(P, b) \subseteq \mathcal{C}_{r_0}$; keeping
the oval inside $\mathcal{C}_{r_0}$ requires intersecting with
$b \le \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P$. -/
theorem counterexample_lem6_1_cap_exceeds_r0 :
    ∃ (κ τ r₀ b : ℝ) (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2))
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      κ < -1 ∧ AdmissibleDomainsLtNegOne κ τ r₀ Ω D ∧
      P ∈ closure D ∧ κ * ‖P‖ < b ∧ b ≤ (τ + κ⁻¹) * ‖P‖ ∧ b < ‖P‖ ∧
      x ∈ closure Ω ∧
      (∀ y ∈ closure Ω,
        ovalCapThreshold κ P b ≤ ⟪(y : EuclideanSpace ℝ (Fin 2)), ‖P‖⁻¹ • P⟫_ℝ) ∧
      ovalUpperCapBoundLtNegOne κ r₀ P < b ∧
      r₀ < ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin 2)) P b ∧
      ¬ (refractingOvalLtNegOne κ P b ⊆ truncatedCone Ω r₀) := by
  let κ : ℝ := -2; let τ : ℝ := 1; let r₀ : ℝ := 1 / 30; let b : ℝ := -1
  let P : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hP_norm : ‖P‖ = 1 := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_norm; norm_num at hP_norm
  let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {y | (99 / 100 : ℝ) < ⟪y.1, P⟫_ℝ}
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨P, by rw [mem_sphere_zero_iff_norm, hP_norm]⟩
  have hx_mem : x ∈ Ω := by
    simp only [Ω, mem_ofPred_eq, x]
    rw [real_inner_self_eq_norm_sq, hP_norm, one_pow]; norm_num
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hcl_sub : closure Ω ⊆ {y | (99 / 100 : ℝ) ≤ ⟪y.1, P⟫_ℝ} := closure_minimal
    (fun _ (hy : (99 / 100 : ℝ) < _) ↦ hy.le)
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
  have hfront_zero :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere (frontier Ω) = 0 := by
    refine measure_mono_null (fun y ⟨hy_cl, hy_nint⟩ ↦ ?_)
      (toSphere_hyperplane_eq_zero (by decide) hP_ne (99 / 100))
    rw [hΩ_open.interior_eq] at hy_nint
    exact le_antisymm (not_lt.mp hy_nint) (hcl_sub hy_cl)
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {P}
  have hD_cl : closure D = {P} := isClosed_singleton.closure_eq
  have hP_mem : P ∈ closure D := by rw [hD_cl]; exact Set.mem_singleton P
  have hsep : ∀ y ∈ closure Ω, ∀ Q ∈ closure D, τ + κ⁻¹ ≤ ⟪y.1, ‖Q‖⁻¹ • Q⟫_ℝ := fun y hy Q hQ ↦ by
    rw [hD_cl, Set.mem_singleton_iff] at hQ
    subst hQ
    rw [hP_norm, inv_one, one_smul]
    have hy_ge : (99 / 100 : ℝ) ≤ ⟪y.1, P⟫_ℝ := hcl_sub hy
    dsimp [τ, κ]
    linarith
  have hsInf_eq : sInf (norm '' closure D) = 1 := by
    rw [hD_cl, Set.image_singleton, hP_norm, csInf_singleton]
  have huniq : IsRayTargetUnique Ω D r₀ := by
    rw [isRayTargetUnique_def, hD_cl]
    intro _ _ _ _
    exact Set.subsingleton_singleton.anti Set.inter_subset_left
  have hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D := by
    rw [admissibleDomainsLtNegOne_def]
    refine ⟨by decide, by dsimp [κ]; norm_num, hΩ_open, ⟨x, hx_mem⟩, hfront_zero,
      ?_, ?_, ?_, by dsimp [τ]; norm_num, by dsimp [τ, κ]; norm_num, hsep,
      by dsimp [r₀]; norm_num, ?_, huniq⟩
    · rw [hD_cl]; exact isCompact_singleton
    · rw [hD_cl]; exact Set.singleton_nonempty P
    · rw [hD_cl, Set.mem_singleton_iff]; exact hP_ne.symm
    · rw [hsInf_eq, mul_one]
      have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hden_pos : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 := by positivity
      rw [lt_div_iff₀ hden_pos]
      dsimp [τ, κ, r₀]; nlinarith [Real.sqrt_nonneg 2]
  have hx_cl : x ∈ closure Ω := subset_closure hx_mem
  have hcap_val : ovalCapThreshold κ P b = 1 / 2 := by
    rw [ovalCapThreshold_def, hP_norm]
    have hrad : (κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b ^ 2) = 3 ^ 2 := by
      dsimp [κ, b]; norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    dsimp [κ, b]; norm_num
  have hcap_all : ∀ y ∈ closure Ω,
      ovalCapThreshold κ P b ≤ ⟪(y : EuclideanSpace ℝ (Fin 2)), ‖P‖⁻¹ • P⟫_ℝ := fun y hy ↦ by
    rw [hcap_val, hP_norm, inv_one, one_smul]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 99 / 100).trans (hcl_sub hy)
  have hub_lt : ovalUpperCapBoundLtNegOne κ r₀ P < b := by
    rw [ovalUpperCapBoundLtNegOne_def, hP_norm]
    have h1 : (1 : ℝ) < Real.sqrt (κ ^ 2 * 1 ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      dsimp [κ, r₀]
      norm_num
    dsimp [b]
    linarith
  have hxP : ⟪(x : EuclideanSpace ℝ (Fin 2)), P⟫_ℝ = 1 := by
    dsimp [x]
    rw [real_inner_self_eq_norm_sq, hP_norm, one_pow]
  have hprof_eq : ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin 2)) P b = 1 / 3 := by
    rw [ovalProfileLtNegOne_def, hxP, hP_norm]
    have hrad : (κ ^ 2 * 1 - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b ^ 2) = 4 ^ 2 := by
      dsimp [κ, b]; norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    dsimp [κ, b]; norm_num
  have hnot_sub : ¬ (refractingOvalLtNegOne κ P b ⊆ truncatedCone Ω r₀) := by
    intro hsub
    have hz_mem :
        ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin 2)) P b •
          (x : EuclideanSpace ℝ (Fin 2)) ∈ refractingOvalLtNegOne κ P b := by
      rw [mem_refractingOvalLtNegOne_iff]
      refine ⟨x, ?_, rfl⟩
      have hcap_x := hcap_all x hx_cl
      rw [hP_norm, inv_one, one_smul] at hcap_x
      rw [hP_norm, mul_one]
      exact hcap_x
    obtain ⟨y, _, t, ht_pos, ht_le, heq⟩ := mem_truncatedCone_iff.mp (hsub hz_mem)
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, hprof_eq, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y,
      mul_one, mul_one, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg ht_pos.le] at hnorm
    dsimp [r₀] at ht_le
    linarith
  refine ⟨κ, τ, r₀, b, Ω, D, P, x, by dsimp [κ]; norm_num, hadm, hP_mem,
    by rw [hP_norm]; dsimp [κ, b]; norm_num,
    by rw [hP_norm]; dsimp [τ, κ, b]; norm_num,
    by rw [hP_norm]; dsimp [b]; norm_num,
    hx_cl, hcap_all, hub_lt, by rw [hprof_eq]; dsimp [r₀]; norm_num, hnot_sub⟩

/-- Erratum to the proof of `Lemma 6.2`: in `arXiv:2603.10483v1`, multiplying $\rho_k(x)$ by
$\sqrt{\kappa^2 + 1} / (\kappa^2 - 1)$ is asserted to satisfy
$\frac{\sqrt{\kappa^2 + 1}}{\kappa^2 - 1} \rho_k(x) \ge \rho_k(x)$, which fails for every
$\kappa < -\sqrt{3}$ (for example, at $\kappa = -2$ the factor is $\sqrt{5} / 3 < 1$). -/
theorem erratum_lem6_2_factor_lt_one {κ : ℝ} (hκ : κ < -Real.sqrt 3) :
    Real.sqrt (κ ^ 2 + 1) / (κ ^ 2 - 1) < 1 ∧
      ∀ {ρ : ℝ}, 0 < ρ → Real.sqrt (κ ^ 2 + 1) / (κ ^ 2 - 1) * ρ < ρ := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hneg_lt : Real.sqrt 3 < -κ := by linarith
  have hk2_gt : 3 < κ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hneg_lt hsqrt3_pos.le (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by norm_num), neg_sq] at hsq
    exact hsq
  have hk2_sub_pos : 0 < κ ^ 2 - 1 := by linarith
  have hsqrt_lt : Real.sqrt (κ ^ 2 + 1) < κ ^ 2 - 1 := by
    refine (Real.sqrt_lt' hk2_sub_pos).mpr ?_
    have hid : (κ ^ 2 - 1) ^ 2 - (κ ^ 2 + 1) = κ ^ 2 * (κ ^ 2 - 3) := by ring
    have hprod : 0 < κ ^ 2 * (κ ^ 2 - 3) := mul_pos (by linarith) (sub_pos.mpr hk2_gt)
    linarith
  have hfac_lt : Real.sqrt (κ ^ 2 + 1) / (κ ^ 2 - 1) < 1 :=
    (div_lt_one hk2_sub_pos).mpr hsqrt_lt
  exact ⟨hfac_lt, fun {ρ} hρ ↦ mul_lt_of_lt_one_left hρ hfac_lt⟩

/-- Erratum to `Lemma 6.3`: on the unbounded region $R_\delta = \{b : b \ge \delta\}$,
parameter values $b > -\kappa \|P_j\|$ are allowed, for which `ovalUpperCapBoundLtNegOne < b` and
the refracting-oval threshold radicand $(\kappa^2 - 1)(\kappa^2 \|P_j\|^2 - b^2)$ is strictly
negative, so $\Gamma(P_j, b)$ fails to define an admissible refracting oval inside
$\mathcal{C}_{r_0}$. -/
theorem erratum_lem6_3_unbounded_radicand {n : ℕ} {κ δ b : ℝ} (hκ : κ < -1)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ≠ 0) (hb_ge : δ ≤ b) (hb_gt : -κ * ‖P‖ < b) :
    δ ≤ b ∧ (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) < 0 ∧ ¬ b < ‖P‖ := by
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hnk_pos : 0 < -κ * ‖P‖ := mul_pos (by linarith) hP_pos
  have hsq : (-κ * ‖P‖) ^ 2 < b ^ 2 := by nlinarith
  have hsub : κ ^ 2 * ‖P‖ ^ 2 - b ^ 2 < 0 := by
    linarith [show (-κ * ‖P‖) ^ 2 = κ ^ 2 * ‖P‖ ^ 2 by ring]
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  refine ⟨hb_ge, mul_neg_of_pos_of_neg hk2 hsub, ?_⟩
  nlinarith

end

end Papers.arxiv_2603_10483
