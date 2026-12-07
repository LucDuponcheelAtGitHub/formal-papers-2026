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

public import Papers.arxiv_2603_10483.FresnelDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# Refracting Ovals, Lipschitz Regularity, and Normal Bridges for $\kappa < -1$

This module formalizes Section 3.1 (*Case $\kappa < -1$*) together with the supporting-oval
differentiability, canonical unit normal, Snell refraction, and regular-point single-valuedness
bridges for Feida Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of Energy in
Negative Refractive Index Material*, `arXiv:2603.10483v1`.

## Main declarations

* `Papers.«arxiv-2603.10483».sInf_norm_closure_pos_of_admissibleLtNegOne`,
  `Papers.«arxiv-2603.10483».exists_ray_inner_margin_of_admissibleLtNegOne`: norm bounds on
  $\overline{D}$ and uniform cone-ray margin $\kappa^{-1} + \varepsilon \le \langle x, m \rangle$.
* `Papers.«arxiv-2603.10483».ovalProfileLtNegOne_pos`,
  `Papers.«arxiv-2603.10483».ovalProfileLtNegOne_cartesian`,
  `Papers.«arxiv-2603.10483».ovalProfileLtNegOne_ge_min`,
  `Papers.«arxiv-2603.10483».ovalProfileLtNegOne_axis`,
  `Papers.«arxiv-2603.10483».ovalProfileLtNegOne_le_max`,
  `Papers.«arxiv-2603.10483».ovalProfileLtNegOne_eq_max_of_inner_eq`,
  `Papers.«arxiv-2603.10483».norm_sub_ovalProfileLtNegOne_bounds`,
  `Papers.«arxiv-2603.10483».ovalCapThreshold_sub_inv_kappa_bounds`,
  `Papers.«arxiv-2603.10483».counterexample_lem3_1_c`,
  `Papers.«arxiv-2603.10483».counterexample_lem3_1_d`: Cartesian equation, sharp estimates, and
  two-dimensional counterexamples for $\Gamma(P, b)$.
* `Papers.«arxiv-2603.10483».exists_lipschitzOnWith_of_admissibleLtNegOne`,
  `Papers.«arxiv-2603.10483».measure_refractorSingularSet_eq_zero_of_lt_neg_one`,
  `Papers.«arxiv-2603.10483».iUnion_refractorMapLtNegOne_subset`,
  `Papers.«arxiv-2603.10483».iUnion_refractorMapLtNegOne_eq_closure`,
  `Papers.«arxiv-2603.10483».traceMapLtNegOne_closure_eq`: uniform Lipschitz continuity, nullity
  of `refractorSingularSet`, and refractor/trace image identities.
* `Papers.«arxiv-2603.10483».differentiableAt_ovalProfileLtNegOne`,
  `Papers.«arxiv-2603.10483».isSnellRefraction_ovalProfileLtNegOne`,
  `Papers.«arxiv-2603.10483».inner_ovalNormal_tangent_eq_zero_lt_neg_one`,
  `Papers.«arxiv-2603.10483».differentiableAt_supporting_ovalProfileLtNegOne`,
  `Papers.«arxiv-2603.10483».isSnellRefraction_of_isSupportingOvalLtNegOne`,
  `Papers.«arxiv-2603.10483».refractorUnitNormal_eq_of_isSupportingOvalLtNegOne`,
  `Papers.«arxiv-2603.10483».refractedRayDir_eq_of_isSupportingOvalLtNegOne`,
  `Papers.«arxiv-2603.10483».subsingleton_refractorMapLtNegOne_of_notMem_singularSet`: ambient
  differentiability, Snell law, canonical unit normal, and single-valuedness on regular points.

## Source correspondence

* `Section 1` (`(A0-1)`, `(A0-2)`), `Remark 2.1`:
  `sInf_norm_closure_pos_of_admissibleLtNegOne`, `exists_ray_inner_margin_of_admissibleLtNegOne`.
* `Section 3.1`, `(3.1)`, `Definition 3.1`, `Lemma 3.1`:
  `ovalCapThreshold_inner_sub_pos`, `ovalProfileLtNegOne_radicand_nonneg`,
  `ovalProfileLtNegOne_radicand_pos`, `ovalProfileLtNegOne_pos`, `ovalProfileLtNegOne_cartesian`,
  `ovalProfileLtNegOne_ge_min`, `ovalProfileLtNegOne_axis`, `ovalProfileLtNegOne_le_max`,
  `ovalProfileLtNegOne_eq_max_of_inner_eq`, `norm_sub_ovalProfileLtNegOne_bounds`,
  `ovalCapThreshold_sub_inv_kappa_bounds`.
* `Lemma 3.2`, `Remark 4.3`, `Definition 3.2`, `Remark 3.1`:
  `exists_lipschitzOnWith_of_admissibleLtNegOne`,
  `measure_refractorSingularSet_eq_zero_of_lt_neg_one`,
  `iUnion_refractorMapLtNegOne_subset`, `iUnion_refractorMapLtNegOne_eq_closure`,
  `traceMapLtNegOne_closure_eq`.
* `Lemma 3.5`, `Lemma 3.7`, `Proposition 4.2`:
  `differentiableAt_ovalProfileLtNegOne`, `isSnellRefraction_ovalProfileLtNegOne`,
  `inner_ovalNormal_tangent_eq_zero_lt_neg_one`,
  `refractorUnitNormal_eq_of_isSupportingOvalLtNegOne`,
  `refractedRayDir_eq_of_isSupportingOvalLtNegOne`,
  `subsingleton_refractorMapLtNegOne_of_notMem_singularSet`.

## Formalization notes

* In `arXiv:2603.10483v1`, `Lemma 3.1(c)`, $|P - h(x, P, b)x| \le (b - |P|) / \kappa$ fails
  near the cap boundary (`counterexample_lem3_1_c`); the sharp upper bound is $(b - |P|) /
  (\kappa + 1)$ (`norm_sub_ovalProfileLtNegOne_bounds`).
* In `arXiv:2603.10483v1`, `Lemma 3.1(d)`, the lower bound $\sqrt{b - \kappa |P|} /
  (-\kappa |P| \sqrt{1 - \kappa})$ has an extra $\sqrt{|P|}$ factor in the denominator and fails
  for small $|P|$ (`counterexample_lem3_1_d`); `ovalCapThreshold_sub_inv_kappa_bounds` proves the
  homogeneous lower bound $(b - \kappa |P|) / (\kappa^2 |P|) \le I_\kappa(P, b) - \kappa^{-1}$.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Domain and angle margin consequences of `AdmissibleDomainsLtNegOne` -/

private lemma inner_inv_norm_smul_mul {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ⟪x, ‖u‖⁻¹ • u⟫_ℝ * ‖u‖ = ⟪x, u⟫_ℝ := by
  rw [real_inner_smul_right, inv_mul_eq_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

private lemma norm_sub_smul_unit_sq {n : ℕ} {x P : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (t : ℝ) :
    ‖P - t • x‖ ^ 2 = ‖P‖ ^ 2 - 2 * t * ⟪x, P⟫_ℝ + t ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm P x]
  ring

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdecomp : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
    rw [smul_sub, sub_smul]; abel
  have hrad : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ ≤ ‖v‖⁻¹ * ‖u - v‖ := by
    have hmul : (‖u‖⁻¹ - ‖v‖⁻¹) * ‖u‖ = ‖v‖⁻¹ * (‖v‖ - ‖u‖) := by
      rw [sub_mul, mul_sub, inv_mul_cancel₀ hu_pos.ne', inv_mul_cancel₀ hv_pos.ne']
    calc
      |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖u‖| := by rw [abs_mul, abs_of_pos hu_pos]
      _ = ‖v‖⁻¹ * |‖u‖ - ‖v‖| := by
        rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), abs_sub_comm]
      _ ≤ ‖v‖⁻¹ * ‖u - v‖ :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (inv_nonneg.mpr hv_pos.le)
  calc
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ :=
        hdecomp ▸ norm_add_le _ _
    _ = ‖v‖⁻¹ * ‖u - v‖ + |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos)]
    _ ≤ ‖v‖⁻¹ * ‖u - v‖ + ‖v‖⁻¹ * ‖u - v‖ := by gcongr
    _ = 2 * ‖u - v‖ / ‖v‖ := by ring

private lemma admissibleLtNegOne_factor_bounds {κ τ : ℝ} (hκ : κ < -1)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 - κ⁻¹) :
    τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) < τ / 4 ∧
      τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) < 1 := by
  have hκ_neg : κ < 0 := by linarith
  have h1mk : 0 < 1 - κ := by linarith
  have h_tau_k : τ * (-κ) < 1 - κ := by
    have h1 : 1 - κ⁻¹ = (1 - κ) / (-κ) := by field_simp [hκ_neg.ne]; ring
    exact (lt_div_iff₀ (by linarith)).mp (h1 ▸ hτ_lt)
  have hsq : τ * κ ^ 2 < (1 - κ) ^ 2 := by nlinarith
  have hsqrt2 : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h_four : 4 < (1 + Real.sqrt 2) ^ 2 := by nlinarith
  have hden : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 := by positivity
  constructor
  · rw [div_lt_div_iff₀ hden (by norm_num)]
    have hmul : 4 * (τ * κ ^ 2) < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 :=
      mul_lt_mul'' h_four hsq (by positivity) (by positivity)
    nlinarith
  · rw [div_lt_one hden]
    have htk2 : τ ^ 2 * κ ^ 2 < (1 - κ) ^ 2 := by
      have hpos : 0 < τ * (-κ) := mul_pos hτ_pos (by linarith)
      nlinarith
    nlinarith [sq_pos_of_pos h1mk]

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`, $\inf_{P \in \overline{D}} \|P\| > r_0 > 0$, and
every $P \in \overline{D}$ satisfies $P \ne 0$ and
$\inf_{Q \in \overline{D}} \|Q\| \le \|P\| \le \sup_{Q \in \overline{D}} \|Q\|$. -/
theorem sInf_norm_closure_pos_of_admissibleLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) :
    0 < sInf (norm '' closure D) ∧
      r₀ < sInf (norm '' closure D) ∧
      ∀ P ∈ closure D,
        sInf (norm '' closure D) ≤ ‖P‖ ∧ ‖P‖ ≤ sSup (norm '' closure D) ∧ P ≠ 0 ∧ r₀ < ‖P‖ := by
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, hD_comp, hD_ne, hD_zero, hτ_pos, hτ_lt, -, -, hr₀_lt, -⟩
  have himg_comp : IsCompact (norm '' closure D) := hD_comp.image continuous_norm
  obtain ⟨P₀, hP₀_mem, hP₀_eq⟩ := himg_comp.sInf_mem (hD_ne.image norm)
  have hm₀_pos : 0 < sInf (norm '' closure D) :=
    hP₀_eq ▸ norm_pos_iff.mpr fun h0 ↦ hD_zero (h0 ▸ hP₀_mem)
  have hr₀_lt_inf : r₀ < sInf (norm '' closure D) :=
    hr₀_lt.trans (mul_lt_of_lt_one_left hm₀_pos
      (admissibleLtNegOne_factor_bounds hκ hτ_pos hτ_lt).2)
  refine ⟨hm₀_pos, hr₀_lt_inf, fun P hP ↦ ?_⟩
  have hle_inf : sInf (norm '' closure D) ≤ ‖P‖ := csInf_le himg_comp.bddBelow ⟨P, hP, rfl⟩
  exact ⟨hle_inf, le_csSup himg_comp.bddAbove ⟨P, hP, rfl⟩,
    fun h0 ↦ hD_zero (h0 ▸ hP), hr₀_lt_inf.trans_le hle_inf⟩

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`, there exists $\varepsilon > 0$ with
$\kappa^{-1} + \varepsilon \le 1$ such that for all $x \in \overline{\Omega}$, $P \in \overline{D}$,
and $0 < r \le r_0$, $P - r x \ne 0$ and
$\kappa^{-1} + \varepsilon \le \langle x, \|P - r x\|^{-1} (P - r x) \rangle$. -/
theorem exists_ray_inner_margin_of_admissibleLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) :
    ∃ ε > 0, κ⁻¹ + ε ≤ 1 ∧
      ∀ x ∈ closure Ω, ∀ P ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        P - r • (x : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
          κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
            ‖P - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              (P - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
  obtain ⟨hm₀_pos, -, hP_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, -, -, -, hτ_pos, hτ_lt, hsep, -, hr₀_lt, -⟩
  have hfac_lt_tau4 := (admissibleLtNegOne_factor_bounds hκ hτ_pos hτ_lt).1
  refine ⟨τ / 2, half_pos hτ_pos, by linarith, fun x hx P hP r hr_pos hr_le ↦ ?_⟩
  obtain ⟨hm₀_le, -, hP_ne, hr₀_lt_P⟩ := hP_bounds P hP
  let xv : EuclideanSpace ℝ (Fin n) := x
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hx_norm : ‖xv‖ = 1 := norm_eq_of_mem_sphere x
  have hrx_norm : ‖r • xv‖ = r := by
    rw [norm_smul, hx_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hu_ne : P - r • xv ≠ 0 := fun h0 ↦ by
    have heq := congrArg norm (sub_eq_zero.mp h0)
    linarith [hrx_norm]
  refine ⟨hu_ne, ?_⟩
  let u := P - r • xv
  have hunit_diff := norm_unit_sub_unit_le hu_ne hP_ne
  have hdiff_norm : ‖u - P‖ = r := by
    rw [show u - P = -(r • xv) from sub_sub_cancel_left P _, norm_neg, hrx_norm]
  rw [hdiff_norm] at hunit_diff
  have hcs : |⟪xv, ‖u‖⁻¹ • u⟫_ℝ - ⟪xv, ‖P‖⁻¹ • P⟫_ℝ| ≤ 2 * r / ‖P‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm xv _).trans (by rw [hx_norm, one_mul]; exact hunit_diff)
  have hr_lt : r < (τ / 4) * ‖P‖ := calc
    r ≤ r₀ := hr_le
    _ < τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) * sInf (norm '' closure D) := hr₀_lt
    _ < (τ / 4) * sInf (norm '' closure D) := mul_lt_mul_of_pos_right hfac_lt_tau4 hm₀_pos
    _ ≤ (τ / 4) * ‖P‖ := by gcongr
  have hr_div : 2 * r / ‖P‖ < τ / 2 := (div_lt_iff₀ hP_pos).mpr (by linarith)
  linarith [(abs_sub_le_iff.mp hcs).2, hsep x hx P hP]

/-! ### Section 2: Cartesian oval equation and profile bounds (`Lemma 3.1`) -/

private lemma oval_const_pos {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    0 < κ ^ 2 ∧ 0 < κ ^ 2 - 1 ∧ 0 < κ ^ 2 * ‖P‖ ^ 2 - b ^ 2 ∧
      0 < (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) := by
  have hk0 : 0 < κ ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hkb : 0 < κ ^ 2 * ‖P‖ ^ 2 - b ^ 2 := by
    have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
    have hlt := sq_lt_sq' (by linarith : -(-κ * ‖P‖) < b) (by nlinarith : b < -κ * ‖P‖)
    linarith [show (-κ * ‖P‖) ^ 2 = κ ^ 2 * ‖P‖ ^ 2 by ring]
  exact ⟨hk0, hk2, hkb, mul_pos hk2 hkb⟩

private lemma ovalCapThreshold_mul_norm {n : ℕ} (κ : ℝ)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) (b : ℝ) :
    ovalCapThreshold κ P b * ‖P‖ =
      (b + Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) / κ ^ 2 := by
  rw [ovalCapThreshold_def, div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hP)]

/-- On the refracting oval cap $\langle x, P \rangle \ge I_\kappa(P, b) \|P\|$ with $\kappa < -1$,
$P \ne 0$, and $\kappa \|P\| < b < \|P\|$, we have $\kappa^2 \langle x, P \rangle - b > 0$ and
$\langle x, P \rangle > b$. -/
theorem ovalCapThreshold_inner_sub_pos {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) ≤ κ ^ 2 * ⟪x, P⟫_ℝ - b ∧
      0 < κ ^ 2 * ⟪x, P⟫_ℝ - b ∧ b < ⟪x, P⟫_ℝ := by
  obtain ⟨hk_sq_pos, hk2, -, hC_pos⟩ := oval_const_pos hκ hP hb₁ hb₂
  rw [ovalCapThreshold_mul_norm κ hP b, div_le_iff₀ hk_sq_pos] at hcap
  have hle : Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) ≤ κ ^ 2 * ⟪x, P⟫_ℝ - b := by
    linarith
  have hgt_b : (κ ^ 2 - 1) * b < Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) := by
    rcases le_or_gt b 0 with hb0 | hb0
    · exact (mul_nonpos_of_nonneg_of_nonpos hk2.le hb0).trans_lt (Real.sqrt_pos.mpr hC_pos)
    · refine (Real.lt_sqrt (by positivity)).mpr ?_
      have hPb : 0 < ‖P‖ ^ 2 - b ^ 2 := by nlinarith [norm_pos_iff.mpr hP]
      have hid : (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) - ((κ ^ 2 - 1) * b) ^ 2 =
          (κ ^ 2 - 1) * κ ^ 2 * (‖P‖ ^ 2 - b ^ 2) := by ring
      linarith [mul_pos (mul_pos hk2 hk_sq_pos) hPb]
  exact ⟨hle, (Real.sqrt_pos.mpr hC_pos).trans_le hle, by nlinarith⟩

/-- On the oval cap $\langle x, P \rangle \ge I_\kappa(P, b) \|P\|$, the radicand in
`ovalProfileLtNegOne κ x P b` is nonnegative. -/
theorem ovalProfileLtNegOne_radicand_nonneg {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    0 ≤ (κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) := by
  obtain ⟨-, -, -, hC_pos⟩ := oval_const_pos hκ hP hb₁ hb₂
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (ovalCapThreshold_inner_sub_pos hκ hP hb₁ hb₂ hcap).1 2
  rw [Real.sq_sqrt hC_pos.le] at hsq
  linarith

/-- Strictly inside the oval cap ($\langle x, P \rangle > I_\kappa(P, b) \|P\|$), the radicand in
`ovalProfileLtNegOne κ x P b` is strictly positive. -/
theorem ovalProfileLtNegOne_radicand_pos {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ < ⟪x, P⟫_ℝ) :
    0 < (κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) := by
  obtain ⟨hk_sq_pos, -, -, hC_pos⟩ := oval_const_pos hκ hP hb₁ hb₂
  rw [ovalCapThreshold_mul_norm κ hP b, div_lt_iff₀ hk_sq_pos] at hcap
  have hlt : Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) < κ ^ 2 * ⟪x, P⟫_ℝ - b := by
    linarith
  have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hC_pos.le] at hsq
  linarith

/-- On the oval cap $\langle x, P \rangle \ge I_\kappa(P, b) \|P\|$, `ovalProfileLtNegOne κ x P b`
is strictly positive. -/
theorem ovalProfileLtNegOne_pos {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    0 < ovalProfileLtNegOne κ x P b := by
  obtain ⟨-, hk2, -, hC_pos⟩ := oval_const_pos hκ hP hb₁ hb₂
  obtain ⟨-, hA_pos, -⟩ := ovalCapThreshold_inner_sub_pos hκ hP hb₁ hb₂ hcap
  rw [ovalProfileLtNegOne_def]
  exact div_pos (sub_pos.mpr ((Real.sqrt_lt' hA_pos).mpr (by linarith))) hk2

/-- For $x \in S^{n-1}$ in the oval cap $\langle x, P \rangle \ge I_\kappa(P, b) \|P\|$ with
$\kappa < -1$, $P \ne 0$, and $\kappa \|P\| < b < \|P\|$, $h = h_\kappa(x, P, b)$ satisfies the
Cartesian oval equation $h + \kappa \|P - h x\| = b$ and $P - h x \ne 0$. -/
theorem ovalProfileLtNegOne_cartesian {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    ovalProfileLtNegOne κ x P b + κ * ‖P - ovalProfileLtNegOne κ x P b • x‖ = b ∧
      P - ovalProfileLtNegOne κ x P b • x ≠ 0 := by
  obtain ⟨hk_sq_pos, hk2, -, -⟩ := oval_const_pos hκ hP hb₁ hb₂
  obtain ⟨-, -, hb_lt_xp⟩ := ovalCapThreshold_inner_sub_pos hκ hP hb₁ hb₂ hcap
  have hrad := ovalProfileLtNegOne_radicand_nonneg hκ hP hb₁ hb₂ hcap
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  set h := ovalProfileLtNegOne κ x P b
  set A := κ ^ 2 * ⟪x, P⟫_ℝ - b
  set Δ := A ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)
  have hh_def : (κ ^ 2 - 1) * h = A - Real.sqrt Δ := by
    rw [show h = ovalProfileLtNegOne κ x P b from rfl, ovalProfileLtNegOne_def]
    exact mul_div_cancel₀ _ hk2.ne'
  have hquad_sq : (b - h) ^ 2 = (κ * ‖P - h • x‖) ^ 2 := by
    have hsq : (A - (κ ^ 2 - 1) * h) ^ 2 = Δ := by
      rw [show A - (κ ^ 2 - 1) * h = Real.sqrt Δ by linarith, Real.sq_sqrt hrad]
    have hpoly : (κ ^ 2 - 1) * (κ ^ 2 * ‖P - h • x‖ ^ 2 - (b - h) ^ 2) =
        (A - (κ ^ 2 - 1) * h) ^ 2 - Δ := by rw [norm_sub_smul_unit_sq hx_norm h]; ring
    rw [hsq, sub_self] at hpoly
    nlinarith [(mul_eq_zero.mp hpoly).resolve_left hk2.ne']
  have hb_le_h : b ≤ h := by
    have hAb_pos : 0 < κ ^ 2 * (⟪x, P⟫_ℝ - b) := mul_pos hk_sq_pos (by linarith)
    have hΔ_le : Δ ≤ (κ ^ 2 * (⟪x, P⟫_ℝ - b)) ^ 2 := by
      have hid : (κ ^ 2 * (⟪x, P⟫_ℝ - b)) ^ 2 - Δ = (κ ^ 2 - 1) * κ ^ 2 * ‖P - b • x‖ ^ 2 := by
        rw [norm_sub_smul_unit_sq hx_norm b]; ring
      linarith [mul_nonneg (mul_nonneg hk2.le hk_sq_pos.le) (sq_nonneg ‖P - b • x‖)]
    have hsqrt_le := (Real.sqrt_le_left hAb_pos.le).mpr hΔ_le
    exact le_of_mul_le_mul_left (a := κ ^ 2 - 1) (by linarith) hk2
  have hcart : h + κ * ‖P - h • x‖ = b := by
    have heq_abs : |b - h| = |κ * ‖P - h • x‖| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hquad_sq]
    rw [abs_of_nonpos (by linarith),
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))] at heq_abs
    linarith
  refine ⟨hcart, fun hzero ↦ ?_⟩
  have h_eq_b : h = b := by simpa [hzero] using hcart
  have hP_norm : ‖P‖ = |b| := by
    rw [sub_eq_zero.mp hzero, h_eq_b, norm_smul, hx_norm, mul_one, Real.norm_eq_abs]
  have hpos_b : 0 < b := h_eq_b ▸ ovalProfileLtNegOne_pos hκ hP hb₁ hb₂ hcap
  rw [abs_of_pos hpos_b] at hP_norm
  linarith

/-- Lower bound on `ovalProfileLtNegOne` across the oval cap: for $\kappa < -1$, $P \ne 0$,
$\kappa \|P\| < b < \|P\|$, and $x \in S^{n-1}$ with $\langle x, P \rangle \ge I_\kappa(P, b)
\|P\|$, $h_\kappa(x, P, b) \ge (\kappa \|P\| - b) / (\kappa - 1)$. -/
theorem ovalProfileLtNegOne_ge_min {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    (κ * ‖P‖ - b) / (κ - 1) ≤ ovalProfileLtNegOne κ x P b := by
  have hcart := (ovalProfileLtNegOne_cartesian hκ hx hP hb₁ hb₂ hcap).1
  have hpos := ovalProfileLtNegOne_pos hκ hP hb₁ hb₂ hcap
  set h := ovalProfileLtNegOne κ x P b
  have htri : ‖P‖ - h ≤ ‖P - h • x‖ := by
    simpa [norm_smul, mem_sphere_zero_iff_norm.mp hx, abs_of_pos hpos] using
      norm_sub_norm_le P (h • x)
  have hkmul : κ * ‖P - h • x‖ ≤ κ * (‖P‖ - h) := mul_le_mul_of_nonpos_left htri (by linarith)
  have h1mk : 0 < 1 - κ := by linarith
  have heq : (κ * ‖P‖ - b) / (κ - 1) = (b - κ * ‖P‖) / (1 - κ) := by
    field_simp [show κ - 1 ≠ 0 by linarith, h1mk.ne']; ring
  rw [heq, div_le_iff₀ h1mk]
  linarith

/-- Attainment of the minimum oval radius at $x = \|P\|^{-1} P \in S^{n-1}$: the axis direction
lies strictly inside the oval cap and satisfies
$h_\kappa(\|P\|^{-1} P, P, b) = (\kappa \|P\| - b) / (\kappa - 1)$. -/
theorem ovalProfileLtNegOne_axis {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    ‖P‖⁻¹ • P ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      ovalCapThreshold κ P b * ‖P‖ < ⟪‖P‖⁻¹ • P, P⟫_ℝ ∧
      ovalProfileLtNegOne κ (‖P‖⁻¹ • P) P b = (κ * ‖P‖ - b) / (κ - 1) := by
  obtain ⟨hk_sq_pos, hk2, -, -⟩ := oval_const_pos hκ hP hb₁ hb₂
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hmem : ‖P‖⁻¹ • P ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hP_pos), inv_mul_cancel₀ hP_pos.ne']
  have hinner : ⟪‖P‖⁻¹ • P, P⟫_ℝ = ‖P‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hP_pos.ne']
  have hrad_id : (κ ^ 2 * ‖P‖ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) =
      (-κ * (‖P‖ - b)) ^ 2 := by ring
  have hsub_pos : 0 < -κ * (‖P‖ - b) := mul_pos (by linarith) (by linarith)
  have hA_pos : 0 < κ ^ 2 * ‖P‖ - b := by nlinarith
  have hcap : ovalCapThreshold κ P b * ‖P‖ < ⟪‖P‖⁻¹ • P, P⟫_ℝ := by
    rw [hinner, ovalCapThreshold_mul_norm κ hP b, div_lt_iff₀ hk_sq_pos]
    have hsqrt_lt : Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) < κ ^ 2 * ‖P‖ - b :=
      (Real.sqrt_lt' hA_pos).mpr (by linarith [sq_pos_of_pos hsub_pos])
    linarith
  refine ⟨hmem, hcap, ?_⟩
  rw [ovalProfileLtNegOne_def, hinner, hrad_id, Real.sqrt_sq hsub_pos.le]
  field_simp [hk2.ne', show κ - 1 ≠ 0 by linarith]
  ring

/-- Upper bound on `ovalProfileLtNegOne` and square-root estimate: for $\kappa < -1$, $P \ne 0$,
$\kappa \|P\| < b < \|P\|$, and any $x \in \mathbb{R}^n$,
$h_\kappa(x, P, b) \le \sqrt{\kappa^2 \|P\|^2 - b^2} / \sqrt{\kappa^2 - 1} \le
\sqrt{2 \|P\|} \sqrt{(\kappa \|P\| - b) / (1 + \kappa)}$. -/
theorem ovalProfileLtNegOne_le_max {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    (x : EuclideanSpace ℝ (Fin n)) {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    ovalProfileLtNegOne κ x P b ≤
        Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) ∧
      Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) ≤
        Real.sqrt (2 * ‖P‖) * Real.sqrt ((κ * ‖P‖ - b) / (1 + κ)) := by
  obtain ⟨-, hk2, hkb, hC_pos⟩ := oval_const_pos hκ hP hb₁ hb₂
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  set A := κ ^ 2 * ⟪x, P⟫_ℝ - b
  set C := (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)
  have hmax_eq : Real.sqrt C / (κ ^ 2 - 1) =
      Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) := by
    rw [Real.sqrt_mul hk2.le, div_eq_div_iff hk2.ne' (Real.sqrt_pos.mpr hk2).ne']
    calc
      Real.sqrt (κ ^ 2 - 1) * Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) * Real.sqrt (κ ^ 2 - 1)
        = Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) *
            (Real.sqrt (κ ^ 2 - 1) * Real.sqrt (κ ^ 2 - 1)) := by ring
      _ = Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) * (κ ^ 2 - 1) := by
            rw [Real.mul_self_sqrt hk2.le]
  constructor
  · rw [← hmax_eq, ovalProfileLtNegOne_def, div_le_div_iff_of_pos_right hk2]
    rcases le_or_gt A (Real.sqrt C) with hle | hgt
    · linarith [Real.sqrt_nonneg (A ^ 2 - C)]
    · have hsub_pos : 0 < A - Real.sqrt C := sub_pos.mpr hgt
      have hsq_le : (A - Real.sqrt C) ^ 2 ≤ A ^ 2 - C := by
        nlinarith [Real.mul_self_sqrt hC_pos.le, mul_pos (Real.sqrt_pos.mpr hC_pos) hsub_pos]
      have hle_sqrt : A - Real.sqrt C ≤ Real.sqrt (A ^ 2 - C) := by
        rw [← Real.sqrt_sq hsub_pos.le]; exact Real.sqrt_le_sqrt hsq_le
      linarith
  · rw [← Real.sqrt_div hkb.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hm1k : 0 < -1 - κ := by linarith
    have hrew : (κ * ‖P‖ - b) / (1 + κ) = (b - κ * ‖P‖) / (-1 - κ) := by
      field_simp [show 1 + κ ≠ 0 by linarith, hm1k.ne']; ring
    rw [hrew, div_le_iff₀ hk2]
    have hdiv_eq : 2 * ‖P‖ * ((b - κ * ‖P‖) / (-1 - κ)) * (κ ^ 2 - 1) =
        2 * ‖P‖ * (1 - κ) * (b - κ * ‖P‖) := by
      rw [show κ ^ 2 - 1 = (-1 - κ) * (1 - κ) by ring]; field_simp [hm1k.ne']
    rw [hdiv_eq, show κ ^ 2 * ‖P‖ ^ 2 - b ^ 2 = (-κ * ‖P‖ - b) * (b - κ * ‖P‖) by ring]
    have hbk_nonneg : 0 ≤ b - κ * ‖P‖ := by linarith
    gcongr
    nlinarith

/-- At the boundary of the oval cap ($\langle x, P \rangle = I_\kappa(P, b) \|P\|$),
`ovalProfileLtNegOne κ x P b` equals $\sqrt{\kappa^2 \|P\|^2 - b^2} / \sqrt{\kappa^2 - 1}$. -/
theorem ovalProfileLtNegOne_eq_max_of_inner_eq {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (heq : ⟪x, P⟫_ℝ = ovalCapThreshold κ P b * ‖P‖) :
    ovalProfileLtNegOne κ x P b =
      Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) := by
  obtain ⟨hk_sq_pos, hk2, -, hC_pos⟩ := oval_const_pos hκ hP hb₁ hb₂
  set C := (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)
  have hA : κ ^ 2 * ⟪x, P⟫_ℝ - b = Real.sqrt C := by
    rw [heq, ovalCapThreshold_mul_norm κ hP b, mul_div_cancel₀ _ hk_sq_pos.ne']; ring
  rw [ovalProfileLtNegOne_def, hA, Real.sq_sqrt hC_pos.le, sub_self, Real.sqrt_zero, sub_zero,
    Real.sqrt_mul hk2.le, div_eq_div_iff hk2.ne' (Real.sqrt_pos.mpr hk2).ne']
  calc
    Real.sqrt (κ ^ 2 - 1) * Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) * Real.sqrt (κ ^ 2 - 1)
      = Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) *
          (Real.sqrt (κ ^ 2 - 1) * Real.sqrt (κ ^ 2 - 1)) := by ring
    _ = Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) * (κ ^ 2 - 1) := by
          rw [Real.mul_self_sqrt hk2.le]

/-- Sharp lower and upper bounds on $\|P - h_\kappa(x, P, b) x\|$ across the oval cap:
$(b - \|P\|) / (\kappa - 1) \le \|P - h_\kappa(x, P, b) x\| \le (b - \|P\|) / (\kappa + 1)$. -/
theorem norm_sub_ovalProfileLtNegOne_bounds {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    (b - ‖P‖) / (κ - 1) ≤ ‖P - ovalProfileLtNegOne κ x P b • x‖ ∧
      ‖P - ovalProfileLtNegOne κ x P b • x‖ ≤ (b - ‖P‖) / (κ + 1) := by
  have hcart := (ovalProfileLtNegOne_cartesian hκ hx hP hb₁ hb₂ hcap).1
  have hpos := ovalProfileLtNegOne_pos hκ hP hb₁ hb₂ hcap
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  set h := ovalProfileLtNegOne κ x P b
  have htri₁ : ‖P‖ - h ≤ ‖P - h • x‖ := by
    simpa [norm_smul, hx_norm, abs_of_pos hpos] using norm_sub_norm_le P (h • x)
  have htri₂ : h - ‖P‖ ≤ ‖P - h • x‖ := by
    simpa [norm_smul, hx_norm, abs_of_pos hpos, norm_sub_rev] using norm_sub_norm_le (h • x) P
  constructor
  · have h1mk : 0 < 1 - κ := by linarith
    have heq : (b - ‖P‖) / (κ - 1) = (‖P‖ - b) / (1 - κ) := by
      field_simp [show κ - 1 ≠ 0 by linarith, h1mk.ne']; ring
    rw [heq, div_le_iff₀ h1mk]; linarith
  · have hm1k : 0 < -1 - κ := by linarith
    have heq : (b - ‖P‖) / (κ + 1) = (‖P‖ - b) / (-1 - κ) := by
      field_simp [show κ + 1 ≠ 0 by linarith, hm1k.ne']; ring
    rw [heq, le_div_iff₀ hm1k]; linarith

/-- Concrete counterexample in $\mathbb{R}^2$ showing that
$\|P - h_\kappa(x, P, b) x\| \le (b - \|P\|) / \kappa$ fails on the oval cap. -/
theorem counterexample_lem3_1_c :
    ∃ (κ : ℝ) (P x : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      κ < -1 ∧ P ≠ 0 ∧ κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        x ∈ Metric.sphere 0 1 ∧ ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ ∧
        ¬ ‖P - ovalProfileLtNegOne κ x P b • x‖ ≤ (b - ‖P‖) / κ := by
  let P : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
  have hP_norm : ‖P‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two, P]
  have hP_ne : P ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx_mem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, x,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [hsq3, Real.sqrt_one]
  have hxp : ⟪x, P⟫_ℝ = Real.sqrt 3 / 2 := by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, x, P]
  have hcap_eq : ovalCapThreshold (-2) P 0 * ‖P‖ = Real.sqrt 3 / 2 := by
    rw [ovalCapThreshold_mul_norm (-2) hP_ne 0, hP_norm,
      show ((-2 : ℝ) ^ 2 - 1) * ((-2 : ℝ) ^ 2 * 1 ^ 2 - 0 ^ 2) = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨-2, P, x, 0, by norm_num, hP_ne, by linarith, by linarith, hx_mem, by linarith, ?_⟩
  have hh : ovalProfileLtNegOne (-2) x P 0 = 2 / Real.sqrt 3 := by
    rw [ovalProfileLtNegOne_eq_max_of_inner_eq (by norm_num) hP_ne (by linarith) (by linarith)
      (hxp.trans hcap_eq.symm), hP_norm,
      show ((-2 : ℝ) ^ 2 * 1 ^ 2 - 0 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show ((-2 : ℝ) ^ 2 - 1) = 3 by norm_num]
  have hcart := (ovalProfileLtNegOne_cartesian (κ := -2) (b := 0) (by norm_num) hx_mem hP_ne
    (by linarith) (by linarith) (by linarith)).1
  have hdist : ‖P - ovalProfileLtNegOne (-2) x P 0 • x‖ = 1 / Real.sqrt 3 := by
    linarith [show (2 : ℝ) / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) by ring]
  rw [hdist, hP_norm]
  intro hle
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hle' : 2 ≤ Real.sqrt 3 := by
    have hmul := mul_le_mul_of_nonneg_right hle hsqrt3_pos.le
    rw [div_mul_cancel₀ 1 hsqrt3_pos.ne'] at hmul; linarith
  have hsq : (2 : ℝ) ^ 2 ≤ Real.sqrt 3 ^ 2 := pow_le_pow_left₀ (by norm_num) hle' 2
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Sharp lower and upper bounds on $I_\kappa(P, b) - \kappa^{-1}$ for $\kappa < -1$, $P \ne 0$,
and $\kappa \|P\| < b < \|P\|$. -/
theorem ovalCapThreshold_sub_inv_kappa_bounds {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    0 < (b - κ * ‖P‖) / (κ ^ 2 * ‖P‖) ∧
      (b - κ * ‖P‖) / (κ ^ 2 * ‖P‖) ≤ ovalCapThreshold κ P b - κ⁻¹ ∧
      ovalCapThreshold κ P b - κ⁻¹ ≤
        (1 + Real.sqrt 2) * Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) *
          Real.sqrt (1 - κ) := by
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hk_sq_pos : 0 < κ ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hbk_pos : 0 < b - κ * ‖P‖ := by linarith
  have hden_pos : 0 < κ ^ 2 * ‖P‖ := mul_pos hk_sq_pos hP_pos
  have hsub_eq : ovalCapThreshold κ P b - κ⁻¹ =
      ((b - κ * ‖P‖) + Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) / (κ ^ 2 * ‖P‖) := by
    rw [ovalCapThreshold_def]; field_simp [show κ ≠ 0 by linarith, hP_pos.ne']; ring
  refine ⟨div_pos hbk_pos hden_pos, ?_, ?_⟩
  · rw [hsub_eq, div_le_div_iff_of_pos_right hden_pos]
    linarith [Real.sqrt_nonneg ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))]
  · rw [hsub_eq, add_div]
    have h1mk : 0 < 1 - κ := by linarith
    have hsqrtP_pos : 0 < Real.sqrt ‖P‖ := Real.sqrt_pos.mpr hP_pos
    have hP_sq : Real.sqrt ‖P‖ * Real.sqrt ‖P‖ = ‖P‖ := Real.mul_self_sqrt hP_pos.le
    have hden_eq : (-κ * Real.sqrt ‖P‖) * (-κ * Real.sqrt ‖P‖) = κ ^ 2 * ‖P‖ := by
      calc (-κ * Real.sqrt ‖P‖) * (-κ * Real.sqrt ‖P‖)
        = κ ^ 2 * (Real.sqrt ‖P‖ * Real.sqrt ‖P‖) := by ring
      _ = κ ^ 2 * ‖P‖ := by rw [hP_sq]
    have hks_pos : 0 < -κ * Real.sqrt ‖P‖ := mul_pos (by linarith) hsqrtP_pos
    have hterm₁ : (b - κ * ‖P‖) / (κ ^ 2 * ‖P‖) ≤
        Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) * Real.sqrt (1 - κ) := by
      have hsqrt_le : Real.sqrt (b - κ * ‖P‖) ≤ Real.sqrt (1 - κ) * Real.sqrt ‖P‖ := by
        rw [← Real.sqrt_mul h1mk.le]; exact Real.sqrt_le_sqrt (by linarith)
      have hnum_le : b - κ * ‖P‖ ≤
          Real.sqrt (b - κ * ‖P‖) * Real.sqrt (1 - κ) * (-κ * Real.sqrt ‖P‖) := calc
        b - κ * ‖P‖ = Real.sqrt (b - κ * ‖P‖) * Real.sqrt (b - κ * ‖P‖) :=
            (Real.mul_self_sqrt hbk_pos.le).symm
        _ ≤ Real.sqrt (b - κ * ‖P‖) * (Real.sqrt (1 - κ) * Real.sqrt ‖P‖) := by gcongr
        _ ≤ (-κ) * (Real.sqrt (b - κ * ‖P‖) * (Real.sqrt (1 - κ) * Real.sqrt ‖P‖)) := by
            have hp : 0 ≤ Real.sqrt (b - κ * ‖P‖) * (Real.sqrt (1 - κ) * Real.sqrt ‖P‖) := by
              positivity
            nlinarith
        _ = Real.sqrt (b - κ * ‖P‖) * Real.sqrt (1 - κ) * (-κ * Real.sqrt ‖P‖) := by ring
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hks_pos, ← hden_eq]
      linarith [mul_le_mul_of_nonneg_right hnum_le hks_pos.le]
    have hterm₂ : Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) / (κ ^ 2 * ‖P‖) ≤
        Real.sqrt 2 * Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) * Real.sqrt (1 - κ) := by
      have hrad_le : (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) ≤
          (2 * (b - κ * ‖P‖) * (1 - κ)) * ((-κ * Real.sqrt ‖P‖) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt hP_pos.le, show (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) =
          (b - κ * ‖P‖) * (1 - κ) * ((-κ - 1) * (-κ * ‖P‖ - b)) by ring]
        have hprod : (-κ - 1) * (-κ * ‖P‖ - b) ≤ (-κ) * (2 * (-κ) * ‖P‖) :=
          mul_le_mul (by linarith) (by linarith) (by nlinarith) (by linarith)
        calc (b - κ * ‖P‖) * (1 - κ) * ((-κ - 1) * (-κ * ‖P‖ - b))
          ≤ (b - κ * ‖P‖) * (1 - κ) * ((-κ) * (2 * (-κ) * ‖P‖)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 2 * (b - κ * ‖P‖) * (1 - κ) * ((-κ) ^ 2 * ‖P‖) := by ring
      have hsqrt_rad : Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) ≤
          Real.sqrt 2 * Real.sqrt (b - κ * ‖P‖) * Real.sqrt (1 - κ) * (-κ * Real.sqrt ‖P‖) := calc
        Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))
          ≤ Real.sqrt ((2 * (b - κ * ‖P‖) * (1 - κ)) * ((-κ * Real.sqrt ‖P‖) ^ 2)) :=
            Real.sqrt_le_sqrt hrad_le
        _ = Real.sqrt 2 * Real.sqrt (b - κ * ‖P‖) * Real.sqrt (1 - κ) * (-κ * Real.sqrt ‖P‖) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hks_pos.le,
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hks_pos, ← hden_eq]
      linarith [mul_le_mul_of_nonneg_right hsqrt_rad hks_pos.le]
    calc (b - κ * ‖P‖) / (κ ^ 2 * ‖P‖) +
          Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) / (κ ^ 2 * ‖P‖)
      ≤ Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) * Real.sqrt (1 - κ) +
          Real.sqrt 2 * Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) * Real.sqrt (1 - κ) :=
        add_le_add hterm₁ hterm₂
    _ = (1 + Real.sqrt 2) * Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) *
          Real.sqrt (1 - κ) := by ring

/-- Concrete counterexample in $\mathbb{R}^2$ refuting the non-homogeneous lower bound
$\sqrt{b - \kappa \|P\|} / (-\kappa \|P\| \sqrt{1 - \kappa}) \le I_\kappa(P, b) - \kappa^{-1}$. -/
theorem counterexample_lem3_1_d :
    ∃ (κ : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      κ < -1 ∧ P ≠ 0 ∧ κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        ¬ Real.sqrt (b - κ * ‖P‖) / (-κ * ‖P‖ * Real.sqrt (1 - κ)) ≤
          ovalCapThreshold κ P b - κ⁻¹ := by
  let P : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 54, 0]
  have hP_norm : ‖P‖ = 1 / 54 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, P,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 54 : ℝ) ^ 2 + 0 ^ 2 = (1 / 54 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hP_ne : P ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨-2, P, 0, by norm_num, hP_ne, by linarith, by linarith, ?_⟩
  have hlhs : Real.sqrt (0 - (-2) * ‖P‖) / (-(-2) * ‖P‖ * Real.sqrt (1 - (-2))) = 3 := by
    rw [hP_norm, show (0 - (-2 : ℝ) * (1 / 54)) = (1 / 3 : ℝ) ^ 2 * 3⁻¹ by norm_num,
      show (1 - (-2 : ℝ)) = 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_inv]
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3_ne]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hrhs : ovalCapThreshold (-2) P 0 - (-2 : ℝ)⁻¹ < 3 / 2 := by
    rw [ovalCapThreshold_def, hP_norm,
      show ((-2 : ℝ) ^ 2 - 1) * ((-2 : ℝ) ^ 2 * (1 / 54) ^ 2 - 0 ^ 2) =
        (1 / 27 : ℝ) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt3_lt : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    ring_nf
    linarith
  rw [hlhs]; linarith

/-! ### Section 3: Uniform Lipschitz continuity and singular set nullity (`Lemma 3.2`) -/

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`, there is a uniform margin $\delta > 0$ such that
whenever $P \in \overline{D}$, $\kappa \|P\| < b < \|P\|$, and $b - \kappa \|P\| \le
(1 - \kappa) r_0$, every $x \in \overline{\Omega}$ satisfies
$I_\kappa(P, b) \|P\| + \delta \|P\| \le \langle x, P \rangle$. -/
theorem strict_cap_of_sub_le_admissibleLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) :
    ∃ δ > 0, ∀ P ∈ closure D, ∀ b : ℝ,
      κ * ‖P‖ < b → b < ‖P‖ → b - κ * ‖P‖ ≤ (1 - κ) * r₀ →
      ∀ x ∈ closure Ω,
        ovalCapThreshold κ P b * ‖P‖ + δ * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
  obtain ⟨hm₀_pos, -, hP_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, -, -, -, hτ_pos, -, hsep, hr₀_pos, hr₀_lt, -⟩
  set m₀ := sInf (norm '' closure D)
  have h1mk : 0 < 1 - κ := by linarith
  have hmk : 0 < -κ := by linarith
  have hδ_pos : 0 < τ - (1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀ / (-κ * Real.sqrt m₀) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    have hden_pos : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 := by positivity
    have hr₀_lt' := (lt_div_iff₀ hden_pos).mp
      (show r₀ < τ ^ 2 * κ ^ 2 * m₀ / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) by
        simpa [div_mul_eq_mul_div] using hr₀_lt)
    have hlt_sq : ((1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀) ^ 2 <
        (τ * (-κ * Real.sqrt m₀)) ^ 2 := calc
      ((1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀) ^ 2
        = r₀ * ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hr₀_pos.le]; ring
      _ < τ ^ 2 * κ ^ 2 * m₀ := hr₀_lt'
      _ = (τ * (-κ * Real.sqrt m₀)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm₀_pos.le]; ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  refine ⟨τ - (1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀ / (-κ * Real.sqrt m₀), hδ_pos,
    fun P hP b hb₁ hb₂ hbk_le x hx ↦ ?_⟩
  obtain ⟨hm₀_le, -, hP_ne, -⟩ := hP_bounds P hP
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hsqrt_bk : Real.sqrt (b - κ * ‖P‖) ≤ Real.sqrt (1 - κ) * Real.sqrt r₀ := by
    rw [← Real.sqrt_mul h1mk.le]; exact Real.sqrt_le_sqrt hbk_le
  have hsqrt_m : Real.sqrt m₀ ≤ Real.sqrt ‖P‖ := Real.sqrt_le_sqrt hm₀_le
  have hcap_bound : ovalCapThreshold κ P b - κ⁻¹ ≤
      (1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀ / (-κ * Real.sqrt m₀) := calc
    ovalCapThreshold κ P b - κ⁻¹
      ≤ (1 + Real.sqrt 2) * Real.sqrt (b - κ * ‖P‖) / (-κ * Real.sqrt ‖P‖) *
          Real.sqrt (1 - κ) := (ovalCapThreshold_sub_inv_kappa_bounds hκ hP_ne hb₁ hb₂).2.2
    _ ≤ (1 + Real.sqrt 2) * (Real.sqrt (1 - κ) * Real.sqrt r₀) / (-κ * Real.sqrt m₀) *
          Real.sqrt (1 - κ) := by gcongr
    _ = (1 + Real.sqrt 2) * (Real.sqrt (1 - κ) * Real.sqrt (1 - κ)) * Real.sqrt r₀ /
          (-κ * Real.sqrt m₀) := by ring
    _ = (1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀ / (-κ * Real.sqrt m₀) := by
        rw [Real.mul_self_sqrt h1mk.le]
  have hunit_le : ovalCapThreshold κ P b +
      (τ - (1 + Real.sqrt 2) * (1 - κ) * Real.sqrt r₀ / (-κ * Real.sqrt m₀)) ≤
      ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ := by linarith [hsep x hx P hP]
  have hmul := mul_le_mul_of_nonneg_right hunit_le hP_pos.le
  rwa [add_mul, inner_inv_norm_smul_mul _ hP_ne] at hmul

private lemma sub_kappa_norm_le_of_supporting {n : ℕ} {κ r₀ : ℝ} (hκ : κ < -1)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hx₀ : x₀ ∈ closure Ω) (hρ_le : ρ x₀ ≤ r₀) (hP_ne : P ≠ 0)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    b - κ * ‖P‖ ≤ (1 - κ) * r₀ := by
  rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, hcap, -, hx₀_eq⟩
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hcap_x₀ : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_right (hcap x₀ hx₀) hP_pos.le
    rwa [inner_inv_norm_smul_mul _ hP_ne] at hmul
  have hmin := ovalProfileLtNegOne_ge_min hκ x₀.2 hP_ne hb₁ hb₂ hcap_x₀
  have h1mk : 0 < 1 - κ := by linarith
  have hdiv : (b - κ * ‖P‖) / (1 - κ) ≤ r₀ := by
    have heq : (b - κ * ‖P‖) / (1 - κ) = (κ * ‖P‖ - b) / (κ - 1) := by
      field_simp [show κ - 1 ≠ 0 by linarith, h1mk.ne']; ring
    linarith
  have hle := (div_le_iff₀ h1mk).mp hdiv
  linarith

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`, there exists a uniform Lipschitz constant
$K \ge 0$ (independent of $\rho$) such that every `IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ` is
$K$-Lipschitz on $\overline{\Omega}$. -/
theorem exists_lipschitzOnWith_of_admissibleLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) :
    ∃ K : ℝ≥0, ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ → LipschitzOnWith K ρ (closure Ω) := by
  obtain ⟨hm₀_pos, -, hP_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨δ, hδ_pos, hstrict_cap⟩ := strict_cap_of_sub_le_admissibleLtNegOne hadm
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, -, hD_ne, -, -, -, -, -, -, -⟩
  set m₀ := sInf (norm '' closure D)
  set M₀ := sSup (norm '' closure D)
  obtain ⟨P_any, hP_any⟩ := hD_ne
  have hM₀_pos : 0 < M₀ :=
    hm₀_pos.trans_le ((hP_bounds P_any hP_any).1.trans (hP_bounds P_any hP_any).2.1)
  have hk_sq_pos : 0 < κ ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hk2k : 0 < κ ^ 2 - κ := by nlinarith
  set L := κ ^ 2 * δ * m₀
  have hL_pos : 0 < L := by positivity
  set K_real := (1 + (κ ^ 2 - κ) * M₀ / L) / (κ ^ 2 - 1) * (κ ^ 2 * M₀)
  have hK_nonneg : 0 ≤ K_real := by positivity
  refine ⟨Real.toNNReal K_real, fun ρ hρ ↦ ?_⟩
  rcases isNearFieldRefractorLtNegOne_iff.mp hρ with ⟨hρ_cone, hρ_supp⟩
  have hone_side : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ρ y - ρ x ≤ K_real * dist x y := by
    intro x hx y hy
    obtain ⟨P, hP, b, hsupp⟩ := hρ_supp y hy
    obtain ⟨hm₀_le, hle_M₀, hP_ne, -⟩ := hP_bounds P hP
    have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
    have hbk_le := sub_kappa_norm_le_of_supporting hκ hy (hρ_cone y hy).2 hP_ne hsupp
    rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, -, hle_ρ, hy_eq⟩
    set C := (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)
    have hsqrt_lb : ∀ z ∈ closure Ω,
        L ≤ Real.sqrt ((κ ^ 2 * ⟪(z : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 - C) := by
      intro z hz
      have hcap_z := hstrict_cap P hP b hb₁ hb₂ hbk_le z hz
      rw [ovalCapThreshold_mul_norm κ hP_ne b] at hcap_z
      have hmul_k2 := mul_le_mul_of_nonneg_left hcap_z hk_sq_pos.le
      rw [mul_add, mul_div_cancel₀ _ hk_sq_pos.ne'] at hmul_k2
      have hC_pos := (oval_const_pos hκ hP_ne hb₁ hb₂).2.2.2
      have hLP : L ≤ κ ^ 2 * (δ * ‖P‖) := by
        change κ ^ 2 * δ * m₀ ≤ κ ^ 2 * (δ * ‖P‖)
        have h1 : δ * m₀ ≤ δ * ‖P‖ := by gcongr
        nlinarith
      have hAz : Real.sqrt C + L ≤ κ ^ 2 * ⟪(z : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b := by
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hAz 2
      have hL_sq : L ^ 2 ≤ (κ ^ 2 * ⟪(z : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 - C := by
        nlinarith [Real.sq_sqrt hC_pos.le, mul_pos (Real.sqrt_pos.mpr hC_pos) hL_pos]
      rw [← Real.sqrt_sq hL_pos.le]; exact Real.sqrt_le_sqrt hL_sq
    have hy_cap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(y : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
      linarith [hstrict_cap P hP b hb₁ hb₂ hbk_le y hy, mul_pos hδ_pos hP_pos]
    have hx_cap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
      linarith [hstrict_cap P hP b hb₁ hb₂ hbk_le x hx, mul_pos hδ_pos hP_pos]
    set s₁ := κ ^ 2 * ⟪(y : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b
    set s₂ := κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b
    have h_upper_s : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        κ ^ 2 * ⟪(z : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b ≤ (κ ^ 2 - κ) * M₀ := fun z ↦ by
      have hcs : ⟪(z : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ≤ ‖P‖ :=
        (real_inner_le_norm _ _).trans_eq (by rw [norm_eq_of_mem_sphere z, one_mul])
      nlinarith
    have hs₁_pos : 0 < s₁ := (ovalCapThreshold_inner_sub_pos hκ hP_ne hb₁ hb₂ hy_cap).2.1
    have hs₂_pos : 0 < s₂ := (ovalCapThreshold_inner_sub_pos hκ hP_ne hb₁ hb₂ hx_cap).2.1
    have hsqrt₁ : L ≤ Real.sqrt (s₁ ^ 2 - C) := hsqrt_lb y hy
    have hsqrt₂ : L ≤ Real.sqrt (s₂ ^ 2 - C) := hsqrt_lb x hx
    have hrad₁ : 0 ≤ s₁ ^ 2 - C := ovalProfileLtNegOne_radicand_nonneg hκ hP_ne hb₁ hb₂ hy_cap
    have hrad₂ : 0 ≤ s₂ ^ 2 - C := ovalProfileLtNegOne_radicand_nonneg hκ hP_ne hb₁ hb₂ hx_cap
    have hsqrt_diff : |Real.sqrt (s₁ ^ 2 - C) - Real.sqrt (s₂ ^ 2 - C)| ≤
        |s₁ - s₂| * ((κ ^ 2 - κ) * M₀ / L) := by
      have hsum_pos : 0 < Real.sqrt (s₁ ^ 2 - C) + Real.sqrt (s₂ ^ 2 - C) := by linarith
      have hconj : Real.sqrt (s₁ ^ 2 - C) - Real.sqrt (s₂ ^ 2 - C) =
          (s₁ - s₂) * (s₁ + s₂) / (Real.sqrt (s₁ ^ 2 - C) + Real.sqrt (s₂ ^ 2 - C)) := by
        rw [eq_div_iff hsum_pos.ne']; nlinarith [Real.sq_sqrt hrad₁, Real.sq_sqrt hrad₂]
      rw [hconj, abs_div, abs_mul, abs_of_pos hsum_pos, abs_of_pos (add_pos hs₁_pos hs₂_pos),
        mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ hsum_pos hL_pos]
      nlinarith [h_upper_s y, h_upper_s x]
    have hs_diff : |s₁ - s₂| ≤ κ ^ 2 * M₀ * dist x y := by
      have hsub : s₁ - s₂ = κ ^ 2 *
          ⟪(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
        rw [inner_sub_left]; ring
      rw [hsub, abs_mul, abs_of_pos hk_sq_pos]
      calc
        κ ^ 2 * |⟪(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ|
          ≤ κ ^ 2 * (‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ * ‖P‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ κ ^ 2 * (dist y x * M₀) := by rw [Subtype.dist_eq, dist_eq_norm]; gcongr
        _ = κ ^ 2 * M₀ * dist x y := by rw [dist_comm]; ring
    have hh_diff : ovalProfileLtNegOne κ (y : EuclideanSpace ℝ (Fin n)) P b -
        ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b ≤ K_real * dist x y := by
      rw [ovalProfileLtNegOne_def, ovalProfileLtNegOne_def, ← sub_div]
      have hnum : (s₁ - Real.sqrt (s₁ ^ 2 - C)) - (s₂ - Real.sqrt (s₂ ^ 2 - C)) ≤
          |s₁ - s₂| + |Real.sqrt (s₁ ^ 2 - C) - Real.sqrt (s₂ ^ 2 - C)| := by
        linarith [le_abs_self (s₁ - s₂),
          neg_le_abs (Real.sqrt (s₁ ^ 2 - C) - Real.sqrt (s₂ ^ 2 - C))]
      calc
        ((s₁ - Real.sqrt (s₁ ^ 2 - C)) - (s₂ - Real.sqrt (s₂ ^ 2 - C))) / (κ ^ 2 - 1)
          ≤ (|s₁ - s₂| + |Real.sqrt (s₁ ^ 2 - C) - Real.sqrt (s₂ ^ 2 - C)|) / (κ ^ 2 - 1) := by
            gcongr
        _ ≤ (|s₁ - s₂| + |s₁ - s₂| * ((κ ^ 2 - κ) * M₀ / L)) / (κ ^ 2 - 1) := by gcongr
        _ = (1 + (κ ^ 2 - κ) * M₀ / L) / (κ ^ 2 - 1) * |s₁ - s₂| := by ring
        _ ≤ (1 + (κ ^ 2 - κ) * M₀ / L) / (κ ^ 2 - 1) * (κ ^ 2 * M₀ * dist x y) := by gcongr
        _ = K_real * dist x y := by ring
    linarith [hle_ρ x hx, hy_eq]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal K_real hK_nonneg, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by simpa [dist_comm] using hone_side y hy x hx, hone_side x hx y hy⟩

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D` and `IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ`,
the singular set `refractorSingularSet Ω ρ` has spherical surface measure zero. -/
theorem measure_refractorSingularSet_eq_zero_of_lt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (refractorSingularSet Ω ρ) = 0 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_admissibleLtNegOne hadm
  have hfront := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.1
  have hae := ae_differentiableAt_sphereRadialExt (hK ρ hρ)
  have hsub : refractorSingularSet Ω ρ ⊆ frontier Ω ∪
      {x | ¬(x ∈ interior Ω → DifferentiableAt ℝ (sphereRadialExt ρ)
        (x : EuclideanSpace ℝ (Fin n)))} := fun x hx ↦ by
    rcases mem_refractorSingularSet_iff.mp hx with ⟨hx_cl, hx_nint | hx_ndiff⟩
    · exact Or.inl ⟨hx_cl, hx_nint⟩
    · by_cases hx_int : x ∈ interior Ω
      · exact Or.inr fun h ↦ hx_ndiff (h hx_int)
      · exact Or.inl ⟨hx_cl, hx_int⟩
  exact measure_mono_null hsub (measure_union_null hfront (ae_iff.mp hae))

/-! ### Section 4: Refractor and trace mapping images (`Remark 3.1`) -/

/-- The image $\bigcup_{x \in \overline{\Omega}} \mathcal{N}_{\mathcal{R}}(x)$ of the multi-valued
refractor mapping is contained in $\overline{D}$. -/
theorem iUnion_refractorMapLtNegOne_subset {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    (⋃ x ∈ closure Ω, refractorMapLtNegOne κ Ω D ρ x) ⊆ closure D := by
  intro P hP
  simp only [mem_iUnion] at hP
  rcases hP with ⟨x, -, hxP⟩
  exact (mem_refractorMapLtNegOne_iff.mp hxP).1

/-- For any near-field refractor satisfying `IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ`,
$\mathcal{T}_{\mathcal{R}}(\overline{D}) = \overline{\Omega}$. -/
theorem traceMapLtNegOne_closure_eq {n : ℕ} {κ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    traceMapLtNegOne κ Ω D ρ (closure D) = closure Ω := by
  ext x
  rw [mem_traceMapLtNegOne_iff]
  refine ⟨fun h ↦ h.1, fun hx ↦ ?_⟩
  obtain ⟨P, hP, b, hb⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).2 x hx
  exact ⟨hx, P, hP, mem_refractorMapLtNegOne_iff.mpr ⟨hP, b, hb⟩⟩

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D` and `IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ`,
the multi-valued refractor mapping maps $\overline{\Omega}$ onto $\overline{D}$:
$\bigcup_{x \in \overline{\Omega}} \mathcal{N}_{\mathcal{R}}(x) = \overline{D}$. -/
theorem iUnion_refractorMapLtNegOne_eq_closure {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    (⋃ x ∈ closure Ω, refractorMapLtNegOne κ Ω D ρ x) = closure D := by
  refine Subset.antisymm (iUnion_refractorMapLtNegOne_subset κ Ω D ρ) fun P hP ↦ ?_
  obtain ⟨-, -, hP_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨ε, hε_pos, -, hmargin⟩ := exists_ray_inner_margin_of_admissibleLtNegOne hadm
  obtain ⟨δ, hδ_pos, hstrict_cap⟩ := strict_cap_of_sub_le_admissibleLtNegOne hadm
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_admissibleLtNegOne hadm
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, hΩ_ne, -, -, -, -, hτ_pos, -, hsep, -, -, -⟩
  obtain ⟨-, -, hP_ne, hr₀_lt_P⟩ := hP_bounds P hP
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hk_sq_pos : 0 < κ ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  rcases isNearFieldRefractorLtNegOne_iff.mp hρ with ⟨hρ_cone, -⟩
  have hcomp_sphere : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hρ_cont : ContinuousOn ρ (closure Ω) := (hK ρ hρ).continuousOn
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun x ↦
    ρ x + κ * ‖P - ρ x • (x : EuclideanSpace ℝ (Fin n))‖
  have hf_cont : ContinuousOn f (closure Ω) := hρ_cont.add (continuousOn_const.mul
    (continuousOn_const.sub (hρ_cont.smul continuous_subtype_val.continuousOn)).norm)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isClosed_closure.isCompact.exists_isMinOn hΩ_ne.closure hf_cont
  set b := f x₀
  have hx₀_pos : 0 < ρ x₀ := (hρ_cone x₀ hx₀_mem).1
  have hx₀_le : ρ x₀ ≤ r₀ := (hρ_cone x₀ hx₀_mem).2
  have h_branch : ∀ x ∈ closure Ω,
      0 < κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - f x - (κ ^ 2 - 1) * ρ x := by
    intro x hx
    obtain ⟨hu_ne, hxm⟩ := hmargin x hx P hP (ρ x) (hρ_cone x hx).1 (hρ_cone x hx).2
    let u := P - ρ x • (x : EuclideanSpace ℝ (Fin n))
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hinner_u : ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫_ℝ =
        ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - ρ x := by
      rw [show u = P - ρ x • (x : EuclideanSpace ℝ (Fin n)) from rfl, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
        mul_one]
    have hxm' : κ⁻¹ * ‖u‖ < ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫_ℝ := by
      have hmul := mul_lt_mul_of_pos_right (show κ⁻¹ < ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖u‖⁻¹ • u⟫_ℝ by linarith) hu_pos
      rwa [inner_inv_norm_smul_mul _ hu_ne] at hmul
    have hid : κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - f x - (κ ^ 2 - 1) * ρ x =
        κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫_ℝ - κ * ‖u‖ := by
      change κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - (ρ x + κ * ‖u‖) -
        (κ ^ 2 - 1) * ρ x = _
      rw [hinner_u]; ring
    have hmul := mul_lt_mul_of_pos_left hxm' hk_sq_pos
    have hcancel : κ ^ 2 * (κ⁻¹ * ‖u‖) = κ * ‖u‖ := by field_simp [show κ ≠ 0 by linarith]
    linarith
  have hb₁ : κ * ‖P‖ < b := by
    obtain ⟨hu₀_ne, hxm₀⟩ := hmargin x₀ hx₀_mem P hP (ρ x₀) hx₀_pos hx₀_le
    let u₀ := P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    have hnorm_sq : ‖u₀‖ ^ 2 - ‖P‖ ^ 2 =
        -ρ x₀ * (⟪(x₀ : EuclideanSpace ℝ (Fin n)), u₀⟫_ℝ +
          ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) := by
      change ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2 - ‖P‖ ^ 2 = _
      rw [norm_sub_smul_unit_sq (norm_eq_of_mem_sphere x₀) (ρ x₀),
        show u₀ = P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n)) from rfl, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow,
        mul_one]
      ring
    have hxm_u₀ : κ⁻¹ * ‖u₀‖ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)), u₀⟫_ℝ := by
      have hmul := mul_lt_mul_of_pos_right (show κ⁻¹ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)),
        ‖u₀‖⁻¹ • u₀⟫_ℝ by linarith) hu₀_pos
      rwa [inner_inv_norm_smul_mul _ hu₀_ne] at hmul
    have hxm_P : κ⁻¹ * ‖P‖ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
      have hmul := mul_lt_mul_of_pos_right (show κ⁻¹ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)),
        ‖P‖⁻¹ • P⟫_ℝ by linarith [hsep x₀ hx₀_mem P hP]) hP_pos
      rwa [inner_inv_norm_smul_mul _ hP_ne] at hmul
    have hdiff_norm : ‖u₀‖ - ‖P‖ < -ρ x₀ * κ⁻¹ := by
      have hdiff_sq : ‖u₀‖ ^ 2 - ‖P‖ ^ 2 < -ρ x₀ * (κ⁻¹ * (‖u₀‖ + ‖P‖)) := by nlinarith
      nlinarith [add_pos hu₀_pos hP_pos]
    have hk_neg : κ < 0 := by linarith
    have hmul := mul_lt_mul_of_neg_left hdiff_norm hk_neg
    have hcancel : κ * (-ρ x₀ * κ⁻¹) = -ρ x₀ := by field_simp [hk_neg.ne]
    change κ * ‖P‖ < ρ x₀ + κ * ‖u₀‖
    linarith
  have hbk_le : b - κ * ‖P‖ ≤ (1 - κ) * r₀ := by
    have htri : ‖P‖ - ρ x₀ ≤ ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖ := by
      simpa [norm_smul, norm_eq_of_mem_sphere x₀, abs_of_pos hx₀_pos] using
        norm_sub_norm_le P (ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n)))
    have hkmul := mul_le_mul_of_nonpos_left htri (show κ ≤ 0 by linarith)
    change (ρ x₀ + κ * ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖) - κ * ‖P‖ ≤ (1 - κ) * r₀
    nlinarith
  have hb₂ : b < ‖P‖ := by nlinarith
  have hcap_all : ∀ x ∈ closure Ω,
      ovalCapThreshold κ P b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ := fun x hx ↦ by
    have hst := hstrict_cap P hP b hb₁ hb₂ hbk_le x hx
    have hle : ovalCapThreshold κ P b * ‖P‖ ≤
        ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ * ‖P‖ := by
      rw [inner_inv_norm_smul_mul _ hP_ne]; linarith [mul_pos hδ_pos hP_pos]
    exact le_of_mul_le_mul_right hle hP_pos
  have hquad_id : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ),
      ((κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) - (κ ^ 2 - 1) * t) ^ 2 -
        ((κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 -
          (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) =
      (κ ^ 2 - 1) * (κ ^ 2 * ‖P - t • (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 - (b - t) ^ 2) := by
    intro x t; rw [norm_sub_smul_unit_sq (norm_eq_of_mem_sphere x) t]; ring
  have hsupp_le : ∀ x ∈ closure Ω,
      ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b ≤ ρ x := fun x hx ↦ by
    have hmin_x : b ≤ ρ x + κ * ‖P - ρ x • (x : EuclideanSpace ℝ (Fin n))‖ := hx₀_min hx
    have hpos_branch : 0 < (κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) -
        (κ ^ 2 - 1) * ρ x := by linarith [h_branch x hx, hx₀_min hx]
    have hknorm : (-κ * ‖P - ρ x • (x : EuclideanSpace ℝ (Fin n))‖) ^ 2 ≤ (ρ x - b) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (by linarith) 2
    have hsq_le : ((κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) -
        (κ ^ 2 - 1) * ρ x) ^ 2 ≤
        (κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 -
          (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) := by
      have hid := hquad_id x (ρ x)
      have hrhs : κ ^ 2 * ‖P - ρ x • (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 - (b - ρ x) ^ 2 ≤ 0 := by
        nlinarith
      linarith [mul_nonpos_of_nonneg_of_nonpos hk2.le hrhs]
    have hsqrt_ge : (κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) - (κ ^ 2 - 1) * ρ x ≤
        Real.sqrt ((κ ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 -
          (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) := by
      rw [← Real.sqrt_sq hpos_branch.le]; exact Real.sqrt_le_sqrt hsq_le
    rw [ovalProfileLtNegOne_def, div_le_iff₀ hk2]; linarith
  have hsupp_eq : ρ x₀ = ovalProfileLtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b := by
    have hpos_branch := h_branch x₀ hx₀_mem
    have hsq_eq : ((κ ^ 2 * ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) -
        (κ ^ 2 - 1) * ρ x₀) ^ 2 =
        (κ ^ 2 * ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 -
          (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) := by
      have hid := hquad_id x₀ (ρ x₀)
      have hb_def : b - ρ x₀ = κ * ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖ := by
        change f x₀ - ρ x₀ = _; ring
      have hrhs : κ ^ 2 * ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
          (b - ρ x₀) ^ 2 = 0 := by rw [hb_def]; ring
      linarith
    have hsqrt_eq : Real.sqrt ((κ ^ 2 * ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) ^ 2 -
          (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) =
        (κ ^ 2 * ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ - b) - (κ ^ 2 - 1) * ρ x₀ := by
      rw [← hsq_eq, Real.sqrt_sq hpos_branch.le]
    rw [ovalProfileLtNegOne_def, hsqrt_eq]; field_simp [hk2.ne']; ring
  exact mem_biUnion hx₀_mem (mem_refractorMapLtNegOne_iff.mpr
    ⟨hP, b, isSupportingOvalLtNegOne_iff.mpr ⟨hb₁, hb₂, hcap_all, hsupp_le, hsupp_eq⟩⟩)

/-! ### Section 5: Ambient differentiability, canonical normal, Snell law, and single-valuedness -/

private lemma hasFDerivAt_ovalProfileLtNegOne {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ < ⟪x, P⟫_ℝ) :
    HasFDerivAt (fun w ↦ ovalProfileLtNegOne κ w P b)
      ((((1 - (κ ^ 2 * ⟪x, P⟫_ℝ - b) /
          Real.sqrt ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 -
            (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) / (κ ^ 2 - 1)) * κ ^ 2) •
        innerSL ℝ P) x := by
  have hrad_pos := ovalProfileLtNegOne_radicand_pos hκ hP hb₁ hb₂ hcap
  set C := (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)
  set A := κ ^ 2 * ⟪x, P⟫_ℝ - b
  set s := Real.sqrt (A ^ 2 - C)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hinner : HasFDerivAt (fun w ↦ ⟪w, P⟫_ℝ) (innerSL ℝ P) x := by
    have heq : (fun w ↦ ⟪w, P⟫_ℝ) = fun w ↦ ⟪P, w⟫_ℝ := funext fun w ↦ real_inner_comm P w
    rw [heq]; exact (innerSL ℝ P).hasFDerivAt
  have hα : HasFDerivAt (fun w ↦ κ ^ 2 * ⟪w, P⟫_ℝ - b) ((κ ^ 2) • innerSL ℝ P) x :=
    (hinner.const_mul (κ ^ 2)).sub_const b
  have hsq : HasFDerivAt (fun w ↦ (κ ^ 2 * ⟪w, P⟫_ℝ - b) ^ 2 - C)
      ((2 • A ^ (2 - 1)) • ((κ ^ 2) • innerSL ℝ P)) x := (hα.pow 2).sub_const C
  have hsqrt := hsq.sqrt hrad_pos.ne'
  have hdiv : HasFDerivAt
      (fun w ↦ ((κ ^ 2 * ⟪w, P⟫_ℝ - b) -
        Real.sqrt ((κ ^ 2 * ⟪w, P⟫_ℝ - b) ^ 2 - C)) / (κ ^ 2 - 1))
      ((κ ^ 2 - 1)⁻¹ • ((κ ^ 2) • innerSL ℝ P -
        (1 / (2 * s)) • ((2 • A ^ (2 - 1)) • ((κ ^ 2) • innerSL ℝ P)))) x := by
    simpa [div_eq_inv_mul] using (hα.sub hsqrt).const_mul (κ ^ 2 - 1)⁻¹
  have heq_fn : (fun w ↦ ovalProfileLtNegOne κ w P b) =
      fun w ↦ ((κ ^ 2 * ⟪w, P⟫_ℝ - b) -
        Real.sqrt ((κ ^ 2 * ⟪w, P⟫_ℝ - b) ^ 2 - C)) / (κ ^ 2 - 1) :=
    funext fun w ↦ ovalProfileLtNegOne_def κ w P b
  rw [heq_fn]
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp [hs_pos.ne']

/-- Strictly inside the oval cap ($\langle x, P \rangle > I_\kappa(P, b) \|P\|$) with $\kappa < -1$,
$P \ne 0$, and $\kappa \|P\| < b < \|P\|$, $w \mapsto h_\kappa(w, P, b)$ is Fréchet differentiable
at $x$. -/
theorem differentiableAt_ovalProfileLtNegOne {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ < ⟪x, P⟫_ℝ) :
    DifferentiableAt ℝ (fun w ↦ ovalProfileLtNegOne κ w P b) x :=
  (hasFDerivAt_ovalProfileLtNegOne hκ hP hb₁ hb₂ hcap).differentiableAt

private lemma oval_radicand_sqrt_eq_ray_inner {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    let h := ovalProfileLtNegOne κ x P b
    let m := ‖P - h • x‖⁻¹ • (P - h • x)
    Real.sqrt ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) =
      (-κ) * ‖P - h • x‖ * (1 - κ * ⟪x, m⟫_ℝ) := by
  obtain ⟨-, hk2, -, -⟩ := oval_const_pos hκ hP hb₁ hb₂
  obtain ⟨hcart, hu_ne⟩ := ovalProfileLtNegOne_cartesian hκ hx hP hb₁ hb₂ hcap
  set h := ovalProfileLtNegOne κ x P b
  set u := P - h • x
  have hx_self : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]
  have hsqrt_eq : Real.sqrt ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 -
        (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) =
      (κ ^ 2 * ⟪x, P⟫_ℝ - b) - (κ ^ 2 - 1) * h := by
    have hh_def : (κ ^ 2 - 1) * h = (κ ^ 2 * ⟪x, P⟫_ℝ - b) -
        Real.sqrt ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2)) := by
      rw [show h = ovalProfileLtNegOne κ x P b from rfl, ovalProfileLtNegOne_def]
      exact mul_div_cancel₀ _ hk2.ne'
    linarith
  have hxm : ‖u‖ * ⟪x, ‖u‖⁻¹ • u⟫_ℝ = ⟪x, P⟫_ℝ - h := by
    rw [mul_comm, inner_inv_norm_smul_mul _ hu_ne, show u = P - h • x from rfl,
      inner_sub_right, real_inner_smul_right, hx_self, mul_one]
  dsimp only
  rw [hsqrt_eq, show b = h + κ * ‖u‖ from hcart.symm]
  linear_combination κ ^ 2 * hxm.symm

/-- Pure oval Snell refraction formula for $\kappa < -1$: at any $x \in S^{n-1}$ on the oval cap
$\langle x, P \rangle \ge I_\kappa(P, b) \|P\|$ with $P \ne 0$ and $\kappa \|P\| < b < \|P\|$,
letting $z = h_\kappa(x, P, b) x$, $m = \|P - z\|^{-1} (P - z)$, and
$\nu_{\mathrm{oval}} = \|x - \kappa m\|^{-1} (x - \kappa m)$, we have
`IsSnellRefraction κ x m ν_oval`. -/
theorem isSnellRefraction_ovalProfileLtNegOne {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x, P⟫_ℝ) :
    let z := ovalProfileLtNegOne κ x P b • x
    let m := ‖P - z‖⁻¹ • (P - z)
    let ν_oval := ‖x - κ • m‖⁻¹ • (x - κ • m)
    IsSnellRefraction κ x m ν_oval := by
  dsimp only
  set z := ovalProfileLtNegOne κ x P b • x
  set m := ‖P - z‖⁻¹ • (P - z)
  have hu_pos : 0 < ‖P - z‖ :=
    norm_pos_iff.mpr (ovalProfileLtNegOne_cartesian hκ hx hP hb₁ hb₂ hcap).2
  have hm_mem : m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hsqrt_id := oval_radicand_sqrt_eq_ray_inner hκ hx hP hb₁ hb₂ hcap
  have hnonneg : 0 ≤ (-κ) * ‖P - z‖ * (1 - κ * ⟪x, m⟫_ℝ) := hsqrt_id ▸ Real.sqrt_nonneg _
  have h1mk : 0 ≤ 1 - κ * ⟪x, m⟫_ℝ :=
    nonneg_of_mul_nonneg_right hnonneg (mul_pos (by linarith) hu_pos)
  have hk_neg : κ < 0 := by linarith
  have hxm : κ⁻¹ ≤ ⟪x, m⟫_ℝ := (mul_le_mul_left_of_neg hk_neg).mp
    (by rw [mul_inv_cancel₀ hk_neg.ne]; linarith)
  exact isSnellRefraction_norm_inv_smul_of_lt_neg_one hκ hx hm_mem hxm

/-- Pure oval tangent orthogonality for $\kappa < -1$: strictly inside the oval cap
($\langle x, P \rangle > I_\kappa(P, b) \|P\|$) with $x \in S^{n-1}$, $P \ne 0$, and
$\kappa \|P\| < b < \|P\|$, $\nu_{\mathrm{oval}} = \|x - \kappa m\|^{-1} (x - \kappa m)$ is
orthogonal to every tangent vector $(D h_\kappa(x, P, b)(v)) x + h_\kappa(x, P, b) v$ with
$\langle x, v \rangle = 0$. -/
theorem inner_ovalNormal_tangent_eq_zero_lt_neg_one {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x P : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hP : P ≠ 0) {b : ℝ}
    (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hcap : ovalCapThreshold κ P b * ‖P‖ < ⟪x, P⟫_ℝ) :
    let z := ovalProfileLtNegOne κ x P b • x
    let m := ‖P - z‖⁻¹ • (P - z)
    let ν_oval := ‖x - κ • m‖⁻¹ • (x - κ • m)
    ∀ v : EuclideanSpace ℝ (Fin n), ⟪x, v⟫_ℝ = 0 →
      ⟪ν_oval,
        (fderiv ℝ (fun w ↦ ovalProfileLtNegOne κ w P b) x v) • x +
          ovalProfileLtNegOne κ x P b • v⟫_ℝ = 0 := by
  dsimp only
  intro v hv
  obtain ⟨-, hk2, -, -⟩ := oval_const_pos hκ hP hb₁ hb₂
  have hrad_pos := ovalProfileLtNegOne_radicand_pos hκ hP hb₁ hb₂ hcap
  have hu_ne := (ovalProfileLtNegOne_cartesian hκ hx hP hb₁ hb₂ hcap.le).2
  have hu_pos : 0 < ‖P - ovalProfileLtNegOne κ x P b • x‖ := norm_pos_iff.mpr hu_ne
  let h := ovalProfileLtNegOne κ x P b
  let z := h • x
  let m := ‖P - z‖⁻¹ • (P - z)
  set A := κ ^ 2 * ⟪x, P⟫_ℝ - b
  set s := Real.sqrt (A ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_id : s = (-κ) * ‖P - z‖ * (1 - κ * ⟪x, m⟫_ℝ) :=
    oval_radicand_sqrt_eq_ray_inner hκ hx hP hb₁ hb₂ hcap.le
  have h1mk_ne : 1 - κ * ⟪x, m⟫_ℝ ≠ 0 := fun h0 ↦ hs_pos.ne' (by rw [hs_id, h0, mul_zero])
  have hs_sub_A : s - A = -(κ ^ 2 - 1) * h := by
    have hh_def : (κ ^ 2 - 1) * h = A - s := by
      rw [show h = ovalProfileLtNegOne κ x P b from rfl, ovalProfileLtNegOne_def]
      exact mul_div_cancel₀ _ hk2.ne'
    linarith
  have hvP : ⟪P, v⟫_ℝ = ‖P - z‖ * ⟪m, v⟫_ℝ := by
    have hvz : ⟪P - z, v⟫_ℝ = ⟪P, v⟫_ℝ := by
      rw [show z = h • x from rfl, inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero]
    rw [show m = ‖P - z‖⁻¹ • (P - z) from rfl, real_inner_smul_left,
      mul_inv_cancel_left₀ hu_pos.ne', hvz]
  have hfderiv : fderiv ℝ (fun w ↦ ovalProfileLtNegOne κ w P b) x v =
      (κ * h / (1 - κ * ⟪x, m⟫_ℝ)) * ⟪m, v⟫_ℝ := by
    rw [(hasFDerivAt_ovalProfileLtNegOne hκ hP hb₁ hb₂ hcap).fderiv]
    simp only [smul_apply, smul_eq_mul]
    change ((1 - A / s) / (κ ^ 2 - 1)) * κ ^ 2 * ⟪P, v⟫_ℝ = _
    rw [hvP, show ((1 - A / s) / (κ ^ 2 - 1)) * κ ^ 2 * (‖P - z‖ * ⟪m, v⟫_ℝ) =
      ((s - A) * κ ^ 2 * ‖P - z‖) / ((κ ^ 2 - 1) * s) * ⟪m, v⟫_ℝ by
        field_simp [hs_pos.ne', hk2.ne'],
      hs_sub_A, hs_id]
    have hpz_ne : ‖P - z‖ ≠ 0 := hu_pos.ne'
    field_simp [hk2.ne', show κ ≠ 0 by linarith, hpz_ne, h1mk_ne]
  have hx_self : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]
  have hinner_x : ⟪x - κ • m, x⟫_ℝ = 1 - κ * ⟪x, m⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, hx_self, real_inner_comm m x]
  have hinner_v : ⟪x - κ • m, v⟫_ℝ = -κ * ⟪m, v⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, hv, zero_sub]; ring
  change ⟪‖x - κ • m‖⁻¹ • (x - κ • m),
    (fderiv ℝ (fun w ↦ ovalProfileLtNegOne κ w P b) x v) • x + h • v⟫_ℝ = 0
  rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hinner_x, hinner_v, hfderiv]
  have hzero : κ * h / (1 - κ * ⟪x, m⟫_ℝ) * ⟪m, v⟫_ℝ * (1 - κ * ⟪x, m⟫_ℝ) +
      h * (-κ * ⟪m, v⟫_ℝ) = 0 := by field_simp [h1mk_ne]; ring
  rw [hzero, mul_zero]

private lemma strict_cap_of_isSupportingOvalLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx₀ : x₀ ∈ closure Ω) (hP : P ∈ closure D)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    ovalCapThreshold κ P b * ‖P‖ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
  obtain ⟨δ, hδ_pos, hstrict_cap⟩ := strict_cap_of_sub_le_admissibleLtNegOne hadm
  have hP_ne := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P hP).2.2.1
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hbk_le := sub_kappa_norm_le_of_supporting hκ hx₀
    ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 x₀ hx₀).2 hP_ne hsupp
  rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, -⟩
  linarith [hstrict_cap P hP b hb₁ hb₂ hbk_le x₀ hx₀, mul_pos hδ_pos (norm_pos_iff.mpr hP_ne)]

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D` and `IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ`,
for any $x_0 \in \overline{\Omega}$ and supporting oval $\Gamma(P, b)$ ($P \in \overline{D}$),
$z \mapsto h_\kappa(z, P, b)$ is Fréchet differentiable at $x_0$. -/
theorem differentiableAt_supporting_ovalProfileLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx₀ : x₀ ∈ closure Ω) (hP : P ∈ closure D)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    DifferentiableAt ℝ (fun z ↦ ovalProfileLtNegOne κ z P b)
      (x₀ : EuclideanSpace ℝ (Fin n)) := by
  rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, -⟩
  exact differentiableAt_ovalProfileLtNegOne
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
    ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P hP).2.2.1 hb₁ hb₂
    (strict_cap_of_isSupportingOvalLtNegOne hadm hρ hx₀ hP hsupp)

/-- Under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D` and `IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ`,
if $\Gamma(P, b)$ ($P \in \overline{D}$) supports $\mathcal{R}$ at $x_0 \in \overline{\Omega}$,
then $m = \|P - \rho(x_0) x_0\|^{-1} (P - \rho(x_0) x_0)$ and
$\nu_{\mathrm{oval}} = \|x_0 - \kappa m\|^{-1} (x_0 - \kappa m)$ satisfy
`IsSnellRefraction κ x₀ m ν_oval`. -/
theorem isSnellRefraction_of_isSupportingOvalLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx₀ : x₀ ∈ closure Ω) (hP : P ∈ closure D)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    let m := ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      (P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n)))
    let ν_oval := ‖(x₀ : EuclideanSpace ℝ (Fin n)) - κ • m‖⁻¹ •
      ((x₀ : EuclideanSpace ℝ (Fin n)) - κ • m)
    IsSnellRefraction κ (x₀ : EuclideanSpace ℝ (Fin n)) m ν_oval := by
  rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, -, -, hx₀_eq⟩
  simpa [hx₀_eq] using isSnellRefraction_ovalProfileLtNegOne
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1 x₀.2
    ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P hP).2.2.1 hb₁ hb₂
    (strict_cap_of_isSupportingOvalLtNegOne hadm hρ hx₀ hP hsupp).le

/-- At every regular point $x_0 \in \overline{\Omega} \setminus E$ (`refractorSingularSet Ω ρ`) of
a near-field refractor for $\kappa < -1$, `refractorUnitNormal ρ x₀` equals the supporting oval
normal $\|x_0 - \kappa m\|^{-1} (x_0 - \kappa m)$, where
$m = \|P - \rho(x_0) x_0\|^{-1} (P - \rho(x_0) x_0)$. -/
theorem refractorUnitNormal_eq_of_isSupportingOvalLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx₀ : x₀ ∈ closure Ω \ refractorSingularSet Ω ρ) (hP : P ∈ closure D)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    let m := ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      (P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n)))
    refractorUnitNormal ρ x₀ =
      ‖(x₀ : EuclideanSpace ℝ (Fin n)) - κ • m‖⁻¹ •
        ((x₀ : EuclideanSpace ℝ (Fin n)) - κ • m) := by
  dsimp only
  rcases hx₀ with ⟨hx₀_cl, hx₀_nsing⟩
  rw [mem_refractorSingularSet_iff] at hx₀_nsing
  push Not at hx₀_nsing
  obtain ⟨hx₀_int, hρ_diff⟩ := hx₀_nsing hx₀_cl
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hP_ne := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P hP).2.2.1
  have hρ_pos : 0 < ρ x₀ := ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 x₀ hx₀_cl).1
  have hcap_strict := strict_cap_of_isSupportingOvalLtNegOne hadm hρ hx₀_cl hP hsupp
  rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, -, hle_ρ, hx₀_eq⟩
  let u₀ : EuclideanSpace ℝ (Fin n) := x₀
  let L := fderiv ℝ (sphereRadialExt ρ) u₀
  let g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  let N := ρ x₀ • u₀ - g
  have hg_self : ⟪u₀, g⟫_ℝ = 0 := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact fderiv_sphereRadialExt_self hρ_diff
  have hu₀_self : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow]
  have hN_inner : ⟪u₀, N⟫_ℝ = ρ x₀ := by
    rw [show N = ρ x₀ • u₀ - g from rfl, inner_sub_right, real_inner_smul_right,
      hu₀_self, mul_one, hg_self, sub_zero]
  have hN_pos : 0 < ‖N‖ := norm_pos_iff.mpr fun h0 ↦ hρ_pos.ne (by simpa [h0] using hN_inner)
  have hw₁_mem : refractorUnitNormal ρ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [refractorUnitNormal_def, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
  have hw₁_nonneg : 0 ≤ ⟪u₀, refractorUnitNormal ρ x₀⟫_ℝ := by
    rw [refractorUnitNormal_def, real_inner_smul_right]
    change 0 ≤ ‖N‖⁻¹ * ⟪u₀, N⟫_ℝ
    rw [hN_inner]; positivity
  have horth₁ : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪u₀, v⟫_ℝ = 0 → ⟪refractorUnitNormal ρ x₀, (L v) • u₀ + ρ x₀ • v⟫_ℝ = 0 := by
    intro v hv
    rw [refractorUnitNormal_def, real_inner_smul_left]
    change ‖N‖⁻¹ * ⟪N, (L v) • u₀ + ρ x₀ • v⟫_ℝ = 0
    have hNv : ⟪N, v⟫_ℝ = -L v := by
      rw [show N = ρ x₀ • u₀ - g from rfl, inner_sub_left, real_inner_smul_left, hv,
        mul_zero, zero_sub, InnerProductSpace.toDual_symm_apply]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm u₀ N, hN_inner, hNv]
    ring
  have hSnell := isSnellRefraction_of_isSupportingOvalLtNegOne hadm hρ hx₀_cl hP hsupp
  have hH_diff := differentiableAt_ovalProfileLtNegOne hκ hP_ne hb₁ hb₂ hcap_strict
  have horth₂ : ∀ v : EuclideanSpace ℝ (Fin n), ⟪u₀, v⟫_ℝ = 0 →
      ⟪‖u₀ - κ • (‖P - ρ x₀ • u₀‖⁻¹ • (P - ρ x₀ • u₀))‖⁻¹ •
        (u₀ - κ • (‖P - ρ x₀ • u₀‖⁻¹ • (P - ρ x₀ • u₀))),
        (L v) • u₀ + ρ x₀ • v⟫_ℝ = 0 := fun v hv ↦ by
    have hfderiv_eq := fderiv_eq_on_orthocomplement_of_le_on_closure hx₀_int hρ_diff hH_diff
      hx₀_eq.symm hle_ρ hv
    simpa only [← hx₀_eq, hfderiv_eq] using
      inner_ovalNormal_tangent_eq_zero_lt_neg_one hκ x₀.2 hP_ne hb₁ hb₂ hcap_strict v hv
  exact unit_normal_unique_of_tangent_orthogonality x₀.2 hw₁_mem hSnell.normal_mem_sphere
    hw₁_nonneg hSnell.inner_incident_nonneg hρ_pos horth₁ horth₂

/-- At every regular point $x_0 \in \overline{\Omega} \setminus E$ (`refractorSingularSet Ω ρ`) of
a near-field refractor for $\kappa < -1$, `refractedRayDir κ ρ x₀` equals
$\|P - \rho(x_0) x_0\|^{-1} (P - \rho(x_0) x_0)$ for any supporting oval $\Gamma(P, b)$
($P \in \overline{D}$) at $x_0$. -/
theorem refractedRayDir_eq_of_isSupportingOvalLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx₀ : x₀ ∈ closure Ω \ refractorSingularSet Ω ρ) (hP : P ∈ closure D)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    refractedRayDir κ ρ x₀ =
      ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        (P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))) := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hSnell := isSnellRefraction_of_isSupportingOvalLtNegOne hadm hρ hx₀.1 hP hsupp
  rw [refractedRayDir_def, snellRefractedVector_def,
    refractorUnitNormal_eq_of_isSupportingOvalLtNegOne hadm hρ hx₀ hP hsupp]
  exact (hSnell.refracted_eq (by linarith)).symm

/-- At every regular point $x_0 \in \overline{\Omega} \setminus E$ (`refractorSingularSet Ω ρ`) of
a near-field refractor for $\kappa < -1$ under `AdmissibleDomainsLtNegOne κ τ r₀ Ω D`,
`refractorMapLtNegOne κ Ω D ρ x₀` contains at most one target point. -/
theorem subsingleton_refractorMapLtNegOne_of_notMem_singularSet {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx₀ : x₀ ∈ closure Ω \ refractorSingularSet Ω ρ) :
    (refractorMapLtNegOne κ Ω D ρ x₀).Subsingleton := by
  intro P₁ hP₁ P₂ hP₂
  obtain ⟨hP₁_cl, b₁, hsupp₁⟩ := mem_refractorMapLtNegOne_iff.mp hP₁
  obtain ⟨hP₂_cl, b₂, hsupp₂⟩ := mem_refractorMapLtNegOne_iff.mp hP₂
  have hray := (isRayTargetUnique_def Ω D r₀).mp
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hρ_cone := (isNearFieldRefractorLtNegOne_iff.mp hρ).1 x₀ hx₀.1
  let z₀ := ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))
  have hz₀_cone : z₀ ∈ truncatedCone Ω r₀ :=
    mem_truncatedCone_iff.mpr ⟨x₀, hx₀.1, ρ x₀, hρ_cone.1, hρ_cone.2, rfl⟩
  have hm₁ := refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm hρ hx₀ hP₁_cl hsupp₁
  have hm₂ := refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm hρ hx₀ hP₂_cl hsupp₂
  have hSnell₁ := isSnellRefraction_of_isSupportingOvalLtNegOne hadm hρ hx₀.1 hP₁_cl hsupp₁
  have hm_sphere : refractedRayDir κ ρ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    hm₁ ▸ hSnell₁.refracted_mem_sphere
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hP₁_ne := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P₁ hP₁_cl).2.2.1
  have hP₂_ne := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 P₂ hP₂_cl).2.2.1
  rcases isSupportingOvalLtNegOne_iff.mp hsupp₁ with ⟨hb₁₁, hb₁₂, -, -, hx₀_eq₁⟩
  rcases isSupportingOvalLtNegOne_iff.mp hsupp₂ with ⟨hb₂₁, hb₂₂, -, -, hx₀_eq₂⟩
  have hu₁_ne : P₁ - z₀ ≠ 0 := by
    simpa [z₀, hx₀_eq₁] using (ovalProfileLtNegOne_cartesian hκ x₀.2 hP₁_ne hb₁₁ hb₁₂
      (strict_cap_of_isSupportingOvalLtNegOne hadm hρ hx₀.1 hP₁_cl hsupp₁).le).2
  have hu₂_ne : P₂ - z₀ ≠ 0 := by
    simpa [z₀, hx₀_eq₂] using (ovalProfileLtNegOne_cartesian hκ x₀.2 hP₂_ne hb₂₁ hb₂₂
      (strict_cap_of_isSupportingOvalLtNegOne hadm hρ hx₀.1 hP₂_cl hsupp₂).le).2
  have hmem₁ : P₁ ∈ closure D ∩ {w | ∃ t : ℝ, 0 ≤ t ∧ w = z₀ + t • refractedRayDir κ ρ x₀} := by
    refine ⟨hP₁_cl, ‖P₁ - z₀‖, norm_nonneg _, ?_⟩
    rw [hm₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu₁_ne), one_smul, add_sub_cancel]
  have hmem₂ : P₂ ∈ closure D ∩ {w | ∃ t : ℝ, 0 ≤ t ∧ w = z₀ + t • refractedRayDir κ ρ x₀} := by
    refine ⟨hP₂_cl, ‖P₂ - z₀‖, norm_nonneg _, ?_⟩
    rw [hm₂, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu₂_ne), one_smul, add_sub_cancel]
  exact hray z₀ hz₀_cone (refractedRayDir κ ρ x₀) hm_sphere hmem₁ hmem₂

end

end Papers.arxiv_2603_10483
