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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Refracting Ovals for $-1 < \kappa < 0$ and Critical Semi-Hyperboloids for $\kappa = -1$

This module formalizes Section 3.2 (*Case $-1 < \kappa < 0$*), the regular-point unit normal and
Snell refraction bridges for $-1 < \kappa < 0$, and Section 6.3 (*Case $\kappa = -1$*) of Feida
Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of Energy in Negative Refractive
Index Material*, `arXiv:2603.10483v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.10483».infDist_zero_closure_pos_of_admissibleGtNegOne`,
  `Papers.«arxiv-2603.10483».exists_ray_inner_margin_of_admissibleGtNegOne`: domain norm bounds
  and uniform angular margin $\langle x, m \rangle \ge \kappa + \varepsilon$ from
  `AdmissibleDomainsGtNegOne`.
* `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_radicand_eq`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_radicand_pos`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_pos`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_cartesian`,
  `Papers.«arxiv-2603.10483».strictMono_add_kappa_mul_norm_sub`: radicand identity, positivity,
  Cartesian oval equation $h_\kappa(x, P, b) + \kappa \|P - h_\kappa(x, P, b) x\| = b$, and
  strict monotonicity of $r \mapsto r + \kappa \|P - r x\|$ when $-1 < \kappa < 0$.
* `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_ge_min`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_eq_min`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_le_max`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_eq_max`,
  `Papers.«arxiv-2603.10483».norm_sub_ovalProfileGtNegOne_ge_min`,
  `Papers.«arxiv-2603.10483».norm_sub_ovalProfileGtNegOne_eq_min`,
  `Papers.«arxiv-2603.10483».norm_sub_ovalProfileGtNegOne_le_max`,
  `Papers.«arxiv-2603.10483».norm_sub_ovalProfileGtNegOne_eq_max`,
  `Papers.«arxiv-2603.10483».counterexample_lem3_3_d`,
  `Papers.«arxiv-2603.10483».lt_inner_of_isSupportingOvalGtNegOne`: sharp radial and focal
  distance bounds, attainment equalities, full-sphere counterexample, and automatic cap inclusion
  $\langle x, P \rangle > b$ on $\mathcal{O}(P, b)$.
* `Papers.«arxiv-2603.10483».exists_lipschitzOnWith_of_admissibleGtNegOne`,
  `Papers.«arxiv-2603.10483».measure_refractorSingularSet_eq_zero_of_gt_neg_one`: uniform
  Lipschitz regularity and spherical nullity of `refractorSingularSet` for $-1 < \kappa < 0$.
* `Papers.«arxiv-2603.10483».iUnion_refractorMapGtNegOne_subset`,
  `Papers.«arxiv-2603.10483».iUnion_refractorMapGtNegOne_eq_closure`,
  `Papers.«arxiv-2603.10483».traceMapGtNegOne_closure_eq`: image and preimage identities
  $\mathcal{N}_{\mathcal{R}}(\overline{\Omega}) = \overline{D}$ and
  $\mathcal{T}_{\mathcal{R}}(\overline{D}) = \overline{\Omega}$.
* `Papers.«arxiv-2603.10483».differentiableAt_ovalProfileGtNegOne`,
  `Papers.«arxiv-2603.10483».ovalProfileGtNegOne_snell_and_tangent_orthogonality`,
  `Papers.«arxiv-2603.10483».regularPoint_snell_and_normal_of_gt_neg_one`,
  `Papers.«arxiv-2603.10483».subsingleton_refractorMapGtNegOne_of_notMem_singularSet`: ambient
  differentiability, canonical unit normal, Snell refraction, and single-valuedness outside the
  singular set.
* `Papers.«arxiv-2603.10483».semiHyperboloidProfile_pos`,
  `Papers.«arxiv-2603.10483».semiHyperboloidProfile_cartesian`,
  `Papers.«arxiv-2603.10483».exists_lipschitzOnWith_of_admissibleEqNegOne`,
  `Papers.«arxiv-2603.10483».counterexample_lem6_7`: critical $\kappa = -1$ semi-hyperboloid
  equation, repaired uniform Lipschitz theorem, and counterexample to `Lemma 6.7`.

## Source correspondence

* `Section 3.2`, `Definition 3.3`, `Lemma 3.3`:
  `ovalProfileGtNegOne_cartesian`, `ovalProfileGtNegOne_ge_min`, `ovalProfileGtNegOne_eq_min`,
  `ovalProfileGtNegOne_le_max`, `ovalProfileGtNegOne_eq_max`,
  `norm_sub_ovalProfileGtNegOne_ge_min`, `norm_sub_ovalProfileGtNegOne_eq_min`,
  `norm_sub_ovalProfileGtNegOne_le_max`, `norm_sub_ovalProfileGtNegOne_eq_max`,
  `counterexample_lem3_3_d`, `lt_inner_of_isSupportingOvalGtNegOne`.
* `Lemma 3.4`: `exists_lipschitzOnWith_of_admissibleGtNegOne`,
  `measure_refractorSingularSet_eq_zero_of_gt_neg_one`.
* `Definition 3.4`, `Remark 3.2`: `iUnion_refractorMapGtNegOne_subset`,
  `iUnion_refractorMapGtNegOne_eq_closure`, `traceMapGtNegOne_closure_eq`.
* `Remark 3.3`, `Remark 4.3`, `Proposition 4.2`:
  `ovalProfileGtNegOne_snell_and_tangent_orthogonality`,
  `regularPoint_snell_and_normal_of_gt_neg_one`,
  `subsingleton_refractorMapGtNegOne_of_notMem_singularSet`.
* `Section 6.3`, `Definition 6.1`, `Lemma 6.7`:
  `semiHyperboloidProfile_pos`, `semiHyperboloidProfile_cartesian`,
  `exists_lipschitzOnWith_of_admissibleEqNegOne`, `counterexample_lem6_7`.

## Formalization notes

* In `Lemma 3.3(d)` (`arXiv:2603.10483v1`), the upper bound
  $\|P - h_\kappa(x, P, b) x\| \le \sqrt{\|P\|^2 - b^2} / \sqrt{1 - \kappa^2}$ is stated over all
  $x \in S^{n-1}$ rather than on the refracting oval cap $\{x \in S^{n-1} : \langle x, P \rangle
  \ge b\}$ (`counterexample_lem3_3_d`); restricting to $b \le \langle x, P \rangle$ yields the sharp
  maximum and boundary attainment (`norm_sub_ovalProfileGtNegOne_le_max`,
  `norm_sub_ovalProfileGtNegOne_eq_max`).
* In `Lemma 6.7` (`arXiv:2603.10483v1`), $|b - \langle x, P \rangle|^{-1}$ is bounded above
  by $|b - \|P\||^{-1}$, reversing the inequality since $0 < \langle x, P \rangle - b \le
  \|P\| - b$. Theorem `counterexample_lem6_7` gives a concrete admissible semi-hyperboloid
  refractor in $\mathbb{R}^2$ refuting $\frac{1}{2} |(b + \|P\|)\|P\| / (b - \|P\|)|$, and
  `exists_lipschitzOnWith_of_admissibleEqNegOne` establishes the repaired uniform Lipschitz bound.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Domain norm bounds and angular margin for $-1 < \kappa < 0$ -/

private lemma compact_closure_norm_bounds {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact (closure D)) (hne : (closure D).Nonempty)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D) :
    0 < Metric.infDist 0 (closure D) ∧
      Metric.infDist 0 (closure D) = sInf (norm '' closure D) ∧
      ∀ P ∈ closure D,
        Metric.infDist 0 (closure D) ≤ ‖P‖ ∧ ‖P‖ ≤ sSup (norm '' closure D) ∧ P ≠ 0 := by
  have hpos : 0 < Metric.infDist 0 (closure D) :=
    (isClosed_closure.notMem_iff_infDist_pos hne).mp h0
  have heq : Metric.infDist 0 (closure D) = sInf (norm '' closure D) := by
    rw [Metric.infDist_eq_iInf, sInf_image']
    congr 1; ext P; exact dist_zero_left P.1
  have hbdd : BddAbove (norm '' closure D) := (hcomp.image continuous_norm).bddAbove
  refine ⟨hpos, heq, fun P hP ↦ ⟨?_, le_csSup hbdd ⟨P, hP, rfl⟩, fun hP0 ↦ h0 (hP0 ▸ hP)⟩⟩
  simpa only [dist_zero_left] using
    Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) hP

private lemma r0_mul_lt_tau_norm {κ τ r₀ d p : ℝ}
    (hκ₀ : κ < 0) (hτ₀ : 0 < τ) (hr₀ : r₀ < τ / (1 - κ) * d) (hdp : d ≤ p) :
    (1 - κ) * r₀ < τ * p := by
  have h1 : r₀ < τ / (1 - κ) * p :=
    hr₀.trans_le (mul_le_mul_of_nonneg_left hdp (div_nonneg hτ₀.le (by linarith)))
  have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1 - κ)
  rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 - κ ≠ 0)] at h2

/-- Under `AdmissibleDomainsGtNegOne κ τ r₀ Ω D`, $\mathrm{dist}(0, \overline{D}) > 0$ equals
$\inf_{P \in \overline{D}} \|P\|$, and every $P \in \overline{D}$ satisfies
$\mathrm{dist}(0, \overline{D}) \le \|P\| \le \sup_{Q \in \overline{D}} \|Q\|$, $P \ne 0$, and
$r_0 < \|P\|$. -/
theorem infDist_zero_closure_pos_of_admissibleGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D) :
    0 < Metric.infDist 0 (closure D) ∧
      Metric.infDist 0 (closure D) = sInf (norm '' closure D) ∧
      ∀ P ∈ closure D,
        Metric.infDist 0 (closure D) ≤ ‖P‖ ∧ ‖P‖ ≤ sSup (norm '' closure D) ∧
          P ≠ 0 ∧ r₀ < ‖P‖ := by
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, _, hκ₀, _, _, _, hcomp, hne, h0, hτ₀, hτ₁, _, _, hr₀_lt, _⟩
  obtain ⟨hpos, heq, hP_bounds⟩ := compact_closure_norm_bounds hcomp hne h0
  refine ⟨hpos, heq, fun P hP ↦ ?_⟩
  obtain ⟨hmin, hmax, hne0⟩ := hP_bounds P hP
  have hmul := r0_mul_lt_tau_norm hκ₀ hτ₀ hr₀_lt hmin
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hpos hmin
  exact ⟨hmin, hmax, hne0, by nlinarith⟩

/-- Under `AdmissibleDomainsGtNegOne κ τ r₀ Ω D`, there exists $\varepsilon > 0$ with
$\kappa + \varepsilon \le 1$ such that for all $x \in \overline{\Omega}$, $P \in \overline{D}$,
and $0 < r \le r_0$, $P - r x \ne 0$ and $\kappa + \varepsilon \le \langle x, \|P - r x\|^{-1}
(P - r x) \rangle$. -/
theorem exists_ray_inner_margin_of_admissibleGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D) :
    ∃ ε : ℝ, 0 < ε ∧ κ + ε ≤ 1 ∧
      ∀ x ∈ closure Ω, ∀ P ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        P - r • (x : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
          κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
            ‖P - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              (P - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, _, hκ₀, _, _, _, _, _, _, hτ₀, _, hang, _, hr₀_lt, _⟩
  refine ⟨-κ, by linarith, by linarith, fun x hx P hP r hr_pos hr_le ↦ ?_⟩
  obtain ⟨hd_le, _, _, hr₀_lt_P⟩ := hP_bounds P hP
  have hx_norm : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hsub_ne : P - r • x.1 ≠ 0 := fun hzero ↦ by
    have hn : ‖P‖ = r := by
      rw [sub_eq_zero.mp hzero, norm_smul, hx_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
    linarith
  have hmul := r0_mul_lt_tau_norm hκ₀ hτ₀ hr₀_lt hd_le
  have hr_lt_τP : r < τ * ‖P‖ := by nlinarith
  have hinner_pos : 0 < ⟪x.1, P - r • x.1⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, one_pow,
      mul_one]
    have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hdist_pos hd_le
    nlinarith [hang x hx P hP]
  exact ⟨hsub_ne, by
    rw [add_neg_cancel, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hinner_pos.le⟩

/-! ### Section 2: Cartesian oval equation, profile bounds, and cap inclusion -/

/-- Algebraic factorization of the radicand in `ovalProfileGtNegOne`:
$$(b - \kappa^2 \langle x, P \rangle)^2 - (1 - \kappa^2)(b^2 - \kappa^2 \|P\|^2)
  = \kappa^2 \bigl((\langle x, P \rangle - b)^2 + (1 - \kappa^2)(\|P\|^2 - \langle x, P \rangle^2)
    \bigr).$$ -/
theorem ovalProfileGtNegOne_radicand_eq {n : ℕ} (κ : ℝ)
    (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) =
      κ ^ 2 * ((⟪x, P⟫_ℝ - b) ^ 2 + (1 - κ ^ 2) * (‖P‖ ^ 2 - ⟪x, P⟫_ℝ ^ 2)) := by
  ring

private lemma inner_sq_le_norm_sq_of_mem_sphere {n : ℕ} {x P : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪x, P⟫_ℝ ^ 2 ≤ ‖P‖ ^ 2 ∧ -‖P‖ ≤ ⟪x, P⟫_ℝ ∧ ⟪x, P⟫_ℝ ≤ ‖P‖ := by
  have habs : |⟪x, P⟫_ℝ| ≤ ‖P‖ := by
    simpa [mem_sphere_zero_iff_norm.mp hx] using abs_real_inner_le_norm x P
  exact ⟨sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg P)]),
    neg_le_of_abs_le habs, le_of_abs_le habs⟩

private lemma b_sq_lt_norm_sq {n : ℕ} {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hb₁ : -‖P‖ < b) (hb₂ : b < ‖P‖) : b ^ 2 < ‖P‖ ^ 2 :=
  sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg P)]; exact abs_lt.mpr ⟨hb₁, hb₂⟩)

/-- For $-1 < \kappa < 0$, $\kappa \|P\| < b < \|P\|$, and $x \in S^{n-1}$, the radicand of
`ovalProfileGtNegOne κ x P b` is strictly positive. -/
theorem ovalProfileGtNegOne_radicand_pos {n : ℕ} {κ : ℝ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < (b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) := by
  rw [ovalProfileGtNegOne_radicand_eq]
  obtain ⟨ht_sq, _, _⟩ := inner_sq_le_norm_sq_of_mem_sphere hx
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hb_sq : b ^ 2 < ‖P‖ ^ 2 := b_sq_lt_norm_sq (by nlinarith) hb₂
  have h1_sub : 0 < 1 - κ ^ 2 := by nlinarith
  refine mul_pos (sq_pos_of_ne_zero hκ₀.ne) ?_
  by_cases htb : ⟪x, P⟫_ℝ = b
  · rw [htb, sub_self, zero_pow two_ne_zero, zero_add]; exact mul_pos h1_sub (by linarith)
  · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr htb),
      mul_nonneg h1_sub.le (sub_nonneg.mpr ht_sq)]

private lemma ovalProfileGtNegOne_quad {n : ℕ} {κ : ℝ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (1 - κ ^ 2) * ovalProfileGtNegOne κ x P b - (b - κ ^ 2 * ⟪x, P⟫_ℝ) =
      Real.sqrt ((b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)) ∧
    (1 - κ ^ 2) * ovalProfileGtNegOne κ x P b ^ 2 -
      2 * (b - κ ^ 2 * ⟪x, P⟫_ℝ) * ovalProfileGtNegOne κ x P b +
      (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) = 0 ∧
    b < ovalProfileGtNegOne κ x P b := by
  have h1_sub : 0 < 1 - κ ^ 2 := by nlinarith
  set Δ := (b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)
  have hΔ_pos : 0 < Δ := ovalProfileGtNegOne_radicand_pos hκ₁ hκ₀ hb₁ hb₂ hx
  have hlin : (1 - κ ^ 2) * ovalProfileGtNegOne κ x P b - (b - κ ^ 2 * ⟪x, P⟫_ℝ) =
      Real.sqrt Δ := by rw [ovalProfileGtNegOne_def, mul_div_cancel₀ _ h1_sub.ne']; ring
  have hsq : ((1 - κ ^ 2) * ovalProfileGtNegOne κ x P b - (b - κ ^ 2 * ⟪x, P⟫_ℝ)) ^ 2 = Δ := by
    rw [hlin, Real.sq_sqrt hΔ_pos.le]
  have hquad : (1 - κ ^ 2) * ovalProfileGtNegOne κ x P b ^ 2 -
      2 * (b - κ ^ 2 * ⟪x, P⟫_ℝ) * ovalProfileGtNegOne κ x P b +
      (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left h1_sub.ne' (b := _)
    dsimp [Δ] at hsq; linear_combination hsq
  obtain ⟨ht_sq, _, _⟩ := inner_sq_le_norm_sq_of_mem_sphere hx
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hb_sq : b ^ 2 < ‖P‖ ^ 2 := b_sq_lt_norm_sq (by nlinarith) hb₂
  have hlt_sq : (κ ^ 2 * (⟪x, P⟫_ℝ - b)) ^ 2 < Δ := by
    have hident : Δ - (κ ^ 2 * (⟪x, P⟫_ℝ - b)) ^ 2 =
        κ ^ 2 * (1 - κ ^ 2) * ((⟪x, P⟫_ℝ - b) ^ 2 + (‖P‖ ^ 2 - ⟪x, P⟫_ℝ ^ 2)) := by
      dsimp [Δ]; ring
    have hpos_in : 0 < (⟪x, P⟫_ℝ - b) ^ 2 + (‖P‖ ^ 2 - ⟪x, P⟫_ℝ ^ 2) := by
      by_cases htb : ⟪x, P⟫_ℝ = b
      · rw [htb]; linarith
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr htb)]
    linarith [mul_pos (mul_pos (sq_pos_of_ne_zero hκ₀.ne) h1_sub) hpos_in]
  have hlt_sqrt : κ ^ 2 * (⟪x, P⟫_ℝ - b) < Real.sqrt Δ :=
    (le_abs_self _).trans_lt ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq)
  have hb_lt : b < ovalProfileGtNegOne κ x P b :=
    sub_pos.mp (pos_of_mul_pos_right (by linarith [hlin, hlt_sqrt]) h1_sub.le)
  exact ⟨hlin, hquad, hb_lt⟩

/-- Attainment of the minimum of `ovalProfileGtNegOne` on $S^{n-1}$ at $\|P\|^{-1} P$. -/
theorem ovalProfileGtNegOne_eq_min {n : ℕ} {κ : ℝ} {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    ovalProfileGtNegOne κ (‖P‖⁻¹ • P) P b = (b - κ * ‖P‖) / (1 - κ) := by
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hinner : ⟪‖P‖⁻¹ • P, P⟫_ℝ = ‖P‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hP_pos.ne']
  rw [ovalProfileGtNegOne_def, hinner]
  have hrad : (b - κ ^ 2 * ‖P‖) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) =
      (-κ * (‖P‖ - b)) ^ 2 := by ring
  have h1 : 1 - κ ≠ 0 := by linarith
  have h2 : 1 - κ ^ 2 ≠ 0 := by nlinarith
  rw [hrad, Real.sqrt_sq (by nlinarith)]; field_simp [h1, h2]; ring

/-- Attainment of the maximum of `ovalProfileGtNegOne` on $S^{n-1}$ at $-\|P\|^{-1} P$. -/
theorem ovalProfileGtNegOne_eq_max {n : ℕ} {κ : ℝ} {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    ovalProfileGtNegOne κ (-(‖P‖⁻¹ • P)) P b = (b - κ * ‖P‖) / (1 + κ) := by
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hinner : ⟪-(‖P‖⁻¹ • P), P⟫_ℝ = -‖P‖ := by
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hP_pos.ne']
  rw [ovalProfileGtNegOne_def, hinner]
  have hrad : (b - κ ^ 2 * (-‖P‖)) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) =
      (-κ * (‖P‖ + b)) ^ 2 := by ring
  have hb_sum : 0 < ‖P‖ + b := by nlinarith
  have h1 : 1 + κ ≠ 0 := by linarith
  have h2 : 1 - κ ^ 2 ≠ 0 := by nlinarith
  rw [hrad, Real.sqrt_sq (mul_nonneg (by linarith) hb_sum.le)]; field_simp [h1, h2]; ring

private def ovalScalar (κ p b t : ℝ) : ℝ :=
  ((b - κ ^ 2 * t) + Real.sqrt ((b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * p ^ 2))) /
    (1 - κ ^ 2)

private lemma ovalScalar_pos_and_quad {κ p b t : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * p < b) (hb₂ : b < p) (ht_sq : t ^ 2 ≤ p ^ 2) :
    0 < (b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * p ^ 2) ∧
    (b - κ * p) / (1 - κ) ≤ ovalScalar κ p b t ∧
    0 < ovalScalar κ p b t ∧
    (1 - κ ^ 2) * ovalScalar κ p b t - (b - κ ^ 2 * t) =
      Real.sqrt ((b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * p ^ 2)) ∧
    (1 - κ ^ 2) * ovalScalar κ p b t ^ 2 - 2 * (b - κ ^ 2 * t) * ovalScalar κ p b t +
      (b ^ 2 - κ ^ 2 * p ^ 2) = 0 := by
  have hp_pos : 0 < p := by nlinarith
  have h1_sub : 0 < 1 - κ ^ 2 := by nlinarith
  have ht_le : t ≤ p := le_of_abs_le (by rwa [← abs_of_pos hp_pos, ← sq_le_sq])
  have hb_sq : b ^ 2 < p ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hp_pos]; exact abs_lt.mpr ⟨by nlinarith, hb₂⟩)
  set Δ := (b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * p ^ 2)
  have hΔ_eq : Δ = κ ^ 2 * ((t - b) ^ 2 + (1 - κ ^ 2) * (p ^ 2 - t ^ 2)) := by dsimp [Δ]; ring
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq]; refine mul_pos (sq_pos_of_ne_zero hκ₀.ne) ?_
    by_cases htb : t = b
    · rw [htb, sub_self, zero_pow two_ne_zero, zero_add]; exact mul_pos h1_sub (by linarith)
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr htb),
        mul_nonneg h1_sub.le (sub_nonneg.mpr ht_sq)]
  set R := -κ * ((1 + κ) * p - b - κ * t)
  have hsq_le : R ^ 2 ≤ Δ := by
    have hdiff : Δ - R ^ 2 = 2 * κ ^ 2 * (1 + κ) * (p - t) * (b - κ * p) := by dsimp [Δ, R]; ring
    have hnn : 0 ≤ 2 * κ ^ 2 * (1 + κ) * (p - t) * (b - κ * p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg κ))
        (by linarith)) (by linarith)) (by linarith)
    linarith
  have hR_le : R ≤ Real.sqrt Δ :=
    (le_abs_self R).trans ((Real.sqrt_sq_eq_abs R).symm ▸ Real.sqrt_le_sqrt hsq_le)
  have hmin : (b - κ * p) / (1 - κ) ≤ ovalScalar κ p b t := by
    dsimp [ovalScalar]; rw [div_le_div_iff₀ (by linarith) h1_sub]; nlinarith
  have hpos : 0 < ovalScalar κ p b t := (div_pos (by linarith) (by linarith)).trans_le hmin
  have hlin : (1 - κ ^ 2) * ovalScalar κ p b t - (b - κ ^ 2 * t) = Real.sqrt Δ := by
    dsimp [ovalScalar]; rw [mul_div_cancel₀ _ h1_sub.ne']; ring
  have hsq : ((1 - κ ^ 2) * ovalScalar κ p b t - (b - κ ^ 2 * t)) ^ 2 = Δ := by
    rw [hlin, Real.sq_sqrt hΔ_pos.le]
  have hquad : (1 - κ ^ 2) * ovalScalar κ p b t ^ 2 - 2 * (b - κ ^ 2 * t) * ovalScalar κ p b t +
      (b ^ 2 - κ ^ 2 * p ^ 2) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left h1_sub.ne' (b := _)
    dsimp [Δ] at hsq; linear_combination hsq
  exact ⟨hΔ_pos, hmin, hpos, hlin, hquad⟩

private lemma ovalScalar_anti {κ p b t₁ t₂ : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * p < b) (hb₂ : b < p)
    (ht₁ : t₁ ^ 2 ≤ p ^ 2) (ht₂ : t₂ ^ 2 ≤ p ^ 2) (hle : t₁ ≤ t₂) :
    ovalScalar κ p b t₂ ≤ ovalScalar κ p b t₁ := by
  obtain ⟨hΔ₁, _, hh₁, hlin₁, hquad₁⟩ := ovalScalar_pos_and_quad hκ₁ hκ₀ hb₁ hb₂ ht₁
  obtain ⟨hΔ₂, _, _, hlin₂, hquad₂⟩ := ovalScalar_pos_and_quad hκ₁ hκ₀ hb₁ hb₂ ht₂
  have hident : (ovalScalar κ p b t₁ - ovalScalar κ p b t₂) *
      (Real.sqrt ((b - κ ^ 2 * t₂) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * p ^ 2)) +
        Real.sqrt ((b - κ ^ 2 * t₁) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * p ^ 2)) +
        κ ^ 2 * (t₂ - t₁)) =
      2 * κ ^ 2 * ovalScalar κ p b t₁ * (t₂ - t₁) := by
    rw [← hlin₂, ← hlin₁]; linear_combination hquad₁ - hquad₂
  have hrhs : 0 ≤ 2 * κ ^ 2 * ovalScalar κ p b t₁ * (t₂ - t₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg κ)) hh₁.le) (by linarith)
  rw [← hident] at hrhs
  have hden : 0 < _ + _ + κ ^ 2 * (t₂ - t₁) :=
    add_pos_of_pos_of_nonneg (add_pos (Real.sqrt_pos.mpr hΔ₂) (Real.sqrt_pos.mpr hΔ₁))
      (mul_nonneg (sq_nonneg κ) (by linarith))
  linarith [nonneg_of_mul_nonneg_left hrhs hden]

private lemma ovalProfileGtNegOne_eq_ovalScalar {n : ℕ} (κ : ℝ)
    (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ovalProfileGtNegOne κ x P b = ovalScalar κ ‖P‖ b ⟪x, P⟫_ℝ := by
  rw [ovalProfileGtNegOne_def]; rfl

/-- Strict positivity $0 < h_\kappa(x, P, b)$ on $S^{n-1}$ when $-1 < \kappa < 0$ and
$\kappa \|P\| < b < \|P\|$. -/
theorem ovalProfileGtNegOne_pos {n : ℕ} {κ : ℝ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ovalProfileGtNegOne κ x P b := by
  rw [ovalProfileGtNegOne_eq_ovalScalar]
  exact (ovalScalar_pos_and_quad hκ₁ hκ₀ hb₁ hb₂ (inner_sq_le_norm_sq_of_mem_sphere hx).1).2.2.1

private lemma ovalProfileGtNegOne_diff_mul {n : ℕ} {κ : ℝ}
    {x₁ x₂ P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx₁ : x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hx₂ : x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let Δ₁ := (b - κ ^ 2 * ⟪x₁, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)
    let Δ₂ := (b - κ ^ 2 * ⟪x₂, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)
    (ovalProfileGtNegOne κ x₁ P b - ovalProfileGtNegOne κ x₂ P b) *
        (Real.sqrt Δ₂ + Real.sqrt Δ₁ + κ ^ 2 * (⟪x₂, P⟫_ℝ - ⟪x₁, P⟫_ℝ)) =
      2 * κ ^ 2 * ovalProfileGtNegOne κ x₁ P b * (⟪x₂, P⟫_ℝ - ⟪x₁, P⟫_ℝ) := by
  obtain ⟨hlin₁, hquad₁, _⟩ := ovalProfileGtNegOne_quad hκ₁ hκ₀ hb₁ hb₂ hx₁
  obtain ⟨hlin₂, hquad₂, _⟩ := ovalProfileGtNegOne_quad hκ₁ hκ₀ hb₁ hb₂ hx₂
  dsimp only; rw [← hlin₂, ← hlin₁]; linear_combination hquad₁ - hquad₂

private lemma ovalProfileGtNegOne_anti_inner {n : ℕ} {κ : ℝ}
    {x₁ x₂ P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx₁ : x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hx₂ : x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (ht : ⟪x₁, P⟫_ℝ ≤ ⟪x₂, P⟫_ℝ) :
    ovalProfileGtNegOne κ x₂ P b ≤ ovalProfileGtNegOne κ x₁ P b := by
  rw [ovalProfileGtNegOne_eq_ovalScalar, ovalProfileGtNegOne_eq_ovalScalar]
  exact ovalScalar_anti hκ₁ hκ₀ hb₁ hb₂ (inner_sq_le_norm_sq_of_mem_sphere hx₁).1
    (inner_sq_le_norm_sq_of_mem_sphere hx₂).1 ht

/-- Global lower bound $(b - \kappa \|P\|) / (1 - \kappa) \le h_\kappa(x, P, b)$ over $S^{n-1}$
when $-1 < \kappa < 0$ and $\kappa \|P\| < b < \|P\|$. -/
theorem ovalProfileGtNegOne_ge_min {n : ℕ} {κ : ℝ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (b - κ * ‖P‖) / (1 - κ) ≤ ovalProfileGtNegOne κ x P b := by
  rw [ovalProfileGtNegOne_eq_ovalScalar]
  exact (ovalScalar_pos_and_quad hκ₁ hκ₀ hb₁ hb₂ (inner_sq_le_norm_sq_of_mem_sphere hx).1).2.1

/-- Global upper bound $h_\kappa(x, P, b) \le (b - \kappa \|P\|) / (1 + \kappa)$ over $S^{n-1}$
when $-1 < \kappa < 0$ and $\kappa \|P\| < b < \|P\|$. -/
theorem ovalProfileGtNegOne_le_max {n : ℕ} {κ : ℝ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ovalProfileGtNegOne κ x P b ≤ (b - κ * ‖P‖) / (1 + κ) := by
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hu : -(‖P‖⁻¹ • P) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le), inv_mul_cancel₀ hP_pos.ne']
  have hinner : ⟪-(‖P‖⁻¹ • P), P⟫_ℝ = -‖P‖ := by
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hP_pos.ne']
  rw [← ovalProfileGtNegOne_eq_max hκ₁ hκ₀ hb₁ hb₂]
  exact ovalProfileGtNegOne_anti_inner hκ₁ hκ₀ hb₁ hb₂ hu hx
    (hinner.le.trans (inner_sq_le_norm_sq_of_mem_sphere hx).2.1)

/-- Cartesian equation of the refracting oval $\mathcal{O}(P, b)$ for $-1 < \kappa < 0$: when
$\kappa \|P\| < b < \|P\|$ and $x \in S^{n-1}$, $h_\kappa(x, P, b) + \kappa \|P -
h_\kappa(x, P, b) x\| = b$. -/
theorem ovalProfileGtNegOne_cartesian {n : ℕ} {κ : ℝ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ovalProfileGtNegOne κ x P b + κ * ‖P - ovalProfileGtNegOne κ x P b • x‖ = b := by
  obtain ⟨_, hquad, hb_lt⟩ := ovalProfileGtNegOne_quad hκ₁ hκ₀ hb₁ hb₂ hx
  set h := ovalProfileGtNegOne κ x P b
  have hpx : ⟪P, x⟫_ℝ = ⟪x, P⟫_ℝ := real_inner_comm x P
  have hnorm_sq : ‖P - h • x‖ ^ 2 = ‖P‖ ^ 2 - 2 * h * ⟪x, P⟫_ℝ + h ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hx, mul_one,
      sq_abs, real_inner_smul_right, hpx]; ring
  have hsq_eq : (-κ * ‖P - h • x‖) ^ 2 = (h - b) ^ 2 := by
    rw [mul_pow, neg_sq, hnorm_sq]; linear_combination -hquad
  have heq : -κ * ‖P - h • x‖ = h - b := by
    rw [← Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg _)),
      ← Real.sqrt_sq (by linarith : 0 ≤ h - b), hsq_eq]
  linarith

/-- For $-1 < \kappa < 0$ and $x \in S^{n-1}$, $r \mapsto r + \kappa \|P - r x\|$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_add_kappa_mul_norm_sub {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₀ : κ < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) : StrictMono (fun r : ℝ ↦ r + κ * ‖P - r • x‖) := by
  intro r₁ r₂ hr
  have hdiff : ‖P - r₂ • x‖ - ‖P - r₁ • x‖ ≤ r₂ - r₁ := by
    calc
      ‖P - r₂ • x‖ - ‖P - r₁ • x‖ ≤ ‖(P - r₂ • x) - (P - r₁ • x)‖ := norm_sub_norm_le _ _
      _ = ‖(r₁ - r₂) • x‖ := by congr 1; module
      _ = r₂ - r₁ := by
        rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hx, mul_one, abs_sub_comm,
          abs_of_pos (sub_pos.mpr hr)]
  linarith [mul_le_mul_of_nonpos_left hdiff hκ₀.le,
    mul_pos (by linarith : 0 < 1 + κ) (sub_pos.mpr hr)]

/-- Lower bound $(\|P\| - b) / (1 - \kappa) \le \|P - h_\kappa(x, P, b) x\|$ over $S^{n-1}$ when
$-1 < \kappa < 0$ and $\kappa \|P\| < b < \|P\|$. -/
theorem norm_sub_ovalProfileGtNegOne_ge_min {n : ℕ} {κ : ℝ}
    {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (‖P‖ - b) / (1 - κ) ≤ ‖P - ovalProfileGtNegOne κ x P b • x‖ := by
  have hcart := ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ hx
  have hmin := ovalProfileGtNegOne_ge_min hκ₁ hκ₀ hb₁ hb₂ hx
  have h1 : 1 - κ ≠ 0 := by linarith
  have hdiv : (b - κ * ‖P‖) / (1 - κ) - b = -κ * ((‖P‖ - b) / (1 - κ)) := by field_simp [h1]; ring
  exact le_of_mul_le_mul_left (a := -κ) (by linarith) (by linarith)

/-- Upper bound $\|P - h_\kappa(x, P, b) x\| \le \sqrt{\|P\|^2 - b^2} / \sqrt{1 - \kappa^2}$ on the
oval cap $b \le \langle x, P \rangle$ when $-1 < \kappa < 0$ and $\kappa \|P\| < b < \|P\|$. -/
theorem norm_sub_ovalProfileGtNegOne_le_max {n : ℕ} {κ : ℝ}
    {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hcap : b ≤ ⟪x, P⟫_ℝ) :
    ‖P - ovalProfileGtNegOne κ x P b • x‖ ≤
      Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) := by
  have hcart := ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ hx
  have h1_sub : 0 < 1 - κ ^ 2 := by nlinarith
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hb_sq : b ^ 2 < ‖P‖ ^ 2 := b_sq_lt_norm_sq (by nlinarith) hb₂
  have hle_b : ovalProfileGtNegOne κ x P b ≤ ovalScalar κ ‖P‖ b b := by
    rw [ovalProfileGtNegOne_eq_ovalScalar]
    exact ovalScalar_anti hκ₁ hκ₀ hb₁ hb₂ hb_sq.le (inner_sq_le_norm_sq_of_mem_sphere hx).1 hcap
  have hval_b : ovalScalar κ ‖P‖ b b =
      b - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2)) := by
    dsimp [ovalScalar]
    have hrad_b : (b - κ ^ 2 * b) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) =
        (1 - κ ^ 2) * ((-κ) ^ 2 * (‖P‖ ^ 2 - b ^ 2)) := by ring
    rw [hrad_b, Real.sqrt_mul h1_sub.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith : 0 ≤ -κ), div_eq_iff h1_sub.ne']
    have hsq1 : Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2) = 1 - κ ^ 2 :=
      Real.mul_self_sqrt h1_sub.le
    have hdiv : Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) * (1 - κ ^ 2) =
        Real.sqrt (‖P‖ ^ 2 - b ^ 2) * Real.sqrt (1 - κ ^ 2) := by
      calc
        Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) * (1 - κ ^ 2)
          = Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) *
              (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) := by rw [hsq1]
        _ = Real.sqrt (‖P‖ ^ 2 - b ^ 2) * Real.sqrt (1 - κ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1_sub).ne']
    calc
      b - κ ^ 2 * b + Real.sqrt (1 - κ ^ 2) * (-κ * Real.sqrt (‖P‖ ^ 2 - b ^ 2))
        = b * (1 - κ ^ 2) - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) * Real.sqrt (1 - κ ^ 2)) := by ring
      _ = b * (1 - κ ^ 2) - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) *
            (1 - κ ^ 2)) := by rw [← hdiv]
      _ = (b - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2))) * (1 - κ ^ 2) := by
          ring
  exact le_of_mul_le_mul_left (a := -κ) (by linarith) (by linarith)

/-- Attainment of the minimum of $\|P - h_\kappa(x, P, b) x\|$ on $S^{n-1}$ at $\|P\|^{-1} P$
(`Lemma 3.3(c)`). -/
theorem norm_sub_ovalProfileGtNegOne_eq_min {n : ℕ} {κ : ℝ} {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖) :
    ‖P - ovalProfileGtNegOne κ (‖P‖⁻¹ • P) P b • (‖P‖⁻¹ • P)‖ =
      (‖P‖ - b) / (1 - κ) := by
  have hP_pos : 0 < ‖P‖ := by nlinarith
  have hx : (‖P‖⁻¹ • P) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le),
      inv_mul_cancel₀ hP_pos.ne']
  have hcart := ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ hx
  rw [ovalProfileGtNegOne_eq_min hκ₁ hκ₀ hb₁ hb₂] at hcart
  have h1 : 1 - κ ≠ 0 := by linarith
  have hmul : (1 - κ) * ‖P - ovalProfileGtNegOne κ (‖P‖⁻¹ • P) P b • (‖P‖⁻¹ • P)‖ =
      (1 - κ) * ((‖P‖ - b) / (1 - κ)) := by
    rw [ovalProfileGtNegOne_eq_min hκ₁ hκ₀ hb₁ hb₂, mul_div_cancel₀ _ h1]
    have h1' : (b - κ * ‖P‖) / (1 - κ) * (1 - κ) = b - κ * ‖P‖ := div_mul_cancel₀ _ h1
    have hκ_ne : -κ ≠ 0 := by linarith
    have hd : ‖P - ((b - κ * ‖P‖) / (1 - κ)) • (‖P‖⁻¹ • P)‖ = (‖P‖ - b) / (1 - κ) := by
      refine mul_left_cancel₀ hκ_ne ?_
      have hmul_div : -κ * ((‖P‖ - b) / (1 - κ)) = (b - κ * ‖P‖) / (1 - κ) - b := by
        field_simp [h1]; ring
      linarith
    rw [hd, mul_div_cancel₀ _ h1]
  exact mul_left_cancel₀ h1 hmul

/-- Attainment of the maximum of $\|P - h_\kappa(x, P, b) x\|$ on the cap boundary
$\langle x, P \rangle = b$ for $x \in S^{n-1}$ (`Lemma 3.3(d)`). -/
theorem norm_sub_ovalProfileGtNegOne_eq_max {n : ℕ} {κ : ℝ}
    {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hcap : ⟪x, P⟫_ℝ = b) :
    ‖P - ovalProfileGtNegOne κ x P b • x‖ =
      Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) := by
  have hcart := ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ hx
  have h1_sub : 0 < 1 - κ ^ 2 := by nlinarith
  have hrad : (b - κ ^ 2 * b) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2) =
      (1 - κ ^ 2) * ((-κ) ^ 2 * (‖P‖ ^ 2 - b ^ 2)) := by ring
  have hval : ovalProfileGtNegOne κ x P b =
      b - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2)) := by
    rw [ovalProfileGtNegOne_def, hcap, hrad, Real.sqrt_mul h1_sub.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith : 0 ≤ -κ), div_eq_iff h1_sub.ne']
    have hsq1 : Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2) = 1 - κ ^ 2 :=
      Real.mul_self_sqrt h1_sub.le
    have hdiv : Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) * (1 - κ ^ 2) =
        Real.sqrt (‖P‖ ^ 2 - b ^ 2) * Real.sqrt (1 - κ ^ 2) := by
      calc
        Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) * (1 - κ ^ 2)
          = Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) *
              (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) := by rw [hsq1]
        _ = Real.sqrt (‖P‖ ^ 2 - b ^ 2) * Real.sqrt (1 - κ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1_sub).ne']
    calc
      b - κ ^ 2 * b + Real.sqrt (1 - κ ^ 2) * (-κ * Real.sqrt (‖P‖ ^ 2 - b ^ 2))
        = b * (1 - κ ^ 2) - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) * Real.sqrt (1 - κ ^ 2)) := by ring
      _ = b * (1 - κ ^ 2) - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) *
            (1 - κ ^ 2)) := by rw [← hdiv]
      _ = (b - κ * (Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2))) * (1 - κ ^ 2) := by
          ring
  have hκ_ne : -κ ≠ 0 := by linarith
  exact mul_left_cancel₀ hκ_ne (by linarith)

/-- Concrete counterexample in $\mathbb{R}^2$ showing that over the full sphere $S^{n-1}$
(without the oval cap restriction $b \le \langle x, P \rangle$), $\|P - h_\kappa(x, P, b) x\|$
can exceed $\sqrt{\|P\|^2 - b^2} / \sqrt{1 - \kappa^2}$ (`Lemma 3.3(d)`). -/
theorem counterexample_lem3_3_d :
    ∃ (κ : ℝ) (P x : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      -1 < κ ∧ κ < 0 ∧ κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        Real.sqrt (‖P‖ ^ 2 - b ^ 2) / Real.sqrt (1 - κ ^ 2) <
          ‖P - ovalProfileGtNegOne κ x P b • x‖ := by
  let κ : ℝ := -1 / 2
  let P : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let b : ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := -P
  have hP_norm : ‖P‖ = 1 := by simp [P]
  have hx_mem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, hP_norm]
  have hκ₁ : -1 < κ := by dsimp [κ]; norm_num
  have hκ₀ : κ < 0 := by dsimp [κ]; norm_num
  have hb₁ : κ * ‖P‖ < b := by dsimp [κ, b]; rw [hP_norm]; norm_num
  have hb₂ : b < ‖P‖ := by dsimp [b]; rw [hP_norm]; norm_num
  have hx_eq : x = -(‖P‖⁻¹ • P) := by rw [hP_norm, inv_one, one_smul]
  have hmax_h : ovalProfileGtNegOne κ x P b = 1 := by
    rw [hx_eq, ovalProfileGtNegOne_eq_max hκ₁ hκ₀ hb₁ hb₂, hP_norm]
    dsimp [κ, b]; norm_num
  have hcart := ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ hx_mem
  rw [hmax_h] at hcart
  have hdist : ‖P - ovalProfileGtNegOne κ x P b • x‖ = 2 := by
    rw [hmax_h]
    dsimp [κ, b] at hcart
    linarith
  refine ⟨κ, P, x, b, hκ₁, hκ₀, hb₁, hb₂, hx_mem, ?_⟩
  rw [hdist, hP_norm]
  dsimp [κ, b]
  have hnum : Real.sqrt ((1 : ℝ) ^ 2 - 0 ^ 2) = 1 := by norm_num
  have hden : Real.sqrt ((1 : ℝ) - (-1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (-1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hnum, hden, one_div_div]
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Under `AdmissibleDomainsGtNegOne κ τ r₀ Ω D`, any oval $\mathcal{O}(P, b)$ ($P \in
\overline{D}$) supporting $\rho$ at $x_0 \in S^{n-1}$ with $\rho(x_0) \le r_0$ satisfies
$b \le \kappa \|P\| + (1 - \kappa) r_0$ and $b < \langle x, P \rangle$ on $\overline{\Omega}$. -/
theorem lt_inner_of_isSupportingOvalGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP : P ∈ closure D) (hρx₀ : ρ x₀ ≤ r₀)
    (hsupp : IsSupportingOvalGtNegOne κ Ω ρ x₀ P b) :
    b ≤ κ * ‖P‖ + (1 - κ) * r₀ ∧
      ∀ x ∈ closure Ω, b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, _, _, hτ₀, _, hang, _, hr₀_lt, _⟩
  rcases (isSupportingOvalGtNegOne_def κ Ω ρ x₀ P b).mp hsupp with ⟨hb₁, hb₂, _, hρ_eq⟩
  have hle : (b - κ * ‖P‖) / (1 - κ) ≤ r₀ :=
    (ovalProfileGtNegOne_ge_min hκ₁ hκ₀ hb₁ hb₂ x₀.2).trans (hρ_eq ▸ hρx₀)
  rw [div_le_iff₀ (by linarith)] at hle
  refine ⟨by linarith, fun x hx ↦ ?_⟩
  obtain ⟨hd_le, _, _, _⟩ := hP_bounds P hP
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hdist_pos hd_le
  have hmul := r0_mul_lt_tau_norm hκ₀ hτ₀ hr₀_lt hd_le
  nlinarith [hang x hx P hP]

/-! ### Section 3: Uniform Lipschitz continuity and singular-set nullity -/

private lemma ovalProfileGtNegOne_sub_le_of_supporting {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP : P ∈ closure D) (hρx₀ : ρ x₀ ≤ r₀)
    (hsupp : IsSupportingOvalGtNegOne κ Ω ρ x₀ P b) (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ovalProfileGtNegOne κ x.1 P b - ovalProfileGtNegOne κ y.1 P b ≤
      ((1 - κ) / (2 * (1 + κ)) * sSup (norm '' closure D)) * dist x y := by
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  obtain ⟨hd_le, hP_sup, _, _⟩ := hP_bounds P hP
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hdist_pos hd_le
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, _, _, hτ₀, _, hang, _, hr₀_lt, _⟩
  rcases (isSupportingOvalGtNegOne_def κ Ω ρ x₀ P b).mp hsupp with ⟨hb₁, hb₂, _, _⟩
  obtain ⟨hb_upper, _⟩ := lt_inner_of_isSupportingOvalGtNegOne hadm hP hρx₀ hsupp
  have hc0 : 0 ≤ (1 - κ) / (2 * (1 + κ)) := div_nonneg (by linarith) (by linarith)
  by_cases hxy_in : ⟪x.1, P⟫_ℝ ≤ ⟪y.1, P⟫_ℝ
  · have hr₀_mul := r0_mul_lt_tau_norm hκ₀ hτ₀ hr₀_lt hd_le
    have hsqrt_lb : ∀ z ∈ closure Ω,
        2 * κ ^ 2 * ‖P‖ ≤ Real.sqrt ((b - κ ^ 2 * ⟪z.1, P⟫_ℝ) ^ 2 -
          (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)) := by
      intro z hz
      have hgap : -2 * κ * ‖P‖ ≤ ⟪z.1, P⟫_ℝ - b := by linarith [hang z hz P hP]
      rw [ovalProfileGtNegOne_radicand_eq]
      obtain ⟨ht_sq, _, _⟩ := inner_sq_le_norm_sq_of_mem_sphere z.2
      have h2 : (-2 * κ * ‖P‖) ^ 2 ≤ (⟪z.1, P⟫_ℝ - b) ^ 2 := sq_le_sq' (by nlinarith) hgap
      have h3 : 0 ≤ (1 - κ ^ 2) * (‖P‖ ^ 2 - ⟪z.1, P⟫_ℝ ^ 2) :=
        mul_nonneg (by nlinarith) (by linarith)
      have hsq_lb : (2 * κ ^ 2 * ‖P‖) ^ 2 ≤
          κ ^ 2 * ((⟪z.1, P⟫_ℝ - b) ^ 2 + (1 - κ ^ 2) * (‖P‖ ^ 2 - ⟪z.1, P⟫_ℝ ^ 2)) := by
        rw [show (2 * κ ^ 2 * ‖P‖) ^ 2 = κ ^ 2 * (-2 * κ * ‖P‖) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg κ)
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_lb)
    have hanti := ovalProfileGtNegOne_anti_inner hκ₁ hκ₀ hb₁ hb₂ x.2 y.2 hxy_in
    have hident := ovalProfileGtNegOne_diff_mul hκ₁ hκ₀ hb₁ hb₂ x.2 y.2
    dsimp only at hident
    have hh_ub : ovalProfileGtNegOne κ x.1 P b ≤ (1 - κ) / (1 + κ) * ‖P‖ := by
      refine (ovalProfileGtNegOne_le_max hκ₁ hκ₀ hb₁ hb₂ x.2).trans ?_
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hprod_le : (ovalProfileGtNegOne κ x.1 P b - ovalProfileGtNegOne κ y.1 P b) *
        (4 * κ ^ 2 * ‖P‖) ≤ 2 * κ ^ 2 * ((1 - κ) / (1 + κ) * ‖P‖) * (⟪y.1, P⟫_ℝ - ⟪x.1, P⟫_ℝ) := by
      have hlb_x := hsqrt_lb x hx
      have hlb_y := hsqrt_lb y hy
      have hk_nn : 0 ≤ κ ^ 2 * (⟪y.1, P⟫_ℝ - ⟪x.1, P⟫_ℝ) := mul_nonneg (sq_nonneg κ) (by linarith)
      exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
        (hident.trans_le (by gcongr))
    have h4pos : 0 < 4 * κ ^ 2 * ‖P‖ :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hκ₀.ne)) hP_pos
    have h1k : 1 + κ ≠ 0 := by linarith
    have hstep1 : ovalProfileGtNegOne κ x.1 P b - ovalProfileGtNegOne κ y.1 P b ≤
        (1 - κ) / (2 * (1 + κ)) * (⟪y.1, P⟫_ℝ - ⟪x.1, P⟫_ℝ) := by
      refine le_of_mul_le_mul_right (hprod_le.trans_eq ?_) h4pos
      field_simp [h1k]; ring
    have hcs : ⟪y.1, P⟫_ℝ - ⟪x.1, P⟫_ℝ ≤ sSup (norm '' closure D) * dist x y := by
      rw [← inner_sub_left]
      calc
        ⟪y.1 - x.1, P⟫_ℝ ≤ ‖y.1 - x.1‖ * ‖P‖ := real_inner_le_norm _ _
        _ = ‖P‖ * dist x y := by rw [mul_comm, dist_comm, Subtype.dist_eq, dist_eq_norm]
        _ ≤ sSup (norm '' closure D) * dist x y := by gcongr
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hcs hc0)).trans_eq (by ring)
  · push Not at hxy_in
    have hanti := ovalProfileGtNegOne_anti_inner hκ₁ hκ₀ hb₁ hb₂ y.2 x.2 hxy_in.le
    have hrhs_nn : 0 ≤ ((1 - κ) / (2 * (1 + κ)) * sSup (norm '' closure D)) * dist x y :=
      mul_nonneg (mul_nonneg hc0 (hP_pos.le.trans hP_sup)) dist_nonneg
    linarith

/-- Uniform Lipschitz continuity of near-field refractors for $-1 < \kappa < 0$: under
`AdmissibleDomainsGtNegOne κ τ r₀ Ω D`, there exists $K \ge 0$ (independent of $\rho$) such that
every near-field refractor $\rho$ is $K$-Lipschitz on $\overline{\Omega}$. -/
theorem exists_lipschitzOnWith_of_admissibleGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D) :
    ∃ K : ℝ≥0, ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → LipschitzOnWith K ρ (closure Ω) := by
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, ⟨P₀, hP₀⟩, _, _, _, _, _, _, _⟩
  let c : ℝ := (1 - κ) / (2 * (1 + κ)) * sSup (norm '' closure D)
  have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg (by linarith) (by linarith))
    (hdist_pos.le.trans ((hP_bounds P₀ hP₀).1.trans (hP_bounds P₀ hP₀).2.1))
  refine ⟨⟨c, hc_nn⟩, fun ρ hρ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rcases (isNearFieldRefractorGtNegOne_def κ r₀ Ω D ρ).mp hρ with ⟨hcone, hsupp_all⟩
  obtain ⟨Py, hPy, by_, hsupp_y⟩ := hsupp_all y hy
  obtain ⟨Px, hPx, bx, hsupp_x⟩ := hsupp_all x hx
  rcases (isSupportingOvalGtNegOne_def κ Ω ρ y Py by_).mp hsupp_y with ⟨_, _, hle_y, heq_y⟩
  rcases (isSupportingOvalGtNegOne_def κ Ω ρ x Px bx).mp hsupp_x with ⟨_, _, hle_x, heq_x⟩
  have hub_xy : ρ x - ρ y ≤ c * dist x y :=
    (by linarith [hle_y x hx, heq_y] : ρ x - ρ y ≤
      ovalProfileGtNegOne κ x.1 Py by_ - ovalProfileGtNegOne κ y.1 Py by_).trans
      (ovalProfileGtNegOne_sub_le_of_supporting hadm hPy (hcone y hy).2 hsupp_y hx hy)
  have hub_yx : ρ y - ρ x ≤ c * dist x y := by
    rw [dist_comm]
    exact (by linarith [hle_x y hy, heq_x] : ρ y - ρ x ≤
      ovalProfileGtNegOne κ y.1 Px bx - ovalProfileGtNegOne κ x.1 Px bx).trans
      (ovalProfileGtNegOne_sub_le_of_supporting hadm hPx (hcone x hx).2 hsupp_x hy hx)
  change dist (ρ x) (ρ y) ≤ c * dist x y
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, hub_xy⟩

/-- For any near-field refractor $\rho$ under `AdmissibleDomainsGtNegOne κ τ r₀ Ω D`, the singular
set `refractorSingularSet Ω ρ` has spherical surface measure zero. -/
theorem measure_refractorSingularSet_eq_zero_of_gt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (refractorSingularSet Ω ρ) = 0 := by
  obtain ⟨K, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleGtNegOne hadm
  have hfront := ((admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.1
  have hae := ae_iff.mp (ae_differentiableAt_sphereRadialExt (hlip_all ρ hρ))
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hfront hae)
  rcases mem_refractorSingularSet_iff.mp hx with ⟨hx_cl, hx_nint | hx_ndiff⟩
  · exact Or.inl ⟨hx_cl, hx_nint⟩
  · by_cases hx_int : x ∈ interior Ω
    · exact Or.inr fun h ↦ hx_ndiff (h hx_int)
    · exact Or.inl ⟨hx_cl, hx_int⟩

/-! ### Section 4: Refractor and trace mapping images -/

/-- For any radial profile $\rho$, $\bigcup_{x \in \overline{\Omega}} \mathcal{N}_{\mathcal{R}}(x)
\subseteq \overline{D}$. -/
theorem iUnion_refractorMapGtNegOne_subset {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    (⋃ x ∈ closure Ω, refractorMapGtNegOne κ Ω D ρ x) ⊆ closure D := by
  intro P hP; rcases mem_iUnion₂.mp hP with ⟨x, _, hPx⟩
  exact (mem_refractorMapGtNegOne_iff.mp hPx).1

/-- Under `AdmissibleDomainsGtNegOne κ τ r₀ Ω D` and `IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ`,
$\bigcup_{x \in \overline{\Omega}} \mathcal{N}_{\mathcal{R}}(x) = \overline{D}$. -/
theorem iUnion_refractorMapGtNegOne_eq_closure {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    (⋃ x ∈ closure Ω, refractorMapGtNegOne κ Ω D ρ x) = closure D := by
  refine Subset.antisymm (iUnion_refractorMapGtNegOne_subset κ Ω D ρ) fun P hP ↦ ?_
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  obtain ⟨hd_le, _, _, _⟩ := hP_bounds P hP
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hdist_pos hd_le
  obtain ⟨K, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleGtNegOne hadm
  have hρ_cont : ContinuousOn ρ (closure Ω) := (hlip_all ρ hρ).continuousOn
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, hΩ_ne, _, _, _, _, hτ₀, hτ₁, _, _, hr₀_lt, _⟩
  rcases (isNearFieldRefractorGtNegOne_def κ r₀ Ω D ρ).mp hρ with ⟨hcone, _⟩
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun x ↦ ρ x + κ * ‖P - ρ x • x.1‖
  have hφ_cont : ContinuousOn φ (closure Ω) :=
    hρ_cont.add (continuousOn_const.mul
      (continuousOn_const.sub (hρ_cont.smul continuous_subtype_val.continuousOn)).norm)
  obtain ⟨x₀, hx₀, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn hΩ_ne.closure hφ_cont
  set b := φ x₀
  obtain ⟨hρx₀_pos, hρx₀_le⟩ := hcone x₀ hx₀
  have hnorm_smul : ‖ρ x₀ • x₀.1‖ = ρ x₀ := by
    rw [norm_smul, Real.norm_of_nonneg hρx₀_pos.le, norm_eq_of_mem_sphere x₀, mul_one]
  have hb₁ : κ * ‖P‖ < b := by
    have htri : ‖P - ρ x₀ • x₀.1‖ ≤ ‖P‖ + ρ x₀ := by
      linarith [norm_sub_le P (ρ x₀ • x₀.1)]
    dsimp [b, φ]; nlinarith [mul_le_mul_of_nonpos_left htri hκ₀.le]
  have hb₂ : b < ‖P‖ := by
    have hrev : ‖P‖ - ρ x₀ ≤ ‖P - ρ x₀ • x₀.1‖ := by
      linarith [norm_sub_norm_le P (ρ x₀ • x₀.1)]
    have hmul := r0_mul_lt_tau_norm hκ₀ hτ₀ hr₀_lt hd_le
    dsimp [b, φ]; nlinarith [mul_le_mul_of_nonpos_left hrev hκ₀.le]
  refine mem_iUnion₂.mpr ⟨x₀, hx₀, mem_refractorMapGtNegOne_iff.mpr ⟨hP, b, ?_⟩⟩
  rw [isSupportingOvalGtNegOne_def]
  refine ⟨hb₁, hb₂, fun x hx ↦ ?_, ?_⟩
  · rw [← (strictMono_add_kappa_mul_norm_sub hκ₁ hκ₀ x.2 P).le_iff_le,
      ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ x.2]
    exact hmax hx
  · exact (strictMono_add_kappa_mul_norm_sub hκ₁ hκ₀ x₀.2 P).injective
      (ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ x₀.2).symm

/-- For any near-field refractor $\rho$ (`-1 < \kappa < 0`),
$\mathcal{T}_{\mathcal{R}}(\overline{D}) = \overline{\Omega}$. -/
theorem traceMapGtNegOne_closure_eq {n : ℕ} {κ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    traceMapGtNegOne κ Ω D ρ (closure D) = closure Ω := by
  rcases (isNearFieldRefractorGtNegOne_def κ r₀ Ω D ρ).mp hρ with ⟨_, hsupp⟩
  ext x; simp only [mem_traceMapGtNegOne_iff, mem_refractorMapGtNegOne_iff]
  exact ⟨And.left, fun hx ↦ let ⟨P, hP, b, hb⟩ := hsupp x hx; ⟨hx, P, hP, hP, b, hb⟩⟩

/-! ### Section 5: Ambient differentiability, canonical unit normal, and Snell refraction -/

private lemma hasFDerivAt_ovalProfileGtNegOne {n : ℕ} {κ : ℝ}
    {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let Δ := (b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)
    HasFDerivAt (fun z ↦ ovalProfileGtNegOne κ z P b)
      ((-κ ^ 2 * ovalProfileGtNegOne κ x P b / Real.sqrt Δ) • innerSL ℝ P) x := by
  intro Δ
  have h1_sub : 0 < 1 - κ ^ 2 := by nlinarith
  have hΔ_pos : 0 < Δ := ovalProfileGtNegOne_radicand_pos hκ₁ hκ₀ hb₁ hb₂ hx
  obtain ⟨hlin, _, _⟩ := ovalProfileGtNegOne_quad hκ₁ hκ₀ hb₁ hb₂ hx
  set t₀ := ⟪x, P⟫_ℝ
  have hu : HasDerivAt (fun t : ℝ ↦ b - κ ^ 2 * t) (-κ ^ 2) t₀ :=
    ((hasDerivAt_const t₀ b).sub ((hasDerivAt_id t₀).const_mul (κ ^ 2))).congr_deriv (by ring)
  have hrad : HasDerivAt
      (fun t : ℝ ↦ (b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2))
      (2 * (b - κ ^ 2 * t₀) * (-κ ^ 2)) t₀ := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (b - κ ^ 2 * t) ^ 2)
        (2 * (b - κ ^ 2 * t₀) * (-κ ^ 2)) t₀ :=
      (hu.pow 2).congr_deriv (by ring)
    exact hsq.sub_const ((1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)) |>.congr_deriv (by ring)
  have hsqrt := hrad.sqrt hΔ_pos.ne'
  have hg : HasDerivAt
      (fun t : ℝ ↦ ((b - κ ^ 2 * t) +
        Real.sqrt ((b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2))) /
        (1 - κ ^ 2))
      (-κ ^ 2 * ovalProfileGtNegOne κ x P b / Real.sqrt Δ) t₀ := by
    refine ((hu.add hsqrt).div_const (1 - κ ^ 2)).congr_deriv ?_
    set s := Real.sqrt ((b - κ ^ 2 * t₀) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2))
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
    have hsum : s + (b - κ ^ 2 * t₀) = (1 - κ ^ 2) * ovalProfileGtNegOne κ x P b := by
      linarith [hlin]
    change (-κ ^ 2 + 2 * (b - κ ^ 2 * t₀) * -κ ^ 2 / (2 * s)) / (1 - κ ^ 2) =
      -κ ^ 2 * ovalProfileGtNegOne κ x P b / s
    field_simp [h1_sub.ne', hs_ne]
    linear_combination -κ ^ 2 * hsum
  have hfn : (fun z ↦ ovalProfileGtNegOne κ z P b) =
      (fun t : ℝ ↦ ((b - κ ^ 2 * t) +
        Real.sqrt ((b - κ ^ 2 * t) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2))) /
        (1 - κ ^ 2)) ∘ fun z ↦ innerSL ℝ P z := by
    ext z; simp [ovalProfileGtNegOne_def, real_inner_comm P z]
  have ht₀_eq : innerSL ℝ P x = t₀ := real_inner_comm x P
  rw [hfn]
  rw [← ht₀_eq] at hg
  exact hg.comp_hasFDerivAt x (innerSL ℝ P).hasFDerivAt

/-- Ambient Fréchet differentiability of `z ↦ ovalProfileGtNegOne κ z P b` at every $x \in
S^{n-1}$ when $-1 < \kappa < 0$ and $\kappa \|P\| < b < \|P\|$. -/
theorem differentiableAt_ovalProfileGtNegOne {n : ℕ} {κ : ℝ}
    {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    DifferentiableAt ℝ (fun z ↦ ovalProfileGtNegOne κ z P b) x :=
  (hasFDerivAt_ovalProfileGtNegOne hκ₁ hκ₀ hb₁ hb₂ hx).differentiableAt

/-- Pure oval normal and Snell refraction formula for $-1 < \kappa < 0$: at any $x \in S^{n-1}$
with $b \le \langle x, P \rangle$, setting $z = h_\kappa(x, P, b) x$,
$m = \|P - z\|^{-1}(P - z)$, and $\nu = \|x - \kappa m\|^{-1}(x - \kappa m)$, we have $P - z \ne
0$, `IsSnellRefraction κ x m ν`, and $\nu \perp (D h_\kappa(x, P, b)(v)) x + h_\kappa(x, P, b) v$
for all $v \perp x$. -/
theorem ovalProfileGtNegOne_snell_and_tangent_orthogonality {n : ℕ} {κ : ℝ}
    {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hb₁ : κ * ‖P‖ < b) (hb₂ : b < ‖P‖)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hcap : b ≤ ⟪x, P⟫_ℝ) :
    let z := ovalProfileGtNegOne κ x P b • x
    let m := ‖P - z‖⁻¹ • (P - z)
    let ν := ‖x - κ • m‖⁻¹ • (x - κ • m)
    P - z ≠ 0 ∧ IsSnellRefraction κ x m ν ∧
      ∀ v : EuclideanSpace ℝ (Fin n), ⟪x, v⟫_ℝ = 0 →
        ⟪ν, (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) • x +
          ovalProfileGtNegOne κ x P b • v⟫_ℝ = 0 := by
  set h := ovalProfileGtNegOne κ x P b
  set z := h • x
  set d := ‖P - z‖
  set m := d⁻¹ • (P - z)
  set ν := ‖x - κ • m‖⁻¹ • (x - κ • m)
  obtain ⟨hlin, _, hb_lt⟩ := ovalProfileGtNegOne_quad hκ₁ hκ₀ hb₁ hb₂ hx
  have hcart := ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ hb₂ hx
  have hd_pos : 0 < d := pos_of_mul_pos_right
    (by dsimp [d, z, h]; linarith : 0 < -κ * d) (by linarith : 0 ≤ -κ)
  have hm_mem : m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
      inv_mul_cancel₀ hd_pos.ne']
  have hx_self : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]
  have hdm : d • m = P - z := smul_inv_smul₀ hd_pos.ne' (P - z)
  have hdxm : d * ⟪x, m⟫_ℝ = ⟪x, P⟫_ℝ - h := by
    rw [← real_inner_smul_right, hdm, inner_sub_right, real_inner_smul_right, hx_self, mul_one]
  have hxm_ge : κ ≤ ⟪x, m⟫_ℝ := by
    have h1 : d * (⟪x, m⟫_ℝ - κ) = ⟪x, P⟫_ℝ - b := by
      dsimp [d, z, h] at hcart hdxm ⊢; linarith
    linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ d * (⟪x, m⟫_ℝ - κ)) hd_pos]
  have hSnell := isSnellRefraction_norm_inv_smul_of_gt_neg_one hκ₁ hκ₀ hx hm_mem hxm_ge
  refine ⟨norm_ne_zero_iff.mp hd_pos.ne', hSnell, fun v hv ↦ ?_⟩
  have hfderiv := (hasFDerivAt_ovalProfileGtNegOne hκ₁ hκ₀ hb₁ hb₂ hx).fderiv
  set Δ := (b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2)
  have hsqrt_eq : Real.sqrt Δ = -κ * d * (1 - κ * ⟪x, m⟫_ℝ) := by
    dsimp [Δ, d, z, h] at hlin hcart hdxm ⊢
    linear_combination -hlin + hcart - κ ^ 2 * hdxm
  have hΔ_pos := Real.sqrt_pos.mpr (ovalProfileGtNegOne_radicand_pos hκ₁ hκ₀ hb₁ hb₂ hx)
  have hPv : ⟪P, v⟫_ℝ = d * ⟪m, v⟫_ℝ := by
    have h1 : ⟪P - h • x, v⟫_ℝ = ⟪P, v⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero]
    rw [← h1, ← hdm, real_inner_smul_left]
  have hLv_rel : (1 - κ * ⟪x, m⟫_ℝ) * (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) =
      κ * h * ⟪m, v⟫_ℝ := by
    rw [hfderiv, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    have h1_ne : 1 - κ * ⟪x, m⟫_ℝ ≠ 0 :=
      fun h0 ↦ hΔ_pos.ne' (by rw [h0, mul_zero] at hsqrt_eq; exact hsqrt_eq)
    rw [hsqrt_eq, hPv]; dsimp [h]; field_simp [hκ₀.ne, hd_pos.ne', h1_ne]
  have h0 : ⟪x - κ • m,
      (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) • x + h • v⟫_ℝ = 0 := by
    have hmx : ⟪m, x⟫_ℝ = ⟪x, m⟫_ℝ := real_inner_comm x m
    calc
      ⟪x - κ • m, (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) • x + h • v⟫_ℝ
        = ⟪x, (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) • x + h • v⟫_ℝ -
            κ * ⟪m, (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) • x + h • v⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left]
      _ = (1 - κ * ⟪x, m⟫_ℝ) * (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) -
            κ * h * ⟪m, v⟫_ℝ := by
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_smul_right, hx_self, hv, hmx]; ring
      _ = 0 := by linarith [hLv_rel]
  change ⟪‖x - κ • m‖⁻¹ • (x - κ • m),
    (fderiv ℝ (fun w ↦ ovalProfileGtNegOne κ w P b) x v) • x + h • v⟫_ℝ = 0
  rw [real_inner_smul_left, h0, mul_zero]

/-- At any regular point $x_0 \in \overline{\Omega} \setminus \mathrm{refractorSingularSet}\,\Omega
\,\rho$ of a near-field refractor $\rho$ (`-1 < \kappa < 0`) and any supporting oval
$\mathcal{O}(P, b)$ at $x_0$ ($P \in \overline{D}$), let $m = \|P - \rho(x_0) x_0\|^{-1}(P -
\rho(x_0) x_0)$ and $\nu_{\mathrm{oval}} = \|x_0 - \kappa m\|^{-1}(x_0 - \kappa m)$. Then $z
\mapsto h_\kappa(z, P, b)$ is differentiable at $x_0$, `IsSnellRefraction κ x₀ m ν_oval` holds
with strict acute angles, `refractorUnitNormal ρ x₀ = ν_oval`, and
`refractedRayDir κ ρ x₀ = m`. -/
theorem regularPoint_snell_and_normal_of_gt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hx₀_reg : x₀ ∈ closure Ω \ refractorSingularSet Ω ρ)
    (hP : P ∈ closure D) (hsupp : IsSupportingOvalGtNegOne κ Ω ρ x₀ P b) :
    let m := ‖P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      (P - ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n)))
    let ν_oval := ‖(x₀ : EuclideanSpace ℝ (Fin n)) - κ • m‖⁻¹ •
      ((x₀ : EuclideanSpace ℝ (Fin n)) - κ • m)
    DifferentiableAt ℝ (fun z ↦ ovalProfileGtNegOne κ z P b) (x₀ : EuclideanSpace ℝ (Fin n)) ∧
      IsSnellRefraction κ (x₀ : EuclideanSpace ℝ (Fin n)) m ν_oval ∧
      0 < ⟪(x₀ : EuclideanSpace ℝ (Fin n)), ν_oval⟫_ℝ ∧ 0 < ⟪m, ν_oval⟫_ℝ ∧
      refractorUnitNormal ρ x₀ = ν_oval ∧ refractedRayDir κ ρ x₀ = m := by
  rcases hx₀_reg with ⟨hx₀_cl, hx₀_nsing⟩
  have hx₀_int_diff : x₀ ∈ interior Ω ∧ DifferentiableAt ℝ (sphereRadialExt ρ) x₀.1 := by
    rw [mem_refractorSingularSet_iff] at hx₀_nsing; push Not at hx₀_nsing; exact hx₀_nsing hx₀_cl
  rcases hx₀_int_diff with ⟨hx₀_int, hρ_diff⟩
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hρ_pos, hρ_le⟩ := ((isNearFieldRefractorGtNegOne_def κ r₀ Ω D ρ).mp hρ).1 x₀ hx₀_cl
  rcases (isSupportingOvalGtNegOne_def κ Ω ρ x₀ P b).mp hsupp with ⟨hb₁, hb₂, hge_cl, hρ_eq⟩
  have hcap_x₀ := (lt_inner_of_isSupportingOvalGtNegOne hadm hP hρ_le hsupp).2 x₀ hx₀_cl
  have hH_diff := differentiableAt_ovalProfileGtNegOne hκ₁ hκ₀ hb₁ hb₂ x₀.2
  obtain ⟨_, hSnell_raw, horth_raw⟩ :=
    ovalProfileGtNegOne_snell_and_tangent_orthogonality hκ₁ hκ₀ hb₁ hb₂ x₀.2 hcap_x₀.le
  dsimp only at hSnell_raw horth_raw ⊢
  rw [← hρ_eq] at hSnell_raw horth_raw
  set m := ‖P - ρ x₀ • x₀.1‖⁻¹ • (P - ρ x₀ • x₀.1)
  set ν_oval := ‖x₀.1 - κ • m‖⁻¹ • (x₀.1 - κ • m)
  obtain ⟨ε, hε_pos, _, hmargin⟩ := exists_ray_inner_margin_of_admissibleGtNegOne hadm
  obtain ⟨hxν_pos, hmν_pos⟩ := hSnell_raw.inner_pos_of_gt_neg_one hκ₁ hκ₀
    (by linarith [(hmargin x₀ hx₀_cl P hP (ρ x₀) hρ_pos hρ_le).2])
  set L := fderiv ℝ (sphereRadialExt ρ) x₀.1
  set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  set N := ρ x₀ • x₀.1 - g
  have hu₀_self : ⟪x₀.1, x₀.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow]
  have hgu₀ : ⟪g, x₀.1⟫_ℝ = 0 :=
    (InnerProductSpace.toDual_symm_apply).trans (fderiv_sphereRadialExt_self hρ_diff)
  have hN_inner : ⟪x₀.1, N⟫_ℝ = ρ x₀ := by
    rw [inner_sub_right, real_inner_smul_right, hu₀_self, mul_one, real_inner_comm g x₀.1,
      hgu₀, sub_zero]
  have hN_pos : 0 < ‖N‖ := norm_pos_iff.mpr fun h0 ↦ hρ_pos.ne'
    (by rw [h0, inner_zero_right] at hN_inner; exact hN_inner.symm)
  have hunit_eq : refractorUnitNormal ρ x₀ = ‖N‖⁻¹ • N := refractorUnitNormal_def ρ x₀
  have hw₁_mem : refractorUnitNormal ρ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [hunit_eq, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
  have hw₁_nn : 0 ≤ ⟪x₀.1, refractorUnitNormal ρ x₀⟫_ℝ := by
    rw [hunit_eq, real_inner_smul_right, hN_inner]
    exact mul_nonneg (inv_nonneg.mpr hN_pos.le) hρ_pos.le
  have horth₁ : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪x₀.1, v⟫_ℝ = 0 → ⟪refractorUnitNormal ρ x₀, (L v) • x₀.1 + ρ x₀ • v⟫_ℝ = 0 := by
    intro v hv
    have hgv : ⟪g, v⟫_ℝ = L v := InnerProductSpace.toDual_symm_apply
    have h0 : ⟪N, (L v) • x₀.1 + ρ x₀ • v⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hu₀_self, hv, hgu₀, hgv]; ring
    rw [hunit_eq, real_inner_smul_left, h0, mul_zero]
  have horth₂ : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪x₀.1, v⟫_ℝ = 0 → ⟪ν_oval, (L v) • x₀.1 + ρ x₀ • v⟫_ℝ = 0 := fun v hv ↦ by
    rw [← fderiv_eq_on_orthocomplement_of_ge_on_closure hx₀_int hρ_diff hH_diff hρ_eq.symm
      hge_cl hv]
    exact horth_raw v hv
  have hnorm_eq : refractorUnitNormal ρ x₀ = ν_oval :=
    unit_normal_unique_of_tangent_orthogonality x₀.2 hw₁_mem hSnell_raw.normal_mem_sphere
      hw₁_nn hSnell_raw.inner_incident_nonneg hρ_pos horth₁ horth₂
  refine ⟨hH_diff, hSnell_raw, hxν_pos, hmν_pos, hnorm_eq, ?_⟩
  rw [refractedRayDir_def, snellRefractedVector_def, hnorm_eq, ← hSnell_raw.refracted_eq hκ₀.ne]

/-- Outside `refractorSingularSet Ω ρ`, the multi-valued refractor mapping
$\mathcal{N}_{\mathcal{R}}(x_0)$ is single-valued. -/
theorem subsingleton_refractorMapGtNegOne_of_notMem_singularSet {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hx₀_reg : x₀ ∈ closure Ω \ refractorSingularSet Ω ρ) :
    (refractorMapGtNegOne κ Ω D ρ x₀).Subsingleton := by
  intro P₁ hP₁ P₂ hP₂
  rcases mem_refractorMapGtNegOne_iff.mp hP₁ with ⟨hP₁_cl, b₁, hsupp₁⟩
  rcases mem_refractorMapGtNegOne_iff.mp hP₂ with ⟨hP₂_cl, b₂, hsupp₂⟩
  obtain ⟨_, hSnell₁, _, _, _, hray₁⟩ :=
    regularPoint_snell_and_normal_of_gt_neg_one hadm hρ hx₀_reg hP₁_cl hsupp₁
  obtain ⟨_, _, _, _, _, hray₂⟩ :=
    regularPoint_snell_and_normal_of_gt_neg_one hadm hρ hx₀_reg hP₂_cl hsupp₂
  have huniq := ((admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hρ_pos, hρ_le⟩ := ((isNearFieldRefractorGtNegOne_def κ r₀ Ω D ρ).mp hρ).1 x₀ hx₀_reg.1
  set z₀ := ρ x₀ • x₀.1
  have hz₀_cone := mem_truncatedCone_iff.mpr ⟨x₀, hx₀_reg.1, ρ x₀, hρ_pos, hρ_le, rfl⟩
  have hm_sphere : refractedRayDir κ ρ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    hray₁ ▸ hSnell₁.refracted_mem_sphere
  obtain ⟨ε, _, _, hmargin⟩ := exists_ray_inner_margin_of_admissibleGtNegOne hadm
  have hne₁ := (hmargin x₀ hx₀_reg.1 P₁ hP₁_cl (ρ x₀) hρ_pos hρ_le).1
  have hne₂ := (hmargin x₀ hx₀_reg.1 P₂ hP₂_cl (ρ x₀) hρ_pos hρ_le).1
  refine isRayTargetUnique_def Ω D r₀ |>.mp huniq z₀ hz₀_cone _ hm_sphere
    ⟨hP₁_cl, ‖P₁ - z₀‖, norm_nonneg _, ?_⟩ ⟨hP₂_cl, ‖P₂ - z₀‖, norm_nonneg _, ?_⟩
  · rw [hray₁, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne₁)]; abel
  · rw [hray₂, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne₂)]; abel

/-! ### Section 6: Critical case $\kappa = -1$ semi-hyperboloid and Lipschitz continuity -/

/-- Strict positivity $0 < h_{-1}(x, P, b)$ of the semi-hyperboloid profile on the open cap
$\langle x, P \rangle > b$ when $-\|P\| < b < \|P\|$. -/
theorem semiHyperboloidProfile_pos {n : ℕ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hb₁ : -‖P‖ < b) (hb₂ : b < ‖P‖) (hcap : b < ⟪x, P⟫_ℝ) :
    0 < semiHyperboloidProfile x P b := by
  rw [semiHyperboloidProfile_def]
  have heq : (b ^ 2 - ‖P‖ ^ 2) / (2 * (b - ⟪x, P⟫_ℝ)) =
      (‖P‖ ^ 2 - b ^ 2) / (2 * (⟪x, P⟫_ℝ - b)) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [heq]
  exact div_pos (sub_pos.mpr (b_sq_lt_norm_sq hb₁ hb₂)) (by linarith)

/-- Cartesian equation $h_{-1}(x, P, b) - \|P - h_{-1}(x, P, b) x\| = b$ of $\mathcal{E}(P, b)$
when $x \in S^{n-1}$ and $b < \langle x, P \rangle$. -/
theorem semiHyperboloidProfile_cartesian {n : ℕ} {x P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hcap : b < ⟪x, P⟫_ℝ) :
    semiHyperboloidProfile x P b - ‖P - semiHyperboloidProfile x P b • x‖ = b := by
  set h := semiHyperboloidProfile x P b
  obtain ⟨ht_sq, _, _⟩ := inner_sq_le_norm_sq_of_mem_sphere hx
  have hden_pos : 0 < 2 * (⟪x, P⟫_ℝ - b) := by linarith
  have hh_eq : h * (2 * (⟪x, P⟫_ℝ - b)) = ‖P‖ ^ 2 - b ^ 2 := by
    dsimp [h]; rw [semiHyperboloidProfile_def, div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hsub_pos : 0 < h - b := by
    have hident : (h - b) * (2 * (⟪x, P⟫_ℝ - b)) =
        (⟪x, P⟫_ℝ - b) ^ 2 + (‖P‖ ^ 2 - ⟪x, P⟫_ℝ ^ 2) := by linear_combination hh_eq
    have hmul_pos : 0 < (h - b) * (2 * (⟪x, P⟫_ℝ - b)) := by
      linarith [sq_pos_of_pos (sub_pos.mpr hcap)]
    exact pos_of_mul_pos_left hmul_pos hden_pos.le
  have hsq_eq : ‖P - h • x‖ ^ 2 = (h - b) ^ 2 := by
    have hpx : ⟪P, x⟫_ℝ = ⟪x, P⟫_ℝ := real_inner_comm x P
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hx, mul_one,
      sq_abs, real_inner_smul_right, hpx]
    linear_combination -hh_eq
  linarith [show ‖P - h • x‖ = h - b by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hsub_pos.le, hsq_eq]]

/-- Uniform Lipschitz continuity of near-field refractors for $\kappa = -1$: under
`AdmissibleDomainsEqNegOne τ r₀ Ω D`, there exists $K \ge 0$ (depending only on $\tau$, $r_0$, and
$\overline{D}$) such that every `IsNearFieldRefractorEqNegOne r₀ Ω D ρ` is $K$-Lipschitz on
$\overline{\Omega}$. -/
theorem exists_lipschitzOnWith_of_admissibleEqNegOne {n : ℕ} {τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hadm : AdmissibleDomainsEqNegOne τ r₀ Ω D) :
    ∃ K : ℝ≥0, ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorEqNegOne r₀ Ω D ρ → LipschitzOnWith K ρ (closure Ω) := by
  rcases (admissibleDomainsEqNegOne_def τ r₀ Ω D).mp hadm with
    ⟨_, _, _, _, hcomp, ⟨P₀, hP₀⟩, h0, hτ₀, _, hang, _, hr₀_lt⟩
  obtain ⟨hdist_pos, _, hP_bounds⟩ := compact_closure_norm_bounds hcomp ⟨P₀, hP₀⟩ h0
  set d_min := Metric.infDist 0 (closure D)
  set M := sSup (norm '' closure D)
  set δ := τ * d_min - 2 * r₀
  have hδ_pos : 0 < δ := by dsimp [δ, d_min]; linarith
  have hM_nn : 0 ≤ M := hdist_pos.le.trans ((hP_bounds P₀ hP₀).1.trans (hP_bounds P₀ hP₀).2.1)
  let c : ℝ := M ^ 3 / (2 * δ ^ 2)
  have hc_nn : 0 ≤ c := by positivity
  have hprof_lip : ∀ (x₀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (P : EuclideanSpace ℝ (Fin n)) (b : ℝ)
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
      P ∈ closure D → x₀ ∈ closure Ω → ρ x₀ ≤ r₀ →
      IsSupportingSemiHyperboloid Ω ρ x₀ P b → x ∈ closure Ω → y ∈ closure Ω →
      semiHyperboloidProfile x.1 P b - semiHyperboloidProfile y.1 P b ≤ c * dist x y := by
    intro x₀ x y P b ρ hP hx₀ hρx₀ hsupp hx hy
    obtain ⟨hd_le, hP_le_M, _⟩ := hP_bounds P hP
    rcases (isSupportingSemiHyperboloid_def Ω ρ x₀ P b).mp hsupp with
      ⟨hb₁, hb₂, hcap_cl, _, hρ_eq⟩
    obtain ⟨_, _, hx₀_le⟩ := inner_sq_le_norm_sq_of_mem_sphere x₀.2
    have hcap_x₀ := hcap_cl x₀ hx₀
    have hb_upper : ‖P‖ + b ≤ 2 * r₀ := by
      have hle : (‖P‖ + b) / 2 ≤ semiHyperboloidProfile x₀.1 P b := by
        rw [semiHyperboloidProfile_def,
          show (b ^ 2 - ‖P‖ ^ 2) / (2 * (b - ⟪x₀.1, P⟫_ℝ)) =
            (‖P‖ + b) * (‖P‖ - b) / (2 * (⟪x₀.1, P⟫_ℝ - b)) from by
            rw [div_eq_div_iff (by linarith) (by linarith)]; ring,
          div_le_div_iff₀ zero_lt_two (by linarith)]
        nlinarith
      linarith [hle.trans (hρ_eq ▸ hρx₀)]
    have hgx : δ ≤ ⟪x.1, P⟫_ℝ - b := by
      dsimp [δ]; linarith [hang x hx P hP, mul_le_mul_of_nonneg_left hd_le hτ₀.le]
    have hgy : δ ≤ ⟪y.1, P⟫_ℝ - b := by
      dsimp [δ]; linarith [hang y hy P hP, mul_le_mul_of_nonneg_left hd_le hτ₀.le]
    have htx_pos : 0 < ⟪x.1, P⟫_ℝ - b := hδ_pos.trans_le hgx
    have hty_pos : 0 < ⟪y.1, P⟫_ℝ - b := hδ_pos.trans_le hgy
    have hdiff_eq : semiHyperboloidProfile x.1 P b - semiHyperboloidProfile y.1 P b =
        (‖P‖ ^ 2 - b ^ 2) * ⟪y.1 - x.1, P⟫_ℝ /
          (2 * (⟪x.1, P⟫_ℝ - b) * (⟪y.1, P⟫_ℝ - b)) := by
      rw [semiHyperboloidProfile_def, semiHyperboloidProfile_def, inner_sub_left,
        div_sub_div _ _ (by linarith) (by linarith), div_eq_div_iff (by nlinarith) (by positivity)]
      ring
    rw [hdiff_eq]
    have hPb : 0 < ‖P‖ ^ 2 - b ^ 2 := sub_pos.mpr (b_sq_lt_norm_sq hb₁ hb₂)
    have hPb_le : ‖P‖ ^ 2 - b ^ 2 ≤ M ^ 2 :=
      (sub_le_self _ (sq_nonneg b)).trans (sq_le_sq' (by linarith [norm_nonneg P]) hP_le_M)
    have hcs : ⟪y.1 - x.1, P⟫_ℝ ≤ ‖P‖ * dist x y := by
      refine (real_inner_le_norm _ _).trans_eq ?_
      rw [mul_comm, dist_comm, Subtype.dist_eq, dist_eq_norm]
    have hnum_le : (‖P‖ ^ 2 - b ^ 2) * ⟪y.1 - x.1, P⟫_ℝ ≤ M ^ 3 * dist x y := by
      calc
        (‖P‖ ^ 2 - b ^ 2) * ⟪y.1 - x.1, P⟫_ℝ ≤ (‖P‖ ^ 2 - b ^ 2) * (‖P‖ * dist x y) :=
          mul_le_mul_of_nonneg_left hcs hPb.le
        _ ≤ M ^ 2 * (M * dist x y) :=
          mul_le_mul hPb_le (mul_le_mul_of_nonneg_right hP_le_M dist_nonneg)
            (mul_nonneg (norm_nonneg P) dist_nonneg) (sq_nonneg M)
        _ = M ^ 3 * dist x y := by ring
    have hden_ge : 2 * δ ^ 2 ≤ 2 * (⟪x.1, P⟫_ℝ - b) * (⟪y.1, P⟫_ℝ - b) := by
      nlinarith [mul_le_mul hgx hgy hδ_pos.le htx_pos.le]
    exact ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)).trans_eq
      (by dsimp [c]; ring)
  refine ⟨⟨c, hc_nn⟩, fun ρ hρ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rcases (isNearFieldRefractorEqNegOne_def r₀ Ω D ρ).mp hρ with ⟨hcone, hsupp_all⟩
  obtain ⟨Py, hPy, by_, hsupp_y⟩ := hsupp_all y hy
  obtain ⟨Px, hPx, bx, hsupp_x⟩ := hsupp_all x hx
  rcases (isSupportingSemiHyperboloid_def Ω ρ y Py by_).mp hsupp_y with ⟨_, _, _, hle_y, heq_y⟩
  rcases (isSupportingSemiHyperboloid_def Ω ρ x Px bx).mp hsupp_x with ⟨_, _, _, hle_x, heq_x⟩
  have hub_xy : ρ x - ρ y ≤ c * dist x y :=
    (by linarith [hle_y x hx, heq_y] : ρ x - ρ y ≤
      semiHyperboloidProfile x.1 Py by_ - semiHyperboloidProfile y.1 Py by_).trans
      (hprof_lip y x y Py by_ ρ hPy hy (hcone y hy).2 hsupp_y hx hy)
  have hub_yx : ρ y - ρ x ≤ c * dist x y := by
    rw [dist_comm]
    exact (by linarith [hle_x y hy, heq_x] : ρ y - ρ x ≤
      semiHyperboloidProfile y.1 Px bx - semiHyperboloidProfile x.1 Px bx).trans
      (hprof_lip x y x Px bx ρ hPx hx (hcone x hx).2 hsupp_x hy hx)
  change dist (ρ x) (ρ y) ≤ c * dist x y
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, hub_xy⟩

/-- Concrete counterexample in $\mathbb{R}^2$ showing that a single semi-hyperboloid refractor
$\rho(x) = h_{-1}(x, P, b)$ satisfying `AdmissibleDomainsEqNegOne τ r₀ Ω {P}` and
`IsNearFieldRefractorEqNegOne r₀ Ω {P} ρ` need not be Lipschitz on $\overline{\Omega}$ with
constant $\frac{1}{2} |(b + \|P\|)\|P\| / (b - \|P\|)|$. -/
theorem counterexample_lem6_7 :
    ∃ (τ r₀ b : ℝ) (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (P : EuclideanSpace ℝ (Fin 2))
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
      AdmissibleDomainsEqNegOne τ r₀ Ω {P} ∧
      IsNearFieldRefractorEqNegOne r₀ Ω {P} ρ ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ρ x = semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin 2)) P b) ∧
      -‖P‖ < b ∧ b < ‖P‖ ∧
      ¬ LipschitzOnWith
        (Real.toNNReal ((1 / 2 : ℝ) * |(b + ‖P‖) * ‖P‖ / (b - ‖P‖)|)) ρ (closure Ω) := by
  let P : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hP_norm : ‖P‖ = 1 := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_norm; norm_num at hP_norm
  let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {z | (-17 / 20 : ℝ) < ⟪z.1, P⟫_ℝ}
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨P, by rw [mem_sphere_zero_iff_norm, hP_norm]⟩
  let y_vec : EuclideanSpace ℝ (Fin 2) :=
    (-4 / 5 : ℝ) • EuclideanSpace.single 0 1 + (3 / 5 : ℝ) • EuclideanSpace.single 1 1
  have hy_norm : ‖y_vec‖ = 1 := by
    have hsq : ‖y_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, y_vec]; norm_num
    nlinarith [norm_nonneg y_vec]
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨y_vec, mem_sphere_zero_iff_norm.mpr hy_norm⟩
  have hx_inner : ⟪x.1, P⟫_ℝ = 1 := by
    change ⟪P, P⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hP_norm, one_pow]
  have hy_inner : ⟪y.1, P⟫_ℝ = -4 / 5 := by
    change ⟪y_vec, P⟫_ℝ = -4 / 5; rw [PiLp.inner_apply]; simp [y_vec, P]
  have hx_mem : x ∈ Ω := by simp [Ω, hx_inner]; norm_num
  have hy_mem : y ∈ Ω := by simp [Ω, hy_inner]; norm_num
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hcl_sub : closure Ω ⊆
      {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (-17 / 20 : ℝ) ≤ ⟪z.1, P⟫_ℝ} :=
    closure_minimal (fun _ hz ↦ show (-17 / 20 : ℝ) ≤ _ from le_of_lt hz)
      (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
  have hfront_zero :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere (frontier Ω) = 0 := by
    refine measure_mono_null (fun z ⟨hz_cl, hz_nint⟩ ↦ ?_)
      (toSphere_hyperplane_eq_zero (by decide) hP_ne (-17 / 20))
    rw [hΩ_open.interior_eq] at hz_nint
    exact le_antisymm (not_lt.mp hz_nint) (hcl_sub hz_cl)
  let b : ℝ := -99 / 100
  let ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun z ↦ semiHyperboloidProfile z.1 P b
  have hcl_P : closure ({P} : Set (EuclideanSpace ℝ (Fin 2))) = {P} := isClosed_singleton.closure_eq
  refine ⟨3 / 20, 1 / 14, b, Ω, P, ρ, ?_, ?_, fun _ ↦ rfl,
    by dsimp [b]; linarith [hP_norm], by dsimp [b]; linarith [hP_norm], ?_⟩
  · rw [admissibleDomainsEqNegOne_def, hcl_P]
    refine ⟨by decide, hΩ_open, ⟨x, hx_mem⟩, hfront_zero, isCompact_singleton,
      singleton_nonempty P, by simp [hP_ne.symm], by norm_num, by norm_num, ?_, by norm_num, ?_⟩
    · intro z hz Q hQ
      have hz_ge : (-17 / 20 : ℝ) ≤ ⟪z.1, P⟫_ℝ := hcl_sub hz
      rw [mem_singleton_iff] at hQ; subst hQ; rw [hP_norm]; linarith
    · rw [Metric.infDist_singleton, dist_zero_left, hP_norm]; norm_num
  · rw [isNearFieldRefractorEqNegOne_def, hcl_P]
    refine ⟨fun z hz ↦ ?_, fun z₀ _ ↦ ⟨P, mem_singleton P, b, ?_⟩⟩
    · have hge : (-17 / 20 : ℝ) ≤ ⟪z.1, P⟫_ℝ := hcl_sub hz
      refine ⟨semiHyperboloidProfile_pos (by dsimp [b]; linarith [hP_norm])
        (by dsimp [b]; linarith [hP_norm]) (by dsimp [b]; linarith), ?_⟩
      dsimp [ρ, b]; rw [semiHyperboloidProfile_def, hP_norm]
      have heq : ((-99 / 100 : ℝ) ^ 2 - 1 ^ 2) / (2 * (-99 / 100 - ⟪z.1, P⟫_ℝ)) =
          (1 - (-99 / 100 : ℝ) ^ 2) / (2 * (⟪z.1, P⟫_ℝ + 99 / 100)) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [heq, div_le_iff₀ (by linarith)]; linarith
    · rw [isSupportingSemiHyperboloid_def]
      exact ⟨by dsimp [b]; linarith [hP_norm], by dsimp [b]; linarith [hP_norm],
        fun z hz ↦ by have hge : (-17 / 20 : ℝ) ≤ ⟪z.1, P⟫_ℝ := hcl_sub hz; dsimp [b]; linarith,
        fun _ _ ↦ le_rfl, rfl⟩
  · intro hlip
    have hdist_le := hlip.dist_le_mul x (subset_closure hx_mem) y (subset_closure hy_mem)
    have hxy_dist : dist x y ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      refine (norm_sub_le x.1 y.1).trans ?_
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; norm_num
    have hρx : ρ x = 1 / 200 := by
      dsimp [ρ, b]; rw [semiHyperboloidProfile_def, hx_inner, hP_norm]; norm_num
    have hρy : ρ y = 199 / 3800 := by
      dsimp [ρ, b]; rw [semiHyperboloidProfile_def, hy_inner, hP_norm]; norm_num
    have hK_val : ((Real.toNNReal ((1 / 2 : ℝ) * |(b + ‖P‖) * ‖P‖ / (b - ‖P‖)|) : ℝ≥0) : ℝ) =
        1 / 398 := by rw [Real.coe_toNNReal _ (by positivity), hP_norm]; dsimp [b]; norm_num
    rw [hK_val, Real.dist_eq, hρx, hρy] at hdist_le
    have hbad : |(1 / 200 : ℝ) - 199 / 3800| ≤ (1 / 398 : ℝ) * 2 :=
      hdist_le.trans (by gcongr)
    norm_num at hbad

end

end Papers.arxiv_2603_10483
