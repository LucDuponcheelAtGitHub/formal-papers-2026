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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector Snell Law in Negative Refractive Index Media

This module formalizes Section 2 (*Snell law in vector form*) of Feida Jiang and Haokun Sui,
*Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material*,
`arXiv:2603.10483v1`.

Given two homogeneous isotropic media separated by an interface in $\mathbb{R}^n$ with relative
refractive index $\kappa = n_2 / n_1 < 0$, an incident unit ray direction $x \in S^{n-1}$ and a
refracted unit ray direction $m \in S^{n-1}$ across an interface with unit normal $\nu \in S^{n-1}$
pointing into the second medium satisfy $\langle x, \nu \rangle \ge 0$,
$\langle m, \nu \rangle \ge 0$, and the vector Snell equation
$$x - \kappa m = \Phi_\kappa(\langle x, \nu \rangle) \nu, \qquad
  \Phi_\kappa(t) = t + |\kappa| \sqrt{1 - \kappa^{-2}(1 - t^2)}.$$
We formalize $\Phi_\kappa$ (`snellPhi`), the refraction relation `IsSnellRefraction`, its
equivalence with the positive-multiplier vector Snell law and uniqueness of the unit normal when
$\kappa \ne -1$, the physical dot-product characterizations of refractive admissibility for
$\kappa < -1$ and $-1 < \kappa < 0$, and the strengthened pointwise and set-level conditions
ensuring strict incidence and refraction angle bounds.

## Main declarations

* `Papers.«arxiv-2603.10483».snellPhi`: the scalar multiplier
  $\Phi_\kappa(t) = t + |\kappa| \sqrt{1 - \kappa^{-2}(1 - t^2)}$ in the vector Snell law
  (`snellPhi_def`, `snellPhi_eq_add_sqrt`, `le_snellPhi`, `snellPhi_nonneg`, `continuous_snellPhi`).
* `Papers.«arxiv-2603.10483».norm_sub_smul_pos`: strict positivity $0 < \|x - \kappa m\|$ for unit
  vectors $x, m \in S^{n-1}$ and $\kappa < 0$ with $\kappa \ne -1$.
* `Papers.«arxiv-2603.10483».IsSnellRefraction`: the vector Snell refraction relation on
  `EuclideanSpace ℝ (Fin n)` (`isSnellRefraction_def`, `isSnellRefraction_iff`,
  `IsSnellRefraction.normal_eq`, `IsSnellRefraction.unique`,
  `eq_snellPhi_of_sub_smul_eq_smul`, `isSnellRefraction_iff_exists_pos_smul`).
* `Papers.«arxiv-2603.10483».exists_isSnellRefraction_iff_inner_ge_inv_kappa`,
  `Papers.«arxiv-2603.10483».exists_isSnellRefraction_iff_inner_ge_kappa`: necessary and sufficient
  inner product conditions $\kappa^{-1} \le \langle x, m \rangle$ (for $\kappa < -1$) and
  $\kappa \le \langle x, m \rangle$ (for $-1 < \kappa < 0$) for the existence of a refracting
  surface normal.
* `Papers.«arxiv-2603.10483».existsUnique_isSnellRefraction_of_inner_ge_inv_kappa_add`,
  `Papers.«arxiv-2603.10483».existsUnique_isSnellRefraction_of_inner_ge_kappa_add`,
  `Papers.«arxiv-2603.10483».existsUnique_isSnellRefraction_of_le_sInf_closure_lt_neg_one`,
  `Papers.«arxiv-2603.10483».existsUnique_isSnellRefraction_of_le_sInf_closure_gt_neg_one`:
  pointwise and uniform set-level strengthened refraction theorems with unique unit normal and
  strict positivity $0 < \langle x, \nu \rangle$ and $0 < \langle m, \nu \rangle$.

## Source correspondence

* `Section 2`, `(2.3)`, `(2.4)`, `(2.5)`:
  `snellPhi`, `snellPhi_eq_add_sqrt`, `IsSnellRefraction`, `eq_snellPhi_of_sub_smul_eq_smul`,
  `isSnellRefraction_iff_exists_pos_smul`.
* `Lemma 2.1`:
  `exists_isSnellRefraction_iff_inner_ge_inv_kappa` (part (a)),
  `exists_isSnellRefraction_iff_inner_ge_kappa` (part (b)).
* `Remark 2.1`, `(2.6)`, `(2.7)`:
  `existsUnique_isSnellRefraction_of_inner_ge_inv_kappa_add`,
  `existsUnique_isSnellRefraction_of_inner_ge_kappa_add`,
  `existsUnique_isSnellRefraction_of_le_sInf_closure_lt_neg_one`,
  `existsUnique_isSnellRefraction_of_le_sInf_closure_gt_neg_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_10483

open scoped InnerProductSpace

/-! ### Scalar Snell multiplier $\Phi_\kappa$ -/

/-- The scalar multiplier $\Phi_\kappa(t) = t + |\kappa| \sqrt{1 - \kappa^{-2}(1 - t^2)}$ appearing
in the vector Snell law $x - \kappa m = \Phi_\kappa(\langle x, \nu \rangle) \nu$ for relative
refractive index $\kappa$. -/
noncomputable def snellPhi (κ t : ℝ) : ℝ :=
  t + |κ| * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2))

/-- Unfolding equation for `snellPhi`. -/
theorem snellPhi_def (κ t : ℝ) :
    snellPhi κ t = t + |κ| * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2)) := by
  rw [snellPhi]

@[simp]
theorem snellPhi_zero_left (t : ℝ) : snellPhi 0 t = t := by
  simp [snellPhi_def]

@[simp]
theorem snellPhi_one_right (κ : ℝ) : snellPhi κ 1 = 1 + |κ| := by
  simp [snellPhi_def]

/-- For any nonzero relative refractive index $\kappa \ne 0$ and any $t \in \mathbb{R}$,
$\Phi_\kappa(t) = t + \sqrt{t^2 - (1 - \kappa^2)}$. When the radicand is negative, both square roots
evaluate to $0$. -/
theorem snellPhi_eq_add_sqrt {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    snellPhi κ t = t + Real.sqrt (t ^ 2 - (1 - κ ^ 2)) := by
  rw [snellPhi_def]
  congr 1
  calc
    |κ| * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2))
      = Real.sqrt (κ ^ 2) * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2)) := by
          rw [Real.sqrt_sq_eq_abs]
    _ = Real.sqrt (κ ^ 2 * (1 - κ⁻¹ ^ 2 * (1 - t ^ 2))) :=
          (Real.sqrt_mul (sq_nonneg κ) _).symm
    _ = Real.sqrt (t ^ 2 - (1 - κ ^ 2)) := by
          congr 1
          have h1 : κ ^ 2 * κ⁻¹ ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hκ, one_pow]
          linear_combination -(1 - t ^ 2) * h1

/-- For all $\kappa, t \in \mathbb{R}$, the Snell multiplier satisfies $t \le \Phi_\kappa(t)$. -/
theorem le_snellPhi (κ t : ℝ) : t ≤ snellPhi κ t := by
  rw [snellPhi_def]
  have h : 0 ≤ |κ| * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2)) := by positivity
  linarith

/-- Whenever $0 \le t$, the Snell multiplier $\Phi_\kappa(t)$ is nonnegative. -/
theorem snellPhi_nonneg {κ t : ℝ} (ht : 0 ≤ t) : 0 ≤ snellPhi κ t :=
  ht.trans (le_snellPhi κ t)

/-- Whenever $0 < t$, the Snell multiplier $\Phi_\kappa(t)$ is strictly positive. -/
theorem snellPhi_pos_of_pos {κ t : ℝ} (ht : 0 < t) : 0 < snellPhi κ t :=
  lt_of_lt_of_le ht (le_snellPhi κ t)

/-- When $\kappa < -1$ and $0 \le t$, the Snell multiplier $\Phi_\kappa(t)$ is strictly positive. -/
theorem snellPhi_pos_of_lt_neg_one {κ t : ℝ} (hκ : κ < -1) (ht : 0 ≤ t) :
    0 < snellPhi κ t := by
  have hκ0 : κ ≠ 0 := by linarith
  rw [snellPhi_eq_add_sqrt hκ0]
  have hrad : 0 < t ^ 2 - (1 - κ ^ 2) := by nlinarith
  have hsqrt : 0 < Real.sqrt (t ^ 2 - (1 - κ ^ 2)) := Real.sqrt_pos.mpr hrad
  linarith

/-- For each fixed $\kappa \in \mathbb{R}$, the map $t \mapsto \Phi_\kappa(t)$ is continuous. -/
theorem continuous_snellPhi (κ : ℝ) : Continuous (snellPhi κ) := by
  unfold snellPhi
  fun_prop

/-! ### Unit-sphere inner product and norm helpers -/

private lemma inner_self_eq_one_of_mem_sphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) : ⟪x, x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]

private lemma neg_one_le_inner_of_mem_sphere {n : ℕ} {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1) :
    -1 ≤ ⟪x, m⟫_ℝ := by
  have h := abs_real_inner_le_norm x m
  rw [mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hm, mul_one] at h
  exact neg_le_of_abs_le h

private lemma inner_left_sub_smul {n : ℕ} {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (κ : ℝ) :
    ⟪x, x - κ • m⟫_ℝ = 1 - κ * ⟪x, m⟫_ℝ := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_mem_sphere hx]

private lemma inner_right_sub_smul {n : ℕ} {x m : EuclideanSpace ℝ (Fin n)}
    (hm : m ∈ Metric.sphere 0 1) (κ : ℝ) :
    ⟪m, x - κ • m⟫_ℝ = ⟪x, m⟫_ℝ - κ := by
  rw [inner_sub_right, inner_smul_right, real_inner_comm m x,
    inner_self_eq_one_of_mem_sphere hm, mul_one]

private lemma norm_sub_smul_sq {n : ℕ} {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1) (κ : ℝ) :
    ‖x - κ • m‖ ^ 2 = 1 - 2 * κ * ⟪x, m⟫_ℝ + κ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_comm m x, inner_self_eq_one_of_mem_sphere hx,
    inner_self_eq_one_of_mem_sphere hm]
  simp only [conj_trivial]
  ring

/-- For unit vectors $x, m \in S^{n-1}$ and negative relative refractive index $\kappa < 0$ with
$\kappa \ne -1$, the refraction vector $x - \kappa m$ has strictly positive norm. -/
theorem norm_sub_smul_pos {n : ℕ} {κ : ℝ} (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1)
    {x m : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1)
    (hm : m ∈ Metric.sphere 0 1) :
    0 < ‖x - κ • m‖ := by
  have htri : |‖x‖ - ‖κ • m‖| ≤ ‖x - κ • m‖ := abs_norm_sub_norm_le x (κ • m)
  rw [mem_sphere_zero_iff_norm.mp hx, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp hm, mul_one, abs_of_neg hκ₀, sub_neg_eq_add] at htri
  have hne : 1 + κ ≠ 0 := by
    intro h0
    apply hκ₁
    linarith
  exact lt_of_lt_of_le (abs_pos.mpr hne) htri

/-! ### Vector Snell refraction relation -/

/-- The vector Snell refraction relation between an incident unit direction $x \in S^{n-1}$, a
refracted unit direction $m \in S^{n-1}$, and a unit interface normal $\nu \in S^{n-1}$ pointing
into the second medium, with relative refractive index $\kappa$: both rays propagate toward the
second medium ($\langle x, \nu \rangle \ge 0$ and $\langle m, \nu \rangle \ge 0$) and satisfy
$x - \kappa m = \Phi_\kappa(\langle x, \nu \rangle) \nu$. -/
def IsSnellRefraction {n : ℕ} (κ : ℝ) (x m ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Metric.sphere 0 1 ∧ m ∈ Metric.sphere 0 1 ∧ ν ∈ Metric.sphere 0 1 ∧
    0 ≤ ⟪x, ν⟫_ℝ ∧ 0 ≤ ⟪m, ν⟫_ℝ ∧ x - κ • m = snellPhi κ ⟪x, ν⟫_ℝ • ν

/-- Unfolding characterization of `IsSnellRefraction`. -/
theorem isSnellRefraction_def {n : ℕ} (κ : ℝ) (x m ν : EuclideanSpace ℝ (Fin n)) :
    IsSnellRefraction κ x m ν ↔
      x ∈ Metric.sphere 0 1 ∧ m ∈ Metric.sphere 0 1 ∧ ν ∈ Metric.sphere 0 1 ∧
        0 ≤ ⟪x, ν⟫_ℝ ∧ 0 ≤ ⟪m, ν⟫_ℝ ∧ x - κ • m = snellPhi κ ⟪x, ν⟫_ℝ • ν := by
  rw [IsSnellRefraction]

theorem isSnellRefraction_iff {n : ℕ} {κ : ℝ} {x m ν : EuclideanSpace ℝ (Fin n)} :
    IsSnellRefraction κ x m ν ↔
      x ∈ Metric.sphere 0 1 ∧ m ∈ Metric.sphere 0 1 ∧ ν ∈ Metric.sphere 0 1 ∧
        0 ≤ ⟪x, ν⟫_ℝ ∧ 0 ≤ ⟪m, ν⟫_ℝ ∧ x - κ • m = snellPhi κ ⟪x, ν⟫_ℝ • ν :=
  isSnellRefraction_def κ x m ν

/-- If $x, m, \nu \in S^{n-1}$ satisfy $x - \kappa m = \lambda \nu$ with $\kappa < 0$,
$\langle x, \nu \rangle \ge 0$, and $\langle m, \nu \rangle \ge 0$, then the scalar multiplier
$\lambda$ satisfies $\lambda = \langle x, \nu \rangle - \kappa \langle m, \nu \rangle \ge
\langle x, \nu \rangle$, the quadratic equation
$\lambda^2 - 2 \langle x, \nu \rangle \lambda + (1 - \kappa^2) = 0$, the completed-square identity
$(\lambda - \langle x, \nu \rangle)^2 = \langle x, \nu \rangle^2 - (1 - \kappa^2)$, and hence
$\lambda = \Phi_\kappa(\langle x, \nu \rangle) = \|x - \kappa m\|$. -/
theorem eq_snellPhi_of_sub_smul_eq_smul {n : ℕ} {κ lam : ℝ} (hκ : κ < 0)
    {x m ν : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1)
    (hm : m ∈ Metric.sphere 0 1) (hν : ν ∈ Metric.sphere 0 1)
    (hxν : 0 ≤ ⟪x, ν⟫_ℝ) (hmν : 0 ≤ ⟪m, ν⟫_ℝ) (h : x - κ • m = lam • ν) :
    lam = ⟪x, ν⟫_ℝ - κ * ⟪m, ν⟫_ℝ ∧
      ⟪x, ν⟫_ℝ ≤ lam ∧
      lam ^ 2 - 2 * ⟪x, ν⟫_ℝ * lam + (1 - κ ^ 2) = 0 ∧
      (lam - ⟪x, ν⟫_ℝ) ^ 2 = ⟪x, ν⟫_ℝ ^ 2 - (1 - κ ^ 2) ∧
      lam = snellPhi κ ⟪x, ν⟫_ℝ ∧
      lam = ‖x - κ • m‖ := by
  have hlam_inner : lam = ⟪x, ν⟫_ℝ - κ * ⟪m, ν⟫_ℝ := by
    have h1 : ⟪x - κ • m, ν⟫_ℝ = ⟪lam • ν, ν⟫_ℝ := congrArg (⟪·, ν⟫_ℝ) h
    rw [inner_sub_left, inner_smul_left, inner_smul_left,
      inner_self_eq_one_of_mem_sphere hν] at h1
    simpa only [conj_trivial, mul_one] using h1.symm
  have hge : ⟪x, ν⟫_ℝ ≤ lam := by nlinarith
  have hquad : lam ^ 2 - 2 * ⟪x, ν⟫_ℝ * lam + (1 - κ ^ 2) = 0 := by
    have hx_sub : x - lam • ν = κ • m := by
      rw [sub_eq_iff_eq_add.mp h, add_sub_cancel_left]
    have hsq : ‖x - lam • ν‖ ^ 2 = ‖κ • m‖ ^ 2 := congrArg (fun v ↦ ‖v‖ ^ 2) hx_sub
    rw [norm_sub_smul_sq hx hν lam, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp hm, mul_one, sq_abs] at hsq
    linarith
  have hcomp : (lam - ⟪x, ν⟫_ℝ) ^ 2 = ⟪x, ν⟫_ℝ ^ 2 - (1 - κ ^ 2) := by
    linarith [hquad]
  have hphi : lam = snellPhi κ ⟪x, ν⟫_ℝ := by
    have hsub_nonneg : 0 ≤ lam - ⟪x, ν⟫_ℝ := sub_nonneg.mpr hge
    have hsqrt : lam - ⟪x, ν⟫_ℝ = Real.sqrt (⟪x, ν⟫_ℝ ^ 2 - (1 - κ ^ 2)) := by
      rw [← hcomp, Real.sqrt_sq hsub_nonneg]
    rw [snellPhi_eq_add_sqrt hκ.ne]
    linarith
  have hnorm : lam = ‖x - κ • m‖ := by
    have hlam_nonneg : 0 ≤ lam := hxν.trans hge
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_nonneg,
      mem_sphere_zero_iff_norm.mp hν, mul_one]
  exact ⟨hlam_inner, hge, hquad, hcomp, hphi, hnorm⟩

/-- Under `IsSnellRefraction κ x m ν`, the incident direction $x$ lies on the unit sphere. -/
theorem IsSnellRefraction.incident_mem_sphere {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    x ∈ Metric.sphere 0 1 := by
  exact (isSnellRefraction_def κ x m ν |>.mp h).1

/-- Under `IsSnellRefraction κ x m ν`, the refracted direction $m$ lies on the unit sphere. -/
theorem IsSnellRefraction.refracted_mem_sphere {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    m ∈ Metric.sphere 0 1 := by
  exact (isSnellRefraction_def κ x m ν |>.mp h).2.1

/-- Under `IsSnellRefraction κ x m ν`, the interface normal $\nu$ lies on the unit sphere. -/
theorem IsSnellRefraction.normal_mem_sphere {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    ν ∈ Metric.sphere 0 1 := by
  exact (isSnellRefraction_def κ x m ν |>.mp h).2.2.1

/-- Under `IsSnellRefraction κ x m ν`, the incident angle satisfies
$\langle x, \nu \rangle \ge 0$. -/
theorem IsSnellRefraction.inner_incident_nonneg {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    0 ≤ ⟪x, ν⟫_ℝ := by
  exact (isSnellRefraction_def κ x m ν |>.mp h).2.2.2.1

/-- Under `IsSnellRefraction κ x m ν`, the refracted angle satisfies
$\langle m, \nu \rangle \ge 0$. -/
theorem IsSnellRefraction.inner_refracted_nonneg {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    0 ≤ ⟪m, ν⟫_ℝ := by
  exact (isSnellRefraction_def κ x m ν |>.mp h).2.2.2.2.1

/-- Under `IsSnellRefraction κ x m ν`, $x - \kappa m = \Phi_\kappa(\langle x, \nu \rangle) \nu$. -/
theorem IsSnellRefraction.sub_smul_eq {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    x - κ • m = snellPhi κ ⟪x, ν⟫_ℝ • ν := by
  exact (isSnellRefraction_def κ x m ν |>.mp h).2.2.2.2.2

/-- Under `IsSnellRefraction κ x m ν`, $\|x - \kappa m\| = \Phi_\kappa(\langle x, \nu \rangle)$. -/
theorem IsSnellRefraction.norm_sub_smul {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    ‖x - κ • m‖ = snellPhi κ ⟪x, ν⟫_ℝ := by
  rw [h.sub_smul_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (snellPhi_nonneg h.inner_incident_nonneg),
    mem_sphere_zero_iff_norm.mp h.normal_mem_sphere, mul_one]

/-- Under `IsSnellRefraction κ x m ν`, $\|x - \kappa m\| \langle x, \nu \rangle =
1 - \kappa \langle x, m \rangle$. -/
theorem IsSnellRefraction.norm_mul_inner_incident {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    ‖x - κ • m‖ * ⟪x, ν⟫_ℝ = 1 - κ * ⟪x, m⟫_ℝ := by
  rw [h.norm_sub_smul, ← inner_smul_right, ← h.sub_smul_eq,
    inner_left_sub_smul h.incident_mem_sphere]

/-- Under `IsSnellRefraction κ x m ν`, $\|x - \kappa m\| \langle m, \nu \rangle =
\langle x, m \rangle - \kappa$. -/
theorem IsSnellRefraction.norm_mul_inner_refracted {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    ‖x - κ • m‖ * ⟪m, ν⟫_ℝ = ⟪x, m⟫_ℝ - κ := by
  rw [h.norm_sub_smul, ← inner_smul_right, ← h.sub_smul_eq,
    inner_right_sub_smul h.refracted_mem_sphere]

/-- Under `IsSnellRefraction κ x m ν` with $\kappa \ne 0$, the refracted unit direction is
determined by $x$ and $\nu$ via $m = \kappa^{-1} (x - \Phi_\kappa(\langle x, \nu \rangle) \nu)$. -/
theorem IsSnellRefraction.refracted_eq {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) (hκ : κ ≠ 0) :
    m = κ⁻¹ • (x - snellPhi κ ⟪x, ν⟫_ℝ • ν) := by
  have hkm : κ • m = x - snellPhi κ ⟪x, ν⟫_ℝ • ν := by
    rw [← h.sub_smul_eq, sub_sub_cancel]
  rw [← hkm, inv_smul_smul₀ hκ]

/-- Under `IsSnellRefraction κ x m ν` with $\kappa \ne 0$, the dot product $\langle x, m \rangle$
equals $\kappa^{-1} (1 - \Phi_\kappa(\langle x, \nu \rangle) \langle x, \nu \rangle)$. -/
theorem IsSnellRefraction.inner_incident_refracted_eq {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) (hκ : κ ≠ 0) :
    ⟪x, m⟫_ℝ = κ⁻¹ * (1 - snellPhi κ ⟪x, ν⟫_ℝ * ⟪x, ν⟫_ℝ) := by
  rw [h.refracted_eq hκ, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_self_eq_one_of_mem_sphere h.incident_mem_sphere]

/-- When `IsSnellRefraction κ x m ν` holds and $x - \kappa m \ne 0$, the unit normal $\nu$ is
uniquely given by $\|x - \kappa m\|^{-1} (x - \kappa m)$. -/
theorem IsSnellRefraction.normal_eq {n : ℕ} {κ : ℝ} {x m ν : EuclideanSpace ℝ (Fin n)}
    (h : IsSnellRefraction κ x m ν) (hxm : x - κ • m ≠ 0) :
    ν = ‖x - κ • m‖⁻¹ • (x - κ • m) := by
  have hnorm_ne : ‖x - κ • m‖ ≠ 0 := norm_ne_zero_iff.mpr hxm
  have hsub : x - κ • m = ‖x - κ • m‖ • ν := by
    rw [h.norm_sub_smul]
    exact h.sub_smul_eq
  nth_rw 2 [hsub]
  rw [smul_smul, inv_mul_cancel₀ hnorm_ne, one_smul]

/-- When `IsSnellRefraction κ x m ν` holds with $\kappa < 0$ and $\kappa \ne -1$, the unit normal
$\nu$ equals $\|x - \kappa m\|^{-1} (x - \kappa m)$. -/
theorem IsSnellRefraction.normal_eq_of_ne_neg_one {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν)
    (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) :
    ν = ‖x - κ • m‖⁻¹ • (x - κ • m) :=
  h.normal_eq (norm_pos_iff.mp
    (norm_sub_smul_pos hκ₀ hκ₁ h.incident_mem_sphere h.refracted_mem_sphere))

/-- Uniqueness of the refracting unit normal when $x - \kappa m \ne 0$. -/
theorem IsSnellRefraction.unique {n : ℕ} {κ : ℝ} {x m ν₁ ν₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsSnellRefraction κ x m ν₁) (h₂ : IsSnellRefraction κ x m ν₂)
    (hxm : x - κ • m ≠ 0) :
    ν₁ = ν₂ := by
  rw [h₁.normal_eq hxm, h₂.normal_eq hxm]

/-- Uniqueness of the refracting unit normal when $\kappa < 0$ and $\kappa \ne -1$. -/
theorem IsSnellRefraction.unique_of_ne_neg_one {n : ℕ} {κ : ℝ}
    {x m ν₁ ν₂ : EuclideanSpace ℝ (Fin n)} (h₁ : IsSnellRefraction κ x m ν₁)
    (h₂ : IsSnellRefraction κ x m ν₂) (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) :
    ν₁ = ν₂ :=
  h₁.unique h₂ (norm_pos_iff.mp
    (norm_sub_smul_pos hκ₀ hκ₁ h₁.incident_mem_sphere h₁.refracted_mem_sphere))

/-- For unit vectors $x, m, \nu \in S^{n-1}$ satisfying $\langle x, \nu \rangle \ge 0$,
$\langle m, \nu \rangle \ge 0$, $\kappa < 0$, and $x - \kappa m \ne 0$, `IsSnellRefraction` is
equivalent to the vector Snell law $\exists \lambda > 0,\; x - \kappa m = \lambda \nu$. -/
theorem isSnellRefraction_iff_exists_pos_smul_of_sub_smul_ne_zero {n : ℕ} {κ : ℝ}
    (hκ : κ < 0) {x m ν : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1)
    (hν : ν ∈ Metric.sphere 0 1) (hxν : 0 ≤ ⟪x, ν⟫_ℝ) (hmν : 0 ≤ ⟪m, ν⟫_ℝ)
    (hxm : x - κ • m ≠ 0) :
    IsSnellRefraction κ x m ν ↔ ∃ lam : ℝ, 0 < lam ∧ x - κ • m = lam • ν := by
  constructor
  · intro h
    refine ⟨snellPhi κ ⟪x, ν⟫_ℝ, ?_, h.sub_smul_eq⟩
    rw [← h.norm_sub_smul]
    exact norm_pos_iff.mpr hxm
  · rintro ⟨lam, -, hlam⟩
    have hphi := (eq_snellPhi_of_sub_smul_eq_smul hκ hx hm hν hxν hmν hlam).2.2.2.2.1
    exact ⟨hx, hm, hν, hxν, hmν, hphi ▸ hlam⟩

/-- For unit vectors $x, m, \nu \in S^{n-1}$ satisfying $\langle x, \nu \rangle \ge 0$ and
$\langle m, \nu \rangle \ge 0$, and negative relative refractive index $\kappa < 0$ with
$\kappa \ne -1$, `IsSnellRefraction` is equivalent to
$\exists \lambda > 0,\; x - \kappa m = \lambda \nu$. -/
theorem isSnellRefraction_iff_exists_pos_smul {n : ℕ} {κ : ℝ}
    (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) {x m ν : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1)
    (hν : ν ∈ Metric.sphere 0 1) (hxν : 0 ≤ ⟪x, ν⟫_ℝ) (hmν : 0 ≤ ⟪m, ν⟫_ℝ) :
    IsSnellRefraction κ x m ν ↔ ∃ lam : ℝ, 0 < lam ∧ x - κ • m = lam • ν :=
  isSnellRefraction_iff_exists_pos_smul_of_sub_smul_ne_zero hκ₀ hx hm hν hxν hmν
    (norm_pos_iff.mp (norm_sub_smul_pos hκ₀ hκ₁ hx hm))

/-! ### Necessary and sufficient dot-product conditions for refraction -/

/-- Under `IsSnellRefraction κ x m ν` with $\kappa < 0$, the incident-refracted inner product
satisfies $\kappa^{-1} \le \langle x, m \rangle$. -/
theorem IsSnellRefraction.inv_kappa_le_inner {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) (hκ : κ < 0) :
    κ⁻¹ ≤ ⟪x, m⟫_ℝ := by
  have hprod : 0 ≤ 1 - κ * ⟪x, m⟫_ℝ := by
    rw [← h.norm_mul_inner_incident]
    exact mul_nonneg (norm_nonneg _) h.inner_incident_nonneg
  have hmul : κ * ⟪x, m⟫_ℝ ≤ κ * κ⁻¹ := by
    rw [mul_inv_cancel₀ hκ.ne]
    linarith
  exact (mul_le_mul_left_of_neg hκ).mp hmul

/-- Under `IsSnellRefraction κ x m ν`, the incident-refracted inner product satisfies
$\kappa \le \langle x, m \rangle$. -/
theorem IsSnellRefraction.kappa_le_inner {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν) :
    κ ≤ ⟪x, m⟫_ℝ := by
  have hprod : 0 ≤ ⟪x, m⟫_ℝ - κ := by
    rw [← h.norm_mul_inner_refracted]
    exact mul_nonneg (norm_nonneg _) h.inner_refracted_nonneg
  linarith

private lemma isSnellRefraction_norm_inv_smul_of_bounds {n : ℕ} {κ : ℝ}
    (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1)
    (hinv : κ⁻¹ ≤ ⟪x, m⟫_ℝ) (hkap : κ ≤ ⟪x, m⟫_ℝ) :
    IsSnellRefraction κ x m (‖x - κ • m‖⁻¹ • (x - κ • m)) := by
  set L := ‖x - κ • m‖
  have hL_pos : 0 < L := norm_sub_smul_pos hκ₀ hκ₁ hx hm
  have hν : L⁻¹ • (x - κ • m) ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL_pos), inv_mul_cancel₀ hL_pos.ne']
  have hxν : 0 ≤ ⟪x, L⁻¹ • (x - κ • m)⟫_ℝ := by
    rw [inner_smul_right, inner_left_sub_smul hx]
    have hkm : κ * ⟪x, m⟫_ℝ ≤ 1 := by
      have hmul := mul_le_mul_of_nonpos_left hinv hκ₀.le
      rwa [mul_inv_cancel₀ hκ₀.ne] at hmul
    exact mul_nonneg (inv_nonneg.mpr hL_pos.le) (sub_nonneg.mpr hkm)
  have hmν : 0 ≤ ⟪m, L⁻¹ • (x - κ • m)⟫_ℝ := by
    rw [inner_smul_right, inner_right_sub_smul hm]
    exact mul_nonneg (inv_nonneg.mpr hL_pos.le) (sub_nonneg.mpr hkap)
  rw [isSnellRefraction_iff_exists_pos_smul hκ₀ hκ₁ hx hm hν hxν hmν]
  refine ⟨L, hL_pos, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]

/-- Explicit unit normal construction for $\kappa < -1$: when $x, m \in S^{n-1}$ satisfy
$\kappa^{-1} \le \langle x, m \rangle$, the normalized vector
$\|x - \kappa m\|^{-1}(x - \kappa m)$ satisfies `IsSnellRefraction`. -/
theorem isSnellRefraction_norm_inv_smul_of_lt_neg_one {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x m : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1)
    (hm : m ∈ Metric.sphere 0 1) (hxm : κ⁻¹ ≤ ⟪x, m⟫_ℝ) :
    IsSnellRefraction κ x m (‖x - κ • m‖⁻¹ • (x - κ • m)) := by
  have hκ₀ : κ < 0 := by linarith
  have hκ₁ : κ ≠ -1 := by linarith
  have hcs : -1 ≤ ⟪x, m⟫_ℝ := neg_one_le_inner_of_mem_sphere hx hm
  exact isSnellRefraction_norm_inv_smul_of_bounds hκ₀ hκ₁ hx hm hxm (by linarith)

/-- Explicit unit normal construction for $-1 < \kappa < 0$: when $x, m \in S^{n-1}$ satisfy
$\kappa \le \langle x, m \rangle$, the normalized vector $\|x - \kappa m\|^{-1}(x - \kappa m)$
satisfies `IsSnellRefraction`. -/
theorem isSnellRefraction_norm_inv_smul_of_gt_neg_one {n : ℕ} {κ : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1) (hxm : κ ≤ ⟪x, m⟫_ℝ) :
    IsSnellRefraction κ x m (‖x - κ • m‖⁻¹ • (x - κ • m)) := by
  have hne : κ ≠ -1 := by linarith
  have hinv_lt_neg_one : κ⁻¹ < -1 := by
    have hmul : (-1 : ℝ) * κ < 1 := by nlinarith
    have hdiv : (-1 * κ) * κ⁻¹ > 1 * κ⁻¹ := mul_lt_mul_of_neg_right hmul (inv_lt_zero.mpr hκ₀)
    rwa [mul_assoc, mul_inv_cancel₀ hκ₀.ne, mul_one, one_mul] at hdiv
  exact isSnellRefraction_norm_inv_smul_of_bounds hκ₀ hne hx hm (by linarith) hxm

/-- For relative refractive index $\kappa < -1$ and unit directions $x, m \in S^{n-1}$, there
exists a unit normal $\nu \in S^{n-1}$ satisfying `IsSnellRefraction κ x m ν` if and only if
$\kappa^{-1} \le \langle x, m \rangle$. -/
theorem exists_isSnellRefraction_iff_inner_ge_inv_kappa {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {x m : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1)
    (hm : m ∈ Metric.sphere 0 1) :
    (∃ ν, IsSnellRefraction κ x m ν) ↔ κ⁻¹ ≤ ⟪x, m⟫_ℝ := by
  constructor
  · rintro ⟨ν, hν⟩
    exact hν.inv_kappa_le_inner (by linarith)
  · intro hxm
    exact ⟨‖x - κ • m‖⁻¹ • (x - κ • m),
      isSnellRefraction_norm_inv_smul_of_lt_neg_one hκ hx hm hxm⟩

/-- For relative refractive index $-1 < \kappa < 0$ and unit directions $x, m \in S^{n-1}$, there
exists a unit normal $\nu \in S^{n-1}$ satisfying `IsSnellRefraction κ x m ν` if and only if
$\kappa \le \langle x, m \rangle$. -/
theorem exists_isSnellRefraction_iff_inner_ge_kappa {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₀ : κ < 0) {x m : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1)
    (hm : m ∈ Metric.sphere 0 1) :
    (∃ ν, IsSnellRefraction κ x m ν) ↔ κ ≤ ⟪x, m⟫_ℝ := by
  constructor
  · rintro ⟨ν, hν⟩
    exact hν.kappa_le_inner
  · intro hxm
    exact ⟨‖x - κ • m‖⁻¹ • (x - κ • m),
      isSnellRefraction_norm_inv_smul_of_gt_neg_one hκ₁ hκ₀ hx hm hxm⟩

/-! ### Strengthened refraction bounds and strict angle positivity -/

/-- Under `IsSnellRefraction κ x m ν` with $\kappa < -1$ and strict dot-product bound
$\kappa^{-1} < \langle x, m \rangle$, both incidence and refraction angles are strictly acute:
$0 < \langle x, \nu \rangle$ and $0 < \langle m, \nu \rangle$. -/
theorem IsSnellRefraction.inner_pos_of_lt_neg_one {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν)
    (hκ : κ < -1) (hxm : κ⁻¹ < ⟪x, m⟫_ℝ) :
    0 < ⟪x, ν⟫_ℝ ∧ 0 < ⟪m, ν⟫_ℝ := by
  have hκ₀ : κ < 0 := by linarith
  have hL : 0 < ‖x - κ • m‖ :=
    norm_sub_smul_pos hκ₀ (by linarith) h.incident_mem_sphere h.refracted_mem_sphere
  have hcs : -1 ≤ ⟪x, m⟫_ℝ :=
    neg_one_le_inner_of_mem_sphere h.incident_mem_sphere h.refracted_mem_sphere
  constructor
  · have hkm : κ * ⟪x, m⟫_ℝ < 1 := by
      have hmul : κ * ⟪x, m⟫_ℝ < κ * κ⁻¹ := mul_lt_mul_of_neg_left hxm hκ₀
      rwa [mul_inv_cancel₀ hκ₀.ne] at hmul
    have hprod : 0 < ‖x - κ • m‖ * ⟪x, ν⟫_ℝ := by
      rw [h.norm_mul_inner_incident]
      linarith
    exact pos_of_mul_pos_right hprod hL.le
  · have hprod : 0 < ‖x - κ • m‖ * ⟪m, ν⟫_ℝ := by
      rw [h.norm_mul_inner_refracted]
      linarith
    exact pos_of_mul_pos_right hprod hL.le

/-- Under `IsSnellRefraction κ x m ν` with $-1 < \kappa < 0$ and strict dot-product bound
$\kappa < \langle x, m \rangle$, both incidence and refraction angles are strictly acute:
$0 < \langle x, \nu \rangle$ and $0 < \langle m, \nu \rangle$. -/
theorem IsSnellRefraction.inner_pos_of_gt_neg_one {n : ℕ} {κ : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (h : IsSnellRefraction κ x m ν)
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hxm : κ < ⟪x, m⟫_ℝ) :
    0 < ⟪x, ν⟫_ℝ ∧ 0 < ⟪m, ν⟫_ℝ := by
  have hL : 0 < ‖x - κ • m‖ :=
    norm_sub_smul_pos hκ₀ (by linarith) h.incident_mem_sphere h.refracted_mem_sphere
  have hinv_lt_neg_one : κ⁻¹ < -1 := by
    have hmul : (-1 : ℝ) * κ < 1 := by nlinarith
    have hdiv : (-1 * κ) * κ⁻¹ > 1 * κ⁻¹ := mul_lt_mul_of_neg_right hmul (inv_lt_zero.mpr hκ₀)
    rwa [mul_assoc, mul_inv_cancel₀ hκ₀.ne, mul_one, one_mul] at hdiv
  constructor
  · have hkm : κ * ⟪x, m⟫_ℝ < 1 := by
      have hlt : κ⁻¹ < ⟪x, m⟫_ℝ := by linarith
      have hmul : κ * ⟪x, m⟫_ℝ < κ * κ⁻¹ := mul_lt_mul_of_neg_left hlt hκ₀
      rwa [mul_inv_cancel₀ hκ₀.ne] at hmul
    have hprod : 0 < ‖x - κ • m‖ * ⟪x, ν⟫_ℝ := by
      rw [h.norm_mul_inner_incident]
      linarith
    exact pos_of_mul_pos_right hprod hL.le
  · have hprod : 0 < ‖x - κ • m‖ * ⟪m, ν⟫_ℝ := by
      rw [h.norm_mul_inner_refracted]
      linarith
    exact pos_of_mul_pos_right hprod hL.le

/-- Pointwise strengthened refraction theorem for $\kappa < -1$: if $\varepsilon > 0$ and unit
vectors $x, m \in S^{n-1}$ satisfy $\kappa^{-1} + \varepsilon \le \langle x, m \rangle$, then there
exists a unique unit normal $\nu \in S^{n-1}$ satisfying `IsSnellRefraction κ x m ν`, and it
satisfies strict angle bounds $0 < \langle x, \nu \rangle$ and $0 < \langle m, \nu \rangle$. -/
theorem existsUnique_isSnellRefraction_of_inner_ge_inv_kappa_add {n : ℕ} {κ ε : ℝ}
    (hκ : κ < -1) (hε : 0 < ε) {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1)
    (hxm : κ⁻¹ + ε ≤ ⟪x, m⟫_ℝ) :
    ∃! ν, IsSnellRefraction κ x m ν ∧ 0 < ⟪x, ν⟫_ℝ ∧ 0 < ⟪m, ν⟫_ℝ := by
  have hSnell := isSnellRefraction_norm_inv_smul_of_lt_neg_one hκ hx hm (by linarith)
  have hpos := hSnell.inner_pos_of_lt_neg_one hκ (by linarith)
  refine ⟨‖x - κ • m‖⁻¹ • (x - κ • m), ⟨hSnell, hpos⟩, ?_⟩
  rintro ν' ⟨hSnell', -⟩
  exact hSnell'.unique_of_ne_neg_one hSnell (by linarith) (by linarith)

/-- Pointwise strengthened refraction theorem for $-1 < \kappa < 0$: if $\varepsilon > 0$ and unit
vectors $x, m \in S^{n-1}$ satisfy $\kappa + \varepsilon \le \langle x, m \rangle$, then there
exists a unique unit normal $\nu \in S^{n-1}$ satisfying `IsSnellRefraction κ x m ν`, and it
satisfies strict angle bounds $0 < \langle x, \nu \rangle$ and $0 < \langle m, \nu \rangle$. -/
theorem existsUnique_isSnellRefraction_of_inner_ge_kappa_add {n : ℕ} {κ ε : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hε : 0 < ε) {x m : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1)
    (hxm : κ + ε ≤ ⟪x, m⟫_ℝ) :
    ∃! ν, IsSnellRefraction κ x m ν ∧ 0 < ⟪x, ν⟫_ℝ ∧ 0 < ⟪m, ν⟫_ℝ := by
  have hSnell := isSnellRefraction_norm_inv_smul_of_gt_neg_one hκ₁ hκ₀ hx hm (by linarith)
  have hpos := hSnell.inner_pos_of_gt_neg_one hκ₁ hκ₀ (by linarith)
  refine ⟨‖x - κ • m‖⁻¹ • (x - κ • m), ⟨hSnell, hpos⟩, ?_⟩
  rintro ν' ⟨hSnell', -⟩
  exact hSnell'.unique_of_ne_neg_one hSnell hκ₀ (by linarith)

private lemma bddBelow_image_inner_sphere {n : ℕ}
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    BddBelow ((fun p ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)),
      (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' S) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨⟨x, m⟩, -, rfl⟩
  exact neg_one_le_inner_of_mem_sphere x.2 m.2

private lemma le_inner_of_le_sInf_closure {n : ℕ} {c : ℝ}
    {Ω Ω_star : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hinf : c ≤ sInf ((fun p ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)),
      (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' (closure Ω ×ˢ closure Ω_star)))
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : x ∈ closure Ω) (hm : m ∈ closure Ω_star) :
    c ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  hinf.trans (csInf_le (bddBelow_image_inner_sphere (closure Ω ×ˢ closure Ω_star))
    ⟨(x, m), ⟨hx, hm⟩, rfl⟩)

/-- Uniform set-level strengthened refraction theorem for $\kappa < -1$: if $\Omega, \Omega^\ast
\subseteq S^{n-1}$ satisfy
$\inf_{x \in \overline{\Omega},\, m \in \overline{\Omega^\ast}} \langle x, m \rangle \ge
\kappa^{-1} + \varepsilon$ for some $\varepsilon > 0$, then for every $x \in \overline{\Omega}$ and
$m \in \overline{\Omega^\ast}$ there exists a unique unit normal $\nu \in S^{n-1}$ satisfying
`IsSnellRefraction κ x m ν` together with $0 < \langle x, \nu \rangle$ and
$0 < \langle m, \nu \rangle$. -/
theorem existsUnique_isSnellRefraction_of_le_sInf_closure_lt_neg_one {n : ℕ} {κ ε : ℝ}
    (hκ : κ < -1) (hε : 0 < ε)
    {Ω Ω_star : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hinf : κ⁻¹ + ε ≤
      sInf ((fun p ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)),
        (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' (closure Ω ×ˢ closure Ω_star)))
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : x ∈ closure Ω) (hm : m ∈ closure Ω_star) :
    ∃! ν,
      IsSnellRefraction κ (x : EuclideanSpace ℝ (Fin n))
        (m : EuclideanSpace ℝ (Fin n)) ν ∧
        0 < ⟪(x : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ ∧
        0 < ⟪(m : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ :=
  existsUnique_isSnellRefraction_of_inner_ge_inv_kappa_add hκ hε x.2 m.2
    (le_inner_of_le_sInf_closure hinf hx hm)

/-- Uniform set-level strengthened refraction theorem for $-1 < \kappa < 0$: if $\Omega, \Omega^\ast
\subseteq S^{n-1}$ satisfy
$\inf_{x \in \overline{\Omega},\, m \in \overline{\Omega^\ast}} \langle x, m \rangle \ge
\kappa + \varepsilon$ for some $\varepsilon > 0$, then for every $x \in \overline{\Omega}$ and
$m \in \overline{\Omega^\ast}$ there exists a unique unit normal $\nu \in S^{n-1}$ satisfying
`IsSnellRefraction κ x m ν` together with $0 < \langle x, \nu \rangle$ and
$0 < \langle m, \nu \rangle$. -/
theorem existsUnique_isSnellRefraction_of_le_sInf_closure_gt_neg_one {n : ℕ} {κ ε : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hε : 0 < ε)
    {Ω Ω_star : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hinf : κ + ε ≤
      sInf ((fun p ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)),
        (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' (closure Ω ×ˢ closure Ω_star)))
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : x ∈ closure Ω) (hm : m ∈ closure Ω_star) :
    ∃! ν,
      IsSnellRefraction κ (x : EuclideanSpace ℝ (Fin n))
        (m : EuclideanSpace ℝ (Fin n)) ν ∧
        0 < ⟪(x : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ ∧
        0 < ⟪(m : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ :=
  existsUnique_isSnellRefraction_of_inner_ge_kappa_add hκ₁ hκ₀ hε x.2 m.2
    (le_inner_of_le_sInf_closure hinf hx hm)

end Papers.arxiv_2603_10483
