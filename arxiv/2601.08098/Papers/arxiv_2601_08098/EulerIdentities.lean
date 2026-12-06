module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.Applications
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler Equation Specializations and Supercritical Non-Existence

This module formalizes the Euler differential equation $L[\psi] = 0$ and its
classical, Peletier–Serrin, and two-dimensional logarithmic Pohozhaev specializations from
Section 2 of `arXiv:2601.08098v1` (`p-Pohozhaev5.tex:209-225`), together with Remark 2's
supercritical non-existence for all $\lambda \le \pi^2 / 4$ (`p-Pohozhaev5.tex:174`).

## Main declarations

* `Papers.arxiv_2601_08098.pohozhaev_laplace_of_euler_eq_zero`: reduction when $L[\psi] = 0$.
* `Papers.arxiv_2601_08098.eulerOperatorLaplace_id` and
  `Papers.arxiv_2601_08098.pohozhaev_laplace_classical`: classical radial Pohozhaev identity
  for $\psi(r) = r$.
* `Papers.arxiv_2601_08098.eq_zero_of_radial_supercritical_le_quarter_pi_sq`: Remark 2
  supercritical ($p > 5$) non-existence for all $\lambda \le \pi^2 / 4$.
* `Papers.arxiv_2601_08098.eulerOperatorLaplace_pow_pred` and
  `Papers.arxiv_2601_08098.pohozhaev_laplace_peletier_serrin`: Peletier–Serrin identity for
  $\psi(r) = r^{n - 1}$ ($n \ge 3$).
* `Papers.arxiv_2601_08098.eulerOperatorLaplace_dim2_mul_log` and
  `Papers.arxiv_2601_08098.pohozhaev_laplace_dim2_mul_log`: two-dimensional ($n = 2$)
  Euler basis $\psi(r) = r \ln r$ and logarithmic Pohozhaev identity.

## Source correspondence

* `p-Pohozhaev5.tex:174`: Remark 2 (`eq_zero_of_radial_supercritical_le_quarter_pi_sq`).
* `p-Pohozhaev5.tex:209-225`: Euler-equation specializations
  (`pohozhaev_laplace_of_euler_eq_zero`, `eulerOperatorLaplace_id`,
  `pohozhaev_laplace_classical`, `eulerOperatorLaplace_pow_pred`,
  `pohozhaev_laplace_peletier_serrin`, `eulerOperatorLaplace_dim2_mul_log`,
  `pohozhaev_laplace_dim2_mul_log`).

## Formalization Notes

None; for $n = 2$, $\psi(r) = r \ln r$ belongs to $C^0[0, 1] \cap C^\infty(0, 1]$, and
`pohozhaev_laplace_dim2_mul_log` proves the resulting identity directly on $(0, 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral MeasureTheory

private theorem ae_imp_Ioo_uIoc' :
    ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) 1 → r ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [compl_mem_ae_iff]
    simp
  filter_upwards [h1] with r hr_ne hmem
  rw [uIoc_of_le zero_le_one] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hr_ne⟩

/-- Simplification of the generalized radial Laplace Pohozhaev identity when $\psi$ solves the
Euler equation $L[\psi] = 0$ on $(0, 1)$. -/
theorem pohozhaev_laplace_of_euler_eq_zero {n : ℕ} (hn : 2 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1))
    (heuler : ∀ r ∈ Ioo (0 : ℝ) 1, eulerOperatorLaplace n ψ r = 0) :
    (∫ r in (0 : ℝ)..1,
        (2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
          (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
            u r * f (u r))) =
      ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
  rw [← pohozhaev_laplace hn hf hu hψ]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_imp_Ioo_uIoc'] with r hr_imp
  intro hmem
  rw [heuler r (hr_imp hmem)]
  ring

/-- The linear weight $\psi(r) = r$ solves the Euler equation $L[\psi] = 0$ identically for
every $n \in \mathbb{N}$. -/
@[simp]
theorem eulerOperatorLaplace_id (n : ℕ) (r : ℝ) :
    eulerOperatorLaplace n (fun s ↦ s) r = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ s) = fun _ ↦ 1 := by
    ext s
    exact (hasDerivAt_id s).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ s)) = fun _ ↦ 0 := by
    rw [hd1]
    ext s
    exact deriv_const s 1
  rw [eulerOperatorLaplace_def, hd2, hd1]
  ring

/-- Classical radial Pohozhaev identity ($\psi(r) = r$):
$\int_0^1 [2n F(u(r)) + (2 - n) u(r) f(u(r))] r^{n - 1}\,dr = u'(1)^2$ for all $n \ge 1$. -/
theorem pohozhaev_laplace_classical {n : ℕ} (hn : 1 ≤ n) {f u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution n f u) :
    (∫ r in (0 : ℝ)..1,
        (2 * (n : ℝ) * primitiveF f (u r) + (2 - (n : ℝ)) * u r * f (u r)) * r ^ (n - 1)) =
      (derivWithin u (Icc 0 1) 1) ^ 2 := by
  have hψ : ContDiffOn ℝ 2 (fun s : ℝ ↦ s) (Icc 0 1) := contDiff_id.contDiffOn
  have hp := pohozhaev_laplace_of_psi_zero hn hf hu hψ rfl
  have hd_rn : ∀ r : ℝ, deriv (fun s : ℝ ↦ s * s ^ (n - 1)) r = (n : ℝ) * r ^ (n - 1) := by
    intro r
    have hfun : (fun s : ℝ ↦ s * s ^ (n - 1)) = fun s : ℝ ↦ s ^ n := by
      ext s
      have hn_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc
        s * s ^ (n - 1) = s ^ (n - 1) * s := mul_comm _ _
        _ = s ^ (n - 1 + 1) := (pow_succ s (n - 1)).symm
        _ = s ^ n := by rw [hn_succ]
    rw [hfun, (hasDerivAt_pow n r).deriv]
  have hrhs : (1 : ℝ) * (derivWithin u (Icc 0 1) 1) ^ 2 = (derivWithin u (Icc 0 1) 1) ^ 2 :=
    one_mul _
  rw [← hrhs, ← hp]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
  have hd_id : deriv (fun s : ℝ ↦ s) r = 1 := (hasDerivAt_id r).deriv
  rw [hd_rn r, hd_id, eulerOperatorLaplace_id]
  ring

/-- Supercritical radial non-existence: for $p > 5$ and every $\lambda \le \pi^2 / 4$
(including $\lambda \le 0$), the radial problem
$u'' + \frac{2}{r} u' + \lambda u + u \lvert u \rvert^{p - 1} = 0$ on $(0, 1)$,
$u'(0) = u(1) = 0$, has no non-trivial $C^2[0, 1]$ solutions. -/
theorem eq_zero_of_radial_supercritical_le_quarter_pi_sq {lam p : ℝ} (hp : 5 < p)
    (hlam : lam ≤ Real.pi ^ 2 / 4) {u : ℝ → ℝ}
    (hu : IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t * |t| ^ (p - 1)) u) :
    ∀ r ∈ Icc (0 : ℝ) 1, u r = 0 := by
  rcases lt_or_ge 0 lam with hlam_pos | hlam_nonpos
  · exact eq_zero_of_radial_semilinear_dim3 (le_of_lt hp) ⟨hlam_pos, hlam⟩ hu
  · have hp1 : 1 < p + 1 := by linarith
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hf_cont : Continuous (fun t ↦ lam * t + t * |t| ^ (p - 1)) := by
      have heq_phi : (fun t ↦ lam * t + t * |t| ^ (p - 1)) =
          fun t ↦ lam * t + pLaplacePhi (p + 1) t := by
        ext t
        rw [pLaplacePhi_def]
        have hexp : p + 1 - 2 = p - 1 := by ring
        rw [hexp]
      rw [heq_phi]
      exact (continuous_const.mul continuous_id).add (continuous_pLaplacePhi hp1)
    have hcl := pohozhaev_laplace_classical (by norm_num : 1 ≤ 3) hf_cont hu
    set W : ℝ → ℝ := fun r ↦
      ((-2 * lam) * u r ^ 2 + ((p - 5) / (p + 1)) * |u r| ^ (p + 1)) * r ^ 2
    have hcongr :
        (∫ r in (0 : ℝ)..1,
            (2 * ((3 : ℕ) : ℝ) * primitiveF (fun t ↦ lam * t + t * |t| ^ (p - 1)) (u r) +
              (2 - ((3 : ℕ) : ℝ)) * u r * (lam * u r + u r * |u r| ^ (p - 1))) * r ^ (3 - 1)) =
          ∫ r in (0 : ℝ)..1, -W r := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
      have hpow_u : u r * (u r * |u r| ^ (p - 1)) = |u r| ^ (p + 1) := by
        have hmul := pLaplacePhi_mul_self (by linarith : 0 < p + 1) (u r)
        rw [pLaplacePhi_def] at hmul
        have hexp : p + 1 - 2 = p - 1 := by ring
        rw [hexp] at hmul
        linarith [show u r * (u r * |u r| ^ (p - 1)) = u r * |u r| ^ (p - 1) * u r by ring]
      rw [primitiveF_semilinear_power lam (by linarith : 0 < p) (u r)]
      push_cast
      have huf : (2 - (3 : ℝ)) * u r * (lam * u r + u r * |u r| ^ (p - 1)) =
          -(lam * u r ^ 2 + |u r| ^ (p + 1)) := by
        calc
          (2 - (3 : ℝ)) * u r * (lam * u r + u r * |u r| ^ (p - 1)) =
              -(lam * u r ^ 2 + u r * (u r * |u r| ^ (p - 1))) := by ring
          _ = -(lam * u r ^ 2 + |u r| ^ (p + 1)) := by rw [hpow_u]
      rw [huf]
      dsimp only [W]
      field_simp [hp1_ne]
      ring
    rw [hcongr, intervalIntegral.integral_neg] at hcl
    have hint_W : (∫ r in (0 : ℝ)..1, W r) ≤ 0 := by
      nlinarith [sq_nonneg (derivWithin u (Icc 0 1) 1)]
    have hW_cont : ContinuousOn W (Icc 0 1) := by
      have hc_p : ContinuousOn (fun r ↦ |u r| ^ (p + 1)) (Icc 0 1) :=
        (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_abs_rpow hp1 x).continuousAt).comp_continuousOn hu.contDiffOn_u.continuousOn
      have h := (((continuousOn_const (c := -2 * lam)).mul
        (hu.contDiffOn_u.continuousOn.pow 2)).add
        ((continuousOn_const (c := (p - 5) / (p + 1))).mul hc_p)).mul (continuousOn_pow 2)
      exact h.congr (fun r _ ↦ rfl)
    have hW_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ W r := by
      intro r _
      dsimp only [W]
      refine mul_nonneg (add_nonneg ?_ ?_) (sq_nonneg r)
      · exact mul_nonneg (by linarith) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg (by linarith) (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _)
    have hu_ioo : ∀ r ∈ Ioo (0 : ℝ) 1, u r = 0 := by
      intro r₀ hr₀
      by_contra hne
      have hW_pos : 0 < W r₀ := by
        dsimp only [W]
        refine mul_pos (add_pos_of_nonneg_of_pos ?_ ?_) (pow_pos hr₀.1 2)
        · exact mul_nonneg (by linarith) (sq_nonneg _)
        · exact mul_pos (div_pos (by linarith) (by linarith))
            (Real.rpow_pos_of_pos (abs_pos.mpr hne) (p + 1))
      have hint_pos := integral_pos_of_nonneg_of_pos_at hW_cont hW_nn hr₀ hW_pos
      linarith
    intro r hr
    by_cases hr_end : r = 0 ∨ r = 1
    · rcases hr_end with rfl | rfl
      · have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
          exact Ioo_subset_Icc_self hs_mem
        have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
          (hu.contDiffOn_u.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
        have hlim0 : Tendsto u (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (Eventually.mp (Ioo_mem_nhdsGT zero_lt_one)
            (Eventually.of_forall fun s hs_mem ↦ (hu_ioo s hs_mem).symm))
        exact tendsto_nhds_unique hlim hlim0
      · exact hu.eval_one
    · push Not at hr_end
      exact hu_ioo r ⟨lt_of_le_of_ne hr.1 hr_end.1.symm, lt_of_le_of_ne hr.2 hr_end.2⟩

/-- For $n \ge 3$, the power weight $\psi(r) = r^{n - 1}$ solves the Euler equation
$L[\psi] = 0$. -/
theorem eulerOperatorLaplace_pow_pred {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    eulerOperatorLaplace n (fun s ↦ s ^ (n - 1)) r = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ s ^ (n - 1)) = fun s ↦ ((n - 1 : ℕ) : ℝ) * s ^ (n - 2) := by
    ext s
    have hexp : n - 1 - 1 = n - 2 := by omega
    rw [(hasDerivAt_pow (n - 1) s).deriv, hexp]
  have hd2 : deriv (deriv (fun s : ℝ ↦ s ^ (n - 1))) =
      fun s ↦ ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * s ^ (n - 3) := by
    rw [hd1]
    ext s
    have h := (hasDerivAt_pow (n - 2) s).const_mul ((n - 1 : ℕ) : ℝ)
    change HasDerivAt (fun τ : ℝ ↦ ((n - 1 : ℕ) : ℝ) * τ ^ (n - 2)) _ s at h
    have hexp : n - 2 - 1 = n - 3 := by omega
    rw [h.deriv, hexp]
    ring
  rw [eulerOperatorLaplace_def, hd2, hd1]
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hp1 : r ^ 2 * r ^ (n - 3) = r ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hp2 : r * r ^ (n - 2) = r ^ (n - 1) := by
    have h : r * r ^ (n - 2) = r ^ (n - 2) * r := mul_comm _ _
    rw [h, ← pow_succ]
    congr 1
    omega
  rw [hc1, hc2]
  calc
    r ^ 2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * r ^ (n - 3)) -
        ((n : ℝ) - 1) * r * (((n : ℝ) - 1) * r ^ (n - 2)) + ((n : ℝ) - 1) * r ^ (n - 1) =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * (r ^ 2 * r ^ (n - 3)) -
          ((n : ℝ) - 1) ^ 2 * (r * r ^ (n - 2)) + ((n : ℝ) - 1) * r ^ (n - 1) := by ring
    _ = ((n : ℝ) - 1) * ((n : ℝ) - 2) * r ^ (n - 1) -
          ((n : ℝ) - 1) ^ 2 * r ^ (n - 1) + ((n : ℝ) - 1) * r ^ (n - 1) := by rw [hp1, hp2]
    _ = 0 := by ring

/-- Peletier–Serrin radial identity ($\psi(r) = r^{n - 1}$, $n \ge 3$):
$(4n - 4) \int_0^1 F(u(r)) r^{2n - 3}\,dr = u'(1)^2$. -/
theorem pohozhaev_laplace_peletier_serrin {n : ℕ} (hn : 3 ≤ n) {f u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution n f u) :
    (4 * (n : ℝ) - 4) * (∫ r in (0 : ℝ)..1, primitiveF f (u r) * r ^ (2 * n - 3)) =
      (derivWithin u (Icc 0 1) 1) ^ 2 := by
  have hψ : ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ (n - 1)) (Icc 0 1) :=
    (contDiff_id.pow (n - 1)).contDiffOn
  have hp := pohozhaev_laplace_of_euler_eq_zero (by omega : 2 ≤ n) hf hu hψ
    fun r _ ↦ eulerOperatorLaplace_pow_pred hn r
  rw [← intervalIntegral.integral_const_mul]
  have hrhs : (1 : ℝ) ^ (n - 1) * (derivWithin u (Icc 0 1) 1) ^ 2 =
      (derivWithin u (Icc 0 1) 1) ^ 2 := by
    simp
  rw [← hrhs, ← hp]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
  have hd_prod : deriv (fun s : ℝ ↦ s ^ (n - 1) * s ^ (n - 1)) r =
      (2 * (n : ℝ) - 2) * r ^ (2 * n - 3) := by
    have hfun : (fun s : ℝ ↦ s ^ (n - 1) * s ^ (n - 1)) = fun s : ℝ ↦ s ^ (2 * n - 2) := by
      ext s
      rw [← pow_add]
      congr 1
      omega
    rw [hfun, (hasDerivAt_pow (2 * n - 2) r).deriv]
    have hexp : 2 * n - 2 - 1 = 2 * n - 3 := by omega
    have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hexp, hcast]
  have hd_single : deriv (fun s : ℝ ↦ s ^ (n - 1)) r * r ^ (n - 1) =
      ((n : ℝ) - 1) * r ^ (2 * n - 3) := by
    rw [(hasDerivAt_pow (n - 1) r).deriv]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hpow : r ^ (n - 1 - 1) * r ^ (n - 1) = r ^ (2 * n - 3) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hcast, mul_assoc, hpow]
  rw [hd_prod, mul_assoc 2 (deriv (fun s ↦ s ^ (n - 1)) r) (r ^ (n - 1)), hd_single]
  ring

/-- For $n = 2$, the second Euler basis function $\psi(r) = r \ln r$ satisfies $L[\psi](r) = 0$
for all $r > 0$. -/
theorem eulerOperatorLaplace_dim2_mul_log {r : ℝ} (hr : 0 < r) :
    eulerOperatorLaplace 2 (fun s ↦ s * Real.log s) r = 0 := by
  have hd1_ev : deriv (fun s ↦ s * Real.log s) =ᶠ[𝓝 r] fun s ↦ Real.log s + 1 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have h := (hasDerivAt_id s).mul (Real.hasDerivAt_log hs0)
    change HasDerivAt (fun τ ↦ τ * Real.log τ) _ s at h
    rw [h.deriv]
    dsimp only [id]
    field_simp [hs0]
  have hd1 : deriv (fun s ↦ s * Real.log s) r = Real.log r + 1 := hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun s ↦ s * Real.log s)) r = r⁻¹ := by
    have h := ((Real.hasDerivAt_log (ne_of_gt hr)).add
      (hasDerivAt_const r (1 : ℝ))).congr_of_eventuallyEq hd1_ev
    rw [h.deriv]
    ring
  rw [eulerOperatorLaplace_def, hd2, hd1]
  field_simp [ne_of_gt hr]
  ring

/-- Two-dimensional logarithmic Pohozhaev identity ($\psi(r) = r \ln r$, $n = 2$): for any
$u \in C^2[0, 1]$ solving $u'' + \frac{1}{r} u' + f(u) = 0$ on $(0, 1)$ with
$u'(0) = u(1) = 0$, $\int_0^1 [2(2r \ln r + r) F(u(r)) + r u(r) f(u(r))]\,dr = 0$. -/
theorem pohozhaev_laplace_dim2_mul_log {f u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution 2 f u) :
    (∫ r in (0 : ℝ)..1,
        (2 * (2 * r * Real.log r + r) * primitiveF f (u r) + r * u r * f (u r))) = 0 := by
  set P : ℝ → ℝ := fun r ↦
    (r ^ 2 * Real.log r) * (deriv u r) ^ 2 +
      (2 * (r ^ 2 * Real.log r)) * primitiveF f (u r) -
      (r * u r) * deriv u r
  have hd_P : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt P (2 * (2 * r * Real.log r + r) * primitiveF f (u r) + r * u r * f (u r)) r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    have hd_r2log : HasDerivAt (fun s ↦ s ^ 2 * Real.log s) (2 * r * Real.log r + r) r := by
      have h := (hasDerivAt_pow 2 r).mul (Real.hasDerivAt_log hr0)
      change HasDerivAt (fun s ↦ s ^ 2 * Real.log s) _ r at h
      refine h.congr_deriv ?_
      field_simp [hr0]
      ring
    have hd_u : HasDerivAt u (deriv u r) r :=
      (differentiableAt_of_contDiffOn_Icc (by norm_num) hu.contDiffOn_u hr).hasDerivAt
    have hd_du : HasDerivAt (deriv u) (deriv (deriv u) r) r := by
      have h := hasDerivAt_deriv_of_contDiffOn_two hu.contDiffOn_u hr
      exact h.congr_deriv h.deriv.symm
    have hd_F : HasDerivAt (fun s ↦ primitiveF f (u s)) (f (u r) * deriv u r) r :=
      (hasDerivAt_primitiveF hf (u r)).comp r hd_u
    have hd_du2 : HasDerivAt (fun s ↦ (deriv u s) ^ 2) (2 * deriv u r * deriv (deriv u) r) r := by
      have h := hd_du.pow 2
      change HasDerivAt (fun s ↦ (deriv u s) ^ 2) _ r at h
      refine h.congr_deriv ?_
      ring
    have hd_ru : HasDerivAt (fun s ↦ s * u s) (u r + r * deriv u r) r := by
      have h := (hasDerivAt_id r).mul hd_u
      change HasDerivAt (fun s ↦ s * u s) _ r at h
      refine h.congr_deriv ?_
      dsimp only [id]
      ring
    have hd1 := hd_r2log.mul hd_du2
    have hd2 := (hd_r2log.const_mul 2).mul hd_F
    have hd3 := hd_ru.mul hd_du
    have hd_all := (hd1.add hd2).sub hd3
    change HasDerivAt P _ r at hd_all
    refine hd_all.congr_deriv ?_
    have heq := hu.radial_eq r hr
    have hddu_sub : deriv (deriv u) r = -(((2 : ℝ) - 1) / r * deriv u r) - f (u r) := by
      linarith
    rw [hddu_sub]
    field_simp [hr0]
    ring
  have hc_r2log : Continuous (fun r : ℝ ↦ r ^ 2 * Real.log r) := by
    have h := continuous_id.mul Real.continuous_mul_log
    refine h.congr (fun r ↦ ?_)
    simp only [Pi.mul_apply, id_eq]
    ring
  have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
    exact Ioo_subset_Icc_self hs_mem
  have hlt_le : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs_mem
    exact Ioo_subset_Icc_self hs_mem
  have hs_ud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu0_lim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    (hu.contDiffOn_u.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
  have hu1_lim : Tendsto u (𝓝[<] 1) (𝓝 0) := by
    have h := (hu.contDiffOn_u.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
    rwa [hu.eval_one] at h
  have hdu0 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
    have hc := (hu.contDiffOn_u.continuousOn_derivWithin hs_ud (by norm_num) 0
      (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
    rw [hu.deriv_zero] at hc
    exact hc.congr' (Eventually.mp (Ioo_mem_nhdsGT zero_lt_one)
      (Eventually.of_forall fun s hs_mem ↦ derivWithin_Icc_eq_deriv_of_mem_Ioo u hs_mem))
  have hdu1 : Tendsto (deriv u) (𝓝[<] 1) (𝓝 (derivWithin u (Icc 0 1) 1)) := by
    have hc := (hu.contDiffOn_u.continuousOn_derivWithin hs_ud (by norm_num) 1
      (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
    exact hc.congr' (Eventually.mp (Ioo_mem_nhdsLT zero_lt_one)
      (Eventually.of_forall fun s hs_mem ↦ derivWithin_Icc_eq_deriv_of_mem_Ioo u hs_mem))
  have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hr2log0 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      have h := (hc_r2log.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have hF0 : Tendsto (fun r ↦ primitiveF f (u r)) (𝓝[>] 0) (𝓝 (primitiveF f (u 0))) :=
      (continuous_primitiveF hf).continuousAt.tendsto.comp hu0_lim
    have hr0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := ((hr2log0.mul (hdu0.pow 2)).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hr2log0).mul hF0)).sub
      ((hr0.mul hu0_lim).mul hdu0)
    have hval : (0 : ℝ) * 0 ^ 2 + 2 * 0 * primitiveF f (u 0) - 0 * u 0 * 0 = 0 := by ring
    rw [hval] at h
    exact h.congr (fun _ ↦ rfl)
  have hP1 : Tendsto P (𝓝[<] 1) (𝓝 0) := by
    have hr2log1 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log r) (𝓝[<] 1) (𝓝 0) := by
      have h := (hc_r2log.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using h
    have hF1 : Tendsto (fun r ↦ primitiveF f (u r)) (𝓝[<] 1) (𝓝 0) := by
      have h := ((continuous_primitiveF hf).continuousAt (x := 0)).tendsto.comp hu1_lim
      rwa [primitiveF_zero] at h
    have hr1 : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := ((hr2log1.mul (hdu1.pow 2)).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hr2log1).mul hF1)).sub
      ((hr1.mul hu1_lim).mul hdu1)
    have hval : (0 : ℝ) * (derivWithin u (Icc 0 1) 1) ^ 2 + 2 * 0 * 0 -
        1 * 0 * derivWithin u (Icc 0 1) 1 = 0 := by ring
    rw [hval] at h
    exact h.congr (fun _ ↦ rfl)
  have hint : IntervalIntegrable
      (fun r ↦ 2 * (2 * r * Real.log r + r) * primitiveF f (u r) + r * u r * f (u r))
      volume 0 1 := by
    have hc_all : ContinuousOn
        (fun r ↦ 2 * (2 * (r * Real.log r) + r) * primitiveF f (u r) + r * u r * f (u r))
        (Icc 0 1) :=
      (((continuousOn_const (c := (2 : ℝ))).mul
        (((continuousOn_const (c := (2 : ℝ))).mul Real.continuous_mul_log.continuousOn).add
          continuousOn_id)).mul
        ((continuous_primitiveF hf).comp_continuousOn hu.contDiffOn_u.continuousOn)).add
        ((continuousOn_id.mul hu.contDiffOn_u.continuousOn).mul
          (hf.comp_continuousOn hu.contDiffOn_u.continuousOn))
    exact (hc_all.intervalIntegrable_of_Icc zero_le_one).congr (fun r _ ↦ by ring)
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd_P hint hP0 hP1
  simpa using hftc

end Papers.arxiv_2601_08098

end
