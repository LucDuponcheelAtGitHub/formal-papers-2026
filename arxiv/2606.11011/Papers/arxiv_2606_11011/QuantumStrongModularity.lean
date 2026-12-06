module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.QuantumUpperAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strong Quantum Modularity to All Orders

This module defines the truncated asymptotic power series polynomials `varthetaPsiAsympPoly` and
`thetaAsympPoly` and the cocycle Taylor polynomials `rGammaPsiTaylorPoly` and `RDeltaPsiTaylorPoly`,
proves the all-orders Taylor expansions of $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ on the closed
lower half-plane away from the singular cusp, and establishes all-orders strong quantum modularity
of $\vartheta_\psi$ under $\Gamma_\theta$ and of $\Theta(\tau) = \vartheta_\psi(2\tau)$ under
$\Gamma_\Theta$ (Theorem 3).

## Main declarations

- `Papers.«arxiv-2606-11011».varthetaPsiAsympPoly`,
  `Papers.«arxiv-2606-11011».thetaAsympPoly`,
  `Papers.«arxiv-2606-11011».rGammaPsiTaylorPoly`,
  `Papers.«arxiv-2606-11011».RDeltaPsiTaylorPoly`:
  truncated asymptotic power series of $\vartheta_\psi$ and $\Theta$ and Taylor polynomials of the
  obstruction cocycles $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ on $\mathbb{R}$.
- `Papers.«arxiv-2606-11011».isBigO_rGammaPsi_taylor`,
  `Papers.«arxiv-2606-11011».isBigO_RDeltaPsi_taylor`:
  all-orders Taylor expansions of $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ on the closed lower
  half-plane near every rational point $\alpha \in \mathbb{Q}$ away from the singular cusp.
- `Papers.«arxiv-2606-11011».strong_quantum_modularity_varthetaPsi_all_orders`,
  `Papers.«arxiv-2606-11011».strong_quantum_modularity_theta_all_orders`:
  all-orders strong quantum modularity compatibility between the asymptotic series of
  $\vartheta_\psi$ (resp. $\Theta$), its weight-$1/2$ slash under $\Gamma_\theta$ (resp.
  $\Gamma_\Theta$), and the Taylor series of $r_{\gamma,\psi}$ (resp. $R_{\delta,\psi}$).

## Source correspondence

Completes the strong quantum modularity assertions in Section 6 (lines 1025--1029 and Theorem 3,
lines 1080--1109) of `ABDGL_joint_final.tex` by upgrading the 0-th order boundary identities and
Stolz-cone limits in `Papers.«arxiv-2606.11011».QuantumModularity` to full all-orders asymptotic
power series compatibilities.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set
  Topology UpperHalfPlane
open scoped ContDiff MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

/-! ### 1. Asymptotic power series and Taylor polynomials -/

private lemma rpow_neg_exp_inv_le_const_upper (p : ℝ) {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t)
    (hp : 0 < p) :
    t ^ (-p) * Real.exp (-c₀ / t) ≤ (p / c₀) ^ p := by
  have hrpow : t ^ (-p) = (t ^ p)⁻¹ := Real.rpow_neg ht.le p
  rw [hrpow, neg_div, Real.exp_neg, ← mul_inv, ← one_div,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos (c₀ / t)))]
  let u : ℝ := c₀ / (p * t)
  have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow : u ^ p ≤ Real.exp (c₀ / t) := by
    calc u ^ p ≤ (Real.exp u) ^ p := Real.rpow_le_rpow (by positivity) hu hp.le
      _ = Real.exp (u * p) := (Real.exp_mul u p).symm
      _ = Real.exp (c₀ / t) := by dsimp [u]; congr 1; field_simp [hp.ne', ht.ne']
  have h1 : ((p / c₀) * t * u) ^ p = 1 := by
    rw [show (p / c₀) * t * u = 1 by dsimp [u]; field_simp [hc₀.ne', hp.ne', ht.ne'],
      Real.one_rpow]
  calc (1 : ℝ) = ((p / c₀) * t * u) ^ p := h1.symm
    _ = (p / c₀) ^ p * t ^ p * u ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (p / c₀) ^ p * t ^ p * Real.exp (c₀ / t) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (p / c₀) ^ p * (t ^ p * Real.exp (c₀ / t)) := by ring

private lemma taylor_remainder_bound (g : ℕ → ℝ → ℂ) (N : ℕ) {M : ℝ} (_hM : 0 ≤ M)
    (hcont : ∀ m ≤ N, ContinuousOn (g m) (Icc 0 1))
    (hderiv : ∀ m < N, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g m) (g (m + 1) s) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖g N s‖ ≤ M) :
    ‖g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)‖ ≤ M / (N.factorial : ℝ) := by
  cases N with
  | zero => simpa using hbd 1 ⟨zero_le_one, le_rfl⟩
  | succ N =>
    have hrem : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
        g 0 1 - ∑ n ∈ Finset.range k, g n 0 / (n.factorial : ℂ) =
          ∫ s in (0 : ℝ)..1,
            ((((1 - s) ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ)) * g k s := by
      intro k hk1 hkN
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
            div_one, Nat.zero_add, Nat.sub_self, pow_zero, Complex.ofReal_one, one_mul]
          have hint : IntervalIntegrable (g 1) volume 0 1 :=
            (hcont 1 (by omega)).intervalIntegrable_of_Icc zero_le_one
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
            (hcont 0 (by omega)) (fun s hs ↦ hderiv 0 (by omega) s hs) hint).symm
        | succ k =>
          have ihk := ih (by omega) (by omega)
          let F : ℝ → ℂ := fun s ↦
            -((((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s)
          have hF_cont : ContinuousOn F (Icc 0 1) := by
            refine ContinuousOn.neg (ContinuousOn.mul ?_ (hcont (k + 1) (by omega)))
            exact Complex.continuous_ofReal.comp_continuousOn (by fun_prop)
          have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F
              (((((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s) -
                ((((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 2) s)) s := by
            intro s hs
            have hpoly : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (k + 1) / ((k + 1).factorial : ℝ))
                (-((1 - s) ^ k / (k.factorial : ℝ))) s := by
              have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s :=
                ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
              have h2 := ((hasDerivAt_pow (k + 1) (1 - s)).comp s h1).div_const
                (((k + 1).factorial : ℝ))
              refine h2.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                Nat.add_sub_cancel]
              field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
                (by positivity : (k : ℝ) + 1 ≠ 0)]
            have hpoly_c : HasDerivAt
                (fun u : ℝ ↦ (((1 - u) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ))
                ((-((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) s :=
              hpoly.ofReal_comp.congr_deriv (by push_cast; rfl)
            have hmul := (hpoly_c.mul (hderiv (k + 1) (by omega) s hs)).neg
            refine hmul.congr_deriv ?_
            push_cast; ring
          have hint1 : IntervalIntegrable
              (fun s : ℝ ↦ (((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s)
              volume 0 1 :=
            (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
              (hcont (k + 1) (by omega))).intervalIntegrable_of_Icc zero_le_one
          have hint2 : IntervalIntegrable
              (fun s : ℝ ↦ (((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 2) s)
              volume 0 1 :=
            (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
              (hcont (k + 2) (by omega))).intervalIntegrable_of_Icc zero_le_one
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
            hF_deriv (hint1.sub hint2)
          rw [intervalIntegral.integral_sub hint1 hint2] at hftc
          have hF1 : F 1 = 0 := by simp [F]
          have hF0 : F 0 = -(g (k + 1) 0 / ((k + 1).factorial : ℂ)) := by
            simp [F, div_eq_mul_inv, mul_comm]
          rw [hF1, hF0, zero_sub, neg_neg] at hftc
          rw [Finset.sum_range_succ, ← sub_sub, ihk]
          simp only [Nat.add_sub_cancel] at hftc ⊢
          linear_combination hftc
    have htop := hrem (N + 1) (Nat.succ_pos N) le_rfl
    simp only [Nat.add_sub_cancel] at htop
    rw [htop]
    have hnorm_int : ‖∫ s in (0 : ℝ)..1,
        (((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖ ≤
        ∫ s in (0 : ℝ)..1, ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint_lhs : IntervalIntegrable
        (fun s : ℝ ↦ ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖)
        volume 0 1 :=
      (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
        (hcont (N + 1) le_rfl)).intervalIntegrable_of_Icc zero_le_one |>.norm
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ ((1 - s) ^ N / (N.factorial : ℝ)) * M) volume 0 1 :=
      (ContinuousOn.mul (by fun_prop) continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hle_int : (∫ s in (0 : ℝ)..1,
          ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖) ≤
        ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * M := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun s hs ↦ ?_
      have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have hfac : 0 ≤ (1 - s) ^ N / (N.factorial : ℝ) :=
        div_nonneg (pow_nonneg hs0 N) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac]
      exact mul_le_mul_of_nonneg_left (hbd s hs) hfac
    have hval_rhs : ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * M =
        M / ((N + 1).factorial : ℝ) := by
      have hF_d : ∀ s ∈ (univ : Set ℝ),
          HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (N + 1) / ((N + 1).factorial : ℝ)) * M)
            (((1 - s) ^ N / (N.factorial : ℝ)) * M) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s :=
          ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
        have h2 := ((hasDerivAt_pow (N + 1) (1 - s)).comp s h1).div_const
          ((N + 1).factorial : ℝ)
        refine (h2.neg.mul_const M).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N),
          (by positivity : (N : ℝ) + 1 ≠ 0)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_d s trivial)
        hint_rhs
      rw [hftc]; simp [div_eq_mul_inv, mul_comm]
    exact hnorm_int.trans (hle_int.trans_eq hval_rhs)

/-- Truncated $N$-th order asymptotic power series polynomial of $\vartheta_\psi$ centered at
$\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def varthetaPsiAsympPoly (α : ℚ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n

/-- Definitional equation for `varthetaPsiAsympPoly`. -/
lemma varthetaPsiAsympPoly_def (α : ℚ) (N : ℕ) (w : ℂ) :
    varthetaPsiAsympPoly α N w =
      ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n := by
  unfold varthetaPsiAsympPoly; rfl

/-- Truncated $N$-th order asymptotic power series polynomial of
$\Theta(\tau) = \vartheta_\psi(2\tau)$ centered at $\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaAsympPoly (α : ℚ) (N : ℕ) (τ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, thetaAsympCoeff α n * (τ - (α : ℂ)) ^ n

/-- Definitional equation for `thetaAsympPoly`. -/
lemma thetaAsympPoly_def (α : ℚ) (N : ℕ) (τ : ℂ) :
    thetaAsympPoly α N τ =
      ∑ n ∈ Finset.range N, thetaAsympCoeff α n * (τ - (α : ℂ)) ^ n := by
  unfold thetaAsympPoly; rfl

/-- Truncated $N$-th order Taylor polynomial of $x \mapsto r_{\gamma,\psi}(x)$ centered at
$\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def rGammaPsiTaylorPoly (γ : SL(2, ℤ)) (α : ℚ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (iteratedDeriv n (fun x : ℝ ↦ rGammaPsi γ (x : ℂ)) (α : ℝ) / (n.factorial : ℂ)) *
      (z - (α : ℂ)) ^ n

/-- Definitional equation for `rGammaPsiTaylorPoly`. -/
lemma rGammaPsiTaylorPoly_def (γ : SL(2, ℤ)) (α : ℚ) (N : ℕ) (z : ℂ) :
    rGammaPsiTaylorPoly γ α N z =
      ∑ n ∈ Finset.range N,
        (iteratedDeriv n (fun x : ℝ ↦ rGammaPsi γ (x : ℂ)) (α : ℝ) / (n.factorial : ℂ)) *
          (z - (α : ℂ)) ^ n := by
  unfold rGammaPsiTaylorPoly; rfl

/-- Truncated $N$-th order Taylor polynomial of $x \mapsto R_{\delta,\psi}(x)$ centered at
$\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def RDeltaPsiTaylorPoly (δ : gammaThetaConj) (α : ℚ) (N : ℕ) (τ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (iteratedDeriv n (fun x : ℝ ↦ RDeltaPsi δ (x : ℂ)) (α : ℝ) / (n.factorial : ℂ)) *
      (τ - (α : ℂ)) ^ n

/-- Definitional equation for `RDeltaPsiTaylorPoly`. -/
lemma RDeltaPsiTaylorPoly_def (δ : gammaThetaConj) (α : ℚ) (N : ℕ) (τ : ℂ) :
    RDeltaPsiTaylorPoly δ α N τ =
      ∑ n ∈ Finset.range N,
        (iteratedDeriv n (fun x : ℝ ↦ RDeltaPsi δ (x : ℂ)) (α : ℝ) / (n.factorial : ℂ)) *
          (τ - (α : ℂ)) ^ n := by
  unfold RDeltaPsiTaylorPoly; rfl

/-! ### 2. All-orders Taylor expansions of the obstruction cocycles -/

private lemma iteratedDeriv_eqOn_ball {f g : ℝ → ℂ} {x₀ : ℝ} {r : ℝ}
    (heq : EqOn f g (Metric.ball x₀ r)) :
    ∀ k : ℕ, EqOn (iteratedDeriv k f) (iteratedDeriv k g) (Metric.ball x₀ r) := by
  intro k
  induction k with
  | zero => intro x hx; simpa [iteratedDeriv_zero] using heq hx
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hnhds : iteratedDeriv k f =ᶠ[nhds x] iteratedDeriv k g :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball x₀ r, Metric.isOpen_ball.mem_nhds hx, ih⟩
    exact hnhds.deriv_eq

private lemma integrableOn_norm_cusp_ray_gamma {γ : SL(2, ℤ)} (_hc : γ 1 0 ≠ 0) :
    IntegrableOn (fun t : ℝ ↦
      ‖thetaShadowPsi (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      (Ioi 0) := by
  let x₀_q : ℚ := -(γ 1 1 : ℚ) / (γ 1 0 : ℚ)
  have hx₀ : (x₀_q : ℝ) = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) := by dsimp [x₀_q]; push_cast; rfl
  rw [← hx₀]
  obtain ⟨C_c, hC_c, c₀, hc₀, δ, hδ, hcusp⟩ := thetaShadowPsi_cusp_approach_bound_rat x₀_q one_pos
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  obtain ⟨C_i, hC_i, hinf⟩ := norm_thetaShadowPsi_le_of_le_im hδ₀
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      ‖thetaShadowPsi ((x₀_q : ℂ) + (t : ℂ) * Complex.I)‖) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (continuousAt_thetaShadowPsi_ray (x₀_q : ℂ)
      (by simpa using (ht : 0 < t))).norm.continuousWithinAt
  have hsplit : Ioi (0 : ℝ) = Ioc 0 δ₀ ∪ Ioi δ₀ := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ le_or_gt t δ₀ |>.imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := C_c * ((3 / 2 : ℝ) / c₀) ^ (3 / 2 : ℝ))
        (hs := measure_Ioc_lt_top.ne)).mono' (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht.1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hθ := hcusp ((x₀_q : ℂ) + (t : ℂ) * Complex.I) (by simp [ht_pos])
      (by simp [ht.2.trans (min_le_left _ _)]) (by simp [ht_pos.le])
    have hθ' : ‖thetaShadowPsi ((x₀_q : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_c * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) := by simpa using hθ
    exact hθ'.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_exp_inv_le_const_upper (3 / 2 : ℝ) hc₀ ht_pos (by norm_num)) hC_c.le)
  · refine ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
        (Ioi_subset_Ioi hδ₀.le)).const_mul C_i |>.mono'
      (hmeas.mono_set (Ioi_subset_Ioi hδ₀.le))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht_δ : δ₀ < t := ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hinf _ (by simp; linarith)).trans_eq (by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      ring_nf)

/-- All-orders Taylor expansion of $z \mapsto r_{\gamma,\psi}(z)$ on the closed lower half-plane
near every rational point $\alpha \in \mathbb{Q}$ away from $\gamma^{-1}(i\infty)$. -/
theorem isBigO_rGammaPsi_taylor (γ : SL(2, ℤ)) {α : ℚ}
    (hα : (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ) ≠ 0) (N : ℕ) :
    (fun z : ℂ ↦ rGammaPsi γ z - rGammaPsiTaylorPoly γ α N z)
      =O[nhdsWithin (α : ℂ) {z : ℂ | z.im ≤ 0}]
      (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
  by_cases hc : γ 1 0 = 0
  · have hzero : rGammaPsi γ = fun _ ↦ 0 := funext (rGammaPsi_of_one_zero_eq_zero hc)
    have hpoly0 : ∀ z : ℂ, rGammaPsiTaylorPoly γ α N z = 0 := fun z ↦ by
      rw [rGammaPsiTaylorPoly_def]; simp [hzero]
    refine (Asymptotics.isBigO_zero _ _).congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    dsimp; rw [hzero, hpoly0 z, sub_zero]
  · let x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
    have hc_r : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hx_ne : (α : ℝ) ≠ x₀ := fun h ↦ hα (by rw [h]; dsimp [x₀]; field_simp [hc_r]; ring)
    let d₀ : ℝ := |(α : ℝ) - x₀| / 2
    have hd₀ : 0 < d₀ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx_ne))
    let cuspRay (m : ℕ) (z : ℂ) : ℂ :=
      ∫ t in Ioi (0 : ℝ), thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((x₀ : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
    have hint_J : IntegrableOn (fun t : ℝ ↦
        ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) (Ioi 0) :=
      integrableOn_norm_cusp_ray_gamma hc
    have hmeas_ray (m : ℕ) {z : ℂ} (hz : z.im ≤ 0) (hz_ne : z.re ≠ x₀) :
        AEStronglyMeasurable (fun t : ℝ ↦ thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
          ((x₀ : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I)
          (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := ht
      have hcp : ContinuousAt (fun s : ℝ ↦
          ((x₀ : ℂ) + (s : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ))) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * Complex.I - z)
          (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
          (by fun_prop : Continuous _).continuousAt
      exact (((continuousAt_thetaShadowPsi_ray (x₀ : ℂ) (by simp [ht_pos])).mul hcp).mul
        continuousAt_const).continuousWithinAt
    have hnorm_ig (m : ℕ) {z : ℂ} (hz_d : d₀ ≤ |z.re - x₀|) {t : ℝ} :
        ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
          ((x₀ : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I‖ ≤
          d₀ ^ (-(1 / 2 : ℝ) - (m : ℝ)) *
            ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      let u := (x₀ : ℂ) + (t : ℂ) * Complex.I - z
      have hge : d₀ ≤ ‖u‖ :=
        (hz_d.trans (by simp [u, abs_sub_comm])).trans (Complex.abs_re_le_norm u)
      have hne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hd₀ hge)
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul,
        show -(1 / 2 : ℂ) - (m : ℂ) = ((-(1 / 2 : ℝ) - (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_real hne, mul_comm ‖thetaShadowPsi _‖]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hd₀ hge (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith))
        (norm_nonneg _)
    have hcont_ray (m : ℕ) : ContinuousOn (cuspRay m) {z : ℂ | z.im ≤ 0 ∧ d₀ < |z.re - x₀|} := by
      refine continuousOn_of_dominated
        (fun z hz ↦ hmeas_ray m hz.1 (fun h ↦ by
          have hpos := lt_of_lt_of_le hd₀ hz.2.le
          rw [h, sub_self, abs_zero] at hpos
          exact lt_irrefl _ hpos))
        (fun z hz ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
          hnorm_ig m hz.2.le)
        (hint_J.const_mul _) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ ?_
      have ht_pos : 0 < t := ht; have hz_le : z.im ≤ 0 := hz.1
      exact ((continuousAt_const.mul (ContinuousAt.comp
        (f := fun w : ℂ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - w)
        (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
        (by fun_prop : Continuous _).continuousAt)).mul continuousAt_const).continuousWithinAt
    have hderiv_seg (m : ℕ) {z : ℂ} (hz : z.im ≤ 0) (hz_dist : ‖z - (α : ℂ)‖ ≤ d₀)
        {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ cuspRay m ((α : ℂ) + (s : ℂ) * (z - (α : ℂ))))
          ((1 / 2 + (m : ℂ)) * (z - (α : ℂ)) *
            cuspRay (m + 1) ((α : ℂ) + (s₀ : ℂ) * (z - (α : ℂ)))) s₀ := by
      let h : ℝ → ℂ := fun s ↦ (α : ℂ) + (s : ℂ) * (z - (α : ℂ))
      let G : ℝ → ℝ → ℂ := fun s t ↦ thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((x₀ : ℂ) + (t : ℂ) * Complex.I - h s) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
      let F' : ℝ → ℝ → ℂ := fun s t ↦ (1 / 2 + (m : ℂ)) * (z - (α : ℂ)) *
        (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
          ((x₀ : ℂ) + (t : ℂ) * Complex.I - h s) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) *
          Complex.I)
      have hh_im {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (h s).im ≤ 0 := by
        simp only [h, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, zero_add, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1.le hz
      have hh_d₀ {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : d₀ ≤ |(h s).re - x₀| := by
        have hre : |(h s).re - (α : ℝ)| ≤ d₀ := by
          have : (h s).re - (α : ℝ) = s * (z.re - (α : ℝ)) := by simp [h]
          rw [this, abs_mul, abs_of_nonneg hs.1.le]
          calc s * |z.re - (α : ℝ)| ≤ 1 * ‖z - (α : ℂ)‖ :=
                mul_le_mul hs.2.le (by simpa using Complex.abs_re_le_norm (z - (α : ℂ)))
                  (abs_nonneg _) zero_le_one
            _ ≤ d₀ := by linarith
        have htri : |(α : ℝ) - x₀| - |(h s).re - (α : ℝ)| ≤ |(h s).re - x₀| := by
          simpa [abs_sub_comm (h s).re (α : ℝ)] using
            abs_sub_abs_le_abs_sub ((α : ℝ) - x₀) ((α : ℝ) - (h s).re)
        dsimp [d₀] at hre ⊢; linarith
      have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (G s) (volume.restrict (Ioi 0)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
        exact hmeas_ray m (hh_im hs) (fun h0 ↦ by
          have := hh_d₀ hs; rw [h0, sub_self, abs_zero] at this; linarith)
      have hF_int : IntegrableOn (G s₀) (Ioi 0) :=
        (hint_J.const_mul _).mono' (hF_meas.self_of_nhds)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ hnorm_ig m (hh_d₀ hs₀))
      have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (G · t) (F' s t) s :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht s hs ↦ by
          have ht_pos : 0 < t := ht; have hs_im : (h s).im ≤ 0 := hh_im hs
          have hh_d : HasDerivAt h (z - (α : ℂ)) s := by
            simpa [h] using (Complex.ofRealCLM.hasDerivAt (x := s).mul_const
              (z - (α : ℂ))).const_add (α : ℂ)
          have hsub : HasDerivAt (fun u : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - h u)
              (-(z - (α : ℂ))) s :=
            ((hasDerivAt_const s ((x₀ : ℂ) + (t : ℂ) * Complex.I)).sub hh_d).congr_deriv (by simp)
          have hc_d : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ)))
              ((-(1 / 2 : ℂ) - (m : ℂ)) *
                ((x₀ : ℂ) + (t : ℂ) * Complex.I - h s) ^ (-(1 / 2 : ℂ) - (m : ℂ) - 1))
              ((x₀ : ℂ) + (t : ℂ) * Complex.I - h s) := by
            simpa using (hasDerivAt_id _).cpow_const (Or.inr (by simp; linarith))
          refine (((hc_d.comp s hsub).const_mul
            (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I))).mul_const Complex.I).congr_deriv ?_
          dsimp [F']
          rw [show -(1 / 2 : ℂ) - (m : ℂ) - 1 = -(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ) by
            push_cast; ring]
          ring
      have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Ioo (0 : ℝ) 1,
          ‖F' s t‖ ≤ (1 / 2 + (m : ℝ)) * ‖z - (α : ℂ)‖ *
            (d₀ ^ (-(1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) *
              ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t _ s hs ↦ by
          dsimp [F']
          rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ) + (m : ℂ)‖ = 1 / 2 + (m : ℝ) by
            rw [show (1 / 2 : ℂ) + (m : ℂ) = ((1 / 2 + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
          exact mul_le_mul_of_nonneg_left (hnorm_ig (m + 1) (hh_d₀ hs)) (by positivity)
      obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (isOpen_Ioo.mem_nhds hs₀) hF_meas hF_int
        ((hmeas_ray (m + 1) (hh_im hs₀) (fun h0 ↦ by
          have := hh_d₀ hs₀; rw [h0, sub_self, abs_zero] at this; linarith)).const_mul _)
        h_bd ((hint_J.const_mul _).const_mul _) h_diff
      simpa [F', integral_const_mul, cuspRay, G, h] using hd
    have hderiv_real (m : ℕ) {x : ℝ} (hx : |x - x₀| > d₀) :
        HasDerivAt (fun y : ℝ ↦ cuspRay m (y : ℂ))
          ((1 / 2 + (m : ℂ)) * cuspRay (m + 1) (x : ℂ)) x := by
      let r_x : ℝ := (|x - x₀| - d₀) / 2
      have hr_x : 0 < r_x := half_pos (sub_pos.mpr hx)
      let G : ℝ → ℝ → ℂ := fun y t ↦ thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
      let F' : ℝ → ℝ → ℂ := fun y t ↦ (1 / 2 + (m : ℂ)) *
        (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
          ((x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) *
          Complex.I)
      have hy_d₀ {y : ℝ} (hy : y ∈ Metric.ball x r_x) : d₀ ≤ |y - x₀| := by
        have hd : |y - x| < r_x := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have htri : |x - x₀| - |y - x| ≤ |y - x₀| := by
          simpa [abs_sub_comm y x] using abs_sub_abs_le_abs_sub (x - x₀) (x - y)
        dsimp [r_x] at hd; linarith
      have hF_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (G y) (volume.restrict (Ioi 0)) := by
        filter_upwards [Metric.ball_mem_nhds x hr_x] with y hy
        exact hmeas_ray m (by simp) (fun h0 ↦ by
          have := hy_d₀ hy
          simp only [Complex.ofReal_re] at h0
          rw [h0, sub_self, abs_zero] at this
          linarith)
      have hF_int : IntegrableOn (G x) (Ioi 0) :=
        (hint_J.const_mul _).mono' (hF_meas.self_of_nhds)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
            hnorm_ig m (by simpa using hx.le))
      have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ y ∈ Metric.ball x r_x,
          HasDerivAt (G · t) (F' y t) y :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ ↦ by
          have ht_pos : 0 < t := ht
          have hsub : HasDerivAt (fun u : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - (u : ℂ)) (-1) y :=
            (Complex.ofRealCLM.hasDerivAt.neg.const_add _).congr_of_eventuallyEq
              (Eventually.of_forall fun u ↦ (sub_eq_add_neg _ _).symm) |>.congr_deriv (by simp)
          have hc_d : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ)))
              ((-(1 / 2 : ℂ) - (m : ℂ)) *
                ((x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - (m : ℂ) - 1))
              ((x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) := by
            simpa using (hasDerivAt_id _).cpow_const (Or.inr (by simp [ht_pos.ne']))
          refine (((hc_d.comp y hsub).const_mul
            (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I))).mul_const Complex.I).congr_deriv ?_
          dsimp [F']
          rw [show -(1 / 2 : ℂ) - (m : ℂ) - 1 = -(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ) by
            push_cast; ring]
          ring
      have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ y ∈ Metric.ball x r_x,
          ‖F' y t‖ ≤ (1 / 2 + (m : ℝ)) * (d₀ ^ (-(1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) *
            ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t _ y hy ↦ by
          dsimp [F']
          rw [norm_mul, show ‖(1 / 2 : ℂ) + (m : ℂ)‖ = 1 / 2 + (m : ℝ) by
            rw [show (1 / 2 : ℂ) + (m : ℂ) = ((1 / 2 + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
          exact mul_le_mul_of_nonneg_left
            (hnorm_ig (m + 1) (by simpa using hy_d₀ hy)) (by positivity)
      obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds x hr_x) hF_meas hF_int
        ((hmeas_ray (m + 1) (by simp) (fun h0 ↦ by
          simp only [Complex.ofReal_re] at h0
          rw [h0, sub_self, abs_zero] at hx
          linarith)).const_mul _)
        h_bd ((hint_J.const_mul _).const_mul _) h_diff
      simpa [F', integral_const_mul, cuspRay, G] using hd
    have hcd_ball (k : ℕ) : ∀ m' : ℕ,
        ContDiffOn ℝ k (fun y : ℝ ↦ cuspRay m' (y : ℂ)) (Metric.ball (α : ℝ) d₀) := by
      have hU : Metric.ball (α : ℝ) d₀ ⊆ {y : ℝ | d₀ < |y - x₀|} := fun y hy ↦ by
        have hd : |y - (α : ℝ)| < d₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have htri : |(α : ℝ) - x₀| - |y - (α : ℝ)| ≤ |y - x₀| := by
          simpa [abs_sub_comm y (α : ℝ)] using abs_sub_abs_le_abs_sub ((α : ℝ) - x₀) ((α : ℝ) - y)
        dsimp [d₀] at hd ⊢; linarith
      induction k with
      | zero =>
        intro m'; rw [Nat.cast_zero, contDiffOn_zero]
        exact (hcont_ray m').comp (by fun_prop : Continuous (fun y : ℝ ↦ (y : ℂ))).continuousOn
          fun y hy ↦ ⟨by simp, by simpa using hU hy⟩
      | succ k ihk =>
        intro m'
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
        refine ⟨fun y hy ↦ (hderiv_real m' (hU hy)).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have hcongr : EqOn (deriv (fun y : ℝ ↦ cuspRay m' (y : ℂ)))
            (fun y : ℝ ↦ (1 / 2 + (m' : ℂ)) * cuspRay (m' + 1) (y : ℂ))
            (Metric.ball (α : ℝ) d₀) := fun y hy ↦ (hderiv_real m' (hU hy)).deriv
        exact (contDiffOn_const.mul (ihk (m' + 1))).congr hcongr
    have hiter_α (n : ℕ) : ∀ m : ℕ,
        iteratedDeriv n (fun y : ℝ ↦ cuspRay m (y : ℂ)) (α : ℝ) =
          (∏ j ∈ Finset.range n, (1 / 2 + ((m + j : ℕ) : ℂ))) * cuspRay (m + n) (α : ℂ) := by
      induction n with
      | zero => intro m; simp
      | succ n ih =>
        intro m
        rw [iteratedDeriv_succ']
        have hU : Metric.ball (α : ℝ) d₀ ⊆ {y : ℝ | d₀ < |y - x₀|} := fun y hy ↦ by
          have hd : |y - (α : ℝ)| < d₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          have htri : |(α : ℝ) - x₀| - |y - (α : ℝ)| ≤ |y - x₀| := by
            simpa [abs_sub_comm y (α : ℝ)] using abs_sub_abs_le_abs_sub ((α : ℝ) - x₀) ((α : ℝ) - y)
          dsimp [d₀] at hd ⊢; linarith
        have hcongr : EqOn (deriv (fun y : ℝ ↦ cuspRay m (y : ℂ)))
            (fun y : ℝ ↦ (1 / 2 + (m : ℂ)) * cuspRay (m + 1) (y : ℂ))
            (Metric.ball (α : ℝ) d₀) := fun y hy ↦ (hderiv_real m (hU hy)).deriv
        have hcd_loc : ContDiffAt ℝ n (fun y : ℝ ↦ cuspRay (m + 1) (y : ℂ)) (α : ℝ) :=
          (hcd_ball n (m + 1)).contDiffAt (Metric.ball_mem_nhds (α : ℝ) hd₀)
        rw [iteratedDeriv_eqOn_ball hcongr n (Metric.mem_ball_self hd₀),
          show (fun y : ℝ ↦ (1 / 2 + (m : ℂ)) * cuspRay (m + 1) (y : ℂ)) =
            ((1 / 2 + (m : ℂ)) • fun y : ℝ ↦ cuspRay (m + 1) (y : ℂ)) from rfl,
          iteratedDeriv_const_smul hcd_loc, smul_eq_mul, ih (m + 1), Finset.prod_range_succ']
        have hprod_eq : ∏ x ∈ Finset.range n, (1 / 2 + ((m + (x + 1) : ℕ) : ℂ)) =
            ∏ j ∈ Finset.range n, (1 / 2 + ((m + 1 + j : ℕ) : ℂ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; norm_cast; omega
        have hm_eq : m + (n + 1) = m + 1 + n := by omega
        rw [hprod_eq, hm_eq, Nat.add_zero, ← mul_assoc]
        congr 1
        exact mul_comm _ _
    have hcoeff_eq (n : ℕ) :
        iteratedDeriv n (fun x : ℝ ↦ rGammaPsi γ (x : ℂ)) (α : ℝ) =
          ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
            (∏ j ∈ Finset.range n, (1 / 2 + (j : ℂ))) * cuspRay n (α : ℂ) := by
      have hr_eq : (fun x : ℝ ↦ rGammaPsi γ (x : ℂ)) =
          ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ • fun x : ℝ ↦ cuspRay 0 (x : ℂ) := by
        ext x
        simp only [rGammaPsi_def, hc, ↓reduceIte, eichlerRayIntegral_def, Pi.smul_apply,
          smul_eq_mul, cuspRay, Nat.cast_zero, sub_zero]
        rw [show (x₀ : ℂ) = -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) by dsimp [x₀]; push_cast; rfl]
      have hcd_0 : ContDiffAt ℝ n (fun x : ℝ ↦ cuspRay 0 (x : ℂ)) (α : ℝ) :=
        (hcd_ball n 0).contDiffAt (Metric.ball_mem_nhds (α : ℝ) hd₀)
      rw [hr_eq, iteratedDeriv_const_smul hcd_0, smul_eq_mul, hiter_α n 0]
      simp only [Nat.zero_add]; ring
    let J_0 : ℝ := ∫ t in Ioi (0 : ℝ), ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖
    let C_N : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
      ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ *
      (d₀ ^ (-(1 / 2 : ℝ) - (N : ℝ)) * J_0) / (N.factorial : ℝ)
    refine Asymptotics.IsBigO.of_bound C_N ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) (half_pos hd₀))] with z hz hball
    have hz_dist : ‖z - (α : ℂ)‖ ≤ d₀ := by
      have hb : ‖z - (α : ℂ)‖ ≤ d₀ / 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      linarith
    let h : ℝ → ℂ := fun s ↦ (α : ℂ) + (s : ℂ) * (z - (α : ℂ))
    let g : ℕ → ℝ → ℂ := fun m s ↦
      (z - (α : ℂ)) ^ m * (∏ j ∈ Finset.range m, (1 / 2 + (j : ℂ))) * cuspRay m (h s)
    have hh_im {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (h s).im ≤ 0 := by
      simp only [h, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, zero_add, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hs.1 hz
    have hh_d₀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : d₀ < |(h s).re - x₀| := by
      have hre : |(h s).re - (α : ℝ)| ≤ d₀ / 2 := by
        have : (h s).re - (α : ℝ) = s * (z.re - (α : ℝ)) := by simp [h]
        rw [this, abs_mul, abs_of_nonneg hs.1]
        have hb : ‖z - (α : ℂ)‖ ≤ d₀ / 2 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hball
        calc s * |z.re - (α : ℝ)| ≤ 1 * ‖z - (α : ℂ)‖ :=
              mul_le_mul hs.2 (by simpa using Complex.abs_re_le_norm (z - (α : ℂ)))
                (abs_nonneg _) zero_le_one
          _ ≤ d₀ / 2 := by linarith
      have htri : |(α : ℝ) - x₀| - |(h s).re - (α : ℝ)| ≤ |(h s).re - x₀| := by
        simpa [abs_sub_comm (h s).re (α : ℝ)] using
          abs_sub_abs_le_abs_sub ((α : ℝ) - x₀) ((α : ℝ) - (h s).re)
      dsimp [d₀] at hre hd₀ ⊢; linarith
    have hcont : ∀ m ≤ N, ContinuousOn (g m) (Icc 0 1) := fun m _ ↦ by
      refine ContinuousOn.mul continuousOn_const ?_
      exact (hcont_ray m).comp (by fun_prop : Continuous h).continuousOn fun s hs ↦
        ⟨hh_im hs, hh_d₀ hs⟩
    have hderiv : ∀ m < N, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g m) (g (m + 1) s) s := by
      intro m _ s hs
      have hd := (hderiv_seg m hz hz_dist hs).const_mul
        ((z - (α : ℂ)) ^ m * ∏ j ∈ Finset.range m, (1 / 2 + (j : ℂ)))
      refine hd.congr_deriv ?_
      dsimp [g, h]; rw [pow_succ, Finset.prod_range_succ]; ring
    have hbd_N : ∀ s ∈ Icc (0 : ℝ) 1, ‖g N s‖ ≤
        ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * (d₀ ^ (-(1 / 2 : ℝ) - (N : ℝ)) * J_0) *
          ‖z - (α : ℂ)‖ ^ N := by
      intro s hs
      have hnorm_ray : ‖cuspRay N (h s)‖ ≤ d₀ ^ (-(1 / 2 : ℝ) - (N : ℝ)) * J_0 := by
        have h1 : ‖cuspRay N (h s)‖ ≤ ∫ t in Ioi (0 : ℝ),
            d₀ ^ (-(1 / 2 : ℝ) - (N : ℝ)) * ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on ?_ (hint_J.const_mul _) measurableSet_Ioi fun t _ ↦
            hnorm_ig N (hh_d₀ hs).le
          exact (hint_J.const_mul _).mono'
            (hmeas_ray N (hh_im hs) (fun h0 ↦ by
              have := hh_d₀ hs; rw [h0, sub_self, abs_zero] at this; linarith)).norm
            ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hnorm_ig N (hh_d₀ hs).le)
        exact h1.trans_eq (integral_const_mul _ _)
      dsimp [g]; rw [norm_mul, norm_mul, norm_pow]
      calc ‖z - (α : ℂ)‖ ^ N * ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * ‖cuspRay N (h s)‖
          ≤ ‖z - (α : ℂ)‖ ^ N * ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ *
              (d₀ ^ (-(1 / 2 : ℝ) - (N : ℝ)) * J_0) :=
            mul_le_mul_of_nonneg_left hnorm_ray (by positivity)
        _ = _ := by ring
    have hJ_0 : 0 ≤ J_0 := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
    have htay := taylor_remainder_bound g N (by positivity) hcont hderiv hbd_N
    have hlhs : rGammaPsi γ z - rGammaPsiTaylorPoly γ α N z =
        ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
          (g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)) := by
      have hg01 : g 0 1 = cuspRay 0 z := by simp [g, h]
      have hr_z : rGammaPsi γ z = ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * cuspRay 0 z := by
        simp only [rGammaPsi_def, hc, ↓reduceIte, eichlerRayIntegral_def, cuspRay]
        simp only [Nat.cast_zero, sub_zero]
        rw [show (x₀ : ℂ) = -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) by dsimp [x₀]; push_cast; rfl]
      rw [hr_z, rGammaPsiTaylorPoly_def, hg01, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hcoeff_eq n]
      simp only [g, h, Complex.ofReal_zero, zero_mul, add_zero]
      ring
    rw [hlhs, norm_mul, norm_pow]
    calc ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
          ‖g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)‖
        ≤ ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
            (‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * (d₀ ^ (-(1 / 2 : ℝ) - (N : ℝ)) * J_0) *
              ‖z - (α : ℂ)‖ ^ N / (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left htay (norm_nonneg _)
      _ = C_N * ‖z - (α : ℂ)‖ ^ N := by dsimp [C_N]; ring

private lemma iteratedDeriv_comp_two_mul (n : ℕ) :
    ∀ f : ℝ → ℂ, ContDiff ℝ (n : ℕ) f → ∀ x : ℝ,
      iteratedDeriv n (fun y : ℝ ↦ f (2 * y)) x = (2 : ℂ) ^ n * iteratedDeriv n f (2 * x) := by
  induction n with
  | zero => intro f _ x; simp
  | succ n ih =>
    intro f hf x
    have hsucc : ContDiff ℝ (n + 1 : ℕ) f := hf
    have hderiv_cd : ContDiff ℝ (n : ℕ) (deriv f) :=
      (contDiff_succ_iff_deriv.mp (by simpa using hsucc)).2.2
    have hdiff1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hd_eq : deriv (fun y : ℝ ↦ f (2 * y)) = (2 : ℂ) • fun y : ℝ ↦ deriv f (2 * y) := by
      ext y
      have hfd : DifferentiableAt ℝ f (2 * y) := (hdiff1.differentiable (by simp)) (2 * y)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have hcomp := hfd.hasDerivAt.scomp y hd2
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hcomp.deriv
    have hd_cd : ContDiff ℝ (n : ℕ) (fun y : ℝ ↦ deriv f (2 * y)) :=
      hderiv_cd.comp (contDiff_const.mul contDiff_id)
    rw [iteratedDeriv_succ', hd_eq, iteratedDeriv_const_smul hd_cd.contDiffAt, smul_eq_mul,
      ih (deriv f) hderiv_cd x, ← iteratedDeriv_succ' (f := f), pow_succ']
    ring

/-- All-orders Taylor expansion of $\tau \mapsto R_{\delta,\psi}(\tau)$ on the closed lower
half-plane near every rational point $\alpha \in \mathbb{Q}$ away from $\delta^{-1}(i\infty)$. -/
theorem isBigO_RDeltaPsi_taylor (δ : gammaThetaConj) {α : ℚ}
    (hα : (δ.1 1 0 : ℝ) * (α : ℝ) + (δ.1 1 1 : ℝ) ≠ 0) (N : ℕ) :
    (fun τ : ℂ ↦ RDeltaPsi δ τ - RDeltaPsiTaylorPoly δ α N τ)
      =O[nhdsWithin (α : ℂ) {τ : ℂ | τ.im ≤ 0}]
      (fun τ : ℂ ↦ (τ - (α : ℂ)) ^ N) := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv_r : (2 : ℝ) * ((δ.1 1 0 / 2 : ℤ) : ℝ) = (δ.1 1 0 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (by omega)
  have hα2 : ((conjByD δ) 1 0 : ℝ) * ((2 * α : ℚ) : ℝ) + ((conjByD δ) 1 1 : ℝ) ≠ 0 := by
    simp only [conjByD_apply_one_zero, conjByD_apply_one_one, Rat.cast_mul, Rat.cast_ofNat]
    intro h0; apply hα; linear_combination h0 - (α : ℝ) * hdiv_r
  let S_1 : Set ℂ := {τ : ℂ | τ.im ≤ 0}
  let S_2 : Set ℂ := {z : ℂ | z.im ≤ 0}
  have htend : Tendsto (fun τ : ℂ ↦ 2 * τ) (nhdsWithin (α : ℂ) S_1)
      (nhdsWithin ((2 * α : ℚ) : ℂ) S_2) := by
    have hc : Continuous (fun τ : ℂ ↦ 2 * τ) := by fun_prop
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Rat.cast_mul, Rat.cast_ofNat] using
        (hc.tendsto (α : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    simpa [S_2] using mul_nonpos_of_nonneg_of_nonpos zero_le_two hτ
  have hcomp := (isBigO_rGammaPsi_taylor (conjByD δ) hα2 N).comp_tendsto htend
  have hpow : (fun τ : ℂ ↦ (2 * τ - ((2 * α : ℚ) : ℂ)) ^ N)
      =O[nhdsWithin (α : ℂ) S_1] (fun τ : ℂ ↦ (τ - (α : ℂ)) ^ N) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ N) (Eventually.of_forall fun τ ↦ ?_)
    rw [show 2 * τ - ((2 * α : ℚ) : ℂ) = 2 * (τ - (α : ℂ)) by push_cast; ring,
      mul_pow, norm_mul, norm_pow, Complex.norm_ofNat]
  have hpoly (τ : ℂ) :
      rGammaPsiTaylorPoly (conjByD δ) (2 * α) N (2 * τ) = RDeltaPsiTaylorPoly δ α N τ := by
    rw [rGammaPsiTaylorPoly_def, RDeltaPsiTaylorPoly_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcd : ContDiff ℝ (n : ℕ) (fun y : ℝ ↦ rGammaPsi (conjByD δ) (y : ℂ)) :=
      (contDiff_rGammaPsi (conjByD δ) (conjByD_mem_gammaTheta δ)).of_le (by simp)
    have hfun_eq : (fun x : ℝ ↦ RDeltaPsi δ (x : ℂ)) =
        fun x : ℝ ↦ rGammaPsi (conjByD δ) ((2 * x : ℝ) : ℂ) := by
      ext x; simp [RDeltaPsi_def]
    have hderiv_eq := iteratedDeriv_comp_two_mul n
      (fun y : ℝ ↦ rGammaPsi (conjByD δ) (y : ℂ)) hcd (α : ℝ)
    rw [hfun_eq, hderiv_eq, show (2 : ℝ) * (α : ℝ) = ((2 * α : ℚ) : ℝ) by push_cast; ring,
      show 2 * τ - ((2 * α : ℚ) : ℂ) = 2 * (τ - (α : ℂ)) by push_cast; ring, mul_pow]
    ring
  refine (hcomp.trans hpow).congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  dsimp [Function.comp_def]
  rw [RDeltaPsi_def, hpoly τ]

/-! ### 3. All-orders strong quantum modularity on `Γ_θ` and `Γ_Θ` -/

private noncomputable def moebiusC (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))

private def moebiusQ (γ : SL(2, ℤ)) (α : ℚ) : ℚ :=
  ((γ 0 0 : ℚ) * α + (γ 0 1 : ℚ)) / ((γ 1 0 : ℚ) * α + (γ 1 1 : ℚ))

private lemma moebius_lower_cone_rat (γ : SL(2, ℤ)) {α : ℚ}
    (hα : (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ) ≠ 0) {K : ℝ} (hK : 0 < K) :
    ∃ K' > 0,
      Tendsto (moebiusC γ)
        (nhdsWithin (α : ℂ) {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)})
        (nhdsWithin ((moebiusQ γ α : ℚ) : ℂ)
          {w : ℂ | w.im < 0 ∧ |w.re - (moebiusQ γ α : ℝ)| ≤ K' * (-w.im)}) ∧
      (fun z : ℂ ↦ moebiusC γ z - ((moebiusQ γ α : ℚ) : ℂ))
        =O[nhdsWithin (α : ℂ) {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}]
        (fun z : ℂ ↦ z - (α : ℂ)) := by
  let K' : ℝ := (9 / 2) * Real.sqrt (K ^ 2 + 1) + 1
  have hK' : 0 < K' := by positivity
  let q₀ : ℝ := (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ)
  let c₀ : ℝ := |q₀|
  have hc₀ : 0 < c₀ := abs_pos.mpr hα
  let r₀ : ℝ := c₀ / (2 * (|(γ 1 0 : ℝ)| + 1))
  have hr₀ : 0 < r₀ := by positivity
  have hq₀_q : (γ 1 0 : ℚ) * α + (γ 1 1 : ℚ) ≠ 0 := by
    intro h0; apply hα; exact_mod_cast h0
  have hq₀_c : (q₀ : ℂ) = (γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ) := by
    dsimp [q₀]; push_cast; rfl
  have hq₀_c_ne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hsub_id {z : ℂ} (hz_q : (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) ≠ 0) :
      moebiusC γ z - ((moebiusQ γ α : ℚ) : ℂ) =
        (z - (α : ℂ)) / (((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) * (q₀ : ℂ)) := by
    dsimp [moebiusC, moebiusQ]
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_add, Rat.cast_mul]
    simp only [Rat.cast_intCast]
    rw [← hq₀_c, div_sub_div _ _ hz_q hq₀_c_ne, hq₀_c]
    congr 1
    have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
      exact_mod_cast sl_det_one γ
    linear_combination (z - (α : ℂ)) * hdet
  have hball_bounds {z : ℂ} (hball : ‖z - (α : ℂ)‖ ≤ r₀) :
      c₀ / 2 ≤ ‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ ∧
        ‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ ≤ 3 * c₀ / 2 := by
    let q : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)
    have hq_diff : ‖q - (q₀ : ℂ)‖ ≤ c₀ / 2 := by
      have hd : q - (q₀ : ℂ) = (γ 1 0 : ℂ) * (z - (α : ℂ)) := by
        rw [hq₀_c]; dsimp [q]; ring
      rw [hd, norm_mul, Complex.norm_intCast]
      calc |(γ 1 0 : ℝ)| * ‖z - (α : ℂ)‖ ≤ (|(γ 1 0 : ℝ)| + 1) * r₀ :=
            mul_le_mul (by linarith) hball (norm_nonneg _) (by positivity)
        _ = c₀ / 2 := by dsimp [r₀]; field_simp [(by positivity : |(γ 1 0 : ℝ)| + 1 ≠ 0)]
    have hq₀_norm : ‖(q₀ : ℂ)‖ = c₀ := by simp [c₀]
    refine ⟨?_, ?_⟩
    · have htri := norm_sub_norm_le (q₀ : ℂ) q
      rw [norm_sub_rev] at htri
      linarith
    · have htri : ‖q‖ ≤ ‖(q₀ : ℂ)‖ + ‖q - (q₀ : ℂ)‖ := by
        simpa using norm_add_le (q₀ : ℂ) (q - (q₀ : ℂ))
      linarith
  let S_low : Set ℂ := {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}
  let S_low' : Set ℂ := {w : ℂ | w.im < 0 ∧ |w.re - (moebiusQ γ α : ℝ)| ≤ K' * (-w.im)}
  have hO : (fun z : ℂ ↦ moebiusC γ z - ((moebiusQ γ α : ℚ) : ℂ))
      =O[nhdsWithin (α : ℂ) S_low] (fun z : ℂ ↦ z - (α : ℂ)) := by
    refine Asymptotics.IsBigO.of_bound (2 / c₀ ^ 2) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hr₀)] with z hball
    have hzb : ‖z - (α : ℂ)‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    obtain ⟨hq_lo, _⟩ := hball_bounds hzb
    have hq_ne : (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hsub_id hq_ne, norm_div, norm_mul, show ‖(q₀ : ℂ)‖ = c₀ by simp [c₀], div_eq_mul_inv,
      mul_comm ‖z - (α : ℂ)‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : c₀ ^ 2 / 2 ≤ ‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ * c₀ := by nlinarith
    calc (1 : ℝ) = (2 / c₀ ^ 2) * (c₀ ^ 2 / 2) := by field_simp [hc₀.ne']
      _ ≤ (2 / c₀ ^ 2) * (‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ * c₀) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have htend : Tendsto (moebiusC γ) (nhdsWithin (α : ℂ) S_low)
      (nhdsWithin ((moebiusQ γ α : ℚ) : ℂ) S_low') := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hzero : Tendsto (fun z : ℂ ↦ moebiusC γ z - ((moebiusQ γ α : ℚ) : ℂ))
          (nhdsWithin (α : ℂ) S_low) (nhds 0) :=
        hO.trans_tendsto (by
          rw [← sub_self (α : ℂ)]
          exact ((continuous_id.sub continuous_const).tendsto (α : ℂ)).mono_left
            nhdsWithin_le_nhds)
      simpa using hzero.add (tendsto_const_nhds (x := ((moebiusQ γ α : ℚ) : ℂ)))
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hr₀)] with z hz hball
      have hz_im : z.im < 0 := hz.1
      have hzb : ‖z - (α : ℂ)‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      obtain ⟨hq_lo, hq_hi⟩ := hball_bounds hzb
      have hq_ne : (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
      have him_eq : (moebiusC γ z).im = z.im / Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
        dsimp [moebiusC]
        rw [Complex.div_im]
        have hdet : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by
          exact_mod_cast sl_det_one γ
        have hnsq_ne : Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ≠ 0 :=
          (Complex.normSq_pos.mpr hq_ne).ne'
        simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
          sub_zero, Complex.add_im, Complex.mul_im]
        field_simp [hnsq_ne]
        linear_combination z.im * hdet
      have hw_im_neg : (moebiusC γ z).im < 0 := by
        rw [him_eq]
        exact div_neg_of_neg_of_pos hz_im (Complex.normSq_pos.mpr hq_ne)
      have hnormSq_le : Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ≤ 9 * c₀ ^ 2 / 4 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))]
      have him_ge : 4 / (9 * c₀ ^ 2) * (-z.im) ≤ -(moebiusC γ z).im := by
        rw [him_eq, show -(z.im / Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
            (-z.im) / Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) by ring]
        have hpos_nsq : 0 < Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) :=
          Complex.normSq_pos.mpr hq_ne
        calc 4 / (9 * c₀ ^ 2) * (-z.im) = (-z.im) / (9 * c₀ ^ 2 / 4) := by ring
          _ ≤ (-z.im) / Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) :=
              div_le_div_of_nonneg_left (by linarith) hpos_nsq hnormSq_le
      have hznorm_le : ‖z - (α : ℂ)‖ ≤ Real.sqrt (K ^ 2 + 1) * (-z.im) := by
        have hsq : ‖z - (α : ℂ)‖ ^ 2 ≤ (Real.sqrt (K ^ 2 + 1) * (-z.im)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hre : (z - (α : ℂ)).re = z.re - (α : ℝ) := by simp
          have him : (z - (α : ℂ)).im = z.im := by simp
          rw [hre, him, ← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)]
          have hsq_re : (z.re - (α : ℝ)) ^ 2 ≤ (K * (-z.im)) ^ 2 := by
            rw [← sq_abs (z.re - (α : ℝ))]
            exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))).mp hsq
      have hre_diff : |(moebiusC γ z).re - (moebiusQ γ α : ℝ)| ≤
          (2 / c₀ ^ 2) * ‖z - (α : ℂ)‖ := by
        have hre_eq : (moebiusC γ z).re - (moebiusQ γ α : ℝ) =
            (moebiusC γ z - ((moebiusQ γ α : ℚ) : ℂ)).re := by simp
        refine (hre_eq ▸ Complex.abs_re_le_norm _).trans ?_
        rw [hsub_id hq_ne, norm_div, norm_mul, show ‖(q₀ : ℂ)‖ = c₀ by simp [c₀], div_eq_mul_inv,
          mul_comm ‖z - (α : ℂ)‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have h1 : c₀ ^ 2 / 2 ≤ ‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ * c₀ := by nlinarith
        calc (1 : ℝ) = (2 / c₀ ^ 2) * (c₀ ^ 2 / 2) := by field_simp [hc₀.ne']
          _ ≤ (2 / c₀ ^ 2) * (‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ * c₀) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      refine ⟨hw_im_neg, ?_⟩
      calc |(moebiusC γ z).re - (moebiusQ γ α : ℝ)|
          ≤ (2 / c₀ ^ 2) * (Real.sqrt (K ^ 2 + 1) * (-z.im)) :=
            hre_diff.trans (mul_le_mul_of_nonneg_left hznorm_le (by positivity))
        _ = ((9 / 2) * Real.sqrt (K ^ 2 + 1)) * (4 / (9 * c₀ ^ 2) * (-z.im)) := by
            field_simp [hc₀.ne']; ring
        _ ≤ ((9 / 2) * Real.sqrt (K ^ 2 + 1)) * (-(moebiusC γ z).im) :=
            mul_le_mul_of_nonneg_left him_ge (by positivity)
        _ ≤ K' * (-(moebiusC γ z).im) :=
            mul_le_mul_of_nonneg_right (by dsimp [K']; linarith) (by linarith)
  exact ⟨K', hK', htend, hO⟩

/-- All-orders strong quantum modularity of $\vartheta_\psi$ at every rational cusp
$\alpha \in \mathbb{Q}$ and every $\gamma \in \Gamma_\theta$ ($\gamma_{1,0} \neq 0$ or
$\gamma_{1,1} > 0$, $\gamma_{1,0}\alpha + \gamma_{1,1} \neq 0$): in any lower Stolz cone at
$\alpha$, the asymptotic power series of $\vartheta_\psi$, its weight-$1/2$ slash under $\gamma$,
and the Taylor polynomial of $r_{\gamma,\psi}$ agree up to $O((z - \alpha)^N)$ for every
$N \in \mathbb{N}$. -/
theorem strong_quantum_modularity_varthetaPsi_all_orders {γ : SL(2, ℤ)}
    (hγ : γ ∈ ModularGroup.GammaTheta) (hden : γ 1 0 ≠ 0 ∨ 0 < γ 1 1) {α : ℚ}
    (hα : (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ) ≠ 0) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    (fun z : ℂ ↦ varthetaPsiAsympPoly α N z -
        (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
          varthetaPsiAsympPoly (((γ 0 0 : ℚ) * α + (γ 0 1 : ℚ)) / ((γ 1 0 : ℚ) * α + (γ 1 1 : ℚ)))
            N (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) -
        rGammaPsiTaylorPoly γ α N z)
      =O[nhdsWithin (α : ℂ) {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}]
      (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
  let S_low : Set ℂ := {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}
  obtain ⟨K', hK', htend_γ, hdiff_γ⟩ := moebius_lower_cone_rat γ hα hK
  have h1 : (fun z : ℂ ↦ eichlerLower z - varthetaPsiAsympPoly α N z)
      =O[nhdsWithin (α : ℂ) S_low] (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
    simpa only [varthetaPsiAsympPoly_def] using isBigO_eichlerLower_asymptotic_cone α hK N
  have h2_raw := (isBigO_eichlerLower_asymptotic_cone (moebiusQ γ α) hK' N).comp_tendsto htend_γ
  have h2_diff : (fun z : ℂ ↦ eichlerLower (moebiusC γ z) -
        varthetaPsiAsympPoly (moebiusQ γ α) N (moebiusC γ z))
      =O[nhdsWithin (α : ℂ) S_low] (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
    have hcomp := h2_raw.trans (hdiff_γ.pow N)
    simpa only [Function.comp_def, varthetaPsiAsympPoly_def] using hcomp
  have h2 : (fun z : ℂ ↦ (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (eichlerLower (moebiusC γ z) - varthetaPsiAsympPoly (moebiusQ γ α) N (moebiusC γ z)))
      =O[nhdsWithin (α : ℂ) S_low] (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
    let c₀ : ℝ := |(γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ)|
    have hc₀ : 0 < c₀ := abs_pos.mpr hα
    let r₀ : ℝ := c₀ / (2 * (|(γ 1 0 : ℝ)| + 1))
    have hr₀ : 0 < r₀ := by positivity
    let M_j : ℝ := ‖(muPsi γ)⁻¹‖ * (c₀ / 2) ^ (-(1 / 2 : ℝ))
    obtain ⟨C_2, hC_2_ev⟩ := h2_diff.bound
    refine Asymptotics.IsBigO.of_bound (M_j * C_2) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hr₀), hC_2_ev] with
      z hball hz_2
    let q : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)
    let q₀ : ℂ := (γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ)
    have hq₀_norm : ‖q₀‖ = c₀ := by
      dsimp [q₀, c₀]; norm_cast
    have hzb : ‖z - (α : ℂ)‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hq_diff : ‖q - q₀‖ ≤ c₀ / 2 := by
      have hd : q - q₀ = (γ 1 0 : ℂ) * (z - (α : ℂ)) := by dsimp [q, q₀]; ring
      rw [hd, norm_mul, Complex.norm_intCast]
      calc |(γ 1 0 : ℝ)| * ‖z - (α : ℂ)‖ ≤ (|(γ 1 0 : ℝ)| + 1) * r₀ :=
            mul_le_mul (by linarith) hzb (norm_nonneg _) (by positivity)
        _ = c₀ / 2 := by dsimp [r₀]; field_simp [(by positivity : |(γ 1 0 : ℝ)| + 1 ≠ 0)]
    have hq_lo : c₀ / 2 ≤ ‖q‖ := by
      have htri := norm_sub_norm_le q₀ q
      rw [norm_sub_rev] at htri
      linarith
    have hq_ne : q ≠ 0 := norm_pos_iff.mp (by linarith)
    have hj_le : ‖(muPsi γ)⁻¹ * q ^ (-(1 / 2 : ℂ))‖ ≤ M_j := by
      rw [norm_mul, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_real hq_ne]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hc₀) hq_lo (by norm_num)) (norm_nonneg _)
    rw [norm_mul]
    calc ‖(muPsi γ)⁻¹ * q ^ (-(1 / 2 : ℂ))‖ *
          ‖eichlerLower (moebiusC γ z) - varthetaPsiAsympPoly (moebiusQ γ α) N (moebiusC γ z)‖
        ≤ M_j * (C_2 * ‖(z - (α : ℂ)) ^ N‖) :=
          mul_le_mul hj_le hz_2 (norm_nonneg _) (by positivity)
      _ = M_j * C_2 * ‖(z - (α : ℂ)) ^ N‖ := by ring
  have h3 : (fun z : ℂ ↦ rGammaPsi γ z - rGammaPsiTaylorPoly γ α N z)
      =O[nhdsWithin (α : ℂ) S_low] (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) :=
    (isBigO_rGammaPsi_taylor γ hα N).mono (nhdsWithin_mono (α : ℂ) fun _ hz ↦ hz.1.le)
  have hcomb := (h1.neg_left.add h2).add h3
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hmod := eichlerLower_sub_slash_eq_rGammaPsi hγ hden hz.1
  dsimp [moebiusC, moebiusQ] at hmod ⊢
  linear_combination -hmod

/-- All-orders strong quantum modularity of $\Theta(\tau) = \vartheta_\psi(2\tau)$ at every
rational cusp $\alpha \in \mathbb{Q}$ and every $\delta \in \Gamma_\Theta$ with
$\delta_{1,0}\alpha + \delta_{1,1} \neq 0$ (Theorem 3):
in any lower Stolz cone at $\alpha$, the asymptotic power series of $\Theta$, its weight-$1/2$
slash under $\delta$, and the Taylor polynomial of $R_{\delta,\psi}$ agree up to
$O((\tau - \alpha)^N)$ for every $N \in \mathbb{N}$. -/
theorem strong_quantum_modularity_theta_all_orders (δ : gammaThetaConj) {α : ℚ}
    (hα : (δ.1 1 0 : ℝ) * (α : ℝ) + (δ.1 1 1 : ℝ) ≠ 0) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    (fun τ : ℂ ↦ thetaAsympPoly α N τ -
        (nuTheta δ)⁻¹ * ((δ.1 1 0 : ℂ) * τ + (δ.1 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
          thetaAsympPoly
            (((δ.1 0 0 : ℚ) * α + (δ.1 0 1 : ℚ)) / ((δ.1 1 0 : ℚ) * α + (δ.1 1 1 : ℚ))) N
            (((δ.1 0 0 : ℂ) * τ + (δ.1 0 1 : ℂ)) / ((δ.1 1 0 : ℂ) * τ + (δ.1 1 1 : ℂ))) -
        RDeltaPsiTaylorPoly δ α N τ)
      =O[nhdsWithin (α : ℂ) {τ : ℂ | τ.im < 0 ∧ |τ.re - (α : ℝ)| ≤ K * (-τ.im)}]
      (fun τ : ℂ ↦ (τ - (α : ℂ)) ^ N) := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv_z : 2 * (δ.1 1 0 / 2) = δ.1 1 0 := Int.mul_ediv_cancel' (by omega)
  have hdiv_r : (2 : ℝ) * ((δ.1 1 0 / 2 : ℤ) : ℝ) = (δ.1 1 0 : ℝ) := by exact_mod_cast hdiv_z
  have hdiv_q : (2 : ℚ) * ((δ.1 1 0 / 2 : ℤ) : ℚ) = (δ.1 1 0 : ℚ) := by exact_mod_cast hdiv_z
  have hdiv_c : (2 : ℂ) * ((δ.1 1 0 / 2 : ℤ) : ℂ) = (δ.1 1 0 : ℂ) := by exact_mod_cast hdiv_z
  have hden : (conjByD δ) 1 0 ≠ 0 ∨ 0 < (conjByD δ) 1 1 := by
    by_cases hc : (conjByD δ) 1 0 = 0
    · right
      have hc0 : δ.1 1 0 = 0 := by simp only [conjByD_apply_one_zero] at hc; omega
      have hdet := sl_det_one δ.1; rw [hc0, mul_zero, sub_zero] at hdet
      have hd11 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.1
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩
      · simp [hd]
      · omega
    · exact Or.inl hc
  have hα2 : ((conjByD δ) 1 0 : ℝ) * ((2 * α : ℚ) : ℝ) + ((conjByD δ) 1 1 : ℝ) ≠ 0 := by
    simp only [conjByD_apply_one_zero, conjByD_apply_one_one, Rat.cast_mul, Rat.cast_ofNat]
    intro h0; apply hα; linear_combination h0 - (α : ℝ) * hdiv_r
  let S_1 : Set ℂ := {τ : ℂ | τ.im < 0 ∧ |τ.re - (α : ℝ)| ≤ K * (-τ.im)}
  let S_2 : Set ℂ := {z : ℂ | z.im < 0 ∧ |z.re - ((2 * α : ℚ) : ℝ)| ≤ K * (-z.im)}
  have htend : Tendsto (fun τ : ℂ ↦ 2 * τ) (nhdsWithin (α : ℂ) S_1)
      (nhdsWithin ((2 * α : ℚ) : ℂ) S_2) := by
    have hc : Continuous (fun τ : ℂ ↦ 2 * τ) := by fun_prop
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Rat.cast_mul, Rat.cast_ofNat] using
        (hc.tendsto (α : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
      linarith [hτ.1]
    · have hre : (2 * τ).re - ((2 * α : ℚ) : ℝ) = 2 * (τ.re - (α : ℝ)) := by
        simp [Rat.cast_mul, Rat.cast_ofNat]; ring
      have him : -(2 * τ).im = 2 * (-τ.im) := by simp
      rw [hre, him, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      linarith [hτ.2]
  have hcomp := (strong_quantum_modularity_varthetaPsi_all_orders
    (conjByD_mem_gammaTheta δ) hden hα2 hK N).comp_tendsto htend
  have hpow : (fun τ : ℂ ↦ (2 * τ - ((2 * α : ℚ) : ℂ)) ^ N)
      =O[nhdsWithin (α : ℂ) S_1] (fun τ : ℂ ↦ (τ - (α : ℂ)) ^ N) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ N) (Eventually.of_forall fun τ ↦ ?_)
    rw [show 2 * τ - ((2 * α : ℚ) : ℂ) = 2 * (τ - (α : ℂ)) by push_cast; ring,
      mul_pow, norm_mul, norm_pow, Complex.norm_ofNat]
  have hpoly_theta (β : ℚ) (τ : ℂ) :
      varthetaPsiAsympPoly (2 * β) N (2 * τ) = thetaAsympPoly β N τ := by
    rw [varthetaPsiAsympPoly_def, thetaAsympPoly_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [thetaAsympCoeff_def, show 2 * τ - ((2 * β : ℚ) : ℂ) = 2 * (τ - (β : ℂ)) by push_cast; ring,
      mul_pow]
    ring
  have hpoly_R (τ : ℂ) :
      rGammaPsiTaylorPoly (conjByD δ) (2 * α) N (2 * τ) = RDeltaPsiTaylorPoly δ α N τ := by
    rw [rGammaPsiTaylorPoly_def, RDeltaPsiTaylorPoly_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcd : ContDiff ℝ (n : ℕ) (fun y : ℝ ↦ rGammaPsi (conjByD δ) (y : ℂ)) :=
      (contDiff_rGammaPsi (conjByD δ) (conjByD_mem_gammaTheta δ)).of_le (by simp)
    have hfun_eq : (fun x : ℝ ↦ RDeltaPsi δ (x : ℂ)) =
        fun x : ℝ ↦ rGammaPsi (conjByD δ) ((2 * x : ℝ) : ℂ) := by
      ext x; simp [RDeltaPsi_def]
    have hderiv_eq := iteratedDeriv_comp_two_mul n
      (fun y : ℝ ↦ rGammaPsi (conjByD δ) (y : ℂ)) hcd (α : ℝ)
    rw [hfun_eq, hderiv_eq, show (2 : ℝ) * (α : ℝ) = ((2 * α : ℚ) : ℝ) by push_cast; ring,
      show 2 * τ - ((2 * α : ℚ) : ℂ) = 2 * (τ - (α : ℂ)) by push_cast; ring, mul_pow]
    ring
  have hden_eq (τ : ℂ) :
      ((conjByD δ) 1 0 : ℂ) * (2 * τ) + ((conjByD δ) 1 1 : ℂ) =
        (δ.1 1 0 : ℂ) * τ + (δ.1 1 1 : ℂ) := by
    simp only [conjByD_apply_one_zero, conjByD_apply_one_one]
    linear_combination τ * hdiv_c
  have harg_q :
      (((conjByD δ) 0 0 : ℚ) * (2 * α) + ((conjByD δ) 0 1 : ℚ)) /
        (((conjByD δ) 1 0 : ℚ) * (2 * α) + ((conjByD δ) 1 1 : ℚ)) =
      2 * (((δ.1 0 0 : ℚ) * α + (δ.1 0 1 : ℚ)) / ((δ.1 1 0 : ℚ) * α + (δ.1 1 1 : ℚ))) := by
    simp only [conjByD_apply_zero_zero, conjByD_apply_zero_one, conjByD_apply_one_zero,
      conjByD_apply_one_one, Int.cast_mul, Int.cast_ofNat]
    rw [show ((δ.1 1 0 / 2 : ℤ) : ℚ) * (2 * α) + (δ.1 1 1 : ℚ) =
        (δ.1 1 0 : ℚ) * α + (δ.1 1 1 : ℚ) by linear_combination α * hdiv_q]
    ring
  have harg_c (τ : ℂ) :
      (((conjByD δ) 0 0 : ℂ) * (2 * τ) + ((conjByD δ) 0 1 : ℂ)) /
        (((conjByD δ) 1 0 : ℂ) * (2 * τ) + ((conjByD δ) 1 1 : ℂ)) =
      2 * (((δ.1 0 0 : ℂ) * τ + (δ.1 0 1 : ℂ)) / ((δ.1 1 0 : ℂ) * τ + (δ.1 1 1 : ℂ))) := by
    simp only [conjByD_apply_zero_zero, conjByD_apply_zero_one, conjByD_apply_one_zero,
      conjByD_apply_one_one, Int.cast_mul, Int.cast_ofNat]
    rw [show ((δ.1 1 0 / 2 : ℤ) : ℂ) * (2 * τ) + (δ.1 1 1 : ℂ) =
        (δ.1 1 0 : ℂ) * τ + (δ.1 1 1 : ℂ) by linear_combination τ * hdiv_c]
    ring
  refine (hcomp.trans hpow).congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  dsimp [Function.comp_def]
  rw [hpoly_theta α τ, ← nuTheta_def δ, harg_q, harg_c τ, hden_eq τ, hpoly_theta _ _, hpoly_R τ]

end Papers.arxiv_2606_11011
