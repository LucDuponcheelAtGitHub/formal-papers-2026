module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
public import PaperLib.NumberTheory.FunctionField.QuadraticLFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_18452.CriticalStripResonator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Extreme Values and Large-Value Proportions in the Critical Strip (Section 5)

Completes Section 5 (Section 6 in v2) of Hossain (`arXiv:2609.18452v3`, `New_version.tex`),
establishing Theorem 1.2 (numbered Theorem 1.3 in v2, hence the Lean names `theorem_1_3_part1`
and `theorem_1_3_part2`) verbatim together with the following remark on `b → 1⁻`:

1. Uniform Weil RH prime-sum bridge (`abs_log_quadLFunctionReal_sub_primeLogApprox_le`) to
   `Real.log (quadLFunctionReal P σ)` (Eq. (6.2)).
2. Theorem 1.3 Part 1 (`theorem_1_3_part1`): extreme value lower bound for `ln L(σ, χ_P)`.
3. Theorem 1.3 Part 2 (`theorem_1_3_part2`): proportion lower bound for `Φ_N(σ, ξ)`.
4. Remark 1.6 (`betaQSigma_tendsto_atTop_one`, `lumleyBeta_lt_betaQSigma_limit`): limit as
   `b → 1⁻` and strict improvement over Lumley's constant `β'_q(σ)`.

## Main declarations

* `critTau`, `critTau_def`, `critTau_nonneg`, `critTau_pos`.
* `critProportion`, `critProportion_def`, `lumleyBeta`, `lumleyBeta_def`.
* `abs_log_quadLFunctionReal_sub_primeLogApprox_le`.
* `theorem_1_3_part1`, `theorem_1_3_part2`.
* `betaQSigma_tendsto_atTop_one`, `lumleyBeta_lt_betaQSigma_limit`, `critValues_zmod_three_witness`.
-/

namespace Papers.arxiv_2609_18452

open Polynomial

public section

/-! ### 1. Threshold, Proportion, and Remark 1.6 Constants -/

/-- Threshold $\tau_{\xi,\mathbf{N}} = \beta_q(\sigma,b)(1 - \xi \alpha_q(b))^{1-\sigma}
\mathbf{N}^{1-\sigma} (\log_q \mathbf{N})^{-\sigma}$ from Theorem 1.3. -/
@[expose] noncomputable def critTau (F : Type*) (σ b ξ : ℝ) (N : ℕ) : ℝ :=
  betaQSigma F σ b * (1 - ξ * alphaQ F b) ^ (1 - σ) * (N : ℝ) ^ (1 - σ) *
    (Real.logb (Nat.card F) N) ^ (-σ)

/-- Definitional unfolding of `critTau`. -/
theorem critTau_def (F : Type*) (σ b ξ : ℝ) (N : ℕ) :
    critTau F σ b ξ N =
      betaQSigma F σ b * (1 - ξ * alphaQ F b) ^ (1 - σ) * (N : ℝ) ^ (1 - σ) *
        (Real.logb (Nat.card F) N) ^ (-σ) := rfl

/-- Proportion $\Phi_{\mathbf{N}}(\sigma,\xi)$ of monic irreducibles
$P \in \mathcal{P}_{\mathbf{N}}$ with $\ln L(\sigma,\chi_P) \ge \tau_{\xi,\mathbf{N}}$. -/
@[expose] noncomputable def critProportion (F : Type*) [Field F] [Finite F]
    (σ b ξ : ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((monicIrreduciblesFinset F N).filter
      (fun P ↦ critTau F σ b ξ N ≤ Real.log (quadLFunctionReal P σ))).card : ℝ) /
    (monicIrreducibleCount F N : ℝ)

/-- Definitional unfolding of `critProportion`. -/
theorem critProportion_def (F : Type*) [Field F] [Finite F] (σ b ξ : ℝ) (N : ℕ)
    [DecidablePred (fun P : F[X] ↦ critTau F σ b ξ N ≤ Real.log (quadLFunctionReal P σ))] :
    critProportion F σ b ξ N =
      (((monicIrreduciblesFinset F N).filter
          (fun P ↦ critTau F σ b ξ N ≤ Real.log (quadLFunctionReal P σ))).card : ℝ) /
        (monicIrreducibleCount F N : ℝ) := by
  unfold critProportion
  rw [Finset.filter_congr_decidable]

/-- Lumley's 2021 critical-strip constant $\beta'_q(\sigma) = \zeta_q(2-\sigma) /
(10 q \zeta_q(2))^{1-\sigma}$ from Eq. (1.2) and Remark 1.6. -/
@[expose] noncomputable def lumleyBeta (F : Type*) (σ : ℝ) : ℝ :=
  polyZeta F (2 - σ) / (10 * (Nat.card F : ℝ) * polyZeta F 2) ^ (1 - σ)

/-- Definitional unfolding of `lumleyBeta`. -/
theorem lumleyBeta_def (F : Type*) (σ : ℝ) :
    lumleyBeta F σ =
      polyZeta F (2 - σ) / (10 * (Nat.card F : ℝ) * polyZeta F 2) ^ (1 - σ) := rfl

/-- Nonnegativity of `critTau F σ b ξ N` for `σ < 1`, `0 < b`, `ξ ≤ 1 / alphaQ F b`, and
`1 ≤ N`. -/
theorem critTau_nonneg {F : Type*} [Finite F] [Nontrivial F] {σ b ξ : ℝ} (hσ : σ < 1)
    (hb : 0 < b) (hξ : ξ ≤ 1 / alphaQ F b) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ critTau F σ b ξ N := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have h1mx : 0 ≤ 1 - ξ * alphaQ F b := by
    have hmul : ξ * alphaQ F b ≤ 1 := by simpa [one_div] using (le_div_iff₀ (alphaQ_pos hb)).mp hξ
    linarith
  rw [critTau_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (betaQSigma_pos hσ hb).le (Real.rpow_nonneg h1mx _))
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (Real.rpow_nonneg (Real.logb_nonneg hq (by exact_mod_cast hN)) _)

/-- Positivity of `critTau F σ b ξ N` for `σ < 1`, `0 < b`, `ξ < 1 / alphaQ F b`, and `2 ≤ N`. -/
theorem critTau_pos {F : Type*} [Finite F] [Nontrivial F] {σ b ξ : ℝ} (hσ : σ < 1)
    (hb : 0 < b) (hξ : ξ < 1 / alphaQ F b) {N : ℕ} (hN : 2 ≤ N) :
    0 < critTau F σ b ξ N := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have h1mx : 0 < 1 - ξ * alphaQ F b := by
    have hmul : ξ * alphaQ F b < 1 := by simpa [one_div] using (lt_div_iff₀ (alphaQ_pos hb)).mp hξ
    linarith
  have hlog : 0 < Real.logb (Nat.card F) N :=
    Real.logb_pos hq (by exact_mod_cast (by omega : 1 < N))
  rw [critTau_def]
  exact mul_pos (mul_pos (mul_pos (betaQSigma_pos hσ hb) (Real.rpow_pos_of_pos h1mx _))
    (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _)) (Real.rpow_pos_of_pos hlog _)

private lemma rpow_scale_alphaQ {F : Type*} [Finite F] [Nontrivial F] {σ b t : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) :
    b * ((t / alphaQ F b) / (Nat.card F : ℝ)) ^ (1 - σ) * polyZeta F (2 - σ) =
      betaQSigma F σ b * t ^ (1 - σ) := by
  have hq : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Nat.card_pos (α := F)
  have hα : 0 < alphaQ F b := alphaQ_pos hb
  have hβ : 0 < (Nat.card F : ℝ) * alphaQ F b := mul_pos hq hα
  rw [betaQSigma_def, betaQ_def, show (t / alphaQ F b) / (Nat.card F : ℝ) =
      t * ((Nat.card F : ℝ) * alphaQ F b)⁻¹ by field_simp [hq.ne', hα.ne'],
    Real.mul_rpow ht (inv_nonneg.mpr hβ.le), Real.inv_rpow hβ.le,
    ← Real.rpow_neg hβ.le, show -(1 - σ) = σ - 1 by ring]
  ring

/-! ### 2. Elementary Real-Analysis & Asymptotic Helpers -/

private noncomputable def bridgeErrConst (F : Type*) (σ : ℝ) : ℝ :=
  (1 + (Nat.card F : ℝ) ^ (-(2 * σ - 1))) / (1 - (Nat.card F : ℝ) ^ (-(σ - 1 / 2)))

private lemma bridgeErrConst_pos {F : Type*} [Finite F] [Nontrivial F] {σ : ℝ}
    (hσ0 : 1 / 2 < σ) : 0 < bridgeErrConst F σ := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hden : 0 < 1 - (Nat.card F : ℝ) ^ (-(σ - 1 / 2)) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith : -(σ - 1 / 2) < 0)]
  unfold bridgeErrConst; positivity

private lemma eventually_le_natCast (B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, B ≤ (N : ℝ) :=
  Filter.eventually_atTop.mpr ⟨Nat.ceil B, fun _ hN ↦ (Nat.le_ceil B).trans (by exact_mod_cast hN)⟩

private lemma eventually_log_ge (B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, B ≤ Real.log (N : ℝ) := by
  filter_upwards [eventually_le_natCast (Real.exp B)] with N hN
  rw [← Real.log_exp B]; exact Real.log_le_log (Real.exp_pos B) hN

private lemma eventually_logb_ge {q : ℝ} (hq : 1 < q) (B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, B ≤ Real.logb q (N : ℝ) := by
  filter_upwards [eventually_log_ge (B * Real.log q)] with N hN
  rw [← Real.log_div_log]; exact (le_div_iff₀ (Real.log_pos hq)).mpr hN

private lemma log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h1; linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.sqrt_eq_rpow, Real.log_rpow hx, ← Real.sqrt_eq_rpow] at h1; linarith

private lemma logb_natCard_le_self (F : Type*) [Finite F] [Nontrivial F] {N : ℕ} (hN : 1 ≤ N) :
    Real.logb (Nat.card F) N ≤ (N : ℝ) := by
  have hq : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 1 / 2 ≤ Real.log (Nat.card F) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hq]
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog_half : Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 2)
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.log_div hN0.ne' two_ne_zero] at h1; linarith
  rw [← Real.log_div_log, div_le_iff₀ (by linarith)]; nlinarith

private lemma one_add_rpow_ge {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 1 + (p / 2) * u ≤ (1 + u) ^ p := by
  have hconc := (Real.concaveOn_rpow hp0.le hp1.le).2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (show 0 ≤ 1 - u by linarith) hu0 (by ring)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  have h2p : 1 + p / 2 ≤ (2 : ℝ) ^ p := by
    have hexp := Real.add_one_le_exp (Real.log 2 * p)
    rw [← Real.rpow_def_of_pos (by norm_num) p] at hexp
    nlinarith [Real.log_two_gt_d9]
  calc 1 + (p / 2) * u = (1 - u) * 1 + u * (1 + p / 2) := by ring
    _ ≤ (1 - u) * 1 + u * (2 : ℝ) ^ p := by gcongr
    _ ≤ ((1 - u) * 1 + u * 2) ^ p := hconc
    _ = (1 + u) ^ p := by rw [show (1 - u) * 1 + u * 2 = 1 + u by ring]

private lemma one_add_quarter_le {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 + (p / 4) * u ≤ (1 + (p / 2) * u) * (1 - (p / 8) * u) := by
  have hpu : p * u ≤ 1 := (mul_le_mul_of_nonneg_right hp1 hu0).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hpu (mul_nonneg hp0 hu0)]

private lemma eventually_log_log_div_log_le {M c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      M * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
        c * (Real.log (N : ℝ)) ^ (-1 / 2 : ℝ) := by
  filter_upwards [eventually_log_ge (max 1 ((4 * |M| / c) ^ 4))] with N hN
  have hL1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hq4 : 4 * |M| / c ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hN)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hp
  have h4M : 4 * |M| * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ c * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hq2 := mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hq4)
      (Real.rpow_nonneg hL0.le (1 / 4 : ℝ))
    rwa [mul_assoc c, ← Real.rpow_add hL0, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at hq2
  have hM_le : M * Real.log (Real.log (N : ℝ)) ≤ c * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
    ((mul_le_mul_of_nonneg_right (le_abs_self M) (Real.log_nonneg hL1)).trans
      ((mul_le_mul_of_nonneg_left (log_le_four_mul_rpow_quarter hL0) (abs_nonneg M)).trans_eq
        (by ring))).trans h4M
  refine (div_le_div_of_nonneg_right hM_le hL0.le).trans_eq ?_
  rw [mul_div_assoc]
  congr 1; conv_lhs => rhs; rw [← Real.rpow_one (Real.log (N : ℝ))]
  rw [← Real.rpow_sub hL0]; congr 1; norm_num

private lemma eventually_poly_mul_exp_neg_le_inv {A K c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, A * (N : ℝ) ^ K * Real.exp (-c * N) ≤ (N : ℝ)⁻¹ := by
  let m : ℕ := Nat.ceil (K + 2)
  let M : ℝ := A * (m.factorial : ℝ) / c ^ m
  filter_upwards [eventually_le_natCast (max 2 (M + 1))] with N hN
  have hx1 : 1 ≤ (N : ℝ) := by linarith [(le_max_left (2 : ℝ) (M + 1)).trans hN]
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hMx : M + 1 ≤ (N : ℝ) := (le_max_right (2 : ℝ) (M + 1)).trans hN
  have hexp := Real.pow_div_factorial_le_exp (c * N) (mul_nonneg hc.le hx0.le) m
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hx_exp : (N : ℝ) ^ m * Real.exp (-c * N) ≤ (m.factorial : ℝ) / c ^ m := by
    rw [mul_pow, div_le_iff₀ hm_pos] at hexp
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos hc m)]; linarith
  have hK2 : (N : ℝ) ^ (K + 2) ≤ (N : ℝ) ^ m := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
  have hprod : A * (N : ℝ) ^ (K + 2) * Real.exp (-c * N) ≤ M := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hK2 (Real.exp_pos (-c * N)).le) hA
    rw [← mul_assoc A] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hx_exp hA)).trans_eq (by dsimp only [M]; ring)
  rw [Real.rpow_add hx0, Real.rpow_two, ← mul_assoc] at hprod
  have hle_x : (A * (N : ℝ) ^ K * Real.exp (-c * N)) * (N : ℝ) ^ 2 ≤ (N : ℝ) := by linarith
  exact ((le_div_iff₀ (sq_pos_of_pos hx0)).mpr hle_x).trans_eq
    (by rw [sq, div_mul_eq_div_div, div_self hx0.ne', one_div])

private lemma eventually_rpow_ge_mul_log_rpow {M ε k : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, M * (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ ε := by
  let k' : ℝ := max k 1
  have hk'0 : 0 < k' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let y : ℝ := ε / (2 * k')
  have hy0 : 0 < y := div_pos hε (mul_pos two_pos hk'0)
  let B : ℝ := M * (y⁻¹) ^ k'
  have hB0 : 0 < B := mul_pos hM (Real.rpow_pos_of_pos (inv_pos.mpr hy0) _)
  filter_upwards [eventually_le_natCast (max 3 (B ^ (2 / ε)))] with N hN
  have hx3 : 3 ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hx3)
  have hlog_le : Real.log (N : ℝ) ≤ y⁻¹ * (N : ℝ) ^ y := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 y)
    rw [Real.log_rpow hx0] at h0; exact (le_inv_mul_iff₀ hy0).mpr (by linarith)
  have hlog_k : (Real.log (N : ℝ)) ^ k ≤ (y⁻¹) ^ k' * (N : ℝ) ^ (ε / 2) :=
    (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)).trans
      ((Real.rpow_le_rpow (by linarith) hlog_le hk'0.le).trans_eq (by
        rw [Real.mul_rpow (inv_pos.mpr hy0).le (Real.rpow_nonneg hx0.le _),
          ← Real.rpow_mul hx0.le]
        congr 2; dsimp only [y]; field_simp [hk'0.ne']))
  have hB_le : B ≤ (N : ℝ) ^ (ε / 2) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) ((le_max_right _ _).trans hN)
      (by positivity : 0 ≤ ε / 2)
    rwa [← Real.rpow_mul hB0.le, show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
      Real.rpow_one] at hpow
  have h1 := (mul_le_mul_of_nonneg_left hlog_k hM.le).trans_eq
    (by dsimp only [B]; ring : M * ((y⁻¹) ^ k' * (N : ℝ) ^ (ε / 2)) = B * (N : ℝ) ^ (ε / 2))
  exact h1.trans ((mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hx0.le _)).trans_eq
    (by rw [← Real.rpow_add hx0, add_halves]))

private lemma eventually_const_le_rpow_div_logb {q A c ε k : ℝ} (hq : 1 < q)
    (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, A ≤ c * ((N : ℝ) ^ ε / (Real.logb q N) ^ k) := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  filter_upwards [eventually_log_ge 1,
    eventually_rpow_ge_mul_log_rpow (M := (A / c) * (Real.log q) ^ (-k)) (ε := ε) (k := k)
      (by positivity) hε] with N hL1 hrat
  have hlogb_pos : 0 < Real.logb q N := by rw [← Real.log_div_log]; positivity
  rw [show (A / c) * (Real.log q) ^ (-k) * (Real.log (N : ℝ)) ^ k = (A / c) * (Real.logb q N) ^ k
    by rw [← Real.log_div_log, Real.div_rpow (by linarith) hlq.le, Real.rpow_neg hlq.le]; ring]
    at hrat
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.rpow_pos_of_pos hlogb_pos _)).mpr hrat)
    hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at h1

private lemma eventually_log_poly_le_mul {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hK : 0 ≤ K)
    (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (A * (N : ℝ) ^ K + B) ≤ c * N := by
  let T : ℝ := (Real.log (A + B + 1) + 2 * K) / c
  filter_upwards [eventually_le_natCast (max 1 (T ^ 2))] with N hN
  have hx1 : 1 ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos_ab : 0 ≤ Real.log (A + B + 1) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (A * (N : ℝ) ^ K + B) ≤ Real.log (A + B + 1) + K * Real.log N := by
    have hxK : 1 ≤ (N : ℝ) ^ K := Real.one_le_rpow hx1 hK
    have hpos : 0 < A * (N : ℝ) ^ K + B := by positivity
    refine (Real.log_le_log hpos (show A * (N : ℝ) ^ K + B ≤ (A + B + 1) * (N : ℝ) ^ K by
      nlinarith)).trans_eq ?_
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hx0 K).ne', Real.log_rpow hx0]
  have hsqrt : T ≤ Real.sqrt (N : ℝ) :=
    (le_abs_self T).trans ((Real.sqrt_sq_eq_abs T).symm.trans_le
      (Real.sqrt_le_sqrt ((le_max_right _ _).trans hN)))
  have hcx : Real.log (A + B + 1) + 2 * K ≤ c * Real.sqrt (N : ℝ) := by
    rw [show Real.log (A + B + 1) + 2 * K = c * T by dsimp only [T]; field_simp [hc.ne']]
    exact mul_le_mul_of_nonneg_left hsqrt hc.le
  calc Real.log (A * (N : ℝ) ^ K + B)
      ≤ Real.log (A + B + 1) + K * Real.log N := hlog_le
    _ ≤ (Real.log (A + B + 1) + 2 * K) * Real.sqrt (N : ℝ) := by
        nlinarith [log_le_two_mul_sqrt hx0, Real.one_le_sqrt.mpr hx1]
    _ ≤ (c * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcx (Real.sqrt_nonneg _)
    _ = c * N := by rw [mul_assoc, Real.mul_self_sqrt hx0.le]

private lemma diag_div_invOneSubSq_eq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (m : ℕ) :
    ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ m / ((1 - b)⁻¹ ^ (2 * m)) =
      Real.exp (-(m : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2))) := by
  have h1mb : 0 < 1 - b := by linarith
  have hDiag : ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ m = Real.exp ((m : ℝ) * lambdaB b) := by
    rw [← exp_lambdaB hb0 hb1, ← Real.exp_nat_mul, mul_comm]
  have hW2 : (1 - b)⁻¹ ^ (2 * m) = Real.exp ((m : ℝ) * (-2 * Real.log (1 - b))) := by
    rw [show (1 - b)⁻¹ = Real.exp (-Real.log (1 - b)) by rw [Real.exp_neg, Real.exp_log h1mb],
      ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]; congr 1; ring
  rw [hDiag, hW2, ← Real.exp_sub, ← mul_sub,
    show lambdaB b - (-2 * Real.log (1 - b)) = -Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) by
      linarith [lambdaB_add_two_mul_log_one_sub hb0 hb1]]
  congr 1; ring

private lemma countLe_mul_log_alpha_le (F : Type*) [Field F] [Finite F]
    {b a c : ℝ} (hb0 : 0 < b) {N Y : ℕ}
    (hPi : (monicIrreducibleCountLe F Y : ℝ) ≤ a * polyZeta F 2 * N * c) :
    (monicIrreducibleCountLe F Y : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) ≤
      (1 / 2 : ℝ) * (a * alphaQ F b * c) * N * Real.log (Nat.card F) := by
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have hlog_pos_b : 0 < Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) :=
    Real.log_pos (by rw [one_lt_div (by positivity)]; nlinarith)
  have hlog_eq : Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) =
      alphaQ F b * Real.log (Nat.card F) / (2 * polyZeta F 2) := by
    rw [alphaQ_def]; field_simp [hlq.ne', hz2.ne']
  exact ((mul_le_mul_of_nonneg_right hPi hlog_pos_b.le).trans_eq
    (by rw [hlog_eq])).trans_eq (by field_simp [hz2.ne'])

/-! ### 3. Degree Cutoff Bounds (`Y`, `Y₀`) and Unified Ratio (`critS2_div_critS1_lower`) -/

private lemma q_rpow_ceil_Y0_le (F : Type*) [Finite F] [Nontrivial F] {σ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) {N : ℕ} (hN : 1 ≤ N) :
    let q : ℝ := (Nat.card F : ℝ)
    let Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
    q ^ ((Y0 : ℝ) * (1 - σ)) ≤ q ^ (1 - σ) * (N : ℝ) ^ (2 * (1 - σ) / (σ - 1 / 2)) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogb_nn : 0 ≤ Real.logb (Nat.card F) N := Real.logb_nonneg hq (by exact_mod_cast hN)
  set q : ℝ := (Nat.card F : ℝ)
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  have hexp : (Y0 : ℝ) * (1 - σ) ≤ (1 - σ) + (2 * (1 - σ) / (σ - 1 / 2)) * Real.logb q N :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le
      (by linarith : 0 ≤ 1 - σ)).trans_eq (by ring)
  calc q ^ ((Y0 : ℝ) * (1 - σ))
      ≤ q ^ ((1 - σ) + (2 * (1 - σ) / (σ - 1 / 2)) * Real.logb q N) :=
        Real.rpow_le_rpow_of_exponent_le hq.le hexp
    _ = q ^ (1 - σ) * (q ^ Real.logb q N) ^ (2 * (1 - σ) / (σ - 1 / 2)) := by
        rw [Real.rpow_add hq0, mul_comm (2 * (1 - σ) / (σ - 1 / 2)), Real.rpow_mul hq0.le]
    _ = q ^ (1 - σ) * (N : ℝ) ^ (2 * (1 - σ) / (σ - 1 / 2)) := by
        rw [Real.rpow_logb hq0 hq.ne' hN0]

private lemma critY_bounds (F : Type*) [Field F] [Finite F]
    {σ aMin aMax : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1)
    (haMin : 0 < aMin) (_ : aMin ≤ aMax) :
    ∃ C_Y > 0, ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := (Nat.card F : ℝ)
      let Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      3 ≤ N ∧ 1 < Real.log (N : ℝ) ∧ 1 < Real.log (Real.log (N : ℝ)) ∧ 1 ≤ Real.logb q N ∧
      Real.logb q N ≤ (Y : ℝ) ∧ 1 ≤ Y ∧
      (Y : ℝ) ≤ Real.logb q N + C_Y * Real.log (Real.log (N : ℝ)) ∧
      Y ≤ Y0 ∧ Y0 < N ∧
      (a / q) * N * Real.logb q N < q ^ Y ∧ q ^ Y ≤ a * N * Real.logb q N := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set q : ℝ := (Nat.card F : ℝ)
  let C_Y : ℝ := 1 / Real.log q + |Real.logb q aMax| + |Real.log (Real.log q)| / Real.log q + 1
  refine ⟨C_Y, by positivity, ?_⟩
  filter_upwards [eventually_le_natCast (max 3 q), eventually_log_ge (Real.exp 2),
    eventually_logb_ge hq (q / aMin),
    eventually_le_natCast ((max (2 * aMax / Real.log q)
      (4 / ((σ - 1 / 2) * Real.log q) + 2)) ^ 2)] with N hNq hLee hLqa hNsq
  intro a halo hahi
  have hN3 : 3 ≤ N := by exact_mod_cast (le_max_left 3 q).trans hNq
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1_gt1 : 1 < Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hL2_gt1 : 1 < Real.log (Real.log (N : ℝ)) := by
    have h2 : 2 ≤ Real.log (Real.log (N : ℝ)) := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hLee
    linarith
  have hlogb_ge1 : 1 ≤ Real.logb q N := (Real.le_logb_iff_rpow_le hq hN0).mpr
    (by rw [Real.rpow_one]; exact (le_max_right 3 q).trans hNq)
  have ha_pos : 0 < a := lt_of_lt_of_le haMin halo
  have harg_ge : Real.logb q N + 1 ≤ Real.logb q (a * N * Real.logb q N) := by
    have h1 : 1 ≤ Real.logb q (a * Real.logb q N) :=
      (Real.le_logb_iff_rpow_le hq (by positivity)).mpr
        (by rw [Real.rpow_one]; nlinarith [(div_le_iff₀' haMin).mp hLqa])
    rw [show a * (N : ℝ) * Real.logb q N = (N : ℝ) * (a * Real.logb q N) by ring,
      Real.logb_mul hN0.ne' (by positivity)]; linarith
  have hsqrt_ge : max (2 * aMax / Real.log q) (4 / ((σ - 1 / 2) * Real.log q) + 2) ≤
      Real.sqrt (N : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hNsq; rwa [Real.sqrt_sq (by positivity)] at h1
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  have hY_ge_logb : Real.logb q N ≤ (Y : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.logb q (a * N * Real.logb q N))]
  have hY1 : 1 ≤ Y := by exact_mod_cast hlogb_ge1.trans hY_ge_logb
  have hY_le_arg : (Y : ℝ) ≤ Real.logb q (a * N * Real.logb q N) := Nat.floor_le (by linarith)
  have hY_up : (Y : ℝ) ≤ Real.logb q N + C_Y * Real.log (Real.log (N : ℝ)) := by
    have hsplit : Real.logb q (a * N * Real.logb q N) =
        Real.logb q N + Real.logb q a + Real.logb q (Real.logb q N) := by
      rw [mul_assoc, Real.logb_mul ha_pos.ne' (by positivity),
        Real.logb_mul hN0.ne' (by positivity)]; ring
    have hlogb_a : Real.logb q a ≤ |Real.logb q aMax| :=
      (Real.logb_le_logb_of_le hq ha_pos hahi).trans (le_abs_self _)
    have hlogb_L : Real.logb q (Real.logb q N) ≤
        (1 / Real.log q) * Real.log (Real.log (N : ℝ)) + |Real.log (Real.log q)| / Real.log q := by
      rw [← Real.log_div_log, ← Real.log_div_log,
        Real.log_div (by linarith : Real.log (N : ℝ) ≠ 0) hlq.ne', sub_eq_add_neg, add_div]
      exact add_le_add (by rw [div_eq_mul_inv, one_div, mul_comm])
        (div_le_div_of_nonneg_right (neg_le_abs _) hlq.le)
    have hconst : |Real.logb q aMax| + |Real.log (Real.log q)| / Real.log q ≤
        (|Real.logb q aMax| + |Real.log (Real.log q)| / Real.log q) *
          Real.log (Real.log (N : ℝ)) := le_mul_of_one_le_right (by positivity) hL2_gt1.le
    have hCY_ge : (1 / Real.log q + |Real.logb q aMax| + |Real.log (Real.log q)| / Real.log q) *
        Real.log (Real.log (N : ℝ)) ≤ C_Y * Real.log (Real.log (N : ℝ)) := by
      gcongr; dsimp only [C_Y]; linarith
    linarith
  have haMax_le_N : aMax * Real.logb q N ≤ (N : ℝ) := by
    have h1 := (le_max_left _ _).trans hsqrt_ge
    have h2 : Real.log (N : ℝ) / 2 ≤ Real.sqrt (N : ℝ) := by linarith [log_le_two_mul_sqrt hN0]
    rw [show aMax * Real.logb q N = (2 * aMax / Real.log q) * (Real.log (N : ℝ) / 2) by
      rw [← Real.log_div_log]; ring]
    exact (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hN0.le)
  have hY_le_Y0 : Y ≤ Y0 := by
    have hmul_le : a * (N : ℝ) * Real.logb q N ≤ (N : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hahi (by linarith : 0 ≤ Real.logb q N), sq (N : ℝ)]
    have harg_le_2 : Real.logb q (a * N * Real.logb q N) ≤ 2 * Real.logb q N :=
      (Real.logb_le_logb_of_le hq (by positivity) hmul_le).trans_eq
        (by rw [Real.logb_pow]; norm_num)
    have h2_le : (2 : ℝ) ≤ 2 / (σ - 1 / 2) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    exact_mod_cast hY_le_arg.trans
      (harg_le_2.trans ((mul_le_mul_of_nonneg_right h2_le (by linarith)).trans (Nat.le_ceil _)))
  have hY0_lt_N : Y0 < N := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 / (σ - 1 / 2)) * Real.logb q N)
    have h1 := (le_max_right _ _).trans hsqrt_ge
    have h2 : (2 / (σ - 1 / 2)) * Real.logb q N ≤
        (4 / ((σ - 1 / 2) * Real.log q)) * Real.sqrt (N : ℝ) := by
      rw [← Real.log_div_log, div_mul_div_comm, mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hN0) (by positivity)).trans_eq (by ring)
    have hsq1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
    have hlt_real : (Y0 : ℝ) < (N : ℝ) := by
      calc (Y0 : ℝ) < (4 / ((σ - 1 / 2) * Real.log q) + 1) * Real.sqrt (N : ℝ) := by nlinarith
        _ < Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by nlinarith
        _ = (N : ℝ) := Real.mul_self_sqrt hN0.le
    exact_mod_cast hlt_real
  have hqY_up : q ^ Y ≤ a * N * Real.logb q N := by
    rw [← Real.rpow_natCast]; exact (Real.le_logb_iff_rpow_le hq (by positivity)).mp hY_le_arg
  have hqY_lo : (a / q) * N * Real.logb q N < q ^ Y := by
    have hlt := (Real.logb_lt_iff_lt_rpow hq (by positivity)).mp
      (Nat.lt_floor_add_one (Real.logb q (a * N * Real.logb q N)))
    rw [Real.rpow_add hq0, Real.rpow_one, Real.rpow_natCast] at hlt
    rw [show (a / q) * N * Real.logb q N = (a * N * Real.logb q N) / q by ring, div_lt_iff₀ hq0]
    linarith
  exact ⟨hN3, hL1_gt1, hL2_gt1, hlogb_ge1, hY_ge_logb, hY1, hY_up, hY_le_Y0, hY0_lt_N,
    hqY_lo, hqY_up⟩

private lemma monicIrreducibleCountLe_critY_bound (F : Type*) [Field F] [Finite F]
    {σ aMin aMax : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) :
    ∃ C_pi > 0, ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := (Nat.card F : ℝ)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      (monicIrreducibleCountLe F Y : ℝ) ≤
        a * polyZeta F 2 * N * (1 + C_pi / Real.log (N : ℝ)) := by
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  obtain ⟨C_as, _, hAs⟩ := monicIrreducibleCountLe_asymp (F := F)
  obtain ⟨_, _, hNy⟩ := critY_bounds F hσ0 hσ1 haMin haLe
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  refine ⟨C_as * Real.log (Nat.card F) / polyZeta F 2, by positivity, ?_⟩
  filter_upwards [hNy] with N hN a halo hahi
  obtain ⟨_, hL1, _, _, hY_ge_logb, hY1, _, _, _, _, hqY_up⟩ := hN a halo hahi
  have ha_pos : 0 < a := lt_of_lt_of_le haMin halo
  set q : ℝ := (Nat.card F : ℝ)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  have hasym := (abs_le.mp (hAs Y hY1)).2
  rw [← polyZeta_two (F := F)] at hasym
  have hlogb_pos : 0 < Real.logb q N := by rw [← Real.log_div_log]; exact div_pos (by linarith) hlq
  have hqY_div : q ^ Y / Y ≤ a * N := by
    have h1 := div_le_div₀ (by positivity) hqY_up hlogb_pos hY_ge_logb
    rwa [mul_div_cancel_right₀ _ hlogb_pos.ne'] at h1
  have hqY_div_sq : q ^ Y / (Y : ℝ) ^ 2 ≤ a * N / Real.logb q N := by
    rw [sq, div_mul_eq_div_div, div_eq_mul_inv]
    exact (mul_le_mul hqY_div (inv_anti₀ hlogb_pos hY_ge_logb) (by positivity)
      (mul_nonneg ha_pos.le (Nat.cast_nonneg N))).trans_eq (div_eq_mul_inv _ _).symm
  calc (monicIrreducibleCountLe F Y : ℝ)
      ≤ polyZeta F 2 * (q ^ Y / Y) + C_as * (q ^ Y / (Y : ℝ) ^ 2) := by linarith
    _ ≤ polyZeta F 2 * (a * N) + C_as * (a * N / Real.logb q N) := by gcongr
    _ = a * polyZeta F 2 * N * (1 + (C_as * Real.log q / polyZeta F 2) / Real.log (N : ℝ)) := by
        rw [div_eq_mul_inv, show (Real.logb q N)⁻¹ = Real.log q / Real.log (N : ℝ) by
          rw [← Real.log_div_log, inv_div]]
        field_simp [hz2.ne', hlq.ne', (by linarith : Real.log (N : ℝ) ≠ 0)]

private lemma sum_natDegree_critY_le (F : Type*) [Field F] [Finite F]
    {aMax : ℝ} {N Y : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (haMax : a ≤ aMax)
    (hN1 : 1 ≤ N) (hqY : (Nat.card F : ℝ) ^ Y ≤ a * N * Real.logb (Nat.card F) N) :
    ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ) ≤
      polyZeta F 2 * (aMax * (N : ℝ) ^ 2) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have h1 := sum_monicIrreduciblesLeFinset_natDegree_le (F := F) Y
  rw [← polyZeta_two (F := F)] at h1
  have hqY_N2 : (Nat.card F : ℝ) ^ Y ≤ aMax * (N : ℝ) ^ 2 :=
    hqY.trans ((mul_le_mul (mul_le_mul_of_nonneg_right haMax (Nat.cast_nonneg N))
      (logb_natCard_le_self F hN1) (Real.logb_nonneg hq (by exact_mod_cast hN1))
      (mul_nonneg (ha0.trans haMax) (Nat.cast_nonneg N))).trans_eq (by ring))
  exact h1.trans (mul_le_mul_of_nonneg_left hqY_N2 hz2.le)

private lemma diag_error_ratio_le (F : Type*) [Field F] [Finite F]
    {σ b aMin aMax A K : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) (haMax : aMax < 1 / alphaQ F b)
    (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := (Nat.card F : ℝ)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      let Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
      let W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
      0 < Diag ∧ 0 < W2 ∧
        A * (N : ℝ) ^ K * (q ^ ((N : ℝ) / 2) / N) * W2 /
          ((monicIrreducibleCount F N : ℝ) * Diag) ≤ (N : ℝ)⁻¹ := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hα : 0 < alphaQ F b := alphaQ_pos hb0
  let η : ℝ := 1 - aMax * alphaQ F b
  have hη : 0 < η := by
    have : aMax * alphaQ F b < 1 := by simpa [one_div] using (lt_div_iff₀ hα).mp haMax
    linarith
  have h1mη : 0 ≤ 1 - η := by dsimp only [η]; nlinarith [lt_of_lt_of_le haMin haLe]
  obtain ⟨C_pi, _, hPi⟩ := monicIrreducibleCountLe_critY_bound F hσ0 hσ1 haMin haLe
  filter_upwards [hPi, eventually_le_natCast 2, eventually_log_ge (2 * C_pi / η),
    eventually_poly_mul_exp_neg_le_inv (A := 2 * A) (K := K)
      (c := (η / 4) * Real.log (Nat.card F)) (by positivity) (by positivity)]
    with N hNpi hN2 hLN hXexp a halo hahi
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_nat : 0 < N := by exact_mod_cast hN0
  set q : ℝ := (Nat.card F : ℝ)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  set Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
  set W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
  have hDiag_pos : 0 < Diag := pow_pos (div_pos (by positivity) (sq_pos_of_pos (by nlinarith))) _
  have hW2_pos : 0 < W2 := pow_pos (inv_pos.mpr (by linarith)) _
  have hW2_div_Diag : W2 / Diag =
      Real.exp ((monicIrreducibleCountLe F Y : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2))) := by
    rw [← inv_div Diag W2, diag_div_invOneSubSq_eq hb0.le hb1, ← Real.exp_neg]; congr 1; ring
  have hexp_W2 : (monicIrreducibleCountLe F Y : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) ≤
      (1 / 2) * (1 - η / 2) * N * Real.log q := by
    have hCpi_div : C_pi / Real.log (N : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hLN)]; linarith [(div_le_iff₀ hη).mp hLN]
    have haα : a * alphaQ F b ≤ 1 - η := by
      linarith [mul_le_mul_of_nonneg_right hahi hα.le]
    have hη_mul : (a * alphaQ F b) * (1 + C_pi / Real.log (N : ℝ)) ≤ 1 - η / 2 :=
      (mul_le_mul haα (show 1 + C_pi / Real.log (N : ℝ) ≤ 1 + η / 2 by linarith)
        (by positivity) h1mη).trans (by nlinarith [sq_nonneg η])
    exact (countLe_mul_log_alpha_le F hb0 (hNpi a halo hahi)).trans (by gcongr)
  have hcount_lo : q ^ N / (2 * N) ≤ (monicIrreducibleCount F N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; dsimp only [q]
    exact_mod_cast (natCard_pow_le_two_mul_monicIrreducibleCount F hN_nat).trans_eq (by ring)
  have hdiv_count : (q ^ ((N : ℝ) / 2) / N) / (monicIrreducibleCount F N : ℝ) ≤
      2 * Real.exp (-(1 / 2 : ℝ) * N * Real.log q) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ q ^ ((N : ℝ) / 2) / N)
      (by positivity : 0 < q ^ N / (2 * N)) hcount_lo
    have h2 : (q ^ ((N : ℝ) / 2) / N) / (q ^ N / (2 * N)) =
        2 * (q ^ ((N : ℝ) / 2) * (q ^ N)⁻¹) := by
      field_simp [hN0.ne', (pow_pos hq0 N).ne']
    have h3 : 2 * (q ^ ((N : ℝ) / 2) * (q ^ N)⁻¹) =
        2 * Real.exp (-(1 / 2 : ℝ) * N * Real.log q) := by
      rw [Real.rpow_def_of_pos hq0, ← Real.rpow_natCast q N, Real.rpow_def_of_pos hq0,
        ← Real.exp_neg, ← Real.exp_add]
      congr 2; ring
    exact h1.trans_eq (h2.trans h3)
  have hW2_le := Real.exp_le_exp.mpr hexp_W2; rw [← hW2_div_Diag] at hW2_le
  have hfull : A * (N : ℝ) ^ K * (q ^ ((N : ℝ) / 2) / N) * W2 /
      ((monicIrreducibleCount F N : ℝ) * Diag) ≤
      (2 * A) * (N : ℝ) ^ K * Real.exp (-((η / 4) * Real.log q) * N) := by
    rw [show A * (N : ℝ) ^ K * (q ^ ((N : ℝ) / 2) / N) * W2 /
      ((monicIrreducibleCount F N : ℝ) * Diag) = (A * (N : ℝ) ^ K) *
        ((q ^ ((N : ℝ) / 2) / N) / (monicIrreducibleCount F N : ℝ)) * (W2 / Diag) by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_count (by positivity)) hW2_le (by positivity)
      (by positivity)).trans_eq ?_
    rw [show A * (N : ℝ) ^ K * (2 * Real.exp (-(1 / 2 : ℝ) * N * Real.log q)) *
        Real.exp ((1 / 2) * (1 - η / 2) * N * Real.log q) = (2 * A) * (N : ℝ) ^ K *
          (Real.exp (-(1 / 2 : ℝ) * N * Real.log q) *
            Real.exp ((1 / 2) * (1 - η / 2) * N * Real.log q)) by ring, ← Real.exp_add]
    congr 2; ring
  exact ⟨hDiag_pos, hW2_pos, hfull.trans hXexp⟩

private lemma critS1_bounds (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {σ b aMin aMax : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) (haMax : aMax < 1 / alphaQ F b) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := (Nat.card F : ℝ)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      let Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
      0 < critS1 F N Y b ∧
      (1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) * Diag ≤ critS1 F N Y b ∧
      critS1 F N Y b ≤ (monicIrreducibleCount F N : ℝ) * Diag * (1 + (N : ℝ)⁻¹) := by
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have haMax_pos : 0 < aMax := lt_of_lt_of_le haMin haLe
  let A1 : ℝ := 4 * (b / (1 - b)) * polyZeta F 2 * aMax
  obtain ⟨_, _, hNy⟩ := critY_bounds F hσ0 hσ1 haMin haLe
  filter_upwards [hNy, eventually_le_natCast 2,
    diag_error_ratio_le F hσ0 hσ1 hb0 hb1 haMin haLe haMax (A := A1) (K := 2) (by positivity)]
    with N hN hN2 hNd a halo hahi
  obtain ⟨_, _, _, _, _, _, _, hY_le_Y0, hY0_lt_N, _, hqY_up⟩ := hN a halo hahi
  obtain ⟨hDiag_pos, _, hratio⟩ := hNd a halo hahi
  set q : ℝ := (Nat.card F : ℝ)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  set Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
  set W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
  have hN_nat : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hs1 := critS1_sub_main_abs_le (F := F) h2 hb0.le hb1 (lt_of_le_of_lt hY_le_Y0 hY0_lt_N)
  have hdeg_le := sum_natDegree_critY_le F (lt_of_lt_of_le haMin halo).le hahi hN_nat hqY_up
  have herr_le : (4 * q ^ ((N : ℝ) / 2) / N) *
      ((b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) * W2 ≤
      A1 * (N : ℝ) ^ 2 * (q ^ ((N : ℝ) / 2) / N) * W2 := by
    have hbdiv : 0 ≤ b / (1 - b) := div_nonneg hb0.le (by linarith)
    have hW2_nn : 0 ≤ W2 := by dsimp only [W2]; positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdeg_le hbdiv) (by positivity)) hW2_nn).trans_eq
      (by dsimp only [A1]; ring)
  have hMD_pos : 0 < (monicIrreducibleCount F N : ℝ) * Diag :=
    mul_pos (by exact_mod_cast monicIrreducibleCount_pos F hN_nat) hDiag_pos
  have herr_rel := (div_le_iff₀ hMD_pos).mp hratio
  rw [Real.rpow_two] at herr_rel
  have herr_norm : A1 * (N : ℝ) ^ 2 * (q ^ ((N : ℝ) / 2) / N) * W2 ≤
      (monicIrreducibleCount F N : ℝ) * Diag * (N : ℝ)⁻¹ := herr_rel.trans_eq (mul_comm _ _)
  have herr_half : A1 * (N : ℝ) ^ 2 * (q ^ ((N : ℝ) / 2) / N) * W2 ≤
      (1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) * Diag :=
    herr_norm.trans ((mul_le_mul_of_nonneg_left
      (by rw [← one_div]; exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hN2 :
        (N : ℝ)⁻¹ ≤ 1 / 2) hMD_pos.le).trans_eq (by ring))
  have habs := abs_le.mp (hs1.trans herr_le)
  dsimp only [q, Y, Diag] at habs herr_norm herr_half ⊢
  exact ⟨critS1_pos hb0.le hb1 (monicIrreducibleCount_pos F hN_nat),
    by linarith [habs.1, herr_half], by rw [mul_add, mul_one]; linarith [habs.2, herr_norm]⟩

private lemma primeSum_critY_lower (F : Type*) [Field F] [Finite F]
    {σ aMin aMax : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) :
    ∃ C_p > 0, ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := (Nat.card F : ℝ)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      0 < 1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ∧
      polyZeta F (2 - σ) * (a / q) ^ (1 - σ) *
          (1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) *
          ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) ≤
        ∑ Q ∈ monicIrreduciblesLeFinset F Y, ((polyNorm Q : ℝ) ^ σ)⁻¹ := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hz : 0 < polyZeta F (2 - σ) := polyZeta_pos (F := F) (by linarith)
  obtain ⟨C_as, _, hAs⟩ := sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp (F := F) hσ1
  obtain ⟨C_Y, _, hNy⟩ := critY_bounds F hσ0 hσ1 haMin haLe
  let C_p : ℝ := C_Y * Real.log (Nat.card F) + C_as * Real.log (Nat.card F) / polyZeta F (2 - σ)
  refine ⟨C_p, by positivity, ?_⟩
  filter_upwards [hNy, eventually_log_log_div_log_le (M := C_p) (c := 1 / 2) (by norm_num)]
    with N hN hCp_small a halo hahi
  obtain ⟨_, hL1, hL2, _, hY_ge_logb, hY1, hY_up, _, _, hqY_lo, _⟩ := hN a halo hahi
  have ha_pos : 0 < a := lt_of_lt_of_le haMin halo
  set q : ℝ := (Nat.card F : ℝ)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  have hCp_half : C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 1 / 2 := by
    have h1 : (Real.log (N : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL1.le (by norm_num))
    exact hCp_small.trans (by nlinarith)
  refine ⟨by linarith, ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hlogb_pos : 0 < Real.logb q N := by rw [← Real.log_div_log]; exact div_pos (by linarith) hlq
  have hasym := (abs_le.mp (hAs Y hY1)).1
  have h1_C_as : polyZeta F (2 - σ) * (q ^ ((Y : ℝ) * (1 - σ)) / Y) *
      (1 - (C_as / polyZeta F (2 - σ)) / Y) ≤
      ∑ Q ∈ monicIrreduciblesLeFinset F Y, ((polyNorm Q : ℝ) ^ σ)⁻¹ := by
    linarith [show polyZeta F (2 - σ) * (q ^ ((Y : ℝ) * (1 - σ)) / Y) *
        (1 - (C_as / polyZeta F (2 - σ)) / Y) = polyZeta F (2 - σ) * (q ^ ((Y : ℝ) * (1 - σ)) / Y) -
          C_as * (q ^ ((Y : ℝ) * (1 - σ)) / (Y : ℝ) ^ 2) by field_simp [hz.ne', hY_pos.ne']]
  have hqY_rpow : (a / q) ^ (1 - σ) * (N : ℝ) ^ (1 - σ) * (Real.logb q N) ^ (1 - σ) ≤
      q ^ ((Y : ℝ) * (1 - σ)) := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (by rw [Real.rpow_natCast]; exact hqY_lo.le : (a / q) * N * Real.logb q N ≤ q ^ (Y : ℝ))
      (by linarith : 0 ≤ 1 - σ)
    rwa [Real.mul_rpow (by positivity) hlogb_pos.le,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg N), ← Real.rpow_mul hq0.le] at hpow
  let u1 : ℝ := C_Y * Real.log q * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
  let u2 : ℝ := (C_as * Real.log q / polyZeta F (2 - σ)) *
    Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
  have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; positivity
  have hu2_nn : 0 ≤ u2 := by dsimp only [u2]; positivity
  have h1mu1_nn : 0 ≤ 1 - u1 := by
    have : C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) = u1 + u2 := by
      dsimp only [C_p, u1, u2]; ring
    linarith
  have hY_inv : (Real.logb q N)⁻¹ * (1 - u1) ≤ (Y : ℝ)⁻¹ := by
    have hratio : (Y : ℝ) / Real.logb q N ≤ 1 + u1 := by
      rw [div_le_iff₀ hlogb_pos, add_mul, one_mul]
      linarith [show u1 * Real.logb q N = C_Y * Real.log (Real.log (N : ℝ)) by
        dsimp only [u1]; rw [← Real.log_div_log]
        field_simp [hlq.ne', (by linarith : Real.log (N : ℝ) ≠ 0)]]
    have hinv : 1 - u1 ≤ (1 + u1)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg u1]
    exact ((mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hlogb_pos.le)).trans
      (mul_le_mul_of_nonneg_left ((inv_anti₀ (div_pos hY_pos hlogb_pos) hratio).trans_eq
        (inv_div (Y : ℝ) (Real.logb q N))) (inv_nonneg.mpr hlogb_pos.le))).trans_eq
      (by field_simp [hlogb_pos.ne'])
  have hqY_div_Y : (a / q) ^ (1 - σ) * ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) * (1 - u1) ≤
      q ^ ((Y : ℝ) * (1 - σ)) / Y := by
    have hlog_pow : ((Real.logb q N) ^ σ)⁻¹ = (Real.logb q N) ^ (1 - σ) * (Real.logb q N)⁻¹ := by
      rw [← Real.rpow_neg hlogb_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hlogb_pos]
      congr 1; ring
    rw [show (a / q) ^ (1 - σ) * ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) * (1 - u1) =
      ((a / q) ^ (1 - σ) * (N : ℝ) ^ (1 - σ) * (Real.logb q N) ^ (1 - σ)) *
        ((Real.logb q N)⁻¹ * (1 - u1)) by rw [div_eq_mul_inv ((N : ℝ) ^ (1 - σ)), hlog_pow]; ring]
    exact (mul_le_mul hqY_rpow hY_inv (mul_nonneg (inv_nonneg.mpr hlogb_pos.le) h1mu1_nn)
      (Real.rpow_nonneg hq0.le _)).trans_eq (div_eq_mul_inv _ _).symm
  have herr_Y : (C_as / polyZeta F (2 - σ)) / Y ≤ u2 := by
    have h1 : (Y : ℝ)⁻¹ ≤ Real.log q / Real.log (N : ℝ) := by
      have := inv_anti₀ hlogb_pos hY_ge_logb; rwa [← Real.log_div_log, inv_div] at this
    exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq' (div_eq_mul_inv _ _)).trans
      ((le_mul_of_one_le_right (by positivity) hL2.le).trans_eq (by dsimp only [u2]; ring))
  have hprod_rel : 1 - (u1 + u2) ≤ (1 - u1) * (1 - (C_as / polyZeta F (2 - σ)) / Y) :=
    (by nlinarith [mul_nonneg hu1_nn hu2_nn] : 1 - (u1 + u2) ≤ (1 - u1) * (1 - u2)).trans
      (mul_le_mul_of_nonneg_left (by linarith) h1mu1_nn)
  have h1mCas_nn : 0 ≤ 1 - (C_as / polyZeta F (2 - σ)) / Y := by
    have : C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) = u1 + u2 := by
      dsimp only [C_p, u1, u2]; ring
    linarith
  rw [show C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) = u1 + u2 by
    dsimp only [C_p, u1, u2]; ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_rel (by positivity))
    (by positivity)).trans ?_
  rw [show polyZeta F (2 - σ) * (a / q) ^ (1 - σ) *
      ((1 - u1) * (1 - (C_as / polyZeta F (2 - σ)) / Y)) *
      ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) = polyZeta F (2 - σ) * ((a / q) ^ (1 - σ) *
        ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) * (1 - u1)) *
        (1 - (C_as / polyZeta F (2 - σ)) / Y) by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqY_div_Y hz.le)
    h1mCas_nn).trans h1_C_as

private lemma sum_inv_polyNorm_rpow_le_deg (F : Type*) [Field F] [Finite F]
    {σ : ℝ} (hσ1 : σ < 1) (Y0 : ℕ) :
    ∑ Q ∈ monicIrreduciblesLeFinset F Y0, ((polyNorm Q : ℝ) ^ σ)⁻¹ ≤
      polyZeta F (2 - σ) * (Nat.card F : ℝ) ^ ((Y0 : ℝ) * (1 - σ)) :=
  (Finset.sum_le_sum fun Q hQ ↦ by
    have hdeg1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) := by
      exact_mod_cast ((mem_monicIrreduciblesLeFinset Y0).mp hQ).2.1.natDegree_pos
    rw [← one_div]
    exact div_le_div_of_nonneg_right hdeg1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (sum_monicIrreduciblesLeFinset_natDegree_div_polyNorm_rpow_le hσ1 Y0)

private lemma critS2_err_ratio_le (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {σ b aMin aMax : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) (haMax : aMax < 1 / alphaQ F b) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := (Nat.card F : ℝ)
      let Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      let W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
      let E : ℝ := (2 * q ^ ((N : ℝ) / 2) / N) * W2 *
        ((2 * (b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
            (∑ Q ∈ monicIrreduciblesLeFinset F Y0, ((polyNorm Q : ℝ) ^ σ)⁻¹) +
          ∑ Q ∈ monicIrreduciblesLeFinset F Y0, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ)
      E / critS1 F N Y b ≤
        b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) *
          ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) * (N : ℝ)⁻¹ := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have hz : 0 < polyZeta F (2 - σ) := polyZeta_pos (F := F) (by linarith)
  have haMax_pos : 0 < aMax := lt_of_lt_of_le haMin haLe
  let K0 : ℝ := 2 * (1 - σ) / (σ - 1 / 2)
  let scMin : ℝ := b * (aMin / (Nat.card F : ℝ)) ^ (1 - σ) * polyZeta F (2 - σ)
  have hscMin : 0 < scMin := by positivity
  let A_err : ℝ := 4 * (4 * (b / (1 - b)) * polyZeta F 2 * aMax + 1) *
    polyZeta F (2 - σ) * (Nat.card F : ℝ) ^ (1 - σ) * scMin⁻¹
  obtain ⟨_, _, hNy⟩ := critY_bounds F hσ0 hσ1 haMin haLe
  filter_upwards [hNy, critS1_bounds F h2 hσ0 hσ1 hb0 hb1 haMin haLe haMax,
    diag_error_ratio_le F hσ0 hσ1 hb0 hb1 haMin haLe haMax (A := A_err) (K := K0 + 3)
      (by positivity)] with N hY hS1 hD a halo hahi
  obtain ⟨hN3, _, _, hlogb_ge1, _, _, _, _, _, _, hqY_up⟩ := hY a halo hahi
  obtain ⟨_, hs1_lo, _⟩ := hS1 a halo hahi
  obtain ⟨hDiag_pos, hW2_pos, hratio⟩ := hD a halo hahi
  set q : ℝ := (Nat.card F : ℝ)
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  set Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
  set W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
  have hN_nat : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_nat
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le haMin halo
  have hdeg_Y := sum_natDegree_critY_le F ha_pos.le hahi hN_nat hqY_up
  have hY0_bd : polyZeta F (2 - σ) * q ^ ((Y0 : ℝ) * (1 - σ)) ≤
      polyZeta F (2 - σ) * q ^ (1 - σ) * (N : ℝ) ^ K0 :=
    (mul_le_mul_of_nonneg_left (q_rpow_ceil_Y0_le F hσ0 hσ1 hN_nat) hz.le).trans_eq
      (by dsimp only [K0]; ring)
  have hS1_nn : 0 ≤ ∑ Q ∈ monicIrreduciblesLeFinset F Y0, ((polyNorm Q : ℝ) ^ σ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have herr_inner : (2 * (b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
        (∑ Q ∈ monicIrreduciblesLeFinset F Y0, ((polyNorm Q : ℝ) ^ σ)⁻¹) +
      ∑ Q ∈ monicIrreduciblesLeFinset F Y0, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ ≤
      (4 * (b / (1 - b)) * polyZeta F 2 * aMax + 1) * polyZeta F (2 - σ) *
        q ^ (1 - σ) * (N : ℝ) ^ (K0 + 2) := by
    have hterm1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hdeg_Y (by positivity : 0 ≤ 2 * (b / (1 - b))))
      ((sum_inv_polyNorm_rpow_le_deg F hσ1 Y0).trans hY0_bd) hS1_nn (by positivity)
    have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hterm2 := ((sum_monicIrreduciblesLeFinset_natDegree_div_polyNorm_rpow_le hσ1 Y0).trans
      hY0_bd).trans (le_mul_of_one_le_right (by positivity) hN2_ge1)
    rw [Real.rpow_add hN0, Real.rpow_two]
    nlinarith [show 0 ≤ polyZeta F (2 - σ) * q ^ (1 - σ) * ((N : ℝ) ^ K0 * (N : ℝ) ^ 2) by
      positivity, show 0 ≤ b / (1 - b) * polyZeta F 2 * aMax by positivity]
  let rat : ℝ := (N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ
  have hlogb_pos : 0 < Real.logb q N := by linarith
  have hrat_pos : 0 < rat := by dsimp only [rat]; positivity
  have h1_le_N_rat : 1 ≤ (N : ℝ) * rat := by
    have hlog_pow : (Real.logb q N) ^ σ ≤ (N : ℝ) :=
      (Real.rpow_le_rpow hlogb_pos.le (logb_natCard_le_self F hN_nat) (by linarith)).trans
        ((Real.rpow_le_rpow_of_exponent_le hN1 hσ1.le).trans_eq (Real.rpow_one _))
    have hinv : rat⁻¹ ≤ (N : ℝ) := by
      rw [inv_div]
      exact (div_le_div₀ (by positivity) hlog_pow zero_lt_one
        (Real.one_le_rpow hN1 (by linarith))).trans_eq (div_one _)
    exact (mul_le_mul_of_nonneg_right hinv hrat_pos.le).trans_eq' (inv_mul_cancel₀ hrat_pos.ne')
  have hM_cancel : A_err * scMin =
      4 * (4 * (b / (1 - b)) * polyZeta F 2 * aMax + 1) * polyZeta F (2 - σ) * q ^ (1 - σ) := by
    dsimp only [A_err, scMin, q]; rw [mul_assoc, inv_mul_cancel₀ hscMin.ne', mul_one]
  have ha_sc : scMin ≤ b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) := by
    dsimp only [scMin, q]
    have := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right halo hq0.le)
      (by linarith : 0 ≤ 1 - σ)
    gcongr
  have hMD_pos : 0 < (monicIrreducibleCount F N : ℝ) * Diag :=
    mul_pos (by exact_mod_cast monicIrreducibleCount_pos F hN_nat) hDiag_pos
  have hhr : A_err * (N : ℝ) ^ (K0 + 3) * (q ^ ((N : ℝ) / 2) / N) * W2 ≤
      (N : ℝ)⁻¹ * ((monicIrreducibleCount F N : ℝ) * Diag) := (div_le_iff₀ hMD_pos).mp hratio
  have hcoef_pos : 0 < b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) := by positivity
  let S_inn : ℝ := (2 * (b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
      (∑ Q ∈ monicIrreduciblesLeFinset F Y0, ((polyNorm Q : ℝ) ^ σ)⁻¹) +
    ∑ Q ∈ monicIrreduciblesLeFinset F Y0, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ
  have h2err : 2 * ((2 * q ^ ((N : ℝ) / 2) / N) * W2 * S_inn) ≤
      (A_err * (N : ℝ) ^ (K0 + 3) * (q ^ ((N : ℝ) / 2) / N) * W2) *
        (b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ)) * rat := by
    refine ((mul_le_mul_of_nonneg_left herr_inner (by positivity :
        0 ≤ 4 * (q ^ ((N : ℝ) / 2) / N) * W2)).trans_eq' (by ring)).trans ?_
    rw [show 4 * (q ^ ((N : ℝ) / 2) / N) * W2 * ((4 * (b / (1 - b)) * polyZeta F 2 * aMax + 1) *
        polyZeta F (2 - σ) * q ^ (1 - σ) * (N : ℝ) ^ (K0 + 2)) =
      (N : ℝ) ^ (K0 + 2) * (q ^ ((N : ℝ) / 2) / N) * W2 * (A_err * scMin) * 1 by
      rw [hM_cancel]; ring]
    refine (by gcongr : _ ≤ (N : ℝ) ^ (K0 + 2) * (q ^ ((N : ℝ) / 2) / N) * W2 *
      (A_err * (b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ))) * ((N : ℝ) * rat)).trans_eq ?_
    rw [show K0 + 3 = (K0 + 2) + 1 by ring, Real.rpow_add hN0 (K0 + 2) 1, Real.rpow_one]; ring
  have herr_nn : 0 ≤ (2 * q ^ ((N : ℝ) / 2) / N) * W2 * S_inn := by
    have hdeg_nn : 0 ≤ ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hbdiv : 0 ≤ b / (1 - b) := div_nonneg hb0.le (by linarith)
    have hS2_nn :
        0 ≤ ∑ Q ∈ monicIrreduciblesLeFinset F Y0, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ :=
      Finset.sum_nonneg fun _ _ ↦
        div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hS_inn_nn : 0 ≤ S_inn := by dsimp only [S_inn]; positivity
    positivity
  have hhalf_pos : 0 < (1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) * Diag := by
    have hc : (0 : ℝ) < (monicIrreducibleCount F N : ℝ) := by
      exact_mod_cast monicIrreducibleCount_pos F hN_nat
    positivity
  refine ((mul_le_mul_of_nonneg_left (inv_anti₀ hhalf_pos hs1_lo) herr_nn).trans_eq'
    (div_eq_mul_inv _ _)).trans ?_
  rw [show (2 * q ^ ((N : ℝ) / 2) / N) * W2 * S_inn *
      ((1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) * Diag)⁻¹ =
    (2 * ((2 * q ^ ((N : ℝ) / 2) / N) * W2 * S_inn)) / ((monicIrreducibleCount F N : ℝ) * Diag) by
    ring]
  exact (div_le_iff₀ hMD_pos).mpr (h2err.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hhr hcoef_pos.le) hrat_pos.le).trans_eq (by ring)))

private lemma frac_sub_inv_le {x y C_p C : ℝ} (hy0 : 0 ≤ y)
    (hxy : y ≤ x) (hC : C_p + 2 ≤ C) (hCpx : 0 ≤ C_p * x) :
    1 - C * x ≤ (1 - C_p * x) / (1 + y) - y := by
  have h1 : 1 - C_p * x - y ≤ (1 - C_p * x) / (1 + y) :=
    (le_div_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hCpx hy0])
  nlinarith

private lemma critS2_div_critS1_lower (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {σ b aMin aMax : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) (haMax : aMax < 1 / alphaQ F b) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℝ, aMin ≤ a → a ≤ aMax →
      let q : ℝ := Nat.card F
      let Y₀ : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      Y ≤ Y₀ ∧ Y₀ < N ∧
      (monicIrreducibleCountLe F Y : ℝ) ≤ a * polyZeta F 2 * N * (1 + C / Real.log N) ∧
      (1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) *
          ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y ≤
        critS1 F N Y b ∧
      b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) *
          (1 - C * Real.log (Real.log N) / Real.log N) *
          ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) ≤
        critS2 F N σ Y₀ Y b / critS1 F N Y b := by
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have hz : 0 < polyZeta F (2 - σ) := polyZeta_pos (F := F) (by linarith)
  obtain ⟨_, _, hNy⟩ := critY_bounds F hσ0 hσ1 haMin haLe
  obtain ⟨C_pi, hCpi, hNpi⟩ := monicIrreducibleCountLe_critY_bound F hσ0 hσ1 haMin haLe
  obtain ⟨C_p, hCp_gt, hNp⟩ := primeSum_critY_lower F hσ0 hσ1 haMin haLe
  let C : ℝ := max C_pi (C_p + 2)
  refine ⟨C, lt_of_lt_of_le hCpi (le_max_left _ _), Filter.eventually_atTop.mp ?_⟩
  filter_upwards [hNy, hNpi, critS1_bounds F h2 hσ0 hσ1 hb0 hb1 haMin haLe haMax, hNp,
    critS2_err_ratio_le F h2 hσ0 hσ1 hb0 hb1 haMin haLe haMax]
    with N hY hPi hS1 hP hErr a halo hahi
  obtain ⟨_, _, hL2, _, _, _, _, hY_le_Y0, hY0_lt_N, _, _⟩ := hY a halo hahi
  obtain ⟨hs1_pos, hs1_lo, hs1_up⟩ := hS1 a halo hahi
  obtain ⟨hCp_pos, hprime⟩ := hP a halo hahi
  have herr_div_s1 := hErr a halo hahi
  set q : ℝ := (Nat.card F : ℝ)
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  set Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha_pos : 0 < a := lt_of_lt_of_le haMin halo
  have hPi' : (monicIrreducibleCountLe F Y : ℝ) ≤
      a * polyZeta F 2 * N * (1 + C / Real.log (N : ℝ)) :=
    (hPi a halo hahi).trans (mul_le_mul_of_nonneg_left
      (by linarith [div_le_div_of_nonneg_right (le_max_left C_pi (C_p + 2)) (by linarith :
        0 ≤ Real.log (N : ℝ))]) (mul_nonneg (mul_nonneg ha_pos.le hz2.le) hN0.le))
  have hs2 := critS2_ge_main_sub_err (F := F) h2 (σ := σ) hb0.le hb1 hY_le_Y0 hY0_lt_N
  let rat : ℝ := (N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ
  have hrat_nn : 0 ≤ rat := by dsimp only [rat]; positivity
  have hcount_pos : (0 : ℝ) < (monicIrreducibleCount F N : ℝ) := by
    exact_mod_cast monicIrreducibleCount_pos F (by omega : 0 < N)
  have hDiag_pos : 0 < Diag := pow_pos (div_pos (by positivity) (sq_pos_of_pos (by nlinarith))) _
  have hmain_div : b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) *
        (1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) / (1 + (N : ℝ)⁻¹) * rat ≤
      (monicIrreducibleCount F N : ℝ) *
        (b * ∑ Q ∈ monicIrreduciblesLeFinset F Y, ((polyNorm Q : ℝ) ^ σ)⁻¹) * Diag /
        critS1 F N Y b := by
    have hCp_nn : 0 ≤ 1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := hCp_pos.le
    have hnum_nn : 0 ≤ (monicIrreducibleCount F N : ℝ) *
        (b * (polyZeta F (2 - σ) * (a / q) ^ (1 - σ) *
          (1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) * rat)) * Diag :=
      mul_nonneg (mul_nonneg hcount_pos.le (mul_nonneg hb0.le (mul_nonneg (mul_nonneg
        (mul_nonneg hz.le (Real.rpow_nonneg (by positivity) _)) hCp_nn) hrat_nn))) hDiag_pos.le
    refine ((div_le_div_of_nonneg_left hnum_nn hs1_pos hs1_up).trans_eq' ?_).trans
      (div_le_div_of_nonneg_right (by gcongr) hs1_pos.le)
    field_simp [hcount_pos.ne', hDiag_pos.ne']
  have hNinv_le : (N : ℝ)⁻¹ ≤ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) :=
    (inv_anti₀ (by linarith : 0 < Real.log (N : ℝ))
      ((Real.log_le_sub_one_of_pos hN0).trans (by linarith))).trans
      ((one_div _).symm.le.trans (div_le_div_of_nonneg_right hL2.le (by linarith)))
  have hfrac : 1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
      (1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) / (1 + (N : ℝ)⁻¹) -
        (N : ℝ)⁻¹ := by
    have hf := frac_sub_inv_le (C := C) (C_p := C_p) (inv_nonneg.mpr hN0.le) hNinv_le
      (le_max_right _ _) (mul_nonneg hCp_gt.le (div_nonneg (by linarith) (by linarith)))
    rwa [← mul_div_assoc C, ← mul_div_assoc C_p] at hf
  have hdiv_sub := (div_le_div_of_nonneg_right hs2 hs1_pos.le).trans_eq' (sub_div _ _ _)
  have hcomb : b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) *
        (1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) * rat ≤
      critS2 F N σ Y0 Y b / critS1 F N Y b := by
    set B0 : ℝ := b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ)
    have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
    calc B0 * (1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) * rat
        ≤ B0 * ((1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) /
            (1 + (N : ℝ)⁻¹) - (N : ℝ)⁻¹) * rat :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hB0_nn) hrat_nn
      _ = (B0 * (1 - C_p * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) /
            (1 + (N : ℝ)⁻¹) * rat) - (B0 * rat * (N : ℝ)⁻¹) := by ring
      _ ≤ ((monicIrreducibleCount F N : ℝ) *
            (b * ∑ Q ∈ monicIrreduciblesLeFinset F Y, ((polyNorm Q : ℝ) ^ σ)⁻¹) * Diag /
            critS1 F N Y b) -
          (2 * q ^ ((N : ℝ) / 2) / N *
            ((1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)) *
            ((2 * (b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
                (∑ Q ∈ monicIrreduciblesLeFinset F Y0, ((polyNorm Q : ℝ) ^ σ)⁻¹) +
              ∑ Q ∈ monicIrreduciblesLeFinset F Y0, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ)) /
            critS1 F N Y b := sub_le_sub hmain_div herr_div_s1
      _ ≤ critS2 F N σ Y0 Y b / critS1 F N Y b := hdiv_sub
  exact ⟨hY_le_Y0, hY0_lt_N, hPi', hs1_lo, hcomb⟩

/-! ### 4. Uniform Weil RH Logarithm Bridge (Eq. (6.2)) -/

/-- **Uniform Weil RH Logarithm Bridge (Eq. (6.2))**: for `(2 : F) ≠ 0`, `σ > 1 / 2`, and
`N ≥ 1`, with `Y₀ = ⌈(2 / (σ - 1 / 2)) log_q N⌉`, every `P ∈ P_N` satisfies
`|ln L(σ, χ_P) - S_P(σ, Y₀)| ≤ (1 + q ^ (-(2σ - 1))) / (1 - q ^ (-(σ - 1/2)))`. -/
theorem abs_log_quadLFunctionReal_sub_primeLogApprox_le (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {σ : ℝ} (hσ : 1 / 2 < σ) {N : ℕ} (hN : 1 ≤ N)
    {P : F[X]} (hP : P ∈ monicIrreduciblesFinset F N) :
    let q : ℝ := Nat.card F
    let Y₀ : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
    |Real.log (quadLFunctionReal P σ) - primeLogApprox F σ Y₀ P| ≤
      (1 + q ^ (-(2 * σ - 1))) / (1 - q ^ (-(σ - 1 / 2))) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hPm, hPi, hdeg⟩ := mem_monicIrreduciblesFinset.mp hP
  set q : ℝ := (Nat.card F : ℝ)
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  have hbase := abs_log_quadLFunctionReal_sub_primeSum_le h2 hPm hPi hσ Y0
  rw [← primeLogApprox_def F σ Y0 P, hdeg] at hbase
  have hexp : 2 * Real.logb q N ≤ ((Y0 : ℝ) + 1) * (σ - 1 / 2) := by
    have h1 : 2 * Real.logb q N / (σ - 1 / 2) ≤ (Y0 : ℝ) := by
      dsimp only [Y0]
      simpa [div_mul_eq_mul_div] using Nat.le_ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
    linarith [(div_le_iff₀ (by linarith : 0 < σ - 1 / 2)).mp h1]
  have hq_tail : q ^ (-((Y0 : ℝ) + 1) * (σ - 1 / 2)) ≤ (N : ℝ) ^ (-2 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hq.le
      (show -((Y0 : ℝ) + 1) * (σ - 1 / 2) ≤ -2 * Real.logb q N by linarith)).trans_eq
      (by rw [mul_comm (-2 : ℝ), Real.rpow_mul hq0.le, Real.rpow_logb hq0 hq.ne' hN0])
  have hN_tail : (N : ℝ) * q ^ (-((Y0 : ℝ) + 1) * (σ - 1 / 2)) ≤ 1 := by
    have h2' : (N : ℝ) * (N : ℝ) ^ (-2 : ℝ) = (N : ℝ)⁻¹ := by
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN0, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_left hq_tail hN0.le).trans (h2'.symm ▸ inv_le_one_of_one_le₀ hN1)
  have hden : 0 < 1 - q ^ (-(σ - 1 / 2)) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith : -(σ - 1 / 2) < 0)]
  exact hbase.trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hden.le)

private lemma abs_log_quadLFunctionReal_le (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) {N : ℕ} (hN : 1 ≤ N)
    {P : F[X]} (hP : P ∈ monicIrreduciblesFinset F N) :
    let q : ℝ := (Nat.card F : ℝ)
    |Real.log (quadLFunctionReal P σ)| ≤
      polyZeta F (2 - σ) * q ^ (1 - σ) * (N : ℝ) ^ (2 * (1 - σ) / (σ - 1 / 2)) +
        bridgeErrConst F σ := by
  set q : ℝ := (Nat.card F : ℝ)
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  have hbridge : |Real.log (quadLFunctionReal P σ) - primeLogApprox F σ Y0 P| ≤
      bridgeErrConst F σ := abs_log_quadLFunctionReal_sub_primeLogApprox_le F h2 hσ0 hN hP
  have happrox : |primeLogApprox F σ Y0 P| ≤ polyZeta F (2 - σ) * q ^ ((Y0 : ℝ) * (1 - σ)) := by
    rw [primeLogApprox_def]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ ↦ ?_)).trans
      (sum_inv_polyNorm_rpow_le_deg F hσ1 Y0)
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (by exact_mod_cast quadChar_abs_le_one P Q)
  have hY0 := mul_le_mul_of_nonneg_left (q_rpow_ceil_Y0_le F hσ0 hσ1 hN)
    (polyZeta_pos (F := F) (by linarith) : 0 < polyZeta F (2 - σ)).le
  linarith [show |Real.log (quadLFunctionReal P σ)| ≤
    |primeLogApprox F σ Y0 P| + |Real.log (quadLFunctionReal P σ) - primeLogApprox F σ Y0 P| by
    simpa [add_sub_cancel] using abs_add_le (primeLogApprox F σ Y0 P)
      (Real.log (quadLFunctionReal P σ) - primeLogApprox F σ Y0 P)]

private lemma logb_polyNorm_eq_natDegree (F : Type*) [Field F] [Finite F]
    {N : ℕ} {P : F[X]} (hP : P ∈ monicIrreduciblesFinset F N) :
    Real.logb (Nat.card F) (polyNorm P) = (N : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  obtain ⟨hPm, _, hdeg⟩ := mem_monicIrreduciblesFinset.mp hP
  rw [hPm.polyNorm, hdeg, Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow (by linarith) hq.ne']

/-! ### 5. Theorem 1.3 (`\label{thm inside critical strip}`) -/

/-- **Theorem 1.2 Part 1 (`arXiv:2609.18452v3`, `New_version.tex`; numbered Theorem 1.3 in v2)**:
for every finite field `F` with `(2 : F) ≠ 0`, `1 / 2 < σ < 1`, `0 < b < 1`, and `δ > 0`,
for all sufficiently large `N` there exists `P ∈ P_N` satisfying
`ln L(σ, χ_P) ≥ (β_q(σ, b) - δ) (log_q |P|)^{1 - σ} / (log_q log_q |P|)^σ`. -/
theorem theorem_1_3_part1 (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {σ b δ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ P ∈ monicIrreduciblesFinset F N,
        (betaQSigma F σ b - δ) *
          ((Real.logb (Nat.card F) (polyNorm P)) ^ (1 - σ) /
            (Real.logb (Nat.card F) (Real.logb (Nat.card F) (polyNorm P))) ^ σ) ≤
          Real.log (quadLFunctionReal P σ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  let β : ℝ := betaQSigma F σ b
  have hβ : 0 < β := betaQSigma_pos hσ1 hb0
  let δ' : ℝ := min δ (β / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hβ)
  let ε : ℝ := min (1 / 2) (δ' / (4 * β))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have h1mε_pos : 0 < 1 - ε := by linarith [min_le_left (1 / 2 : ℝ) (δ' / (4 * β))]
  let a : ℝ := (1 - ε) / alphaQ F b
  have ha0 : 0 < a := div_pos h1mε_pos (alphaQ_pos hb0)
  have ha_lt : a < 1 / alphaQ F b := div_lt_div_of_pos_right (sub_lt_self 1 hε_pos) (alphaQ_pos hb0)
  obtain ⟨C, _, N₁, hN₁⟩ := critS2_div_critS1_lower F h2 hσ0 hσ1 hb0 hb1 ha0 le_rfl ha_lt
  let C0 : ℝ := bridgeErrConst F σ
  have hC0 : 0 < C0 := bridgeErrConst_pos hσ0
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨max N₁ 3, fun _ hN ↦ hN⟩, eventually_log_ge 1,
    eventually_log_log_div_log_le (M := C) (c := δ' / (4 * β)) (by positivity),
    eventually_const_le_rpow_div_logb (q := (Nat.card F : ℝ)) (k := σ) hq hC0
      (by positivity : 0 < δ' / 2) (by linarith : 0 < 1 - σ)] with N hN hL1 hlog_err hC0_le
  have hN_N1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨_, _, _, _, hs2_div⟩ := hN₁ N hN_N1 a le_rfl le_rfl
  set q : ℝ := (Nat.card F : ℝ)
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  obtain ⟨P, hP, hP_ge⟩ := exists_primeLogApprox_ge_div (F := F) (N := N) (σ := σ) (Y₀ := Y0)
    (Y := Y) hb0.le hb1 (monicIrreducibleCount_pos F (by omega))
  have hbr := abs_log_quadLFunctionReal_sub_primeLogApprox_le F h2 hσ0 (by omega) hP
  change |Real.log (quadLFunctionReal P σ) - primeLogApprox F σ Y0 P| ≤ C0 at hbr
  have hlogL_ge : critS2 F N σ Y0 Y b / critS1 F N Y b - C0 ≤ Real.log (quadLFunctionReal P σ) :=
    by linarith [(abs_le.mp hbr).1, hP_ge]
  have hcoef1 : β - δ' / 4 ≤ b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) := by
    rw [rpow_scale_alphaQ (F := F) hb0 h1mε_pos.le]
    have hrpow_ge : 1 - ε ≤ (1 - ε) ^ (1 - σ) :=
      (Real.rpow_one (1 - ε)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge h1mε_pos (by linarith) (by linarith))
    have hmul : β * ε ≤ δ' / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le).trans_eq (by field_simp [hβ.ne'])
    nlinarith [mul_le_mul_of_nonneg_left hrpow_ge hβ.le]
  have hlog_err1 : C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ δ' / (4 * β) := by
    have h1 : (Real.log (N : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL1 (by norm_num))
    exact hlog_err.trans (mul_le_of_le_one_right (by positivity) h1)
  have hcoef2 : β - δ' / 2 ≤ b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) *
      (1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
    have h1m_nn : 0 ≤ 1 - δ' / (4 * β) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 4 * β)).mpr
        (by linarith [min_le_right δ (β / 2)] : δ' ≤ (1 / 8) * (4 * β))]
    have hz : 0 < polyZeta F (2 - σ) := polyZeta_pos (F := F) (by linarith)
    have hprod := mul_le_mul hcoef1
      (show 1 - δ' / (4 * β) ≤ 1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) by linarith)
      h1m_nn (mul_nonneg (mul_nonneg hb0.le (Real.rpow_nonneg (by positivity) _)) hz.le)
    have hcalc : (β - δ' / 4) * (1 - δ' / (4 * β)) = β - δ' / 2 + δ' ^ 2 / (16 * β) := by
      field_simp [hβ.ne']; ring
    linarith [show 0 ≤ δ' ^ 2 / (16 * β) by positivity]
  let rat : ℝ := (N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ
  have hrat_pos : 0 < rat := div_pos (Real.rpow_pos_of_pos hN0 _)
    (Real.rpow_pos_of_pos (Real.logb_pos hq (by exact_mod_cast (by omega : 1 < N))) _)
  change C0 ≤ (δ' / 2) * rat at hC0_le
  have hmain_N : (β - δ') * rat ≤ Real.log (quadLFunctionReal P σ) := by
    linarith [(mul_le_mul_of_nonneg_right hcoef2 hrat_pos.le).trans hs2_div]
  refine ⟨P, hP, ?_⟩
  have hlogP : Real.logb q (polyNorm P) = (N : ℝ) := logb_polyNorm_eq_natDegree F hP
  dsimp only [q] at hlogP; rw [hlogP]
  exact (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ (β / 2)]) hrat_pos.le).trans
    hmain_N

private lemma part2_s2_div_s1_ge_tau (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {σ b ξ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1 / alphaQ F b) :
    ∃ C > 0, ∀ᶠ N : ℕ in Filter.atTop,
      let q : ℝ := (Nat.card F : ℝ)
      let a : ℝ := (1 / alphaQ F b - ξ) + (Real.sqrt (Real.logb q N))⁻¹
      let Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
      let Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
      3 ≤ N ∧ 1 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.logb q N ∧
      a ≤ (1 / alphaQ F b - ξ / 2) ∧
      (monicIrreducibleCountLe F Y : ℝ) ≤ a * polyZeta F 2 * N * (1 + C / Real.log (N : ℝ)) ∧
      (1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) *
          ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y ≤
        critS1 F N Y b ∧
      critTau F σ b ξ N + bridgeErrConst F σ + 1 ≤ critS2 F N σ Y0 Y b / critS1 F N Y b := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  let α : ℝ := alphaQ F b; have hα : 0 < α := alphaQ_pos hb0
  let β : ℝ := betaQSigma F σ b; have hβ : 0 < β := betaQSigma_pos hσ1 hb0
  have h1mξα : 0 < 1 - ξ * α := by
    linarith [(lt_div_iff₀ hα).mp (by simpa [one_div] using hξ1 : ξ < 1 / α)]
  obtain ⟨C, hC, N₁, hN₁⟩ := critS2_div_critS1_lower F h2 hσ0 hσ1 hb0 hb1 (sub_pos.mpr hξ1)
    (by linarith : 1 / α - ξ ≤ 1 / α - ξ / 2) (by linarith : 1 / α - ξ / 2 < 1 / α)
  let C0 : ℝ := bridgeErrConst F σ; have hC0 : 0 < C0 := bridgeErrConst_pos hσ0
  let c_u : ℝ := ((1 - σ) / 8) * α * Real.sqrt (Real.log (Nat.card F)) / (1 - ξ * α)
  let c1 : ℝ := β * (1 - ξ * α) ^ (1 - σ) * ((1 - σ) / 4) * (α / (1 - ξ * α))
  refine ⟨C, hC, ?_⟩
  filter_upwards [Filter.eventually_atTop.mpr ⟨N₁, fun _ hN ↦ hN⟩,
    eventually_le_natCast 3, eventually_log_ge 1,
    eventually_logb_ge hq (max 1 (max ((2 / ξ) ^ 2) ((α / (1 - ξ * α)) ^ 2))),
    eventually_log_log_div_log_le (M := C) (c := c_u) (by positivity),
    eventually_const_le_rpow_div_logb (q := (Nat.card F : ℝ)) hq (A := C0 + 1) (c := c1)
      (ε := 1 - σ) (k := σ + 1 / 2) (by positivity) (by positivity) (by linarith)]
    with N hN_N1 hN3_r hL1 hlogb_ge hlog_u hsurplus
  set q : ℝ := (Nat.card F : ℝ)
  have hlogb1 : 1 ≤ Real.logb q N := (le_max_left _ _).trans hlogb_ge
  have hlogb_pos : 0 < Real.logb q N := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.logb q N) := Real.sqrt_pos.mpr hlogb_pos
  set a : ℝ := (1 / α - ξ) + (Real.sqrt (Real.logb q N))⁻¹
  have ha_lo : 1 / α - ξ ≤ a := by dsimp only [a]; linarith [inv_pos.mpr hsqrt_pos]
  have ha_hi : a ≤ 1 / α - ξ / 2 := by
    have h1 := Real.sqrt_le_sqrt ((le_max_left _ _).trans ((le_max_right _ _).trans hlogb_ge))
    rw [Real.sqrt_sq (by positivity)] at h1
    dsimp only [a]; linarith [show (Real.sqrt (Real.logb q N))⁻¹ ≤ ξ / 2 by
      simpa [inv_div] using inv_anti₀ (by positivity) h1]
  obtain ⟨_, _, hPi_le, hs1_lo, hs2_div⟩ := hN₁ N hN_N1 a ha_lo ha_hi
  let u : ℝ := α / ((1 - ξ * α) * Real.sqrt (Real.logb q N))
  have hu_pos : 0 < u := by positivity
  have hu_le1 : u ≤ 1 := by
    have h1 := Real.sqrt_le_sqrt ((le_max_right _ _).trans ((le_max_right _ _).trans hlogb_ge))
    rw [Real.sqrt_sq (by positivity)] at h1
    dsimp only [u]; rw [div_le_one (mul_pos h1mξα hsqrt_pos)]; exact (div_le_iff₀' h1mξα).mp h1
  have hscale : b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) =
      β * (1 - ξ * α) ^ (1 - σ) * (1 + u) ^ (1 - σ) := by
    have ha_eq : a = ((1 - ξ * α) * (1 + u)) / α := by
      have h1m' : 1 - α * ξ ≠ 0 := by linarith
      dsimp only [a, u]; field_simp [hα.ne', h1mξα.ne', hsqrt_pos.ne', h1m']
    rw [ha_eq, rpow_scale_alphaQ (F := F) hb0 (by positivity),
      Real.mul_rpow h1mξα.le (by positivity)]; ring
  have hu_eq : c_u * (Real.log (N : ℝ)) ^ (-1 / 2 : ℝ) = ((1 - σ) / 8) * u := by
    have hsqN : (Real.log (N : ℝ)) ^ (-1 / 2 : ℝ) = (Real.sqrt (Real.log (N : ℝ)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; congr 1; ring
    dsimp only [c_u, u, q]; rw [hsqN, ← Real.log_div_log, Real.sqrt_div (by linarith)]
    field_simp [h1mξα.ne', (Real.sqrt_pos.mpr hlq).ne',
      (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (N : ℝ))).ne']
  have hprod_u : 1 + ((1 - σ) / 4) * u ≤
      (1 + u) ^ (1 - σ) * (1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
    have hr_le : C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ ((1 - σ) / 8) * u :=
      hlog_u.trans_eq hu_eq
    have h1mr_nn : 0 ≤ 1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      nlinarith [show ((1 - σ) / 8) * u ≤ 1 / 8 by nlinarith]
    exact ((one_add_quarter_le (by linarith : 0 ≤ 1 - σ) (by linarith) hu_pos.le hu_le1).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).trans
      (mul_le_mul_of_nonneg_right (one_add_rpow_ge (by linarith) (by linarith) hu_pos.le hu_le1)
        h1mr_nn)
  have hrat_eq : (N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ * u =
      (α / (1 - ξ * α)) * ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ (σ + 1 / 2)) := by
    dsimp only [u]; rw [Real.sqrt_eq_rpow, Real.rpow_add hlogb_pos, div_mul_div_comm,
      div_mul_div_comm]; congr 1 <;> ring
  have htau_eq : critTau F σ b ξ N =
      β * (1 - ξ * α) ^ (1 - σ) * ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) := by
    rw [critTau_def, Real.rpow_neg hlogb_pos.le, ← div_eq_mul_inv]; dsimp only [α, β, q]; ring
  have hterm : c1 * ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ (σ + 1 / 2)) =
      β * (1 - ξ * α) ^ (1 - σ) * (((1 - σ) / 4) * u) *
        ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) := by
    dsimp only [c1]; rw [mul_assoc _ (α / (1 - ξ * α)), ← hrat_eq]; ring
  have htau_le : critTau F σ b ξ N + C0 + 1 ≤
      critS2 F N σ (Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N))
        (Nat.floor (Real.logb q (a * N * Real.logb q N))) b /
      critS1 F N (Nat.floor (Real.logb q (a * N * Real.logb q N))) b := by
    have hcoeff_nn : 0 ≤ β * (1 - ξ * α) ^ (1 - σ) := by positivity
    calc critTau F σ b ξ N + C0 + 1
        ≤ β * (1 - ξ * α) ^ (1 - σ) * (1 + ((1 - σ) / 4) * u) *
            ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) := by
          linarith [show critTau F σ b ξ N + c1 * ((N : ℝ) ^ (1 - σ) /
            (Real.logb q N) ^ (σ + 1 / 2)) = _ by rw [htau_eq, hterm]]
      _ ≤ b * (a / q) ^ (1 - σ) * polyZeta F (2 - σ) *
            (1 - C * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) *
            ((N : ℝ) ^ (1 - σ) / (Real.logb q N) ^ σ) := by
          rw [hscale]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hprod_u hcoeff_nn).trans_eq (by ring)) (by positivity)
      _ ≤ _ := hs2_div
  exact ⟨by exact_mod_cast hN3_r, hL1, hlogb1, ha_hi, hPi_le, hs1_lo, htau_le⟩

/-- **Theorem 1.2 Part 2 (`arXiv:2609.18452v3`, `New_version.tex`; numbered Theorem 1.3 in v2)**:
for every finite field `F` with `(2 : F) ≠ 0`, `1 / 2 < σ < 1`, `0 < b < 1`, `0 < ξ < 1 / α_q(b)`,
and `δ > 0`, for all sufficiently large `N`,
`Φ_N(σ, ξ) ≥ (q ^ N) ^ (-1/2 * (1 - ξ α_q(b)) - δ)`. -/
theorem theorem_1_3_part2 (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {σ b ξ δ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1 / alphaQ F b) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.card F : ℝ) ^ N) ^ (-(1 / 2) * (1 - ξ * alphaQ F b) - δ) ≤
        critProportion F σ b ξ N := by
  classical
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  let α : ℝ := alphaQ F b; have hα : 0 < α := alphaQ_pos hb0
  let C0 : ℝ := bridgeErrConst F σ; have hC0 : 0 < C0 := bridgeErrConst_pos hσ0
  let K0 : ℝ := 2 * (1 - σ) / (σ - 1 / 2)
  let A_L : ℝ := 2 * polyZeta F (2 - σ) * (Nat.card F : ℝ) ^ (1 - σ)
  let B_L : ℝ := 2 * C0
  have hz : 0 < polyZeta F (2 - σ) := polyZeta_pos (F := F) (by linarith)
  let aMax : ℝ := 1 / α - ξ / 2
  have haMax_pos : 0 < aMax := by dsimp only [aMax]; linarith [sub_pos.mpr hξ1]
  obtain ⟨C, hC, hstep⟩ := part2_s2_div_s1_ge_tau F h2 hσ0 hσ1 hb0 hb1 hξ0 hξ1
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hstep, eventually_logb_ge hq ((3 * α / (2 * δ)) ^ 2),
    eventually_log_ge ((3 / 2) * aMax * α * C / δ),
    eventually_log_poly_le_mul (A := A_L) (B := B_L) (K := K0)
      (c := (δ / 3) * Real.log (Nat.card F)) (by positivity) (by positivity)
      (by positivity) (by positivity)] with N hN hL_b hL_r hXlog
  obtain ⟨hN3, _, _, ha_hi, hPi_le, hs1_lo, hs2_div⟩ := hN
  set q : ℝ := (Nat.card F : ℝ)
  set a : ℝ := (1 / α - ξ) + (Real.sqrt (Real.logb q N))⁻¹
  set Y0 : ℕ := Nat.ceil ((2 / (σ - 1 / 2)) * Real.logb q N)
  set Y : ℕ := Nat.floor (Real.logb q (a * N * Real.logb q N))
  set Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
  set W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
  have hs1_pos : 0 < critS1 F N Y b :=
    critS1_pos hb0.le hb1 (monicIrreducibleCount_pos F (by omega))
  have hsum_logL_ge : (critTau F σ b ξ N + 1) * critS1 F N Y b ≤
      ∑ P ∈ monicIrreduciblesFinset F N,
        Real.log (quadLFunctionReal P σ) * critResonator F Y b P ^ 2 := by
    have hsub : critS2 F N σ Y0 Y b - C0 * critS1 F N Y b ≤
        ∑ P ∈ monicIrreduciblesFinset F N,
          Real.log (quadLFunctionReal P σ) * critResonator F Y b P ^ 2 := by
      rw [critS2_def, critS1_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hbr := abs_log_quadLFunctionReal_sub_primeLogApprox_le F h2 hσ0 (by omega) hP
      change |Real.log (quadLFunctionReal P σ) - primeLogApprox F σ Y0 P| ≤ C0 at hbr
      nlinarith [(abs_le.mp hbr).1, sq_nonneg (critResonator F Y b P)]
    linarith [(le_div_iff₀ hs1_pos).mp hs2_div]
  let S_hi := (monicIrreduciblesFinset F N).filter
    (fun P ↦ critTau F σ b ξ N ≤ Real.log (quadLFunctionReal P σ))
  let S_lo := (monicIrreduciblesFinset F N).filter
    (fun P ↦ ¬ (critTau F σ b ξ N ≤ Real.log (quadLFunctionReal P σ)))
  have hsplit := Finset.sum_filter_add_sum_filter_not (monicIrreduciblesFinset F N)
    (fun P ↦ critTau F σ b ξ N ≤ Real.log (quadLFunctionReal P σ))
    (fun P ↦ Real.log (quadLFunctionReal P σ) * critResonator F Y b P ^ 2)
  have hS_lo_le : ∑ P ∈ S_lo, Real.log (quadLFunctionReal P σ) * critResonator F Y b P ^ 2 ≤
      critTau F σ b ξ N * critS1 F N Y b := by
    refine (Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_right
      (not_le.mp (Finset.mem_filter.mp hP).2).le (sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum, critS1_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
      (critTau_nonneg hσ1 hb0 hξ1.le (by omega))
  have hS_hi_ge : (1 / 2 : ℝ) * (monicIrreducibleCount F N : ℝ) * Diag ≤
      ∑ P ∈ S_hi, Real.log (quadLFunctionReal P σ) * critResonator F Y b P ^ 2 := by
    dsimp only [S_hi, S_lo] at hS_lo_le ⊢; linarith
  have hS_hi_le : ∑ P ∈ S_hi, Real.log (quadLFunctionReal P σ) * critResonator F Y b P ^ 2 ≤
      (S_hi.card : ℝ) * ((1 / 2 : ℝ) * (A_L * (N : ℝ) ^ K0 + B_L)) * W2 :=
    (Finset.sum_le_sum fun P hP ↦ mul_le_mul
      (((le_abs_self _).trans (abs_log_quadLFunctionReal_le F h2 hσ0 hσ1 (by omega)
        (Finset.mem_filter.mp hP).1)).trans_eq (by dsimp only [A_L, B_L, K0, C0]))
      (critResonator_sq_le hb0.le hb1 P) (sq_nonneg _) (by positivity)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hAB_pos : 0 < A_L * (N : ℝ) ^ K0 + B_L := by positivity
  have hcount_pos : (0 : ℝ) < (monicIrreducibleCount F N : ℝ) := by
    exact_mod_cast monicIrreducibleCount_pos F (by omega : 0 < N)
  have hprop_ge : (A_L * (N : ℝ) ^ K0 + B_L)⁻¹ * (Diag / W2) ≤ critProportion F σ b ξ N := by
    rw [critProportion_def]
    have hW2_pos : 0 < W2 := pow_pos (inv_pos.mpr (by linarith)) _
    rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hcount_pos]; linarith
  have hexp_bound : (-(1 / 2 : ℝ) * (1 - ξ * α) - δ) * N * Real.log q ≤
      -(Real.log (A_L * (N : ℝ) ^ K0 + B_L)) -
        (monicIrreducibleCountLe F Y : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) := by
    have ha_err1 : (1 / 2 : ℝ) * (α / Real.sqrt (Real.logb q N)) ≤ δ / 3 := by
      have h2' := Real.sqrt_le_sqrt hL_b; rw [Real.sqrt_sq (by positivity)] at h2'
      have h3 : (Real.sqrt (Real.logb q N))⁻¹ ≤ (2 * δ) / (3 * α) := by
        simpa [inv_div] using inv_anti₀ (by positivity) h2'
      exact ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ α / 2)).trans_eq
        (by field_simp [hα.ne'])).trans_eq' (by ring)
    have ha_err2 : (1 / 2 : ℝ) * (a * α * (C / Real.log (N : ℝ))) ≤ δ / 3 := by
      have hL_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hL_r
      have h2' : C / Real.log (N : ℝ) ≤ 2 * δ / (3 * aMax * α) := by
        rw [div_le_iff₀ hL_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith [(div_le_iff₀ hδ).mp hL_r]
      calc (1 / 2 : ℝ) * (a * α * (C / Real.log (N : ℝ)))
          = ((1 / 2 : ℝ) * (a * α)) * (C / Real.log (N : ℝ)) := by ring
        _ ≤ ((1 / 2 : ℝ) * (aMax * α)) * (2 * δ / (3 * aMax * α)) :=
            mul_le_mul (by gcongr) h2' (by positivity) (by positivity)
        _ = δ / 3 := by field_simp [haMax_pos.ne', hα.ne']
    have hlog_err3 : Real.log (A_L * (N : ℝ) ^ K0 + B_L) ≤ (δ / 3) * Real.log q * N := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hXlog
    have haα_eq : (1 / 2 : ℝ) * (a * α * (1 + C / Real.log (N : ℝ))) =
        (1 / 2 : ℝ) * (1 - ξ * α) + (1 / 2 : ℝ) * (α / Real.sqrt (Real.logb q N)) +
          (1 / 2 : ℝ) * (a * α * (C / Real.log (N : ℝ))) := by
      dsimp only [a]; field_simp [hα.ne']
    have hcomb_12 : (1 / 2 : ℝ) * (a * α * (1 + C / Real.log (N : ℝ))) ≤
        (1 / 2 : ℝ) * (1 - ξ * α) + 2 * δ / 3 := by linarith
    have hmul_N : (monicIrreducibleCountLe F Y : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) ≤
        ((1 / 2 : ℝ) * (1 - ξ * α) + 2 * δ / 3) * N * Real.log q :=
      (countLe_mul_log_alpha_le F hb0 hPi_le).trans (by gcongr)
    linarith
  have hfinal_exp : ((Nat.card F : ℝ) ^ N) ^ (-(1 / 2) * (1 - ξ * alphaQ F b) - δ) =
      Real.exp ((-(1 / 2 : ℝ) * (1 - ξ * α) - δ) * N * Real.log q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]; congr 1; ring
  have hrhs_exp : (A_L * (N : ℝ) ^ K0 + B_L)⁻¹ * (Diag / W2) =
      Real.exp (-(Real.log (A_L * (N : ℝ) ^ K0 + B_L)) -
        (monicIrreducibleCountLe F Y : ℝ) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2))) := by
    rw [diag_div_invOneSubSq_eq hb0.le hb1,
      show (A_L * (N : ℝ) ^ K0 + B_L)⁻¹ = Real.exp (-Real.log (A_L * (N : ℝ) ^ K0 + B_L)) by
        rw [Real.exp_neg, Real.exp_log hAB_pos], ← Real.exp_add]; congr 1; ring
  rw [hfinal_exp]
  exact ((Real.exp_le_exp.mpr hexp_bound).trans_eq hrhs_exp.symm).trans hprop_ge

/-! ### 6. Remark 1.6 (`b → 1⁻` Limit and Strict Improvement Over Lumley 2021) -/

/-- **Remark after Theorem 1.2 (`arXiv:2609.18452v3`, `New_version.tex`; Remark 1.6 in v2,
Part 1)**: as `b → 1⁻`, `betaQSigma F σ b → ζ_q(2 - σ) * (ln q / (2 ζ_q(2) q ln 2)) ^ (1 - σ)`. -/
theorem betaQSigma_tendsto_atTop_one (F : Type*) [Finite F] [Nontrivial F] (σ : ℝ) :
    Filter.Tendsto (fun b ↦ betaQSigma F σ b) (nhdsWithin 1 (Set.Iio 1))
      (nhds (polyZeta F (2 - σ) *
        (Real.log (Nat.card F) /
          (2 * polyZeta F 2 * (Nat.card F : ℝ) * Real.log 2)) ^ (1 - σ))) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have hrat : Filter.Tendsto (fun b : ℝ ↦ (1 + b) ^ 2 / (1 + b ^ 2)) (nhds 1) (nhds 2) := by
    have hcont : ContinuousAt (fun b : ℝ ↦ (1 + b) ^ 2 / (1 + b ^ 2)) 1 :=
      ((continuousAt_const.add continuousAt_id).pow 2).div
        (continuousAt_const.add (continuousAt_id.pow 2)) (by norm_num)
    convert hcont.tendsto; norm_num
  let L_beta : ℝ := 2 * polyZeta F 2 * (Nat.card F : ℝ) * Real.log 2 / Real.log (Nat.card F)
  have hL_pos : 0 < L_beta := by dsimp only [L_beta]; positivity
  have hlim_beta : Filter.Tendsto (fun b : ℝ ↦ betaQ F b) (nhds 1) (nhds L_beta) := by
    have heq : (fun b : ℝ ↦ betaQ F b) = fun b ↦
        ((Nat.card F : ℝ) * (2 * polyZeta F 2 / Real.log (Nat.card F))) *
          Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) := by
      ext b; rw [betaQ_def, alphaQ_def]; ring
    rw [heq, show L_beta = ((Nat.card F : ℝ) * (2 * polyZeta F 2 / Real.log (Nat.card F))) *
      Real.log 2 by dsimp only [L_beta]; ring]
    exact ((Real.continuousAt_log (by norm_num)).tendsto.comp hrat).const_mul _
  have hlim_full : Filter.Tendsto (fun b : ℝ ↦ betaQSigma F σ b) (nhds 1)
      (nhds (1 * polyZeta F (2 - σ) * L_beta ^ (σ - 1))) := by
    rw [show (fun b : ℝ ↦ betaQSigma F σ b) = fun b ↦
      b * polyZeta F (2 - σ) * (betaQ F b) ^ (σ - 1) from funext fun b ↦ betaQSigma_def F σ b]
    exact (continuousAt_id.tendsto.mul tendsto_const_nhds).mul
      (hlim_beta.rpow_const (Or.inl hL_pos.ne'))
  have hlim_eq : 1 * polyZeta F (2 - σ) * L_beta ^ (σ - 1) = polyZeta F (2 - σ) *
      (Real.log (Nat.card F) / (2 * polyZeta F 2 * (Nat.card F : ℝ) * Real.log 2)) ^ (1 - σ) := by
    rw [one_mul, show L_beta ^ (σ - 1) = L_beta ^ (-(1 - σ)) by congr 1; ring,
      Real.rpow_neg hL_pos.le, ← Real.inv_rpow hL_pos.le,
      show L_beta⁻¹ = Real.log (Nat.card F) / (2 * polyZeta F 2 * (Nat.card F : ℝ) * Real.log 2) by
        dsimp only [L_beta]; rw [inv_div]]
  exact (hlim_eq ▸ hlim_full).mono_left nhdsWithin_le_nhds

/-- **Remark after Theorem 1.2 (`arXiv:2609.18452v3`, `New_version.tex`; Remark 1.6 in v2,
Part 2)**: for every finite field `F` and `σ < 1`, the `b → 1⁻` limit of `betaQSigma F σ b`
strictly exceeds Lumley's 2021 constant `lumleyBeta F σ`. -/
theorem lumleyBeta_lt_betaQSigma_limit (F : Type*) [Finite F] [Nontrivial F] {σ : ℝ}
    (hσ : σ < 1) :
    lumleyBeta F σ <
      polyZeta F (2 - σ) *
        (Real.log (Nat.card F) /
          (2 * polyZeta F 2 * (Nat.card F : ℝ) * Real.log 2)) ^ (1 - σ) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_le : Real.log 2 ≤ Real.log (Nat.card F) := Real.log_le_log (by norm_num) hq2
  have hz2 : 0 < polyZeta F 2 := polyZeta_pos (F := F) (by norm_num)
  have hz : 0 < polyZeta F (2 - σ) := polyZeta_pos (F := F) (by linarith)
  have hden_pos : 0 < 10 * (Nat.card F : ℝ) * polyZeta F 2 := by positivity
  have hbase_lt : (10 * (Nat.card F : ℝ) * polyZeta F 2)⁻¹ <
      Real.log (Nat.card F) / (2 * polyZeta F 2 * (Nat.card F : ℝ) * Real.log 2) := by
    rw [← one_div, div_lt_div_iff₀ hden_pos (by positivity)]; nlinarith
  rw [lumleyBeta_def, div_eq_mul_inv]
  refine mul_lt_mul_of_pos_left ?_ hz
  rw [← Real.inv_rpow hden_pos.le]
  exact Real.rpow_lt_rpow (inv_pos.mpr hden_pos).le hbase_lt (by linarith)

/-- Intended-domain witness over `ZMod 3` (`N = 2`, `b = 1 / 2`, `σ = 3 / 4`). -/
theorem critValues_zmod_three_witness :
    (2 : ZMod 3) ≠ 0 ∧ 0 < critTau (ZMod 3) (3 / 4) (1 / 2) (2 * alphaQ (ZMod 3) (1 / 2))⁻¹ 2 ∧
      0 < lumleyBeta (ZMod 3) (3 / 4) ∧
      lumleyBeta (ZMod 3) (3 / 4) <
        polyZeta (ZMod 3) (2 - (3 / 4 : ℝ)) *
          (Real.log (Nat.card (ZMod 3)) /
            (2 * polyZeta (ZMod 3) 2 * (Nat.card (ZMod 3) : ℝ) * Real.log 2)) ^
            (1 - (3 / 4 : ℝ)) := by
  have hα_pos : 0 < alphaQ (ZMod 3) (1 / 2) := alphaQ_pos (by norm_num)
  have hξ_lt : (2 * alphaQ (ZMod 3) (1 / 2))⁻¹ < 1 / alphaQ (ZMod 3) (1 / 2) := by
    rw [← one_div]; exact one_div_lt_one_div_of_lt hα_pos (by linarith)
  have hlum : 0 < lumleyBeta (ZMod 3) (3 / 4) := by
    rw [lumleyBeta_def]
    exact div_pos (polyZeta_pos (F := ZMod 3) (by norm_num))
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) (by simp))
        (polyZeta_pos (F := ZMod 3) (by norm_num))) _)
  exact ⟨by decide, critTau_pos (by norm_num) (by norm_num) hξ_lt (by decide),
    hlum, lumleyBeta_lt_betaQSigma_limit (ZMod 3) (by norm_num)⟩

end

end Papers.arxiv_2609_18452

