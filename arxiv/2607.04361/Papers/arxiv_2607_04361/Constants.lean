module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Constants, Gain Functions, and Stability Envelopes for Truncated Volterra Feedback

This module formalizes the Lipschitz and truncation-tail gain functions, critical radii,
well-posedness time-step bounds, geometric series summation identities, and class-$\mathcal{K}$
and class-$\mathcal{KL}$ stability envelopes for the truncated Volterra feedback-linearizing
controller of a nonlinear hyperbolic PDE in both the spatial sup-norm and the $L^2(0, 1)$ norm.

## Main declarations

* `Papers.arxiv-2607.04361.lipK`, `Papers.arxiv-2607.04361.epsN`: sup-norm Lipschitz gain of the
  infinite Volterra operator and order-$N$ truncation tail bound.
* `Papers.arxiv-2607.04361.rStar`, `Papers.arxiv-2607.04361.rBar`,
  `Papers.arxiv-2607.04361.rhoW`, `Papers.arxiv-2607.04361.rhoU0`,
  `Papers.arxiv-2607.04361.lipTInv`: critical contraction radius, admissible state radius,
  target-ball radius, initial-condition radius, and inverse-transformation Lipschitz factor.
* `Papers.arxiv-2607.04361.plantBoundMF`, `Papers.arxiv-2607.04361.plantLipLF`,
  `Papers.arxiv-2607.04361.truncControllerBoundBKN`,
  `Papers.arxiv-2607.04361.truncControllerLipKN`, `Papers.arxiv-2607.04361.tauLowerBound`:
  plant and truncated-controller bounds and local existence time lower bound in the sup-norm.
* `Papers.arxiv-2607.04361.lipK2`, `Papers.arxiv-2607.04361.lipKN2`,
  `Papers.arxiv-2607.04361.r2Star`, `Papers.arxiv-2607.04361.rBar2`,
  `Papers.arxiv-2607.04361.rhoW2`, `Papers.arxiv-2607.04361.lipTInv2`,
  `Papers.arxiv-2607.04361.rhoU02`, `Papers.arxiv-2607.04361.plantLipLF2`,
  `Papers.arxiv-2607.04361.tauLowerBoundL2`: partially symmetrized $L^2$ counterparts.
* `Papers.arxiv-2607.04361.IsClassK`, `Papers.arxiv-2607.04361.IsClassKL`:
  class-$\mathcal{K}$ and class-$\mathcal{KL}$ predicates and piecewise-linear sequence
  interpolation helpers.

## Source correspondence

* Section 2.3, Equations (9)–(14): `lipK`, `epsN`, `rStar`, `rBar`, `rhoW`, `rhoU0`, `lipTInv`,
  `lipK_rStar`, `unique_rStar`, `lipTInv_eq_expanded`.
* Section 3, Theorem 1 and Section 9: `tendsto_epsN_atTop_zero`, `exists_N_epsN_lt_rhoW`.
* Section 8, Equations (41)–(45) and Lemma 7: `plantBoundMF`, `plantLipLF`,
  `truncControllerBoundBKN`, `truncControllerLipKN`, `tauLowerBound`, `tauLowerBound_pos`.
* Section 10 and Appendix D, Equations (81)–(85), (90), (92), (98)–(99), (112) and Theorem 9:
  `lipK2`, `lipKN2`, `r2Star`, `rBar2`, `rhoW2`, `lipTInv2`, `rhoU02`, `plantLipLF2`,
  `tauLowerBoundL2`, `exists_N_two_mul_epsN_lt_rhoW2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04361

/-! ### Section 1: Sup-norm feedback and backstepping constants -/

/-- The sup-norm Lipschitz constant of the full Volterra backstepping operator on the
closed ball of radius `r`. -/
noncomputable def lipK (D_K C_K Upsilon_K r : ℝ) : ℝ :=
  D_K * Real.exp Upsilon_K * (C_K * r * (2 - C_K * r) / (1 - C_K * r) ^ 2)

/-- The sup-norm truncation tail bound of order `N` on the closed ball of radius `r`. -/
noncomputable def epsN (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (D_K * Real.exp Upsilon_K / C_K) * ((C_K * r) ^ (N + 1) / (1 - C_K * r))

/-- The critical radius in `(0, 1 / C_K)` at which the Volterra operator Lipschitz
constant equals `1`. -/
noncomputable def rStar (D_K C_K Upsilon_K : ℝ) : ℝ :=
  (1 / C_K) *
    (1 - Real.sqrt ((D_K * Real.exp Upsilon_K) / (1 + D_K * Real.exp Upsilon_K)))

/-- The admissible state-ball radius bound combining the backstepping critical radius and
the plant analyticity radius. -/
noncomputable def rBar (D_K C_K Upsilon_K rho_f : ℝ) : ℝ :=
  min (rStar D_K C_K Upsilon_K) rho_f

/-- The target-state ball radius corresponding to state-ball radius `r0`. -/
noncomputable def rhoW (D_K C_K Upsilon_K r0 : ℝ) : ℝ :=
  r0 * (1 - lipK D_K C_K Upsilon_K r0)

/-- The admissible initial-state sup-norm radius corresponding to state-ball radius `r0`. -/
noncomputable def rhoU0 (D_K C_K Upsilon_K r0 : ℝ) : ℝ :=
  r0 * ((1 - lipK D_K C_K Upsilon_K r0) / (1 + lipK D_K C_K Upsilon_K r0))

/-- The Lipschitz constant of the local inverse backstepping transformation on the ball
corresponding to `r0`. -/
noncomputable def lipTInv (D_K C_K Upsilon_K r0 : ℝ) : ℝ :=
  1 / (1 - lipK D_K C_K Upsilon_K r0)

/-- Definitional unfolding of `lipK`. -/
theorem lipK_def (D_K C_K Upsilon_K r : ℝ) :
    lipK D_K C_K Upsilon_K r =
      D_K * Real.exp Upsilon_K * (C_K * r * (2 - C_K * r) / (1 - C_K * r) ^ 2) := by
  rfl

/-- Definitional unfolding of `epsN`. -/
theorem epsN_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r : ℝ) :
    epsN D_K C_K Upsilon_K N r =
      (D_K * Real.exp Upsilon_K / C_K) * ((C_K * r) ^ (N + 1) / (1 - C_K * r)) := by
  rfl

/-- Definitional unfolding of `rStar`. -/
theorem rStar_def (D_K C_K Upsilon_K : ℝ) :
    rStar D_K C_K Upsilon_K =
      (1 / C_K) *
        (1 - Real.sqrt ((D_K * Real.exp Upsilon_K) / (1 + D_K * Real.exp Upsilon_K))) := by
  rfl

/-- Definitional unfolding of `rBar`. -/
theorem rBar_def (D_K C_K Upsilon_K rho_f : ℝ) :
    rBar D_K C_K Upsilon_K rho_f = min (rStar D_K C_K Upsilon_K) rho_f := by
  rfl

/-- Definitional unfolding of `rhoW`. -/
theorem rhoW_def (D_K C_K Upsilon_K r0 : ℝ) :
    rhoW D_K C_K Upsilon_K r0 = r0 * (1 - lipK D_K C_K Upsilon_K r0) := by
  rfl

/-- Definitional unfolding of `rhoU0`. -/
theorem rhoU0_def (D_K C_K Upsilon_K r0 : ℝ) :
    rhoU0 D_K C_K Upsilon_K r0 =
      r0 * ((1 - lipK D_K C_K Upsilon_K r0) / (1 + lipK D_K C_K Upsilon_K r0)) := by
  rfl

/-- Definitional unfolding of `lipTInv`. -/
theorem lipTInv_def (D_K C_K Upsilon_K r0 : ℝ) :
    lipTInv D_K C_K Upsilon_K r0 = 1 / (1 - lipK D_K C_K Upsilon_K r0) := by
  rfl

/-- The Volterra operator Lipschitz gain vanishes at zero radius. -/
@[simp, grind =]
theorem lipK_zero (D_K C_K Upsilon_K : ℝ) : lipK D_K C_K Upsilon_K 0 = 0 := by
  simp [lipK]

/-- The Volterra truncation tail bound vanishes at zero radius. -/
@[simp, grind =]
theorem epsN_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) : epsN D_K C_K Upsilon_K N 0 = 0 := by
  simp [epsN]

/-- Algebraic rewriting of `lipK` in terms of `(1 - C_K * r)⁻¹ ^ 2 - 1`. -/
theorem lipK_eq_sub_one {D_K C_K Upsilon_K r : ℝ} (hr : C_K * r ≠ 1) :
    lipK D_K C_K Upsilon_K r = D_K * Real.exp Upsilon_K * (1 / (1 - C_K * r) ^ 2 - 1) := by
  have hsub : 1 - C_K * r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hsq : (1 - C_K * r) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  rw [lipK_def]
  congr 1
  rw [div_sub_one hsq]
  ring_nf

/-- Rational expansion of the inverse transformation Lipschitz constant `lipTInv`. -/
theorem lipTInv_eq_expanded {D_K C_K Upsilon_K r0 : ℝ} (hr0 : C_K * r0 ≠ 1) :
    lipTInv D_K C_K Upsilon_K r0 =
      (1 - C_K * r0) ^ 2 /
        ((1 - C_K * r0) ^ 2 - D_K * Real.exp Upsilon_K * C_K * r0 * (2 - C_K * r0)) := by
  have hsub : 1 - C_K * r0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr0)
  have hsq : (1 - C_K * r0) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  rw [lipTInv_def, lipK_def]
  have h1 :
      1 - D_K * Real.exp Upsilon_K * (C_K * r0 * (2 - C_K * r0) / (1 - C_K * r0) ^ 2) =
        ((1 - C_K * r0) ^ 2 - D_K * Real.exp Upsilon_K * C_K * r0 * (2 - C_K * r0)) /
          (1 - C_K * r0) ^ 2 := by
    rw [← mul_div_assoc, one_sub_div hsq]
    ring_nf
  rw [h1, one_div_div]

/-- Nonnegativity of `lipK` on `[0, 1 / C_K)`. -/
theorem lipK_nonneg {D_K C_K Upsilon_K r : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr : r ∈ Set.Ico 0 (1 / C_K)) :
    0 ≤ lipK D_K C_K Upsilon_K r := by
  rcases hr with ⟨hr0, hr1⟩
  have hCr0 : 0 ≤ C_K * r := mul_nonneg hC.le hr0
  have hCr1 : C_K * r < 1 := (lt_div_iff₀' hC).mp hr1
  have h2 : 0 ≤ 2 - C_K * r := by linarith
  rw [lipK_def]
  positivity

/-- Nonnegativity of `epsN` on `[0, 1 / C_K)`. -/
theorem epsN_nonneg {D_K C_K Upsilon_K r : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr : r ∈ Set.Ico 0 (1 / C_K)) :
    0 ≤ epsN D_K C_K Upsilon_K N r := by
  rcases hr with ⟨hr0, hr1⟩
  have hCr0 : 0 ≤ C_K * r := mul_nonneg hC.le hr0
  have hCr1 : C_K * r < 1 := (lt_div_iff₀' hC).mp hr1
  have hsub : 0 < 1 - C_K * r := sub_pos.mpr hCr1
  rw [epsN_def]
  positivity

/-- Strict monotonicity of `lipK` on `[0, 1 / C_K)`. -/
theorem strictMonoOn_lipK {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    StrictMonoOn (lipK D_K C_K Upsilon_K) (Set.Ico 0 (1 / C_K)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hCr₁ : C_K * r₁ < 1 := (lt_div_iff₀' hC).mp hr₁.2
  have hCr₂ : C_K * r₂ < 1 := (lt_div_iff₀' hC).mp hr₂.2
  rw [lipK_eq_sub_one hCr₁.ne, lipK_eq_sub_one hCr₂.ne]
  have hA : 0 < D_K * Real.exp Upsilon_K := mul_pos hD (Real.exp_pos Upsilon_K)
  refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) hA
  have hsub₂ : 0 < 1 - C_K * r₂ := sub_pos.mpr hCr₂
  have hsub_lt : 1 - C_K * r₂ < 1 - C_K * r₁ :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left hlt hC) 1
  have hsq_lt : (1 - C_K * r₂) ^ 2 < (1 - C_K * r₁) ^ 2 :=
    pow_lt_pow_left₀ hsub_lt hsub₂.le (by decide)
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hsub₂) hsq_lt

/-- Strict monotonicity of `epsN` on `[0, 1 / C_K)` for `N ≥ 1`. -/
theorem strictMonoOn_epsN {D_K C_K Upsilon_K : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) :
    StrictMonoOn (epsN D_K C_K Upsilon_K N) (Set.Ico 0 (1 / C_K)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hCr₁_nonneg : 0 ≤ C_K * r₁ := mul_nonneg hC.le hr₁.1
  have hCr₁_lt : C_K * r₁ < C_K * r₂ := mul_lt_mul_of_pos_left hlt hC
  have hCr₂ : C_K * r₂ < 1 := (lt_div_iff₀' hC).mp hr₂.2
  have hsub₂ : 0 < 1 - C_K * r₂ := sub_pos.mpr hCr₂
  have hsub_lt : 1 - C_K * r₂ < 1 - C_K * r₁ := sub_lt_sub_left hCr₁_lt 1
  have hsub₁ : 0 < 1 - C_K * r₁ := lt_trans hsub₂ hsub_lt
  have hN_ne : N + 1 ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right_of_le hN))
  have hpow_lt : (C_K * r₁) ^ (N + 1) < (C_K * r₂) ^ (N + 1) :=
    pow_lt_pow_left₀ hCr₁_lt hCr₁_nonneg hN_ne
  have hpow₂_pos : 0 < (C_K * r₂) ^ (N + 1) :=
    pow_pos (lt_of_le_of_lt hCr₁_nonneg hCr₁_lt) (N + 1)
  have hdiv_lt :
      (C_K * r₁) ^ (N + 1) / (1 - C_K * r₁) < (C_K * r₂) ^ (N + 1) / (1 - C_K * r₂) := by
    calc
      (C_K * r₁) ^ (N + 1) / (1 - C_K * r₁)
        < (C_K * r₂) ^ (N + 1) / (1 - C_K * r₁) :=
          div_lt_div_of_pos_right hpow_lt hsub₁
      _ < (C_K * r₂) ^ (N + 1) / (1 - C_K * r₂) :=
          div_lt_div_of_pos_left hpow₂_pos hsub₂ hsub_lt
  rw [epsN_def, epsN_def]
  have hcoef : 0 < D_K * Real.exp Upsilon_K / C_K :=
    div_pos (mul_pos hD (Real.exp_pos Upsilon_K)) hC
  exact mul_lt_mul_of_pos_left hdiv_lt hcoef

/-- Monotonicity of `epsN` on `[0, 1 / C_K)`. -/
theorem monotoneOn_epsN {D_K C_K Upsilon_K : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K) :
    MonotoneOn (epsN D_K C_K Upsilon_K N) (Set.Ico 0 (1 / C_K)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hCr₁_nonneg : 0 ≤ C_K * r₁ := mul_nonneg hC.le hr₁.1
  have hCr₁_le : C_K * r₁ ≤ C_K * r₂ := mul_le_mul_of_nonneg_left hle hC.le
  have hCr₂ : C_K * r₂ < 1 := (lt_div_iff₀' hC).mp hr₂.2
  have hsub₂ : 0 < 1 - C_K * r₂ := sub_pos.mpr hCr₂
  have hsub_le : 1 - C_K * r₂ ≤ 1 - C_K * r₁ := sub_le_sub_left hCr₁_le 1
  have hpow_le : (C_K * r₁) ^ (N + 1) ≤ (C_K * r₂) ^ (N + 1) :=
    pow_le_pow_left₀ hCr₁_nonneg hCr₁_le (N + 1)
  have hpow₂_nonneg : 0 ≤ (C_K * r₂) ^ (N + 1) :=
    pow_nonneg (le_trans hCr₁_nonneg hCr₁_le) (N + 1)
  have hdiv_le :
      (C_K * r₁) ^ (N + 1) / (1 - C_K * r₁) ≤ (C_K * r₂) ^ (N + 1) / (1 - C_K * r₂) :=
    div_le_div₀ hpow₂_nonneg hpow_le hsub₂ hsub_le
  rw [epsN_def, epsN_def]
  have hcoef : 0 ≤ D_K * Real.exp Upsilon_K / C_K :=
    div_nonneg (mul_nonneg hD.le (Real.exp_nonneg Upsilon_K)) hC.le
  exact mul_le_mul_of_nonneg_left hdiv_le hcoef

/-- The critical radius `rStar` is strictly positive. -/
theorem rStar_pos {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    0 < rStar D_K C_K Upsilon_K := by
  rw [rStar_def]
  have hA : 0 < D_K * Real.exp Upsilon_K := mul_pos hD (Real.exp_pos Upsilon_K)
  have hA1 : 0 < 1 + D_K * Real.exp Upsilon_K := by linarith
  have hdiv_lt : D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K) < 1 :=
    (div_lt_one hA1).mpr (by linarith)
  have hsqrt_lt :
      Real.sqrt (D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K)) < 1 := by
    calc
      Real.sqrt (D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_pos hA hA1).le hdiv_lt
      _ = 1 := Real.sqrt_one
  have hsub : 0 < 1 - Real.sqrt (D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K)) :=
    sub_pos.mpr hsqrt_lt
  exact mul_pos (one_div_pos.mpr hC) hsub

/-- The critical radius `rStar` is strictly less than `1 / C_K`. -/
theorem rStar_lt_inv_CK {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    rStar D_K C_K Upsilon_K < 1 / C_K := by
  rw [rStar_def]
  have hA : 0 < D_K * Real.exp Upsilon_K := mul_pos hD (Real.exp_pos Upsilon_K)
  have hA1 : 0 < 1 + D_K * Real.exp Upsilon_K := by linarith
  have hsqrt_pos :
      0 < Real.sqrt (D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K)) :=
    Real.sqrt_pos.mpr (div_pos hA hA1)
  have hsub_lt :
      1 - Real.sqrt (D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K)) < 1 := by
    linarith
  exact mul_lt_of_lt_one_right (one_div_pos.mpr hC) hsub_lt

/-- The admissible radius bound `rBar` is strictly positive. -/
theorem rBar_pos {D_K C_K Upsilon_K rho_f : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hrho : 0 < rho_f) :
    0 < rBar D_K C_K Upsilon_K rho_f :=
  lt_min (rStar_pos hD hC) hrho

/-- `rBar` does not exceed `rStar`. -/
theorem rBar_le_rStar (D_K C_K Upsilon_K rho_f : ℝ) :
    rBar D_K C_K Upsilon_K rho_f ≤ rStar D_K C_K Upsilon_K :=
  min_le_left _ _

/-- `rBar` does not exceed `rho_f`. -/
theorem rBar_le_rho_f (D_K C_K Upsilon_K rho_f : ℝ) :
    rBar D_K C_K Upsilon_K rho_f ≤ rho_f :=
  min_le_right _ _

/-- Any radius in `(0, rBar)` lies in `(0, rStar)`. -/
theorem mem_Ioo_rStar_of_mem_Ioo_rBar {D_K C_K Upsilon_K rho_f r0 : ℝ}
    (hr0 : r0 ∈ Set.Ioo 0 (rBar D_K C_K Upsilon_K rho_f)) :
    r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) :=
  ⟨hr0.1, lt_of_lt_of_le hr0.2 (rBar_le_rStar D_K C_K Upsilon_K rho_f)⟩

/-- Any radius in `(0, rBar)` is strictly less than `rho_f`. -/
theorem lt_rho_f_of_mem_Ioo_rBar {D_K C_K Upsilon_K rho_f r0 : ℝ}
    (hr0 : r0 ∈ Set.Ioo 0 (rBar D_K C_K Upsilon_K rho_f)) :
    r0 < rho_f :=
  lt_of_lt_of_le hr0.2 (rBar_le_rho_f D_K C_K Upsilon_K rho_f)

/-- At `rStar`, the Volterra operator Lipschitz gain equals `1`. -/
@[simp, grind =]
theorem lipK_rStar {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    lipK D_K C_K Upsilon_K (rStar D_K C_K Upsilon_K) = 1 := by
  have hlt := rStar_lt_inv_CK (Upsilon_K := Upsilon_K) hD hC
  have hCr_lt : C_K * rStar D_K C_K Upsilon_K < 1 := (lt_div_iff₀' hC).mp hlt
  rw [lipK_eq_sub_one hCr_lt.ne]
  set A := D_K * Real.exp Upsilon_K
  have hA : 0 < A := mul_pos hD (Real.exp_pos Upsilon_K)
  have hA1 : 0 < 1 + A := by linarith
  have hCr : C_K * rStar D_K C_K Upsilon_K = 1 - Real.sqrt (A / (1 + A)) := by
    rw [rStar_def]
    dsimp only [A]
    field_simp [hC.ne']
  have hsub : 1 - C_K * rStar D_K C_K Upsilon_K = Real.sqrt (A / (1 + A)) := by
    linarith
  rw [hsub, Real.sq_sqrt (div_pos hA hA1).le]
  field_simp [hA.ne', hA1.ne']
  ring

/-- `rStar` is the unique solution in `[0, 1 / C_K)` to `lipK D_K C_K Upsilon_K r = 1`. -/
theorem unique_rStar {D_K C_K Upsilon_K r : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr : r ∈ Set.Ico 0 (1 / C_K)) :
    lipK D_K C_K Upsilon_K r = 1 ↔ r = rStar D_K C_K Upsilon_K := by
  have hrStar : rStar D_K C_K Upsilon_K ∈ Set.Ico 0 (1 / C_K) :=
    ⟨(rStar_pos hD hC).le, rStar_lt_inv_CK hD hC⟩
  rw [← lipK_rStar (Upsilon_K := Upsilon_K) hD hC]
  exact (strictMonoOn_lipK hD hC).injOn.eq_iff hr hrStar

/-- Any `r0 < rStar` satisfies `C_K * r0 < 1`. -/
theorem mul_lt_one_of_lt_rStar {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 < rStar D_K C_K Upsilon_K) :
    C_K * r0 < 1 :=
  (lt_div_iff₀' hC).mp (lt_trans hr0 (rStar_lt_inv_CK hD hC))

/-- For `r0 ∈ (0, rStar)`, `lipK` is strictly positive. -/
theorem lipK_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    0 < lipK D_K C_K Upsilon_K r0 := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (1 / C_K) := ⟨le_rfl, one_div_pos.mpr hC⟩
  have hr0_mem : r0 ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hr0.1.le, lt_trans hr0.2 (rStar_lt_inv_CK hD hC)⟩
  simpa [lipK_zero] using strictMonoOn_lipK hD hC h0 hr0_mem hr0.1

/-- For `r0 ∈ (0, rStar)`, the Lipschitz gain `lipK` is strictly less than `1`. -/
theorem lipK_lt_one {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    lipK D_K C_K Upsilon_K r0 < 1 := by
  have hr0_mem : r0 ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hr0.1.le, lt_trans hr0.2 (rStar_lt_inv_CK hD hC)⟩
  have hrStar_mem : rStar D_K C_K Upsilon_K ∈ Set.Ico 0 (1 / C_K) :=
    ⟨(rStar_pos hD hC).le, rStar_lt_inv_CK hD hC⟩
  rw [← lipK_rStar (Upsilon_K := Upsilon_K) hD hC]
  exact strictMonoOn_lipK hD hC hr0_mem hrStar_mem hr0.2

/-- For `r0 ∈ (0, rStar)`, the target-ball radius `rhoW` is strictly positive. -/
theorem rhoW_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    0 < rhoW D_K C_K Upsilon_K r0 := by
  rw [rhoW_def]
  exact mul_pos hr0.1 (sub_pos.mpr (lipK_lt_one hD hC hr0))

/-- For `r0 ∈ (0, rStar)`, the initial-state radius `rhoU0` is strictly positive. -/
theorem rhoU0_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    0 < rhoU0 D_K C_K Upsilon_K r0 := by
  rw [rhoU0_def]
  have hlt := lipK_lt_one hD hC hr0
  have hpos := lipK_pos hD hC hr0
  exact mul_pos hr0.1 (div_pos (sub_pos.mpr hlt) (by linarith))

/-- For `r0 ∈ (0, rStar)`, the initial-state radius `rhoU0` is strictly less than `r0`. -/
theorem rhoU0_lt_r0 {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    rhoU0 D_K C_K Upsilon_K r0 < r0 := by
  rw [rhoU0_def]
  have hpos := lipK_pos hD hC hr0
  have hdiv : (1 - lipK D_K C_K Upsilon_K r0) / (1 + lipK D_K C_K Upsilon_K r0) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  exact mul_lt_of_lt_one_right hr0.1 hdiv

/-- For `r0 ∈ (0, rStar)`, the inverse transformation Lipschitz factor `lipTInv` is positive. -/
theorem lipTInv_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    0 < lipTInv D_K C_K Upsilon_K r0 := by
  rw [lipTInv_def]
  exact one_div_pos.mpr (sub_pos.mpr (lipK_lt_one hD hC hr0))

/-- For `r0 ∈ (0, rStar)`, `1 ≤ lipTInv D_K C_K Upsilon_K r0`. -/
theorem one_le_lipTInv {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    1 ≤ lipTInv D_K C_K Upsilon_K r0 := by
  rw [lipTInv_def]
  have hlt := lipK_lt_one hD hC hr0
  have hpos := lipK_pos hD hC hr0
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)

/-- Product identity `lipTInv * rhoW = r0`. -/
theorem lipTInv_mul_rhoW {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    lipTInv D_K C_K Upsilon_K r0 * rhoW D_K C_K Upsilon_K r0 = r0 := by
  rw [lipTInv_def, rhoW_def]
  have hsub : 1 - lipK D_K C_K Upsilon_K r0 ≠ 0 :=
    (sub_pos.mpr (lipK_lt_one hD hC hr0)).ne'
  field_simp [hsub]

/-- Product identity `(1 + lipK) * rhoU0 = rhoW`. -/
theorem one_add_lipK_mul_rhoU0 {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    (1 + lipK D_K C_K Upsilon_K r0) * rhoU0 D_K C_K Upsilon_K r0 =
      rhoW D_K C_K Upsilon_K r0 := by
  rw [rhoU0_def, rhoW_def]
  have hpos := lipK_pos hD hC hr0
  have hadd : 1 + lipK D_K C_K Upsilon_K r0 ≠ 0 := by linarith
  field_simp [hadd]

/-! ### Section 2: Geometric series identities and well-posedness constants -/

/-- The sup-norm bound of the plant Volterra nonlinearity on the closed ball of radius `R`. -/
noncomputable def plantBoundMF (D_f rho_f R : ℝ) : ℝ :=
  D_f * (R ^ 2 / (rho_f - R))

/-- The sup-norm Lipschitz constant of the plant Volterra nonlinearity on the closed ball of
radius `R`. -/
noncomputable def plantLipLF (D_f rho_f R : ℝ) : ℝ :=
  D_f * (1 / (1 - R / rho_f) ^ 2 - 1)

/-- The sup-norm bound of the order-`N` truncated Volterra controller on the closed ball of
radius `R`. -/
noncomputable def truncControllerBoundBKN (D_K C_K Upsilon_K : ℝ) (N : ℕ) (R : ℝ) : ℝ :=
  D_K * Real.exp Upsilon_K * R * ∑ n ∈ Finset.Icc 2 N, (C_K * R) ^ (n - 1)

/-- The sup-norm Lipschitz constant of the order-`N` truncated Volterra controller on the
closed ball of radius `R`. -/
noncomputable def truncControllerLipKN (D_K C_K Upsilon_K : ℝ) (N : ℕ) (R : ℝ) : ℝ :=
  D_K * Real.exp Upsilon_K * ∑ n ∈ Finset.Icc 2 N, (n : ℝ) * (C_K * R) ^ (n - 1)

/-- Lower bound on the local existence time of the closed-loop system in the sup-norm. -/
noncomputable def tauLowerBound (D_f rho_f D_K C_K Upsilon_K : ℝ) (N : ℕ)
    (R u0Norm : ℝ) : ℝ :=
  min ((R - max u0Norm (truncControllerBoundBKN D_K C_K Upsilon_K N R)) /
        plantBoundMF D_f rho_f R)
    ((1 - truncControllerLipKN D_K C_K Upsilon_K N R) / (2 * plantLipLF D_f rho_f R))

/-- Definitional unfolding of `plantBoundMF`. -/
theorem plantBoundMF_def (D_f rho_f R : ℝ) :
    plantBoundMF D_f rho_f R = D_f * (R ^ 2 / (rho_f - R)) := by
  rfl

/-- Definitional unfolding of `plantLipLF`. -/
theorem plantLipLF_def (D_f rho_f R : ℝ) :
    plantLipLF D_f rho_f R = D_f * (1 / (1 - R / rho_f) ^ 2 - 1) := by
  rfl

/-- Definitional unfolding of `truncControllerBoundBKN`. -/
theorem truncControllerBoundBKN_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (R : ℝ) :
    truncControllerBoundBKN D_K C_K Upsilon_K N R =
      D_K * Real.exp Upsilon_K * R * ∑ n ∈ Finset.Icc 2 N, (C_K * R) ^ (n - 1) := by
  rfl

/-- Definitional unfolding of `truncControllerLipKN`. -/
theorem truncControllerLipKN_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (R : ℝ) :
    truncControllerLipKN D_K C_K Upsilon_K N R =
      D_K * Real.exp Upsilon_K * ∑ n ∈ Finset.Icc 2 N, (n : ℝ) * (C_K * R) ^ (n - 1) := by
  rfl

/-- Definitional unfolding of `tauLowerBound`. -/
theorem tauLowerBound_def (D_f rho_f D_K C_K Upsilon_K : ℝ) (N : ℕ) (R u0Norm : ℝ) :
    tauLowerBound D_f rho_f D_K C_K Upsilon_K N R u0Norm =
      min ((R - max u0Norm (truncControllerBoundBKN D_K C_K Upsilon_K N R)) /
            plantBoundMF D_f rho_f R)
        ((1 - truncControllerLipKN D_K C_K Upsilon_K N R) /
          (2 * plantLipLF D_f rho_f R)) := by
  rfl

/-- `HasSum` for the geometric series shifted by `N + 1`. -/
theorem hasSum_geom_from_succ {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    HasSum (fun n : ℕ ↦ y ^ (n + (N + 1))) (y ^ (N + 1) / (1 - y)) := by
  have h := (hasSum_geometric_of_lt_one hy0 hy1).mul_right (y ^ (N + 1))
  simp_rw [← pow_add, inv_mul_eq_div] at h
  exact h

/-- Summability of the geometric series starting at `N + 1`. -/
theorem summable_geom_from_succ {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    Summable (fun n : ℕ ↦ y ^ (n + N + 1)) :=
  (hasSum_geom_from_succ hy0 hy1 N).summable

/-- Sum of the geometric series starting at `N + 1`. -/
theorem tsum_geom_from_succ {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    (∑' n : ℕ, y ^ (n + (N + 1))) = y ^ (N + 1) / (1 - y) :=
  (hasSum_geom_from_succ hy0 hy1 N).tsum_eq

/-- Summability of the geometric series starting at index `2`. -/
theorem summable_geom_from_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun n : ℕ ↦ y ^ (n + 2)) :=
  summable_geom_from_succ hy0 hy1 1

/-- Sum of the geometric series starting at index `2`. -/
theorem tsum_geom_from_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∑' n : ℕ, y ^ (n + 2)) = y ^ 2 / (1 - y) :=
  tsum_geom_from_succ hy0 hy1 1

/-- `HasSum` for the differentiated geometric series starting at index `2`. -/
theorem hasSum_deriv_geom_from_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * y ^ (n + 1)) (y * (2 - y) / (1 - y) ^ 2) := by
  have hnorm : ‖y‖ < 1 := by
    rw [Real.norm_of_nonneg hy0]
    exact hy1
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right y
  have h2 := (hasSum_geometric_of_lt_one hy0 hy1).mul_left (2 * y)
  have hadd := h1.add h2
  have hfun :
      (fun n : ℕ ↦ (n : ℝ) * y ^ n * y + 2 * y * y ^ n) =
        fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * y ^ (n + 1) := by
    ext n
    push_cast
    rw [pow_succ]
    ring
  have hval :
      y / (1 - y) ^ 2 * y + 2 * y * (1 - y)⁻¹ = y * (2 - y) / (1 - y) ^ 2 := by
    have hsub : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
    field_simp [hsub]
    ring
  rwa [hfun, hval] at hadd

/-- Summability of the differentiated geometric series starting at index `2`. -/
theorem summable_deriv_geom_from_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * y ^ (n + 1)) :=
  (hasSum_deriv_geom_from_two hy0 hy1).summable

/-- Sum of the differentiated geometric series starting at index `2`. -/
theorem tsum_deriv_geom_from_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * y ^ (n + 1)) = y * (2 - y) / (1 - y) ^ 2 :=
  (hasSum_deriv_geom_from_two hy0 hy1).tsum_eq

/-- Alternative form `(1 - y)⁻² - 1` for the differentiated geometric series starting at `2`. -/
theorem tsum_deriv_geom_from_two_eq_sub_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * y ^ (n + 1)) = 1 / (1 - y) ^ 2 - 1 := by
  rw [tsum_deriv_geom_from_two hy0 hy1]
  have hsub : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  field_simp [hsub]
  ring

/-- A finite partial sum over `Finset.Icc 2 N` of a nonnegative summable series is bounded by
the infinite sum starting at index `2`. -/
theorem sum_Icc_le_tsum_from_two {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f (n + 2))
    (hsum : Summable (fun n ↦ f (n + 2))) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, f n ≤ ∑' n : ℕ, f (n + 2) := by
  have hEq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  rw [hEq, Finset.sum_Ico_eq_sum_range]
  simp_rw [add_comm 2]
  exact hsum.sum_le_tsum (Finset.range (N + 1 - 2)) (fun k _ ↦ hf k)

/-- Nonnegativity of `truncControllerBoundBKN` for `R ≥ 0`. -/
theorem truncControllerBoundBKN_nonneg {D_K C_K Upsilon_K R : ℝ} (hD : 0 ≤ D_K)
    (hC : 0 ≤ C_K) (hR : 0 ≤ R) (N : ℕ) :
    0 ≤ truncControllerBoundBKN D_K C_K Upsilon_K N R := by
  rw [truncControllerBoundBKN_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg hD (Real.exp_nonneg Upsilon_K)) hR) ?_
  exact Finset.sum_nonneg (fun n _ ↦ pow_nonneg (mul_nonneg hC hR) (n - 1))

/-- Nonnegativity of `truncControllerLipKN` for `R ≥ 0`. -/
theorem truncControllerLipKN_nonneg {D_K C_K Upsilon_K R : ℝ} (hD : 0 ≤ D_K)
    (hC : 0 ≤ C_K) (hR : 0 ≤ R) (N : ℕ) :
    0 ≤ truncControllerLipKN D_K C_K Upsilon_K N R := by
  rw [truncControllerLipKN_def]
  refine mul_nonneg (mul_nonneg hD (Real.exp_nonneg Upsilon_K)) ?_
  exact Finset.sum_nonneg (fun n _ ↦
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (mul_nonneg hC hR) (n - 1)))

/-- The Lipschitz constant of the truncated controller `K_N` is bounded by `lipK`. -/
theorem truncControllerLipKN_le_lipK {D_K C_K Upsilon_K R : ℝ} {N : ℕ}
    (hD : 0 < D_K) (hC : 0 < C_K) (hR : R ∈ Set.Ico 0 (1 / C_K)) :
    truncControllerLipKN D_K C_K Upsilon_K N R ≤ lipK D_K C_K Upsilon_K R := by
  have hy0 : 0 ≤ C_K * R := mul_nonneg hC.le hR.1
  have hy1 : C_K * R < 1 := (lt_div_iff₀' hC).mp hR.2
  rw [truncControllerLipKN_def, lipK_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD.le (Real.exp_nonneg Upsilon_K))
  rw [← tsum_deriv_geom_from_two hy0 hy1]
  exact sum_Icc_le_tsum_from_two (f := fun n : ℕ ↦ (n : ℝ) * (C_K * R) ^ (n - 1))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg (n + 2)) (pow_nonneg hy0 (n + 1)))
    (summable_deriv_geom_from_two hy0 hy1) N

/-- The bound `B_{K_N}(R)` of the truncated controller is at most `R * lipK(R)`. -/
theorem truncControllerBoundBKN_le_mul_lipK {D_K C_K Upsilon_K R : ℝ} {N : ℕ}
    (hD : 0 < D_K) (hC : 0 < C_K) (hR : R ∈ Set.Ico 0 (1 / C_K)) :
    truncControllerBoundBKN D_K C_K Upsilon_K N R ≤ R * lipK D_K C_K Upsilon_K R := by
  have hy0 : 0 ≤ C_K * R := mul_nonneg hC.le hR.1
  have hle_lip :
      truncControllerBoundBKN D_K C_K Upsilon_K N R ≤
        R * truncControllerLipKN D_K C_K Upsilon_K N R := by
    rw [truncControllerBoundBKN_def, truncControllerLipKN_def]
    calc
      D_K * Real.exp Upsilon_K * R * ∑ n ∈ Finset.Icc 2 N, (C_K * R) ^ (n - 1)
        = R * (D_K * Real.exp Upsilon_K * ∑ n ∈ Finset.Icc 2 N, 1 * (C_K * R) ^ (n - 1)) := by
          simp only [one_mul]
          ring
      _ ≤ R * (D_K * Real.exp Upsilon_K *
            ∑ n ∈ Finset.Icc 2 N, (n : ℝ) * (C_K * R) ^ (n - 1)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_)
              (mul_nonneg hD.le (Real.exp_nonneg Upsilon_K))) hR.1
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hn).1
          exact mul_le_mul_of_nonneg_right hn1 (pow_nonneg hy0 (n - 1))
  exact le_trans hle_lip
    (mul_le_mul_of_nonneg_left (truncControllerLipKN_le_lipK hD hC hR) hR.1)

/-- Positivity of the plant bound `M_F(R)` for `R ∈ (0, rho_f)`. -/
theorem plantBoundMF_pos {D_f rho_f R : ℝ} (hDf : 0 < D_f) (hR : R ∈ Set.Ioo 0 rho_f) :
    0 < plantBoundMF D_f rho_f R := by
  rw [plantBoundMF_def]
  exact mul_pos hDf (div_pos (sq_pos_of_pos hR.1) (sub_pos.mpr hR.2))

/-- Positivity of the plant Lipschitz constant `L_F(R)` for `R ∈ (0, rho_f)`. -/
theorem plantLipLF_pos {D_f rho_f R : ℝ} (hDf : 0 < D_f) (hR : R ∈ Set.Ioo 0 rho_f) :
    0 < plantLipLF D_f rho_f R := by
  rw [plantLipLF_def]
  have hrho : 0 < rho_f := lt_trans hR.1 hR.2
  have hdiv_pos : 0 < R / rho_f := div_pos hR.1 hrho
  have hdiv_lt : R / rho_f < 1 := (div_lt_one hrho).mpr hR.2
  have hsub_pos : 0 < 1 - R / rho_f := sub_pos.mpr hdiv_lt
  have hsub_lt : 1 - R / rho_f < 1 := by linarith
  have hsq_lt : (1 - R / rho_f) ^ 2 < 1 := by
    nlinarith
  have hone_lt : 1 < 1 / (1 - R / rho_f) ^ 2 :=
    (lt_div_iff₀ (sq_pos_of_pos hsub_pos)).mpr (by linarith)
  exact mul_pos hDf (sub_pos.mpr hone_lt)

/-- Positivity of the sup-norm local existence time lower bound `tauLowerBound`. -/
theorem tauLowerBound_pos {D_f rho_f D_K C_K Upsilon_K R u0Norm : ℝ} {N : ℕ}
    (hDf : 0 < D_f) (hD : 0 < D_K) (hC : 0 < C_K)
    (hR : R ∈ Set.Ioo 0 (rBar D_K C_K Upsilon_K rho_f)) (hu0 : u0Norm < R) :
    0 < tauLowerBound D_f rho_f D_K C_K Upsilon_K N R u0Norm := by
  have hR_star : R ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) :=
    mem_Ioo_rStar_of_mem_Ioo_rBar hR
  have hR_rho : R ∈ Set.Ioo 0 rho_f := ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
  have hR_Ico : R ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hR.1.le, lt_trans hR_star.2 (rStar_lt_inv_CK hD hC)⟩
  have hlip_lt : lipK D_K C_K Upsilon_K R < 1 := lipK_lt_one hD hC hR_star
  have hKN_lt : truncControllerLipKN D_K C_K Upsilon_K N R < 1 :=
    lt_of_le_of_lt (truncControllerLipKN_le_lipK hD hC hR_Ico) hlip_lt
  have hBKN_lt : truncControllerBoundBKN D_K C_K Upsilon_K N R < R :=
    lt_of_le_of_lt (truncControllerBoundBKN_le_mul_lipK hD hC hR_Ico)
      (mul_lt_of_lt_one_right hR.1 hlip_lt)
  have hmax_lt : max u0Norm (truncControllerBoundBKN D_K C_K Upsilon_K N R) < R :=
    max_lt hu0 hBKN_lt
  rw [tauLowerBound_def]
  refine lt_min ?_ ?_
  · exact div_pos (sub_pos.mpr hmax_lt) (plantBoundMF_pos hDf hR_rho)
  · exact div_pos (sub_pos.mpr hKN_lt) (mul_pos zero_lt_two (plantLipLF_pos hDf hR_rho))

/-! ### Section 3: $L^2$ constants and comparison with sup-norm constants -/

/-- Partially symmetrized $L^2$ Lipschitz constant of the Volterra operator `K`. -/
noncomputable def lipK2 (D_K C_K Upsilon_K r : ℝ) : ℝ :=
  lipK D_K (Real.sqrt 2 * C_K) Upsilon_K r

/-- Partially symmetrized $L^2$ Lipschitz constant of the truncated Volterra operator `K_N`. -/
noncomputable def lipKN2 (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  truncControllerLipKN D_K (Real.sqrt 2 * C_K) Upsilon_K N r

/-- Critical radius in `(0, 1 / (√2 * C_K))` at which `lipK2` equals `1`. -/
noncomputable def r2Star (D_K C_K Upsilon_K : ℝ) : ℝ :=
  rStar D_K (Real.sqrt 2 * C_K) Upsilon_K

/-- Admissible $L^2$ state-ball radius bound `min(r2Star, rho_f / 2)`. -/
noncomputable def rBar2 (D_K C_K Upsilon_K rho_f : ℝ) : ℝ :=
  min (r2Star D_K C_K Upsilon_K) (rho_f / 2)

/-- Target-ball radius in $L^2$ corresponding to state-ball radius `r0`. -/
noncomputable def rhoW2 (D_K C_K Upsilon_K r0 : ℝ) : ℝ :=
  r0 * (1 - lipK2 D_K C_K Upsilon_K r0)

/-- Lipschitz constant of the local $L^2$ inverse of the truncated transformation `T_N`. -/
noncomputable def lipTInv2 (D_K C_K Upsilon_K r0 : ℝ) : ℝ :=
  1 / (1 - lipK2 D_K C_K Upsilon_K r0)

/-- Admissible initial-state $L^2$-norm radius at truncation order `N` and state radius `r0`. -/
noncomputable def rhoU02 (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : ℝ :=
  (rhoW2 D_K C_K Upsilon_K r0 - 2 * epsN D_K C_K Upsilon_K N r0) /
    (1 + lipK2 D_K C_K Upsilon_K r0)

/-- Partially symmetrized $L^2$ Lipschitz constant of the plant nonlinearity `F`. -/
noncomputable def plantLipLF2 (D_f rho_f R : ℝ) : ℝ :=
  plantLipLF D_f (rho_f / 2) R

/-- Lower bound on the local existence time of the closed-loop system in $L^2$. -/
noncomputable def tauLowerBoundL2 (D_f rho_f D_K C_K Upsilon_K : ℝ) (N : ℕ)
    (R u0Norm : ℝ) : ℝ :=
  min 1
    (min (((R - u0Norm) /
          (truncControllerBoundBKN D_K C_K Upsilon_K N R + plantBoundMF D_f rho_f R)) ^ 2)
      ((1 - lipKN2 D_K C_K Upsilon_K N R) / (2 * plantLipLF2 D_f rho_f R)))

/-- Definitional unfolding of `lipK2`. -/
theorem lipK2_def (D_K C_K Upsilon_K r : ℝ) :
    lipK2 D_K C_K Upsilon_K r = lipK D_K (Real.sqrt 2 * C_K) Upsilon_K r := by
  rfl

/-- Explicit rational formula for `lipK2`. -/
theorem lipK2_eq_formula (D_K C_K Upsilon_K r : ℝ) :
    lipK2 D_K C_K Upsilon_K r =
      D_K * Real.exp Upsilon_K *
        (Real.sqrt 2 * C_K * r * (2 - Real.sqrt 2 * C_K * r) /
          (1 - Real.sqrt 2 * C_K * r) ^ 2) := by
  rfl

/-- Definitional unfolding of `lipKN2`. -/
theorem lipKN2_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r : ℝ) :
    lipKN2 D_K C_K Upsilon_K N r =
      truncControllerLipKN D_K (Real.sqrt 2 * C_K) Upsilon_K N r := by
  rfl

/-- Definitional unfolding of `r2Star`. -/
theorem r2Star_def (D_K C_K Upsilon_K : ℝ) :
    r2Star D_K C_K Upsilon_K = rStar D_K (Real.sqrt 2 * C_K) Upsilon_K := by
  rfl

/-- Definitional unfolding of `rBar2`. -/
theorem rBar2_def (D_K C_K Upsilon_K rho_f : ℝ) :
    rBar2 D_K C_K Upsilon_K rho_f = min (r2Star D_K C_K Upsilon_K) (rho_f / 2) := by
  rfl

/-- Definitional unfolding of `rhoW2`. -/
theorem rhoW2_def (D_K C_K Upsilon_K r0 : ℝ) :
    rhoW2 D_K C_K Upsilon_K r0 = r0 * (1 - lipK2 D_K C_K Upsilon_K r0) := by
  rfl

/-- Definitional unfolding of `lipTInv2`. -/
theorem lipTInv2_def (D_K C_K Upsilon_K r0 : ℝ) :
    lipTInv2 D_K C_K Upsilon_K r0 = 1 / (1 - lipK2 D_K C_K Upsilon_K r0) := by
  rfl

/-- Definitional unfolding of `rhoU02`. -/
theorem rhoU02_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    rhoU02 D_K C_K Upsilon_K N r0 =
      (rhoW2 D_K C_K Upsilon_K r0 - 2 * epsN D_K C_K Upsilon_K N r0) /
        (1 + lipK2 D_K C_K Upsilon_K r0) := by
  rfl

/-- Definitional unfolding of `plantLipLF2`. -/
theorem plantLipLF2_def (D_f rho_f R : ℝ) :
    plantLipLF2 D_f rho_f R = plantLipLF D_f (rho_f / 2) R := by
  rfl

/-- Explicit rational formula for `plantLipLF2`. -/
theorem plantLipLF2_eq_formula (D_f rho_f R : ℝ) :
    plantLipLF2 D_f rho_f R = D_f * (1 / (1 - 2 * R / rho_f) ^ 2 - 1) := by
  rw [plantLipLF2_def, plantLipLF_def]
  have h : R / (rho_f / 2) = 2 * R / rho_f := by ring
  rw [h]

/-- Definitional unfolding of `tauLowerBoundL2`. -/
theorem tauLowerBoundL2_def (D_f rho_f D_K C_K Upsilon_K : ℝ) (N : ℕ) (R u0Norm : ℝ) :
    tauLowerBoundL2 D_f rho_f D_K C_K Upsilon_K N R u0Norm =
      min 1
        (min (((R - u0Norm) /
              (truncControllerBoundBKN D_K C_K Upsilon_K N R +
                plantBoundMF D_f rho_f R)) ^ 2)
          ((1 - lipKN2 D_K C_K Upsilon_K N R) / (2 * plantLipLF2 D_f rho_f R))) := by
  rfl

/-- The $L^2$ critical radius `r2Star` is strictly positive. -/
theorem r2Star_pos {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    0 < r2Star D_K C_K Upsilon_K :=
  rStar_pos hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC)

/-- `r2Star` is strictly less than `1 / (√2 * C_K)`. -/
theorem r2Star_lt_inv_sqrt_two_CK {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    r2Star D_K C_K Upsilon_K < 1 / (Real.sqrt 2 * C_K) :=
  rStar_lt_inv_CK hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC)

/-- The $L^2$ admissible radius `rBar2` is strictly positive. -/
theorem rBar2_pos {D_K C_K Upsilon_K rho_f : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hrho : 0 < rho_f) :
    0 < rBar2 D_K C_K Upsilon_K rho_f :=
  lt_min (r2Star_pos hD hC) (half_pos hrho)

/-- `r2Star ≤ rStar`. -/
theorem r2Star_le_rStar {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    r2Star D_K C_K Upsilon_K ≤ rStar D_K C_K Upsilon_K := by
  rw [r2Star_def, rStar_def, rStar_def]
  have hpos : 0 < rStar D_K C_K Upsilon_K := rStar_pos hD hC
  rw [rStar_def] at hpos
  have hsub_pos :
      0 < 1 - Real.sqrt (D_K * Real.exp Upsilon_K / (1 + D_K * Real.exp Upsilon_K)) :=
    pos_of_mul_pos_right hpos (one_div_nonneg.mpr hC.le)
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hinv : 1 / (Real.sqrt 2 * C_K) ≤ 1 / C_K :=
    one_div_le_one_div_of_le hC (le_mul_of_one_le_left hC.le hsqrt2)
  exact mul_le_mul_of_nonneg_right hinv hsub_pos.le

/-- `rBar2 ≤ rBar`. -/
theorem rBar2_le_rBar {D_K C_K Upsilon_K rho_f : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hrho : 0 < rho_f) :
    rBar2 D_K C_K Upsilon_K rho_f ≤ rBar D_K C_K Upsilon_K rho_f :=
  min_le_min (r2Star_le_rStar hD hC) (half_le_self hrho.le)

/-- `lipK r ≤ lipK2 r` on `[0, 1 / (√2 * C_K))`. -/
theorem lipK_le_lipK2 {D_K C_K Upsilon_K r : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr : r ∈ Set.Ico 0 (1 / (Real.sqrt 2 * C_K))) :
    lipK D_K C_K Upsilon_K r ≤ lipK2 D_K C_K Upsilon_K r := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hinv : 1 / (Real.sqrt 2 * C_K) ≤ 1 / C_K :=
    one_div_le_one_div_of_le hC (le_mul_of_one_le_left hC.le hsqrt2)
  have hr_mem : r ∈ Set.Ico 0 (1 / C_K) := ⟨hr.1, lt_of_lt_of_le hr.2 hinv⟩
  have hsqrt_r_mem : Real.sqrt 2 * r ∈ Set.Ico 0 (1 / C_K) := by
    refine ⟨mul_nonneg hsqrt2_pos.le hr.1, ?_⟩
    have hlt : Real.sqrt 2 * C_K * r < 1 :=
      (lt_div_iff₀' (mul_pos hsqrt2_pos hC)).mp hr.2
    refine (lt_div_iff₀' hC).mpr ?_
    linarith
  have hrew : lipK2 D_K C_K Upsilon_K r = lipK D_K C_K Upsilon_K (Real.sqrt 2 * r) := by
    simp only [lipK2_def, lipK_def]
    ring_nf
  rw [hrew]
  exact (strictMonoOn_lipK hD hC).monotoneOn hr_mem hsqrt_r_mem
    (le_mul_of_one_le_left hr.1 hsqrt2)

/-- `lipKN2 N r ≤ lipK2 r` on `[0, 1 / (√2 * C_K))`. -/
theorem lipKN2_le_lipK2 {D_K C_K Upsilon_K r : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr : r ∈ Set.Ico 0 (1 / (Real.sqrt 2 * C_K))) :
    lipKN2 D_K C_K Upsilon_K N r ≤ lipK2 D_K C_K Upsilon_K r :=
  truncControllerLipKN_le_lipK hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC) hr

/-- For `r0 ∈ (0, r2Star)`, `lipK2 r0 < 1`. -/
theorem lipK2_lt_one {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    lipK2 D_K C_K Upsilon_K r0 < 1 :=
  lipK_lt_one hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC) hr0

/-- For `r0 ∈ (0, r2Star)`, `0 < lipK2 r0`. -/
theorem lipK2_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    0 < lipK2 D_K C_K Upsilon_K r0 :=
  lipK_pos hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC) hr0

/-- For `r0 ∈ (0, r2Star)`, `0 < rhoW2 r0`. -/
theorem rhoW2_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    0 < rhoW2 D_K C_K Upsilon_K r0 :=
  rhoW_pos hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC) hr0

/-- For `r0 ∈ (0, r2Star)`, `0 < lipTInv2 r0`. -/
theorem lipTInv2_pos {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    0 < lipTInv2 D_K C_K Upsilon_K r0 :=
  lipTInv_pos hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC) hr0

/-- Product identity `lipTInv2 * rhoW2 = r0`. -/
theorem lipTInv2_mul_rhoW2 {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    lipTInv2 D_K C_K Upsilon_K r0 * rhoW2 D_K C_K Upsilon_K r0 = r0 :=
  lipTInv_mul_rhoW hD (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC) hr0

/-- For `r0 ∈ (0, r2Star)`, `lipTInv r0 ≤ lipTInv2 r0`. -/
theorem lipTInv_le_lipTInv2 {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    lipTInv D_K C_K Upsilon_K r0 ≤ lipTInv2 D_K C_K Upsilon_K r0 := by
  have hr0_mem : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * C_K)) :=
    ⟨hr0.1.le, lt_trans hr0.2 (r2Star_lt_inv_sqrt_two_CK hD hC)⟩
  have hle := lipK_le_lipK2 (Upsilon_K := Upsilon_K) hD hC hr0_mem
  have hlt2 := lipK2_lt_one hD hC hr0
  rw [lipTInv_def, lipTInv2_def]
  exact one_div_le_one_div_of_le (sub_pos.mpr hlt2) (sub_le_sub_left hle 1)

/-- Positivity of `rhoU02` under the $L^2$ residual condition `2 * epsN < rhoW2`. -/
theorem rhoU02_pos {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) :
    0 < rhoU02 D_K C_K Upsilon_K N r0 := by
  rw [rhoU02_def]
  have hpos := lipK2_pos hD hC hr0
  exact div_pos (sub_pos.mpr hresid) (by linarith)

/-- `rhoU02 < r0` for `r0 ∈ (0, r2Star)`. -/
theorem rhoU02_lt_r0 {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    rhoU02 D_K C_K Upsilon_K N r0 < r0 := by
  have hr0_star : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) :=
    ⟨hr0.1, lt_of_lt_of_le hr0.2 (r2Star_le_rStar hD hC)⟩
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hr0.1.le, lt_trans hr0_star.2 (rStar_lt_inv_CK hD hC)⟩
  have heps : 0 ≤ epsN D_K C_K Upsilon_K N r0 := epsN_nonneg hD hC hr0_Ico
  have hpos2 : 0 < lipK2 D_K C_K Upsilon_K r0 := lipK2_pos hD hC hr0
  rw [rhoU02_def, rhoW2_def]
  refine (div_lt_iff₀ (by linarith)).mpr ?_
  nlinarith [hr0.1]

/-- Positivity of the $L^2$ local existence time lower bound `tauLowerBoundL2`. -/
theorem tauLowerBoundL2_pos {D_f rho_f D_K C_K Upsilon_K R u0Norm : ℝ} {N : ℕ}
    (hDf : 0 < D_f) (hD : 0 < D_K) (hC : 0 < C_K)
    (hR : R ∈ Set.Ioo 0 (rBar2 D_K C_K Upsilon_K rho_f)) (hu0 : u0Norm < R) :
    0 < tauLowerBoundL2 D_f rho_f D_K C_K Upsilon_K N R u0Norm := by
  have hR_2star : R ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K) :=
    ⟨hR.1, lt_of_lt_of_le hR.2 (min_le_left _ _)⟩
  have hR_half_rho : R ∈ Set.Ioo 0 (rho_f / 2) :=
    ⟨hR.1, lt_of_lt_of_le hR.2 (min_le_right _ _)⟩
  have hrho_pos : 0 < rho_f := by linarith [hR_half_rho.1, hR_half_rho.2]
  have hR_rho : R ∈ Set.Ioo 0 rho_f := ⟨hR.1, by linarith [hR_half_rho.2]⟩
  have hR_Ico2 : R ∈ Set.Ico 0 (1 / (Real.sqrt 2 * C_K)) :=
    ⟨hR.1.le, lt_trans hR_2star.2 (r2Star_lt_inv_sqrt_two_CK hD hC)⟩
  have hKN2_lt : lipKN2 D_K C_K Upsilon_K N R < 1 :=
    lt_of_le_of_lt (lipKN2_le_lipK2 hD hC hR_Ico2) (lipK2_lt_one hD hC hR_2star)
  have hBKN_nonneg : 0 ≤ truncControllerBoundBKN D_K C_K Upsilon_K N R :=
    truncControllerBoundBKN_nonneg hD.le hC.le hR.1.le N
  have hMF_pos : 0 < plantBoundMF D_f rho_f R := plantBoundMF_pos hDf hR_rho
  have hLF2_pos : 0 < plantLipLF2 D_f rho_f R := plantLipLF_pos hDf hR_half_rho
  rw [tauLowerBoundL2_def]
  refine lt_min zero_lt_one (lt_min ?_ ?_)
  · exact sq_pos_of_pos (div_pos (sub_pos.mpr hu0) (by linarith))
  · exact div_pos (sub_pos.mpr hKN2_lt) (mul_pos zero_lt_two hLF2_pos)

/-! ### Section 4: Geometric decay in $N$ and class-$\mathcal{KL}$ stability envelopes -/

/-- Continuity of `epsN` on `[0, 1 / C_K)`. -/
theorem continuousOn_epsN {D_K C_K Upsilon_K : ℝ} (hC : 0 < C_K) (N : ℕ) :
    ContinuousOn (epsN D_K C_K Upsilon_K N) (Set.Ico 0 (1 / C_K)) := by
  rw [ show epsN D_K C_K Upsilon_K N =
      fun r ↦ (D_K * Real.exp Upsilon_K / C_K) * ((C_K * r) ^ (N + 1) / (1 - C_K * r)) by
    ext r; rfl ]
  refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
  · exact ((continuous_const.mul continuous_id).pow (N + 1)).continuousOn
  · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  · intro r hr
    have hCr : C_K * r < 1 := (lt_div_iff₀' hC).mp hr.2
    exact (sub_pos.mpr hCr).ne'

/-- Strict monotonicity of `r ↦ epsN D_K C_K Upsilon_K N r / r` on `(0, 1 / C_K)` for `N ≥ 1`. -/
theorem strictMonoOn_epsN_div_self {D_K C_K Upsilon_K : ℝ} {N : ℕ}
    (hD : 0 < D_K) (hC : 0 < C_K) (hN : 1 ≤ N) :
    StrictMonoOn (fun r ↦ epsN D_K C_K Upsilon_K N r / r) (Set.Ioo 0 (1 / C_K)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  have hrew : ∀ r : ℝ, r ≠ 0 →
      epsN D_K C_K Upsilon_K N r / r =
        D_K * Real.exp Upsilon_K * ((C_K * r) ^ N / (1 - C_K * r)) := by
    intro r hr
    rw [epsN_def, pow_succ]
    have hCne : C_K ≠ 0 := hC.ne'
    field_simp [hr, hCne]
  rw [hrew r₁ hr₁.1.ne', hrew r₂ hr₂.1.ne']
  have hCr₁_pos : 0 < C_K * r₁ := mul_pos hC hr₁.1
  have hCr_lt : C_K * r₁ < C_K * r₂ := mul_lt_mul_of_pos_left hlt hC
  have hCr₂_lt : C_K * r₂ < 1 := (lt_div_iff₀' hC).mp hr₂.2
  have hsub₂ : 0 < 1 - C_K * r₂ := sub_pos.mpr hCr₂_lt
  have hsub_lt : 1 - C_K * r₂ < 1 - C_K * r₁ := sub_lt_sub_left hCr_lt 1
  have hsub₁ : 0 < 1 - C_K * r₁ := lt_trans hsub₂ hsub_lt
  have hpow_lt : (C_K * r₁) ^ N < (C_K * r₂) ^ N :=
    pow_lt_pow_left₀ hCr_lt hCr₁_pos.le (Nat.ne_of_gt hN)
  have hpow₂_pos : 0 < (C_K * r₂) ^ N := pow_pos (lt_trans hCr₁_pos hCr_lt) N
  have hdiv_lt : (C_K * r₁) ^ N / (1 - C_K * r₁) < (C_K * r₂) ^ N / (1 - C_K * r₂) :=
    lt_trans (div_lt_div_of_pos_right hpow_lt hsub₁)
      (div_lt_div_of_pos_left hpow₂_pos hsub₂ hsub_lt)
  exact mul_lt_mul_of_pos_left hdiv_lt (mul_pos hD (Real.exp_pos Upsilon_K))

/-- Upper bound `epsN r ≤ (epsN r0 / r0) * r` for `r ∈ [0, r0]` and `N ≥ 1`. -/
theorem epsN_le_div_mul {D_K C_K Upsilon_K r0 r : ℝ} {N : ℕ}
    (hD : 0 < D_K) (hC : 0 < C_K) (hN : 1 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0 (1 / C_K)) (hr : r ∈ Set.Icc 0 r0) :
    epsN D_K C_K Upsilon_K N r ≤ (epsN D_K C_K Upsilon_K N r0 / r0) * r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp
  · have hr_mem : r ∈ Set.Ioo 0 (1 / C_K) := ⟨hr_pos, lt_of_le_of_lt hr.2 hr0.2⟩
    have hle := (strictMonoOn_epsN_div_self (Upsilon_K := Upsilon_K) hD hC hN).monotoneOn
      hr_mem hr0 hr.2
    exact (div_le_iff₀ hr_pos).mp hle

/-- As the truncation order `N` tends to infinity, the truncation residual `epsN` converges
to `0` for every radius `r0 ∈ [0, 1 / C_K)`. -/
theorem tendsto_epsN_atTop_zero {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ico 0 (1 / C_K)) :
    Filter.Tendsto (fun N : ℕ ↦ epsN D_K C_K Upsilon_K N r0) Filter.atTop (nhds 0) := by
  have hCr0 : 0 ≤ C_K * r0 := mul_nonneg hC.le hr0.1
  have hCr1 : C_K * r0 < 1 := (lt_div_iff₀' hC).mp hr0.2
  have hupper :
      Filter.Tendsto
        (fun N : ℕ ↦
          ((D_K * Real.exp Upsilon_K / C_K) * ((C_K * r0) / (1 - C_K * r0))) *
            (C_K * r0) ^ N)
        Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hCr0 hCr1).const_mul
        ((D_K * Real.exp Upsilon_K / C_K) * ((C_K * r0) / (1 - C_K * r0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun N ↦ epsN_nonneg hD hC hr0) (fun N ↦ le_of_eq ?_)
  rw [epsN_def, pow_succ]
  ring

/-- For every `r0 ∈ (0, rStar)`, there exists a truncation order `N ≥ 2` satisfying the
sup-norm small-residual condition `epsN < rhoW`. -/
theorem exists_N_epsN_lt_rhoW {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) :
    ∃ N ≥ 2, epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0 := by
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hr0.1.le, lt_trans hr0.2 (rStar_lt_inv_CK hD hC)⟩
  have hlim := tendsto_epsN_atTop_zero (Upsilon_K := Upsilon_K) hD hC hr0_Ico
  have hev : ∀ᶠ N in Filter.atTop, epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0 :=
    (tendsto_order.mp hlim).2 _ (rhoW_pos hD hC hr0)
  exact ((Filter.eventually_ge_atTop 2).and hev).exists

/-- For every `r0 ∈ (0, r2Star)`, there exists a truncation order `N ≥ 2` satisfying the
$L^2$ small-residual condition `2 * epsN < rhoW2`. -/
theorem exists_N_two_mul_epsN_lt_rhoW2 {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) :
    ∃ N ≥ 2, 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0 := by
  have hr0_star : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) :=
    ⟨hr0.1, lt_of_lt_of_le hr0.2 (r2Star_le_rStar hD hC)⟩
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hr0.1.le, lt_trans hr0_star.2 (rStar_lt_inv_CK hD hC)⟩
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 2 * epsN D_K C_K Upsilon_K N r0)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_epsN_atTop_zero (Upsilon_K := Upsilon_K) hD hC hr0_Ico).const_mul 2
  have hev :
      ∀ᶠ N in Filter.atTop, 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0 :=
    (tendsto_order.mp hlim).2 _ (rhoW2_pos hD hC hr0)
  exact ((Filter.eventually_ge_atTop 2).and hev).exists

/-- A function `γ : ℝ → ℝ` is of class $\mathcal{K}$ on `[0, a)` if it is continuous and
strictly increasing on `[0, a)` and vanishes at `0`. -/
def IsClassK (a : ℝ) (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Set.Ico 0 a) ∧ StrictMonoOn γ (Set.Ico 0 a) ∧ γ 0 = 0

/-- Definitional unfolding of `IsClassK`. -/
theorem isClassK_def (a : ℝ) (γ : ℝ → ℝ) :
    IsClassK a γ =
      (ContinuousOn γ (Set.Ico 0 a) ∧ StrictMonoOn γ (Set.Ico 0 a) ∧ γ 0 = 0) := by
  rfl

/-- Characterization of `IsClassK`. -/
@[simp, grind =]
theorem isClassK_iff (a : ℝ) (γ : ℝ → ℝ) :
    IsClassK a γ ↔
      ContinuousOn γ (Set.Ico 0 a) ∧ StrictMonoOn γ (Set.Ico 0 a) ∧ γ 0 = 0 := by
  rfl

/-- A function `β : ℝ → ℝ → ℝ` is of class $\mathcal{KL}$ on `[0, a) × [0, ∞)` if `s ↦ β s t`
is of class $\mathcal{K}$ on `[0, a)` for every `t ≥ 0`, and `t ↦ β s t` is continuous and
strictly decreasing on `[0, ∞)` and converges to `0` as `t → ∞` for every `s ∈ (0, a)`. -/
def IsClassKL (a : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, IsClassK a (fun s ↦ β s t)) ∧
    ∀ s ∈ Set.Ioo 0 a,
      ContinuousOn (fun t ↦ β s t) (Set.Ici 0) ∧
        StrictAntiOn (fun t ↦ β s t) (Set.Ici 0) ∧
          Filter.Tendsto (fun t ↦ β s t) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsClassKL`. -/
theorem isClassKL_def (a : ℝ) (β : ℝ → ℝ → ℝ) :
    IsClassKL a β =
      ((∀ t ≥ 0, IsClassK a (fun s ↦ β s t)) ∧
        ∀ s ∈ Set.Ioo 0 a,
          ContinuousOn (fun t ↦ β s t) (Set.Ici 0) ∧
            StrictAntiOn (fun t ↦ β s t) (Set.Ici 0) ∧
              Filter.Tendsto (fun t ↦ β s t) Filter.atTop (nhds 0)) := by
  rfl

/-- Characterization of `IsClassKL`. -/
@[simp, grind =]
theorem isClassKL_iff (a : ℝ) (β : ℝ → ℝ → ℝ) :
    IsClassKL a β ↔
      (∀ t ≥ 0, IsClassK a (fun s ↦ β s t)) ∧
        ∀ s ∈ Set.Ioo 0 a,
          ContinuousOn (fun t ↦ β s t) (Set.Ici 0) ∧
            StrictAntiOn (fun t ↦ β s t) (Set.Ici 0) ∧
              Filter.Tendsto (fun t ↦ β s t) Filter.atTop (nhds 0) := by
  rfl

/-- Piecewise-linear interpolation of a sequence `f : ℕ → ℝ` on `[0, ∞)`. -/
noncomputable def seqInterp (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  let t' := max t 0
  let k := ⌊t'⌋₊
  let θ := t' - (k : ℝ)
  (1 - θ) * f k + θ * f (k + 1)

/-- Definitional value of `seqInterp` at a natural number. -/
theorem seqInterp_nat (f : ℕ → ℝ) (m : ℕ) : seqInterp f (m : ℝ) = f m := by
  simp [seqInterp]

/-- Explicit affine formula for `seqInterp` on `[m, m + 1]`. -/
theorem seqInterp_eq_on_Icc (f : ℕ → ℝ) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    seqInterp f t = (1 - (t - (m : ℝ))) * f m + (t - (m : ℝ)) * f (m + 1) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) ht.1
    have hfl : ⌊t⌋₊ = m := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, hlt⟩
    simp only [seqInterp, max_eq_left ht0, hfl]
  · have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, seqInterp_nat f (m + 1), ← hcast]
    ring

/-- Continuity of `seqInterp f` on `[0, ∞)`. -/
theorem continuousOn_seqInterp (f : ℕ → ℝ) :
    ContinuousOn (seqInterp f) (Set.Ici 0) := by
  let g : ℕ → ℝ → ℝ := fun m t ↦ (1 - (t - (m : ℝ))) * f m + (t - (m : ℝ)) * f (m + 1)
  have hg : ∀ m : ℕ, Continuous (g m) := fun m ↦ by
    refine ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
      ((continuous_id.sub continuous_const).mul continuous_const)
  have hcont_Icc : ∀ m : ℕ, ContinuousOn (seqInterp f) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) :=
    fun m ↦ (hg m).continuousOn.congr (fun t ht ↦ seqInterp_eq_on_Icc f m ht)
  intro t ht
  have ht0 : 0 ≤ t := ht
  set m := ⌊t⌋₊
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases eq_or_lt_of_le hm_le with hEq | hlt
  · rcases m with _ | k
    · have h0 : t = 0 := by simpa using hEq.symm
      subst h0
      have hwithin := hcont_Icc 0 0 ⟨by norm_num, by norm_num⟩
      have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) := by
        refine Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))) ?_
        intro x hx
        exact ⟨hx.1, hx.2.le⟩
      exact hwithin.mono_of_mem_nhdsWithin (by simpa using hmem)
    · have htk : t = (k : ℝ) + 1 := by
        rw [← hEq]
        push_cast
        ring
      have h1 : ContinuousWithinAt (seqInterp f) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) t :=
        hcont_Icc k t ⟨by linarith, by linarith⟩
      have h2 :
          ContinuousWithinAt (seqInterp f)
            (Set.Icc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) t :=
        hcont_Icc (k + 1) t ⟨by linarith, by linarith⟩
      have hunion := h1.union h2
      have hnhds :
          Set.Icc (k : ℝ) ((k : ℝ) + 1) ∪
            Set.Icc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) ∈ nhds t := by
        refine Filter.mem_of_superset
          (Ioo_mem_nhds (by linarith : (k : ℝ) < t)
            (by linarith : t < ((k + 1 : ℕ) : ℝ) + 1)) ?_
        intro x hx
        rcases le_or_gt x ((k : ℝ) + 1) with hle | hgt
        · exact Or.inl ⟨hx.1.le, hle⟩
        · exact Or.inr ⟨by linarith, hx.2.le⟩
      exact (hunion.continuousAt hnhds).continuousWithinAt
  · exact ((hcont_Icc m).continuousAt (Icc_mem_nhds hlt ht_lt)).continuousWithinAt

/-- Bounds on `seqInterp f t` in terms of adjacent values when `f (⌊t⌋₊ + 1) < f ⌊t⌋₊`. -/
theorem seqInterp_bounds_of_nonneg (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : f (⌊t⌋₊ + 1) < f ⌊t⌋₊) :
    f (⌊t⌋₊ + 1) < seqInterp f t ∧ seqInterp f t ≤ f ⌊t⌋₊ := by
  have hm_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hEq := seqInterp_eq_on_Icc f ⌊t⌋₊ ⟨hm_le, ht_lt.le⟩
  rw [hEq]
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Lower bound `f (⌊t⌋₊ + 1) ≤ seqInterp f t` for nonincreasing step. -/
theorem seqInterp_ge_succ_of_le (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : f (⌊t⌋₊ + 1) ≤ f ⌊t⌋₊) :
    f (⌊t⌋₊ + 1) ≤ seqInterp f t := by
  have hm_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  rw [seqInterp_eq_on_Icc f ⌊t⌋₊ ⟨hm_le, ht_lt.le⟩]
  nlinarith

/-- Upper bound `seqInterp f t ≤ f ⌊t⌋₊` for nonincreasing step. -/
theorem seqInterp_le_floor_of_le (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : f (⌊t⌋₊ + 1) ≤ f ⌊t⌋₊) :
    seqInterp f t ≤ f ⌊t⌋₊ := by
  have hm_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  rw [seqInterp_eq_on_Icc f ⌊t⌋₊ ⟨hm_le, ht_lt.le⟩]
  nlinarith

/-- Strict antitone property of `seqInterp` when `f` is strictly decreasing. -/
theorem strictAntiOn_seqInterp {f : ℕ → ℝ} (hf : ∀ k, f (k + 1) < f k) :
    StrictAntiOn (seqInterp f) (Set.Ici 0) := by
  have hanti : StrictAnti f := strictAnti_nat_of_succ_lt hf
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁0 : 0 ≤ t₁ := ht₁
  have ht₂0 : 0 ≤ t₂ := ht₂
  rcases eq_or_lt_of_le (Nat.floor_mono hlt.le) with hEq_k | hlt_k
  · have hm₁ : (⌊t₁⌋₊ : ℝ) ≤ t₁ := Nat.floor_le ht₁0
    have hlt₁ : t₁ < (⌊t₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t₁
    have hm₂ : (⌊t₁⌋₊ : ℝ) ≤ t₂ := le_trans hm₁ hlt.le
    have hlt₂ : t₂ < (⌊t₁⌋₊ : ℝ) + 1 := by
      rw [hEq_k]
      exact Nat.lt_floor_add_one t₂
    rw [seqInterp_eq_on_Icc f ⌊t₁⌋₊ ⟨hm₁, hlt₁.le⟩,
      seqInterp_eq_on_Icc f ⌊t₁⌋₊ ⟨hm₂, hlt₂.le⟩]
    have hfk := hf ⌊t₁⌋₊
    nlinarith
  · have hb₁ := (seqInterp_bounds_of_nonneg f ht₁0 (hf ⌊t₁⌋₊)).1
    have hb₂ := (seqInterp_bounds_of_nonneg f ht₂0 (hf ⌊t₂⌋₊)).2
    have hfle : f ⌊t₂⌋₊ ≤ f (⌊t₁⌋₊ + 1) := hanti.antitone hlt_k
    linarith

private theorem tendsto_nat_floor_atTop' :
    Filter.Tendsto (fun t : ℝ ↦ ⌊t⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro n
  refine ⟨(n : ℝ), fun t ht ↦ Nat.le_floor ht⟩

/-- Convergence of `seqInterp f` to `0` when `f` is nonnegative, nonincreasing, and converges to
`0`. -/
theorem tendsto_seqInterp_atTop_zero {f : ℕ → ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_le : ∀ k, f (k + 1) ≤ f k)
    (hf_lim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (seqInterp f) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hf_lim.comp tendsto_nat_floor_atTop') ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact le_trans (hf_nonneg (⌊t⌋₊ + 1)) (seqInterp_ge_succ_of_le f ht (hf_le ⌊t⌋₊))
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hm_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    rw [seqInterp_eq_on_Icc f ⌊t⌋₊ ⟨hm_le, ht_lt.le⟩]
    have hfk := hf_le ⌊t⌋₊
    dsimp only [Function.comp_apply]
    nlinarith

end Papers.arxiv_2607_04361
