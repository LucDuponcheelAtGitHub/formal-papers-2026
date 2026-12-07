module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonIDescent

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2606_08783.ScalarBounds

/-!
# Constants, Adaptedness, and Martingale Zero-Mean Helpers for OptMuon-I

Shared convergence constants, Borel measurability from `TauCeti.HasLipschitzGrad`, schedule
bounds, `sampleFiltration`-adaptedness lemmas, and the martingale orthogonality helper for
OptMuon-I (`q = 2 / 3`) from Section 5.2 and Appendix D.5–D.6 of Ganzhao Yuan, *OptMuon:
Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise
Optimality* (`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonICb`, `Papers.arxiv_2606_08783.optMuonICc`,
  `Papers.arxiv_2606_08783.optMuonICd`, `Papers.arxiv_2606_08783.optMuonICI`,
  `Papers.arxiv_2606_08783.optMuonICJ`, `Papers.arxiv_2606_08783.optMuonICR`,
  `Papers.arxiv_2606_08783.optMuonICwU`, `Papers.arxiv_2606_08783.optMuonICK`,
  `Papers.arxiv_2606_08783.optMuonICu`: explicit OptMuon-I tracking and second-moment constants.
* `Papers.arxiv_2606_08783.optMuonI_one_le_log_exp_add_of_nonneg`: lower bound
  $1 \le \ln(e + x)$ for $x \ge 0$.
* `Papers.arxiv_2606_08783.measurable_f_of_hasLipschitzGrad`,
  `Papers.arxiv_2606_08783.measurable_gradf_of_hasLipschitzGrad`: Borel measurability via
  Frobenius equivalence.
* `Papers.arxiv_2606_08783.optMuonI_stronglyMeasurable_matrix_inner`,
  `Papers.arxiv_2606_08783.optMuonI_integrable_of_sm_ae_bound`: measurability and finite-measure
  integrability helpers for OptMuon-I adapted processes.
* `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonIS`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonIEps`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonIEpsPrev`: adaptedness of OptMuon-I
  tracking and gradient-noise processes.
* `Papers.arxiv_2606_08783.integral_mul_optMuonIK_eq_zero`: martingale difference zero-expectation
  lemma for weighted tracking-noise cross terms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Constants for OptMuon-I Tracking and Second-Moment Bounds -/

/-- Constant $C_b := (64(1 + \hat{G}^2)^2 + 64 n L^2 \theta^2)
\ln(e + \kappa + \kappa \hat{G}^2)$ from Lemma `lemma:bcd:MuonI`(a). -/
noncomputable def optMuonICb (n : ℕ) (L θ hG : ℝ) : ℝ :=
  (64 * (1 + hG ^ 2) ^ 2 + 64 * ((n : ℝ) * L ^ 2 * θ ^ 2)) *
    Real.log (Real.exp 1 + optMuonIKappa n L θ hG + optMuonIKappa n L θ hG * hG ^ 2)

/-- Unapplied unfolding equation for `optMuonICb`. -/
theorem optMuonICb_def : optMuonICb = fun (n : ℕ) (L θ hG : ℝ) ↦
    (64 * (1 + hG ^ 2) ^ 2 + 64 * ((n : ℝ) * L ^ 2 * θ ^ 2)) *
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG + optMuonIKappa n L θ hG * hG ^ 2) := by
  rfl

/-- Evaluation of `optMuonICb`. -/
@[simp, grind =] theorem optMuonICb_apply (n : ℕ) (L θ hG : ℝ) : optMuonICb n L θ hG =
    (64 * (1 + hG ^ 2) ^ 2 + 64 * ((n : ℝ) * L ^ 2 * θ ^ 2)) *
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG + optMuonIKappa n L θ hG * hG ^ 2) := by
  rfl

/-- Constant $C_c := 12(\hat{G}^2 + C_b)$ from Lemma `lemma:bcd:MuonI`(b). -/
noncomputable def optMuonICc (n : ℕ) (L θ hG : ℝ) : ℝ := 12 * (hG ^ 2 + optMuonICb n L θ hG)

/-- Unapplied unfolding equation for `optMuonICc`. -/
theorem optMuonICc_def :
    optMuonICc = fun (n : ℕ) (L θ hG : ℝ) ↦ 12 * (hG ^ 2 + optMuonICb n L θ hG) := by rfl

/-- Evaluation of `optMuonICc`. -/
@[simp, grind =] theorem optMuonICc_apply (n : ℕ) (L θ hG : ℝ) :
    optMuonICc n L θ hG = 12 * (hG ^ 2 + optMuonICb n L θ hG) := by rfl

/-- Constant $C_d := 2 \ln(e + \kappa(1 + \hat{G}^2))$ from Lemma `lemma:bcd:MuonI`(c). -/
noncomputable def optMuonICd (n : ℕ) (L θ hG : ℝ) : ℝ :=
  2 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2))

/-- Unapplied unfolding equation for `optMuonICd`. -/
theorem optMuonICd_def : optMuonICd = fun (n : ℕ) (L θ hG : ℝ) ↦
    2 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) := by rfl

/-- Evaluation of `optMuonICd`. -/
@[simp, grind =] theorem optMuonICd_apply (n : ℕ) (L θ hG : ℝ) : optMuonICd n L θ hG =
    2 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) := by rfl

/-- Constant $C_I := 90(1 + \hat{G}^2)^2 \ln(e + \hat{G}^2)$ from Lemma
`lemma:U:square:MuonI`. -/
noncomputable def optMuonICI (hG : ℝ) : ℝ :=
  90 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2)

/-- Unapplied unfolding equation for `optMuonICI`. -/
theorem optMuonICI_def :
    optMuonICI = fun hG : ℝ ↦ 90 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Evaluation of `optMuonICI`. -/
@[simp, grind =] theorem optMuonICI_apply (hG : ℝ) :
    optMuonICI hG = 90 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Constant $C_J := 64 n L^2 \theta^2 \ln(e + \kappa(1 + \hat{G}^2))$ from Lemma
`lemma:U:square:MuonI`. -/
noncomputable def optMuonICJ (n : ℕ) (L θ hG : ℝ) : ℝ :=
  64 * ((n : ℝ) * L ^ 2 * θ ^ 2) * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2))

/-- Unapplied unfolding equation for `optMuonICJ`. -/
theorem optMuonICJ_def : optMuonICJ = fun (n : ℕ) (L θ hG : ℝ) ↦ 64 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
    Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) := by rfl

/-- Evaluation of `optMuonICJ`. -/
@[simp, grind =] theorem optMuonICJ_apply (n : ℕ) (L θ hG : ℝ) : optMuonICJ n L θ hG =
    64 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) := by rfl

/-- Constant $C_R := 8 \sqrt{(1 + \hat{G}^2)^{2/3}} \ln(e + \kappa(1 + \hat{G}^2))$ from Lemma
`lemma:U:square:MuonI`. -/
noncomputable def optMuonICR (n : ℕ) (L θ hG : ℝ) : ℝ :=
  8 * Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) *
    Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2))

/-- Unapplied unfolding equation for `optMuonICR`. -/
theorem optMuonICR_def : optMuonICR = fun (n : ℕ) (L θ hG : ℝ) ↦
    8 * Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) *
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) := by rfl

/-- Evaluation of `optMuonICR`. -/
@[simp, grind =] theorem optMuonICR_apply (n : ℕ) (L θ hG : ℝ) : optMuonICR n L θ hG =
    8 * Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) *
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) := by rfl

/-- Auxiliary constant $C_w$ of Lemma `lemma:U:square:MuonI`:
$64 \hat{G}^2 \varpi C_c + 64 \delta C_R (\hat{G}^2 + C_I + C_J)$ with $\delta = n L^2 \theta^2$
and $\varpi = (1 + \hat{G}^2)^{2/3}$. -/
noncomputable def optMuonICwU (n : ℕ) (L θ hG : ℝ) : ℝ :=
  64 * hG ^ 2 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) * optMuonICc n L θ hG +
    64 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonICR n L θ hG *
      (hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG)

/-- Unapplied unfolding equation for `optMuonICwU`. -/
theorem optMuonICwU_def : optMuonICwU = fun (n : ℕ) (L θ hG : ℝ) ↦
    64 * hG ^ 2 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) * optMuonICc n L θ hG +
      64 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonICR n L θ hG *
        (hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG) := by rfl

/-- Evaluation of `optMuonICwU`. -/
@[simp, grind =] theorem optMuonICwU_apply (n : ℕ) (L θ hG : ℝ) : optMuonICwU n L θ hG =
    64 * hG ^ 2 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) * optMuonICc n L θ hG +
      64 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonICR n L θ hG *
        (hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG) := by rfl

/-- Constant $C_K := 4 (C_w^2 + C_w)$ from Lemma `lemma:U:square:MuonI`. -/
noncomputable def optMuonICK (n : ℕ) (L θ hG : ℝ) : ℝ :=
  4 * (optMuonICwU n L θ hG ^ 2 + optMuonICwU n L θ hG)

/-- Unapplied unfolding equation for `optMuonICK`. -/
theorem optMuonICK_def : optMuonICK = fun (n : ℕ) (L θ hG : ℝ) ↦
    4 * (optMuonICwU n L θ hG ^ 2 + optMuonICwU n L θ hG) := by rfl

/-- Evaluation of `optMuonICK`. -/
@[simp, grind =] theorem optMuonICK_apply (n : ℕ) (L θ hG : ℝ) : optMuonICK n L θ hG =
    4 * (optMuonICwU n L θ hG ^ 2 + optMuonICwU n L θ hG) := by rfl

/-- Constant $C_u := 288(\hat{G}^4 + C_I^2 + C_J^2 + C_K)$ from Lemma
`lemma:U:square:MuonI`. -/
noncomputable def optMuonICu (n : ℕ) (L θ hG : ℝ) : ℝ :=
  288 * (hG ^ 4 + optMuonICI hG ^ 2 + optMuonICJ n L θ hG ^ 2 + optMuonICK n L θ hG)

/-- Unapplied unfolding equation for `optMuonICu`. -/
theorem optMuonICu_def : optMuonICu = fun (n : ℕ) (L θ hG : ℝ) ↦
    288 * (hG ^ 4 + optMuonICI hG ^ 2 + optMuonICJ n L θ hG ^ 2 + optMuonICK n L θ hG) := by rfl

/-- Evaluation of `optMuonICu`. -/
@[simp, grind =] theorem optMuonICu_apply (n : ℕ) (L θ hG : ℝ) : optMuonICu n L θ hG =
    288 * (hG ^ 4 + optMuonICI hG ^ 2 + optMuonICJ n L θ hG ^ 2 + optMuonICK n L θ hG) := by rfl

/-- Lower bound `1 ≤ Real.log (Real.exp 1 + x)` for all `x ≥ 0`. -/
theorem optMuonI_one_le_log_exp_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.exp 1 + x) := by
  nth_rw 1 [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)

/-- Lower bound `24 ≤ optMuonIKappa n L θ hG`. -/
theorem optMuonIKappa_ge_24 (n : ℕ) (L θ hG : ℝ) : 24 ≤ optMuonIKappa n L θ hG := by
  rw [optMuonIKappa_apply]
  exact (by norm_num : (24 : ℝ) ≤ 2 * 12).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)

/-- Lower bound `1 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2))`. -/
theorem optMuonI_log_exp_add_kappa_ge_one (n : ℕ) (L θ hG : ℝ) :
    1 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) :=
  have := optMuonIKappa_ge_24 n L θ hG
  optMuonI_one_le_log_exp_add_of_nonneg (by positivity)

/-- Lower bound `64 ≤ optMuonICb n L θ hG`. -/
theorem optMuonICb_ge_64 (n : ℕ) (L θ hG : ℝ) : 64 ≤ optMuonICb n L θ hG := by
  have hlog : 1 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
      optMuonIKappa n L θ hG * hG ^ 2) := by
    simpa only [add_assoc, mul_add, mul_one] using optMuonI_log_exp_add_kappa_ge_one n L θ hG
  have h1 : (1 : ℝ) ≤ (1 + hG ^ 2) ^ 2 := by nlinarith [sq_nonneg hG]
  have h2 : 0 ≤ (n : ℝ) * L ^ 2 * θ ^ 2 := by positivity
  rw [optMuonICb_apply]; exact (by linarith : (64 : ℝ) ≤ _).trans (le_mul_of_one_le_right
    (by linarith) hlog)

/-- Lower bound `768 ≤ optMuonICc n L θ hG`. -/
theorem optMuonICc_ge_768 (n : ℕ) (L θ hG : ℝ) : 768 ≤ optMuonICc n L θ hG := by
  rw [optMuonICc_apply]; linarith [optMuonICb_ge_64 n L θ hG, sq_nonneg hG]

/-- Nonnegativity of `optMuonICc`. -/
theorem optMuonICc_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICc n L θ hG :=
  (by norm_num : (0 : ℝ) ≤ 768).trans (optMuonICc_ge_768 n L θ hG)

/-- Nonnegativity of `optMuonICd`. -/
theorem optMuonICd_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICd n L θ hG := by
  have hlog := optMuonI_log_exp_add_kappa_ge_one n L θ hG; rw [optMuonICd_apply]; linarith

/-- Lower bound `90 ≤ optMuonICI hG`. -/
theorem optMuonICI_ge_90 (hG : ℝ) : 90 ≤ optMuonICI hG := by
  have hlog := optMuonI_one_le_log_exp_add_of_nonneg (sq_nonneg hG)
  have h1 : (1 : ℝ) ≤ (1 + hG ^ 2) ^ 2 := by nlinarith [sq_nonneg hG]
  rw [optMuonICI_apply]; nlinarith

/-- Nonnegativity of `optMuonICJ`. -/
theorem optMuonICJ_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICJ n L θ hG := by
  have := optMuonI_log_exp_add_kappa_ge_one n L θ hG; rw [optMuonICJ_apply]; positivity

/-- Nonnegativity of `optMuonICR`. -/
theorem optMuonICR_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICR n L θ hG := by
  have := optMuonI_log_exp_add_kappa_ge_one n L θ hG; rw [optMuonICR_apply]; positivity

/-- Nonnegativity of `optMuonICwU`. -/
theorem optMuonICwU_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICwU n L θ hG := by
  have hc := optMuonICc_nonneg n L θ hG
  have hI : 0 ≤ optMuonICI hG := (by norm_num : (0 : ℝ) ≤ 90).trans (optMuonICI_ge_90 hG)
  have hJ := optMuonICJ_nonneg n L θ hG; have hR := optMuonICR_nonneg n L θ hG
  rw [optMuonICwU_apply]; positivity

/-- Nonnegativity of `optMuonICK`. -/
theorem optMuonICK_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICK n L θ hG := by
  have := optMuonICwU_nonneg n L θ hG; rw [optMuonICK_apply]; positivity

/-- Nonnegativity of `optMuonICu`. -/
theorem optMuonICu_nonneg (n : ℕ) (L θ hG : ℝ) : 0 ≤ optMuonICu n L θ hG := by
  have := optMuonICK_nonneg n L θ hG; rw [optMuonICu_apply]; positivity

/-! ### 2. Measurability, Schedule Properties, and Martingale Orthogonality -/

private noncomputable def frobEquivEuclidean (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v.ofLp (i, j))
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

private lemma measurable_frobEquivEuclidean (m n : ℕ) : Measurable (frobEquivEuclidean m n) :=
  (WithLp.measurable_toLp 2 (Fin m × Fin n → ℝ)).comp
    (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

private lemma measurable_frobEquivEuclidean_symm (m n : ℕ) :
    Measurable (frobEquivEuclidean m n).symm :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin m × Fin n ↦ ℝ) (i, j)).measurable

/-- Measurability of the objective `f` derived from `TauCeti.HasLipschitzGrad L f gradf`. -/
theorem measurable_f_of_hasLipschitzGrad {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hlip : TauCeti.HasLipschitzGrad L f gradf) : Measurable f := by
  have heq : f = (fun v ↦ f ((frobEquivEuclidean m n).symm v)) ∘ (frobEquivEuclidean m n) := by
    ext A; simp
  rw [heq]; exact (hlip.continuous.comp (frobEquivEuclidean m n).symm.continuous).measurable.comp
    (measurable_frobEquivEuclidean m n)

/-- Measurability of the gradient `gradf` derived from `TauCeti.HasLipschitzGrad L f gradf`. -/
theorem measurable_gradf_of_hasLipschitzGrad {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hlip : TauCeti.HasLipschitzGrad L f gradf) : Measurable gradf := by
  have hc : Continuous
      (fun v ↦ frobEquivEuclidean m n (gradf ((frobEquivEuclidean m n).symm v))) :=
    (frobEquivEuclidean m n).continuous.comp
      (hlip.continuous_grad.comp (frobEquivEuclidean m n).symm.continuous)
  have heq : gradf = (frobEquivEuclidean m n).symm ∘
      (fun v ↦ frobEquivEuclidean m n (gradf ((frobEquivEuclidean m n).symm v))) ∘
        (frobEquivEuclidean m n) := by ext A i j; simp
  rw [heq]; exact (measurable_frobEquivEuclidean_symm m n).comp
    (hc.measurable.comp (measurable_frobEquivEuclidean m n))

/-- Positivity $\alpha_t > 0$ of the OptMuon-I momentum coefficient. -/
theorem optMuonIAlpha_pos {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    0 < optMuonIAlpha sgrad orth θ X₁ ξ t ω := by
  rw [optMuonIAlpha_eq_rho]; exact rho_pos _ (2 / 3) (t - 1)

/-- Upper bound $\alpha_t \le 1$ on the OptMuon-I momentum coefficient. -/
theorem optMuonIAlpha_le_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 1 := by
  rw [optMuonIAlpha_eq_rho]; exact rho_le_one _ (by norm_num) (t - 1)

/-- Nonnegativity $\gamma_t \ge 0$ of the OptMuon-I step-size factor. -/
theorem optMuonIGamma_nonneg {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    0 ≤ optMuonIGamma sgrad orth θ X₁ ξ t ω := by
  cases t with
  | zero => simp
  | succ k =>
    rw [optMuonIGamma_eq sgrad orth θ X₁ ξ (Nat.succ_pos k) ω]
    have hs : 0 ≤ ∑ j ∈ Icc 1 (k + 1), (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
        ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
    exact le_min (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)

/-- Upper bound $\gamma_t \le \sqrt{\alpha_t}$ for all $t \in \mathbb{N}$ in OptMuon-I. -/
theorem optMuonIGamma_le_sqrt_alpha {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIGamma sgrad orth θ X₁ ξ t ω ≤ Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by
  cases t with
  | zero => simp
  | succ k => rw [optMuonIGamma_eq sgrad orth θ X₁ ξ (Nat.succ_pos k) ω]; exact min_le_left _ _

/-- Upper bound $\gamma_t \le 1$ for all $t \in \mathbb{N}$ in OptMuon-I. -/
theorem optMuonIGamma_le_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIGamma sgrad orth θ X₁ ξ t ω ≤ 1 :=
  (optMuonIGamma_le_sqrt_alpha sgrad orth θ X₁ ξ t ω).trans
    (Real.sqrt_le_one.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω))

private lemma stronglyMeasurable_gradf_comp_X {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (s t : ℕ) (hst : s - 1 ≤ t) :
    StronglyMeasurable[sampleFiltration ξ hξ t]
      (fun ω ↦ gradf (optMuonIX sgrad orth θ X₁ ξ s ω)) :=
  stronglyMeasurable_of_measurable_matrix (hgrad_meas.comp
    ((stronglyMeasurable_optMuonIX hsgrad_meas horth_meas θ X₁ hξ s).mono
      ((sampleFiltration ξ hξ).mono hst)).measurable)

/-- Adaptedness of the tracking error $S_t = M_t - \nabla f(X_t)$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIS {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIS gradf sgrad orth θ X₁ ξ t) := by
  have heq : optMuonIS gradf sgrad orth θ X₁ ξ t = fun ω ↦
      optMuonIM sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω) := by
    ext ω i j; rw [optMuonIS_apply]
  rw [heq]; exact (stronglyMeasurable_optMuonIM hsgrad_meas horth_meas θ X₁ hξ t).sub
    (stronglyMeasurable_gradf_comp_X hgrad_meas hsgrad_meas horth_meas θ X₁ hξ t t
      (Nat.sub_le t 1))

/-- Adaptedness of the stochastic gradient noise $\varepsilon_t = G_t - \nabla f(X_t)$ in
OptMuon-I. -/
theorem stronglyMeasurable_optMuonIEps {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIEps gradf sgrad orth θ X₁ ξ t) := by
  rw [show optMuonIEps gradf sgrad orth θ X₁ ξ t = fun ω ↦
      optMuonIG sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω) by
    ext ω i j; rw [optMuonIEps_apply]]
  exact (stronglyMeasurable_optMuonIG hsgrad_meas horth_meas θ X₁ hξ t).sub
    (stronglyMeasurable_gradf_comp_X hgrad_meas hsgrad_meas horth_meas θ X₁ hξ t t (Nat.sub_le t 1))

/-- Adaptedness of the lagged stochastic gradient noise
$\varepsilon'_t = G'_t - \nabla f(X_{t-1})$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIEpsPrev {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t) := by
  rw [show optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t = fun ω ↦
      optMuonIGPrev sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω) by
    ext ω i j; rw [optMuonIEpsPrev_apply]]
  exact (stronglyMeasurable_optMuonIGPrev hsgrad_meas horth_meas θ X₁ hξ t).sub
    (stronglyMeasurable_gradf_comp_X hgrad_meas hsgrad_meas horth_meas θ X₁ hξ (t - 1) t
      ((Nat.sub_le _ 1).trans (Nat.sub_le t 1)))

/-- Strong measurability of the pointwise Frobenius inner product of two strongly measurable matrix
functions. -/
theorem optMuonI_stronglyMeasurable_matrix_inner {Ω : Type*} {m' : MeasurableSpace Ω} {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : StronglyMeasurable[m'] A)
    (hB : StronglyMeasurable[m'] B) : StronglyMeasurable[m'] (fun ω ↦ ⟪A ω, B ω⟫_ℝ) := by
  rw [show (fun ω ↦ ⟪A ω, B ω⟫_ℝ) = fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, A ω i j * B ω i j by
    ext ω; exact Matrix.frobenius_real_inner_eq_sum_mul _ _]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    (((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable hA).mul
      (((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable hB)

/-- Integrability on a finite measure space from strong measurability and an a.e. absolute value
bound. -/
theorem optMuonI_integrable_of_sm_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} {C : ℝ}
    (hg : StronglyMeasurable g) (hbd : ∀ᵐ ω ∂μ, |g ω| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hbd)

private lemma ae_norm_optMuonIM_le_pathwise {m n T : ℕ} {Ξ Ω : Type*}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG)
    (hGp_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIGPrev sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∀ t ≤ T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ≤ 2 * (t : ℝ) * hG := by
  intro t ht; induction t with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hmem : k + 1 ∈ Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, ht⟩
    rw [optMuonIM_eq sgrad orth θ X₁ ξ hk1 ω, Nat.add_sub_cancel]
    have h1m0 : 0 ≤ 1 - optMuonIAlpha sgrad orth θ X₁ ξ (k + 1) ω :=
      sub_nonneg.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ (k + 1) ω)
    have h1m1 : 1 - optMuonIAlpha sgrad orth θ X₁ ξ (k + 1) ω ≤ 1 := by
      linarith [optMuonIAlpha_pos sgrad orth θ X₁ ξ (k + 1) ω]
    have hsm : ‖(1 - optMuonIAlpha sgrad orth θ X₁ ξ (k + 1) ω) •
          (optMuonIM sgrad orth θ X₁ ξ k ω - optMuonIGPrev sgrad orth θ X₁ ξ (k + 1) ω)‖ ≤
        (1 - optMuonIAlpha sgrad orth θ X₁ ξ (k + 1) ω) *
          (‖optMuonIM sgrad orth θ X₁ ξ k ω‖ + ‖optMuonIGPrev sgrad orth θ X₁ ξ (k + 1) ω‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1m0]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) h1m0
    have htri := (norm_add_le _ (optMuonIG sgrad orth θ X₁ ξ (k + 1) ω)).trans
      (add_le_add hsm le_rfl)
    have hih := ih ((Nat.le_succ k).trans ht)
    have hmul : (1 - optMuonIAlpha sgrad orth θ X₁ ξ (k + 1) ω) *
        (‖optMuonIM sgrad orth θ X₁ ξ k ω‖ + ‖optMuonIGPrev sgrad orth θ X₁ ξ (k + 1) ω‖) ≤
        2 * (k : ℝ) * hG + hG :=
      (mul_le_of_le_one_left (by positivity) h1m1).trans (by linarith [hGp_bdd (k + 1) hmem])
    push_cast; linarith [hG_bdd (k + 1) hmem]

/-- Almost-sure linear bound on `‖optMuonIM ... t ω‖` for `t ≤ T`. -/
theorem optMuonI_ae_norm_M_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n T : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ≤ 2 * (t : ℝ) * hG := by
  filter_upwards [(Icc 1 T).eventually_all.mpr fun i hi ↦
    hIID.ae_forall_norm_sgrad_le hBG (Finset.mem_Icc.mp hi).1] with ω hω
  refine ae_norm_optMuonIM_le_pathwise (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [optMuonIG_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω]; exact hω i hi _
  · rw [optMuonIGPrev_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω]; exact hω i hi _

/-- Almost-sure bound `‖S_k‖_F ≤ (2N + 1) hG` for all `k ≤ N`. -/
theorem optMuonIS_norm_le_ae {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    ∀ k ≤ N, ∀ᵐ ω ∂μ, ‖optMuonIS gradf sgrad orth θ X₁ ξ k ω‖ ≤ (2 * (N : ℝ) + 1) * hG := by
  intro k hkN; have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  filter_upwards [optMuonI_ae_norm_M_le (T := N) hBG hIID] with ω hM; rw [optMuonIS_apply]
  have h1 := (hM k hkN).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hkN : (k : ℝ) ≤ N) zero_le_two) hhG)
  exact ((norm_sub_le _ _).trans (add_le_add h1 (hgrad_bdd _))).trans_eq (by ring)

/-- Growth bound $(\sqrt{\alpha_t})^{-1} \le (1 + t)^{1/3}$ in OptMuon-I. -/
theorem inv_sqrt_optMuonIAlpha_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))⁻¹ ≤ (1 + (t : ℝ)) ^ (1 / 3 : ℝ) := by
  have h1 := inv_rho_le_rpow_one_add_nat
    (fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖) (q := 2 / 3) (by norm_num) (t - 1)
  have h2 : (1 + ((t - 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ (1 + (t : ℝ)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by
      have ht : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
      linarith) (by norm_num)
  have h3 := Real.sqrt_le_sqrt ((optMuonIAlpha_eq_rho sgrad orth θ X₁ ξ t ω ▸ h1.trans h2 :
    (optMuonIAlpha sgrad orth θ X₁ ξ t ω)⁻¹ ≤ (1 + (t : ℝ)) ^ (2 / 3 : ℝ)))
  rw [Real.sqrt_inv] at h3
  have hr : Real.sqrt ((1 + (t : ℝ)) ^ (2 / 3 : ℝ)) = (1 + (t : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  exact hr ▸ h3

private lemma integrable_mul_inner_optMuonIS_sgrad_sub {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG Bc : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    {t : ℕ} (ht : 1 ≤ t) {c : Ω → ℝ} {s : ℕ} (hs : s ≤ t) (hBc0 : 0 ≤ Bc)
    (hc_meas : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] c)
    (hc_bdd : ∀ᵐ ω ∂μ, |c ω| ≤ Bc) :
    Integrable (fun ω ↦ c ω * ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
      sgrad (optMuonIX sgrad orth θ X₁ ξ s ω) (ξ t ω) -
        gradf (optMuonIX sgrad orth θ X₁ ξ s ω)⟫_ℝ) μ := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hS_prev := stronglyMeasurable_optMuonIS hgrad_meas hsgrad_meas horth_meas θ X₁
    hIID.measurable (t - 1)
  have hX_s := (stronglyMeasurable_optMuonIX hsgrad_meas horth_meas θ X₁ hIID.measurable s).mono
    (ℱ.mono ((Nat.sub_le s 1).trans hs))
  have hξ_t := (measurable_sampleFiltration_self ξ hIID.measurable ht).mono (ℱ.le t) le_rfl
  have hsgrad_s : StronglyMeasurable (fun ω ↦ sgrad (optMuonIX sgrad orth θ X₁ ξ s ω) (ξ t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hsgrad_meas.comp ((hX_s.mono (ℱ.le t)).measurable.prodMk hξ_t))
  have hgrad_s : StronglyMeasurable (fun ω ↦ gradf (optMuonIX sgrad orth θ X₁ ξ s ω)) :=
    (stronglyMeasurable_gradf_comp_X hgrad_meas hsgrad_meas horth_meas θ X₁ hIID.measurable s t
      ((Nat.sub_le s 1).trans hs)).mono (ℱ.le t)
  have hsm := (hc_meas.mono (ℱ.le (t - 1))).mul
    (optMuonI_stronglyMeasurable_matrix_inner (hS_prev.mono (ℱ.le (t - 1))) (hsgrad_s.sub hgrad_s))
  have hhG0 : 0 ≤ hG := (isBoundedStochGrad_iff.mp hBG).1.le
  refine optMuonI_integrable_of_sm_ae_bound hsm
    (C := Bc * ((2 * ((t - 1 : ℕ) : ℝ) + 1) * hG * (2 * hG))) ?_
  filter_upwards [hc_bdd, optMuonIS_norm_le_ae (orth := orth) θ X₁ hsgrad_meas hVar hBG hIID
    (t - 1) (t - 1) le_rfl, hIID.ae_forall_norm_sgrad_le hBG ht] with ω hc hS hg
  have hε : ‖sgrad (optMuonIX sgrad orth θ X₁ ξ s ω) (ξ t ω) -
      gradf (optMuonIX sgrad orth θ X₁ ξ s ω)‖ ≤ 2 * hG :=
    ((norm_sub_le _ _).trans (add_le_add (hg _)
      (norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG _))).trans_eq (by ring)
  rw [abs_mul]; exact mul_le_mul hc ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hS hε (norm_nonneg _) (by positivity))) (abs_nonneg _) hBc0

/-- Zero-expectation martingale-difference property for any bounded $\mathcal{F}_{t-1}$-adapted
weight `W` multiplying the step-$t$ tracking-noise cross term. -/
theorem integral_mul_optMuonIK_eq_zero {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG BW : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    {t : ℕ} (ht : 1 ≤ t) {W : Ω → ℝ}
    (hW_meas : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] W)
    (hW_bdd : ∀ᵐ ω ∂μ, |W ω| ≤ BW) :
    ∫ ω, W ω * (2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
      ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
        optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
          (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
            optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ) ∂μ = 0 := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hX_t := stronglyMeasurable_optMuonIX hsgrad_meas horth_meas θ X₁ hIID.measurable t
  have hX_prev := (stronglyMeasurable_optMuonIX hsgrad_meas horth_meas θ X₁ hIID.measurable
    (t - 1)).mono (ℱ.mono (Nat.sub_le (t - 1) 1))
  have hS_prev := stronglyMeasurable_optMuonIS hgrad_meas hsgrad_meas horth_meas
    θ X₁ hIID.measurable (t - 1)
  have hα_t := stronglyMeasurable_optMuonIAlpha hsgrad_meas horth_meas θ X₁ hIID.measurable t
  have hsqrt_t : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) :=
    Real.continuous_sqrt.comp_stronglyMeasurable hα_t
  let c1 : Ω → ℝ := fun ω ↦ W ω * (2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)))
  let c2 : Ω → ℝ := fun ω ↦ -(W ω * (2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) ^ 2 /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))))
  have hc1_meas : StronglyMeasurable[ℱ (t - 1)] c1 :=
    hW_meas.mul (stronglyMeasurable_const.mul ((stronglyMeasurable_const.sub hα_t).div hsqrt_t))
  have hc2_meas : StronglyMeasurable[ℱ (t - 1)] c2 := (hW_meas.mul (stronglyMeasurable_const.mul
    (((stronglyMeasurable_const.sub hα_t).pow 2).div hsqrt_t))).neg
  let Bc : ℝ := max 0 BW * (2 * (1 + (t : ℝ)) ^ (1 / 3 : ℝ))
  have hBc0 : 0 ≤ Bc := by positivity
  have hfac_bd : ∀ (ω : Ω) {u : ℝ}, 0 ≤ u → u ≤ 1 → |2 * (u /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))| ≤ 2 * (1 + (t : ℝ)) ^ (1 / 3 : ℝ) := by
    intro ω u hu0 hu1; rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hu1 (inv_sqrt_optMuonIAlpha_le sgrad orth θ X₁ ξ
      t ω) (inv_nonneg.mpr (Real.sqrt_nonneg _)) zero_le_one).trans_eq (one_mul _)) zero_le_two
  have hc1_bdd : ∀ᵐ ω ∂μ, |c1 ω| ≤ Bc := by
    filter_upwards [hW_bdd] with ω hω
    have h0 := sub_nonneg.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)
    have h1 : 1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 1 := by
      linarith [optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω]
    rw [show |c1 ω| = |W ω| * |2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))| from abs_mul _ _]
    exact mul_le_mul (hω.trans (le_max_right 0 BW)) (hfac_bd ω h0 h1) (abs_nonneg _)
      (le_max_left 0 BW)
  have hc2_bdd : ∀ᵐ ω ∂μ, |c2 ω| ≤ Bc := by
    filter_upwards [hW_bdd] with ω hω
    have h0 := sub_nonneg.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)
    have h1 : (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) ^ 2 ≤ 1 := by
      nlinarith [optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω]
    rw [show |c2 ω| = |W ω| * |2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) ^ 2 /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))| from by simp only [c2, abs_neg, abs_mul]]
    exact mul_le_mul (hω.trans (le_max_right 0 BW)) (hfac_bd ω (sq_nonneg _) h1) (abs_nonneg _)
      (le_max_left 0 BW)
  have hS_bdd := optMuonIS_norm_le_ae (orth := orth) θ X₁ hsgrad_meas hVar hBG hIID (t - 1) (t - 1)
    le_rfl
  have hz1 := integral_mul_inner_sgrad_sub_gradf_eq_zero hgrad_meas hsgrad_meas hVar hBG hIID ht
    hc1_meas hS_prev hX_t hc1_bdd hS_bdd
  have hz2 := integral_mul_inner_sgrad_sub_gradf_eq_zero hgrad_meas hsgrad_meas hVar hBG hIID ht
    hc2_meas hS_prev hX_prev hc2_bdd hS_bdd
  have hint1 := integrable_mul_inner_optMuonIS_sgrad_sub (θ := θ) (X₁ := X₁)
    hgrad_meas hsgrad_meas horth_meas hVar hBG hIID ht le_rfl hBc0 hc1_meas hc1_bdd
  have hint2 := integrable_mul_inner_optMuonIS_sgrad_sub (θ := θ) (X₁ := X₁)
    hgrad_meas hsgrad_meas horth_meas hVar hBG hIID ht (Nat.sub_le t 1) hBc0 hc2_meas hc2_bdd
  have heq : (fun ω ↦ W ω * (2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
      ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
        optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
          (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
            optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ)) =
      fun ω ↦ c1 ω * ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
          sgrad (optMuonIX sgrad orth θ X₁ ξ t ω) (ξ t ω) -
            gradf (optMuonIX sgrad orth θ X₁ ξ t ω)⟫_ℝ +
        c2 ω * ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
          sgrad (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω) (ξ t ω) -
            gradf (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)⟫_ℝ := by
    ext ω
    rw [optMuonIEps_apply, optMuonIEpsPrev_apply, optMuonIG_eq sgrad orth θ X₁ ξ ht ω,
      optMuonIGPrev_eq sgrad orth θ X₁ ξ ht ω]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c1, c2]; ring
  rw [heq, integral_add hint1 hint2, hz1, hz2, add_zero]

end Papers.arxiv_2606_08783
