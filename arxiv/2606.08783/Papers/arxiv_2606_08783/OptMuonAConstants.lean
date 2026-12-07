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

public import Papers.arxiv_2606_08783.OptMuonADescent

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

/-!
# Constants, Energy Definition, and Adaptedness Helpers for OptMuon-A

Shared convergence constants, cumulative weighted tracking energy $U_t$, Borel measurability on
Frobenius matrix spaces, and `sampleFiltration`-adaptedness lemmas for OptMuon-A (`q = 1 / 2`) from
Section 5.1 and Appendix C of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods
for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonACb`, `Papers.arxiv_2606_08783.optMuonACc`,
  `Papers.arxiv_2606_08783.optMuonACd`, `Papers.arxiv_2606_08783.optMuonACe`,
  `Papers.arxiv_2606_08783.optMuonACu`: explicit constants $C_b, C_c, C_d, C_e, C_u$.
* `Papers.arxiv_2606_08783.optMuonAU`: cumulative tracking energy
  $U_t := \sum_{i=1}^t \bar{\gamma}_i \|S_i\|_F^2$.
* `Papers.arxiv_2606_08783.optMuonA_one_le_log_exp_add`: lower bound $1 \le \ln(e + x)$ for
  $x \ge 0$.
* `Papers.arxiv_2606_08783.measurable_of_continuous_frob_real`,
  `Papers.arxiv_2606_08783.measurable_of_continuous_frob_matrix`: Borel measurability from
  Frobenius continuity.
* `Papers.arxiv_2606_08783.optMuonA_integrable_of_sm_nonneg_bdd`: finite-measure integrability
  for bounded nonnegative strongly measurable functions.
* `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonAGammaBar`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonAV`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonAS`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonAEps`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonAU`: adaptedness of OptMuon-A quantities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Convergence Constants and Cumulative Tracking Energy $U_t$ -/

/-- Constant $C_b := (52 \varpi^5 + 9 \delta \ln(e + \varpi \kappa)) \ln(e + \hat{G}^2)$. -/
noncomputable def optMuonACb (n : ℕ) (L θ hG : ℝ) : ℝ :=
  (52 * Real.sqrt (1 + hG ^ 2) ^ 5 + 9 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
    Real.log (Real.exp 1 + Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG)))) *
    Real.log (Real.exp 1 + hG ^ 2)

/-- Unapplied unfolding equation for `optMuonACb`. -/
theorem optMuonACb_def : optMuonACb = fun (n : ℕ) (L θ hG : ℝ) ↦
    (52 * Real.sqrt (1 + hG ^ 2) ^ 5 + 9 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      Real.log (Real.exp 1 + Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG)))) *
      Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Evaluation of `optMuonACb`. -/
@[simp, grind =] theorem optMuonACb_apply (n : ℕ) (L θ hG : ℝ) : optMuonACb n L θ hG =
    (52 * Real.sqrt (1 + hG ^ 2) ^ 5 + 9 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      Real.log (Real.exp 1 + Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG)))) *
      Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Constant $C_c := 2 C_b$. -/
noncomputable def optMuonACc (n : ℕ) (L θ hG : ℝ) : ℝ := 2 * optMuonACb n L θ hG

/-- Unapplied unfolding equation for `optMuonACc`. -/
theorem optMuonACc_def :
    optMuonACc = fun (n : ℕ) (L θ hG : ℝ) ↦ 2 * optMuonACb n L θ hG := by rfl

/-- Evaluation of `optMuonACc`. -/
@[simp, grind =] theorem optMuonACc_apply (n : ℕ) (L θ hG : ℝ) :
    optMuonACc n L θ hG = 2 * optMuonACb n L θ hG := by rfl

/-- Constant $C_d := 3 \kappa^3 \ln(e + \kappa) \ln(e + \hat{G}^2)$. -/
noncomputable def optMuonACd (hG : ℝ) : ℝ :=
  3 * (2 * (1 + hG)) ^ 3 * Real.log (Real.exp 1 + 2 * (1 + hG)) *
    Real.log (Real.exp 1 + hG ^ 2)

/-- Unapplied unfolding equation for `optMuonACd`. -/
theorem optMuonACd_def : optMuonACd = fun (hG : ℝ) ↦
    3 * (2 * (1 + hG)) ^ 3 * Real.log (Real.exp 1 + 2 * (1 + hG)) *
      Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Evaluation of `optMuonACd`. -/
@[simp, grind =] theorem optMuonACd_apply (hG : ℝ) : optMuonACd hG =
    3 * (2 * (1 + hG)) ^ 3 * Real.log (Real.exp 1 + 2 * (1 + hG)) *
      Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Constant $C_e := (88 \varpi^5 + 6 \delta) \ln(e + \hat{G}^2)$. -/
noncomputable def optMuonACe (n : ℕ) (L θ hG : ℝ) : ℝ :=
  (88 * Real.sqrt (1 + hG ^ 2) ^ 5 + 6 * ((n : ℝ) * L ^ 2 * θ ^ 2)) *
    Real.log (Real.exp 1 + hG ^ 2)

/-- Unapplied unfolding equation for `optMuonACe`. -/
theorem optMuonACe_def : optMuonACe = fun (n : ℕ) (L θ hG : ℝ) ↦
    (88 * Real.sqrt (1 + hG ^ 2) ^ 5 + 6 * ((n : ℝ) * L ^ 2 * θ ^ 2)) *
      Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Evaluation of `optMuonACe`. -/
@[simp, grind =] theorem optMuonACe_apply (n : ℕ) (L θ hG : ℝ) : optMuonACe n L θ hG =
    (88 * Real.sqrt (1 + hG ^ 2) ^ 5 + 6 * ((n : ℝ) * L ^ 2 * θ ^ 2)) *
      Real.log (Real.exp 1 + hG ^ 2) := by rfl

/-- Constant $C_u := (36 \varpi^4 \ln(e + \hat{G}^2) + 2 C_e) C_c$. -/
noncomputable def optMuonACu (n : ℕ) (L θ hG : ℝ) : ℝ :=
  (36 * Real.sqrt (1 + hG ^ 2) ^ 4 * Real.log (Real.exp 1 + hG ^ 2) +
    2 * optMuonACe n L θ hG) * optMuonACc n L θ hG

/-- Unapplied unfolding equation for `optMuonACu`. -/
theorem optMuonACu_def : optMuonACu = fun (n : ℕ) (L θ hG : ℝ) ↦
    (36 * Real.sqrt (1 + hG ^ 2) ^ 4 * Real.log (Real.exp 1 + hG ^ 2) +
      2 * optMuonACe n L θ hG) * optMuonACc n L θ hG := by rfl

/-- Evaluation of `optMuonACu`. -/
@[simp, grind =] theorem optMuonACu_apply (n : ℕ) (L θ hG : ℝ) : optMuonACu n L θ hG =
    (36 * Real.sqrt (1 + hG ^ 2) ^ 4 * Real.log (Real.exp 1 + hG ^ 2) +
      2 * optMuonACe n L θ hG) * optMuonACc n L θ hG := by rfl

/-- Cumulative weighted tracking energy $U_t := \sum_{i=1}^t \bar{\gamma}_i \|S_i\|_F^2$. -/
noncomputable def optMuonAU {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Icc 1 t, optMuonAGammaBar sgrad orth θ X₁ ξ i ω *
    ‖optMuonAS gradf sgrad orth θ X₁ ξ i ω‖ ^ 2

/-- Unapplied unfolding equation for `optMuonAU`. -/
theorem optMuonAU_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonAU gradf sgrad orth θ X₁ ξ = fun t ω ↦
      ∑ i ∈ Icc 1 t, optMuonAGammaBar sgrad orth θ X₁ ξ i ω *
        ‖optMuonAS gradf sgrad orth θ X₁ ξ i ω‖ ^ 2 := by rfl

/-- Evaluation of `optMuonAU`. -/
@[simp, grind =] theorem optMuonAU_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAU gradf sgrad orth θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t, optMuonAGammaBar sgrad orth θ X₁ ξ i ω *
        ‖optMuonAS gradf sgrad orth θ X₁ ξ i ω‖ ^ 2 := by rfl

/-- Lower bound `1 ≤ Real.log (Real.exp 1 + x)` for all `x ≥ 0`. -/
theorem optMuonA_one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.exp 1 + x) := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hx)

/-- Lower bound `52 ≤ optMuonACb n L θ hG` when `0 ≤ hG`. -/
theorem fifty_two_le_optMuonACb (n : ℕ) (L θ : ℝ) {hG : ℝ} (hhG : 0 ≤ hG) :
    52 ≤ optMuonACb n L θ hG := by
  rw [optMuonACb_apply]
  have hϖ : 1 ≤ Real.sqrt (1 + hG ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg hG])
  have h52 : 52 ≤ 52 * Real.sqrt (1 + hG ^ 2) ^ 5 := by
    linarith [pow_le_pow_left₀ zero_le_one hϖ 5]
  have h1 := optMuonA_one_le_log_exp_add (by positivity :
    0 ≤ Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG)))
  have h2 := optMuonA_one_le_log_exp_add (sq_nonneg hG)
  have hδ : 0 ≤ 9 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      Real.log (Real.exp 1 + Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG))) := by positivity
  nlinarith

/-- Nonnegativity of `optMuonACb` for `0 ≤ hG`. -/
theorem optMuonACb_nonneg (n : ℕ) (L θ : ℝ) {hG : ℝ} (hhG : 0 ≤ hG) :
    0 ≤ optMuonACb n L θ hG :=
  (by norm_num : (0 : ℝ) ≤ 52).trans (fifty_two_le_optMuonACb n L θ hhG)

/-- Nonnegativity of `optMuonACc` for `0 ≤ hG`. -/
theorem optMuonACc_nonneg (n : ℕ) (L θ : ℝ) {hG : ℝ} (hhG : 0 ≤ hG) :
    0 ≤ optMuonACc n L θ hG := by
  rw [optMuonACc_apply]; linarith [optMuonACb_nonneg n L θ hhG]

/-- Nonnegativity of `optMuonACd` for `0 ≤ hG`. -/
theorem optMuonACd_nonneg {hG : ℝ} (hhG : 0 ≤ hG) : 0 ≤ optMuonACd hG := by
  rw [optMuonACd_apply]
  have h1 := (optMuonA_one_le_log_exp_add (show 0 ≤ 2 * (1 + hG) by linarith)).trans' zero_le_one
  have h2 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one; positivity

/-- Nonnegativity of `optMuonACe` for `0 ≤ hG`. -/
theorem optMuonACe_nonneg (n : ℕ) (L θ : ℝ) {hG : ℝ} (_hhG : 0 ≤ hG) :
    0 ≤ optMuonACe n L θ hG := by
  rw [optMuonACe_apply]
  have h2 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one; positivity

/-- Nonnegativity of `optMuonACu` for `0 ≤ hG`. -/
theorem optMuonACu_nonneg (n : ℕ) (L θ : ℝ) {hG : ℝ} (hhG : 0 ≤ hG) :
    0 ≤ optMuonACu n L θ hG := by
  rw [optMuonACu_apply]
  have h2 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
  exact mul_nonneg (add_nonneg (by positivity)
    (mul_nonneg zero_le_two (optMuonACe_nonneg n L θ hhG))) (optMuonACc_nonneg n L θ hhG)

/-! ### 2. Measurability and Adaptedness Helpers -/

private noncomputable def frobEquivEuclidean (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v.ofLp (i, j))
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; simp

private lemma measurable_frob (m n : ℕ) : Measurable (frobEquivEuclidean m n) :=
  (WithLp.measurable_toLp 2 (Fin m × Fin n → ℝ)).comp
    (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

private lemma measurable_frob_symm (m n : ℕ) : Measurable (frobEquivEuclidean m n).symm :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 (Fin m × Fin n → ℝ))

/-- Any real-valued map on `Matrix (Fin m) (Fin n) ℝ` continuous in the Frobenius topology is
Borel measurable with respect to the matrix coordinate $\sigma$-algebra. -/
theorem measurable_of_continuous_frob_real {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hg : Continuous g) : Measurable g := by
  have heq : g = (g ∘ (frobEquivEuclidean m n).symm) ∘ frobEquivEuclidean m n := by ext A; simp
  rw [heq]; exact (hg.comp (frobEquivEuclidean m n).symm.continuous).measurable.comp
    (measurable_frob m n)

/-- Any matrix-valued map on `Matrix (Fin m) (Fin n) ℝ` continuous in the Frobenius topology is
Borel measurable with respect to the matrix coordinate $\sigma$-algebra. -/
theorem measurable_of_continuous_frob_matrix {m n : ℕ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} (hg : Continuous g) :
    Measurable g := by
  have heq : g = (frobEquivEuclidean m n).symm ∘
      ((frobEquivEuclidean m n ∘ g ∘ (frobEquivEuclidean m n).symm) ∘
        frobEquivEuclidean m n) := by ext A i j; simp
  rw [heq]; exact (measurable_frob_symm m n).comp
    (((frobEquivEuclidean m n).continuous.comp
      (hg.comp (frobEquivEuclidean m n).symm.continuous)).measurable.comp (measurable_frob m n))

/-- Almost-sure uniform Frobenius norm bound on $G_1, \dots, G_T$ in OptMuon-A. -/
theorem ae_forall_Icc_norm_optMuonAG_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (θ : ℝ) {hG : ℝ}
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) :
    ∀ T : ℕ, ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG
  | 0 => Filter.Eventually.of_forall (by simp)
  | k + 1 => by
    filter_upwards [ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID k,
      hIID.ae_forall_norm_sgrad_le hBG (Nat.succ_le_succ (Nat.zero_le k))] with ω hk hlast i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik1⟩
    rcases Nat.eq_or_lt_of_le hik1 with rfl | hlt
    · rw [optMuonAG_eq sgrad orth θ X₁ ξ hi1 ω]; exact hlast _
    · exact hk i (Finset.mem_Icc.mpr ⟨hi1, Nat.lt_succ_iff.mp hlt⟩)

/-- Adaptedness of $\bar{\gamma}_t = \gamma_t / \alpha_t$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAGammaBar {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad : Measurable (Function.uncurry sgrad)) (horth : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAGammaBar sgrad orth θ X₁ ξ t) := by
  rw [show optMuonAGammaBar sgrad orth θ X₁ ξ t = fun ω ↦ optMuonAGamma sgrad orth θ X₁ ξ t ω /
      optMuonAAlpha sgrad orth θ X₁ ξ t ω from funext fun _ ↦ optMuonAGammaBar_apply ..]
  exact (stronglyMeasurable_optMuonAGamma hsgrad horth θ X₁ hξ t).div
    ((stronglyMeasurable_optMuonAAlpha hsgrad horth θ X₁ hξ t).mono
      ((sampleFiltration ξ hξ).mono (Nat.sub_le t 1)))

/-- Adaptedness of $V_t = \alpha_t M_t$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAV {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad : Measurable (Function.uncurry sgrad)) (horth : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAV sgrad orth θ X₁ ξ t) := by
  rw [show optMuonAV sgrad orth θ X₁ ξ t = fun ω ↦ optMuonAAlpha sgrad orth θ X₁ ξ t ω •
      optMuonAM sgrad orth θ X₁ ξ t ω from funext fun _ ↦ optMuonAV_apply ..]
  exact ((stronglyMeasurable_optMuonAAlpha hsgrad horth θ X₁ hξ t).mono
    ((sampleFiltration ξ hξ).mono (Nat.sub_le t 1))).smul
    (stronglyMeasurable_optMuonAM hsgrad horth θ X₁ hξ t)

private lemma stronglyMeasurable_sub_grad_optMuonAX {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad : Measurable gradf) (hsgrad : Measurable (Function.uncurry sgrad))
    (horth : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) {H : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hH : StronglyMeasurable[sampleFiltration ξ hξ t] H) :
    StronglyMeasurable[sampleFiltration ξ hξ t]
      (fun ω ↦ H ω - gradf (optMuonAX sgrad orth θ X₁ ξ t ω)) :=
  hH.sub (stronglyMeasurable_of_measurable_matrix (hgrad.comp
    (((stronglyMeasurable_optMuonAX hsgrad horth θ X₁ hξ t).mono
      ((sampleFiltration ξ hξ).mono (Nat.sub_le t 1))).measurable)))

/-- Adaptedness of $S_t = V_t - \nabla f(X_t)$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAS {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad : Measurable gradf) (hsgrad : Measurable (Function.uncurry sgrad))
    (horth : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAS gradf sgrad orth θ X₁ ξ t) := by
  rw [show optMuonAS gradf sgrad orth θ X₁ ξ t = fun ω ↦ optMuonAV sgrad orth θ X₁ ξ t ω -
      gradf (optMuonAX sgrad orth θ X₁ ξ t ω) from funext fun _ ↦ optMuonAS_apply ..]
  exact stronglyMeasurable_sub_grad_optMuonAX hgrad hsgrad horth θ X₁ hξ t
    (stronglyMeasurable_optMuonAV hsgrad horth θ X₁ hξ t)

/-- Adaptedness of $\varepsilon_t = G_t - \nabla f(X_t)$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAEps {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad : Measurable gradf) (hsgrad : Measurable (Function.uncurry sgrad))
    (horth : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAEps gradf sgrad orth θ X₁ ξ t) := by
  rw [show optMuonAEps gradf sgrad orth θ X₁ ξ t = fun ω ↦ optMuonAG sgrad orth θ X₁ ξ t ω -
      gradf (optMuonAX sgrad orth θ X₁ ξ t ω) from funext fun _ ↦ optMuonAEps_apply ..]
  exact stronglyMeasurable_sub_grad_optMuonAX hgrad hsgrad horth θ X₁ hξ t
    (stronglyMeasurable_optMuonAG hsgrad horth θ X₁ hξ t)

/-- Adaptedness of $U_t = \sum_{i=1}^t \bar{\gamma}_i \|S_i\|_F^2$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAU {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad : Measurable gradf) (hsgrad : Measurable (Function.uncurry sgrad))
    (horth : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAU gradf sgrad orth θ X₁ ξ t) := by
  rw [optMuonAU_def]
  refine Finset.stronglyMeasurable_fun_sum (Icc 1 t) fun i hi ↦ ?_
  have hle := (sampleFiltration ξ hξ).mono (Finset.mem_Icc.mp hi).2
  exact ((stronglyMeasurable_optMuonAGammaBar hsgrad horth θ X₁ hξ i).mono hle).mul
    ((continuous_norm.comp_stronglyMeasurable
      ((stronglyMeasurable_optMuonAS hgrad hsgrad horth θ X₁ hξ i).mono hle)).pow 2)

/-- Strong measurability of the pointwise Frobenius inner product of two strongly measurable matrix
functions. -/
theorem optMuonA_stronglyMeasurable_frob_inner {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : StronglyMeasurable A) (hB : StronglyMeasurable B) :
    StronglyMeasurable (fun ω ↦ ⟪A ω, B ω⟫_ℝ) := by
  rw [show (fun ω ↦ ⟪A ω, B ω⟫_ℝ) = fun ω ↦ ∑ i, ∑ j, A ω i j * B ω i j from by
    ext ω; exact Matrix.frobenius_real_inner_eq_sum_mul _ _]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable hA).mul
        (((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable hB)

/-- Integrability on a finite measure space from strong measurability and an a.e. nonnegativity and
upper bound. -/
theorem optMuonA_integrable_of_sm_nonneg_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hsm : StronglyMeasurable g) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ C) : Integrable g μ :=
  Integrable.of_bound hsm.aestronglyMeasurable C <| by
    filter_upwards [hC] with ω ⟨h0, hle⟩; rwa [Real.norm_eq_abs, abs_of_nonneg h0]

/-- Finite conjunction of almost-everywhere properties over a `Finset`. -/
theorem optMuonA_ae_ball_finset {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {p : Ω → ι → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, p ω i) :
    ∀ᵐ ω ∂μ, ∀ i ∈ s, p ω i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)
  | insert a s _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω h1 h2 i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact h1
    · exact h2 i hi'

/-- Index-shifting identity `∑ t ∈ Icc 2 (T + 1), f (t - 1) = ∑ j ∈ Icc 1 T, f j`. -/
theorem optMuonA_sum_Icc_shift_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 2 (T + 1), f (t - 1) = ∑ j ∈ Icc 1 T, f j := by
  induction T with
  | zero => simp
  | succ k ih =>
    have h1 : Icc 2 (k + 2) = insert (k + 2) (Icc 2 (k + 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have h2 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp : k + 2 ∉ Icc 2 (k + 1)),
      h2, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), show k + 2 - 1 = k + 1 by omega, ih]

end Papers.arxiv_2606_08783
