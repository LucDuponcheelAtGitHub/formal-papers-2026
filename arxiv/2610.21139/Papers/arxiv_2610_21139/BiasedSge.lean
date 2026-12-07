module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.BiasedSgeTraj
public import Papers.arxiv_2610_21139.KnownBiasSwitching

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Biased Stochastic Gradient Extrapolation (Theorem 1) and SGE Contraction Subroutine

Formalization of Section 3.1 (Theorem 1), Section 3.2 (`Eq. (3.4)`,
`Eq. (3.5)`), and Appendix A.1 of Gupta & Li,
`arXiv:2610.21139v1` (`main_arXiv.tex`), verified under standard Lean
axioms.

## Main declarations

- Master inequality: `sgeSingle_master_ineq`, `biasedSge_master_ineq`.
- Convergence rates (Theorem 1, `Eq. (3.2)`): `sgeSingle_general_eta_rate`,
  `biasedSge_general_eta_rate`, `sgeSingle_rate`, `biasedSge_rate`, `biasedSge_rate_random_init`,
  `sgeSingle_rate_of_grad_eq_zero`, `biasedSge_rate_of_grad_eq_zero`,
  `biasedSge_rate_false_for_large_eta`.
- Distance contraction (`Eq. (3.3)`) and Section 3.2 contraction subroutine:
  `sgeSingle_contraction_affine`, `biasedSge_contraction_of_radius`, `biasedSge_contraction`,
  `sgeIterCount`, `sgeContractSubroutine`, `sgeSingleX_eq_of_eq_lt`,
  `sgeContractSubroutine_eq_of_eq_lt`, `sgeContract_isDistanceContractionSubroutine`,
  `sgeContract_isDistanceContractionSubroutine_complexity_add_one`.

## Formalization notes

Theorem 1 states only the lower bound
`η₀ ≥ max {24 L, 54 cL / m + 162 cL² / (μ m²)}`, whereas Appendix A.1 upper-bounds `η₀ / 2` by
`(24 L + 54 cL / m + 162 cL² / (μ m²)) / 2`. Without an upper bound on `η₀`, `Eq. (3.2)`
fails for sufficiently large `η₀` (`biasedSge_rate_false_for_large_eta`).
`biasedSge_general_eta_rate` holds for arbitrary `η₀ ≥ sgeEtaMin μ L cL m`, while `biasedSge_rate`
and `biasedSge_rate_of_grad_eq_zero` include `η₀ ≤ sgeEtaSum μ L cL m` (satisfied in particular by
`η₀ = sgeEtaMin μ L cL m`).
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

universe u

/-! ### 1. Master Inequality and Single-Oracle Theorem 1 Rates -/

section SingleOracleRates

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable g P)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂P := by
  set c : ℝ := ∫ ω, g ω ∂P
  have h1 : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * c * g ω) P := hg2.sub (hg.const_mul (2 * c))
  have hnn : 0 ≤ ∫ ω, ((g ω) ^ 2 - 2 * c * g ω + c ^ 2) ∂P := integral_nonneg fun ω ↦ by
    rw [show (g ω) ^ 2 - 2 * c * g ω + c ^ 2 = (g ω - c) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add h1 (integrable_const _), integral_sub hg2 (hg.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  linarith

variable {d : ℕ} {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {so : StochasticOracle d Ξ}

private lemma integrable_sgeSingleZ_dist (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    Integrable (fun ω ↦ ‖sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t ω - xStar‖)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  ((memLp_sgeSingleZ hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).sub
    (memLp_const xStar)).norm.integrable one_le_two

private lemma integrable_sgeSingleZ_distSq (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    Integrable (fun ω ↦ ‖sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t ω - xStar‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  ((memLp_sgeSingleZ hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).sub
    (memLp_const xStar)).integrable_norm_pow (by decide)

private lemma integrable_sgeSingleX_distSq (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    Integrable (fun ω ↦ ‖sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω - xStar‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  ((memLp_sgeSingleX hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).sub
    (memLp_const xStar)).integrable_norm_pow (by decide)

omit [IsProbabilityMeasure ν] in
private lemma neg_inner_bias_le (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {u v w : EuclideanSpace ℝ (Fin d)} (hu : u ∈ X) (hv : v ∈ X) {a : ℝ} (ha : 0 ≤ a) :
    -inner ℝ ((so.meanGrad ν u - gradient f u) +
        a • ((so.meanGrad ν u - gradient f u) - (so.meanGrad ν v - gradient f v))) w ≤
      (1 + 2 * a) * so.bias * ‖w‖ := by
  set bu := so.meanGrad ν u - gradient f u; set bv := so.meanGrad ν v - gradient f v
  have hnorm : ‖bu + a • (bu - bv)‖ ≤ (1 + 2 * a) * so.bias := by
    have h1 := norm_add_le bu (a • (bu - bv))
    have h2 : ‖a • (bu - bv)‖ = a * ‖bu - bv‖ := by rw [norm_smul, Real.norm_of_nonneg ha]
    have h3 := norm_sub_le bu bv
    have hbu := hso.norm_meanGrad_sub_gradient_le hu
    have hbv := hso.norm_meanGrad_sub_gradient_le hv
    nlinarith
  exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg w))

private lemma sgeSingle_master_ineq_one (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀ : sgeEtaMin μ L so.stateModulus 1 ≤ η₀) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let xSeq := sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀
    let zSeq := sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀
    sgeA 1 * (∫ ω, (f (xSeq 1 ω) - f xStar) ∂P) +
        (sgeP μ η₀ 1 / 2) * (∫ ω, ‖zSeq 1 ω - xStar‖ ^ 2 ∂P) ≤
      (η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + (1 / 27) * (f x₀ - f xStar) +
        32 * (1 : ℝ) / μ * so.residualVarSq) +
      so.bias * ∑ t ∈ Finset.Icc (1 : ℕ) 1, (3 * (t : ℝ) - 2) * (∫ ω, ‖zSeq t ω - xStar‖ ∂P) := by
  intro P xSeq zSeq
  have hηL : 24 * L ≤ η₀ := (mul_twentyFour_le_sgeEtaMin μ L so.stateModulus 1).trans hη₀
  have hη₀_pos : 0 < η₀ := by linarith [hf.L_pos]
  have hpt : ∀ ω : ℕ → Ξ, (f (xSeq 1 ω) - f xStar) + (η₀ / 4) * ‖zSeq 1 ω - xStar‖ ^ 2 ≤
      ((η₀ / 2) * ‖x₀ - xStar‖ ^ 2 + so.bias * ‖zSeq 1 ω - xStar‖ +
        (2 / η₀) * ‖so.query x₀ (ω 0) - so.meanGrad ν x₀‖ ^ 2) +
        (-inner ℝ (so.query x₀ (ω 0) - so.meanGrad ν x₀) (x₀ - xStar)) := fun ω ↦ by
    have h1 := sge_step_one_bound hXne hXclosed hXconv sgeAlpha (sgeEta μ η₀) sgeTau
      (fun s x ↦ so.query x (ω s)) (so.meanGrad ν) x₀ xStar hf hxStar sgeAlpha_one sgeTau_one
      (sgeEta_one μ η₀) hηL
    have hb : -inner ℝ (so.meanGrad ν x₀ - gradient f x₀) (zSeq 1 ω - xStar) ≤
        so.bias * ‖zSeq 1 ω - xStar‖ :=
      ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (hso.norm_meanGrad_sub_gradient_le hx₀) (norm_nonneg _))
    dsimp only [xSeq, zSeq] at hb ⊢; rw [sgeSingleZ_def] at hb
    rw [sgeSingleX_def, sgeSingleZ_def]; linarith
  have hgap := integrable_sgeSingleX_objGap hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ 1
  have hz2 := integrable_sgeSingleZ_distSq hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ 1
  have hz1 := integrable_sgeSingleZ_dist hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ 1
  have hvar := sgeSingle_variance_bound hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀
    (t := 0) (r := 0) le_rfl
  simp only [sgeSingleX_zero, integral_const, probReal_univ, smul_eq_mul, one_mul] at hvar
  have hmart := sgeSingle_martingale_zero hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ 0
  have hmart_eq : (fun ω : ℕ → Ξ ↦
      inner ℝ (sgeAlpha 1 • (so.query x₀ (ω 0) - so.meanGrad ν x₀) -
        (1 + sgeAlpha 1) • (so.query x₀ (ω 0) - so.meanGrad ν x₀)) (x₀ - xStar)) =
      fun ω : ℕ → Ξ ↦ -inner ℝ (so.query x₀ (ω 0) - so.meanGrad ν x₀) (x₀ - xStar) :=
    funext fun _ ↦ by rw [sgeAlpha_one, zero_smul, add_zero, one_smul, zero_sub, inner_neg_left]
  simp only [Nat.zero_add, sgeSingleXPrev_zero, sgeSingleX_zero, sgeSingleZ_zero, hmart_eq] at hmart
  have hrhs1 : Integrable (fun ω ↦ (η₀ / 2) * ‖x₀ - xStar‖ ^ 2 +
      so.bias * ‖zSeq 1 ω - xStar‖) P := (integrable_const _).add (hz1.const_mul _)
  have hrhs2 : Integrable (fun ω ↦ (η₀ / 2) * ‖x₀ - xStar‖ ^ 2 +
      so.bias * ‖zSeq 1 ω - xStar‖ + (2 / η₀) * ‖so.query x₀ (ω 0) - so.meanGrad ν x₀‖ ^ 2) P :=
    hrhs1.add (hvar.1.const_mul _)
  have hint_le := integral_mono (hgap.add (hz2.const_mul _)) (hrhs2.add hmart.1) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hgap (hz2.const_mul _), integral_const_mul, integral_add hrhs2 hmart.1,
    hmart.2, add_zero, integral_add hrhs1 (hvar.1.const_mul _),
    integral_add (integrable_const _) (hz1.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_const_mul] at hint_le
  have hvar_mul : (2 / η₀) * ∫ ω, ‖so.query x₀ (ω 0) - so.meanGrad ν x₀‖ ^ 2 ∂P ≤
      (1 / 27) * (f x₀ - f xStar) + 32 / μ * so.residualVarSq := by
    have hc1 := sge_init_two_div_eta_le hf.mu_pos hf.mu_le_L Nat.one_pos hη₀
    simp only [Nat.cast_one, div_one] at hc1
    linarith [mul_le_mul_of_nonneg_left hvar.2 (by positivity : 0 ≤ 2 / η₀),
      mul_le_mul_of_nonneg_right (show (2 / η₀) * so.stateModulus ≤ 1 / 27 by linarith)
        (sub_nonneg.mpr (hmin hx₀)),
      mul_le_mul_of_nonneg_right (show 2 / η₀ ≤ 32 / μ by
        rw [div_le_div_iff₀ hη₀_pos hf.mu_pos]; linarith [hf.mu_le_L]) hso.residualVarSq_nonneg]
  simp only [sgeA_one, sgeP_one, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]; linarith

private lemma sgeSingle_master_ineq_two_le (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀ : sgeEtaMin μ L so.stateModulus 1 ≤ η₀) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {k : ℕ} (hk : 2 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let xSeq := sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀
    let zSeq := sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀
    sgeA k * (∫ ω, (f (xSeq k ω) - f xStar) ∂P) +
        (sgeP μ η₀ k / 2) * (∫ ω, ‖zSeq k ω - xStar‖ ^ 2 ∂P) ≤
      (η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + (1 / 27) * (f x₀ - f xStar) +
        32 * (k : ℝ) / μ * so.residualVarSq) +
      so.bias * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * (∫ ω, ‖zSeq t ω - xStar‖ ∂P) := by
  intro P xSeq zSeq
  let xpSeq := sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀
  let δ := fun r u (ω : ℕ → Ξ) ↦ so.query u (ω r) - so.meanGrad ν u
  let wGap := fun t ↦ sgeTheta t * (1 + sgeTau t) - sgeTheta (t + 1) * sgeTau (t + 1)
  let c1 := fun t ↦ 2 * sgeTheta (t + 1) * (1 + sgeAlpha (t + 1) ^ 2) / sgeEta μ η₀ (t + 1)
  let c2 := fun t ↦ 2 * sgeTheta (t + 2) * sgeAlpha (t + 2) ^ 2 / sgeEta μ η₀ (t + 2)
  have hηL : 24 * L ≤ η₀ := (mul_twentyFour_le_sgeEtaMin μ L so.stateModulus 1).trans hη₀
  have hημ : 24 * μ ≤ η₀ := by linarith [hf.mu_le_L]
  have hη₀_pos : 0 < η₀ := by linarith [hf.L_pos]
  let lhsF : (ℕ → Ξ) → ℝ := fun ω ↦ (sgeA k * (f (xSeq k ω) - f xStar) +
    ∑ t ∈ Finset.Ico 1 k, wGap t * (f (xSeq t ω) - f xStar)) +
    (sgeP μ η₀ k / 2) * ‖zSeq k ω - xStar‖ ^ 2
  let var0F : (ℕ → Ξ) → ℝ := fun ω ↦
    18 / (35 * η₀) * ‖δ 0 x₀ ω‖ ^ 2 + 40 / (39 * η₀) * ‖δ 1 x₀ ω‖ ^ 2
  let varSumF : (ℕ → Ξ) → ℝ := fun ω ↦
    ∑ t ∈ Finset.Ico 1 k, (c1 t * ‖δ t (xSeq t ω) ω‖ ^ 2 + c2 t * ‖δ (t + 1) (xSeq t ω) ω‖ ^ 2)
  let biasF : (ℕ → Ξ) → ℝ := fun ω ↦
    ∑ t ∈ Finset.Icc 1 k, so.bias * ((3 * (t : ℝ) - 2) * ‖zSeq t ω - xStar‖)
  let martF : (ℕ → Ξ) → ℝ := fun ω ↦ ∑ t ∈ Finset.range k, sgeTheta (t + 1) *
    inner ℝ (sgeAlpha (t + 1) • δ t (xpSeq t ω) ω -
      (1 + sgeAlpha (t + 1)) • δ t (xSeq t ω) ω) (zSeq t ω - xStar)
  have hpt : ∀ ω : ℕ → Ξ,
      lhsF ω ≤ ((η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + biasF ω) + (var0F ω + varSumF ω)) + martF ω :=
    fun ω ↦ by
      have hrec := sge_recursion_tight_init hXne hXclosed hXconv sgeAlpha (sgeEta μ η₀) sgeTau
        (fun s x ↦ so.query x (ω s)) (so.meanGrad ν) x₀ xStar hf hxStar sgeTheta hk sgeAlpha_one
        (sgeTau_nonneg le_rfl) (fun t ht ↦ sgeTau_pos (Finset.mem_Icc.mp ht).1)
        (fun t ht ↦ ⟨sgeTheta_nonneg t, sgeEta_pos hf.mu_pos.le hη₀_pos (Finset.mem_Icc.mp ht).1⟩)
        (fun t ht ↦ sgeAlpha_pos (Finset.mem_Icc.mp ht).1)
        (fun t ht ↦ sge_eta_rel hf.mu_pos.le (Finset.mem_Icc.mp ht).1)
        (fun t ht ↦ sge_lip_rel hf.mu_pos.le hf.L_pos.le hηL (Finset.mem_Icc.mp ht).1)
        (sge_lip_end hf.mu_pos.le hf.L_pos.le hηL hk)
        sgeTheta_one sgeTheta_two sgeAlpha_two (sgeEta_one μ η₀) (sgeEta_two μ η₀) hηL
      have hsc_sum : ∑ t ∈ Finset.Icc 1 k,
          (sgeTheta t * (1 + sgeTau t) * (f (xSeq t ω) - f xStar) -
            sgeTheta t * sgeTau t * (f (xSeq (t - 1) ω) - f xStar)) ≤
          ∑ t ∈ Finset.Icc 1 k, sgeTheta t * (sgeTau t * (f (xSeq t ω) - f (xSeq (t - 1) ω)) -
            (inner ℝ (gradient f (xSeq t ω)) (xStar - xSeq t ω) +
              μ / 2 * ‖xSeq t ω - xStar‖ ^ 2)) := Finset.sum_le_sum fun t _ ↦ by
        have hq := hf.quad_lower xStar (xSeq t ω); rw [norm_sub_rev xStar (xSeq t ω)] at hq
        linarith [mul_le_mul_of_nonneg_left
          (show f (xSeq t ω) - f xStar ≤ -(inner ℝ (gradient f (xSeq t ω)) (xStar - xSeq t ω) +
            μ / 2 * ‖xSeq t ω - xStar‖ ^ 2) by linarith) (sgeTheta_nonneg t)]
      have htel := sge_telescoping_gap_sum (fun t ↦ f (xSeq t ω) - f xStar) (by omega : 1 ≤ k)
      have hP_le : (sgeP μ η₀ k / 2) * ‖zSeq k ω - xStar‖ ^ 2 ≤
          (sgeTheta k / 2) * (sgeEta μ η₀ k / 2 + μ * sgeAlpha k) * ‖zSeq k ω - xStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [sgeP_le_theta_mul (η₀ := η₀) hf.mu_pos.le hk])
          (sq_nonneg _)
      have hbias_le : -(∑ t ∈ Finset.Icc 1 k, sgeTheta t *
            inner ℝ ((so.meanGrad ν (xSeq (t - 1) ω) - gradient f (xSeq (t - 1) ω)) +
              sgeAlpha t • ((so.meanGrad ν (xSeq (t - 1) ω) - gradient f (xSeq (t - 1) ω)) -
                (so.meanGrad ν (xpSeq (t - 1) ω) - gradient f (xpSeq (t - 1) ω))))
              (zSeq t ω - xStar)) ≤ biasF ω := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have h2 := mul_le_mul_of_nonneg_left (neg_inner_bias_le hso
          (sgeSingleX_mem X hXne hXclosed hXconv μ η₀ so hx₀ (t - 1) ω)
          (sgeSingleXPrev_mem X hXne hXclosed hXconv μ η₀ so hx₀ (t - 1) ω)
          (sgeAlpha_nonneg ht1) (w := zSeq t ω - xStar)) (sgeTheta_nonneg t)
        rw [show sgeTheta t * ((1 + 2 * sgeAlpha t) * so.bias * ‖zSeq t ω - xStar‖) =
            (sgeTheta t * (1 + 2 * sgeAlpha t)) * so.bias * ‖zSeq t ω - xStar‖ by ring,
          sgeTheta_mul_one_add_two_sgeAlpha ht1] at h2
        linarith
      have hmu_nn : 0 ≤ (sgeTheta k * μ) / 2 * ‖xSeq k ω - xStar‖ ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (sgeTheta_nonneg k) hf.mu_pos.le) zero_le_two)
          (sq_nonneg _)
      dsimp only at hrec
      simp_rw [show ∀ t, sgeX X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
          (fun s x ↦ so.query x (ω s)) x₀ t = xSeq t ω from fun _ ↦ (sgeSingleX_def ..).symm,
        show ∀ t, sgeXPrev X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
          (fun s x ↦ so.query x (ω s)) x₀ t = xpSeq t ω from fun _ ↦ (sgeSingleXPrev_def ..).symm,
        show ∀ t, sgeZ X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
          (fun s x ↦ so.query x (ω s)) x₀ t = zSeq t ω from fun _ ↦ (sgeSingleZ_def ..).symm,
        sgeTheta_one, sgeEta_one, one_mul] at hrec
      dsimp only [lhsF, wGap, var0F, varSumF, c1, c2, martF, δ]; linarith
  have hgap_int : ∀ t, Integrable (fun ω ↦ f (xSeq t ω) - f xStar) P :=
    fun t ↦ integrable_sgeSingleX_objGap hXne hXclosed hXconv hf hxStar hmin hso hx₀ t
  have htel_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico 1 k, wGap t * (f (xSeq t ω) - f xStar)) P :=
    integrable_finsetSum _ fun t _ ↦ (hgap_int t).const_mul _
  have hz2_int := integrable_sgeSingleZ_distSq hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀)
    hx₀ k
  have hlhs1_int : Integrable (fun ω ↦ sgeA k * (f (xSeq k ω) - f xStar) +
      ∑ t ∈ Finset.Ico 1 k, wGap t * (f (xSeq t ω) - f xStar)) P :=
    ((hgap_int k).const_mul _).add htel_int
  have hbias_int : Integrable biasF P := integrable_finsetSum _ fun t _ ↦
    ((integrable_sgeSingleZ_dist hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).const_mul
      _).const_mul _
  have hv : ∀ t r, t ≤ r → Integrable (fun ω ↦ ‖δ r (xSeq t ω) ω‖ ^ 2) P ∧
      ∫ ω, ‖δ r (xSeq t ω) ω‖ ^ 2 ∂P ≤
        so.stateModulus * (∫ ω, (f (xSeq t ω) - f xStar) ∂P) + so.residualVarSq :=
    fun _ _ h ↦ sgeSingle_variance_bound hXne hXclosed hXconv hf hxStar hmin hso hx₀ h
  have hv00 := hv 0 0 le_rfl; have hv01 := hv 0 1 (by omega)
  simp only [sgeSingleX_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
    xSeq] at hv00 hv01
  have hvar0_int : Integrable var0F P := (hv00.1.const_mul _).add (hv01.1.const_mul _)
  have hvarTerm_int : ∀ t ∈ Finset.Ico 1 k, Integrable (fun ω ↦
      c1 t * ‖δ t (xSeq t ω) ω‖ ^ 2 + c2 t * ‖δ (t + 1) (xSeq t ω) ω‖ ^ 2) P :=
    fun t _ ↦ ((hv t t le_rfl).1.const_mul _).add ((hv t (t + 1) (Nat.le_succ t)).1.const_mul _)
  have hvarSum_int : Integrable varSumF P := integrable_finsetSum _ hvarTerm_int
  have hmart_each := fun t ↦
    sgeSingle_martingale_zero hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ t
  have hmart_int : Integrable martF P :=
    integrable_finsetSum _ fun t _ ↦ (hmart_each t).1.const_mul _
  have hmart_zero : ∫ ω, martF ω ∂P = 0 := by
    rw [integral_finsetSum _ fun t _ ↦ (hmart_each t).1.const_mul _]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [integral_const_mul, (hmart_each t).2, mul_zero]
  have hrhs1 : Integrable (fun ω ↦ η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + biasF ω) P :=
    (integrable_const _).add hbias_int
  have hvarAll : Integrable (fun ω ↦ var0F ω + varSumF ω) P := hvar0_int.add hvarSum_int
  have hrhs2 : Integrable (fun ω ↦
      (η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + biasF ω) + (var0F ω + varSumF ω)) P := hrhs1.add hvarAll
  have hint := integral_mono (hlhs1_int.add (hz2_int.const_mul _)) (hrhs2.add hmart_int) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add hlhs1_int (hz2_int.const_mul _),
    integral_add ((hgap_int k).const_mul _) htel_int, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun t _ ↦ (hgap_int t).const_mul _,
    integral_add hrhs2 hmart_int, hmart_zero, add_zero, integral_add hrhs1 hvarAll,
    integral_add (integrable_const _) hbias_int, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_add hvar0_int hvarSum_int] at hint
  simp_rw [integral_const_mul] at hint
  have hbias_int_eq : ∫ ω, biasF ω ∂P =
      so.bias * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * (∫ ω, ‖zSeq t ω - xStar‖ ∂P) := by
    rw [integral_finsetSum _ fun t _ ↦
        ((integrable_sgeSingleZ_dist hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).const_mul
          _).const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, integral_const_mul]
  have hvar0_le : ∫ ω, var0F ω ∂P ≤
      (1 / 27) * (f x₀ - f xStar) + (18 / (35 * η₀) + 40 / (39 * η₀)) * so.residualVarSq := by
    rw [integral_add (hv00.1.const_mul _) (hv01.1.const_mul _), integral_const_mul,
      integral_const_mul]
    have h3 := sge_init_state_var_le hf.mu_pos hf.mu_le_L hso.stateModulus_nonneg Nat.one_pos hη₀
    simp only [Nat.cast_one, div_one] at h3
    linarith [mul_le_mul_of_nonneg_left hv00.2 (by positivity : 0 ≤ 18 / (35 * η₀)),
      mul_le_mul_of_nonneg_left hv01.2 (by positivity : 0 ≤ 40 / (39 * η₀)),
      mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr (hmin hx₀))]
  have hvarSum_le : ∫ ω, varSumF ω ∂P ≤
      (∑ t ∈ Finset.Ico 1 k, wGap t * (∫ ω, (f (xSeq t ω) - f xStar) ∂P)) +
      (∑ r ∈ Finset.Ico 1 k, sgeQ μ η₀ r) * so.residualVarSq := by
    dsimp only [varSumF]
    rw [integral_finsetSum _ hvarTerm_int, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [integral_add ((hv t t le_rfl).1.const_mul _) ((hv t (t + 1) (Nat.le_succ t)).1.const_mul _),
      integral_const_mul, integral_const_mul]
    have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have hc1_nn : 0 ≤ c1 t := by
      dsimp only [c1]
      have hθ := sgeTheta_nonneg (t + 1)
      have hη := (sgeEta_pos hf.mu_pos.le hη₀_pos (show 1 ≤ t + 1 by omega)).le
      positivity
    have hc2_nn : 0 ≤ c2 t := by
      dsimp only [c2]
      have hθ := sgeTheta_nonneg (t + 2)
      have hη := (sgeEta_pos hf.mu_pos.le hη₀_pos (show 1 ≤ t + 2 by omega)).le
      positivity
    have ha := mul_le_mul_of_nonneg_left (hv t t le_rfl).2 hc1_nn
    have hb := mul_le_mul_of_nonneg_left (hv t (t + 1) (Nat.le_succ t)).2 hc2_nn
    have habs := sge_state_var_absorption hf.mu_pos hf.mu_le_L hso.stateModulus_nonneg Nat.one_pos
      hη₀ (t := t + 1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_one, div_one] at habs
    have hmul := mul_le_mul_of_nonneg_right
      (show so.stateModulus * sgeQ μ η₀ t ≤ wGap t by dsimp only [wGap]; linarith)
      (integral_nonneg (μ := P) fun ω ↦ sub_nonneg.mpr (hmin (sgeSingleX_mem X hXne hXclosed
        hXconv μ η₀ so hx₀ t ω)))
    rw [sgeQ_def] at hmul ⊢; dsimp only [c1, c2] at ha hb ⊢; linarith
  have hsum := sge_residual_var_sum_le (m := 1) hf.mu_pos hημ Nat.one_pos (by omega : 1 ≤ k)
  simp only [Nat.cast_one, div_one, mul_one] at hsum
  have hres_le := mul_le_mul_of_nonneg_right hsum hso.residualVarSq_nonneg
  rw [hbias_int_eq] at hint; linarith

/-- Master expectation inequality (`Eq. (A.15)`) for single-oracle biased SGE for all
`k ≥ 1`. -/
theorem sgeSingle_master_ineq (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀ : sgeEtaMin μ L so.stateModulus 1 ≤ η₀) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let xSeq := sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀
    let zSeq := sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀
    sgeA k * (∫ ω, (f (xSeq k ω) - f xStar) ∂P) +
        (sgeP μ η₀ k / 2) * (∫ ω, ‖zSeq k ω - xStar‖ ^ 2 ∂P) ≤
      (η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + (1 / 27) * (f x₀ - f xStar) +
        32 * (k : ℝ) / μ * so.residualVarSq) +
      so.bias * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * (∫ ω, ‖zSeq t ω - xStar‖ ∂P) := by
  by_cases h1 : k = 1
  · subst h1; simpa only [Nat.cast_one] using
      sgeSingle_master_ineq_one hXne hXclosed hXconv hf hxStar hmin hso hη₀ hx₀
  · exact sgeSingle_master_ineq_two_le hXne hXclosed hXconv hf hxStar hmin hso hη₀ hx₀ (by omega)

/-- General-`η₀` convergence rate of single-oracle biased SGE for any
`η₀ ≥ sgeEtaMin μ L so.stateModulus 1` and `k ≥ 1`, without assuming `gradient f xStar = 0`. -/
theorem sgeSingle_general_eta_rate (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀ : sgeEtaMin μ L so.stateModulus 1 ≤ η₀) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    ∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω) - f xStar) ∂P ≤
      (3 * η₀ / ((k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
      (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (f x₀ - f xStar) +
      (192 * so.residualVarSq) / (μ * ((k : ℝ) + 2)) +
      216 * so.bias ^ 2 / μ := by
  intro P
  let xSeq := sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀
  let zSeq := sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀
  let Γ : ℕ → ℝ := fun t ↦
    η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + (1 / 27) * (f x₀ - f xStar) + 32 * (t : ℝ) / μ * so.residualVarSq
  have hημ : 24 * μ ≤ η₀ := by
    linarith [mul_twentyFour_le_sgeEtaMin μ L so.stateModulus 1, hf.mu_le_L]
  have hη₀_pos : 0 < η₀ := by linarith [hf.mu_pos]
  have hΓ_nn : 0 ≤ Γ k := by
    have := sub_nonneg.mpr (hmin hx₀); have := hf.mu_pos; have := hso.residualVarSq_nonneg
    dsimp only [Γ]; positivity
  have hΓ_mono : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ k → Γ i ≤ Γ j := fun {i j} _ hij _ ↦ by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i : ℝ) ≤ j)
      (by have := hf.mu_pos; have := hso.residualVarSq_nonneg
          positivity : 0 ≤ 32 / μ * so.residualVarSq)
    dsimp only [Γ]; linarith [show 32 * (i : ℝ) / μ * so.residualVarSq =
      (i : ℝ) * (32 / μ * so.residualVarSq) by ring,
      show 32 * (j : ℝ) / μ * so.residualVarSq = (j : ℝ) * (32 / μ * so.residualVarSq) by ring]
  have hRk := sge_self_bounding_bias (E_z := fun t ↦ ∫ ω, ‖zSeq t ω - xStar‖ ∂P)
    (E_zSq := fun t ↦ ∫ ω, ‖zSeq t ω - xStar‖ ^ 2 ∂P) hf.mu_pos hημ hso.bias_nonneg hΓ_nn hΓ_mono
    (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun t _ ↦ sq_integral_le_integral_sq
      (integrable_sgeSingleZ_dist hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ t)
      (integrable_sgeSingleZ_distSq hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ t))
    (fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hm := sgeSingle_master_ineq hXne hXclosed hXconv hf hxStar hmin hso hη₀ hx₀ ht1
      have hgap_nn : 0 ≤ sgeA t * (∫ ω, (f (xSeq t ω) - f xStar) ∂P) :=
        mul_nonneg (sgeA_pos ht1).le (integral_nonneg fun ω ↦
          sub_nonneg.mpr (hmin (sgeSingleX_mem X hXne hXclosed hXconv μ η₀ so hx₀ t ω)))
      dsimp only [Γ]; linarith)
  have hmk := sgeSingle_master_ineq hXne hXclosed hXconv hf hxStar hmin hso hη₀ hx₀ hk
  have hz_nn : 0 ≤ (sgeP μ η₀ k / 2) * (∫ ω, ‖zSeq k ω - xStar‖ ^ 2 ∂P) :=
    mul_nonneg (div_nonneg (sgeP_pos hf.mu_pos.le hη₀_pos hk).le zero_le_two)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hdiv := (le_div_iff₀' (sgeA_pos hk)).mpr (show sgeA k * (∫ ω, (f (xSeq k ω) - f xStar) ∂P) ≤
    2 * Γ k + 72 * (k : ℝ) ^ 2 * so.bias ^ 2 / μ by dsimp only [Γ] at hRk ⊢; linarith)
  have hbias_term : (72 * (k : ℝ) ^ 2 * so.bias ^ 2 / μ) / sgeA k ≤ 216 * so.bias ^ 2 / μ := by
    rw [sgeA_def, show (72 * (k : ℝ) ^ 2 * so.bias ^ 2 / μ) / ((k : ℝ) * ((k : ℝ) + 2) / 3) =
        ((k : ℝ) / ((k : ℝ) + 2)) * (216 * so.bias ^ 2 / μ) by
      field_simp [hk_pos.ne', hk2_pos.ne', hf.mu_pos.ne']; ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((div_le_one hk2_pos).mpr (by linarith)) (by have := hf.mu_pos; positivity)
  have hΓ_div : (2 * Γ k) / sgeA k = (3 * η₀ / ((k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
      (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (f x₀ - f xStar) +
      (192 * so.residualVarSq) / (μ * ((k : ℝ) + 2)) := by
    rw [sgeA_def]; dsimp only [Γ]; field_simp [hk_pos.ne', hk2_pos.ne', hf.mu_pos.ne']; ring
  rw [add_div, hΓ_div] at hdiv; linarith

/-- First inequality of Theorem 1 (`Eq. (3.2)`) for single-oracle biased SGE, without
assuming `gradient f xStar = 0`. -/
theorem sgeSingle_rate (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀_lo : sgeEtaMin μ L so.stateModulus 1 ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    ∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω) - f xStar) ∂P ≤
      (72 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
        162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
      (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (f x₀ - f xStar) +
      (192 * so.residualVarSq) / (μ * ((k : ℝ) + 2)) +
      216 * so.bias ^ 2 / μ := by
  have hgen := sgeSingle_general_eta_rate hXne hXclosed hXconv hf hxStar hmin hso hη₀_lo hx₀ hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hη_le : 3 * η₀ / ((k : ℝ) * ((k : ℝ) + 2)) ≤
      72 * L / ((k : ℝ) * ((k : ℝ) + 2)) + 162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
      486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2)) := by
    rw [sgeEtaSum_def] at hη₀_hi; simp only [Nat.cast_one, div_one, one_pow, mul_one] at hη₀_hi
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη₀_hi
      (by norm_num : (0 : ℝ) ≤ 3)) (mul_nonneg hk_pos.le hk2_pos.le)).trans_eq ?_
    field_simp [hk_pos.ne', hk2_pos.ne', hf.mu_pos.ne']; ring
  linarith [mul_le_mul_of_nonneg_right hη_le (sq_nonneg ‖x₀ - xStar‖)]

/-- Second inequality of Theorem 1 (`Eq. (3.2)`) for single-oracle biased SGE under
`gradient f xStar = 0`. -/
theorem sgeSingle_rate_of_grad_eq_zero (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀_lo : sgeEtaMin μ L so.stateModulus 1 ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    ∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω) - f xStar) ∂P ≤
      (73 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
        162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
      (192 * so.residualVarSq) / (μ * ((k : ℝ) + 2)) +
      216 * so.bias ^ 2 / μ := by
  have hr := sgeSingle_rate hXne hXclosed hXconv hf hxStar hmin hso hη₀_lo hη₀_hi hx₀ hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (sub_le_half_L_norm_sub_sq_of_grad_eq_zero hf hgrad x₀)
    (by positivity : 0 ≤ 2 / (9 * (k : ℝ) * ((k : ℝ) + 2)))
  have hL : 0 ≤ L / ((k : ℝ) * ((k : ℝ) + 2)) * ‖x₀ - xStar‖ ^ 2 := by have := hf.L_pos; positivity
  have hid : (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (L / 2 * ‖x₀ - xStar‖ ^ 2) =
      (1 / 9) * (L / ((k : ℝ) * ((k : ℝ) + 2)) * ‖x₀ - xStar‖ ^ 2) := by
    field_simp [hk_pos.ne', hk2_pos.ne']
  linarith [show (73 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
      162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
      486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 =
    (72 * L / ((k : ℝ) * ((k : ℝ) + 2)) + 162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
      486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
    (L / ((k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 by ring]

end SingleOracleRates

/-! ### 2. Mini-Batch Theorem 1 Statements (`thm:sge`) and Large-`η₀` Counterexample -/

section MinibatchRates

variable {d : ℕ} {Ξ : Type u}

private lemma minibatch_bias_eq (so : StochasticOracle d Ξ) (m : ℕ) :
    (minibatchOracle so m).bias = so.bias := by rw [minibatchOracle_def]

private lemma minibatch_stateModulus_eq (so : StochasticOracle d Ξ) (m : ℕ) :
    (minibatchOracle so m).stateModulus = so.stateModulus / (m : ℝ) := by rw [minibatchOracle_def]

private lemma minibatch_residualVarSq_eq (so : StochasticOracle d Ξ) (m : ℕ) :
    (minibatchOracle so m).residualVarSq = so.residualVarSq / (m : ℝ) := by rw [minibatchOracle_def]

private lemma minibatch_eta_lo {μ L η₀ : ℝ} {so : StochasticOracle d Ξ} {m : ℕ}
    (h : sgeEtaMin μ L so.stateModulus m ≤ η₀) :
    sgeEtaMin μ L (minibatchOracle so m).stateModulus 1 ≤ η₀ := by
  rw [minibatch_stateModulus_eq]; simpa only [sgeEtaMin_div_one] using h

private lemma minibatch_eta_hi {μ L η₀ : ℝ} {so : StochasticOracle d Ξ} {m : ℕ}
    (h : η₀ ≤ sgeEtaSum μ L so.stateModulus m) :
    η₀ ≤ sgeEtaSum μ L (minibatchOracle so m).stateModulus 1 := by
  rw [minibatch_stateModulus_eq]; simpa only [sgeEtaSum_div_one] using h

private lemma minibatch_rate_terms_eq {μ cL σ : ℝ} {m k : ℕ} (hμ : 0 < μ) (hm : 0 < m)
    (hk : 1 ≤ k) :
    162 * (cL / (m : ℝ)) / ((k : ℝ) * ((k : ℝ) + 2)) =
        162 * cL / ((m : ℝ) * (k : ℝ) * ((k : ℝ) + 2)) ∧
      486 * (cL / (m : ℝ)) ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2)) =
        486 * cL ^ 2 / (μ * (m : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) + 2)) ∧
      192 * (σ / (m : ℝ)) / (μ * ((k : ℝ) + 2)) =
        192 * σ / (μ * (m : ℝ) * ((k : ℝ) + 2)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  exact ⟨by field_simp [hm_ne, hk_ne, hk2_ne], by field_simp [hm_ne, hk_ne, hk2_ne, hμ.ne'],
    by field_simp [hm_ne, hk2_ne, hμ.ne']⟩

variable [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {so : StochasticOracle d Ξ}

/-- Master expectation inequality (`Eq. (A.15)`) for mini-batch biased SGE (`m ≥ 1`,
`k ≥ 1`). -/
theorem biasedSge_master_ineq (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {m : ℕ}
    (hm : 0 < m) {η₀ : ℝ} (hη₀ : sgeEtaMin μ L so.stateModulus m ≤ η₀)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    let xSeq := sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀
    let zSeq := sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀
    sgeA k * (∫ ω, (f (xSeq k ω) - f xStar) ∂P) +
        (sgeP μ η₀ k / 2) * (∫ ω, ‖zSeq k ω - xStar‖ ^ 2 ∂P) ≤
      (η₀ / 2 * ‖x₀ - xStar‖ ^ 2 + (1 / 27) * (f x₀ - f xStar) +
        32 * (k : ℝ) / (μ * (m : ℝ)) * so.residualVarSq) +
      so.bias * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * (∫ ω, ‖zSeq t ω - xStar‖ ∂P) := by
  have h := sgeSingle_master_ineq hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) (minibatch_eta_lo hη₀) hx₀ hk
  rw [minibatch_residualVarSq_eq, minibatch_bias_eq,
    show 32 * (k : ℝ) / μ * (so.residualVarSq / (m : ℝ)) =
      32 * (k : ℝ) / (μ * (m : ℝ)) * so.residualVarSq by
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp [this, hf.mu_pos.ne']] at h
  simpa only [sgeTrajX_def, sgeTrajZ_def] using h

/-- General-`η₀` Theorem 1 convergence rate for mini-batch biased SGE (`m ≥ 1`, `k ≥ 1`, any
`η₀ ≥ sgeEtaMin μ L so.stateModulus m`, without assuming `gradient f xStar = 0`). -/
theorem biasedSge_general_eta_rate (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {m : ℕ}
    (hm : 0 < m) {η₀ : ℝ} (hη₀ : sgeEtaMin μ L so.stateModulus m ≤ η₀)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ k ω) - f xStar) ∂P ≤
      (3 * η₀ / ((k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
      (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (f x₀ - f xStar) +
      (192 * so.residualVarSq) / (μ * (m : ℝ) * ((k : ℝ) + 2)) +
      216 * so.bias ^ 2 / μ := by
  have h := sgeSingle_general_eta_rate hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) (minibatch_eta_lo hη₀) hx₀ hk
  rw [minibatch_residualVarSq_eq, minibatch_bias_eq,
    (minibatch_rate_terms_eq hf.mu_pos hm hk (cL := so.stateModulus) (σ := so.residualVarSq)).2.2]
    at h
  simpa only [sgeTrajX_def] using h

/-- Theorem 1 (first inequality of `Eq. (3.2)`): mini-batch biased SGE
rate without assuming `gradient f xStar = 0`, for `sgeEtaMin ≤ η₀ ≤ sgeEtaSum`. -/
theorem biasedSge_rate (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {m : ℕ}
    (hm : 0 < m) {η₀ : ℝ} (hη₀_lo : sgeEtaMin μ L so.stateModulus m ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus m)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ k ω) - f xStar) ∂P ≤
      (72 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
        162 * so.stateModulus / ((m : ℝ) * (k : ℝ) * ((k : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (μ * (m : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) + 2))) *
          ‖x₀ - xStar‖ ^ 2 +
      (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (f x₀ - f xStar) +
      (192 * so.residualVarSq) / (μ * (m : ℝ) * ((k : ℝ) + 2)) +
      216 * so.bias ^ 2 / μ := by
  have h := sgeSingle_rate hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) (minibatch_eta_lo hη₀_lo)
    (minibatch_eta_hi hη₀_hi) hx₀ hk
  obtain ⟨h1, h2, h3⟩ := minibatch_rate_terms_eq hf.mu_pos hm hk
    (cL := so.stateModulus) (σ := so.residualVarSq)
  rw [minibatch_stateModulus_eq, minibatch_residualVarSq_eq, minibatch_bias_eq, h1, h2, h3] at h
  simpa only [sgeTrajX_def] using h

/-- Random-warm-start version of `biasedSge_rate` for an independent `X`-valued `L²` random
initialization `Y : Ω₀ → EuclideanSpace ℝ (Fin d)`. -/
theorem biasedSge_rate_random_init {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {m : ℕ}
    (hm : 0 < m) {η₀ : ℝ} (hη₀_lo : sgeEtaMin μ L so.stateModulus m ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus m) {k : ℕ} (hk : 1 ≤ k)
    {Y : Ω₀ → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y) (hY_mem : ∀ ω₀, Y ω₀ ∈ X)
    (hY_lp : MemLp Y 2 P₀) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    Integrable (fun p : Ω₀ × (ℕ → (Fin m → Ξ)) ↦
        f (sgeTrajX X hXne hXclosed hXconv μ η₀ so m (Y p.1) k p.2) - f xStar) (P₀.prod P) ∧
      ∫ p : Ω₀ × (ℕ → (Fin m → Ξ)),
          (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so m (Y p.1) k p.2) - f xStar) ∂(P₀.prod P) ≤
        (72 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
          162 * so.stateModulus / ((m : ℝ) * (k : ℝ) * ((k : ℝ) + 2)) +
          486 * so.stateModulus ^ 2 / (μ * (m : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) + 2))) *
            (∫ ω₀, ‖Y ω₀ - xStar‖ ^ 2 ∂P₀) +
        (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (∫ ω₀, (f (Y ω₀) - f xStar) ∂P₀) +
        ((192 * so.residualVarSq) / (μ * (m : ℝ) * ((k : ℝ) + 2)) + 216 * so.bias ^ 2 / μ) :=
  integral_objGap_prod_le_of_pointwise_affine hf hmin
    (measurable_sgeTrajX_uncurry X hXne hXclosed hXconv μ η₀ hso.measurable_uncurry_query m k)
    (fun _ hx₀ ω ↦ sgeTrajX_mem X hXne hXclosed hXconv μ η₀ so m hx₀ k ω)
    (fun x₀ hx₀ ↦ ⟨integrable_sgeTrajX_objGap hXne hXclosed hXconv hf hxStar hmin hso hm hx₀ k, by
      linarith [biasedSge_rate hXne hXclosed hXconv hf hxStar hmin hso hm hη₀_lo hη₀_hi hx₀ hk]⟩)
    hY_meas hY_mem hY_lp

/-- Theorem 1 (second inequality of `Eq. (3.2)`): mini-batch biased
SGE rate under `gradient f xStar = 0`. -/
theorem biasedSge_rate_of_grad_eq_zero (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {m : ℕ} (hm : 0 < m) {η₀ : ℝ}
    (hη₀_lo : sgeEtaMin μ L so.stateModulus m ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus m)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ k ω) - f xStar) ∂P ≤
      (73 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
        162 * so.stateModulus / ((m : ℝ) * (k : ℝ) * ((k : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (μ * (m : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) + 2))) *
          ‖x₀ - xStar‖ ^ 2 +
      (192 * so.residualVarSq) / (μ * (m : ℝ) * ((k : ℝ) + 2)) +
      216 * so.bias ^ 2 / μ := by
  have h := sgeSingle_rate_of_grad_eq_zero hXne hXclosed hXconv hf hxStar hmin hgrad
    (isMixedFidelityOracle_minibatchOracle ν hso hm) (minibatch_eta_lo hη₀_lo)
    (minibatch_eta_hi hη₀_hi) hx₀ hk
  obtain ⟨h1, h2, h3⟩ := minibatch_rate_terms_eq hf.mu_pos hm hk
    (cL := so.stateModulus) (σ := so.residualVarSq)
  rw [minibatch_stateModulus_eq, minibatch_residualVarSq_eq, minibatch_bias_eq, h1, h2, h3] at h
  simpa only [sgeTrajX_def] using h

end MinibatchRates

section LargeEtaCounterexample

private lemma sge_quad_drift_le {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : ‖x₀‖ = 1)
    (G : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hG : ∀ s x, G s x = x) :
    let xp := sgeXPrev Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 sgeAlpha
      (sgeEta 1 10000) sgeTau G x₀
    let x := sgeX Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 sgeAlpha
      (sgeEta 1 10000) sgeTau G x₀
    let z := sgeZ Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 sgeAlpha
      (sgeEta 1 10000) sgeTau G x₀
    ∀ t ≤ 13, ‖xp t - x₀‖ ≤ 30 * (t : ℝ) / 10000 ∧
      ‖x t - x₀‖ ≤ 30 * (t : ℝ) / 10000 ∧ ‖z t - x₀‖ ≤ 30 * (t : ℝ) / 10000 := by
  intro xp x z t; induction t with
  | zero => intro _; simp [xp, x, z, sgeXPrev_zero, sgeX_zero, sgeZ_zero]
  | succ t ih =>
      intro ht; obtain ⟨hxp, hx, hz⟩ := ih (by omega)
      have ht_le : (t : ℝ) ≤ 12 := by exact_mod_cast (by omega : t ≤ 12)
      set α := sgeAlpha (t + 1); set η := sgeEta 1 10000 (t + 1); set τ := sgeTau (t + 1)
      have hα_nn : 0 ≤ α := sgeAlpha_nonneg (by omega)
      have hα_le : α ≤ 1 := by
        rw [show α = ((t + 1 : ℕ) - 1 : ℝ) / (t + 1 : ℕ) from sgeAlpha_def (t + 1),
          div_le_one (by positivity)]; linarith
      have hη_lb : (10000 : ℝ) / 13 ≤ η :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ht)).trans
          (div_le_sgeEta (μ := 1) (η₀ := 10000) zero_le_one (t + 1))
      have hαη_pos : 0 < α + η := by linarith
      have hτ_nn : 0 ≤ τ := sgeTau_nonneg (by omega)
      have hz_diff : z (t + 1) - z t =
          (1 / (α + η)) • (α • (x t - z t) - (x t + α • (x t - xp t))) := by
        have hz_s : z (t + 1) = (1 / (α + η)) • (α • x t + η • z t - (x t + α • (x t - xp t))) := by
          dsimp only [z, x, xp]
          rw [sgeZ_succ, proxQuadStep_def, euclidProj_eq_self _ _ _ (Set.mem_univ _),
            sgeTildeG_succ, hG, hG, one_mul]
        rw [hz_s, ← sub_eq_zero, ← smul_right_inj hαη_pos.ne', smul_zero, smul_sub, smul_sub,
          smul_smul, smul_smul, mul_one_div_cancel hαη_pos.ne', one_smul]; module
      have hxz : ‖x t - z t‖ ≤ 60 * (t : ℝ) / 10000 := by
        have := norm_sub_le (x t - x₀) (z t - x₀); rw [sub_sub_sub_cancel_right] at this; linarith
      have hxxp : ‖x t - xp t‖ ≤ 60 * (t : ℝ) / 10000 := by
        have := norm_sub_le (x t - x₀) (xp t - x₀); rw [sub_sub_sub_cancel_right] at this; linarith
      have hxn : ‖x t‖ ≤ 1 + 30 * (t : ℝ) / 10000 := by
        have := norm_add_le x₀ (x t - x₀); rw [add_sub_cancel, hx₀] at this; linarith
      have hnum : ‖α • (x t - z t) - (x t + α • (x t - xp t))‖ ≤ 2 := by
        have h1 := norm_sub_le (α • (x t - z t)) (x t + α • (x t - xp t))
        have h2 := norm_add_le (x t) (α • (x t - xp t))
        rw [norm_smul, Real.norm_of_nonneg hα_nn] at h1 h2
        nlinarith [norm_nonneg (x t - z t), norm_nonneg (x t - xp t)]
      have hz_step : ‖z (t + 1) - z t‖ ≤ 30 / 10000 := by
        rw [hz_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hinv : 1 / (α + η) ≤ 13 / 10000 := by
          rw [div_le_div_iff₀ hαη_pos (by norm_num : (0 : ℝ) < 10000)]; linarith
        nlinarith [norm_nonneg (α • (x t - z t) - (x t + α • (x t - xp t)))]
      have hz_next : ‖z (t + 1) - x₀‖ ≤ 30 * ((t + 1 : ℕ) : ℝ) / 10000 := by
        have := norm_add_le (z t - x₀) (z (t + 1) - z t)
        rw [show (z t - x₀) + (z (t + 1) - z t) = z (t + 1) - x₀ by abel] at this
        push_cast; linarith
      have hx_next : ‖x (t + 1) - x₀‖ ≤ 30 * ((t + 1 : ℕ) : ℝ) / 10000 := by
        have hx_diff : x (t + 1) - x₀ = (1 / (1 + τ)) • ((z (t + 1) - x₀) + τ • (x t - x₀)) := by
          have hxs : x (t + 1) = (1 / (1 + τ)) • (z (t + 1) + τ • x t) := sgeX_succ ..
          rw [hxs, ← sub_eq_zero, ← smul_right_inj (show (1 + τ) ≠ 0 by linarith), smul_zero,
            smul_sub, smul_sub, smul_smul, smul_smul, mul_one_div_cancel (by linarith), one_smul]
          module
        rw [hx_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have htri := norm_add_le (z (t + 1) - x₀) (τ • (x t - x₀))
        rw [norm_smul, Real.norm_of_nonneg hτ_nn] at htri
        have hmul := mul_le_mul_of_nonneg_left (htri.trans (show ‖z (t + 1) - x₀‖ +
            τ * ‖x t - x₀‖ ≤ (1 + τ) * (30 * ((t + 1 : ℕ) : ℝ) / 10000) by
          have : 30 * (t : ℝ) / 10000 ≤ 30 * ((t + 1 : ℕ) : ℝ) / 10000 := by push_cast; linarith
          nlinarith)) (by positivity : 0 ≤ 1 / (1 + τ))
        rwa [← mul_assoc, one_div_mul_cancel (by linarith : (1 + τ) ≠ 0), one_mul] at hmul
      exact ⟨by dsimp only [xp]; rw [sgeXPrev_succ]; push_cast; linarith, hx_next, hz_next⟩

/-- Genuine-carrier counterexample showing that Theorem 1 (`Eq. (3.2)`)
fails without an upper bound on `η₀`: on `X = Set.univ ⊆ ℝ¹` with `f x = (1 / 2) ‖x‖²` (`μ = L = 1`,
`xStar = 0`, `gradient f 0 = 0`), the exact noiseless unbiased gradient oracle
(`cL = σ_*² = B = 0`), `m = 1`, `‖x₀ - xStar‖ = 1`, `k = 13 ≥ 3`, and
`η₀ = 10000 ≥ sgeEtaMin 1 1 0 1`, the expected suboptimality strictly exceeds the right-hand sides
of `Eq. (3.2)`. -/
theorem biasedSge_rate_false_for_large_eta :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 : ℝ) / 2 * ‖x - 0‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let so : StochasticOracle 1 Unit := exactGradientOracle Unit f 1
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦ Measure.dirac ()
    IsSmoothStronglyConvex 1 1 f ∧ IsMinOn f X 0 ∧ gradient f 0 = 0 ∧
      IsMixedFidelityOracle (Measure.dirac ()) X f (f 0) so ∧
      sgeEtaMin 1 1 so.stateModulus 1 ≤ 10000 ∧
      (73 * (1 : ℝ) / ((13 : ℝ) * ((13 : ℝ) + 2)) +
        162 * so.stateModulus / ((1 : ℝ) * (13 : ℝ) * ((13 : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (13 : ℝ) * ((13 : ℝ) + 2))) *
          ‖x₀ - 0‖ ^ 2 +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((13 : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1 <
      ∫ ω, (f (sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 10000 so 1 x₀ 13 ω) -
        f 0) ∂P := by
  intro X f x₀ so P
  have hf : IsSmoothStronglyConvex 1 1 f :=
    isSmoothStronglyConvex_half_mul_norm_sub_sq zero_lt_one 0
  have hmin : IsMinOn f X 0 := fun y _ ↦ by dsimp only [f]; simp
  have hso : IsMixedFidelityOracle (Measure.dirac ()) X f (f 0) so :=
    isMixedFidelityOracle_exactGradientOracle _ X hf.hasLipschitzGrad.continuous_grad.measurable
      _ zero_le_one
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  refine ⟨hf, hmin, by rw [gradient_half_mul_norm_sub_sq]; simp, hso,
    by dsimp only [so]; rw [sgeEtaMin_def, exactGradientOracle_def]; norm_num, ?_⟩
  have hpt : ∀ ω : ℕ → (Fin 1 → Unit), (961 / 1000 : ℝ) ^ 2 / 2 ≤
      f (sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 10000 so 1 x₀ 13 ω) - f 0 :=
    fun ω ↦ by
      have hG : ∀ s x, (minibatchOracle so 1).query x (ω s) = x := fun s x ↦ by
        dsimp only [so, f]; rw [minibatchOracle_def, exactGradientOracle_def]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
          div_one, one_smul]
        rw [gradient_half_mul_norm_sub_sq]; simp
      set y := sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 10000 so 1 x₀ 13 ω
      have hdrift : ‖y - x₀‖ ≤ 30 * (13 : ℝ) / 10000 := by
        have h := (sge_quad_drift_le hx₀ (fun s x ↦ (minibatchOracle so 1).query x (ω s))
          hG 13 le_rfl).2.1
        simpa only [y, X, sgeTrajX_def, sgeSingleX_def, Nat.cast_ofNat] using h
      have hnorm : (961 / 1000 : ℝ) ≤ ‖y‖ := by
        have htri := norm_add_le y (x₀ - y)
        rw [add_sub_cancel, hx₀, norm_sub_rev] at htri; norm_num at hdrift; linarith
      dsimp only [f]; simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
      linarith [(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hnorm]
  have hint := integral_mono (integrable_const _)
    (integrable_sgeTrajX_objGap Set.univ_nonempty isClosed_univ convex_univ hf (Set.mem_univ 0)
      hmin hso Nat.one_pos (Set.mem_univ x₀) 13) hpt
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  exact (show _ < (961 / 1000 : ℝ) ^ 2 / 2 by
    dsimp only [so]; rw [sub_zero, hx₀, exactGradientOracle_def]; norm_num).trans_le hint

end LargeEtaCounterexample

/-! ### 3. Distance Contraction (`Eq. (3.3)`) and SGE Contraction Subroutine -/

section SgeContraction

private lemma sge_sqrt_term_le {μ a c d k : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hc : 0 < c)
    (hd : 0 ≤ d) (hk : 1 ≤ k) (hge : c * Real.sqrt (a / μ) ≤ k) :
    (2 / μ) * (d * a / (k * (k + 2))) ≤ (2 * d) / c ^ 2 := by
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k + 2 := by linarith
  have hsq := (sq_le_sq₀ (by positivity) hk_pos.le).mpr hge
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hmul : c ^ 2 * a ≤ μ * (k * (k + 2)) := by
    have := mul_le_mul_of_nonneg_left (hsq.trans (by nlinarith : k ^ 2 ≤ k * (k + 2))) hμ.le
    linarith [show μ * (c ^ 2 * (a / μ)) = c ^ 2 * a by field_simp [hμ.ne']]
  rw [show (2 / μ) * (d * a / (k * (k + 2))) = (2 * d * a) / (μ * (k * (k + 2))) by
      field_simp [hμ.ne', hk_pos.ne', hk2_pos.ne'],
    div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma sge_contraction_coeff_le {μ L cL sigmaSq R k : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcL : 0 ≤ cL) (hR : 0 < R) (hk : 1 ≤ k) (hcomp : sgeComplexity μ L cL sigmaSq R ≤ k) :
    (2 / μ) * (73 * L / (k * (k + 2)) + 162 * cL / (k * (k + 2)) +
        486 * cL ^ 2 / (μ * k * (k + 2))) ≤ 1 / 8 ∧
      (2 / μ) * ((192 * sigmaSq) / (μ * (k + 2))) ≤ (1 / 8) * R ^ 2 := by
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k + 2 := by linarith
  have h1 := sge_sqrt_term_le hμ (lt_of_lt_of_le hμ hμL).le (by norm_num : (0 : ℝ) < 98)
    (by norm_num : (0 : ℝ) ≤ 73) hk ((le_max_of_le_left (le_max_left _ _)).trans hcomp)
  have h2 := sge_sqrt_term_le hμ hcL (by norm_num : (0 : ℝ) < 144) (by norm_num : (0 : ℝ) ≤ 162) hk
    ((le_max_of_le_left (le_max_of_le_right (le_max_left _ _))).trans hcomp)
  have h3 : (2 / μ) * (486 * cL ^ 2 / (μ * k * (k + 2))) ≤ 972 / 10404 := by
    have hsq := (sq_le_sq₀ (by positivity) hk_pos.le).mpr
      ((le_max_of_le_left (le_max_of_le_right (le_max_right _ _))).trans hcomp)
    have hmul : 10404 * cL ^ 2 ≤ μ ^ 2 * (k * (k + 2)) := by
      have := mul_le_mul_of_nonneg_left (hsq.trans (by nlinarith : k ^ 2 ≤ k * (k + 2)))
        (sq_nonneg μ)
      linarith [show μ ^ 2 * (102 * cL / μ) ^ 2 = 10404 * cL ^ 2 by field_simp [hμ.ne']; ring]
    rw [show (2 / μ) * (486 * cL ^ 2 / (μ * k * (k + 2))) =
        (972 * cL ^ 2) / (μ ^ 2 * (k * (k + 2))) by
        field_simp [hμ.ne', hk_pos.ne', hk2_pos.ne']; ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10404)]; linarith
  have h4 : (2 / μ) * ((192 * sigmaSq) / (μ * (k + 2))) ≤ (1 / 8) * R ^ 2 := by
    have hge : 3072 * sigmaSq / μ ^ 2 / R ^ 2 ≤ k := (le_max_right _ _).trans hcomp
    rw [div_div] at hge
    have hmul : 3072 * sigmaSq ≤ (k + 2) * (μ ^ 2 * R ^ 2) :=
      (div_le_iff₀ (by positivity)).mp (by linarith)
    rw [show (2 / μ) * ((192 * sigmaSq) / (μ * (k + 2))) = (384 * sigmaSq) / (μ ^ 2 * (k + 2)) by
        field_simp [hμ.ne', hk2_pos.ne']; ring, div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, h4⟩
  have hsum : (2 * (73 : ℝ)) / 98 ^ 2 + (2 * 162) / 144 ^ 2 + 972 / 10404 ≤ 1 / 8 := by norm_num
  linarith [show (2 / μ) * (73 * L / (k * (k + 2)) + 162 * cL / (k * (k + 2)) +
      486 * cL ^ 2 / (μ * k * (k + 2))) = (2 / μ) * (73 * L / (k * (k + 2))) +
      (2 / μ) * (162 * cL / (k * (k + 2))) + (2 / μ) * (486 * cL ^ 2 / (μ * k * (k + 2))) by ring]

variable {d : ℕ} {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {so : StochasticOracle d Ξ}

/-- Pointwise affine distance-contraction bound for single-oracle biased SGE (`m = 1`): holds for
every `x₀ ∈ X` without assuming `‖x₀ - xStar‖ ≤ R`. -/
theorem sgeSingle_contraction_affine (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀_lo : sgeEtaMin μ L so.stateModulus 1 ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 1 ≤ k) (hcomp : sgeComplexity μ L so.stateModulus so.residualVarSq R ≤ (k : ℝ)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    ∫ ω, ‖sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω - xStar‖ ^ 2 ∂P ≤
        (2 / μ) * ∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω) - f xStar) ∂P ∧
      (2 / μ) * ∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω) - f xStar) ∂P ≤
        (1 / 8) * ‖x₀ - xStar‖ ^ 2 + (1 / 8) * R ^ 2 + 432 * so.bias ^ 2 / μ ^ 2 := by
  intro P; have hμ_pos : 0 < μ := hf.mu_pos
  have hquad : ∫ ω, ‖sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω - xStar‖ ^ 2 ∂P ≤
      (2 / μ) * ∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω) - f xStar) ∂P := by
    have hint := integral_mono
      (integrable_sgeSingleX_distSq hXne hXclosed hXconv hf hxStar hmin hso hx₀ k)
      ((integrable_sgeSingleX_objGap hXne hXclosed hXconv hf hxStar hmin hso hx₀ k).const_mul _)
      fun ω ↦ by
        have hmul := mul_le_mul_of_nonneg_left (half_mu_norm_sub_sq_le_sub_of_isMinOn hXconv hf
          hxStar hmin (sgeSingleX_mem X hXne hXclosed hXconv μ η₀ so hx₀ k ω))
          (by positivity : 0 ≤ 2 / μ)
        rwa [← mul_assoc, show (2 / μ) * (μ / 2) = 1 by field_simp [hμ_pos.ne'], one_mul] at hmul
    rwa [integral_const_mul] at hint
  have hrate := mul_le_mul_of_nonneg_left (sgeSingle_rate_of_grad_eq_zero hXne hXclosed hXconv hf
    hxStar hmin hgrad hso hη₀_lo hη₀_hi hx₀ hk) (by positivity : 0 ≤ 2 / μ)
  have ⟨hc1, hc2⟩ := sge_contraction_coeff_le hμ_pos hf.mu_le_L hso.stateModulus_nonneg
    hR (by exact_mod_cast hk) hcomp
  refine ⟨hquad, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖x₀ - xStar‖),
    show (2 / μ) * (216 * so.bias ^ 2 / μ) = 432 * so.bias ^ 2 / μ ^ 2 by ring,
    show (2 / μ) * ((73 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
        162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
        192 * so.residualVarSq / (μ * ((k : ℝ) + 2)) + 216 * so.bias ^ 2 / μ) =
      (2 / μ) * (73 * L / ((k : ℝ) * ((k : ℝ) + 2)) +
        162 * so.stateModulus / ((k : ℝ) * ((k : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (μ * (k : ℝ) * ((k : ℝ) + 2))) * ‖x₀ - xStar‖ ^ 2 +
      (2 / μ) * (192 * so.residualVarSq / (μ * ((k : ℝ) + 2))) +
      (2 / μ) * (216 * so.bias ^ 2 / μ) by ring]

/-- Radius-parameterized distance contraction (`Eq. (3.3)`) for mini-batch SGE with
`m = 1`: under `‖x₀ - xStar‖² ≤ R²` and `k ≥ T^{SGE}(R, so)`, expected squared distance contracts
to `(1 / 4) * R² + 432 * so.bias² / μ²`. -/
theorem biasedSge_contraction_of_radius (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀_lo : sgeEtaMin μ L so.stateModulus 1 ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {R : ℝ} (hR : 0 < R)
    (hx₀_R : ‖x₀ - xStar‖ ^ 2 ≤ R ^ 2) {k : ℕ} (hk : 1 ≤ k)
    (hcomp : sgeComplexity μ L so.stateModulus so.residualVarSq R ≤ (k : ℝ)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦ ν
    ∫ ω, ‖sgeTrajX X hXne hXclosed hXconv μ η₀ so 1 x₀ k ω - xStar‖ ^ 2 ∂P ≤
        (2 / μ) * ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so 1 x₀ k ω) - f xStar) ∂P ∧
      (2 / μ) * ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so 1 x₀ k ω) - f xStar) ∂P ≤
        (1 / 4) * R ^ 2 + 432 * so.bias ^ 2 / μ ^ 2 := by
  have hcomp' : sgeComplexity μ L (minibatchOracle so 1).stateModulus
      (minibatchOracle so 1).residualVarSq R ≤ (k : ℝ) := by
    rw [minibatch_stateModulus_eq, minibatch_residualVarSq_eq]
    simpa only [Nat.cast_one, div_one] using hcomp
  have h := sgeSingle_contraction_affine hXne hXclosed hXconv hf hxStar hmin hgrad
    (isMixedFidelityOracle_minibatchOracle ν hso Nat.one_pos) (minibatch_eta_lo hη₀_lo)
    (minibatch_eta_hi hη₀_hi) hx₀ hR hk hcomp'
  rw [minibatch_bias_eq] at h
  refine ⟨by simpa only [sgeTrajX_def] using h.1, ?_⟩
  have h2 := h.2; simp only [← sgeTrajX_def] at h2; linarith

/-- Theorem 1 (`Eq. (3.3)`): distance contraction of mini-batch
SGE with `m = 1` at `R = ‖x₀ - xStar‖` whenever `x₀ ≠ xStar`. -/
theorem biasedSge_contraction (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    (hη₀_lo : sgeEtaMin μ L so.stateModulus 1 ≤ η₀)
    (hη₀_hi : η₀ ≤ sgeEtaSum μ L so.stateModulus 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hne : x₀ ≠ xStar) {k : ℕ} (hk : 1 ≤ k)
    (hcomp : sgeComplexity μ L so.stateModulus so.residualVarSq ‖x₀ - xStar‖ ≤ (k : ℝ)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦ ν
    ∫ ω, ‖sgeTrajX X hXne hXclosed hXconv μ η₀ so 1 x₀ k ω - xStar‖ ^ 2 ∂P ≤
        (2 / μ) * ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so 1 x₀ k ω) - f xStar) ∂P ∧
      (2 / μ) * ∫ ω, (f (sgeTrajX X hXne hXclosed hXconv μ η₀ so 1 x₀ k ω) - f xStar) ∂P ≤
        (1 / 4) * ‖x₀ - xStar‖ ^ 2 + 432 * so.bias ^ 2 / μ ^ 2 :=
  biasedSge_contraction_of_radius hXne hXclosed hXconv hf hxStar hmin hgrad hso hη₀_lo hη₀_hi
    hx₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) le_rfl hk hcomp

/-- Integer SGE stage iteration count `⌈T^{SGE}(R, λ)⌉₊` for Section 3.2. -/
noncomputable def sgeIterCount (μ L cL sigmaSq R : ℝ) : ℕ :=
  Nat.ceil (sgeComplexity μ L cL sigmaSq R)

/-- Definitional unfolding of `sgeIterCount`. -/
theorem sgeIterCount_def (μ L cL sigmaSq R : ℝ) :
    sgeIterCount μ L cL sigmaSq R = Nat.ceil (sgeComplexity μ L cL sigmaSq R) := by rfl

/-- `sgeComplexity μ L cL sigmaSq R ≤ sgeIterCount μ L cL sigmaSq R`. -/
theorem sgeComplexity_le_sgeIterCount (μ L cL sigmaSq R : ℝ) :
    sgeComplexity μ L cL sigmaSq R ≤ (sgeIterCount μ L cL sigmaSq R : ℝ) := by
  rw [sgeIterCount_def]; exact Nat.le_ceil _

/-- `sgeIterCount μ L cL sigmaSq R < sgeComplexity μ L cL sigmaSq R + 1`. -/
theorem sgeIterCount_lt_add_one (μ L cL sigmaSq R : ℝ) :
    (sgeIterCount μ L cL sigmaSq R : ℝ) < sgeComplexity μ L cL sigmaSq R + 1 := by
  rw [sgeIterCount_def]
  exact Nat.ceil_lt_add_one ((sgeCoarseCost_nonneg μ L cL).trans (le_max_left _ _))

/-- Under `0 < μ ≤ L`, `98 ≤ sgeIterCount μ L cL sigmaSq R` (in particular `3 ≤ sgeIterCount`). -/
theorem ninetyEight_le_sgeIterCount {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (cL sigmaSq R : ℝ) :
    98 ≤ sgeIterCount μ L cL sigmaSq R := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (L / μ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμL)
  exact_mod_cast (by linarith : (98 : ℝ) ≤ 98 * Real.sqrt (L / μ)).trans
    ((le_max_of_le_left (le_max_left _ _)).trans (sgeComplexity_le_sgeIterCount μ L cL sigmaSq R))

/-- Section 3.2 SGE contraction subroutine `\mathsf{Contract}^{SGE}(y, R; \mathcal{SO}_\lambda)`:
runs single-oracle biased SGE (`m = 1`) from `y` with `η₀ = sgeEtaMin μ L cL_λ 1` for
`sgeIterCount μ L cL_λ σ_{λ,*}² R` iterations. -/
noncomputable def sgeContractSubroutine {ι : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X) (μ L : ℝ)
    (so : ι → StochasticOracle d Ξ) (lam : ι) (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (ω : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  sgeSingleX X hXne hXclosed hXconv μ (sgeEtaMin μ L (so lam).stateModulus 1) (so lam) y
    (sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R) ω

omit [MeasurableSpace Ξ] in
/-- Definitional unfolding of `sgeContractSubroutine`. -/
theorem sgeContractSubroutine_def {ι : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X) (μ L : ℝ)
    (so : ι → StochasticOracle d Ξ) (lam : ι) (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (ω : ℕ → Ξ) :
    sgeContractSubroutine X hXne hXclosed hXconv μ L so lam y R ω =
      sgeSingleX X hXne hXclosed hXconv μ (sgeEtaMin μ L (so lam).stateModulus 1) (so lam) y
        (sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R) ω := by rfl

omit [MeasurableSpace Ξ] in
/-- Operational oracle-query bound for single-oracle SGE: `sgeSingleX` at step `k` inspects only
the prefix `ω 0, ..., ω (k - 1)`. -/
theorem sgeSingleX_eq_of_eq_lt (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty)
    (hXclosed : IsClosed X) (hXconv : Convex ℝ X) (μ η₀ : ℝ) (so : StochasticOracle d Ξ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} {ω₁ ω₂ : ℕ → Ξ}
    (hω : ∀ t < k, ω₁ t = ω₂ t) :
    sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω₁ =
      sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω₂ := by
  rw [sgeSingleX_def, sgeSingleX_def]
  exact sgeX_congr_lt X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau x₀
    fun t ht ↦ funext fun x ↦ congrArg (so.query x) (hω t ht)

omit [MeasurableSpace Ξ] in
/-- Operational oracle-query bound: `sgeContractSubroutine` inspects only the first
`sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R` i.i.d. oracle draws. -/
theorem sgeContractSubroutine_eq_of_eq_lt {ι : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X) (μ L : ℝ)
    (so : ι → StochasticOracle d Ξ) (lam : ι) (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {ω₁ ω₂ : ℕ → Ξ}
    (hω : ∀ t < sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R, ω₁ t = ω₂ t) :
    sgeContractSubroutine X hXne hXclosed hXconv μ L so lam y R ω₁ =
      sgeContractSubroutine X hXne hXclosed hXconv μ L so lam y R ω₂ := by
  rw [sgeContractSubroutine_def, sgeContractSubroutine_def]
  exact sgeSingleX_eq_of_eq_lt X hXne hXclosed hXconv μ
    (sgeEtaMin μ L (so lam).stateModulus 1) (so lam) y hω

/-- Section 3.2 instantiation of Definition 1:
`sgeContractSubroutine` is a valid distance-contraction subroutine with bias admissibility
`sgeBiasAdm μ` (`Eq. (3.4)`) and integer stage iteration complexity
`sgeIterCount` (`⌈T^{SGE}(R, λ)⌉₊`). -/
theorem sgeContract_isDistanceContractionSubroutine {ι : Type*}
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hgrad : gradient f xStar = 0) (so : ι → StochasticOracle d Ξ)
    (hso : ∀ lam, IsMixedFidelityOracle ν X f (f xStar) (so lam)) :
    IsDistanceContractionSubroutine (Measure.infinitePi fun _ : ℕ ↦ ν) X xStar
      (fun lam ↦ (so lam).bias) (sgeBiasAdm μ)
      (fun R lam ↦ (sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R : ℝ))
      (sgeContractSubroutine X hXne hXclosed hXconv μ L so) :=
  isDistanceContractionSubroutine_of_pointwise_affine (fun _ _ _ ↦ Nat.cast_nonneg _)
    (fun lam R ↦ by
      rw [show (Function.uncurry fun y ω ↦
          sgeContractSubroutine X hXne hXclosed hXconv μ L so lam y R ω) =
          Function.uncurry fun y ω ↦ sgeSingleX X hXne hXclosed hXconv μ
            (sgeEtaMin μ L (so lam).stateModulus 1) (so lam) y
            (sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R) ω from
        funext fun ⟨_, _⟩ ↦ rfl]
      exact measurable_sgeSingleX_uncurry X hXne hXclosed hXconv μ _
        (hso lam).measurable_uncurry_query _)
    (fun lam y R ω hy ↦ by
      rw [sgeContractSubroutine_def]
      exact sgeSingleX_mem X hXne hXclosed hXconv μ _ (so lam) hy _ ω)
    (fun lam R hR hadm ↦ by
      refine ⟨1 / 8, (1 / 8) * R ^ 2 + 432 * (so lam).bias ^ 2 / μ ^ 2, by norm_num, ?_, ?_, ?_⟩
      · have hB_sq := (sq_le_sq₀ (hso lam).bias_nonneg (by have := hf.mu_pos; positivity)).mpr
          (sgeBiasAdm_iff.mp hadm)
        rw [show (Real.sqrt 3 * μ * R / 72) ^ 2 = 3 * μ ^ 2 * R ^ 2 / 5184 by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring] at hB_sq
        have hterm : 432 * (so lam).bias ^ 2 / μ ^ 2 ≤ (1 / 4) * R ^ 2 :=
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_sq (by norm_num : (0 : ℝ) ≤ 432))
            (sq_nonneg μ)).trans_eq (by field_simp [hf.mu_pos.ne']; ring)
        linarith
      · intro y hy; simpa only [sgeContractSubroutine_def] using
          integrable_sgeSingleX_distSq hXne hXclosed hXconv hf hxStar hmin (hso lam)
            (η₀ := sgeEtaMin μ L (so lam).stateModulus 1) hy
            (sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R)
      · intro y hy
        have hk : 1 ≤ sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R :=
          le_trans (by decide : 1 ≤ 98) (ninetyEight_le_sgeIterCount hf.mu_pos hf.mu_le_L _ _ _)
        have haff := sgeSingle_contraction_affine hXne hXclosed hXconv hf hxStar hmin hgrad
          (hso lam) le_rfl (sgeEtaMin_le_sgeEtaSum hf.mu_pos hf.L_pos.le
            (hso lam).stateModulus_nonneg 1) hy hR hk
          (sgeComplexity_le_sgeIterCount μ L (so lam).stateModulus (so lam).residualVarSq R)
        simp only [sgeContractSubroutine_def]; linarith [haff.1.trans haff.2])

/-- Section 3.2 instantiation of Definition 1 paired with the
real-valued stage complexity upper bound `sgeComplexity + 1`, which strictly dominates
`sgeIterCount` by `sgeIterCount_lt_add_one`. -/
theorem sgeContract_isDistanceContractionSubroutine_complexity_add_one {ι : Type*}
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hgrad : gradient f xStar = 0) (so : ι → StochasticOracle d Ξ)
    (hso : ∀ lam, IsMixedFidelityOracle ν X f (f xStar) (so lam)) :
    IsDistanceContractionSubroutine (Measure.infinitePi fun _ : ℕ ↦ ν) X xStar
      (fun lam ↦ (so lam).bias) (sgeBiasAdm μ)
      (fun R lam ↦ sgeComplexity μ L (so lam).stateModulus (so lam).residualVarSq R + 1)
      (sgeContractSubroutine X hXne hXclosed hXconv μ L so) := by
  have h := sgeContract_isDistanceContractionSubroutine hXne hXclosed hXconv hf hxStar hmin hgrad
    so hso
  exact ⟨fun lam R _ ↦
      add_nonneg ((sgeCoarseCost_nonneg μ L (so lam).stateModulus).trans (le_max_left _ _))
        zero_le_one,
    h.measurable_uncurry, h.mem_X, h.contract_bound⟩

end SgeContraction

end Papers.arxiv_2610_21139
