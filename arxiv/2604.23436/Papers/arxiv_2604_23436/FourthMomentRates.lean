module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.OnlineNewton
public import Papers.arxiv_2604_23436.SpectralRecursion
public import Papers.arxiv_2604_23436.StepBoundsAndLyapunov

import PaperLib.Probability.Moments.RioInequality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Fourth-Moment Convergence Rates for Iterates and Online Hessian Averages (Lemma 4.5)

This module formalizes Lemma 4.5 (`\label{sec4:lem1}`, `main.tex:517–523`) and its complete proof
(`\label{pf:xtbound}`, `appendix.tex:1408–1505`) for Wang–Du–Na (`arXiv:2604.23436v2`), proved
under standard Lean axioms:

1. **Matrix Rio $L^4$ martingale sum bound** (`integral_norm_sum_pow_four_le_of_condExp_zero`):
   entrywise application of Rio's $L^4$ martingale-difference inequality
   (`ProbabilityTheory.rpow_integral_abs_const_add_sum_le_of_condExp_zero`), giving
   $\mathbb{E}[\|\sum_{i<t} D_i\|^4] \le 9 d^4 (\sum_{i<t} (\mathbb{E}[\|D_i\|^4])^{1/2})^2$.
2. **Part 1 — Fourth-moment iterate rate (`\eqref{appen:A3:equ1}`–`\eqref{equ:cov_lemma_p1}`)**:
   squared descent (`sq_descent_lemma`), Term 1–4 bounds (`\eqref{equ:57}`, `\eqref{equ:58}`,
   `\eqref{equ:60}`, `\eqref{equ:61}`), $L^4$ integrability induction
   (`integrable_iterate_pow_four_and_objGap_sq`), conditional squared objective-gap recursion
   (`\eqref{equ:62}`), and $\mathbb{E}[(f(x_t) - f^\star)^2] = O(\varphi_t^2)$,
   $\mathbb{E}[\|x_t - x^\star\|^4] = O(\varphi_t^2)$ (`fourth_moment_iterate_rate`).
3. **Part 2 — Fourth-moment Hessian average rate
   (`\eqref{appen:A3:equ12}`–`\eqref{appen:A3:equ15}`)**:
   martingale-difference bound via Rio (`\eqref{appen:A3:equ13}`), $L^4$ Minkowski bound on the
   Lipschitz drift (`\eqref{appen:A3:equ14}`), and
   $\mathbb{E}[\|B_t - B^\star\|^4] = O(\varphi_t^2)$ (`fourth_moment_hessianAvg_rate`).
4. **Combined Lemma 4.5 and $L^2$ corollaries**:
   `lemma_fourth_moment_rates`, `second_moment_iterate_rate`, `second_moment_hessianAvg_rate`.

## Source correspondence

- Section 4.2 (`main.tex`, lines 517–523): `lemma_fourth_moment_rates`.
- Appendix (`appendix.tex`, lines 1408–1505, `\label{pf:xtbound}`):
  `integral_norm_sum_pow_four_le_of_condExp_zero`, `sq_descent_lemma`, `sq_descent_term2_le`,
  `sq_descent_term3_le`, `condExp_objGap_mul_inner_dir_le`,
  `condExp_norm_onlineNewtonDir_pow_four_le`, `condExp_objGap_sq_succ_le`,
  `fourth_moment_iterate_rate`, `fourth_moment_hessianAvg_rate`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Elementary Moment Inequalities, Matrix Norm Bounds, and Matrix Rio Inequality -/

section MatrixRioAndMoments

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith [sq_nonneg (a + b), sq_nonneg (a ^ 2 + b ^ 2)]

private lemma condExp_const_mul_ae {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure[m0] Ω}
    (c : ℝ) (g : Ω → ℝ) : P[fun ω ↦ c * g ω | m] =ᵐ[P] fun ω ↦ c * P[g | m] ω := by
  have heq : (fun ω ↦ c * g ω) = c • g := funext fun _ ↦ (smul_eq_mul c _).symm
  rw [heq]
  filter_upwards [condExp_smul c g m] with ω hω
  simpa only [Pi.smul_apply, smul_eq_mul] using hω

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g P)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) P) :
    Integrable g P ∧ (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂P := by
  have hg1 : Integrable g P :=
    ((integrable_const (1 : ℝ)).add hg2).mono' hg_meas (Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|g ω| - 1), sq_abs (g ω)])
  refine ⟨hg1, ?_⟩
  set c : ℝ := ∫ ω, g ω ∂P
  have hdiff : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * c * g ω) P := hg2.sub (hg1.const_mul (2 * c))
  have hnn : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ ((g ω) ^ 2 - 2 * c * g ω) + c ^ 2 by ext ω; ring,
    integral_add hdiff (integrable_const (c ^ 2)), integral_sub hg2 (hg1.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  dsimp only [c] at hnn; linarith

private lemma integral_norm_sq_le_sqrt_fourth {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {X : Ω → E}
    (hX_meas : AEStronglyMeasurable X P) (hX4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) P)
    {M a : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hbd : ∫ ω, ‖X ω‖ ^ 4 ∂P ≤ M * a ^ 2) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P ∧ ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ Real.sqrt M * a := by
  have h4eq : (fun ω ↦ (‖X ω‖ ^ 2) ^ 2) = fun ω ↦ ‖X ω‖ ^ 4 := by ext ω; ring
  have hsq := sq_integral_le_integral_sq (g := fun ω ↦ ‖X ω‖ ^ 2) (hX_meas.norm.pow 2)
    (h4eq.symm ▸ hX4)
  refine ⟨hsq.1, (sq_le_sq₀ (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt hM]
  exact hsq.2.trans (h4eq ▸ hbd)

private lemma memLp_four_of_integrable_pow_four {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {X : Ω → E} (hX_meas : AEStronglyMeasurable X P)
    (hX4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) P) :
    MemLp X (ENNReal.ofReal 4) P := by
  have h4 : (ENNReal.ofReal (4 : ℝ)).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [← integrable_norm_rpow_iff hX_meas (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    ENNReal.ofReal_ne_top]
  simpa only [h4, Real.rpow_natCast] using hX4

private lemma minkowski_sum_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → ℝ} {t : ℕ} (hu_nn : ∀ i < t, ∀ ω, 0 ≤ u i ω)
    (hu_meas : ∀ i < t, AEStronglyMeasurable (u i) P)
    (hu4 : ∀ i < t, Integrable (fun ω ↦ (u i ω) ^ 4) P) :
    Integrable (fun ω ↦ (∑ i ∈ Finset.range t, u i ω) ^ 4) P ∧
      ∫ ω, (∑ i ∈ Finset.range t, u i ω) ^ 4 ∂P ≤
        (∑ i ∈ Finset.range t, (∫ ω, (u i ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4)) ^ 4 := by
  have h4 : (ENNReal.ofReal (4 : ℝ)).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have hp_ne0 : ENNReal.ofReal (4 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_ne_top : ENNReal.ofReal (4 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 : ℝ) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  have hu_memLp : ∀ i ∈ Finset.range t, MemLp (u i) (ENNReal.ofReal 4) P := fun i hi ↦
    memLp_four_of_integrable_pow_four (hu_meas i (Finset.mem_range.mp hi)) <|
      (hu4 i (Finset.mem_range.mp hi)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hu_nn i (Finset.mem_range.mp hi) ω)])
  have hsum_eq : (∑ i ∈ Finset.range t, u i) = fun ω ↦ ∑ i ∈ Finset.range t, u i ω := by
    ext ω; simp
  have hsum_memLp : MemLp (∑ i ∈ Finset.range t, u i) (ENNReal.ofReal 4) P :=
    hsum_eq.symm ▸ memLp_finsetSum (Finset.range t) hu_memLp
  have hsum_nn : ∀ ω, 0 ≤ ∑ i ∈ Finset.range t, u i ω := fun ω ↦
    Finset.sum_nonneg fun i hi ↦ hu_nn i (Finset.mem_range.mp hi) ω
  have hsum_int : Integrable (fun ω ↦ (∑ i ∈ Finset.range t, u i ω) ^ 4) P := by
    refine ((integrable_norm_rpow_iff hsum_memLp.aestronglyMeasurable hp_ne0 hp_ne_top).mpr
      hsum_memLp).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [hsum_eq, h4, Real.rpow_natCast, Real.norm_of_nonneg (hsum_nn ω)]
  refine ⟨hsum_int, ?_⟩
  have htri : (eLpNorm (∑ i ∈ Finset.range t, u i) (ENNReal.ofReal 4) P).toReal ≤
      ∑ i ∈ Finset.range t, (eLpNorm (u i) (ENNReal.ofReal 4) P).toReal := by
    rw [← ENNReal.toReal_sum fun i hi ↦ (hu_memLp i hi).eLpNorm_ne_top]
    exact ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun i hi ↦ (hu_memLp i hi).eLpNorm_lt_top).ne
      (eLpNorm_sum_le hp_ge1)
  have hlhs_eq : (eLpNorm (∑ i ∈ Finset.range t, u i) (ENNReal.ofReal 4) P).toReal =
      (∫ ω, (∑ i ∈ Finset.range t, u i ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp_ne0 hp_ne_top
      hsum_memLp.aestronglyMeasurable, h4, one_div]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [hsum_eq, Real.norm_of_nonneg (hsum_nn ω), Real.rpow_natCast])
  have hrhs_eq : ∀ i ∈ Finset.range t, (eLpNorm (u i) (ENNReal.ofReal 4) P).toReal =
      (∫ ω, (u i ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) := fun i hi ↦ by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp_ne0 hp_ne_top
      (hu_memLp i hi).aestronglyMeasurable, h4, one_div]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hu_nn i (Finset.mem_range.mp hi) ω),
        Real.rpow_natCast])
  rw [hlhs_eq, Finset.sum_congr rfl hrhs_eq] at htri
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun ω ↦
    pow_nonneg (hsum_nn ω) 4) _) htri 4
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun ω ↦ pow_nonneg (hsum_nn ω) 4),
    show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow

private lemma abs_entry_le_l2_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    |M a b| ≤ ‖M‖ := by
  let eb : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single b (1 : ℝ))
  have heb : ‖eb‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]; simp [eb, Pi.single_apply]
  have hval : (M.toEuclideanLin eb) a = M a b := by
    change (M *ᵥ Pi.single b (1 : ℝ)) a = M a b
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  calc |M a b| = ‖(M.toEuclideanLin eb) a‖ := by rw [hval, Real.norm_eq_abs]
    _ ≤ ‖M.toEuclideanLin eb‖ := PiLp.norm_apply_le (M.toEuclideanLin eb) a
    _ ≤ ‖M‖ * ‖eb‖ := M.l2_opNorm_mulVec eb
    _ = ‖M‖ := by rw [heb, mul_one]

private lemma l2_opNorm_pow_four_le_sum_entry_pow_four {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ^ 4 ≤ (d : ℝ) ^ 2 * ∑ a : Fin d, ∑ b : Fin d, |M a b| ^ 4 := by
  have hF_nn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖M‖ ≤ Real.sqrt (∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hF_nn]
    change ‖M.toEuclideanLin v‖ ^ 2 ≤ (∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2) * ‖v‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    change (∑ b : Fin d, M a b * v b) ^ 2 ≤ (∑ b : Fin d, (M a b) ^ 2) * (∑ b : Fin d, (v b) ^ 2)
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ M a b) (fun b ↦ v b)
  have hop2 : ‖M‖ ^ 2 ≤ ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg M) (Real.sqrt_nonneg _)).mpr hop).trans_eq (Real.sq_sqrt hF_nn)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ (M p.1 p.2) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hcs
  rw [Nat.cast_mul, ← sq] at hcs
  calc ‖M‖ ^ 4 = (‖M‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hop2 2
    _ ≤ (d : ℝ) ^ 2 * ∑ a : Fin d, ∑ b : Fin d, ((M a b) ^ 2) ^ 2 := hcs
    _ = (d : ℝ) ^ 2 * ∑ a : Fin d, ∑ b : Fin d, |M a b| ^ 4 := by
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← sq_abs (M a b)]; ring

private lemma inv_quad_form_lower_bound {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H : ℝ}
    (hγ : 0 < γ_H) (hΥ : 0 < Υ_H)
    (hBlo : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B)
    (hBhi : B ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    (1 / Υ_H) * ‖v‖ ^ 2 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
  have hBpd : B.PosDef := posDef_of_smul_one_le hγ hBlo
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt B
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hS_inv_symm : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_symm]
  have hS_unit : IsUnit S.det :=
    (isUnit_iff_isUnit_det _).mp (hBpd.isStrictlyPositive.isUnit_cfcSqrt B)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hBpd.posSemidef.nonneg
  have hSinv_sq : S⁻¹ * S⁻¹ = B⁻¹ := (Matrix.inv_eq_left_inv (by
    rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S, nonsing_inv_mul S hS_unit,
      Matrix.one_mul, nonsing_inv_mul S hS_unit])).symm
  set u : Fin d → ℝ := S⁻¹ *ᵥ v.ofLp
  have hdot_symm : ∀ (M : Matrix (Fin d) (Fin d) ℝ), Mᵀ = M → ∀ x y : Fin d → ℝ,
      dotProduct (M *ᵥ x) y = dotProduct x (M *ᵥ y) := fun M hM x y ↦ by
    rw [← hM, ← vecMul_transpose, ← dotProduct_mulVec, transpose_transpose, hM]
  have hu_dot : dotProduct u u = ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct (S⁻¹ *ᵥ v.ofLp) (S⁻¹ *ᵥ v.ofLp) = dotProduct v.ofLp (B⁻¹ *ᵥ v.ofLp)
    rw [hdot_symm S⁻¹ hS_inv_symm, mulVec_mulVec, hSinv_sq]
  have hBu : dotProduct u (B *ᵥ u) = ‖v‖ ^ 2 := by
    rw [← hSS, ← mulVec_mulVec, ← hdot_symm S hS_symm,
      show S *ᵥ u = v.ofLp by dsimp [u]; rw [mulVec_mulVec, mul_nonsing_inv S hS_unit, one_mulVec],
      EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hhi := (Matrix.le_iff.mp hBhi).dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg, hBu, hu_dot] at hhi
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hΥ]; linarith

/-- **Matrix-valued Rio $L^4$ martingale-difference sum bound** (`\eqref{appen:A3:equ13}`,
`appendix.tex:1486–1488`): applying
`ProbabilityTheory.rpow_integral_abs_const_add_sum_le_of_condExp_zero` entrywise gives
$\mathbb{E}[\|\sum_{i<t} D_i\|^4] \le 9 d^4 (\sum_{i<t} (\mathbb{E}[\|D_i\|^4])^{1/2})^2$. -/
theorem integral_norm_sum_pow_four_le_of_condExp_zero {d : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {t : ℕ}
    (hDm : ∀ i < t, StronglyMeasurable[ℱ (i + 1)] (D i))
    (hD_int : ∀ i < t, Integrable (D i) P)
    (hD4 : ∀ i < t, Integrable (fun ω ↦ ‖D i ω‖ ^ 4) P)
    (hD0 : ∀ i < t, P[D i | ℱ i] =ᵐ[P] 0) :
    Integrable (fun ω ↦ ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4) P ∧
      ∫ ω, ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 ∂P ≤
        9 * (d : ℝ) ^ 4 *
          (∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2)) ^ 2 := by
  have h4 : (ENNReal.ofReal (4 : ℝ)).toReal = ((4 : ℕ) : ℝ) := by norm_num
  let entryCLM (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hentry_rio : ∀ a b : Fin d,
      Integrable (fun ω ↦ |∑ i ∈ Finset.range t, D i ω a b| ^ 4) P ∧
        ∫ ω, |∑ i ∈ Finset.range t, D i ω a b| ^ 4 ∂P ≤
          9 * (∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2)) ^ 2 := by
    intro a b
    let f : Fin t → Ω → ℝ := fun k ω ↦ D k.val ω a b
    have hf_sm : ∀ k : Fin t, StronglyMeasurable[ℱ (k.val + 1)] (f k) := fun k ↦
      (entryCLM a b).continuous.comp_stronglyMeasurable (hDm k.val k.isLt)
    have hf4_int : ∀ k : Fin t, Integrable (fun ω ↦ |f k ω| ^ 4) P := fun k ↦
      (hD4 k.val k.isLt).mono'
        ((continuous_abs.comp_aestronglyMeasurable
          ((hf_sm k).mono (ℱ.le (k.val + 1))).aestronglyMeasurable).pow 4)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 4)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_l2_opNorm (D k.val ω) a b) 4)
    have hf_memLp : ∀ k : Fin t, MemLp (f k) (ENNReal.ofReal 4) P := fun k ↦
      memLp_four_of_integrable_pow_four ((hf_sm k).mono (ℱ.le (k.val + 1))).aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using hf4_int k)
    have hf_ce0 : ∀ k : Fin t, P[f k | ℱ k.val] =ᵐ[P] 0 := fun k ↦
      ((entryCLM a b).comp_condExp_comm (m := ℱ k.val) (hD_int k.val k.isLt)).symm.trans <| by
        filter_upwards [hD0 k.val k.isLt] with ω hω
        change entryCLM a b (P[D k.val | ℱ k.val] ω) = 0; rw [hω]; rfl
    have hsum_eq : ∀ ω, ∑ i ∈ Finset.range t, D i ω a b = ∑ k : Fin t, f k ω := fun ω ↦
      (Fin.sum_univ_eq_sum_range (fun i ↦ D i ω a b) t).symm
    have hsum_memLp : MemLp (fun ω ↦ ∑ k : Fin t, f k ω) (ENNReal.ofReal 4) P :=
      memLp_finsetSum Finset.univ fun k _ ↦ hf_memLp k
    have hsum_int : Integrable (fun ω ↦ |∑ i ∈ Finset.range t, D i ω a b| ^ 4) P :=
      ((integrable_norm_rpow_iff hsum_memLp.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top).mpr hsum_memLp).congr
        (Eventually.of_forall fun ω ↦ by
          simp only [hsum_eq ω, Real.norm_eq_abs, h4, Real.rpow_natCast])
    refine ⟨hsum_int, ?_⟩
    have hrio := ProbabilityTheory.rpow_integral_abs_const_add_sum_le_of_condExp_zero
      (m := fun k : Fin (t + 1) ↦ ℱ k.val) (fun k ↦ ℱ.le k.val)
      (fun _ _ hab ↦ ℱ.mono hab) (0 : ℝ) (D := f) (p := 4) (by norm_num) hf_memLp hf_sm hf_ce0
    simp only [zero_add, abs_zero, zero_pow two_ne_zero,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) / ((4 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
      show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] at hrio
    have hrio' : (∫ ω, |∑ i ∈ Finset.range t, D i ω a b| ^ 4 ∂P) ^ ((1 : ℝ) / 2) ≤
        3 * ∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2) := by
      calc (∫ ω, |∑ i ∈ Finset.range t, D i ω a b| ^ 4 ∂P) ^ ((1 : ℝ) / 2)
          = (∫ ω, |∑ k : Fin t, f k ω| ^ 4 ∂P) ^ ((1 : ℝ) / 2) := by simp_rw [hsum_eq]
        _ ≤ 3 * ∑ k : Fin t, (∫ ω, |f k ω| ^ 4 ∂P) ^ ((1 : ℝ) / 2) := hrio
        _ ≤ 3 * ∑ k : Fin t, (∫ ω, ‖D k.val ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 4)
                (integral_mono (hf4_int k) (hD4 k.val k.isLt) fun ω ↦
                  pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_l2_opNorm (D k.val ω) a b) 4)
                (by positivity)) (by norm_num)
        _ = 3 * ∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2) := by
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2)) t]
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦
      pow_nonneg (abs_nonneg _) 4) _) hrio' 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 4),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow] at hsq
    simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using hsq
  have hsum_sm : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range t, D i ω) := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.range t, D i ω) = ∑ i ∈ Finset.range t, D i by ext ω; simp]
    exact Finset.stronglyMeasurable_sum (Finset.range t) fun i hi ↦
      (hDm i (Finset.mem_range.mp hi)).mono (ℱ.le (i + 1))
  have hdom_int : Integrable (fun ω ↦ (d : ℝ) ^ 2 *
      ∑ a : Fin d, ∑ b : Fin d, |∑ i ∈ Finset.range t, D i ω a b| ^ 4) P :=
    (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hentry_rio a b).1).const_mul ((d : ℝ) ^ 2)
  have hpt : ∀ ω, ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 ≤
      (d : ℝ) ^ 2 * ∑ a : Fin d, ∑ b : Fin d, |∑ i ∈ Finset.range t, D i ω a b| ^ 4 := fun ω ↦ by
    simpa only [Matrix.sum_apply] using
      l2_opNorm_pow_four_le_sum_entry_pow_four (∑ i ∈ Finset.range t, D i ω)
  have hnorm_int : Integrable (fun ω ↦ ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4) P :=
    hdom_int.mono' (hsum_sm.aestronglyMeasurable.norm.pow 4) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hpt ω)
  refine ⟨hnorm_int, ?_⟩
  calc ∫ ω, ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 ∂P
      ≤ ∫ ω, (d : ℝ) ^ 2 *
          ∑ a : Fin d, ∑ b : Fin d, |∑ i ∈ Finset.range t, D i ω a b| ^ 4 ∂P :=
        integral_mono hnorm_int hdom_int hpt
    _ = (d : ℝ) ^ 2 * ∑ a : Fin d, ∑ b : Fin d,
          ∫ ω, |∑ i ∈ Finset.range t, D i ω a b| ^ 4 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ ↦
          integrable_finsetSum _ fun b _ ↦ (hentry_rio a b).1]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦
          integral_finsetSum _ fun b _ ↦ (hentry_rio a b).1
    _ ≤ (d : ℝ) ^ 2 * ∑ _a : Fin d, ∑ _b : Fin d,
          (9 * (∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2)) ^ 2) := by
        gcongr with a _ b _; exact (hentry_rio a b).2
    _ = 9 * (d : ℝ) ^ 4 *
          (∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MatrixRioAndMoments

/-! ### 2. Part 1: Squared Descent, Conditional Bounds, and Fourth-Moment Iterate Rate -/

section FourthMomentIterateRate

variable {d s : ℕ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Squared descent inequality (`\eqref{appen:A3:equ1}`, `appendix.tex:1413–1416`)**. -/
theorem sq_descent_lemma (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hxStar : gradient f xStar = 0) (x z : EuclideanSpace ℝ (Fin d)) (φ_t : ℝ) :
    (f (x + φ_t • z) - f xStar) ^ 2 ≤
      (f x - f xStar) ^ 2 + 2 * φ_t * (f x - f xStar) * ⟪gradient f x, z⟫_ℝ +
        φ_t ^ 2 * Υ_H * (f x - f xStar) * ‖z‖ ^ 2 + φ_t ^ 2 * ⟪gradient f x, z⟫_ℝ ^ 2 +
        φ_t ^ 3 * Υ_H * ⟪gradient f x, z⟫_ℝ * ‖z‖ ^ 2 + (Υ_H ^ 2 / 4) * φ_t ^ 4 * ‖z‖ ^ 4 := by
  have hnn : 0 ≤ f (x + φ_t • z) - f xStar :=
    le_trans (by positivity [hf.1]) (objective_gap_and_grad_bounds hf hxStar (x + φ_t • z)).1
  have hdesc := descent_lemma hf x (φ_t • z) xStar
  rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
  linarith [pow_le_pow_left₀ hnn hdesc 2]

/-- **Pointwise Term 2 bound (`\eqref{equ:58}`, `appendix.tex:1426–1428`)**. -/
theorem sq_descent_term2_le (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hxStar : gradient f xStar = 0) (x z : EuclideanSpace ℝ (Fin d)) {φ_t : ℝ} (hφ : 0 < φ_t) :
    φ_t ^ 2 * Υ_H * (f x - f xStar) * ‖z‖ ^ 2 + φ_t ^ 2 * ⟪gradient f x, z⟫_ℝ ^ 2 ≤
      (γ_H / Υ_H) * φ_t * (f x - f xStar) ^ 2 +
        (9 * Υ_H ^ 3 / (4 * γ_H)) * φ_t ^ 3 * ‖z‖ ^ 4 := by
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  have hgrad_sq : ‖gradient f x‖ ^ 2 ≤ 2 * Υ_H * (f x - f xStar) := by
    have h := (objective_gap_and_grad_bounds hf hxStar x).2.2.1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * Υ_H)] at h; linarith
  have hcs : ⟪gradient f x, z⟫_ℝ ^ 2 ≤ ‖gradient f x‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h1 : φ_t ^ 2 * Υ_H * (f x - f xStar) * ‖z‖ ^ 2 + φ_t ^ 2 * ⟪gradient f x, z⟫_ℝ ^ 2 ≤
      3 * Υ_H * φ_t ^ 2 * (f x - f xStar) * ‖z‖ ^ 2 := by
    have h2 : φ_t ^ 2 * ⟪gradient f x, z⟫_ℝ ^ 2 ≤
        φ_t ^ 2 * (2 * Υ_H * (f x - f xStar) * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hgrad_sq (sq_nonneg _)))
        (sq_nonneg _)
    linarith
  have hsq_nn : 0 ≤ (φ_t / (4 * γ_H * Υ_H)) *
      (2 * γ_H * (f x - f xStar) - 3 * Υ_H ^ 2 * φ_t * ‖z‖ ^ 2) ^ 2 := by positivity
  have hid : (γ_H / Υ_H) * φ_t * (f x - f xStar) ^ 2 +
      (9 * Υ_H ^ 3 / (4 * γ_H)) * φ_t ^ 3 * ‖z‖ ^ 4 -
      3 * Υ_H * φ_t ^ 2 * (f x - f xStar) * ‖z‖ ^ 2 =
      (φ_t / (4 * γ_H * Υ_H)) *
        (2 * γ_H * (f x - f xStar) - 3 * Υ_H ^ 2 * φ_t * ‖z‖ ^ 2) ^ 2 := by
    field_simp [hγ.ne', hΥ.ne']; ring
  linarith

/-- **Pointwise Term 3 bound (`\eqref{equ:60}`, `appendix.tex:1433–1437`)**. -/
theorem sq_descent_term3_le (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hxStar : gradient f xStar = 0) (x z : EuclideanSpace ℝ (Fin d)) {φ_t : ℝ} (hφ : 0 ≤ φ_t) :
    φ_t ^ 3 * Υ_H * ⟪gradient f x, z⟫_ℝ * ‖z‖ ^ 2 ≤
      φ_t ^ 3 * Υ_H ^ 3 * (f x - f xStar) ^ 2 + (3 * Υ_H / 4) * φ_t ^ 3 * ‖z‖ ^ 4 := by
  have hΥ : 0 < Υ_H := hf.1.trans hf.2.1
  have hgrad_sq : ‖gradient f x‖ ^ 2 ≤ 2 * Υ_H * (f x - f xStar) := by
    have h := (objective_gap_and_grad_bounds hf hxStar x).2.2.1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * Υ_H)] at h; linarith
  have hgrad4 : ‖gradient f x‖ ^ 4 ≤ 4 * Υ_H ^ 2 * (f x - f xStar) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg ‖gradient f x‖) hgrad_sq 2]
  have hinner : ⟪gradient f x, z⟫_ℝ * ‖z‖ ^ 2 ≤
      (1 / 4) * (4 * Υ_H ^ 2 * (f x - f xStar) ^ 2) + (3 / 4) * ‖z‖ ^ 4 := by
    have h1 : ⟪gradient f x, z⟫_ℝ * ‖z‖ ^ 2 ≤ ‖gradient f x‖ * ‖z‖ ^ 3 := by
      nlinarith [real_inner_le_norm (gradient f x) z, sq_nonneg ‖z‖, norm_nonneg z]
    nlinarith [sq_nonneg (‖gradient f x‖ * ‖z‖ - ‖z‖ ^ 2),
      sq_nonneg (‖gradient f x‖ ^ 2 - ‖z‖ ^ 2)]
  linarith [mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ φ_t ^ 3 * Υ_H)]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {τ : ℕ} {P : Measure[m0] Ω}
  {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {B₀ : Matrix (Fin d) (Fin d) ℝ} {φ_seq : ℕ → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
  {C_g1 C_g2 C_H1 C_H2 γ_S Υ_S q_S C_φ φ : ℝ}

/-- Equivalence between `Integrable (fun ω ↦ (f (y ω) - f xStar) ^ 2) P` and
`Integrable (fun ω ↦ ‖y ω - xStar‖ ^ 4) P` under Assumption 3.1. -/
theorem integrable_objGap_sq_iff_integrable_norm_pow_four
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : AEStronglyMeasurable y P) :
    Integrable (fun ω ↦ (f (y ω) - f xStar) ^ 2) P ↔
      Integrable (fun ω ↦ ‖y ω - xStar‖ ^ 4) P := by
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  constructor
  · intro hf2
    refine (hf2.const_mul (4 / γ_H ^ 2)).mono'
      (((hy_meas.sub aestronglyMeasurable_const).norm).pow 4) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    have hlo := pow_le_pow_left₀ (by positivity)
      (objective_gap_and_grad_bounds hf hxStar (y ω)).1 2
    calc ‖y ω - xStar‖ ^ 4
        = (4 / γ_H ^ 2) * ((γ_H / 2) * ‖y ω - xStar‖ ^ 2) ^ 2 := by field_simp [hγ.ne']; ring
      _ ≤ (4 / γ_H ^ 2) * (f (y ω) - f xStar) ^ 2 :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
  · intro hx4
    refine (hx4.const_mul ((Υ_H / 2) ^ 2)).mono'
      (((hf.2.2.2.1.continuous.comp_aestronglyMeasurable hy_meas).sub
        aestronglyMeasurable_const).pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ f (y ω) - f xStar :=
      le_trans (by positivity) (objective_gap_and_grad_bounds hf hxStar (y ω)).1
    exact (pow_le_pow_left₀ hnn (objective_gap_and_grad_bounds hf hxStar (y ω)).2.2.2 2).trans_eq
      (by ring)

private lemma hessianAvg_traj_bounds (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hB_def : ∀ t ω, B t ω = hessianAvg B₀ (fun i ↦ H_est i ω) t)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ)) (t : ℕ) (ω : Ω) :
    (B t ω).IsSymm ∧ γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω ∧
      B t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ IsUnit (B t ω) ∧
      ‖B t ω‖ ≤ Υ_H ∧ ‖(B t ω)⁻¹‖ ≤ 1 / γ_H := by
  have h := hessianAvg_bounds hf.1 hf.2.1.le (posDef_of_smul_one_le hf.1 hB₀.1).isHermitian.isSymm
    hB₀ (fun i ↦ ⟨(posDef_of_smul_one_le hf.1 (hH_est i ω).1).isHermitian.isSymm, hH_est i ω⟩) t
  rw [← hB_def t ω] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private lemma integrable_grad_pow_four (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hxStar : gradient f xStar = 0) {y : Ω → EuclideanSpace ℝ (Fin d)}
    (hy_meas : AEStronglyMeasurable y P) (hy4 : Integrable (fun ω ↦ ‖y ω - xStar‖ ^ 4) P) :
    Integrable (fun ω ↦ ‖gradient f (y ω)‖ ^ 4) P :=
  (hy4.const_mul (Υ_H ^ 4)).mono'
    (((hf.2.2.2.1.continuous_gradient.comp_aestronglyMeasurable hy_meas).norm).pow 4)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      have hlip : ‖gradient f (y ω)‖ ≤ Υ_H * ‖y ω - xStar‖ := by
        simpa [hxStar] using gradient_lipschitz hf xStar (y ω)
      exact (pow_le_pow_left₀ (norm_nonneg _) hlip 4).trans_eq (mul_pow _ _ 4))

private lemma measurable_onlineNewtonDir_step [SFinite μ_S]
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t)) (t : ℕ) :
    Measurable[m0] (fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) :=
  (measurable_onlineNewtonDir μ_S τ).comp
    ((((htraj.measurable_hessianAvg hH_meas t).mono (ℱ.le t) le_rfl).prodMk
      ((hGrad.2.2.2 t).2.1.measurable.mono (ℱ.le (t + 1)) le_rfl)).prodMk
      (Measurable.of_eval fun j ↦
        ((hSketch.2.2.2.2.2.2 t).2.2.1 j).mono (ℱ.le (t + 1)) le_rfl))

private lemma norm_onlineNewtonDir_ae_le
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ)) (t : ℕ) :
    ∀ᵐ ω ∂P, ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ≤
      ((1 + sketchOpBound γ_S τ) / γ_H) * ‖g t ω‖ := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2] with ω hZlo
  have hBb := hessianAvg_traj_bounds hf htraj.2.1 hB₀ hH_est t ω
  have hna := naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec hBb.2.2.2.1 (g t ω).ofLp
    (sketchParamAlpha μ_S (B t ω)) (sketchParamBeta μ_S (B t ω)) (sketchParamGamma μ_S (B t ω))
    (fun j ↦ if h : j < τ then S t ⟨j, h⟩ ω else 0) τ
  rw [show (fun j ↦ sketchProj (B t ω) (if h : j < τ then S t ⟨j, h⟩ ω else 0)) =
      (fun j ↦ if h : j < τ then sketchProj (B t ω) (S t ⟨j, h⟩ ω) else 0) by
    ext j; split_ifs <;> simp] at hna
  set M := sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω)
  have hz_eq : onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) =
      -((1 - M).toEuclideanLin ((B t ω)⁻¹.toEuclideanLin (g t ω))) :=
    WithLp.ofLp_injective 2 hna
  have hK_le : ‖1 - M‖ ≤ 1 + sketchOpBound γ_S τ := by
    rw [sketchOpBound_def]
    exact (norm_sub_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le
      (norm_sketchMarginalOpOfTuple_le hBb.1 hSketch.2.1 hZlo τ _))
  rw [hz_eq, norm_neg]
  calc ‖(1 - M).toEuclideanLin ((B t ω)⁻¹.toEuclideanLin (g t ω))‖
      ≤ ‖1 - M‖ * ‖(B t ω)⁻¹.toEuclideanLin (g t ω)‖ :=
        (1 - M).l2_opNorm_mulVec ((B t ω)⁻¹.toEuclideanLin (g t ω))
    _ ≤ (1 + sketchOpBound γ_S τ) * ((1 / γ_H) * ‖g t ω‖) :=
        mul_le_mul hK_le ((((B t ω)⁻¹).l2_opNorm_mulVec (g t ω)).trans
          (mul_le_mul_of_nonneg_right hBb.2.2.2.2.2 (norm_nonneg _)))
          (norm_nonneg _) (by linarith [sketchOpBound_nonneg γ_S τ])
    _ = ((1 + sketchOpBound γ_S τ) / γ_H) * ‖g t ω‖ := by ring

/-- **Trajectory fourth-moment integrability induction**: every iterate `x t`, objective gap
`f (x t) - f xStar`, and sketched Newton direction `z_{t,τ}` is $L^4$-integrable. -/
theorem integrable_iterate_pow_four_and_objGap_sq
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (t : ℕ) :
    Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 4) P ∧
      Integrable (fun ω ↦ (f (x t ω) - f xStar) ^ 2) P ∧
      Integrable (fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hx_meas : ∀ k, Measurable[ℱ k] (x k) := fun k ↦
    htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) k
  have hz_from_x : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 4) P →
      Integrable (fun ω ↦ ‖onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω)‖ ^ 4) P := by
    intro k hxk
    have hgrad := integrable_grad_pow_four hf hxStar
      ((hx_meas k).mono (ℱ.le k) le_rfl).aestronglyMeasurable hxk
    have hnoise : Integrable (fun ω ↦ ‖g k ω - gradient f (x k ω)‖ ^ 4) P := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        (hGrad.2.2.2 k).2.2.1
    have hg4 : Integrable (fun ω ↦ ‖g k ω‖ ^ 4) P :=
      ((hgrad.add hnoise).const_mul 8).mono'
        ((((hGrad.2.2.2 k).2.1.mono (ℱ.le (k + 1))).aestronglyMeasurable.norm).pow 4)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          have htri : ‖g k ω‖ ≤ ‖gradient f (x k ω)‖ + ‖g k ω - gradient f (x k ω)‖ := by
            simpa only [add_sub_cancel] using norm_add_le (gradient f (x k ω))
              (g k ω - gradient f (x k ω))
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (add_pow_four_le _ _))
    refine (hg4.const_mul (((1 + sketchOpBound γ_S τ) / γ_H) ^ 4)).mono'
      (((measurable_onlineNewtonDir_step hGrad hSketch htraj hH_meas
        k).aestronglyMeasurable.norm).pow 4) ?_
    filter_upwards [norm_onlineNewtonDir_ae_le hf hSketch htraj hB₀ hH_est k] with ω hle
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 4).trans_eq (mul_pow _ _ 4)
  have hx_all : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 4) P := fun k ↦ by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      refine ((ih.add ((hz_from_x k ih).const_mul ((φ_seq k) ^ 4))).const_mul 8).mono'
        ((((((hx_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable).sub
          aestronglyMeasurable_const).norm).pow 4) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), htraj.2.2 k ω, add_sub_right_comm]
      have htri : ‖(x k ω - xStar) + φ_seq k •
            onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω)‖ ≤
          ‖x k ω - xStar‖ + |φ_seq k| *
            ‖onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω)‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      exact ((pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (add_pow_four_le _ _)).trans_eq <| by
        simp only [Pi.add_apply]
        rw [mul_pow, show |φ_seq k| ^ 4 = (φ_seq k) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  exact ⟨hx_all t, (integrable_objGap_sq_iff_integrable_norm_pow_four hf hxStar
    ((hx_meas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable).mpr (hx_all t),
    hz_from_x t (hx_all t)⟩

private lemma integrable_objGap_mul_inner_dir
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (t : ℕ) {φ_t : ℝ} (hφ : 0 < φ_t) :
    Integrable (fun ω ↦ 2 * φ_t * (f (x t ω) - f xStar) *
      ⟪gradient f (x t ω), onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)⟫_ℝ) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hx_m : Measurable[m0] (x t) :=
    (htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t).mono (ℱ.le t) le_rfl
  have ⟨hx4, hf2, hz4⟩ :=
    integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 t
  have hgrad4 := integrable_grad_pow_four hf hxStar hx_m.aestronglyMeasurable hx4
  have hmeas : AEStronglyMeasurable (fun ω ↦ 2 * φ_t * (f (x t ω) - f xStar) *
      ⟪gradient f (x t ω), onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)⟫_ℝ) P :=
    (aestronglyMeasurable_const.mul ((hf.2.2.2.1.continuous.comp_aestronglyMeasurable
      hx_m.aestronglyMeasurable).sub aestronglyMeasurable_const)).mul
      ((innerSL ℝ).continuous₂.comp_aestronglyMeasurable₂
        (hf.2.2.2.1.continuous_gradient.comp_aestronglyMeasurable hx_m.aestronglyMeasurable)
        (measurable_onlineNewtonDir_step hGrad hSketch htraj hH_meas t).aestronglyMeasurable)
  refine (((hf2.const_mul (1 / 2)).add
      ((hgrad4.const_mul (1 / 4)).add (hz4.const_mul (1 / 4)))).const_mul (2 * φ_t)).mono'
    hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hfg_nn : 0 ≤ f (x t ω) - f xStar :=
    le_trans (by positivity [hf.1]) (objective_gap_and_grad_bounds hf hxStar (x t ω)).1
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * φ_t),
    abs_of_nonneg hfg_nn]
  have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (gradient f (x t ω))
    (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω))) hfg_nn
  set a := f (x t ω) - f xStar
  set b := ‖gradient f (x t ω)‖
  set c := ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖
  nlinarith [sq_nonneg (a - b * c), sq_nonneg (b ^ 2 - c ^ 2)]

/-- **Conditional Term 1 bound (`\eqref{equ:57}`, `appendix.tex:1421–1423`)**. -/
theorem condExp_objGap_mul_inner_dir_le [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ) {t : ℕ}
    (hτ_cond : ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H))
    {φ_t : ℝ} (hφ_pos : 0 < φ_t) :
    P[fun ω ↦ 2 * φ_t * (f (x t ω) - f xStar) *
        ⟪gradient f (x t ω), onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)⟫_ℝ | ℱ t]
      ≤ᵐ[P] fun ω ↦ -(2 * γ_H / Υ_H) * φ_t * (f (x t ω) - f xStar) ^ 2 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [show (fun ω ↦ 2 * φ_t * (f (x t ω) - f xStar) *
        ⟪gradient f (x t ω), onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)⟫_ℝ) = 0 by
        ext ω; rw [Subsingleton.elim (x t ω) xStar]; simp,
      show (fun ω ↦ -(2 * γ_H / Υ_H) * φ_t * (f (x t ω) - f xStar) ^ 2) = 0 by
        ext ω; rw [Subsingleton.elim (x t ω) xStar]; simp, condExp_zero]
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hB_meas : Measurable[ℱ t] (B t) := htraj.measurable_hessianAvg hH_meas t
  have hx_meas : Measurable[ℱ t] (x t) :=
    htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t
  have ⟨_, _, hz4_int⟩ :=
    integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 t
  have hz_int : Integrable (fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) P :=
    ((integrable_const (1 : ℝ)).add hz4_int).mono'
      (measurable_onlineNewtonDir_step hGrad hSketch htraj hH_meas t).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply]
        set r := ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖
        nlinarith [sq_nonneg (r - 1), sq_nonneg (r ^ 2 - 1),
          norm_nonneg (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω))])
  let u : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (2 * φ_t * (f (x t ω) - f xStar)) • gradient f (x t ω)
  have hu_sm : StronglyMeasurable[ℱ t] u :=
    (stronglyMeasurable_const.mul
      (((hf.2.2.2.1.continuous.measurable.comp hx_meas).stronglyMeasurable).sub
        stronglyMeasurable_const)).smul
      (hf.2.2.2.1.continuous_gradient.measurable.comp hx_meas).stronglyMeasurable
  have hu_eq : ∀ ω, innerSL ℝ (u ω) (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) =
      2 * φ_t * (f (x t ω) - f xStar) *
        ⟪gradient f (x t ω), onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)⟫_ℝ :=
    fun ω ↦ by simp [u, innerSL_apply_apply]
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_sm
    (by simp_rw [hu_eq]
        exact integrable_objGap_mul_inner_dir hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas
          hx0 t hφ_pos)
    hz_int
  simp_rw [hu_eq] at hpull
  have hce_z := condExp_onlineNewtonDir_eq hGrad hSketch hγ hB_meas (hH_meas t)
    (Eventually.of_forall fun ω ↦ (hessianAvg_traj_bounds hf htraj.2.1 hB₀ hH_est t ω).1)
    (Eventually.of_forall fun ω ↦ (hessianAvg_traj_bounds hf htraj.2.1 hB₀ hH_est t ω).2.1)
  filter_upwards [hpull, hce_z, (hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond] with
    ω hpullω hceω hZlo hτω
  rw [hpullω, show innerSL ℝ (u ω) _ = 2 * φ_t * (f (x t ω) - f xStar) *
      ⟪gradient f (x t ω),
        P[fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) | ℱ t] ω⟫_ℝ by
    simp [u, innerSL_apply_apply], hceω]
  set v := gradient f (x t ω); set K := sketchExpectedMarginalOp μ_S τ (B t ω)
  have hBb := hessianAvg_traj_bounds hf htraj.2.1 hB₀ hH_est t ω
  have hZ_bds := expectedSketchProj_and_param_bounds hBb.1 hSketch.2.1 hZlo
  have hK_norm : ‖K‖ ≤ γ_H / (2 * Υ_H) := by
    have hlem37 := norm_expectedMarginalOp_le hZ_bds.1 hSketch.2.1 hZlo hZ_bds.2.2.1
      (hZ_bds.2.2.2.2.2.2 inferInstance).2.2.1 hτ
    rw [← sketchParamMu_eq_paramMu hBb.1, mul_assoc] at hlem37
    change ‖expectedMarginalOp (paramAlpha (sketchParamMu μ_S (B t ω)) (sketchParamNu μ_S (B t ω)))
      (paramBeta (sketchParamMu μ_S (B t ω)) (sketchParamNu μ_S (B t ω)))
      (paramGamma (sketchParamMu μ_S (B t ω)) (sketchParamNu μ_S (B t ω)))
      (expectedSketchProj μ_S (B t ω) id) τ‖ ≤ _
    exact hlem37.trans ((mul_le_mul_of_nonneg_left hτω (by norm_num)).trans_eq
      (by rw [mul_div_assoc', show (4 : ℝ) * Υ_H = 2 * (2 * Υ_H) by ring,
        mul_div_mul_left _ _ two_ne_zero]))
  have hKB : ‖K * (B t ω)⁻¹‖ ≤ 1 / (2 * Υ_H) :=
    calc ‖K * (B t ω)⁻¹‖ ≤ ‖K‖ * ‖(B t ω)⁻¹‖ := norm_mul_le _ _
      _ ≤ (γ_H / (2 * Υ_H)) * (1 / γ_H) :=
          mul_le_mul hK_norm hBb.2.2.2.2.2 (norm_nonneg _) (by positivity)
      _ = 1 / (2 * Υ_H) := by field_simp [hγ.ne', hΥ.ne']
  have hK_term : ⟪v, (K * (B t ω)⁻¹).toEuclideanLin v⟫_ℝ ≤ (1 / (2 * Υ_H)) * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left ((K * (B t ω)⁻¹).l2_opNorm_mulVec v) (norm_nonneg _)).trans <| by
        nlinarith [sq_nonneg ‖v‖]
  have hinner_le :
      ⟪v, -(((1 - K) * (B t ω)⁻¹).toEuclideanLin v)⟫_ℝ ≤ -(1 / (2 * Υ_H)) * ‖v‖ ^ 2 := by
    rw [Matrix.sub_mul, Matrix.one_mul, map_sub, LinearMap.sub_apply, inner_neg_right,
      inner_sub_right]
    have hlo := inv_quad_form_lower_bound hγ hΥ hBb.2.1 hBb.2.2.1 v
    have : -(1 / Υ_H) * ‖v‖ ^ 2 + (1 / (2 * Υ_H)) * ‖v‖ ^ 2 = -(1 / (2 * Υ_H)) * ‖v‖ ^ 2 := by
      field_simp [hΥ.ne']; ring
    linarith
  have hfg_nn : 0 ≤ f (x t ω) - f xStar :=
    le_trans (by positivity) (objective_gap_and_grad_bounds hf hxStar (x t ω)).1
  have hpl : 2 * γ_H * (f (x t ω) - f xStar) ≤ ‖v‖ ^ 2 := by
    have h := (objective_gap_and_grad_bounds hf hxStar (x t ω)).2.1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * γ_H)] at h; linarith
  calc 2 * φ_t * (f (x t ω) - f xStar) * ⟪v, -(((1 - K) * (B t ω)⁻¹).toEuclideanLin v)⟫_ℝ
      ≤ 2 * φ_t * (f (x t ω) - f xStar) * (-(1 / (2 * Υ_H)) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = -(φ_t / Υ_H) * (f (x t ω) - f xStar) * ‖v‖ ^ 2 := by field_simp [hΥ.ne']
    _ ≤ -(φ_t / Υ_H) * (f (x t ω) - f xStar) * (2 * γ_H * (f (x t ω) - f xStar)) :=
        mul_le_mul_of_nonpos_left hpl (by nlinarith [div_pos hφ_pos hΥ])
    _ = -(2 * γ_H / Υ_H) * φ_t * (f (x t ω) - f xStar) ^ 2 := by ring

/-- **Conditional Term 4 bound (`\eqref{equ:61}`, `appendix.tex:1441–1451`)**. -/
theorem condExp_norm_onlineNewtonDir_pow_four_le [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (t : ℕ) :
    P[fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 | ℱ t] ≤ᵐ[P]
      fun ω ↦
        (32 * (1 + sketchOpBound γ_S τ) ^ 4 * (Υ_H ^ 2 + C_g1 / γ_H ^ 2) / γ_H ^ 4) *
          (f (x t ω) - f xStar) ^ 2 +
        8 * (1 + sketchOpBound γ_S τ) ^ 4 * C_g2 / γ_H ^ 4 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  have hx_meas : Measurable[ℱ t] (x t) :=
    htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t
  have ⟨hx4_int, _, hz4_int⟩ :=
    integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 t
  have hgrad4_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖gradient f (x t ω)‖ ^ 4) :=
    ((hf.2.2.2.1.continuous_gradient.measurable.comp hx_meas).stronglyMeasurable.norm).pow 4
  have hgrad4_int := integrable_grad_pow_four hf hxStar
    (hx_meas.mono (ℱ.le t) le_rfl).aestronglyMeasurable hx4_int
  have hnoise_int : Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 4) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (hGrad.2.2.2 t).2.2.1
  set cK : ℝ := 8 * (1 + sketchOpBound γ_S τ) ^ 4 / γ_H ^ 4
  have hcK_nn : 0 ≤ cK := by dsimp [cK]; have := sketchOpBound_nonneg γ_S τ; positivity
  have hae_le : (fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4) ≤ᵐ[P]
      fun ω ↦ cK * (‖gradient f (x t ω)‖ ^ 4 + ‖g t ω - gradient f (x t ω)‖ ^ 4) := by
    filter_upwards [norm_onlineNewtonDir_ae_le hf hSketch htraj hB₀ hH_est t] with ω hle
    have htri : ‖g t ω‖ ≤ ‖gradient f (x t ω)‖ + ‖g t ω - gradient f (x t ω)‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le (gradient f (x t ω)) (g t ω - gradient f (x t ω))
    have h4 := (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (add_pow_four_le _ _)
    calc ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4
        ≤ (((1 + sketchOpBound γ_S τ) / γ_H) * ‖g t ω‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 4
      _ = ((1 + sketchOpBound γ_S τ) ^ 4 / γ_H ^ 4) * ‖g t ω‖ ^ 4 := by rw [mul_pow, div_pow]
      _ ≤ ((1 + sketchOpBound γ_S τ) ^ 4 / γ_H ^ 4) *
            (8 * (‖gradient f (x t ω)‖ ^ 4 + ‖g t ω - gradient f (x t ω)‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left h4 (by have := sketchOpBound_nonneg γ_S τ; positivity)
      _ = cK * (‖gradient f (x t ω)‖ ^ 4 + ‖g t ω - gradient f (x t ω)‖ ^ 4) := by dsimp [cK]; ring
  have hmono := condExp_mono (m := ℱ t) hz4_int ((hgrad4_int.add hnoise_int).const_mul cK) hae_le
  have hcmul := condExp_const_mul_ae (m := ℱ t) (P := P) cK
    (fun ω ↦ ‖gradient f (x t ω)‖ ^ 4 + ‖g t ω - gradient f (x t ω)‖ ^ 4)
  have hadd := condExp_add hgrad4_int hnoise_int (ℱ t)
  have hself := condExp_of_stronglyMeasurable (ℱ.le t) hgrad4_sm hgrad4_int
  have hnoise_ce : P[fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 4 | ℱ t] ≤ᵐ[P]
      fun ω ↦ C_g1 * ‖x t ω - xStar‖ ^ 4 + C_g2 := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (hGrad.2.2.2 t).2.2.2.2
  filter_upwards [hmono, hcmul, hadd, hnoise_ce] with ω hm hc ha hn
  have hstep1 : P[fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 | ℱ t] ω ≤
      cK * (‖gradient f (x t ω)‖ ^ 4 + (C_g1 * ‖x t ω - xStar‖ ^ 4 + C_g2)) := by
    have h1 : P[fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 | ℱ t] ω ≤
        cK * P[fun ω ↦ ‖gradient f (x t ω)‖ ^ 4 + ‖g t ω - gradient f (x t ω)‖ ^ 4 | ℱ t] ω :=
      hm.trans_eq hc
    have ha' : P[fun ω ↦ ‖gradient f (x t ω)‖ ^ 4 + ‖g t ω - gradient f (x t ω)‖ ^ 4 | ℱ t] ω =
        ‖gradient f (x t ω)‖ ^ 4 + P[fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 4 | ℱ t] ω := by
      change P[(fun ω ↦ ‖gradient f (x t ω)‖ ^ 4) +
        (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 4) | ℱ t] ω = _
      rw [ha]; simp only [Pi.add_apply, hself]
    rw [ha'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) hcK_nn)
  have hgrad4 : ‖gradient f (x t ω)‖ ^ 4 ≤ 4 * Υ_H ^ 2 * (f (x t ω) - f xStar) ^ 2 := by
    have h := (objective_gap_and_grad_bounds hf hxStar (x t ω)).2.2.1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * Υ_H)] at h
    nlinarith [pow_le_pow_left₀ (sq_nonneg ‖gradient f (x t ω)‖) (by linarith :
      ‖gradient f (x t ω)‖ ^ 2 ≤ 2 * Υ_H * (f (x t ω) - f xStar)) 2]
  have hx4 : ‖x t ω - xStar‖ ^ 4 ≤ (4 / γ_H ^ 2) * (f (x t ω) - f xStar) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (objective_gap_and_grad_bounds hf hxStar (x t ω)).1 2
    calc ‖x t ω - xStar‖ ^ 4
        = (4 / γ_H ^ 2) * ((γ_H / 2) * ‖x t ω - xStar‖ ^ 2) ^ 2 := by field_simp [hγ.ne']; ring
      _ ≤ (4 / γ_H ^ 2) * (f (x t ω) - f xStar) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hCg1 : 0 < C_g1 := hGrad.2.1
  calc P[fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 | ℱ t] ω
      ≤ cK * (4 * Υ_H ^ 2 * (f (x t ω) - f xStar) ^ 2 +
          (C_g1 * ((4 / γ_H ^ 2) * (f (x t ω) - f xStar) ^ 2) + C_g2)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add hgrad4 (add_le_add
          (mul_le_mul_of_nonneg_left hx4 hCg1.le) le_rfl)) hcK_nn)
    _ = (32 * (1 + sketchOpBound γ_S τ) ^ 4 * (Υ_H ^ 2 + C_g1 / γ_H ^ 2) / γ_H ^ 4) *
          (f (x t ω) - f xStar) ^ 2 +
        8 * (1 + sketchOpBound γ_S τ) ^ 4 * C_g2 / γ_H ^ 4 := by
        dsimp [cK]; field_simp [hγ.ne']; ring

/-- **Conditional squared objective-gap recursion (`\eqref{equ:62}`, `appendix.tex:1453–1456`)**. -/
theorem condExp_objGap_sq_succ_le [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ) {t : ℕ} (hφ_pos : 0 < φ_seq t)
    (hτ_cond : ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    let C₁ := 32 * (1 + sketchOpBound γ_S τ) ^ 4 * (Υ_H ^ 2 + C_g1 / γ_H ^ 2) / γ_H ^ 4
    let C₂ := 8 * (1 + sketchOpBound γ_S τ) ^ 4 * C_g2 / γ_H ^ 4
    P[fun ω ↦ (f (x (t + 1) ω) - f xStar) ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦
        (1 - ((γ_H / Υ_H) * φ_seq t -
            ((9 * Υ_H ^ 3 * C₁ + 4 * Υ_H ^ 3 * γ_H + 3 * C₁ * Υ_H * γ_H) / (4 * γ_H)) *
              (φ_seq t) ^ 3 -
            (Υ_H ^ 2 * C₁ / 4) * (φ_seq t) ^ 4)) * (f (x t ω) - f xStar) ^ 2 +
          ((9 * Υ_H ^ 3 * C₂ + 3 * C₂ * Υ_H * γ_H) / (4 * γ_H)) * (φ_seq t) ^ 3 +
          (Υ_H ^ 2 * C₂ / 4) * (φ_seq t) ^ 4 := by
  intro C₁ C₂
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  have hx_meas : Measurable[ℱ t] (x t) :=
    htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t
  have ⟨_, hf2_int, hz4_int⟩ :=
    integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 t
  have ⟨_, hf2_succ_int, _⟩ :=
    integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0
      (t + 1)
  have hf2_sm : StronglyMeasurable[ℱ t] (fun ω ↦ (f (x t ω) - f xStar) ^ 2) :=
    (((hf.2.2.2.1.continuous.measurable.comp hx_meas).stronglyMeasurable).sub
      stronglyMeasurable_const).pow 2
  set φ_t := φ_seq t
  set a_f : ℝ := 1 + (γ_H / Υ_H) * φ_t + φ_t ^ 3 * Υ_H ^ 3
  set a_z : ℝ := (9 * Υ_H ^ 3 / (4 * γ_H)) * φ_t ^ 3 + (3 * Υ_H / 4) * φ_t ^ 3 +
      (Υ_H ^ 2 / 4) * φ_t ^ 4
  have ha_z_nn : 0 ≤ a_z := by dsimp [a_z]; positivity
  let term1 : Ω → ℝ := fun ω ↦ 2 * φ_t * (f (x t ω) - f xStar) *
    ⟪gradient f (x t ω), onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)⟫_ℝ
  have hterm1_int : Integrable term1 P :=
    integrable_objGap_mul_inner_dir hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 t hφ_pos
  have hpt : ∀ ω, (f (x (t + 1) ω) - f xStar) ^ 2 ≤
      a_f * (f (x t ω) - f xStar) ^ 2 + term1 ω +
        a_z * ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 := fun ω ↦ by
    rw [htraj.2.2 t ω]
    have hsq := sq_descent_lemma hf hxStar (x t ω)
      (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) φ_t
    have ht2 := sq_descent_term2_le hf hxStar (x t ω)
      (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) hφ_pos
    have ht3 := sq_descent_term3_le hf hxStar (x t ω)
      (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) hφ_pos.le
    dsimp only [a_f, a_z, term1]; linarith
  have hmono := condExp_mono (m := ℱ t) hf2_succ_int
    (((hf2_int.const_mul a_f).add hterm1_int).add (hz4_int.const_mul a_z))
    (Eventually.of_forall hpt)
  have hadd1 := condExp_add ((hf2_int.const_mul a_f).add hterm1_int) (hz4_int.const_mul a_z) (ℱ t)
  have hadd2 := condExp_add (hf2_int.const_mul a_f) hterm1_int (ℱ t)
  have hcm1 := condExp_const_mul_ae (m := ℱ t) (P := P) a_f (fun ω ↦ (f (x t ω) - f xStar) ^ 2)
  have hcm2 := condExp_const_mul_ae (m := ℱ t) (P := P) a_z
    (fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4)
  have hself := condExp_of_stronglyMeasurable (ℱ.le t) hf2_sm hf2_int
  have ht1_ce := condExp_objGap_mul_inner_dir_le hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas
    hx0 hτ hτ_cond hφ_pos
  have ht4_ce := condExp_norm_onlineNewtonDir_pow_four_le hf hxStar hGrad hSketch htraj hB₀ hH_est
    hH_meas hx0 t
  filter_upwards [hmono, hadd1, hadd2, hcm1, hcm2, ht1_ce, ht4_ce] with
    ω hm ha1 ha2 hc1 hc2 h1 h4
  have hexp : P[fun ω ↦ (f (x (t + 1) ω) - f xStar) ^ 2 | ℱ t] ω ≤
      a_f * (f (x t ω) - f xStar) ^ 2 + P[term1 | ℱ t] ω +
        a_z * P[fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 | ℱ t] ω := by
    have hstep := hm.trans_eq ha1
    simp only [Pi.add_apply] at hstep ha2 ⊢
    rw [ha2, hc1, hc2, hself] at hstep; exact hstep
  have h1' : P[term1 | ℱ t] ω ≤ -(2 * γ_H / Υ_H) * φ_t * (f (x t ω) - f xStar) ^ 2 := h1
  have h4' :
      a_z * P[fun ω ↦ ‖onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)‖ ^ 4 | ℱ t] ω ≤
        a_z * (C₁ * (f (x t ω) - f xStar) ^ 2 + C₂) := mul_le_mul_of_nonneg_left h4 ha_z_nn
  have hid : a_f * (f (x t ω) - f xStar) ^ 2 +
      (-(2 * γ_H / Υ_H) * φ_t * (f (x t ω) - f xStar) ^ 2) +
      a_z * (C₁ * (f (x t ω) - f xStar) ^ 2 + C₂) =
      (1 - ((γ_H / Υ_H) * φ_t -
          ((9 * Υ_H ^ 3 * C₁ + 4 * Υ_H ^ 3 * γ_H + 3 * C₁ * Υ_H * γ_H) / (4 * γ_H)) * φ_t ^ 3 -
          (Υ_H ^ 2 * C₁ / 4) * φ_t ^ 4)) * (f (x t ω) - f xStar) ^ 2 +
        ((9 * Υ_H ^ 3 * C₂ + 3 * C₂ * Υ_H * γ_H) / (4 * γ_H)) * φ_t ^ 3 +
        (Υ_H ^ 2 * C₂ / 4) * φ_t ^ 4 := by
    dsimp only [a_f, a_z]; field_simp [hγ.ne', hΥ.ne']; ring
  linarith

/-- **Lemma 4.5, Part 1 (`\eqref{equ:64}` & `\eqref{equ:cov_lemma_p1}`, `appendix.tex:1412–1472`)**:
for $C_\varphi > 0$ and $\varphi \in (0, 1)$,
$\mathbb{E}[(f(x_t) - f^\star)^2] = O(\varphi_t^2)$ and
$\mathbb{E}[\|x_t - x^\star\|^4] = O(\varphi_t^2)$. -/
theorem fourth_moment_iterate_rate [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hC_φ : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    (∃ M₁ > 0, ∀ t, ∫ ω, (f (x t ω) - f xStar) ^ 2 ∂P ≤ M₁ * (stepSize C_φ φ t) ^ 2) ∧
      (∃ M_x > 0, ∀ t, ∫ ω, ‖x t ω - xStar‖ ^ 4 ∂P ≤ M_x * (stepSize C_φ φ t) ^ 2) := by
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  have hCg1 : 0 < C_g1 := hGrad.2.1; have hCg2 : 0 < C_g2 := hGrad.2.2.1
  set C₁ : ℝ := 32 * (1 + sketchOpBound γ_S τ) ^ 4 * (Υ_H ^ 2 + C_g1 / γ_H ^ 2) / γ_H ^ 4
  set C₂ : ℝ := 8 * (1 + sketchOpBound γ_S τ) ^ 4 * C_g2 / γ_H ^ 4
  set A₁ : ℝ := (9 * Υ_H ^ 3 * C₁ + 4 * Υ_H ^ 3 * γ_H + 3 * C₁ * Υ_H * γ_H) / (4 * γ_H)
  set A₂ : ℝ := Υ_H ^ 2 * C₁ / 4
  set K' : ℝ := (9 * Υ_H ^ 3 * C₂ + 3 * γ_H * Υ_H * C₂ + γ_H * Υ_H ^ 2 * C₂ * C_φ) / (4 * γ_H)
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; have := sketchOpBound_nonneg γ_S τ; positivity
  have hK'_nn : 0 ≤ K' := by dsimp [K']; positivity
  have hlim : Tendsto (fun t : ℕ ↦ A₁ * (stepSize C_φ φ t) ^ 2 + A₂ * (stepSize C_φ φ t) ^ 3)
      atTop (𝓝 0) := by
    have h0 := stepSize_tendsto_zero (C_φ := C_φ) hφ0
    simpa only [zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero] using
      ((h0.pow 2).const_mul A₁).add ((h0.pow 3).const_mul A₂)
  obtain ⟨t₀, ht₀⟩ := (hlim.eventually (gt_mem_nhds
    (by positivity : 0 < γ_H / (2 * Υ_H)))).exists_forall_of_atTop
  let u : ℕ → ℝ := fun t ↦ ∫ ω, (f (x t ω) - f xStar) ^ 2 ∂P
  have hrec : ∀ t ≥ t₀,
      u (t + 1) ≤ (1 - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t) * u t +
        K' * (stepSize C_φ φ t) ^ ((2 : ℝ) + 1) := by
    intro t ht
    have hφt_pos : 0 < stepSize C_φ φ t := stepSize_pos hC_φ t
    have hφt_le : stepSize C_φ φ t ≤ C_φ :=
      (stepSize_antitone hC_φ.le hφ0.le (Nat.zero_le t)).trans_eq (by simp [stepSize_def])
    have ⟨_, hf2_int, _⟩ :=
      integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas
        hx0 t
    have hce := condExp_objGap_sq_succ_le hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 hτ
      hφt_pos (hτ_cond t)
    have hsmall : A₁ * (stepSize C_φ φ t) ^ 2 + A₂ * (stepSize C_φ φ t) ^ 3 ≤ γ_H / (2 * Υ_H) :=
      (ht₀ t ht).le
    have hce' : P[fun ω ↦ (f (x (t + 1) ω) - f xStar) ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ (1 - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t) * (f (x t ω) - f xStar) ^ 2 +
          K' * (stepSize C_φ φ t) ^ 3 := by
      filter_upwards [hce] with ω hω
      change P[fun ω ↦ (f (x (t + 1) ω) - f xStar) ^ 2 | ℱ t] ω ≤
        (1 - ((γ_H / Υ_H) * stepSize C_φ φ t - A₁ * (stepSize C_φ φ t) ^ 3 -
            A₂ * (stepSize C_φ φ t) ^ 4)) * (f (x t ω) - f xStar) ^ 2 +
          ((9 * Υ_H ^ 3 * C₂ + 3 * C₂ * Υ_H * γ_H) / (4 * γ_H)) * (stepSize C_φ φ t) ^ 3 +
          (Υ_H ^ 2 * C₂ / 4) * (stepSize C_φ φ t) ^ 4 at hω
      have hcoeff : 1 - ((γ_H / Υ_H) * stepSize C_φ φ t - A₁ * (stepSize C_φ φ t) ^ 3 -
            A₂ * (stepSize C_φ φ t) ^ 4) ≤ 1 - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t := by
        have h1 : A₁ * (stepSize C_φ φ t) ^ 3 + A₂ * (stepSize C_φ φ t) ^ 4 ≤
            (γ_H / (2 * Υ_H)) * stepSize C_φ φ t := by
          nlinarith [mul_le_mul_of_nonneg_right hsmall hφt_pos.le]
        have hhalf : (γ_H / Υ_H) * stepSize C_φ φ t - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t =
            (γ_H / (2 * Υ_H)) * stepSize C_φ φ t := by field_simp [hΥ.ne']; ring
        linarith
      have hconst : ((9 * Υ_H ^ 3 * C₂ + 3 * C₂ * Υ_H * γ_H) / (4 * γ_H)) *
            (stepSize C_φ φ t) ^ 3 + (Υ_H ^ 2 * C₂ / 4) * (stepSize C_φ φ t) ^ 4 ≤
            K' * (stepSize C_φ φ t) ^ 3 := by
        have h4 : (Υ_H ^ 2 * C₂ / 4) * (stepSize C_φ φ t) ^ 4 ≤
            (Υ_H ^ 2 * C₂ * C_φ / 4) * (stepSize C_φ φ t) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left hφt_le (by positivity :
            0 ≤ (Υ_H ^ 2 * C₂ / 4) * (stepSize C_φ φ t) ^ 3)]
        have hid : ((9 * Υ_H ^ 3 * C₂ + 3 * C₂ * Υ_H * γ_H) / (4 * γ_H)) *
              (stepSize C_φ φ t) ^ 3 + (Υ_H ^ 2 * C₂ * C_φ / 4) * (stepSize C_φ φ t) ^ 3 =
            K' * (stepSize C_φ φ t) ^ 3 := by dsimp only [K']; field_simp [hγ.ne']
        linarith
      exact hω.trans (by nlinarith [sq_nonneg (f (x t ω) - f xStar)])
    rw [show (stepSize C_φ φ t) ^ ((2 : ℝ) + 1) = (stepSize C_φ φ t) ^ 3 by
      rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    calc u (t + 1)
        = ∫ ω, P[fun ω ↦ (f (x (t + 1) ω) - f xStar) ^ 2 | ℱ t] ω ∂P :=
          (integral_condExp (ℱ.le t)).symm
      _ ≤ ∫ ω, ((1 - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t) * (f (x t ω) - f xStar) ^ 2 +
            K' * (stepSize C_φ φ t) ^ 3) ∂P :=
          integral_mono_ae integrable_condExp ((hf2_int.const_mul _).add (integrable_const _)) hce'
      _ = (1 - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t) * u t + K' * (stepSize C_φ φ t) ^ 3 := by
          rw [integral_add (hf2_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
  obtain ⟨M₀, hM₀, hM₀_bd⟩ := exists_bound_stepSize_pow_of_rec (u := u)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hC_φ hφ0 hφ1
    (by positivity : 0 < γ_H / (2 * Υ_H)) hK'_nn hrec
  have hM₁_bd : ∀ t, ∫ ω, (f (x t ω) - f xStar) ^ 2 ∂P ≤ (M₀ + 1) * (stepSize C_φ φ t) ^ 2 := by
    intro t; have h := hM₀_bd t
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    nlinarith [sq_nonneg (stepSize C_φ φ t)]
  refine ⟨⟨M₀ + 1, by linarith, hM₁_bd⟩, ⟨(4 / γ_H ^ 2) * (M₀ + 1), by positivity, fun t ↦ ?_⟩⟩
  have ⟨hx4_int, hf2_int, _⟩ :=
    integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas hx0 t
  calc ∫ ω, ‖x t ω - xStar‖ ^ 4 ∂P
      ≤ ∫ ω, (4 / γ_H ^ 2) * (f (x t ω) - f xStar) ^ 2 ∂P :=
        integral_mono hx4_int (hf2_int.const_mul _) fun ω ↦ by
          have hsq := pow_le_pow_left₀ (by positivity)
            (objective_gap_and_grad_bounds hf hxStar (x t ω)).1 2
          calc ‖x t ω - xStar‖ ^ 4
              = (4 / γ_H ^ 2) * ((γ_H / 2) * ‖x t ω - xStar‖ ^ 2) ^ 2 := by
                field_simp [hγ.ne']; ring
            _ ≤ (4 / γ_H ^ 2) * (f (x t ω) - f xStar) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (4 / γ_H ^ 2) * ∫ ω, (f (x t ω) - f xStar) ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (4 / γ_H ^ 2) * ((M₀ + 1) * (stepSize C_φ φ t) ^ 2) :=
        mul_le_mul_of_nonneg_left (hM₁_bd t) (by positivity)
    _ = (4 / γ_H ^ 2) * (M₀ + 1) * (stepSize C_φ φ t) ^ 2 := by ring

end FourthMomentIterateRate

/-! ### 3. Part 2: Fourth-Moment Rate for the Online Hessian Average $B_t$ -/

section FourthMomentHessianRate

variable {d s : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {τ : ℕ} {P : Measure[m0] Ω}
  {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S q_S C_φ φ : ℝ}

private lemma inv_sq_le_mul_stepSize_sq {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) :
    1 / (t : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 * φ) / C_φ ^ 2) * (stepSize C_φ φ t) ^ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hstep_sq : (stepSize C_φ φ t) ^ 2 = C_φ ^ 2 / ((t : ℝ) + 1) ^ (2 * φ) := by
    rw [stepSize_def, div_pow, ← Real.rpow_natCast (((t : ℝ) + 1) ^ φ) 2,
      ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  have h3 : ((t : ℝ) + 1) ^ (2 * φ) ≤ (2 : ℝ) ^ (2 * φ) * (t : ℝ) ^ 2 :=
    ((Real.rpow_le_rpow (by positivity) (by linarith : (t : ℝ) + 1 ≤ 2 * (t : ℝ))
      (by positivity)).trans_eq (Real.mul_rpow (by norm_num) ht_pos.le)).trans <|
      mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_natCast (t : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith)) (by positivity)
  have hdenom : 0 < ((t : ℝ) + 1) ^ (2 * φ) := Real.rpow_pos_of_pos (by positivity) _
  rw [hstep_sq, show ((2 : ℝ) ^ (2 * φ) / C_φ ^ 2) * (C_φ ^ 2 / ((t : ℝ) + 1) ^ (2 * φ)) =
      (2 : ℝ) ^ (2 * φ) / ((t : ℝ) + 1) ^ (2 * φ) by field_simp [hC.ne', hdenom.ne'],
    div_le_div_iff₀ (sq_pos_of_pos ht_pos) hdenom]
  linarith

private lemma integrable_hessianAvg_sub_pow_four [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hB_def : ∀ t ω, B t ω = hessianAvg B₀ (fun i ↦ H_est i ω) t)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    {t : ℕ} (hB_meas : Measurable[ℱ t] (B t)) :
    Integrable (fun ω ↦ ‖B t ω - H xStar‖ ^ 4) P :=
  Integrable.of_bound ((((hB_meas.mono (ℱ.le t) le_rfl).aestronglyMeasurable.sub
    aestronglyMeasurable_const).norm).pow 4) ((Υ_H + ‖H xStar‖) ^ 4)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hessianAvg_traj_bounds hf hB_def hB₀ hH_est t ω).2.2.2.2.1 le_rfl)) 4)

/-- **Part 2 given the Part 1 iterate rate (`\eqref{appen:A3:equ12}`–`\eqref{appen:A3:equ15}`,
`appendix.tex:1473–1504`)**. -/
theorem fourth_moment_hessianAvg_rate_of_iterate_rate [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hB_def : ∀ t ω, B t ω = hessianAvg B₀ (fun i ↦ H_est i ω) t)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hx_meas : ∀ t, Measurable[ℱ t] (x t))
    (hx4_int : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 4) P)
    (hC_φ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    {M_x : ℝ} (hMx_pos : 0 < M_x)
    (hMx_bd : ∀ t, ∫ ω, ‖x t ω - xStar‖ ^ 4 ∂P ≤ M_x * (stepSize C_φ φ t) ^ 2) :
    ∃ M_B > 0, ∀ t, ∫ ω, ‖B t ω - H xStar‖ ^ 4 ∂P ≤ M_B * (stepSize C_φ φ t) ^ 2 := by
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  have hΥL : 0 ≤ Υ_L := hf.2.2.1
  have hCH1 : 0 < C_H1 := hHess.2.1; have hCH2 : 0 < C_H2 := hHess.2.2.1
  have hφ0 : 0 < φ := by linarith
  have hH_cont : Continuous H := Metric.continuous_iff.mpr fun u ε hε ↦
    ⟨ε / (Υ_L + 1), div_pos hε (by linarith), fun v hv ↦ by
      rw [dist_eq_norm] at hv ⊢
      have h1 := hf.2.2.2.2.2 v u
      have h2 : Υ_L * ‖v - u‖ ≤ (Υ_L + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
      have h3 := (lt_div_iff₀ (by linarith : 0 < Υ_L + 1)).mp hv
      linarith⟩
  let D : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun i ω ↦ H_est i ω - H (x i ω)
  have hHxi_sm : ∀ i, StronglyMeasurable[ℱ i] (fun ω ↦ H (x i ω)) := fun i ↦
    (hH_cont.measurable.comp (hx_meas i)).stronglyMeasurable
  have hHxi_int : ∀ i, Integrable (fun ω ↦ H (x i ω)) P := fun i ↦
    Integrable.of_bound ((hHxi_sm i).mono (ℱ.le i)).aestronglyMeasurable Υ_H
      (Eventually.of_forall fun ω ↦ by
        have hpd := posDef_of_smul_one_le hγ (hf.2.2.2.2.1 (x i ω)).1
        have heq : ‖H (x i ω)‖ = hpd.isHermitian.isSymm.maxEigenvalue :=
          hpd.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
        rw [heq]
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact hΥ.le
        · have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
          refine hpd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
          have h := (Matrix.le_iff.mp (hf.2.2.2.2.1 (x i ω)).2).dotProduct_mulVec_nonneg v
          rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
            smul_eq_mul, sub_nonneg] at h)
  have hD_sm : ∀ i, StronglyMeasurable[ℱ (i + 1)] (D i) := fun i ↦
    (hHess.2.2.2 i).2.1.sub ((hHxi_sm i).mono (ℱ.mono (Nat.le_succ i)))
  have hD_int : ∀ i, Integrable (D i) P := fun i ↦ (hHess.2.2.2 i).1.sub (hHxi_int i)
  have hD4_int : ∀ i, Integrable (fun ω ↦ ‖D i ω‖ ^ 4) P := fun i ↦ by
    simpa only [D, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (hHess.2.2.2 i).2.2.1
  have hD_ce0 : ∀ i, P[D i | ℱ i] =ᵐ[P] 0 := fun i ↦ by
    have hsub := condExp_sub (hHess.2.2.2 i).1 (hHxi_int i) (ℱ i)
    have hself := condExp_of_stronglyMeasurable (ℱ.le i) (hHxi_sm i) (hHxi_int i)
    filter_upwards [hsub, (hHess.2.2.2 i).2.2.2.1] with ω hs hHce
    change P[H_est i - fun ω ↦ H (x i ω) | ℱ i] ω = 0
    rw [hs]; simp only [Pi.sub_apply, hHce, hself, sub_self]
  have hD4_bd : ∀ i, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt (C_H1 * M_x * C_φ ^ 2 + C_H2) := fun i ↦ by
    have hce_i : P[fun ω ↦ ‖D i ω‖ ^ 4 | ℱ i] ≤ᵐ[P] fun ω ↦ C_H1 * ‖x i ω - xStar‖ ^ 4 + C_H2 := by
      simpa only [D, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        (hHess.2.2.2 i).2.2.2.2
    have hint_le : ∫ ω, ‖D i ω‖ ^ 4 ∂P ≤ C_H1 * M_x * C_φ ^ 2 + C_H2 := by
      have h1 : ∫ ω, ‖D i ω‖ ^ 4 ∂P ≤ ∫ ω, (C_H1 * ‖x i ω - xStar‖ ^ 4 + C_H2) ∂P := by
        rw [← integral_condExp (ℱ.le i)]
        exact integral_mono_ae integrable_condExp
          (((hx4_int i).const_mul C_H1).add (integrable_const C_H2)) hce_i
      rw [integral_add ((hx4_int i).const_mul C_H1) (integrable_const C_H2), integral_const_mul,
        integral_const, probReal_univ, one_smul] at h1
      have hsq_le : (stepSize C_φ φ i) ^ 2 ≤ C_φ ^ 2 :=
        pow_le_pow_left₀ (stepSize_nonneg hC_φ.le i)
          ((stepSize_antitone hC_φ.le hφ0.le (Nat.zero_le i)).trans_eq (by simp [stepSize_def])) 2
      nlinarith [(hMx_bd i).trans (mul_le_mul_of_nonneg_left hsq_le hMx_pos.le)]
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hint_le
  obtain ⟨C_avg, hC_avg_pos, hC_avg⟩ := avg_sqrt_stepSize_le hC_φ hφ1 hφ2
  set K_mart : ℝ := 72 * (d : ℝ) ^ 4 * (C_H1 * M_x * C_φ ^ 2 + C_H2) *
      ((2 : ℝ) ^ (2 * φ) / C_φ ^ 2)
  set K_lip : ℝ := 8 * Υ_L ^ 4 * M_x * C_avg ^ 4
  set M_B : ℝ := max (‖B₀ - H xStar‖ ^ 4 / C_φ ^ 2) (K_mart + K_lip) + 1
  have hMB_pos : 0 < M_B := by
    have hnn : 0 ≤ ‖B₀ - H xStar‖ ^ 4 / C_φ ^ 2 := by positivity
    dsimp only [M_B]; linarith [le_max_left (‖B₀ - H xStar‖ ^ 4 / C_φ ^ 2) (K_mart + K_lip)]
  refine ⟨M_B, hMB_pos, fun t ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp_rw [hB_def 0, hessianAvg_zero, integral_const, probReal_univ, one_smul,
      show stepSize C_φ φ 0 = C_φ by simp [stepSize_def]]
    have hle : ‖B₀ - H xStar‖ ^ 4 / C_φ ^ 2 ≤ M_B := by
      dsimp only [M_B]; linarith [le_max_left (‖B₀ - H xStar‖ ^ 4 / C_φ ^ 2) (K_mart + K_lip)]
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg C_φ)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hC_φ).ne'] at hmul
  · have ht_real_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hB_meas : Measurable[ℱ t] (B t) := by
      rw [show B t = fun ω ↦ hessianAvg B₀ (fun i ↦ H_est i ω) t from funext (hB_def t)]
      rcases Nat.exists_eq_succ_of_ne_zero ht_pos.ne' with ⟨k, rfl⟩
      exact @Measurable.comp Ω _ _ (ℱ (k + 1)) _ _
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) • M) _
        ((continuous_const (y := ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))).smul continuous_id).measurable
        (by simp_rw [← Finset.sum_apply]
            exact Finset.sum_induction _ (Measurable[ℱ (k + 1)]) (fun _ _ ha hb ↦ ha.add hb)
              measurable_const fun i hi ↦
                (hHess.2.2.2 i).2.1.measurable.mono (ℱ.mono (Finset.mem_range.mp hi)) le_rfl)
    have hB_int :=
      integrable_hessianAvg_sub_pow_four (P := P) (xStar := xStar) hf hB_def hB₀ hH_est hB_meas
    have ⟨hrio_int, hrio_bd⟩ := integral_norm_sum_pow_four_le_of_condExp_zero (t := t)
      (fun i _ ↦ hD_sm i) (fun i _ ↦ hD_int i) (fun i _ ↦ hD4_int i) (fun i _ ↦ hD_ce0 i)
    have ⟨hmink_int, hmink_bd⟩ := minkowski_sum_pow_four_le (P := P) (t := t)
      (u := fun i ω ↦ ‖x i ω - xStar‖) (fun _ _ _ ↦ norm_nonneg _)
      (fun i _ ↦ ((hx_meas i).mono (ℱ.le i) le_rfl).aestronglyMeasurable.sub
        aestronglyMeasurable_const |>.norm)
      (fun i _ ↦ hx4_int i)
    have hpt : ∀ ω, ‖B t ω - H xStar‖ ^ 4 ≤
        (8 / (t : ℝ) ^ 4) * ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 +
          (8 * Υ_L ^ 4 / (t : ℝ) ^ 4) * (∑ i ∈ Finset.range t, ‖x i ω - xStar‖) ^ 4 := fun ω ↦ by
      have hdecomp := norm_hessianAvg_sub_le B₀ (fun i ↦ H_est i ω) H (fun i ↦ x i ω) xStar
        (fun y ↦ hf.2.2.2.2.2 y xStar) ht_pos
      rw [← hB_def t ω, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))]
        at hdecomp
      exact ((pow_le_pow_left₀ (norm_nonneg _) hdecomp 4).trans (add_pow_four_le _ _)).trans_eq <|
        by rw [mul_pow, mul_pow, div_pow, div_pow, one_pow]; ring
    have hterm1 : (8 / (t : ℝ) ^ 4) * ∫ ω, ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 ∂P ≤
        K_mart * (stepSize C_φ φ t) ^ 2 := by
      have hsq_le : (∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2)) ^ 2 ≤
          (t : ℝ) ^ 2 * (C_H1 * M_x * C_φ ^ 2 + C_H2) := by
        have hsum_le : ∑ i ∈ Finset.range t, (∫ ω, ‖D i ω‖ ^ 4 ∂P) ^ ((1 : ℝ) / 2) ≤
            (t : ℝ) * Real.sqrt (C_H1 * M_x * C_φ ^ 2 + C_H2) :=
          (Finset.sum_le_sum fun i _ ↦ hD4_bd i).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        have h := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) _) hsum_le 2
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
      have hrio' : (8 / (t : ℝ) ^ 4) * ∫ ω, ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 ∂P ≤
          72 * (d : ℝ) ^ 4 * (C_H1 * M_x * C_φ ^ 2 + C_H2) * (1 / (t : ℝ) ^ 2) :=
        (mul_le_mul_of_nonneg_left
          (hrio_bd.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity)))
          (by positivity)).trans_eq (by field_simp [ht_real_pos.ne']; ring)
      exact hrio'.trans <| by
        simpa only [K_mart, mul_assoc] using mul_le_mul_of_nonneg_left
          (inv_sq_le_mul_stepSize_sq hC_φ hφ0 hφ2 ht_pos)
          (by positivity : 0 ≤ 72 * (d : ℝ) ^ 4 * (C_H1 * M_x * C_φ ^ 2 + C_H2))
    have hterm2 : (8 * Υ_L ^ 4 / (t : ℝ) ^ 4) *
          ∫ ω, (∑ i ∈ Finset.range t, ‖x i ω - xStar‖) ^ 4 ∂P ≤
        K_lip * (stepSize C_φ φ t) ^ 2 := by
      have hsum_le : (1 / (t : ℝ)) *
            ∑ i ∈ Finset.range t, (∫ ω, ‖x i ω - xStar‖ ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤
          M_x ^ ((1 : ℝ) / 4) * (C_avg * Real.sqrt (stepSize C_φ φ t)) := by
        have hterm_i : ∀ i ∈ Finset.range t,
            (∫ ω, ‖x i ω - xStar‖ ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤
              M_x ^ ((1 : ℝ) / 4) * Real.sqrt (stepSize C_φ φ i) := fun i _ ↦
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) (hMx_bd i)
            (by positivity)).trans_eq <| by
            rw [Real.mul_rpow hMx_pos.le (sq_nonneg _), ← Real.rpow_natCast (stepSize C_φ φ i) 2,
              ← Real.rpow_mul (stepSize_nonneg hC_φ.le i),
              show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        calc (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, (∫ ω, ‖x i ω - xStar‖ ^ 4 ∂P) ^ ((1 : ℝ) / 4)
            ≤ M_x ^ ((1 : ℝ) / 4) *
                ((1 / (t : ℝ)) * ∑ i ∈ Finset.range t, Real.sqrt (stepSize C_φ φ i)) :=
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_i) (by positivity)).trans_eq
                (by rw [← Finset.mul_sum]; ring)
          _ ≤ M_x ^ ((1 : ℝ) / 4) * (C_avg * Real.sqrt (stepSize C_φ φ t)) :=
              mul_le_mul_of_nonneg_left (hC_avg t ht_pos) (Real.rpow_nonneg hMx_pos.le _)
      have hpow4 : (1 / (t : ℝ) ^ 4) *
            (∑ i ∈ Finset.range t, (∫ ω, ‖x i ω - xStar‖ ^ 4 ∂P) ^ ((1 : ℝ) / 4)) ^ 4 ≤
          M_x * C_avg ^ 4 * (stepSize C_φ φ t) ^ 2 := by
        have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) _)) hsum_le 4
        have hMx4 : (M_x ^ ((1 : ℝ) / 4)) ^ 4 = M_x := by
          rw [← Real.rpow_natCast (M_x ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hMx_pos.le,
            show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have hsq4 : (Real.sqrt (stepSize C_φ φ t)) ^ 4 = (stepSize C_φ φ t) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (stepSize_nonneg hC_φ.le t)]
        rw [mul_pow, div_pow, one_pow, mul_pow, mul_pow, hMx4, hsq4] at h; linarith
      calc (8 * Υ_L ^ 4 / (t : ℝ) ^ 4) * ∫ ω, (∑ i ∈ Finset.range t, ‖x i ω - xStar‖) ^ 4 ∂P
          ≤ (8 * Υ_L ^ 4) * ((1 / (t : ℝ) ^ 4) *
              (∑ i ∈ Finset.range t, (∫ ω, ‖x i ω - xStar‖ ^ 4 ∂P) ^ ((1 : ℝ) / 4)) ^ 4) :=
            (mul_le_mul_of_nonneg_left hmink_bd (by positivity)).trans_eq (by ring)
        _ ≤ K_lip * (stepSize C_φ φ t) ^ 2 :=
            (mul_le_mul_of_nonneg_left hpow4 (by positivity)).trans_eq (by dsimp [K_lip]; ring)
    have hsplit : ∫ ω, ‖B t ω - H xStar‖ ^ 4 ∂P ≤
        (K_mart + K_lip) * (stepSize C_φ φ t) ^ 2 :=
      calc ∫ ω, ‖B t ω - H xStar‖ ^ 4 ∂P
          ≤ (8 / (t : ℝ) ^ 4) * ∫ ω, ‖∑ i ∈ Finset.range t, D i ω‖ ^ 4 ∂P +
              (8 * Υ_L ^ 4 / (t : ℝ) ^ 4) *
                ∫ ω, (∑ i ∈ Finset.range t, ‖x i ω - xStar‖) ^ 4 ∂P :=
            (integral_mono hB_int ((hrio_int.const_mul _).add (hmink_int.const_mul _)) hpt).trans_eq
              (by
                simp only [Pi.add_apply]
                rw [integral_add (hrio_int.const_mul _) (hmink_int.const_mul _),
                  integral_const_mul, integral_const_mul])
        _ ≤ (K_mart + K_lip) * (stepSize C_φ φ t) ^ 2 := by linarith
    exact hsplit.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [M_B]; linarith [le_max_right (‖B₀ - H xStar‖ ^ 4 / C_φ ^ 2) (K_mart + K_lip)])
      (sq_nonneg _))

/-- **Lemma 4.5, Part 2 (`\eqref{appen:A3:equ15}`, `appendix.tex:1473–1504`)**:
$\mathbb{E}[\|B_t - B^\star\|^4] = O(\varphi_t^2)$. -/
theorem fourth_moment_hessianAvg_rate [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hC_φ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ M_B > 0, ∀ t, ∫ ω, ‖B t ω - H xStar‖ ^ 4 ∂P ≤ M_B * (stepSize C_φ φ t) ^ 2 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hH_meas : ∀ i, Measurable[ℱ (i + 1)] (H_est i) := fun i ↦ (hHess.2.2.2 i).2.1.measurable
  obtain ⟨_, M_x, hMx_pos, hMx_bd⟩ := fourth_moment_iterate_rate hf hxStar hGrad hSketch htraj
    hB₀ hH_est hH_meas hC_φ (by linarith) hφ2 hx0 hτ hτ_cond
  exact fourth_moment_hessianAvg_rate_of_iterate_rate hf hHess htraj.2.1 hB₀ hH_est
    (fun t ↦ htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t)
    (fun t ↦ (integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est
      hH_meas hx0 t).1)
    hC_φ hφ1 hφ2.le hMx_pos hMx_bd

end FourthMomentHessianRate

/-! ### 4. Combined Lemma 4.5 (`\label{sec4:lem1}`) and $L^2$ Rate Corollaries -/

section LemmaFourthMomentRates

variable {d s : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {τ : ℕ} {P : Measure[m0] Ω}
  {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S q_S C_φ φ : ℝ}

/-- **Lemma 4.5 (`\label{sec4:lem1}`, `main.tex:517–523`)**:
under Assumptions 3.1–3.4 with $q_g = q_H = 4$ (and any $q_S \ge 0$, in particular $q_S = 2$),
$\tau (1 - \sqrt{\mu_t/\nu_t})^{\tau - 2} \le \gamma_H / (4 \Upsilon_H)$ for all $t \ge 0$,
$C_\varphi > 0$, and $\varphi \in (1/2, 1)$,
`max (∫ ω, ‖x t ω - xStar‖ ^ 4 ∂P) (∫ ω, ‖B t ω - H xStar‖ ^ 4 ∂P) ≤ M * (stepSize C_φ φ t) ^ 2`. -/
theorem lemma_fourth_moment_rates [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hC_φ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ M > 0, ∀ t,
      max (∫ ω, ‖x t ω - xStar‖ ^ 4 ∂P) (∫ ω, ‖B t ω - H xStar‖ ^ 4 ∂P) ≤
        M * (stepSize C_φ φ t) ^ 2 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hH_meas : ∀ i, Measurable[ℱ (i + 1)] (H_est i) := fun i ↦ (hHess.2.2.2 i).2.1.measurable
  obtain ⟨_, M_x, hMx_pos, hMx_bd⟩ := fourth_moment_iterate_rate hf hxStar hGrad hSketch htraj
    hB₀ hH_est hH_meas hC_φ (by linarith) hφ2 hx0 hτ hτ_cond
  obtain ⟨M_B, _, hMB_bd⟩ := fourth_moment_hessianAvg_rate_of_iterate_rate hf hHess
    htraj.2.1 hB₀ hH_est
    (fun t ↦ htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t)
    (fun t ↦ (integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est
      hH_meas hx0 t).1)
    hC_φ hφ1 hφ2.le hMx_pos hMx_bd
  refine ⟨max M_x M_B, lt_of_lt_of_le hMx_pos (le_max_left _ _), fun t ↦ max_le ?_ ?_⟩
  · exact (hMx_bd t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (hMB_bd t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- **$L^2$ iterate convergence rate corollary of Lemma 4.5**:
`∃ M > 0, ∀ t, ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P ≤ M * stepSize C_φ φ t`. -/
theorem second_moment_iterate_rate [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hC_φ : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ M > 0, ∀ t, ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P ≤ M * stepSize C_φ φ t := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  obtain ⟨_, M_x, hMx_pos, hMx_bd⟩ := fourth_moment_iterate_rate hf hxStar hGrad hSketch htraj
    hB₀ hH_est hH_meas hC_φ hφ0 hφ1 hx0 hτ hτ_cond
  refine ⟨Real.sqrt M_x, Real.sqrt_pos.mpr hMx_pos, fun t ↦ ?_⟩
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t
  exact (integral_norm_sq_le_sqrt_fourth
    ((hx_meas.mono (ℱ.le t) le_rfl).aestronglyMeasurable.sub aestronglyMeasurable_const)
    (integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀ hH_est hH_meas
      hx0 t).1
    hMx_pos.le (stepSize_nonneg hC_φ.le t) (hMx_bd t)).2

/-- **$L^2$ Hessian-average convergence rate corollary of Lemma 4.5**:
`∃ M > 0, ∀ t, ∫ ω, ‖B t ω - H xStar‖ ^ 2 ∂P ≤ M * stepSize C_φ φ t`. -/
theorem second_moment_hessianAvg_rate [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hC_φ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P)
    (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P,
      (τ : ℝ) * (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ M > 0, ∀ t, ∫ ω, ‖B t ω - H xStar‖ ^ 2 ∂P ≤ M * stepSize C_φ φ t := by
  have hH_meas : ∀ i, Measurable[ℱ (i + 1)] (H_est i) := fun i ↦ (hHess.2.2.2 i).2.1.measurable
  obtain ⟨M_B, hMB_pos, hMB_bd⟩ := fourth_moment_hessianAvg_rate hf hxStar hGrad hHess hSketch
    htraj hB₀ hH_est hC_φ hφ1 hφ2 hx0 hτ hτ_cond
  refine ⟨Real.sqrt M_B, Real.sqrt_pos.mpr hMB_pos, fun t ↦ ?_⟩
  have hB_meas : Measurable[ℱ t] (B t) := htraj.measurable_hessianAvg hH_meas t
  exact (integral_norm_sq_le_sqrt_fourth
    ((hB_meas.mono (ℱ.le t) le_rfl).aestronglyMeasurable.sub aestronglyMeasurable_const)
    (integrable_hessianAvg_sub_pow_four hf htraj.2.1 hB₀ hH_est hB_meas)
    hMB_pos.le (stepSize_nonneg hC_φ.le t) (hMB_bd t)).2

end LemmaFourthMomentRates

end Papers.arxiv_2604_23436
