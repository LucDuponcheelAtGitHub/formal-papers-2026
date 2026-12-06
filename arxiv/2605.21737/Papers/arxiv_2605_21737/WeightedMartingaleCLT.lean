module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737, https://arxiv.org/abs/2605.21737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21737.Defs
public import Papers.arxiv_2605_21737.PrimeShells
public import Papers.arxiv_2605_21737.Theorem1

import PaperLib.Analysis.CompactAbelianProjection.Weissler
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Probability.Independence.CondExp

/-!
# Soundararajan–Xu Weighted Martingale Central Limit Theorem for Steinhaus Sums

This module formalizes the weighted McLeish martingale central limit theorem of Soundararajan and
Xu (`[SoundXu]`) as used in Section 3.1 of Max Wenqiang Xu's paper *Escaping Chaos in Random
Multiplicative Functions* (`arXiv:2605.21737`):

Given deterministic real weights $w_N : \mathbb{N} \to \mathbb{R}$ with total variance
$V_N = \sum_{n=1}^N w_N(n)^2 > 0$ eventually, decompose $\sum_{n=2}^N w_N(n) f(n)$ into prime
shells $S(N, j) = \{2 \le n \le N : P^+(n) = p_j\}$ ordered by the largest prime factor $P^+(n)$.
Under the four Soundararajan–Xu conditions:
1. $w_N(1)^2 = o(V_N)$,
2. $\mathrm{shellSqDiagSum}(N, w_N) = o(V_N^2)$,
3. $\mathrm{crossCorrelationSum}(N, w_N) = o(V_N^2)$,
4. $\mathrm{sameShellLindSum}(N, w_N) = o(V_N^2)$,

the normalized sum $V_N^{-1/2} \sum_{n=1}^N w_N(n) f(n)$ converges in distribution to the
standard complex Gaussian law $\mathcal{CN}(0, 1)$ for every Steinhaus random multiplicative
function `f`.

## Main declarations

- `Papers.arxiv_2605_21737.tendstoInDistribution_steinhausChar_of_weighted_conditions`
- `Papers.arxiv_2605_21737.tendstoInDistribution_of_weighted_conditions`

## Source correspondence

Corresponds to Section 2 (Proof of Theorem 2: weighted McLeish martingale central limit theorem
reduction to conditions `\label{eqn: cross}` and `\label{eqn: Lind}`, `main.tex:250-261`) of
`arXiv:2605.21737`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set SteinhausMultiplicative
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_21737

private lemma integral_condExp_sub_sq_le {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {Y : Ω₀ → ℝ}
    (hY : MemLp Y 2 μ) :
    ∫ ω, (Y ω - μ[Y | m] ω) ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  let mY : Ω₀ → ℝ := μ[Y | m]
  have hmY2 : MemLp mY 2 μ := hY.condExp one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hmY_sq : Integrable (fun ω ↦ mY ω ^ 2) μ := hmY2.integrable_sq
  have hprod : Integrable (fun ω ↦ mY ω * Y ω) μ := hmY2.integrable_mul hY
  have hpull : μ[fun ω ↦ mY ω * Y ω | m] =ᵐ[μ] fun ω ↦ mY ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      (hY.integrable one_le_two)).trans (.of_forall fun ω ↦ by simp [mY, sq])
  have hint_prod : ∫ ω, mY ω * Y ω ∂μ = ∫ ω, mY ω ^ 2 ∂μ := by
    rw [← integral_condExp hm, integral_congr_ae hpull]
  have hsub_eq : ∫ ω, (Y ω - mY ω) ^ 2 ∂μ =
      ∫ ω, ((Y ω ^ 2 - 2 * (mY ω * Y ω)) + mY ω ^ 2) ∂μ := by
    congr 1; ext ω; ring
  rw [hsub_eq, integral_add (f := fun ω ↦ Y ω ^ 2 - 2 * (mY ω * Y ω)) (g := fun ω ↦ mY ω ^ 2)
    (hY2.sub (hprod.const_mul 2)) hmY_sq,
    integral_sub (f := fun ω ↦ Y ω ^ 2) (g := fun ω ↦ 2 * (mY ω * Y ω))
      hY2 (hprod.const_mul 2),
    integral_const_mul, hint_prod]
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (mY ω)]

private lemma condExp_finset_sum_ae {Ω₀ ι : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} {s : Finset ι} {f : ι → Ω₀ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | @insert i s hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs_int : Integrable (∑ j ∈ s, f j) μ :=
      (integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).congr
        (.of_forall fun ω ↦ by simp)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    filter_upwards [condExp_add hi_int hs_int m,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] with ω hadd hsum
    dsimp only [Pi.add_apply] at hadd hsum ⊢
    rw [hadd, hsum]

private lemma memLp_finset_sum_aux {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h_eq : (fun ω ↦ ∑ j ∈ insert i s, f j ω) =
        fun ω ↦ f i ω + ∑ j ∈ s, f j ω := by
      ext ω; rw [Finset.sum_insert hi]
    rw [h_eq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_re_mul_coe_zpow_haarProb (c : ℂ) {a : ℕ} (ha : 1 ≤ a) :
    ∫ y : Circle, (c * (y : ℂ) ^ a).re ∂TauCeti.haarProb Circle = 0 := by
  have h_int : Integrable (fun y : Circle ↦ c * (y : ℂ) ^ a) (TauCeti.haarProb Circle) :=
    Integrable.of_bound
      ((Circle.measurable_coe.pow_const a).const_mul c).aestronglyMeasurable
      ‖c‖ (Eventually.of_forall fun y ↦ by simp [norm_pow])
  have hcomm := Complex.reCLM.integral_comp_comm h_int
  change (∫ y : Circle, Complex.reCLM (c * (y : ℂ) ^ a) ∂TauCeti.haarProb Circle) = 0
  rw [hcomm, integral_const_mul]
  have hzpow : ∫ y : Circle, (y : ℂ) ^ a ∂TauCeti.haarProb Circle = 0 := by
    simp_rw [← zpow_natCast]
    rw [Circle.integral_zpow_haarProb (a : ℤ), ite_eq_right]
    intro ha0; omega
  rw [hzpow, mul_zero, Complex.reCLM_apply, Complex.zero_re]

private lemma integral_im_mul_coe_zpow_haarProb (c : ℂ) {a : ℕ} (ha : 1 ≤ a) :
    ∫ y : Circle, (c * (y : ℂ) ^ a).im ∂TauCeti.haarProb Circle = 0 := by
  have h_int : Integrable (fun y : Circle ↦ c * (y : ℂ) ^ a) (TauCeti.haarProb Circle) :=
    Integrable.of_bound
      ((Circle.measurable_coe.pow_const a).const_mul c).aestronglyMeasurable
      ‖c‖ (Eventually.of_forall fun y ↦ by simp [norm_pow])
  have hcomm := Complex.imCLM.integral_comp_comm h_int
  change (∫ y : Circle, Complex.imCLM (c * (y : ℂ) ^ a) ∂TauCeti.haarProb Circle) = 0
  rw [hcomm, integral_const_mul]
  have hzpow : ∫ y : Circle, (y : ℂ) ^ a ∂TauCeti.haarProb Circle = 0 := by
    simp_rw [← zpow_natCast]
    rw [Circle.integral_zpow_haarProb (a : ℤ), ite_eq_right]
    intro ha0; omega
  rw [hzpow, mul_zero, Complex.imCLM_apply, Complex.zero_im]

private lemma inner_complexToFin2Equiv_sq_eq (Z : ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪complexToFin2Equiv Z, u⟫ ^ 2 =
      (1 / 2 : ℝ) * (‖u‖ ^ 2 * ‖Z‖ ^ 2 +
        (star (complexToFin2Equiv.symm u) ^ 2 * Z ^ 2).re) := by
  rw [inner_complexToFin2Equiv, EuclideanSpace.norm_sq_eq]
  have hZ : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hZ]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [complexToFin2Equiv_symm_apply, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- **Soundararajan–Xu weighted martingale CLT (canonical polytorus model)**: let
$w : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ be deterministic weights with
$V_N = \sum_{n=1}^N w_N(n)^2 > 0$ eventually. Under shell-diagonal smallness, cross-shell
correlation cancellation (`crossCorrelationSum`), same-shell fourth-moment cancellation
(`sameShellLindSum`), and leading weight negligibility $w_N(1)^2 / V_N \to 0$,
$$V_N^{-1/2} \sum_{n=1}^N w_N(n) \chi_n \xrightarrow{d} \mathcal{CN}(0, 1).$$ -/
theorem tendstoInDistribution_steinhausChar_of_weighted_conditions
    (w : ℕ → ℕ → ℝ)
    (hV_pos : ∀ᶠ N in atTop, 0 < ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2)
    (h_w1 : Tendsto (fun N ↦ (w N 1) ^ 2 / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2))
      atTop (𝓝 0))
    (h_diag : Tendsto
      (fun N ↦ shellSqDiagSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0))
    (h_cross : Tendsto
      (fun N ↦ crossCorrelationSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0))
    (h_lind : Tendsto
      (fun N ↦ sameShellLindSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun N (z : ℕ → Circle) ↦
        ((∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2).sqrt)⁻¹ •
          ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ))
      atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure := by
  let μ := TauCeti.haarProb (ℕ → Circle)
  let V : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2
  have hS_aem : ∀ N, AEMeasurable
      (fun z : ℕ → Circle ↦
        ((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ)) μ :=
    fun N ↦ (by fun_prop : Continuous fun z : ℕ → Circle ↦
      ((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N,
        (w N n : ℂ) * (steinhausChar n z : ℂ)).measurable.aemeasurable
  have hcw : TendstoInDistribution
      (fun N (z : ℕ → Circle) ↦ complexToFin2Equiv
        (((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ)))
      atTop (complexToFin2Equiv : ℂ → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ μ) stdComplexGaussianMeasure →
      TendstoInDistribution
        (fun N (z : ℕ → Circle) ↦
          ((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ))
        atTop (id : ℂ → ℂ) (fun _ ↦ μ) stdComplexGaussianMeasure := fun h ↦
    (h.continuous_comp (g := complexToFin2Equiv.symm)
      complexToFin2Equiv.symm.continuous).congr
      (fun _ ↦ .of_forall fun _ ↦ by simp) (.of_forall fun _ ↦ by simp)
  refine hcw ?_
  refine (MeasureTheory.tendstoInDistribution_iff_forall_inner
    (E := EuclideanSpace ℝ (Fin 2))
    (X := fun N (z : ℕ → Circle) ↦ complexToFin2Equiv
      (((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ)))
    (Z := complexToFin2Equiv)
    (fun N ↦ complexToFin2Equiv.continuous.measurable.aemeasurable.comp_aemeasurable (hS_aem N))
    complexToFin2Equiv.continuous.measurable.aemeasurable).mpr fun u ↦ ?_
  let v_u : ℝ≥0 := ⟨‖u‖ ^ 2 / 2, by positivity⟩
  have h_law_u : HasLaw (fun z : ℂ ↦ ⟪complexToFin2Equiv z, u⟫)
      (gaussianReal 0 v_u) stdComplexGaussianMeasure :=
    ⟨by fun_prop, map_inner_toEuclidean2_stdComplexGaussianMeasure u⟩
  let r : ℕ → ℕ := fun N ↦ Nat.primeCounting N
  let B : ℕ → ℕ → (ℕ → Circle) → ℂ := fun N j z ↦
    ((V N).sqrt)⁻¹ • ∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)
  let ξ : ℕ → ℕ → (ℕ → Circle) → ℝ := fun N j z ↦ ⟪complexToFin2Equiv (B N j z), u⟫
  have hB_cont : ∀ N j, Continuous (B N j) := fun N j ↦ by
    dsimp only [B]
    exact Continuous.const_smul (continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (continuous_subtype_val.comp (map_continuous (steinhausChar n))))
      ((V N).sqrt)⁻¹
  have hξ_cont : ∀ N j, Continuous (ξ N j) := fun N j ↦ by
    dsimp only [ξ]; exact (complexToFin2Equiv.continuous.comp (hB_cont N j)).inner continuous_const
  have hξ_mem2 : ∀ N j, MemLp (ξ N j) 2 μ := fun N j ↦
    (memLp_two_iff_integrable_sq (hξ_cont N j).measurable.aestronglyMeasurable).mpr
      (((hξ_cont N j).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hξ_sm_sigma : ∀ N j, StronglyMeasurable[primeCoordSigma (j + 1)] (ξ N j) := fun N j ↦ by
    have hB_sm : StronglyMeasurable[primeCoordSigma (j + 1)] (B N j) := by
      dsimp only [B]
      refine (Finset.stronglyMeasurable_fun_sum _ fun n hn ↦
        (stronglyMeasurable_steinhausChar_of_mem_primeShell hn).const_mul (w N n : ℂ)).const_smul
        ((V N).sqrt)⁻¹
    have hcont : Continuous fun z : ℂ ↦ ⟪complexToFin2Equiv z, u⟫ :=
      (complexToFin2Equiv.continuous).inner continuous_const
    exact hcont.comp_stronglyMeasurable hB_sm
  have hξ_sm : ∀ N j, StronglyMeasurable[primeCoordFiltration (j + 1)] (ξ N j) := fun N j ↦ by
    rw [primeCoordFiltration_apply]; exact hξ_sm_sigma N j
  have hξ_cond : ∀ N j, μ[ξ N j | primeCoordFiltration j] =ᵐ[μ] 0 := fun N j ↦ by
    rw [primeCoordFiltration_apply]
    let term : ℕ → (ℕ → Circle) → ℝ := fun n z ↦
      ((V N).sqrt⁻¹ * w N n) * ⟪complexToFin2Equiv (steinhausChar n z : ℂ), u⟫
    have hsum_eq : ξ N j = ∑ n ∈ primeShell N j, term n := by
      ext z
      dsimp only [ξ, B, term]
      rw [Finset.sum_apply, map_smul, inner_smul_left, RCLike.conj_to_real, map_sum, sum_inner,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsm : (w N n : ℂ) * (steinhausChar n z : ℂ) = w N n • (steinhausChar n z : ℂ) := by
        rw [Complex.real_smul]
      rw [hsm, map_smul, inner_smul_left, RCLike.conj_to_real]
      ring
    have hterm_int : ∀ n ∈ primeShell N j, Integrable (term n) μ := fun n _ ↦
      Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul ((complexToFin2Equiv.continuous.comp
          (continuous_subtype_val.comp (map_continuous (steinhausChar n)))).inner continuous_const))
        (HasCompactSupport.of_compactSpace _)
    have hterm_zero : ∀ n ∈ primeShell N j, μ[term n | primeCoordSigma j] =ᵐ[μ] 0 := by
      intro n hn
      obtain ⟨rest, a, ha_pos, hrest_sm, hfact⟩ := steinhausChar_factor_primeShell hn
      let g : ℂ × Circle → ℝ := fun p ↦
        ((V N).sqrt⁻¹ * w N n) * (u 0 * (p.1 * (p.2 : ℂ) ^ a).re + u 1 * (p.1 * (p.2 : ℂ) ^ a).im)
      have hg_cont : Continuous g := by fun_prop
      have hterm_g : term n = fun z ↦ g (rest z, z j) := by
        ext z
        dsimp only [term, g]
        rw [hfact z, inner_complexToFin2Equiv]
      rw [hterm_g]
      have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        (primeCoordSigma_le j) hrest_sm.measurable (measurable_pi_apply j)
        (indep_eval_primeCoordSigma j) hg_cont.stronglyMeasurable
        (by rw [← hterm_g]; exact hterm_int n hn)
      refine hce.trans (.of_forall fun z ↦ ?_)
      rw [(hasLaw_eval_haarProb j).map_eq]
      dsimp only [g, Pi.zero_apply]
      have h_int_re : Integrable (fun y : Circle ↦ (rest z * (y : ℂ) ^ a).re)
          (TauCeti.haarProb Circle) :=
        Integrable.of_bound
          (Complex.continuous_re.measurable.comp
            ((Circle.measurable_coe.pow_const a).const_mul (rest z))).aestronglyMeasurable
          ‖rest z‖ (Eventually.of_forall fun y ↦
            (Complex.abs_re_le_norm _).trans (by simp [norm_pow]))
      have h_int_im : Integrable (fun y : Circle ↦ (rest z * (y : ℂ) ^ a).im)
          (TauCeti.haarProb Circle) :=
        Integrable.of_bound
          (Complex.continuous_im.measurable.comp
            ((Circle.measurable_coe.pow_const a).const_mul (rest z))).aestronglyMeasurable
          ‖rest z‖ (Eventually.of_forall fun y ↦
            (Complex.abs_im_le_norm _).trans (by simp [norm_pow]))
      rw [integral_const_mul, integral_add (h_int_re.const_mul (u 0)) (h_int_im.const_mul (u 1)),
        integral_const_mul, integral_const_mul, integral_re_mul_coe_zpow_haarProb _ ha_pos,
        integral_im_mul_coe_zpow_haarProb _ ha_pos]
      ring
    rw [hsum_eq]
    refine (condExp_finset_sum_ae hterm_int).trans ?_
    have hall : ∀ n : primeShell N j, μ[term n.1 | primeCoordSigma j] =ᵐ[μ] 0 :=
      fun n ↦ hterm_zero n.1 n.2
    filter_upwards [eventually_all.mpr hall] with z hz
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun n hn ↦ hz ⟨n, hn⟩
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) :=
    isMartingaleDiffArray_iff.mpr fun N j _ ↦
      ⟨hξ_sm N j, hξ_mem2 N j, (hξ_mem2 N j).integrable one_le_two, hξ_cond N j⟩
  have hB4_tendsto : Tendsto
      (fun N ↦ ∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, ‖B N j z‖ ^ 4 ∂μ) atTop (𝓝 0) := by
    have h_eq : ∀ᶠ N in atTop,
        (∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, ‖B N j z‖ ^ 4 ∂μ) =
          shellSqDiagSum N (w N) / V N ^ 2 + sameShellLindSum N (w N) / V N ^ 2 := by
      filter_upwards [hV_pos] with N hVN
      have h_scale : ∀ j : ℕ, (∫ z : ℕ → Circle, ‖B N j z‖ ^ 4 ∂μ) =
          ((V N).sqrt⁻¹) ^ 4 * ∫ z : ℕ → Circle,
            ‖∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 ∂μ :=
        fun j ↦ by
          have hpt : ∀ z : ℕ → Circle, ‖B N j z‖ ^ 4 =
              ((V N).sqrt⁻¹) ^ 4 *
                ‖∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 := fun z ↦ by
            dsimp only [B]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall hpt)
      simp_rw [h_scale]
      rw [← Finset.mul_sum, sum_integral_norm_pow_four_primeShell]
      have hpow4 : ((V N).sqrt⁻¹) ^ 4 = (V N ^ 2)⁻¹ := by
        rw [inv_pow, show ((V N).sqrt) ^ 4 = (((V N).sqrt) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hVN.le]
      rw [hpow4, ← add_div, div_eq_inv_mul]
    exact ((h_diag.add h_lind).congr' (h_eq.mono fun _ h ↦ h.symm)).trans_eq (by simp)
  have hB2_tendsto : Tendsto
      (fun N ↦ ∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h_eq : ∀ᶠ N in atTop,
        (∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 ∂μ) =
          shellSqDiagSum N (w N) / V N ^ 2 + sameShellLindSum N (w N) / V N ^ 2 := by
      filter_upwards [hV_pos] with N hVN
      have hpt : ∀ z : ℕ → Circle,
          ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 =
            ((V N).sqrt⁻¹) ^ 4 *
              ‖∑ j ∈ Finset.range (r N),
                (∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)) ^ 2‖ ^ 2 := fun z ↦ by
        have hsum : ∑ j ∈ Finset.range (r N), B N j z ^ 2 =
            (((V N).sqrt⁻¹) ^ 2 : ℝ) •
              ∑ j ∈ Finset.range (r N),
                (∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)) ^ 2 := by
          dsimp only [B]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.real_smul, Complex.real_smul, mul_pow]
          push_cast; ring
        rw [hsum, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        ring
      have h_int_eq : (∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 ∂μ) =
          ((V N).sqrt⁻¹) ^ 4 * ∫ z : ℕ → Circle,
            ‖∑ j ∈ Finset.range (r N),
              (∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)) ^ 2‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall hpt)
      rw [h_int_eq, integral_norm_sq_sum_sq_primeShell]
      have hpow4 : ((V N).sqrt⁻¹) ^ 4 = (V N ^ 2)⁻¹ := by
        rw [inv_pow, show ((V N).sqrt) ^ 4 = (((V N).sqrt) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hVN.le]
      rw [hpow4, ← add_div, div_eq_inv_mul]
    exact ((h_diag.add h_lind).congr' (h_eq.mono fun _ h ↦ h.symm)).trans_eq (by simp)
  have hBnorm2_tendsto : Tendsto
      (fun N ↦ ∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h_bd : ∀ᶠ N in atTop,
        ∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ∂μ ≤
          2 * (crossCorrelationSum N (w N) / V N ^ 2) + 2 * (w N 1 ^ 2 / V N) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1, hV_pos] with N hN1 hVN
      have hV_split : V N = w N 1 ^ 2 + ∑ n ∈ Finset.Icc 2 N, w N n ^ 2 := by
        dsimp only [V]
        have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
      have h_int_cross :
          ∫ z : ℕ → Circle,
              ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
                (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) ^ 2 ∂μ =
            crossCorrelationSum N (w N) / V N ^ 2 := by
        have hpt : ∀ z : ℕ → Circle,
            ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
              (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) ^ 2 =
              (V N ^ 2)⁻¹ *
                ((∑ j ∈ Finset.range (r N),
                  ‖∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
                  ∑ n ∈ Finset.Icc 2 N, w N n ^ 2) ^ 2 := fun z ↦ by
          have hB_sq : ∀ j, ‖B N j z‖ ^ 2 =
              (V N)⁻¹ * ‖∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2 :=
            fun j ↦ by
              dsimp only [B]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                mul_pow, inv_pow, Real.sq_sqrt hVN.le]
          simp_rw [hB_sq]
          rw [← Finset.mul_sum, div_eq_inv_mul, ← mul_sub, mul_pow, inv_pow]
        have h_int_eq : (∫ z : ℕ → Circle,
            ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
              (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) ^ 2 ∂μ) =
            (V N ^ 2)⁻¹ * ∫ z : ℕ → Circle,
              ((∑ j ∈ Finset.range (r N),
                ‖∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
                ∑ n ∈ Finset.Icc 2 N, w N n ^ 2) ^ 2 ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall hpt)
        rw [h_int_eq, integral_sq_sum_norm_sq_primeShell_sub, div_eq_inv_mul]
      have hpt_le : ∀ z : ℕ → Circle,
          ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ≤
            2 * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
              (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) ^ 2 +
            2 * (w N 1 ^ 2 / V N) ^ 2 := fun z ↦ by
        have h1_eq : (1 : ℝ) = (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N + w N 1 ^ 2 / V N := by
          rw [← add_div, add_comm, ← hV_split, div_self hVN.ne']
        have hdiff :
            (∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1 =
              ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
                (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) - w N 1 ^ 2 / V N := by
          rw [h1_eq]; ring
        rw [hdiff]
        nlinarith [sq_nonneg
          (((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
            (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) + w N 1 ^ 2 / V N)]
      have hint_lhs : Integrable
          (fun z : ℕ → Circle ↦ ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2) μ :=
        (((continuous_finsetSum _ fun j _ ↦
          (hB_cont N j).norm.pow 2).sub continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_rhs1 : Integrable (fun z : ℕ → Circle ↦
          2 * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
            (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) ^ 2) μ :=
        ((((continuous_finsetSum _ fun j _ ↦ (hB_cont N j).norm.pow 2).sub
          continuous_const).pow 2).const_mul 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ∂μ
          ≤ ∫ z : ℕ → Circle,
              (2 * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) -
                (∑ n ∈ Finset.Icc 2 N, w N n ^ 2) / V N) ^ 2 + 2 * (w N 1 ^ 2 / V N) ^ 2) ∂μ :=
            integral_mono hint_lhs (hint_rhs1.add (integrable_const _)) hpt_le
        _ = 2 * (crossCorrelationSum N (w N) / V N ^ 2) + 2 * (w N 1 ^ 2 / V N) ^ 2 := by
            rw [integral_add hint_rhs1 (integrable_const _), integral_const_mul, integral_const,
              probReal_univ, one_smul, h_int_cross]
    have htend0 : Tendsto (fun N ↦ 2 * (crossCorrelationSum N (w N) / V N ^ 2) +
        2 * (w N 1 ^ 2 / V N) ^ 2) atTop (𝓝 0) := by
      simpa using (h_cross.const_mul 2).add ((h_w1.pow 2).const_mul 2)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      h_bd htend0
  have hξ_sq_tendsto : Tendsto
      (fun N ↦ ∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hpt : ∀ N z,
        ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2 ≤
          (‖u‖ ^ 4 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 +
          (‖u‖ ^ 4 / 2) * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 := fun N z ↦ by
      have hsum_id : (∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ) =
          (‖u‖ ^ 2 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) +
          (1 / 2 : ℝ) * (star (complexToFin2Equiv.symm u) ^ 2 *
            ∑ j ∈ Finset.range (r N), B N j z ^ 2).re := by
        have hterm : ∀ j, ξ N j z ^ 2 = (1 / 2 : ℝ) * (‖u‖ ^ 2 * ‖B N j z‖ ^ 2 +
            (star (complexToFin2Equiv.symm u) ^ 2 * B N j z ^ 2).re) := fun j ↦
          inner_complexToFin2Equiv_sq_eq (B N j z) u
        simp_rw [hterm]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
          ← Finset.mul_sum]
        have hv : (v_u : ℝ) = ‖u‖ ^ 2 / 2 := rfl
        rw [hv]
        ring
      have hre_bd : |(star (complexToFin2Equiv.symm u) ^ 2 *
          ∑ j ∈ Finset.range (r N), B N j z ^ 2).re| ≤
          ‖u‖ ^ 2 * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ := by
        have hu_norm : ‖complexToFin2Equiv.symm u‖ = ‖u‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (complexToFin2Equiv.symm u)),
            ← Real.sqrt_sq (norm_nonneg u)]
          congr 1
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, complexToFin2Equiv_symm_apply,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, Complex.add_im, Complex.mul_im]
          ring
        calc |(star (complexToFin2Equiv.symm u) ^ 2 *
              ∑ j ∈ Finset.range (r N), B N j z ^ 2).re|
            ≤ ‖star (complexToFin2Equiv.symm u) ^ 2 * ∑ j ∈ Finset.range (r N), B N j z ^ 2‖ :=
              Complex.abs_re_le_norm _
          _ = ‖u‖ ^ 2 * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ := by
              rw [norm_mul, norm_pow, norm_star, hu_norm]
      have hre_sq : (star (complexToFin2Equiv.symm u) ^ 2 *
          ∑ j ∈ Finset.range (r N), B N j z ^ 2).re ^ 2 ≤
          ‖u‖ ^ 4 * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 := by
        rw [← sq_abs]
        calc |(star (complexToFin2Equiv.symm u) ^ 2 *
              ∑ j ∈ Finset.range (r N), B N j z ^ 2).re| ^ 2
            ≤ (‖u‖ ^ 2 * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hre_bd 2
          _ = ‖u‖ ^ 4 * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 := by ring
      rw [hsum_id]
      set a := (‖u‖ ^ 2 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1)
      set b := (1 / 2 : ℝ) * (star (complexToFin2Equiv.symm u) ^ 2 *
        ∑ j ∈ Finset.range (r N), B N j z ^ 2).re
      have hab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      calc (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := hab
        _ = (‖u‖ ^ 4 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 +
              (1 / 2 : ℝ) * (star (complexToFin2Equiv.symm u) ^ 2 *
                ∑ j ∈ Finset.range (r N), B N j z ^ 2).re ^ 2 := by dsimp [a, b]; ring
        _ ≤ (‖u‖ ^ 4 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 +
              (‖u‖ ^ 4 / 2) * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 := by
            have h12 : (1 / 2 : ℝ) * (star (complexToFin2Equiv.symm u) ^ 2 *
                ∑ j ∈ Finset.range (r N), B N j z ^ 2).re ^ 2 ≤
                (‖u‖ ^ 4 / 2) * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 := by
              calc (1 / 2 : ℝ) * (star (complexToFin2Equiv.symm u) ^ 2 *
                    ∑ j ∈ Finset.range (r N), B N j z ^ 2).re ^ 2
                  ≤ (1 / 2 : ℝ) * (‖u‖ ^ 4 * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2) := by
                    gcongr
                _ = (‖u‖ ^ 4 / 2) * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 := by ring
            linarith
    have h_int_le : ∀ N : ℕ,
        ∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2 ∂μ ≤
          (‖u‖ ^ 4 / 2) *
            (∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ∂μ) +
          (‖u‖ ^ 4 / 2) *
            (∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 ∂μ) := fun N ↦ by
      have hint_l : Integrable
          (fun z : ℕ → Circle ↦ ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2) μ :=
        (((continuous_finsetSum _ fun j _ ↦ (hξ_cont N j).pow 2).sub
          continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_r1 : Integrable (fun z : ℕ → Circle ↦
          (‖u‖ ^ 4 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2) μ :=
        ((((continuous_finsetSum _ fun j _ ↦ (hB_cont N j).norm.pow 2).sub
          continuous_const).pow 2).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_r2 : Integrable (fun z : ℕ → Circle ↦
          (‖u‖ ^ 4 / 2) * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2) μ :=
        ((((continuous_finsetSum _ fun j _ ↦
          (hB_cont N j).pow 2).norm.pow 2).const_mul _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2 ∂μ
          ≤ ∫ z : ℕ → Circle,
              ((‖u‖ ^ 4 / 2) * ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 +
                (‖u‖ ^ 4 / 2) * ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2) ∂μ :=
            integral_mono hint_l (hint_r1.add hint_r2) (hpt N)
        _ = (‖u‖ ^ 4 / 2) *
              (∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ∂μ) +
            (‖u‖ ^ 4 / 2) *
              (∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 ∂μ) := by
            rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul]
    have htend0 : Tendsto (fun N ↦ (‖u‖ ^ 4 / 2) *
        (∫ z : ℕ → Circle, ((∑ j ∈ Finset.range (r N), ‖B N j z‖ ^ 2) - 1) ^ 2 ∂μ) +
        (‖u‖ ^ 4 / 2) *
        (∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range (r N), B N j z ^ 2‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa using (hBnorm2_tendsto.const_mul (‖u‖ ^ 4 / 2)).add
        (hB2_tendsto.const_mul (‖u‖ ^ 4 / 2))
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_int_le htend0
  have hξ4_tendsto : Tendsto
      (fun N ↦ ∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, ξ N j z ^ 4 ∂μ) atTop (𝓝 0) := by
    have hle : ∀ N : ℕ,
        (∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, ξ N j z ^ 4 ∂μ) ≤
          ‖u‖ ^ 4 * ∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, ‖B N j z‖ ^ 4 ∂μ := fun N ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono
        (((hξ_cont N j).pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((((hB_cont N j).norm.pow 4).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun z ↦ ?_
      have h_normB : ‖complexToFin2Equiv (B N j z)‖ = ‖B N j z‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (complexToFin2Equiv (B N j z))),
          ← Real.sqrt_sq (norm_nonneg (B N j z))]
        congr 1
        rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Fin.sum_univ_two, sq]
      have h_inner : |ξ N j z| ≤ ‖B N j z‖ * ‖u‖ := by
        dsimp only [ξ]
        rw [← Real.norm_eq_abs, ← h_normB]
        exact norm_inner_le_norm (complexToFin2Equiv (B N j z)) u
      calc ξ N j z ^ 4 = (ξ N j z ^ 2) ^ 2 := by ring
        _ = (|ξ N j z| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |ξ N j z| ^ 4 := by ring
        _ ≤ (‖B N j z‖ * ‖u‖) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h_inner 4
        _ = ‖u‖ ^ 4 * ‖B N j z‖ ^ 4 := by ring
    exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg
      (sq_nonneg _) 2 |>.trans_eq (by ring)) hle (by simpa using hB4_tendsto.const_mul (‖u‖ ^ 4))
  have hcond_diff_tendsto : Tendsto (fun N ↦
      ∫ z : ℕ → Circle,
        ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
          rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    let U : ℕ → ℕ → (ℕ → Circle) → ℝ := fun N j z ↦
      ξ N j z ^ 2 - (μ[fun z' ↦ ξ N j z' ^ 2 | primeCoordSigma j]) z
    have hU_mem2 : ∀ N j, MemLp (U N j) 2 μ := fun N j ↦
      have hsq : MemLp (fun z ↦ ξ N j z ^ 2) 2 μ :=
        (memLp_two_iff_integrable_sq ((hξ_cont N j).pow 2).measurable.aestronglyMeasurable).mpr
          ((((hξ_cont N j).pow 2).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      hsq.sub (hsq.condExp one_le_two)
    have hU_sm : ∀ N j, StronglyMeasurable[primeCoordSigma (j + 1)] (U N j) := fun N j ↦
      ((hξ_sm_sigma N j).pow 2).sub
        (stronglyMeasurable_condExp.mono (primeCoordSigma_mono (Nat.le_succ j)))
    have hU_orth : ∀ N j₁ j₂, j₁ < j₂ → ∫ z : ℕ → Circle, U N j₁ z * U N j₂ z ∂μ = 0 :=
      fun N j₁ j₂ hlt ↦ by
        have hU1_sm : StronglyMeasurable[primeCoordSigma j₂] (U N j₁) :=
          (hU_sm N j₁).mono (primeCoordSigma_mono hlt)
        have h_ce2 : μ[U N j₂ | primeCoordSigma j₂] =ᵐ[μ] 0 := by
          have hsq_int : Integrable (fun z ↦ ξ N j₂ z ^ 2) μ :=
            ((hξ_cont N j₂).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hce_idem :
              μ[μ[fun z ↦ ξ N j₂ z ^ 2 | primeCoordSigma j₂] | primeCoordSigma j₂] =ᵐ[μ]
                μ[fun z ↦ ξ N j₂ z ^ 2 | primeCoordSigma j₂] :=
            .of_forall fun z ↦ congrFun (condExp_of_stronglyMeasurable (primeCoordSigma_le j₂)
              (stronglyMeasurable_condExp (μ := μ)) (integrable_condExp (μ := μ))) z
          have hU_eq : U N j₂ = (fun z ↦ ξ N j₂ z ^ 2) -
              μ[fun z ↦ ξ N j₂ z ^ 2 | primeCoordSigma j₂] := rfl
          have hsub_ce := condExp_sub hsq_int
            (integrable_condExp (μ := μ) (m := primeCoordSigma j₂)
              (f := fun z ↦ ξ N j₂ z ^ 2)) (primeCoordSigma j₂)
          rw [hU_eq]
          filter_upwards [hsub_ce, hce_idem] with z hz1 hz2
          change μ[(fun z ↦ ξ N j₂ z ^ 2) - μ[fun z ↦ ξ N j₂ z ^ 2 | primeCoordSigma j₂] |
            primeCoordSigma j₂] z = 0
          rw [hz1]
          dsimp only [Pi.sub_apply]
          rw [hz2, sub_self]
        have hprod_int : Integrable (fun z ↦ U N j₁ z * U N j₂ z) μ :=
          (hU_mem2 N j₁).integrable_mul (hU_mem2 N j₂)
        have hpull := condExp_mul_of_stronglyMeasurable_left hU1_sm hprod_int
          ((hU_mem2 N j₂).integrable one_le_two)
        rw [← integral_condExp (primeCoordSigma_le j₂)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpull, h_ce2] with z h1 h2
        dsimp only [Pi.mul_apply, Pi.zero_apply] at h1 h2
        change μ[U N j₁ * U N j₂ | primeCoordSigma j₂] z = 0
        rw [h1, h2, mul_zero]
    have h_eq_sum : ∀ N : ℕ,
        (∫ z : ℕ → Circle,
          ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
            rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 ∂μ) =
          ∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, U N j z ^ 2 ∂μ := fun N ↦ by
      have hdiff : ∀ z : ℕ → Circle,
          ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
            rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 =
            ∑ j₁ ∈ Finset.range (r N), ∑ j₂ ∈ Finset.range (r N), U N j₁ z * U N j₂ z :=
        fun z ↦ by
          rw [rowPredictableQuadVar_def]
          simp_rw [primeCoordFiltration_apply]
          have hsub : (∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
              ∑ j ∈ Finset.range (r N), (μ[fun z' ↦ ξ N j z' ^ 2 | primeCoordSigma j]) z =
              ∑ j ∈ Finset.range (r N), U N j z := by
            rw [← Finset.sum_sub_distrib]
          rw [hsub, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
      have h_int_swap :
          (∫ z : ℕ → Circle,
            ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
              rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 ∂μ) =
            ∫ z : ℕ → Circle,
              (∑ j₁ ∈ Finset.range (r N), ∑ j₂ ∈ Finset.range (r N), U N j₁ z * U N j₂ z) ∂μ :=
        integral_congr_ae (.of_forall hdiff)
      rw [h_int_swap, integral_finsetSum (Finset.range (r N))
        (f := fun j₁ z ↦ ∑ j₂ ∈ Finset.range (r N), U N j₁ z * U N j₂ z)
        fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
          (hU_mem2 N j₁).integrable_mul (hU_mem2 N j₂)]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [integral_finsetSum (Finset.range (r N)) (f := fun j₂ z ↦ U N j₁ z * U N j₂ z)
        fun j₂ _ ↦ (hU_mem2 N j₁).integrable_mul (hU_mem2 N j₂),
        Finset.sum_eq_single j₁]
      · simp [sq]
      · intro j₂ _ hj₂₁
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact hU_orth N j₁ j₂ hlt
        · exact absurd rfl hj₂₁
        · simp_rw [mul_comm (U N j₁ _) (U N j₂ _)]
          exact hU_orth N j₂ j₁ hgt
      · intro h; exact absurd hj₁ h
    have hle_xi4 : ∀ N : ℕ,
        (∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, U N j z ^ 2 ∂μ) ≤
          ∑ j ∈ Finset.range (r N), ∫ z : ℕ → Circle, ξ N j z ^ 4 ∂μ := fun N ↦ by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hY2 : MemLp (fun z : ℕ → Circle ↦ ξ N j z ^ 2) 2 μ :=
        (memLp_two_iff_integrable_sq ((hξ_cont N j).pow 2).measurable.aestronglyMeasurable).mpr
          ((((hξ_cont N j).pow 2).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      exact (integral_condExp_sub_sq_le (primeCoordSigma_le j) hY2).trans_eq (by
        congr 1; ext z; ring)
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun N ↦ (h_eq_sum N).le.trans (hle_xi4 N)) hξ4_tendsto
  have hV_l2 : Tendsto (fun N ↦ ∫ z : ℕ → Circle,
      (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z - (v_u : ℝ)) ^ 2
        ∂μ) atTop (𝓝 0) := by
    have hle : ∀ N : ℕ,
        (∫ z : ℕ → Circle,
          (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
            (v_u : ℝ)) ^ 2 ∂μ) ≤
          2 * (∫ z : ℕ → Circle,
            ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
              rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 ∂μ) +
          2 * (∫ z : ℕ → Circle,
            ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2 ∂μ) := fun N ↦ by
      have h_int_V : MemLp
          (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N) 2 μ := by
        have hV_eq : rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N =
            fun z ↦ ∑ j ∈ Finset.range (r N),
              (μ[fun z' ↦ ξ N j z' ^ 2 | primeCoordSigma j]) z := by
          ext z
          rw [rowPredictableQuadVar_def]
          simp_rw [primeCoordFiltration_apply]
        rw [hV_eq]
        exact memLp_finset_sum_aux _ fun j _ ↦
          ((memLp_two_iff_integrable_sq ((hξ_cont N j).pow 2).measurable.aestronglyMeasurable).mpr
            ((((hξ_cont N j).pow 2).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))).condExp one_le_two
      have h_int_sum : MemLp (fun z ↦ ∑ j ∈ Finset.range (r N), ξ N j z ^ 2) 2 μ :=
        (memLp_two_iff_integrable_sq (by fun_prop)).mpr
          (((continuous_finsetSum _ fun j _ ↦
            (hξ_cont N j).pow 2).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      have hint_lhs : Integrable (fun z ↦
          (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
            (v_u : ℝ)) ^ 2) μ :=
        (h_int_V.sub (memLp_const _)).integrable_sq
      have hint_1 : Integrable (fun z ↦
          ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
            rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2) μ :=
        (h_int_sum.sub h_int_V).integrable_sq
      have hint_2 : Integrable (fun z ↦
          ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2) μ :=
        (h_int_sum.sub (memLp_const _)).integrable_sq
      calc ∫ z : ℕ → Circle,
            (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
              (v_u : ℝ)) ^ 2 ∂μ
          ≤ ∫ z : ℕ → Circle,
              (2 * ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
                rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 +
               2 * ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2) ∂μ := by
            refine integral_mono hint_lhs ((hint_1.const_mul 2).add (hint_2.const_mul 2))
              fun z ↦ ?_
            set Vq := rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z
            set S := ∑ j ∈ Finset.range (r N), ξ N j z ^ 2
            nlinarith [sq_nonneg ((S - Vq) + (S - (v_u : ℝ)))]
        _ = 2 * (∫ z : ℕ → Circle,
              ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) -
                rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z) ^ 2 ∂μ) +
            2 * (∫ z : ℕ → Circle,
              ((∑ j ∈ Finset.range (r N), ξ N j z ^ 2) - (v_u : ℝ)) ^ 2 ∂μ) := by
            rw [integral_add (hint_1.const_mul 2) (hint_2.const_mul 2), integral_const_mul,
              integral_const_mul]
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
      (by simpa using (hcond_diff_tendsto.const_mul 2).add (hξ_sq_tendsto.const_mul 2))
  have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real
      {z | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
        (v_u : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
      (by simpa using hV_l2.const_mul (ε ^ 2)⁻¹)
    have h_int_sq : Integrable (fun z ↦
        (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
          (v_u : ℝ)) ^ 2) μ := by
      have h_int_V : MemLp
          (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N) 2 μ := by
        have hV_eq : rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N =
            fun z ↦ ∑ j ∈ Finset.range (r N),
              (μ[fun z' ↦ ξ N j z' ^ 2 | primeCoordSigma j]) z := by
          ext z
          rw [rowPredictableQuadVar_def]
          simp_rw [primeCoordFiltration_apply]
        rw [hV_eq]
        exact memLp_finset_sum_aux _ fun j _ ↦
          ((memLp_two_iff_integrable_sq ((hξ_cont N j).pow 2).measurable.aestronglyMeasurable).mpr
            ((((hξ_cont N j).pow 2).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))).condExp one_le_two
      exact (h_int_V.sub (memLp_const _)).integrable_sq
    let E_ev : Set (ℕ → Circle) :=
      {z | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
        (v_u : ℝ)|}
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
      h_int_sq (ε ^ 2)
    have hsub : E_ev ⊆ {z | ε ^ 2 ≤
        (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
          (v_u : ℝ)) ^ 2} := fun z hz ↦ by
      dsimp only [E_ev, Set.mem_ofPred_eq] at hz ⊢
      rw [← sq_abs (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
        (v_u : ℝ))]
      exact pow_le_pow_left₀ hε.le hz 2
    calc μ.real E_ev
        ≤ μ.real {z | ε ^ 2 ≤
            (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
              (v_u : ℝ)) ^ 2} := measureReal_mono hsub
      _ ≤ (ε ^ 2)⁻¹ * ∫ z : ℕ → Circle,
            (rowPredictableQuadVar ξ (fun _ ↦ primeCoordFiltration) r (fun _ ↦ μ) N z -
              (v_u : ℝ)) ^ 2 ∂μ := by
          rw [le_inv_mul_iff₀ (pow_pos hε 2)]
          exact hmark
  have hL_uncond : IsUncondLindebergArray ξ r (fun _ ↦ μ) := by
    rw [isUncondLindebergArray_iff]
    intro ε hε
    refine squeeze_zero (fun N ↦ Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg
      ((hξ_cont N j).abs.measurable measurableSet_Ioi) fun _ _ ↦ sq_nonneg _) (fun N ↦ ?_)
      (by simpa using hξ4_tendsto.const_mul (ε ^ 2)⁻¹)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h_int4 : Integrable (fun z ↦ ξ N j z ^ 4) μ :=
      ((hξ_cont N j).pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_int2 : Integrable (fun z ↦ ξ N j z ^ 2) μ :=
      ((hξ_cont N j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let A_ev : Set (ℕ → Circle) := {z | ε < |ξ N j z|}
    have hAm : MeasurableSet A_ev :=
      measurableSet_lt measurable_const (hξ_cont N j).abs.measurable
    calc ∫ z in A_ev, ξ N j z ^ 2 ∂μ
        ≤ ∫ z in A_ev, (ε ^ 2)⁻¹ * ξ N j z ^ 4 ∂μ := by
          refine setIntegral_mono_on h_int2.integrableOn (h_int4.const_mul _).integrableOn hAm
            fun z hz ↦ ?_
          have h_gt : ε ^ 2 ≤ ξ N j z ^ 2 := by
            rw [← sq_abs (ξ N j z)]
            exact pow_le_pow_left₀ hε.le (le_of_lt hz) 2
          calc ξ N j z ^ 2 = (ε ^ 2)⁻¹ * (ε ^ 2 * ξ N j z ^ 2) := by
                field_simp [hε.ne']
            _ ≤ (ε ^ 2)⁻¹ * (ξ N j z ^ 2 * ξ N j z ^ 2) := by gcongr
            _ = (ε ^ 2)⁻¹ * ξ N j z ^ 4 := by ring
      _ ≤ ∫ z : ℕ → Circle, (ε ^ 2)⁻¹ * ξ N j z ^ 4 ∂μ :=
          setIntegral_le_integral (h_int4.const_mul _)
            (.of_forall fun z ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by
              have : 0 ≤ (ξ N j z ^ 2) ^ 2 := sq_nonneg _; linarith))
      _ = (ε ^ 2)⁻¹ * ∫ z : ℕ → Circle, ξ N j z ^ 4 ∂μ := integral_const_mul _ _
  have hclt_shell := hmda.tendstoInDistribution_sum_of_uncondLindeberg hV_prob hL_uncond h_law_u
  let W : ℕ → (ℕ → Circle) → ℝ := fun N _ ↦
    if 1 ≤ N then ⟪complexToFin2Equiv (((V N).sqrt)⁻¹ • (w N 1 : ℂ)), u⟫ else 0
  have hW_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {z | ε ≤ ‖W N z‖}) atTop (𝓝 0) := by
    intro ε hε
    have h_norm_tendsto : Tendsto (fun N ↦ ‖u‖ * √((w N 1) ^ 2 / V N)) atTop (𝓝 0) := by
      simpa using (h_w1.sqrt).const_mul ‖u‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hV_pos,
      h_norm_tendsto.eventually (eventually_lt_nhds hε)] with N hN1 hVN hlt
    have h_le : ∀ z, ‖W N z‖ ≤ ‖u‖ * √((w N 1) ^ 2 / V N) := fun _ ↦ by
      dsimp only [W]
      rw [ite_eq_left hN1, Real.norm_eq_abs]
      have h1 : |⟪complexToFin2Equiv (((V N).sqrt)⁻¹ • (w N 1 : ℂ)), u⟫| ≤
          ‖complexToFin2Equiv (((V N).sqrt)⁻¹ • (w N 1 : ℂ))‖ * ‖u‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_inner_le_norm _ _
      have h2 : ‖complexToFin2Equiv (((V N).sqrt)⁻¹ • (w N 1 : ℂ))‖ =
          √((w N 1) ^ 2 / V N) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, complexToFin2Equiv_apply_zero,
          complexToFin2Equiv_apply_one, Real.norm_eq_abs, sq_abs, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
        ring_nf
        rw [inv_pow, Real.sq_sqrt hVN.le]
        ring
      nlinarith [norm_nonneg u]
    have h_empty : {z : ℕ → Circle | ε ≤ ‖W N z‖} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (h_le z) hlt
    rw [h_empty, measureReal_empty]
  have hclt_add := hclt_shell.add_of_tendstoInMeasure_zero (fun _ ↦ aemeasurable_const) hW_prob
  have h_eq_full :
      (fun N (z : ℕ → Circle) ↦ (∑ j ∈ Finset.range (r N), ξ N j z) + W N z) =
        fun N (z : ℕ → Circle) ↦ ⟪complexToFin2Equiv
          (((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ)), u⟫ := by
    ext N z
    by_cases hN1 : 1 ≤ N
    · have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
      have hbi : ∑ n ∈ Finset.Icc 2 N, (w N n : ℂ) * (steinhausChar n z : ℂ) =
          ∑ j ∈ Finset.range (r N),
            ∑ n ∈ primeShell N j, (w N n : ℂ) * (steinhausChar n z : ℂ) := by
        rw [← biUnion_primeShell N, Finset.sum_biUnion fun i _ j _ hij ↦ primeShell_disjoint hij]
      have hS_split :
          ((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * (steinhausChar n z : ℂ) =
            ((V N).sqrt)⁻¹ • (w N 1 : ℂ) +
              ∑ j ∈ Finset.range (r N), B N j z := by
        rw [hIcc, Finset.sum_insert h1_not, steinhausChar_one, PontryaginDual.one_apply,
          Circle.coe_one, mul_one, smul_add, hbi, Finset.smul_sum]
      rw [hS_split, map_add, map_sum, inner_add_left, sum_inner, add_comm]
      dsimp only [ξ, W]
      rw [ite_eq_left hN1]
    · have hN0 : N = 0 := by omega
      subst hN0
      simp [r, W]
  exact h_eq_full ▸ hclt_add

/-- **Soundararajan–Xu weighted martingale CLT (general Steinhaus RMF)**:
if $f$ is any Steinhaus random multiplicative function (`IsSteinhausRMF f P`) on `(Ω, P)`, and
$w : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfies the four Soundararajan–Xu conditions, then
$$V_N^{-1/2} \sum_{n=1}^N w_N(n) f(n) \xrightarrow{d} \mathcal{CN}(0, 1).$$ -/
theorem tendstoInDistribution_of_weighted_conditions
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (w : ℕ → ℕ → ℝ)
    (hV_pos : ∀ᶠ N in atTop, 0 < ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2)
    (h_w1 : Tendsto (fun N ↦ (w N 1) ^ 2 / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2))
      atTop (𝓝 0))
    (h_diag : Tendsto
      (fun N ↦ shellSqDiagSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0))
    (h_cross : Tendsto
      (fun N ↦ crossCorrelationSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0))
    (h_lind : Tendsto
      (fun N ↦ sameShellLindSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun N ω ↦ ((∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2).sqrt)⁻¹ •
        ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hIcc_pos : ∀ N, ∀ n ∈ Finset.Icc 1 N, 1 ≤ n := fun _ _ hn ↦ (Finset.mem_Icc.mp hn).1
  let c : ℕ → ℕ → ℂ := fun N n ↦
    (((∑ m ∈ Finset.Icc 1 N, (w N m) ^ 2).sqrt)⁻¹ * w N n : ℝ)
  have hchar := tendstoInDistribution_steinhausChar_of_weighted_conditions w hV_pos h_w1 h_diag
    h_cross h_lind
  have hchar' : TendstoInDistribution
      (fun N (z : ℕ → Circle) ↦ ∑ n ∈ Finset.Icc 1 N, c N n * (steinhausChar n z : ℂ))
      atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure := by
    convert hchar using 1
    ext N z
    simp only [c, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; ring
  have hf' := (hf.tendstoInDistribution_iff_steinhausChar hIcc_pos c).mpr hchar'
  convert hf' using 1
  ext N ω
  simp only [c, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; ring

end Papers.arxiv_2605_21737

end
