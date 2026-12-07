
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Su, Yang Xu, Guangyue Han, "A
   Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula", arXiv:2609.15977,
   https://arxiv.org/abs/2609.15977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15977.SchurDefect
public import Papers.arxiv_2609_15977.InnerApprox

import PaperLib.Analysis.Complex.HardySpace.ModelSpace
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Section 2.2, Section 3, and Appendix A: Approximate Component Removal

This module formalizes the specialization of Proposition 2.3 (Eqs. (34)–(37)) to an admissible
feedback pair $(S_V, B)$, Section 3 (*Approximate Component Removal*, Corollary 3.1 and Theorem
3.2),
and Appendix A (*Proof of Theorem 3.2*, Eqs. (48)–(60)) of Jun Su, Yang Xu, and Guangyue Han,
*"A Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula"*
(`arXiv:2609.15977v2`).

## Main definitions and results

- `Papers.«arxiv-2609.15977».exists_inner_approx_sequence`: Proposition 2.3 (Eqs. (34)–(37))
  specialized to $(S_Z, S_V, B)$, producing real finite Blaschke products $(\Theta_n, \vartheta_n)$
  and $Q_n = T_{\vartheta_n} G$ satisfying $\Theta_n(0) = \phi(0)$, $|Q_n|^2 = S_Y$ a.e.,
  $Q_n(0) = H(0)$, and $\|Q_n - H\|_2^2 \to \mathcal{P}(S_V, B)$.
- `Papers.«arxiv-2609.15977».approx_component_removal_of_hasPositiveEssInf` and
  `Papers.«arxiv-2609.15977».exists_filter_of_hasPositiveEssInf`: Corollary 3.1
  (Eqs. (41)–(43)), constructing real strictly causal filters $B_n = Q_n / H - 1 \in z\mathcal{H}^2$
  under the positive essential infimum condition (Eq. (3)) that preserve the output spectrum $S_Y$
  and rate $\mathcal{R}(S_V, B)$ exactly while converging in power to $\mathcal{P}(S_V, B)$.
- `Papers.«arxiv-2609.15977».hardySchwarzSymm`: the Schwarz reflection involution
  $f^\#(z) = \overline{f(\bar{z})}$ on $\mathcal{H}^2$ (Appendix A), with norm
  preservation (`norm_hardySchwarzSymm`) and fixed-point characterization
  (`hardySchwarzSymm_eq_self_iff`).
- `Papers.«arxiv-2609.15977».exists_real_poly_mul_outer_tendsto`: real polynomial outer cyclicity
  approximation (Eqs. (49)–(51)), producing real polynomials $p_m \in \mathbb{R}[X]$ and strictly
  causal polynomial filters $B_m(z) = z p_m(z)$ such that $\|B_m H - D\|_2 \to 0$ and
  $\mathcal{P}(0, B_m) \to \|D\|_2^2$.
- `Papers.«arxiv-2609.15977».sum_analyticOrderNatAt_log_inv_eq_of_blaschke`: finite Blaschke zero
  multiplicity log-modulus sum identity (Eq. (55)),
  $\sum_{a \in S} m_a \log(1 / |a|) = -\log |\Theta(0)|$.
- `Papers.«arxiv-2609.15977».exists_disjoint_zero_disks` and
  `Papers.«arxiv-2609.15977».rouche_jensen_rate_lower_bound`: pairwise disjoint isolating closed
  disks $\overline{\Delta_j} \subset \mathbb{D} \setminus \{0\}$ around the zeros of $\Theta$ and
  the Rouché–Jensen rate lower bound (Eqs. (56)–(60)).
- `Papers.«arxiv-2609.15977».pw_counterpart`: Theorem 3.2 (Eq. (47)), approximate component
  removal by real strictly causal polynomials under the Paley–Wiener condition (Eq. (2)).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology Polynomial
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2609_15977

/-! ### Private Circle and Radial Helpers -/

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma volume_eq_μT : (volume : Measure UnitAddCircle) = μT := by
  simp [μT_def, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma mul_toC_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

private lemma cont_pk {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous cont_toC
    fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma ae_tendsto_diskFunction (x : TauCeti.HardySpace) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun n : ℕ ↦ x.diskFunction ((radialSeq n : ℂ) * toC t))
        atTop (𝓝 ((x : L2T) t)) := by
  have hInt : Integrable (fun s : UnitAddCircle ↦ ((x : L2T) s)) μT :=
    (Lp.memLp (x : L2T)).integrable one_le_two
  have hRe : Integrable (fun s : UnitAddCircle ↦ (((x : L2T) s)).re) μT :=
    Complex.reCLM.integrable_comp hInt
  have hIm : Integrable (fun s : UnitAddCircle ↦ (((x : L2T) s)).im) μT :=
    Complex.imCLM.integrable_comp hInt
  have hRe_ae := ae_tendsto_re_herglotzIntegral hRe
  have hIm_ae := ae_tendsto_re_herglotzIntegral hIm
  have hint_smul : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) • ((x : L2T) s)) μT :=
    fun {w} hw ↦ by
      have hK := cont_pk hw
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
      exact (hInt.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hInt.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
  filter_upwards [hRe_ae, hIm_ae] with t htRe htIm
  have hRe_seq : Tendsto (fun n : ℕ ↦ (x.diskFunction ((radialSeq n : ℂ) * toC t)).re)
      atTop (𝓝 (((x : L2T) t)).re) :=
    (htRe.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ by
      have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
      dsimp only [Function.comp_apply]
      rw [re_herglotzIntegral hRe hw, x.diskFunction_eq_integral_poissonKernel hw,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_smul hw)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp)
  have hIm_seq : Tendsto (fun n : ℕ ↦ (x.diskFunction ((radialSeq n : ℂ) * toC t)).im)
      atTop (𝓝 (((x : L2T) t)).im) :=
    (htIm.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ by
      have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
      dsimp only [Function.comp_apply]
      rw [re_herglotzIntegral hIm hw, x.diskFunction_eq_integral_poissonKernel hw,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_smul hw)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp)
  simpa only [Complex.re_add_im] using
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hRe_seq).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hIm_seq).mul_const Complex.I)).congr
      fun n ↦ Complex.re_add_im (x.diskFunction ((radialSeq n : ℂ) * toC t))

private lemma eq_of_eqOn_diskFunction {x y : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self,
    Pi.zero_apply]

/-! ### 1. Proposition 2.3 Specialization to Admissible Pairs $(S_V, B)$ -/

/-- **Proposition 2.3 Specialized to Admissible Pairs** (Eqs. (34)–(37)):
For any noise SDF $S_Z$ satisfying the Paley–Wiener condition (Eq. (2)) and any
admissible pair $(S_V, B)$, let $H = \mathcal{O}_{S_Z}$, $G = \mathcal{O}_{S_Y}$, and
$\phi = (1 + B) H / G$. There exist sequences of real-symmetric finite Blaschke products
$\Theta_n : \mathbb{C} \to \mathbb{C}$ and boundary inner multipliers
$\vartheta_n \in L^\infty(\mathbb{T})$ such that with $Q_n = T_{\vartheta_n} G \in \mathcal{H}^2$:
1. For each $n$, `IsRealFiniteBlaschkeApprox (Θ n) (ϑ n)` holds.
2. Origin preservation (Eq. (34)): $\Theta_n(0) = \phi(0)$ for all $n$.
3. Locally uniform convergence on $\mathbb{D}$ (Eq. (34)): $\Theta_n \to \phi$
   uniformly on every compact subset $K \subseteq \mathbb{D}$.
4. Weak-star convergence in $\mathcal{H}^\infty$ (Eq. (38)):
   $\int_{\mathbb{T}} (\vartheta_n - \phi) \omega \, d\mu \to 0$ for every
   $\omega \in L^1(\mathbb{T})$.
5. Each $Q_n = T_{\vartheta_n} G$ has real Taylor coefficients.
6. Output spectrum preservation (Eq. (35)):
   $|Q_n(e^{i\theta})|^2 = S_Y(e^{i\theta})$ a.e. on $\mathbb{T}$.
7. Origin identity (Eq. (36)): $Q_n(0) = H(0)$ for all $n$.
8. Power convergence (Eq. (37)):
   $\lim_{n \to \infty} \|Q_n - H\|_2^2 = \mathcal{P}(S_V, B)$. -/
theorem exists_inner_approx_sequence {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B) :
    let G := outputOuterFactor S_Z hPW S_V B hAdm
    let H := noiseOuterFactor S_Z hPW
    let φ := schurRatio S_Z hPW S_V B hAdm
    ∃ (Θ : ℕ → ℂ → ℂ) (ϑ : ℕ → LinfT),
      let Q : ℕ → TauCeti.HardySpace := fun n ↦ TauCeti.toeplitz (ϑ n) G
      (∀ n : ℕ, IsRealFiniteBlaschkeApprox (Θ n) (ϑ n)) ∧
      (∀ n : ℕ, Θ n 0 = (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0) ∧
      (∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        TendstoUniformlyOn Θ (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction atTop K) ∧
      (∀ ⦃ω : UnitAddCircle → ℂ⦄, Integrable ω μT →
        Tendsto (fun n : ℕ ↦
          ∫ t : UnitAddCircle,
            (((ϑ n : UnitAddCircle → ℂ) t) - ((φ : UnitAddCircle → ℂ) t)) * ω t ∂μT)
          atTop (𝓝 0)) ∧
      (∀ n : ℕ, HasRealTaylorCoeffs (Q n)) ∧
      (∀ n : ℕ, ∀ᵐ t : UnitAddCircle ∂μT, ‖((Q n : L2T) t)‖ ^ 2 = outputSDF S_Z S_V B t) ∧
      (∀ n : ℕ, (Q n).diskFunction 0 = H.diskFunction 0) ∧
      Tendsto (fun n : ℕ ↦ ‖Q n - H‖ ^ 2) atTop (𝓝 (powerFunctional S_Z S_V B)) := by
  intro G H φ
  obtain ⟨Θ, ϑ, hΘ, _, hΘ0, hTG0, hunif, _, hwstar, _, hpow⟩ :=
    exists_real_finiteBlaschke_approx_origin
      (schurRatio_mem_hardyMultiplierAlgebra hPW hAdm)
      (norm_schurRatio_le_one hPW hAdm)
      (hasRealTaylorCoeffs_schurRatio hSD hPW hAdm)
  refine ⟨Θ, ϑ, hΘ, hΘ0, hunif, hwstar, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hΘ n).hasRealTaylorCoeffs_toeplitz (hasRealTaylorCoeffs_outputOuterFactor hSD hPW hAdm)
  · intro n
    filter_upwards [(hΘ n).ae_norm_sq_toeplitz_apply G,
      ae_norm_sq_outputOuterFactor hPW hAdm] with t h1 h2
    exact h1.trans h2
  · intro n
    dsimp only [G, H, φ] at hTG0 ⊢
    rw [hTG0 (outputOuterFactor S_Z hPW S_V B hAdm) n,
      toeplitz_schurRatio_outputOuterFactor hPW hAdm,
      diskFunction_filterHardyProduct_zero hPW hAdm.2]
  · have hlim := hpow G H
    rwa [← lemma_SY_power_eq hPW hAdm] at hlim

/-! ### 2. Section 3 Corollary 3.1: Approximate Component Removal under Eq. (3) -/

/-- **Section 3, Corollary 3.1** (Eqs. (41)–(43)):
Assume $S_Z$ is a noise SDF satisfying the positive essential infimum condition
(Eq. (3), `HasPositiveEssInf S_Z`), and let $(S_V, B)$ be an admissible pair.
Then there exists a sequence of real strictly causal filters $B_n \in z\mathcal{H}^2$ such that:
1. Each $B_n$ is a real strictly causal filter (`IsRealStrictlyCausalFilter S_Z (B_seq n)`).
2. Exact output SDF preservation (Eq. (41)):
   $|1 + B_n(e^{i\theta})|^2 S_Z(e^{i\theta}) = S_Y(e^{i\theta})$ a.e. on $\mathbb{T}$ for all $n$.
3. Power convergence (Eq. (42)):
   $\lim_{n \to \infty} \mathcal{P}(0, B_n) = \mathcal{P}(S_V, B)$.
4. Exact rate preservation (Eq. (43)):
   $\mathcal{R}(0, B_n) = \mathcal{R}(S_V, B)$ for all $n$. -/
theorem approx_component_removal_of_hasPositiveEssInf {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hEss : HasPositiveEssInf S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∃ B_seq : ℕ → TauCeti.HardySpace,
      (∀ n : ℕ, IsRealStrictlyCausalFilter S_Z (B_seq n)) ∧
      (∀ n : ℕ, ∀ᵐ t : UnitAddCircle ∂μT,
        ‖(1 : ℂ) + ((B_seq n : L2T) t)‖ ^ 2 * S_Z t = outputSDF S_Z S_V B t) ∧
      Tendsto (fun n : ℕ ↦ filterOnlyPower S_Z (B_seq n))
        atTop (𝓝 (powerFunctional S_Z S_V B)) ∧
      (∀ n : ℕ, filterOnlyRate (B_seq n) = rateFunctional S_Z S_V B) := by
  have hPW : SatisfiesPaleyWiener S_Z := satisfiesPaleyWiener_of_hasPositiveEssInf hSD.1 hEss
  rcases hEss with ⟨δ, hδ_pos, hδ_le⟩
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  let H := noiseOuterFactor S_Z hPW
  let G := outputOuterFactor S_Z hPW S_V B hAdm
  have hH_real : HasRealTaylorCoeffs H := hasRealTaylorCoeffs_noiseOuterFactor hSD hPW
  have hH_disk_ge : ∀ z ∈ Metric.ball (0 : ℂ) 1, Real.sqrt δ ≤ ‖H.diskFunction z‖ :=
    fun _ hz ↦ sqrt_le_norm_diskFunction_szegoOuter_of_ae_le hPW hδ_pos hδ_le hz
  have hH_disk_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, H.diskFunction z ≠ 0 :=
    fun _ hz ↦ diskFunction_szegoOuter_ne_zero hPW hz
  have hH_ae_ge : ∀ᵐ t : UnitAddCircle ∂μT, Real.sqrt δ ≤ ‖((H : L2T) t)‖ := by
    filter_upwards [ae_norm_sq_noiseOuterFactor hPW, hδ_le] with t hHt hδt
    have hsq : Real.sqrt δ ^ 2 ≤ ‖((H : L2T) t)‖ ^ 2 := by
      rw [Real.sq_sqrt hδ_pos.le, hHt]; exact hδt
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hH_ae_ne : ∀ᵐ t : UnitAddCircle ∂μT, ((H : L2T) t) ≠ 0 :=
    hH_ae_ge.mono fun _ ht h0 ↦ by rw [h0, norm_zero] at ht; linarith
  have hinv_ae_le : ∀ᵐ t : UnitAddCircle ∂μT, ‖(((H : L2T) t))⁻¹‖ ≤ (Real.sqrt δ)⁻¹ :=
    hH_ae_ge.mono fun _ ht ↦ by rw [norm_inv]; exact inv_anti₀ hsqrt_pos ht
  have hinv_meas : AEStronglyMeasurable (fun t : UnitAddCircle ↦ (((H : L2T) t))⁻¹) μT :=
    (aestronglyMeasurable_const.div₀ (Lp.memLp (H : L2T)).aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ one_div _)
  have hMem_inv : MemLp (fun t : UnitAddCircle ↦ (((H : L2T) t))⁻¹) ∞ μT :=
    memLp_top_of_bound hinv_meas (Real.sqrt δ)⁻¹ hinv_ae_le
  let ψ : LinfT := hMem_inv.toLp _
  have hψ_ae : (ψ : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ (((H : L2T) t))⁻¹ := hMem_inv.coeFn_toLp
  have hψ_spec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (F := fun z ↦ (H.diskFunction z)⁻¹) (M := (Real.sqrt δ)⁻¹)
    (H.differentiableOn_diskFunction.inv hH_disk_ne)
    (fun z hz ↦ by rw [norm_inv]; exact inv_anti₀ hsqrt_pos (hH_disk_ge z hz))
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := ψ)
    (by filter_upwards [ae_tendsto_diskFunction H, hH_ae_ne, hψ_ae] with t hHt hHne hψt
        rw [hψt]; exact hHt.inv₀ hHne)
  have hψ_alg : ψ ∈ TauCeti.hardyMultiplierAlgebra := hψ_spec.1
  have hψ_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz ψ (TauCeti.hardyBasis 0)).diskFunction z = (H.diskFunction z)⁻¹ :=
    hψ_spec.2
  have hψ_real : HasRealTaylorCoeffs (TauCeti.toeplitz ψ (TauCeti.hardyBasis 0)) := by
    rw [hasRealTaylorCoeffs_iff_diskFunction_conj]
    intro z hz
    have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
    rw [hψ_disk (starRingEnd ℂ z) hzc, hψ_disk z hz,
      (hasRealTaylorCoeffs_iff_diskFunction_conj H).mp hH_real z hz, map_inv₀]
  obtain ⟨Θ, ϑ, _, _, _, _, hQ_real, hQ_SY, hQ0, hQ_lim⟩ :=
    exists_inner_approx_sequence hSD hPW hAdm
  let Q : ℕ → TauCeti.HardySpace := fun n ↦ TauCeti.toeplitz (ϑ n) G
  let B_seq : ℕ → TauCeti.HardySpace := fun n ↦ TauCeti.toeplitz ψ (Q n - H)
  have hB_coe (n : ℕ) : (((B_seq n : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (((H : L2T) t))⁻¹ * (((Q n : L2T) t) - ((H : L2T) t)) := by
    dsimp only [B_seq]
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hψ_alg (Q n - H)]
    filter_upwards [Lp.multiplicationOperator_ae ψ (((Q n - H : TauCeti.HardySpace) : L2T)),
      hψ_ae, Lp.coeFn_sub (Q n : L2T) (H : L2T)] with t hmul hψt hsub
    rw [hmul, smul_eq_mul, hψt, Submodule.coe_sub, hsub, Pi.sub_apply]
  have hB_pow_ae (n : ℕ) :
      (fun t : UnitAddCircle ↦ ‖((B_seq n : L2T) t)‖ ^ 2 * S_Z t) =ᵐ[μT]
        fun t ↦ ‖(((Q n - H : TauCeti.HardySpace) : L2T) t)‖ ^ 2 := by
    filter_upwards [hB_coe n, ae_norm_sq_noiseOuterFactor hPW, hH_ae_ne,
      Lp.coeFn_sub (Q n : L2T) (H : L2T)] with t hBt hHt hHne hsub
    have hH_norm_ne : ‖((H : L2T) t)‖ ≠ 0 := norm_ne_zero_iff.mpr hHne
    rw [hBt, ← hHt, Submodule.coe_sub, hsub, Pi.sub_apply, norm_mul, norm_inv, mul_pow, inv_pow,
      mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hH_norm_ne), one_mul]
  have hB_pres_ae (n : ℕ) : ∀ᵐ t : UnitAddCircle ∂μT,
      ‖(1 : ℂ) + ((B_seq n : L2T) t)‖ ^ 2 * S_Z t = outputSDF S_Z S_V B t := by
    filter_upwards [hB_coe n, ae_norm_sq_noiseOuterFactor hPW, hH_ae_ne, hQ_SY n]
      with t hBt hHt hHne hQt
    have hH_norm_ne : ‖((H : L2T) t)‖ ≠ 0 := norm_ne_zero_iff.mpr hHne
    have h1B : (1 : ℂ) + ((B_seq n : L2T) t) = (((H : L2T) t))⁻¹ * ((Q n : L2T) t) := by
      rw [hBt, mul_sub, inv_mul_cancel₀ hHne]
      ring
    rw [h1B, ← hHt, norm_mul, norm_inv, mul_pow, inv_pow, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero 2 hH_norm_ne), one_mul, hQt]
  refine ⟨B_seq, ?_, hB_pres_ae, ?_, ?_⟩
  · intro n
    refine ⟨⟨?_, HasRealTaylorCoeffs.toeplitz hψ_alg hψ_real ((hQ_real n).sub hH_real)⟩, ?_⟩
    · dsimp only [B_seq]
      rw [TauCeti.diskFunction_toeplitz_apply hψ_alg (Q n - H) (by simp),
        TauCeti.HardySpace.diskFunction_sub _ _ (by simp), hQ0 n, sub_self, mul_zero]
    · have hint_QH : Integrable
          (fun t : UnitAddCircle ↦ ‖(((Q n - H : TauCeti.HardySpace) : L2T) t)‖ ^ 2) μT :=
        (Lp.memLp ((Q n - H : TauCeti.HardySpace) : L2T)).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top |>.congr (Eventually.of_forall fun _ ↦ by simp)
      exact hint_QH.congr (hB_pow_ae n).symm
  · refine hQ_lim.congr fun n ↦ ?_
    rw [filterOnlyPower_def, ← Submodule.norm_coe (Q n - H),
      ← Lp.integral_norm_sq_eq_norm_sq ((Q n - H : TauCeti.HardySpace) : L2T)]
    exact (integral_congr_ae (hB_pow_ae n)).symm
  · intro n
    rw [← rateFunctional_zero_left hPW.2.1 (B_seq n),
      rateFunctional_def S_Z 0 (B_seq n), rateFunctional_def S_Z S_V B]
    congr 1
    refine integral_congr_ae ((hB_pres_ae n).mono fun t ht ↦ ?_)
    dsimp only
    rw [outputSDF_def S_Z 0 (B_seq n) t, Pi.zero_apply, zero_add, ht]

/-- **Section 3, Corollary 3.1 ($\varepsilon$-Filter Consequence)**:
Under the positive essential infimum condition (Eq. (3)), for every admissible pair
$(S_V, B)$ and every $\varepsilon > 0$, there exists a real strictly causal filter
$\widehat{B} \in z\mathcal{H}^2$ with power at most $\mathcal{P}(S_V, B) + \varepsilon$, rate
$\mathcal{R}(0, \widehat{B}) = \mathcal{R}(S_V, B)$, and
$|1 + \widehat{B}|^2 S_Z = S_Y$ a.e. on $\mathbb{T}$. -/
theorem exists_filter_of_hasPositiveEssInf {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hEss : HasPositiveEssInf S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B_hat : TauCeti.HardySpace,
      IsRealStrictlyCausalFilter S_Z B_hat ∧
      filterOnlyPower S_Z B_hat ≤ powerFunctional S_Z S_V B + ε ∧
      filterOnlyRate B_hat = rateFunctional S_Z S_V B ∧
      (∀ᵐ t : UnitAddCircle ∂μT,
        ‖(1 : ℂ) + ((B_hat : L2T) t)‖ ^ 2 * S_Z t = outputSDF S_Z S_V B t) := by
  obtain ⟨B_seq, hB_filt, hB_pres, hB_pow, hB_rate⟩ :=
    approx_component_removal_of_hasPositiveEssInf hSD hEss hAdm
  have hev : ∀ᶠ n : ℕ in atTop,
      filterOnlyPower S_Z (B_seq n) < powerFunctional S_Z S_V B + ε :=
    hB_pow.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨B_seq n, hB_filt n, hn.le, hB_rate n, hB_pres n⟩

/-! ### 3. Appendix A: Schwarz Reflection $f^\#$ on $\mathcal{H}^2$ and Real Polynomial Cyclicity -/

/-- For any $f \in \mathcal{H}^2$, the complex-conjugated Taylor coefficient sequence belongs to
$\ell^2(\mathbb{N})$. -/
theorem memℓp_conj_hardyBasis_repr (f : TauCeti.HardySpace) :
    Memℓp (fun n : ℕ ↦ starRingEnd ℂ (TauCeti.hardyBasis.repr f n)) 2 := by
  rw [← memℓp_norm_iff]
  simpa only [Complex.norm_conj, memℓp_norm_iff] using lp.memℓp (TauCeti.hardyBasis.repr f)

/-- **Schwarz Reflection on $\mathcal{H}^2$** (Appendix A, line 654):
For $f \in \mathcal{H}^2$, $f^\#(z) = \overline{f(\bar{z})}$ is defined by complex-conjugating
all Taylor/Fourier coefficients in `TauCeti.hardyBasis`. -/
def hardySchwarzSymm (f : TauCeti.HardySpace) : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm
    ⟨fun n ↦ starRingEnd ℂ (TauCeti.hardyBasis.repr f n), memℓp_conj_hardyBasis_repr f⟩

/-- Explicit definition of `hardySchwarzSymm`. -/
theorem hardySchwarzSymm_def (f : TauCeti.HardySpace) :
    hardySchwarzSymm f =
      TauCeti.hardyBasis.repr.symm
        ⟨fun n ↦ starRingEnd ℂ (TauCeti.hardyBasis.repr f n), memℓp_conj_hardyBasis_repr f⟩ :=
  (rfl)

/-- The $n$-th Taylor coefficient of $f^\#$ is the complex conjugate of the $n$-th Taylor
coefficient of $f$. -/
@[simp]
theorem hardyBasis_repr_hardySchwarzSymm (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (hardySchwarzSymm f) n =
      starRingEnd ℂ (TauCeti.hardyBasis.repr f n) := by
  rw [hardySchwarzSymm_def, LinearIsometryEquiv.apply_symm_apply]

/-- Schwarz reflection is an involution on $\mathcal{H}^2$: $(f^\#)^\# = f$. -/
@[simp]
theorem hardySchwarzSymm_hardySchwarzSymm (f : TauCeti.HardySpace) :
    hardySchwarzSymm (hardySchwarzSymm f) = f := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  simp

/-- Schwarz reflection preserves the $\mathcal{H}^2$ norm: $\|f^\#\|_2 = \|f\|_2$
(Appendix A, line 656). -/
theorem norm_hardySchwarzSymm (f : TauCeti.HardySpace) :
    ‖hardySchwarzSymm f‖ = ‖f‖ := by
  rw [← TauCeti.hardyBasis.repr.norm_map (hardySchwarzSymm f),
    ← TauCeti.hardyBasis.repr.norm_map f,
    lp.norm_eq_tsum_rpow (p := 2) (by norm_num),
    lp.norm_eq_tsum_rpow (p := 2) (by norm_num)]
  congr 1
  congr 1
  ext n
  rw [hardyBasis_repr_hardySchwarzSymm, Complex.norm_conj]

/-- A Hardy function $f \in \mathcal{H}^2$ is fixed by Schwarz reflection ($f^\# = f$) if and only
if $f$ has real Taylor coefficients (Appendix A, line 656). -/
theorem hardySchwarzSymm_eq_self_iff {f : TauCeti.HardySpace} :
    hardySchwarzSymm f = f ↔ HasRealTaylorCoeffs f := by
  constructor
  · intro h n
    have hn := congrArg (fun g ↦ TauCeti.hardyBasis.repr g n) h
    rw [hardyBasis_repr_hardySchwarzSymm] at hn
    exact Complex.conj_eq_iff_im.mp hn
  · intro h
    apply TauCeti.hardyBasis.repr.injective
    ext n
    rw [hardyBasis_repr_hardySchwarzSymm, Complex.conj_eq_iff_im]
    exact h n

/-- Schwarz reflection is additive. -/
theorem hardySchwarzSymm_add (f g : TauCeti.HardySpace) :
    hardySchwarzSymm (f + g) = hardySchwarzSymm f + hardySchwarzSymm g := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  simp

/-- Schwarz reflection commutes with subtraction. -/
theorem hardySchwarzSymm_sub (f g : TauCeti.HardySpace) :
    hardySchwarzSymm (f - g) = hardySchwarzSymm f - hardySchwarzSymm g := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  simp

/-- Schwarz reflection is conjugate-linear with respect to complex scalars. -/
theorem hardySchwarzSymm_smul (c : ℂ) (f : TauCeti.HardySpace) :
    hardySchwarzSymm (c • f) = starRingEnd ℂ c • hardySchwarzSymm f := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  simp

private lemma hardyBasis_repr_hardyShift_zero (f : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (TauCeti.hardyShift f) 0 = 0 := by
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← TauCeti.hardyBackwardShift_def, TauCeti.hardyBackwardShift_hardyBasis_zero,
    inner_zero_left]

private lemma hardyBasis_repr_hardyShift_succ (f : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.hardyShift f) (k + 1) =
      TauCeti.hardyBasis.repr f k := by
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← TauCeti.hardyBackwardShift_def, TauCeti.hardyBackwardShift_hardyBasis_succ,
    ← HilbertBasis.repr_apply_apply]

/-- Schwarz reflection commutes with the forward shift $S$ on $\mathcal{H}^2$. -/
theorem hardySchwarzSymm_hardyShift (f : TauCeti.HardySpace) :
    hardySchwarzSymm (TauCeti.hardyShift f) = TauCeti.hardyShift (hardySchwarzSymm f) := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  cases n with
  | zero =>
    rw [hardyBasis_repr_hardySchwarzSymm, hardyBasis_repr_hardyShift_zero,
      hardyBasis_repr_hardyShift_zero, map_zero]
  | succ k =>
    rw [hardyBasis_repr_hardySchwarzSymm, hardyBasis_repr_hardyShift_succ,
      hardyBasis_repr_hardyShift_succ, hardyBasis_repr_hardySchwarzSymm]

/-- Schwarz reflection commutes with all powers $S^k$ of the forward shift on $\mathcal{H}^2$. -/
theorem hardySchwarzSymm_hardyShift_pow (k : ℕ) (f : TauCeti.HardySpace) :
    hardySchwarzSymm ((TauCeti.hardyShift ^ k) f) =
      (TauCeti.hardyShift ^ k) (hardySchwarzSymm f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hardySchwarzSymm_hardyShift, ih]

private lemma hardySchwarzSymm_finset_sum {ι : Type*} (s : Finset ι) (f : ι → TauCeti.HardySpace) :
    hardySchwarzSymm (∑ i ∈ s, f i) = ∑ i ∈ s, hardySchwarzSymm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply TauCeti.hardyBasis.repr.injective; ext n; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hardySchwarzSymm_add, ih, Finset.sum_insert ha]

private def realPolyActHardy (p : ℝ[X]) (H : TauCeti.HardySpace) : TauCeti.HardySpace :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) • (TauCeti.hardyShift ^ k) H

private lemma diskFunction_realPolyActHardy (p : ℝ[X]) (H : TauCeti.HardySpace)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (realPolyActHardy p H).diskFunction z = Polynomial.aeval z p * H.diskFunction z := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  dsimp only [realPolyActHardy]
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, (p.coeff k : ℂ) • (TauCeti.hardyShift ^ k) H).diskFunction z =
        (∑ k ∈ s, (p.coeff k : ℂ) * z ^ k) * H.diskFunction z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, zero_mul, TauCeti.HardySpace.diskFunction_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TauCeti.HardySpace.diskFunction_add _ _ hz', TauCeti.HardySpace.diskFunction_smul,
        TauCeti.diskFunction_hardyShift_pow a H hz', ih]
      ring
  rw [hsum, Polynomial.aeval_eq_sum_range]
  congr 1

private lemma filterHardyProduct_realPolyToHardy_sub_eq_hardyShift
    {S_Z : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S_Z) (p : ℝ[X]) :
    filterHardyProduct S_Z hPW (realPolyToHardy (Polynomial.X * p))
      (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (by simp)) -
      noiseOuterFactor S_Z hPW =
      TauCeti.hardyShift (realPolyActHardy p (noiseOuterFactor S_Z hPW)) := by
  let H := noiseOuterFactor S_Z hPW
  have hB : IsRealStrictlyCausalFilter S_Z (realPolyToHardy (Polynomial.X * p)) :=
    isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (by simp)
  refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [TauCeti.HardySpace.diskFunction_sub _ _ hz',
    diskFunction_filterHardyProduct hPW hB z hz,
    diskFunction_realPolyToHardy, map_mul, Polynomial.aeval_X,
    TauCeti.diskFunction_hardyShift _ hz', diskFunction_realPolyActHardy p H hz]
  ring

private lemma exists_finset_sum_of_mem_span_hardyShift (H : TauCeti.HardySpace)
    {v : TauCeti.HardySpace}
    (hv : v ∈ Submodule.span ℂ (Set.range fun k : ℕ ↦ (TauCeti.hardyShift ^ k) H)) :
    ∃ (N : ℕ) (c : ℕ → ℂ),
      v = ∑ k ∈ Finset.range N, c k • (TauCeti.hardyShift ^ k) H := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    refine ⟨k + 1, fun j ↦ if j = k then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [hjk])
      (fun hk ↦ (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim)]
    simp
  | zero =>
    exact ⟨0, fun _ ↦ 0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨Nx, cx, rfl⟩
    rcases hy with ⟨Ny, cy, rfl⟩
    refine ⟨max Nx Ny,
      fun k ↦ (if k < Nx then cx k else 0) + (if k < Ny then cy k else 0), ?_⟩
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib]
    have hleft :
        ∑ k ∈ Finset.range (max Nx Ny),
          (if k < Nx then cx k else 0) • (TauCeti.hardyShift ^ k) H =
        ∑ k ∈ Finset.range Nx, cx k • (TauCeti.hardyShift ^ k) H := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left Nx Ny)) fun k _ hk ↦ by
        rw [Finset.mem_range] at hk; simp [hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    have hright :
        ∑ k ∈ Finset.range (max Nx Ny),
          (if k < Ny then cy k else 0) • (TauCeti.hardyShift ^ k) H =
        ∑ k ∈ Finset.range Ny, cy k • (TauCeti.hardyShift ^ k) H := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right Nx Ny)) fun k _ hk ↦ by
        rw [Finset.mem_range] at hk; simp [hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hleft, hright]
  | smul a x _ hx =>
    rcases hx with ⟨N, c, rfl⟩
    refine ⟨N, fun k ↦ a * c k, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha]

private lemma exists_realPolyActHardy_norm_sub_lt {H : TauCeti.HardySpace}
    (hH_outer : TauCeti.IsOuterHardy H) (hH_real : HasRealTaylorCoeffs H)
    {K : TauCeti.HardySpace} (hK_real : HasRealTaylorCoeffs K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ[X], ‖realPolyActHardy p H - K‖ < δ := by
  have hK_cl : K ∈ closure (Submodule.span ℂ
      (Set.range fun k : ℕ ↦ (TauCeti.hardyShift ^ k) H) : Set TauCeti.HardySpace) := by
    change K ∈ (Submodule.span ℂ
      (Set.range fun k : ℕ ↦ (TauCeti.hardyShift ^ k) H)).topologicalClosure
    rw [(TauCeti.isOuterHardy_iff.mp hH_outer).2]
    exact Submodule.mem_top
  obtain ⟨v, hv_span, hKv⟩ := Metric.mem_closure_iff.mp hK_cl δ hδ
  have hvK : ‖v - K‖ < δ := by simpa [dist_eq_norm'] using hKv
  obtain ⟨N, c, hv_eq⟩ := exists_finset_sum_of_mem_span_hardyShift H hv_span
  let p : ℝ[X] := ∑ k ∈ Finset.range N, Polynomial.C (c k).re * Polynomial.X ^ k
  have hp_coeff (k : ℕ) : p.coeff k = if k < N then (c k).re else 0 := by
    dsimp only [p]
    rw [poly_finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs with hk
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [Ne.symm hjk])
        (fun h ↦ (h (Finset.mem_range.mpr hk)).elim)]
      simp
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hkj : k ≠ j := by omega
      simp [hkj]
  have hp_act : realPolyActHardy p H =
      ((1 / 2 : ℝ) : ℂ) • (v + hardySchwarzSymm v) := by
    have hH_symm : hardySchwarzSymm H = H := hardySchwarzSymm_eq_self_iff.mpr hH_real
    have hsymm_v : ((1 / 2 : ℝ) : ℂ) • (v + hardySchwarzSymm v) =
        ∑ k ∈ Finset.range N, ((c k).re : ℂ) • (TauCeti.hardyShift ^ k) H := by
      rw [hv_eq, hardySchwarzSymm_finset_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hardySchwarzSymm_smul, hardySchwarzSymm_hardyShift_pow, hH_symm, ← add_smul,
        smul_smul]
      congr 1
      apply Complex.ext <;> simp; ring
    rw [hsymm_v]
    dsimp only [realPolyActHardy]
    let M : ℕ := max (p.natDegree + 1) N
    have h1 : ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) • (TauCeti.hardyShift ^ k) H =
        ∑ k ∈ Finset.range M, (p.coeff k : ℂ) • (TauCeti.hardyShift ^ k) H := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.ofReal_zero, zero_smul]
    have h2 : ∑ k ∈ Finset.range N, ((c k).re : ℂ) • (TauCeti.hardyShift ^ k) H =
        ∑ k ∈ Finset.range M, (p.coeff k : ℂ) • (TauCeti.hardyShift ^ k) H := by
      rw [← Finset.sum_subset (s₁ := Finset.range N) (s₂ := Finset.range M)
        (Finset.range_mono (le_max_right _ _)) fun k _ hk ↦ by
          rw [Finset.mem_range] at hk
          rw [hp_coeff k]
          simp [hk]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hp_coeff k]
      simp [Finset.mem_range.mp hk]
    exact h1.trans h2.symm
  refine ⟨p, ?_⟩
  have hK_symm : hardySchwarzSymm K = K := hardySchwarzSymm_eq_self_iff.mpr hK_real
  have hsub : realPolyActHardy p H - K =
      ((1 / 2 : ℝ) : ℂ) • ((v - K) + hardySchwarzSymm (v - K)) := by
    rw [hp_act, hardySchwarzSymm_sub, hK_symm]
    ext1
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_add]
    match (v : L2T), (hardySchwarzSymm v : L2T), (K : L2T) with
    | vf, vsf, Kf =>
      calc ((1 / 2 : ℝ) : ℂ) • (vf + vsf) - Kf
          = ((1 / 2 : ℝ) : ℂ) • (vf + vsf) - (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • Kf := by
            norm_num
        _ = ((1 / 2 : ℝ) : ℂ) • ((vf - Kf) + (vsf - Kf)) := by
            rw [add_smul, smul_add, smul_add, smul_sub, smul_sub]; abel
  rw [hsub, norm_smul, Complex.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖(v - K) + hardySchwarzSymm (v - K)‖
      ≤ (1 / 2 : ℝ) * (‖v - K‖ + ‖hardySchwarzSymm (v - K)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖v - K‖ := by rw [norm_hardySchwarzSymm]; ring
    _ < δ := hvK

/-- **Real Polynomial Outer Cyclicity Approximation** (Appendix A,
Eqs. (49)–(50)):
For any noise SDF $S_Z$ satisfying the Paley–Wiener condition (Eq. (2)) and any
$K \in \mathcal{H}^2$ with real Taylor coefficients, let $H = \mathcal{O}_{S_Z}$. There exists a
sequence of real polynomials $p : \mathbb{N} \to \mathbb{R}[X]$ such that with the strictly causal
real polynomials $B_m = X \cdot p_m \in \mathbb{R}[X]$ ($B_m(0) = 0$),
$$\lim_{m \to \infty} \|((1 + B_m) H - H) - S K\|_2 = 0.$$ -/
theorem exists_real_poly_mul_outer_tendsto {S_Z : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {K : TauCeti.HardySpace} (hK_real : HasRealTaylorCoeffs K) :
    let H := noiseOuterFactor S_Z hPW
    ∃ p : ℕ → ℝ[X],
      let B : ℕ → ℝ[X] := fun m ↦ Polynomial.X * p m
      (∀ m : ℕ, (B m).eval 0 = 0) ∧
      Tendsto (fun m : ℕ ↦
        ‖(filterHardyProduct S_Z hPW (realPolyToHardy (B m))
            (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (by simp [B])) - H) -
          TauCeti.hardyShift K‖)
        atTop (𝓝 0) := by
  intro H
  have hH_outer : TauCeti.IsOuterHardy H := isOuterHardy_noiseOuterFactor hPW
  have hH_real : HasRealTaylorCoeffs H := hasRealTaylorCoeffs_noiseOuterFactor hSD hPW
  have hex (m : ℕ) : ∃ p : ℝ[X], ‖realPolyActHardy p H - K‖ < 1 / ((m : ℝ) + 1) :=
    exists_realPolyActHardy_norm_sub_lt hH_outer hH_real hK_real (by positivity)
  let p : ℕ → ℝ[X] := fun m ↦ (hex m).choose
  have hp_spec (m : ℕ) : ‖realPolyActHardy (p m) H - K‖ < 1 / ((m : ℝ) + 1) :=
    (hex m).choose_spec
  refine ⟨p, fun m ↦ by simp, ?_⟩
  have hnorm_eq (m : ℕ) :
      ‖(filterHardyProduct S_Z hPW (realPolyToHardy (Polynomial.X * p m))
          (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (by simp)) - H) -
        TauCeti.hardyShift K‖ =
      ‖realPolyActHardy (p m) H - K‖ := by
    rw [filterHardyProduct_realPolyToHardy_sub_eq_hardyShift hPW (p m),
      ← map_sub, TauCeti.norm_hardyShift_apply]
  simp_rw [hnorm_eq]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hp_spec m).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-! ### 4. Appendix A: Blaschke Zero-Multiplicity Sum (Eq. (55)) -/

/-- **Finite Blaschke Zero-Multiplicity Logarithmic Sum** (Appendix A, Eq. (55)):
Let $(\Theta, \vartheta)$ be a real finite Blaschke approximant with $\Theta(0) \ne 0$, and let
$(u, A)$ be a Blaschke product representation of $\Theta$ on $\overline{\mathbb{D}}$. Let
$S = A.\mathtt{toFinset}$ be the finite set of distinct zeros of $\Theta$ in $\mathbb{D}$. Then:
1. Every $a \in S$ satisfies $a \in \mathbb{D}$, $a \ne 0$, and
   $0 < \mathtt{analyticOrderNatAt}\ \Theta\ a$.
2. Every $z \in \mathbb{D} \setminus S$ satisfies $\Theta(z) \ne 0$.
3. $\sum_{a \in S} (\mathtt{analyticOrderNatAt}\ \Theta\ a) \log \frac{1}{|a|} =
   -\log |\Theta(0)|$. -/
theorem sum_analyticOrderNatAt_log_inv_eq_of_blaschke
    {Θ : ℂ → ℂ} {ϑ : LinfT} (hΘ : IsRealFiniteBlaschkeApprox Θ ϑ) (hΘ0 : Θ 0 ≠ 0)
    {u : Circle} {A : Multiset ℂ} (hA : Complex.IsUnitDiscBlaschkeZeros A)
    (hΘ_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Θ z = Complex.blaschkeProduct u A z) :
    let S : Finset ℂ := A.toFinset
    (∀ a ∈ S, a ∈ Metric.ball (0 : ℂ) 1 ∧ a ≠ 0 ∧ 0 < analyticOrderNatAt Θ a) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ∉ S → Θ z ≠ 0) ∧
    ∑ a ∈ S, (analyticOrderNatAt Θ a : ℝ) * Real.log (1 / ‖a‖) = -Real.log ‖Θ 0‖ := by
  intro S
  have hord_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderAt Θ z = (A.count z : ℕ∞) := fun z hz ↦ by
    have hev : Θ =ᶠ[𝓝 z] Complex.blaschkeProduct u A :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
        fun w hw ↦ hΘ_eq w (ball_subset_closedBall hw)
    rw [analyticOrderAt_congr hev, Complex.analyticOrderAt_blaschkeProduct u hA hz]
  have hordNat_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt Θ z = A.count z := fun z hz ↦ by
    rw [analyticOrderNatAt, hord_eq z hz, ENat.toNat_natCast]
  have hS_props : ∀ a ∈ S, a ∈ Metric.ball (0 : ℂ) 1 ∧ a ≠ 0 ∧ 0 < analyticOrderNatAt Θ a := by
    intro a ha
    have haA : a ∈ A := Multiset.mem_toFinset.mp ha
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA a haA)
    have ha_pos : 0 < analyticOrderNatAt Θ a := by
      rw [hordNat_eq a ha_ball]
      exact Multiset.count_pos.mpr haA
    have ha_ne0 : a ≠ 0 := fun h0 ↦ by
      subst h0
      exact hΘ0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero ha_pos.ne')
    exact ⟨ha_ball, ha_ne0, ha_pos⟩
  have hS_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ∉ S → Θ z ≠ 0 := by
    intro z hz hzS
    have hcount0 : A.count z = 0 :=
      Multiset.count_eq_zero.mpr (fun hzA ↦ hzS (Multiset.mem_toFinset.mpr hzA))
    have hord0 : analyticOrderAt Θ z = 0 := by
      rw [hord_eq z hz, hcount0, Nat.cast_zero]
    exact (hΘ.analyticOnNhd z (ball_subset_closedBall hz)).analyticOrderAt_eq_zero.mp hord0
  refine ⟨hS_props, hS_ne, ?_⟩
  have hj := jensen_formula_unitDisk hΘ.analyticOnNhd hΘ0
  have hint0 : (∫ t : UnitAddCircle, Real.log ‖Θ (AddCircle.toCircle t : ℂ)‖ ∂μT) = 0 := by
    have hae : (fun t : UnitAddCircle ↦ Real.log ‖Θ (AddCircle.toCircle t : ℂ)‖) =
        fun _ ↦ (0 : ℝ) := by
      funext t
      rw [hΘ.norm_eq_one_on_sphere (AddCircle.toCircle t : ℂ)
        (by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]), Real.log_one]
    rw [hae, integral_zero]
  rw [hint0, add_zero] at hj
  let F : ℂ → ℝ := fun z ↦
    (MeromorphicOn.divisor Θ (Metric.closedBall (0 : ℂ) 1) z : ℝ) * Real.log ‖z‖
  have hsupp : Function.support F ⊆ (S : Set ℂ) := by
    intro z hz
    simp only [F, Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      by_contra hnot
      exact hz.1 (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
    have hz_ne1 : ‖z‖ ≠ 1 := fun h1 ↦ hz.2 (by rw [h1, Real.log_one])
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz_cb) hz_ne1)
    have hdiv : MeromorphicOn.divisor Θ (Metric.closedBall (0 : ℂ) 1) z = (A.count z : ℤ) := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hΘ.analyticOnNhd hz_cb, hord_eq z hz_ball]
      rfl
    have hcount_ne : A.count z ≠ 0 := by
      intro h0
      rw [hdiv, h0, Nat.cast_zero] at hz
      exact hz.1 rfl
    exact Finset.mem_coe.mpr
      (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hcount_ne)))
  have hsum_eq : (∑ᶠ z : ℂ, F z) =
      -∑ a ∈ S, (analyticOrderNatAt Θ a : ℝ) * Real.log (1 / ‖a‖) := by
    rw [finsum_eq_sum_of_support_subset F hsupp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    dsimp only [F]
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := (hS_props a ha).1
    have ha_cb : a ∈ Metric.closedBall (0 : ℂ) 1 := ball_subset_closedBall ha_ball
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hΘ.analyticOnNhd ha_cb,
      hord_eq a ha_ball, hordNat_eq a ha_ball, one_div, Real.log_inv]
    simp
  change Real.log ‖Θ 0‖ = ∑ᶠ z : ℂ, F z at hj
  linarith

/-! ### 5. Appendix A: Disjoint Isolating Zero Disks and Rouché–Jensen Rate Lower Bound -/

/-- **Existence of Pairwise Disjoint Isolating Zero Disks** (Appendix A,
Eqs. (56)–(57)):
For any finite subset $S \subset \mathbb{D} \setminus \{0\}$, multiplicity weights
$m : \mathbb{C} \to \mathbb{N}$, and $\eta > 0$, there exists a uniform radius $\rho > 0$ such
that:
1. For every $a \in S$, $\rho < |a|$ and $|a| + \rho < 1$ (so
   $\overline{\Delta_a} = \overline{B}(a, \rho) \subset \mathbb{D} \setminus \{0\}$).
2. For all $a, b \in S$ with $a \ne b$, the closed disks $\overline{B}(a, \rho)$ and
   $\overline{B}(b, \rho)$ are disjoint.
3. $\sum_{a \in S} m(a) \log \frac{1}{|a|} - \frac{\eta}{2} <
   \sum_{a \in S} m(a) \log \frac{1}{|a| + \rho}$. -/
theorem exists_disjoint_zero_disks (S : Finset ℂ)
    (hS : ∀ a ∈ S, a ∈ Metric.ball (0 : ℂ) 1 ∧ a ≠ 0)
    (m : ℂ → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ,
      0 < ρ ∧
      (∀ a ∈ S, ρ < ‖a‖ ∧ ‖a‖ + ρ < 1) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Metric.closedBall a ρ) (Metric.closedBall b ρ)) ∧
      ∑ a ∈ S, (m a : ℝ) * Real.log (1 / ‖a‖) - η / 2 <
        ∑ a ∈ S, (m a : ℝ) * Real.log (1 / (‖a‖ + ρ)) := by
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a ∈ S, ρ < ‖a‖ ∧ ‖a‖ + ρ < 1 := by
    rw [eventually_all_finset]
    intro a ha
    have ha_lt1 : ‖a‖ < 1 := mem_ball_zero_iff.mp (hS a ha).1
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (hS a ha).2
    filter_upwards [Ioo_mem_nhdsGT (lt_min ha_pos (sub_pos.mpr ha_lt1))] with ρ ⟨_, hρ_hi⟩
    exact ⟨hρ_hi.trans_le (min_le_left _ _), by linarith [hρ_hi.trans_le (min_le_right _ _)]⟩
  have h3 : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Metric.closedBall a ρ) (Metric.closedBall b ρ) := by
    rw [eventually_all_finset]
    intro a _
    rw [eventually_all_finset]
    intro b _
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hne ↦ (hne hab).elim
    · have hd_pos : 0 < dist a b / 3 := div_pos (dist_pos.mpr hab) (by norm_num)
      filter_upwards [Ioo_mem_nhdsGT hd_pos] with ρ ⟨_, hρ_hi⟩ _
      rw [Set.disjoint_left]
      intro z hza hzb
      have htri : dist a b ≤ dist z a + dist z b := dist_triangle_left a b z
      have hza' : dist z a ≤ ρ := mem_closedBall.mp hza
      have hzb' : dist z b ≤ ρ := mem_closedBall.mp hzb
      linarith
  have h4 : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∑ a ∈ S, (m a : ℝ) * Real.log (1 / ‖a‖) - η / 2 <
        ∑ a ∈ S, (m a : ℝ) * Real.log (1 / (‖a‖ + ρ)) := by
    have hcont : ∀ (s : Finset ℂ), (∀ a ∈ s, a ≠ 0) →
        ContinuousAt (fun ρ : ℝ ↦ ∑ a ∈ s, (m a : ℝ) * Real.log (1 / (‖a‖ + ρ))) 0 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0)
      | @insert a s ha ih =>
        intro hs
        simp_rw [Finset.sum_insert ha]
        have ha_ne : ‖a‖ + (0 : ℝ) ≠ 0 := by
          rw [add_zero]; exact norm_ne_zero_iff.mpr (hs a (Finset.mem_insert_self a s))
        have hterm : ContinuousAt
            (fun ρ : ℝ ↦ (m a : ℝ) * Real.log (1 / (‖a‖ + ρ))) 0 := by
          have hdiv : ContinuousAt (fun ρ : ℝ ↦ 1 / (‖a‖ + ρ)) 0 :=
            continuousAt_const.div (continuousAt_const.add continuousAt_id) ha_ne
          have hlog : ContinuousAt Real.log (1 / (‖a‖ + 0)) :=
            Real.continuousAt_log (one_div_ne_zero ha_ne)
          exact continuousAt_const.mul (ContinuousAt.comp (g := Real.log) hlog hdiv)
        exact hterm.add (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    have hlim : Tendsto (fun ρ : ℝ ↦ ∑ a ∈ S, (m a : ℝ) * Real.log (1 / (‖a‖ + ρ)))
        (𝓝[>] 0) (𝓝 (∑ a ∈ S, (m a : ℝ) * Real.log (1 / ‖a‖))) := by
      simpa only [add_zero] using
        (hcont S fun a ha ↦ (hS a ha).2).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ := (h1.and (h2.and (h3.and h4))).exists
  exact ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩

/-- **Rouché–Jensen Rate Lower Bound for Polynomial Approximants** (Appendix A,
Eqs. (53)–(60)):
Let $(\Theta, \vartheta)$ be a real finite Blaschke approximant with
$\Theta(0) = \phi(0) = H(0) / G(0)$, let $Q = T_\vartheta G$ and $D = Q - H$, and let
$B_m \in \mathbb{R}[X]$ be real polynomials with $B_m(0) = 0$ such that
$\|((1 + B_m) H - H) - D\|_2 \to 0$. Then for every $\eta > 0$,
$$\forall^\infty m \in \mathbb{N},\quad \mathcal{R}(S_V, B) - \eta \le
\mathcal{R}(0, \mathtt{realPolyToHardy}(B_m)).$$ -/
theorem rouche_jensen_rate_lower_bound {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B)
    {Θ : ℂ → ℂ} {ϑ : LinfT} (hΘ : IsRealFiniteBlaschkeApprox Θ ϑ)
    (hΘ0_eq : Θ 0 = (TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
      (TauCeti.hardyBasis 0)).diskFunction 0)
    {B_poly : ℕ → ℝ[X]} (hB0 : ∀ m : ℕ, (B_poly m).eval 0 = 0)
    (hB_tendsto : Tendsto (fun m : ℕ ↦
      ‖(filterHardyProduct S_Z hPW (realPolyToHardy (B_poly m))
          (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m)) -
        noiseOuterFactor S_Z hPW) -
        (TauCeti.toeplitz ϑ (outputOuterFactor S_Z hPW S_V B hAdm) -
          noiseOuterFactor S_Z hPW)‖)
      atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      rateFunctional S_Z S_V B - η ≤ filterOnlyRate (realPolyToHardy (B_poly m)) := by
  let G := outputOuterFactor S_Z hPW S_V B hAdm
  let H := noiseOuterFactor S_Z hPW
  let φ := schurRatio S_Z hPW S_V B hAdm
  let Q := TauCeti.toeplitz ϑ G
  let D := Q - H
  let E : ℕ → TauCeti.HardySpace := fun m ↦
    (filterHardyProduct S_Z hPW (realPolyToHardy (B_poly m))
      (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m)) - H) - D
  let U : ℕ → ℂ → ℂ := fun m z ↦ 1 + (realPolyToHardy (B_poly m)).diskFunction z
  let g : ℂ → ℂ := fun z ↦ Θ z * (G.diskFunction z / H.diskFunction z)
  have hH_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, H.diskFunction z ≠ 0 :=
    fun _ hz ↦ diskFunction_szegoOuter_ne_zero hPW hz
  have hG_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, G.diskFunction z ≠ 0 :=
    fun _ hz ↦ diskFunction_szegoOuter_ne_zero (satisfiesPaleyWiener_outputSDF hPW hAdm) hz
  have hH_ana : AnalyticOnNhd ℂ H.diskFunction (Metric.ball (0 : ℂ) 1) :=
    H.differentiableOn_diskFunction.analyticOnNhd isOpen_ball
  have hG_ana : AnalyticOnNhd ℂ G.diskFunction (Metric.ball (0 : ℂ) 1) :=
    G.differentiableOn_diskFunction.analyticOnNhd isOpen_ball
  have hGH_ana : AnalyticOnNhd ℂ (fun z ↦ G.diskFunction z / H.diskFunction z)
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hG_ana z hz).div (hH_ana z hz) (hH_ne z hz)
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hΘ.analyticOnNhd z (ball_subset_closedBall hz)).mul (hGH_ana z hz)
  have hU_ana (m : ℕ) : AnalyticOnNhd ℂ (U m) Set.univ := by
    have hEq : U m = fun z : ℂ ↦ 1 + Polynomial.aeval z (B_poly m) := by
      funext z; simp [U]
    rw [hEq]
    have hpoly : Differentiable ℂ (fun z : ℂ ↦ (1 : ℂ) + Polynomial.aeval z (B_poly m)) := by
      have hp : Differentiable ℂ (fun z : ℂ ↦ (Polynomial.aeval z (B_poly m) : ℂ)) := by
        simpa using ((B_poly m).map (algebraMap ℝ ℂ)).differentiable
      exact (differentiable_const (1 : ℂ)).add hp
    exact hpoly.differentiableOn.analyticOnNhd isOpen_univ
  have hU0 (m : ℕ) : U m 0 = 1 := by
    dsimp only [U]
    rw [diskFunction_realPolyToHardy, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hB0 m, map_zero, add_zero]
  have hU_sub_g (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      U m z - g z = (E m).diskFunction z / H.diskFunction z := by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hB_filt := isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m)
    dsimp only [E, D, Q, U, g]
    rw [TauCeti.HardySpace.diskFunction_sub _ _ hz',
      TauCeti.HardySpace.diskFunction_sub _ _ hz',
      TauCeti.HardySpace.diskFunction_sub _ _ hz',
      diskFunction_filterHardyProduct hPW hB_filt z hz,
      hΘ.diskFunction_toeplitz_apply G hz]
    field_simp [hH_ne z hz]
    ring
  have hunif_K : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
      TendstoUniformlyOn U g atTop K := by
    intro K hK_comp hK_sub
    have hcont_inv : ContinuousOn
        (fun z : ℂ ↦ (‖H.diskFunction z‖ * Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) K := by
      refine ContinuousOn.inv₀ ?_ fun z hz ↦
        mul_ne_zero (norm_ne_zero_iff.mpr (hH_ne z (hK_sub hz)))
          (Real.sqrt_ne_zero'.mpr (by
            have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz)
            nlinarith [norm_nonneg z]))
      exact (H.differentiableOn_diskFunction.continuousOn.mono hK_sub).norm.mul
        ((continuous_const.sub (continuous_norm.pow 2)).sqrt.continuousOn)
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hcont_inv
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hlim_CE : Tendsto (fun m : ℕ ↦ (C + 1) * ‖E m‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hB_tendsto.const_mul (C + 1)
    filter_upwards [hlim_CE.eventually (gt_mem_nhds hδ)] with m hm z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hK_sub hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    rw [dist_eq_norm', hU_sub_g m hz_ball, norm_div]
    have hEd : ‖(E m).diskFunction z‖ ≤ ‖E m‖ / Real.sqrt (1 - ‖z‖ ^ 2) :=
      (E m).norm_diskFunction_le hz1
    have hH_pos : 0 < ‖H.diskFunction z‖ := norm_pos_iff.mpr (hH_ne z hz_ball)
    have hsq_pos : 0 < Real.sqrt (1 - ‖z‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z])
    have hinv_le : (‖H.diskFunction z‖ * Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ≤ C := by
      have h1 := hC z hz
      rwa [Real.norm_of_nonneg (by positivity)] at h1
    calc ‖(E m).diskFunction z‖ / ‖H.diskFunction z‖
        ≤ (‖E m‖ / Real.sqrt (1 - ‖z‖ ^ 2)) / ‖H.diskFunction z‖ :=
          div_le_div_of_nonneg_right hEd hH_pos.le
      _ = (‖H.diskFunction z‖ * Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ * ‖E m‖ := by
          rw [div_div, mul_comm (Real.sqrt _), div_eq_inv_mul]
      _ ≤ (C + 1) * ‖E m‖ :=
          mul_le_mul_of_nonneg_right (hinv_le.trans (by linarith)) (norm_nonneg _)
      _ < δ := hm
  have hφ0_pos : 0 < ((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0).re :=
    re_diskFunction_schurRatio_zero_pos hPW hAdm
  have hφ0_im : ((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0).im = 0 :=
    im_diskFunction_schurRatio_zero hPW hAdm
  have hΘ0_norm : ‖Θ 0‖ = ((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0).re := by
    rw [hΘ0_eq]
    have hre : (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0 =
        (((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0).re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im
        ((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0)]
      rw [hφ0_im, Complex.ofReal_zero, zero_mul, add_zero]
    conv_lhs => rw [hre]
    exact Complex.norm_of_nonneg hφ0_pos.le
  have hΘ0_ne : Θ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hΘ0_norm]; exact hφ0_pos.ne')
  obtain ⟨u, A, hA, hΘ_eq⟩ := hΘ.exists_blaschkeProduct
  let S : Finset ℂ := A.toFinset
  obtain ⟨hS_props, hS_ne, hS_sum⟩ :=
    sum_analyticOrderNatAt_log_inv_eq_of_blaschke hΘ hΘ0_ne hA hΘ_eq
  have hR_eq : rateFunctional S_Z S_V B =
      ∑ a ∈ S, (analyticOrderNatAt Θ a : ℝ) * Real.log (1 / ‖a‖) := by
    rw [hS_sum, hΘ0_norm, rateFunctional_eq_neg_log_schurRatio_zero hPW hAdm]
  have hg_zero_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 0 ↔ Θ z = 0 := fun z hz ↦ by
    dsimp only [g]
    rw [mul_eq_zero]
    exact or_iff_left (div_ne_zero (hG_ne z hz) (hH_ne z hz))
  have hg_ord : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt g z = analyticOrderNatAt Θ z := fun z hz ↦ by
    have h1 : AnalyticAt ℂ Θ z := hΘ.analyticOnNhd z (ball_subset_closedBall hz)
    have h2 : AnalyticAt ℂ (fun w ↦ G.diskFunction w / H.diskFunction w) z := hGH_ana z hz
    have h2_ne : G.diskFunction z / H.diskFunction z ≠ 0 :=
      div_ne_zero (hG_ne z hz) (hH_ne z hz)
    have hord : analyticOrderAt g z = analyticOrderAt Θ z := by
      change analyticOrderAt (Θ * fun w ↦ G.diskFunction w / H.diskFunction w) z = _
      rw [analyticOrderAt_mul h1 h2, h2.analyticOrderAt_eq_zero.mpr h2_ne, add_zero]
    rw [analyticOrderNatAt, analyticOrderNatAt, hord]
  obtain ⟨ρ, hρ_pos, hρ_ball, hρ_disj, hρ_sum⟩ :=
    exists_disjoint_zero_disks S (fun a ha ↦ ⟨(hS_props a ha).1, (hS_props a ha).2.1⟩)
      (analyticOrderNatAt Θ) hη
  have hρ_cb_sub : ∀ a ∈ S, Metric.closedBall a ρ ⊆ Metric.ball (0 : ℂ) 1 := fun a ha z hz ↦ by
    rw [mem_ball_zero_iff]
    have h1 : ‖z‖ ≤ ‖a‖ + ρ := by
      calc ‖z‖ ≤ ‖a‖ + ‖z - a‖ := norm_le_norm_add_norm_sub' z a
        _ ≤ ‖a‖ + ρ := add_le_add_right (mem_closedBall_iff_norm.mp hz) ‖a‖
    exact h1.trans_lt (hρ_ball a ha).2
  have hg_only_zero : ∀ a ∈ S, ∀ z ∈ Metric.closedBall a ρ, z ≠ a → g z ≠ 0 := by
    intro a ha z hz hza hgz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hρ_cb_sub a ha hz
    have hΘz : Θ z = 0 := (hg_zero_iff z hz_ball).mp hgz
    have hzS : z ∈ S := by
      by_contra hnot
      exact hS_ne z hz_ball hnot hΘz
    exact Disjoint.ne_of_mem (hρ_disj a ha z hzS hza.symm) hz
      (mem_closedBall_self hρ_pos.le) rfl
  have hg_finsum_ball : ∀ a ∈ S,
      (∑ᶠ z ∈ Metric.ball a ρ, analyticOrderNatAt g z) = analyticOrderNatAt Θ a := by
    intro a ha
    have ha_mem : (({a} : Finset ℂ) : Set ℂ) ⊆ Metric.ball a ρ := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_singleton] at hz
      subst hz
      exact mem_ball_self hρ_pos
    have hsupp : Metric.ball a ρ ∩ Function.support (analyticOrderNatAt g) ⊆
        (({a} : Finset ℂ) : Set ℂ) := by
      intro z ⟨hz_b, hz_s⟩
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra hza
      exact hg_only_zero a ha z (ball_subset_closedBall hz_b) hza
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero hz_s)
    rw [finsum_mem_eq_sum_of_subset _ hsupp ha_mem, Finset.sum_singleton,
      hg_ord a (hS_props a ha).1]
  have hrouche_ev : ∀ᶠ m : ℕ in atTop,
      ∀ a ∈ S, ∀ z ∈ Metric.sphere a ρ, ‖g z - U m z‖ < ‖g z‖ := by
    rw [eventually_all_finset]
    intro a ha
    have hsph_comp : IsCompact (Metric.sphere a ρ) := isCompact_sphere a ρ
    have hsph_sub : Metric.sphere a ρ ⊆ Metric.ball (0 : ℂ) 1 :=
      sphere_subset_closedBall.trans (hρ_cb_sub a ha)
    have hsph_ne : (Metric.sphere a ρ).Nonempty :=
      ⟨a + (ρ : ℂ), by simp [mem_sphere_iff_norm, abs_of_pos hρ_pos]⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hsph_comp.exists_isMinOn hsph_ne
      ((hg_ana.continuousOn.mono hsph_sub).norm)
    have hz₀_ne : z₀ ≠ a := by
      intro hEq
      have := mem_sphere.mp hz₀_mem
      rw [hEq, dist_self] at this
      linarith
    have hd_pos : 0 < ‖g z₀‖ :=
      norm_pos_iff.mpr (hg_only_zero a ha z₀ (sphere_subset_closedBall hz₀_mem) hz₀_ne)
    have hunif_a := hunif_K hsph_comp hsph_sub
    rw [Metric.tendstoUniformlyOn_iff] at hunif_a
    filter_upwards [hunif_a ‖g z₀‖ hd_pos] with m hm z hz
    have h1 : ‖g z - U m z‖ < ‖g z₀‖ := by simpa [dist_eq_norm] using hm z hz
    exact h1.trans_le (hz₀_min hz)
  filter_upwards [hrouche_ev] with m hm
  have hUm_cb : AnalyticOnNhd ℂ (U m) (Metric.closedBall (0 : ℂ) 1) :=
    (hU_ana m).mono (subset_univ _)
  have hUm0_ne : U m 0 ≠ 0 := by rw [hU0 m]; exact one_ne_zero
  have hex_Za (a : ℂ) (ha : a ∈ S) :
      ∃ Za : Finset ℂ,
        (∀ z, z ∈ Za ↔ z ∈ Metric.ball a ρ ∧ U m z = 0) ∧
        (∑ z ∈ Za, analyticOrderNatAt (U m) z) = analyticOrderNatAt Θ a := by
    have hUm_a : AnalyticOnNhd ℂ (U m) (Metric.closedBall a ρ) :=
      (hU_ana m).mono (subset_univ _)
    have hpt : a + (ρ : ℂ) ∈ Metric.sphere a ρ := by
      simp [mem_sphere_iff_norm, abs_of_pos hρ_pos]
    have hUm_pt_ne : U m (a + (ρ : ℂ)) ≠ 0 := by
      intro h0
      have hlt := hm a ha (a + (ρ : ℂ)) hpt
      rw [h0, sub_zero] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨Za, hZa_mem, hZa_sum⟩ :=
      hUm_a.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        (sphere_subset_closedBall hpt) hUm_pt_ne
    have hrouche := TauCeti.rouche (hg_ana.mono (hρ_cb_sub a ha)) hUm_a (hm a ha)
    rw [← hrouche, hg_finsum_ball a ha] at hZa_sum
    exact ⟨Za, hZa_mem, hZa_sum.symm⟩
  classical
  let Za : ℂ → Finset ℂ := fun a ↦ if ha : a ∈ S then (hex_Za a ha).choose else ∅
  have hZa_mem (a : ℂ) (ha : a ∈ S) (z : ℂ) :
      z ∈ Za a ↔ z ∈ Metric.ball a ρ ∧ U m z = 0 := by
    dsimp only [Za]
    split_ifs
    exact (hex_Za a ha).choose_spec.1 z
  have hZa_sum (a : ℂ) (ha : a ∈ S) :
      (∑ z ∈ Za a, analyticOrderNatAt (U m) z) = analyticOrderNatAt Θ a := by
    dsimp only [Za]
    split_ifs
    exact (hex_Za a ha).choose_spec.2
  have hZa_disj : (S : Set ℂ).PairwiseDisjoint Za := by
    intro a ha b hb hab
    change Disjoint (Za a) (Za b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    have hz1 : z ∈ Metric.closedBall a ρ :=
      ball_subset_closedBall ((hZa_mem a ha z).mp hza).1
    have hz2 : z ∈ Metric.closedBall b ρ :=
      ball_subset_closedBall ((hZa_mem b hb z).mp hzb).1
    exact Disjoint.ne_of_mem (hρ_disj a ha b hb hab) hz1 hz2 rfl
  let Z : Finset ℂ := S.biUnion Za
  have hZ_sub : ∀ u ∈ Z, u ∈ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu
    exact hρ_cb_sub a ha (ball_subset_closedBall ((hZa_mem a ha u).mp hua).1)
  have hjensen := jensen_lower_bound_unitDisk hUm_cb hUm0_ne Z hZ_sub
  rw [hU0 m, norm_one, Real.log_one, zero_add] at hjensen
  have hrate_eq : (∫ t : UnitAddCircle, Real.log ‖U m (AddCircle.toCircle t : ℂ)‖ ∂μT) =
      filterOnlyRate (realPolyToHardy (B_poly m)) := by
    rw [filterOnlyRate_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_coe_realPolyToHardy (B_poly m)] with t ht
    dsimp only [U]
    rw [diskFunction_realPolyToHardy, ht]
  rw [hrate_eq, Finset.sum_biUnion hZa_disj] at hjensen
  have hsum_ge : ∑ a ∈ S, (analyticOrderNatAt Θ a : ℝ) * Real.log (1 / (‖a‖ + ρ)) ≤
      ∑ a ∈ S, ∑ u ∈ Za a, (analyticOrderNatAt (U m) u : ℝ) * Real.log (1 / ‖u‖) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [← hZa_sum a ha, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hu_ball : u ∈ Metric.ball a ρ := ((hZa_mem a ha u).mp hu).1
    have hu_dist : ‖u - a‖ < ρ := mem_ball_iff_norm.mp hu_ball
    have hu_pos : 0 < ‖u‖ := by
      have h1 : ‖a‖ ≤ ‖u‖ + ‖a - u‖ := norm_le_norm_add_norm_sub' a u
      rw [norm_sub_rev] at h1
      linarith [(hρ_ball a ha).1]
    have hu_le : ‖u‖ ≤ ‖a‖ + ρ := by
      calc ‖u‖ ≤ ‖a‖ + ‖u - a‖ := norm_le_norm_add_norm_sub' u a
        _ ≤ ‖a‖ + ρ := add_le_add_right hu_dist.le ‖a‖
    refine Real.log_le_log (one_div_pos.mpr (by positivity)) ?_
    exact one_div_le_one_div_of_le hu_pos hu_le
  linarith

/-! ### 6. Section 3 Theorem 3.2 (`theorem:pw-counterpart`): Paley–Wiener Component Removal -/

/-- **Section 3, Theorem 3.2** (Eq. (47), Section 3 & Appendix A):
Assume $S_Z \in L^1(\mathbb{T})$ is a noise SDF satisfying the Paley–Wiener condition
(Eq. (2)), and let $(S_V, B)$ be an admissible pair with power
$q = \mathcal{P}(S_V, B)$ and rate $R = \mathcal{R}(S_V, B)$. Then for every
$\varepsilon, \eta > 0$, there exists a real strictly causal polynomial
$p \in \mathbb{R}[X]$ ($p(0) = 0$) such that
$$\mathcal{P}(0, \mathtt{realPolyToHardy}(p)) \le \mathcal{P}(S_V, B) + \varepsilon
\qquad\text{and}\qquad
\mathcal{R}(0, \mathtt{realPolyToHardy}(p)) \ge \mathcal{R}(S_V, B) - \eta.$$ -/
theorem pw_counterpart {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ p : ℝ[X],
      p.eval 0 = 0 ∧
      IsRealStrictlyCausalFilter S_Z (realPolyToHardy p) ∧
      filterOnlyPower S_Z (realPolyToHardy p) ≤ powerFunctional S_Z S_V B + ε ∧
      rateFunctional S_Z S_V B - η ≤ filterOnlyRate (realPolyToHardy p) := by
  have hR_nn : 0 ≤ rateFunctional S_Z S_V B := rateFunctional_nonneg hPW hAdm
  rcases eq_or_lt_of_le hR_nn with hR0 | _
  · refine ⟨0, Polynomial.eval_zero,
      isRealStrictlyCausalFilter_realPolyToHardy hPW.1 Polynomial.eval_zero, ?_, ?_⟩
    · have h0 : realPolyToHardy 0 = 0 := by simp [realPolyToHardy_def]
      rw [h0, filterOnlyPower_zero]
      linarith [powerFunctional_nonneg (B := B) hSD.2.1 hAdm.1.2.1]
    · have h0 : realPolyToHardy 0 = 0 := by simp [realPolyToHardy_def]
      rw [h0, filterOnlyRate_zero, ← hR0]
      linarith
  · let G := outputOuterFactor S_Z hPW S_V B hAdm
    let H := noiseOuterFactor S_Z hPW
    obtain ⟨Θ, ϑ, hΘ, hΘ0, _, _, hQ_real, _, hQ0, hQ_lim⟩ :=
      exists_inner_approx_sequence hSD hPW hAdm
    have hev_Q : ∀ᶠ n : ℕ in atTop,
        ‖TauCeti.toeplitz (ϑ n) G - H‖ ^ 2 < powerFunctional S_Z S_V B + ε / 2 :=
      hQ_lim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨n₀, hn₀⟩ := hev_Q.exists
    let Q₀ := TauCeti.toeplitz (ϑ n₀) G
    let D := Q₀ - H
    have hD0 : D.diskFunction 0 = 0 := by
      rw [TauCeti.HardySpace.diskFunction_sub _ _ (by simp), hQ0 n₀, sub_self]
    let K := TauCeti.hardyBackwardShift D
    have hD_eq_SK : D = TauCeti.hardyShift K :=
      (diskFunction_zero_eq_zero_iff_eq_hardyShift_hardyBackwardShift D).mp hD0
    have hD_real : HasRealTaylorCoeffs D :=
      (hQ_real n₀).sub (hasRealTaylorCoeffs_noiseOuterFactor hSD hPW)
    have hK_real : HasRealTaylorCoeffs K := hD_real.hardyBackwardShift
    obtain ⟨p, hB0, hB_tendsto⟩ := exists_real_poly_mul_outer_tendsto hSD hPW hK_real
    let B_poly : ℕ → ℝ[X] := fun m ↦ Polynomial.X * p m
    have hB_tendsto' : Tendsto (fun m : ℕ ↦
        ‖(filterHardyProduct S_Z hPW (realPolyToHardy (B_poly m))
            (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m)) - H) - D‖)
        atTop (𝓝 0) := by
      simpa only [← hD_eq_SK] using hB_tendsto
    have hpow_tendsto : Tendsto (fun m : ℕ ↦ filterOnlyPower S_Z (realPolyToHardy (B_poly m)))
        atTop (𝓝 (‖D‖ ^ 2)) := by
      have h1 : Tendsto (fun m : ℕ ↦
          filterHardyProduct S_Z hPW (realPolyToHardy (B_poly m))
            (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m)) - H)
          atTop (𝓝 D) :=
        tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hB_tendsto')
      refine ((h1.norm).pow 2).congr fun m ↦ ?_
      exact norm_sq_filterHardyProduct_sub_noiseOuterFactor hPW
        (isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m))
    have hev_pow : ∀ᶠ m : ℕ in atTop,
        filterOnlyPower S_Z (realPolyToHardy (B_poly m)) ≤ powerFunctional S_Z S_V B + ε := by
      filter_upwards [hpow_tendsto.eventually
        (gt_mem_nhds (by linarith : ‖D‖ ^ 2 < powerFunctional S_Z S_V B + ε))] with m hm
      exact hm.le
    have hev_rate : ∀ᶠ m : ℕ in atTop,
        rateFunctional S_Z S_V B - η ≤ filterOnlyRate (realPolyToHardy (B_poly m)) :=
      rouche_jensen_rate_lower_bound hPW hAdm (hΘ n₀) (hΘ0 n₀) hB0 hB_tendsto' hη
    obtain ⟨m, hm_pow, hm_rate⟩ := (hev_pow.and hev_rate).exists
    exact ⟨B_poly m, hB0 m,
      isRealStrictlyCausalFilter_realPolyToHardy hPW.1 (hB0 m), hm_pow, hm_rate⟩

end Papers.arxiv_2609_15977

end
