module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pauliina Ilmonen, Milla Laurikkala, Enrica
   Pirozzi, Luigia Caputo, Lauri Viitasaari, "Parameter estimation in generalized fractional
   neuronal models", arXiv:2606.09328 (v1), https://arxiv.org/abs/2606.09328. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Basic
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Convolution
public import PaperLib.Analysis.FractionalCalculus.MittagLefflerSensitivity
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2606_09328.Consistency
public import Papers.arxiv_2606_09328.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Latent Noise Reconstruction Error Bounds and Two-Step Plug-in Consistency

Formalizes Section 2 (Theorem 2.4, `manuscript-final.tex:372-379`) of Ilmonen, Laurikkala, Pirozzi,
Caputo, and Viitasaari, *Parameter estimation in generalized fractional neuronal models*
(`arXiv:2606.09328v1`):

1. **Exact error decompositions (Eq. (2.15))**: algebraic decompositions of both the
   drift-compensated noise estimator `hatEtaCorrected` and the paper's proxy `hatEtaProxy` on
   `(0, T]` into the Mittag-Leffler eigenmode discrepancy, the drift-mismatch convolution term,
   and the fractional-order perturbation
   $(D_{0^+, \mathrm{MC}}^{\hat\alpha} - D_{0^+, \mathrm{MC}}^\alpha) f(t)$
   of the forced convolution $f = \mathcal{K}_{\alpha, A} \eta$.
2. **Mittag-Leffler eigenmode four-term bound ($J_1 + J_2 + J_3 + J_4$)**: uniform bound
   $\lvert A t^{\alpha - \hat\alpha} E_{\alpha, \alpha + 1 - \hat\alpha}(A t^\alpha)
   - \hat A E_{\hat\alpha}(\hat A t^{\hat\alpha}) \rvert \le C ((1 + \log T)
   \lvert \alpha - \hat\alpha \rvert + \lvert A - \hat A \rvert)$ on $t \in [1, T]$ in the
   dissipative regime $A, \hat A \le A_0 < 0$.
3. **Uniform noise reconstruction error bound (Theorem 2.4)**:
   quantitative supremum bound on $[1, T]$ for `hatEtaCorrected` (with constant independent of $T$,
   $\eta$, $\hat\alpha$, $\hat A$, and $t$), together with the companion bound for `hatEtaProxy`
   and a compiling counterexample (`η(0) = 0`) showing that the literal bound without the
   drift-compensation term $-\hat A \tilde V_t$ fails when $A \ne 0$ and $\eta \ne 0$.
4. **Two-step plug-in consistency**: combining Theorem 2.3 (`tendsto_hatAlpha_nhdsWithin_zero`,
   `tendsto_hatA_nhdsWithin_zero`) with Theorem 2.4 proves uniform convergence of
   `hatEtaCorrected (hatAlpha V δ) (hatA V δ) V` to $\eta$ on $[1, T]$ as $\delta \to 0^+$
   both pathwise and on the canonical fractional-Brownian neuronal realization.

## Main declarations

* `Papers.arxiv_2606_09328.hatEtaCorrected_sub_eq`,
  `Papers.arxiv_2606_09328.hatEtaProxy_sub_eq`: exact error decompositions (Eq. (2.15)).
* `Papers.arxiv_2606_09328.mittagLeffler_eigenmode_diff_eq`,
  `Papers.arxiv_2606_09328.exists_abs_mittagLeffler_eigenmode_diff_le`: $J_1 + J_2 + J_3 + J_4$
  eigenmode decomposition and uniform bound on $[1, T]$.
* `Papers.arxiv_2606_09328.norm_hatEtaCorrected_sub_le`,
  `Papers.arxiv_2606_09328.norm_hatEtaProxy_sub_le`: Theorem 2.4 uniform noise reconstruction
  error bounds on $[1, T]$.
* `Papers.arxiv_2606_09328.hatEtaProxy_erratum_counterexample`: counterexample (satisfying
  `η 0 = 0`) to the literal drift-uncompensated proxy bound when $A \ne 0$.
* `Papers.arxiv_2606_09328.twoStep_noiseRecovery_consistency`,
  `Papers.arxiv_2606_09328.fbm_twoStep_noiseRecovery_consistency`: two-step small-time plug-in
  consistency of latent noise reconstruction on $[1, T]$.

## Source correspondence

* `manuscript-final.tex` (`arXiv:2606.09328v1`):
  - Eq. (2.15) (`manuscript-final.tex:386-394`): `hatEtaCorrected_sub_eq`, `hatEtaProxy_sub_eq`.
  - Eigenmode decomposition $J_1 + J_2 + J_3 + J_4$ (`manuscript-final.tex:430-484`):
    `mittagLeffler_eigenmode_diff_eq`, `exists_abs_mittagLeffler_eigenmode_diff_le`.
  - Theorem 2.4 (`manuscript-final.tex:372-389`): `norm_hatEtaCorrected_sub_le`,
    `norm_hatEtaProxy_sub_le`, `hatEtaProxy_erratum_counterexample`,
    `twoStep_noiseRecovery_consistency`, `fbm_twoStep_noiseRecovery_consistency`.

## Formalization Notes

* In Eq. (2.15) and Theorem 2.4 (`manuscript-final.tex:372-389`), omitting the
  drift term $-\hat A \tilde V_t$ from `hatEtaProxy` leaves an uncancelled
  $A (\mathcal{K}_{\alpha, A} \eta)(t)$ residual (`hatEtaProxy_sub_eq`,
  `hatEtaProxy_erratum_counterexample`). Subtracting $\hat A \tilde V_t$ (`hatEtaCorrected`)
  cancels this drift up to $(A - \hat A)(\mathcal{K}_{\alpha, A} \eta)(t)$, yielding the clean
  uniform bound `norm_hatEtaCorrected_sub_le` in the local estimation regime
  $\hat\alpha \in [\alpha_0, \alpha_1] \subset (0, H)$, $\hat A \le A_0 < 0$,
  $\lvert A - \hat A \rvert \le 1$, $\lvert \hat\alpha - \alpha \rvert \log T \le 1$.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2606_09328

/-! ### 1. Exact Noise Reconstruction Error Decompositions -/

section ErrorDecomposition

private lemma integrableOn_marchaud_mittagLefflerOne_rpow {μ α A t : ℝ} (hμ1 : μ < 1)
    (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) •
      (Real.mittagLefflerOne α (A * t ^ α) - Real.mittagLefflerOne α (A * s ^ α))) (Ioo 0 t) := by
  let E : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (A * s ^ α)
  have hcont : ContinuousOn E (Icc 0 t) :=
    (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  have hder : ∀ x ∈ Icc (t / 2) t,
      HasDerivAt E (A * x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) x := fun x hx ↦
    Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A (by linarith [hx.1])
  have hder_cont : ContinuousOn
      (fun x ↦ A * x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) (Icc (t / 2) t) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id (s := Icc (t / 2) t))
      fun x hx ↦ Or.inl (by change x ≠ 0; linarith [hx.1]))).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hder_cont
  let L : ℝ := max L₀ 0
  have hE_lip : ∀ s ∈ Ico (t / 2) t, ‖E t - E s‖ ≤ L * (t - s) := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := L) (f := E)
      (s := Icc (t / 2) t) (fun x hx ↦ (hder x hx).differentiableAt)
      (fun x hx ↦ by rw [(hder x hx).deriv]; exact (hL₀ x hx).trans (le_max_left L₀ 0))
      (convex_Icc (t / 2) t) ⟨hs.1, hs.2.le⟩ ⟨(half_lt_self ht).le, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)] at hmvt
  have hmid : t / 2 < t := half_lt_self ht
  rw [(Ioo_union_Ico_eq_Ioo (half_pos ht) hmid.le).symm]
  refine IntegrableOn.union ((ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self) ?_
  · refine (ContinuousOn.rpow_const
      ((continuousOn_const (s := Icc 0 (t / 2))).sub continuousOn_id) fun s hs ↦ Or.inl ?_).smul
      (continuousOn_const.sub (hcont.mono (Icc_subset_Icc_right hmid.le)))
    change t - s ≠ 0; linarith [hs.2]
  · have hrpow : IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (-μ)) (Ico (t / 2) t) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 (t - t / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-μ)) (Ioo (t / 2) t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hmid.le).mp
          (by simpa [sub_self] using (h0.comp_sub_left t).symm)
      exact ((integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr h1).const_mul L
    have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - μ) • (E t - E s))
        (volume.restrict (Ioo (t / 2) t)) :=
      ((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo (t / 2) t)).sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).smul
        (continuousOn_const.sub (hcont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)))
        |>.aestronglyMeasurable measurableSet_Ioo
    refine hrpow.mono' (hmeas.mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
    calc (t - s) ^ (-1 - μ) * ‖E t - E s‖ ≤ (t - s) ^ (-1 - μ) * (L * (t - s)) :=
          mul_le_mul_of_nonneg_left (hE_lip s hs) (Real.rpow_nonneg hts.le _)
      _ = L * ((t - s) ^ (-1 - μ) * (t - s) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = L * (t - s) ^ (-μ) := by rw [← Real.rpow_add hts]; congr 2; ring

private lemma holderOnWith_clamp_right {T : ℝ} {C : ℝ≥0} {γ : ℝ≥0} {η : ℝ → ℝ}
    (hT : 0 ≤ T) (hη : HolderOnWith C γ η (Icc 0 T)) :
    HolderOnWith C γ (fun s ↦ η (min T s)) (Icc 0 (T + 1)) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hx_mem : min T x ∈ Icc 0 T := ⟨le_min hT hx.1, min_le_left _ _⟩
  have hy_mem : min T y ∈ Icc 0 T := ⟨le_min hT hy.1, min_le_left _ _⟩
  refine (hη.dist_le hx_mem hy_mem).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine Real.rpow_le_rpow dist_nonneg ?_ γ.coe_nonneg
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total T x with hTx | hxT <;> rcases le_total T y with hTy | hyT
  · simp [min_eq_left hTx, min_eq_left hTy]
  · rw [min_eq_left hTx, min_eq_right hyT]
    constructor <;> linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]
  · rw [min_eq_right hxT, min_eq_left hTy]
    constructor <;> linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]
  · rw [min_eq_right hxT, min_eq_right hyT]
    exact ⟨neg_abs_le _, le_abs_self _⟩

/-- **Exact noise-recovery error identity for `hatEtaCorrected`** (Eq. (2.15) with drift
compensation): for `0 < α < H ≤ 1`, `0 < αHat < H`, `A < 0`, `η 0 = 0`, and
`HolderOnWith Cη H η (Icc 0 T)`, on `(0, T]` the error `hatEtaCorrected αHat AHat V t - η t` splits
into the Mittag-Leffler eigenmode discrepancy, the drift-mismatch convolution term
`(A - AHat) * mittagLefflerConv α A η t`, and the fractional-order perturbation of
`mittagLefflerConv α A η`. -/
theorem hatEtaCorrected_sub_eq {α A αHat T : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hαHat0 : 0 < αHat) (hαHatH : αHat < (H : ℝ)) (hη0 : η 0 = 0)
    (hη : HolderOnWith Cη H η (Icc 0 T)) (AHat : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t =
      (A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
          AHat * Real.mittagLefflerOne α (A * t ^ α)) +
        (A - AHat) * mittagLefflerConv α A η t +
        (marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η) t -
          marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t) := by
  have hα1 : α < 1 := lt_of_lt_of_le hαH hH1
  have hαHat1 : αHat < 1 := lt_of_lt_of_le hαHatH hH1
  have hH0 : 0 < (H : ℝ) := lt_trans hα0 hαH
  have hT0 : 0 ≤ T := ht.1.le.trans ht.2
  let η₁ : ℝ → ℝ := fun s ↦ η (min T s)
  have hη₁ : HolderOnWith Cη H η₁ (Icc 0 (T + 1)) := holderOnWith_clamp_right hT0 hη
  have hη₁0 : η₁ 0 = 0 := by simp [η₁, min_eq_right hT0, hη0]
  have hη_eq : EqOn η₁ η (Icc 0 t) := fun s hs ↦ by
    dsimp only [η₁]; rw [min_eq_right (hs.2.trans ht.2)]
  have hconv_eq : EqOn (mittagLefflerConv α A η₁) (mittagLefflerConv α A η) (Icc 0 t) :=
    fun u hu ↦ by
      rw [mittagLefflerConv_def, mittagLefflerConv_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hη_eq ⟨hs.1.le, hs.2.le.trans hu.2⟩]
  have hstate_eq :
      EqOn (fractionalNeuronalState α A η₁) (fractionalNeuronalState α A η) (Icc 0 t) :=
    fun u hu ↦ by
      rw [fractionalNeuronalState_of_nonneg hα0 hu.1, fractionalNeuronalState_of_nonneg hα0 hu.1,
        hconv_eq hu]
  have hconv_hol := holderOnWith_mittagLefflerConv_of_neg (A := A) hα0 hα1 hA hH0 hη₁0 hη₁
  have hconv_int := integrableOn_marchaud_of_holderOnWith (μ := αHat) hH0 hαHatH ht.1.le
    (hconv_hol.mono (Icc_subset_Icc_right (by linarith [ht.2])))
  have hml_int := integrableOn_marchaud_mittagLefflerOne_rpow (A := A) hαHat1 hα0 ht.1
  have ht_open : t ∈ Ioo 0 (T + 1) := ⟨ht.1, by linarith [ht.2]⟩
  have hmc_split : marchaudCaputoDeriv αHat 0 (fractionalNeuronalState α A η₁) t =
      A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) +
        marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η₁) t := by
    have heq : EqOn (fractionalNeuronalState α A η₁)
        ((fun s ↦ Real.mittagLefflerOne α (A * s ^ α)) + mittagLefflerConv α A η₁) (Icc 0 t) :=
      fun s hs ↦ fractionalNeuronalState_of_nonneg hα0 hs.1 A η₁
    rw [marchaudCaputoDeriv_congr heq, marchaudCaputoDeriv_add hml_int hconv_int,
      marchaudCaputoDeriv_mittagLefflerOne_rpow hαHat1 hα0 A ht.1]
  have hode_conv := marchaudCaputoDeriv_mittagLefflerConv (A := A) hα0 hαH hH1 hη₁ ht_open
  have hdir := hatEtaCorrected_fractionalNeuronalState_eq_direct hα0 hαH hH1 hA hαHat0 hαHatH
    hη₁0 hη₁ AHat ht_open
  have hhat_eq : hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t =
      hatEtaCorrected αHat AHat (fractionalNeuronalState α A η₁) t := by
    rw [hatEtaCorrected_def, hatEtaCorrected_def, hatEtaProxy_eq hαHat0, hatEtaProxy_eq hαHat0,
      stabilizedPotential_of_pos ht.1, stabilizedPotential_of_pos ht.1]
    have hmc_s : marchaudCaputoDeriv αHat 0
        (fun s ↦ fractionalNeuronalState α A η s - Real.mittagLefflerOne αHat (AHat * s ^ αHat)) t =
        marchaudCaputoDeriv αHat 0
        (fun s ↦ fractionalNeuronalState α A η₁ s -
          Real.mittagLefflerOne αHat (AHat * s ^ αHat)) t :=
      marchaudCaputoDeriv_congr fun s hs ↦ by simp only [hstate_eq.symm hs]
    have hst_t := hstate_eq ⟨ht.1.le, le_rfl⟩
    rw [hmc_s, hst_t]
  have hmc_c1 : marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η₁) t =
      marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η) t :=
    marchaudCaputoDeriv_congr hconv_eq
  have hmc_c2 : marchaudCaputoDeriv α 0 (mittagLefflerConv α A η₁) t =
      marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t :=
    marchaudCaputoDeriv_congr hconv_eq
  have hc_t : mittagLefflerConv α A η₁ t = mittagLefflerConv α A η t :=
    hconv_eq ⟨ht.1.le, le_rfl⟩
  have hη_t : η₁ t = η t := hη_eq ⟨ht.1.le, le_rfl⟩
  rw [hmc_c2, hc_t, hη_t] at hode_conv
  rw [hhat_eq, hdir, hmc_split, fractionalNeuronalState_of_pos ht.1, hmc_c1, hc_t]
  linear_combination hode_conv

/-- **Exact noise-recovery error identity for the drift-uncompensated `hatEtaProxy`**:
compared with `hatEtaCorrected_sub_eq`, omitting `- AHat * stabilizedPotential αHat AHat V t`
leaves an extra uncancelled `+ A * mittagLefflerConv α A η t` term. -/
theorem hatEtaProxy_sub_eq {α A αHat T : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hαHat0 : 0 < αHat) (hαHatH : αHat < (H : ℝ)) (hη0 : η 0 = 0)
    (hη : HolderOnWith Cη H η (Icc 0 T)) (AHat : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    hatEtaProxy αHat AHat (fractionalNeuronalState α A η) t - η t =
      (A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
          AHat * Real.mittagLefflerOne αHat (AHat * t ^ αHat)) +
        A * mittagLefflerConv α A η t +
        (marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η) t -
          marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t) := by
  have hcorr := hatEtaCorrected_sub_eq hα0 hαH hH1 hA hαHat0 hαHatH hη0 hη AHat ht
  rw [hatEtaCorrected_def, stabilizedPotential_of_pos ht.1,
    fractionalNeuronalState_of_pos ht.1] at hcorr
  linear_combination hcorr

end ErrorDecomposition

/-! ### 2. Mittag-Leffler Eigenmode Four-Term Decomposition (`J₁ + J₂ + J₃ + J₄`) -/

section EigenmodeSensitivity

/-- Four-term decomposition $J_1 + J_2 + J_3 + J_4$ (lines 430–465) of the Mittag-Leffler eigenmode
discrepancy $A t^{\alpha - \hat\alpha} E_{\alpha, \alpha + 1 - \hat\alpha}(A t^\alpha) -
\hat A E_{\hat\alpha}(\hat A t^{\hat\alpha})$. -/
theorem mittagLeffler_eigenmode_diff_eq (α A αHat AHat t : ℝ) :
    A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
        AHat * Real.mittagLefflerOne αHat (AHat * t ^ αHat) =
      A * (t ^ (α - αHat) - 1) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) +
        A * (Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
          Real.mittagLefflerOne α (A * t ^ α)) +
        (A - AHat) * Real.mittagLefflerOne α (A * t ^ α) +
        AHat * (Real.mittagLefflerOne α (A * t ^ α) -
          Real.mittagLefflerOne αHat (AHat * t ^ αHat)) := by
  ring

private lemma abs_exp_sub_one_le_mul_exp_abs (y : ℝ) :
    |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  have h1 : 1 - Real.exp (-|y|) ≤ |y| := by linarith [Real.add_one_le_exp (-|y|)]
  have h2 : Real.exp (-|y|) ≤ Real.exp y := Real.exp_le_exp.mpr (neg_abs_le y)
  have h3 : |y| ≤ |y| * Real.exp |y| :=
    le_mul_of_one_le_right (abs_nonneg y) (Real.one_le_exp (abs_nonneg y))
  have h4 : Real.exp |y| - 1 ≤ |y| * Real.exp |y| := by
    have h6 : Real.exp |y| * (1 - Real.exp (-|y|)) = Real.exp |y| - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos |y|]
  have hexp_le : Real.exp y - 1 ≤ Real.exp |y| - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (le_abs_self y)) 1
  rw [abs_le]
  exact ⟨by linarith, hexp_le.trans h4⟩

/-- **Uniform Mittag-Leffler eigenmode perturbation bound on `[1, T]`**: for
`0 < α₀ ≤ α ≤ α₁ < 1` and `A, A₀ < 0` with `A ≤ A₀`, there exists `C > 0` (depending only on
`α, α₀, α₁, A, A₀`) such that for all `αHat ∈ [α₀, α₁]`, `AHat ≤ A₀` with `|A - AHat| ≤ 1`,
`|αHat - α| * Real.log T ≤ 1`, and `t ∈ [1, T]`,
$\lvert A t^{\alpha - \hat\alpha} E_{\alpha, \alpha + 1 - \hat\alpha}(A t^\alpha) -
\hat A E_{\hat\alpha}(\hat A t^{\hat\alpha}) \rvert \le C ((1 + \log T)\lvert \alpha - \hat\alpha
\rvert + \lvert A - \hat A \rvert)$. -/
theorem exists_abs_mittagLeffler_eigenmode_diff_le {α α₀ α₁ A A₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα : α ∈ Icc α₀ α₁) (hA₀ : A₀ < 0) (hA : A ≤ A₀) :
    ∃ C > 0, ∀ {αHat AHat t T : ℝ},
      αHat ∈ Icc α₀ α₁ → AHat ≤ A₀ → |A - AHat| ≤ 1 → |αHat - α| * Real.log T ≤ 1 →
      t ∈ Icc 1 T →
      |A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
          AHat * Real.mittagLefflerOne αHat (AHat * t ^ αHat)| ≤
        C * ((1 + Real.log T) * |α - αHat| + |A - AHat|) := by
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
  have hα1 : α < 1 := lt_of_le_of_lt hα.2 hα₁
  have hA_neg : A < 0 := lt_of_le_of_lt hA hA₀
  obtain ⟨Cβ, hCβ, hβ_lip⟩ := Real.exists_abs_mittagLeffler_neg_sub_mittagLefflerOne_le
    (β₀ := α + 1 - α₁) (β₁ := α + 1 - α₀) hα0 hα1 (by linarith)
  obtain ⟨Cml, hCml, hml_lip⟩ := Real.exists_abs_mittagLefflerOne_neg_mul_rpow_sub_le
    hα₀ (hα.1.trans hα.2) hα₁ hA₀
  let C : ℝ :=
    |A| * (1 + Cβ) * Real.exp 1 + |A| * Cβ + 1 + (|A| + 1) * Cml
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun {αHat AHat t T} hαHat hAHat hA_close hlogT ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ht.1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hT1 : 1 ≤ T := ht1.trans ht.2
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hξ_nn : 0 ≤ (-A) * t ^ α := mul_nonneg (neg_nonneg.mpr hA_neg.le) (Real.rpow_nonneg ht0.le α)
  have hAt_neg : A * t ^ α = -((-A) * t ^ α) := by ring
  have hmlOne_bd : |Real.mittagLefflerOne α (A * t ^ α)| ≤ 1 := by
    rw [hAt_neg, Real.mittagLefflerOne_def,
      abs_of_nonneg (Real.mittagLeffler_neg_pos hα0 hα1.le hα1.le hξ_nn).le]
    have hle := Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le (by linarith : α ≤ 1) hξ_nn
    rwa [Real.Gamma_one, inv_one] at hle
  have hβ_diff : |Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
      Real.mittagLefflerOne α (A * t ^ α)| ≤ Cβ * |α - αHat| := by
    rw [hAt_neg]
    have hbd := hβ_lip (α + 1 - αHat) ⟨by linarith [hαHat.2], by linarith [hαHat.1]⟩
      ((-A) * t ^ α) hξ_nn
    simpa only [show α + 1 - αHat - 1 = α - αHat by ring] using hbd
  have hml2_bd : |Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α)| ≤ 1 + Cβ := by
    have hα_gap : |α - αHat| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hα.1, hα.2, hαHat.1, hαHat.2, hα₀, hα₁]
    calc |Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α)|
        = |(Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
              Real.mittagLefflerOne α (A * t ^ α)) + Real.mittagLefflerOne α (A * t ^ α)| := by
            ring_nf
      _ ≤ |Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
              Real.mittagLefflerOne α (A * t ^ α)| +
            |Real.mittagLefflerOne α (A * t ^ α)| := abs_add_le _ _
      _ ≤ Cβ * |α - αHat| + 1 := add_le_add hβ_diff hmlOne_bd
      _ ≤ Cβ * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left hα_gap hCβ.le) le_rfl
      _ = 1 + Cβ := by ring
  have hpow_bd : |t ^ (α - αHat) - 1| ≤ Real.exp 1 * (|α - αHat| * Real.log T) := by
    set y : ℝ := (α - αHat) * Real.log t
    have hy_eq : t ^ (α - αHat) = Real.exp y :=
      (Real.rpow_def_of_pos ht0 _).trans (by dsimp only [y]; ring_nf)
    have hlogt_le : Real.log t ≤ Real.log T := Real.log_le_log ht0 ht.2
    have hy_abs : |y| ≤ |α - αHat| * Real.log T := by
      dsimp only [y]
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg ht1)]
      exact mul_le_mul_of_nonneg_left hlogt_le (abs_nonneg _)
    have hy_le_one : |y| ≤ 1 := hy_abs.trans (by rwa [abs_sub_comm])
    rw [hy_eq]
    calc |Real.exp y - 1| ≤ |y| * Real.exp |y| := abs_exp_sub_one_le_mul_exp_abs y
      _ ≤ (|α - αHat| * Real.log T) * Real.exp 1 :=
          mul_le_mul hy_abs (Real.exp_le_exp.mpr hy_le_one) (Real.exp_pos _).le
            (mul_nonneg (abs_nonneg _) hlogT_nn)
      _ = Real.exp 1 * (|α - αHat| * Real.log T) := by ring
  have hJ1 : |A * (t ^ (α - αHat) - 1) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α)| ≤
      |A| * (1 + Cβ) * Real.exp 1 * (|α - αHat| * Real.log T) := by
    rw [abs_mul, abs_mul]
    calc |A| * |t ^ (α - αHat) - 1| * |Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α)|
        ≤ |A| * (Real.exp 1 * (|α - αHat| * Real.log T)) * (1 + Cβ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_bd (abs_nonneg A)) hml2_bd (abs_nonneg _)
            (mul_nonneg (abs_nonneg A) (by positivity))
      _ = |A| * (1 + Cβ) * Real.exp 1 * (|α - αHat| * Real.log T) := by ring
  have hJ2 : |A * (Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
      Real.mittagLefflerOne α (A * t ^ α))| ≤ |A| * Cβ * |α - αHat| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hβ_diff (abs_nonneg A)).trans_eq (by ring)
  have hJ3 : |(A - AHat) * Real.mittagLefflerOne α (A * t ^ α)| ≤ 1 * |A - AHat| := by
    rw [abs_mul, one_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmlOne_bd (abs_nonneg (A - AHat))
  have hAHat_bd : |AHat| ≤ |A| + 1 := by
    calc |AHat| = |A - (A - AHat)| := by ring_nf
      _ ≤ |A| + |A - AHat| := abs_sub _ _
      _ ≤ |A| + 1 := add_le_add le_rfl hA_close
  have hJ4 : |AHat * (Real.mittagLefflerOne α (A * t ^ α) -
      Real.mittagLefflerOne αHat (AHat * t ^ αHat))| ≤
      (|A| + 1) * Cml * (|A - AHat| + |α - αHat|) := by
    rw [abs_mul]
    exact (mul_le_mul hAHat_bd (hml_lip α hα αHat hαHat A hA AHat hAHat t ht1)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [mittagLeffler_eigenmode_diff_eq]
  have htri1 := abs_add_le
    (A * (t ^ (α - αHat) - 1) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) +
      A * (Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
        Real.mittagLefflerOne α (A * t ^ α)) +
      (A - AHat) * Real.mittagLefflerOne α (A * t ^ α))
    (AHat * (Real.mittagLefflerOne α (A * t ^ α) -
      Real.mittagLefflerOne αHat (AHat * t ^ αHat)))
  have htri2 := abs_add_le
    (A * (t ^ (α - αHat) - 1) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) +
      A * (Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
        Real.mittagLefflerOne α (A * t ^ α)))
    ((A - AHat) * Real.mittagLefflerOne α (A * t ^ α))
  have htri3 := abs_add_le
    (A * (t ^ (α - αHat) - 1) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α))
    (A * (Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
      Real.mittagLefflerOne α (A * t ^ α)))
  have hlogT_le_one_add : Real.log T ≤ 1 + Real.log T := by linarith
  have h1_le_log : |α - αHat| ≤ (1 + Real.log T) * |α - αHat| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have hlog_le_one_add : |α - αHat| * Real.log T ≤ (1 + Real.log T) * |α - αHat| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hlogT_le_one_add (abs_nonneg _)
  have hα_term_nn : 0 ≤ (1 + Real.log T) * |α - αHat| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have hA_term_nn : 0 ≤ |A - AHat| := abs_nonneg _
  have hC1_nn : 0 ≤ |A| * (1 + Cβ) * Real.exp 1 := by positivity
  have hC2_nn : 0 ≤ |A| * Cβ := by positivity
  have hC3_nn : 0 ≤ (|A| + 1) * Cml := by positivity
  have hC_ge1 : |A| * (1 + Cβ) * Real.exp 1 + |A| * Cβ + (|A| + 1) * Cml ≤ C := by
    dsimp only [C]; linarith
  have hC_ge2 : 1 + (|A| + 1) * Cml ≤ C := by
    dsimp only [C]; linarith
  calc |A * (t ^ (α - αHat) - 1) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) +
          A * (Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
            Real.mittagLefflerOne α (A * t ^ α)) +
          (A - AHat) * Real.mittagLefflerOne α (A * t ^ α) +
          AHat * (Real.mittagLefflerOne α (A * t ^ α) -
            Real.mittagLefflerOne αHat (AHat * t ^ αHat))|
      ≤ |A| * (1 + Cβ) * Real.exp 1 * (|α - αHat| * Real.log T) +
          |A| * Cβ * |α - αHat| + 1 * |A - AHat| +
          (|A| + 1) * Cml * (|A - AHat| + |α - αHat|) := by linarith
    _ ≤ |A| * (1 + Cβ) * Real.exp 1 * ((1 + Real.log T) * |α - αHat|) +
          |A| * Cβ * ((1 + Real.log T) * |α - αHat|) + 1 * |A - AHat| +
          (|A| + 1) * Cml * (|A - AHat| + (1 + Real.log T) * |α - αHat|) := by
          gcongr
    _ = (|A| * (1 + Cβ) * Real.exp 1 + |A| * Cβ + (|A| + 1) * Cml) *
            ((1 + Real.log T) * |α - αHat|) +
          (1 + (|A| + 1) * Cml) * |A - AHat| := by ring
    _ ≤ C * ((1 + Real.log T) * |α - αHat|) + C * |A - AHat| := by
          gcongr
    _ = C * ((1 + Real.log T) * |α - αHat| + |A - AHat|) := by ring

end EigenmodeSensitivity

/-! ### 3. Theorem 2.4 Uniform Noise Reconstruction Error Bound & Proxy Erratum -/

section Theorem24

/-- **Uniform noise reconstruction error bound (Theorem 2.4, `manuscript-final.tex:372-379`)**:
let `0 < α₀ ≤ α ≤ α₁ < H ≤ 1`, `A ≤ A₀ < 0`. There exists a constant `K > 0` depending only on
`α, α₀, α₁, A, A₀, H` such that for every horizon `T ≥ 1`, every `H`-Hölder forcing `η` on `[0, T]`
with `η 0 = 0` and Hölder constant `Cη`, every parameter pair `(αHat, AHat)` in the local
estimation regime `αHat ∈ [α₀, α₁]`, `AHat ≤ A₀`, `|A - AHat| ≤ 1`, `|αHat - α| * Real.log T ≤ 1`,
and every `t ∈ [1, T]`,
$$\lvert \hat\eta_{\mathrm{corr}}(t) - \eta(t) \rvert \le K \Bigl(\max(1, C^\eta_T) T^{H - \alpha}
  (1 + \log T)\lvert \alpha - \hat\alpha \rvert +
  (1 + C^\eta_T T^H)\lvert A - \hat A \rvert\Bigr).$$ -/
theorem norm_hatEtaCorrected_sub_le {α α₀ α₁ A A₀ : ℝ} {H : ℝ≥0}
    (hα₀ : 0 < α₀) (hα : α ∈ Icc α₀ α₁) (hα₁H : α₁ < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hA₀ : A₀ < 0) (hA : A ≤ A₀) :
    ∃ K > 0, ∀ {T : ℝ} {Cη : ℝ≥0} {η : ℝ → ℝ} {αHat AHat t : ℝ},
      1 ≤ T → η 0 = 0 → HolderOnWith Cη H η (Icc 0 T) →
      αHat ∈ Icc α₀ α₁ → AHat ≤ A₀ → |A - AHat| ≤ 1 → |αHat - α| * Real.log T ≤ 1 →
      t ∈ Icc 1 T →
      |hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t| ≤
        K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
  have hα₁_lt_one : α₁ < 1 := lt_of_lt_of_le hα₁H hH1
  have hαH : α < (H : ℝ) := lt_of_le_of_lt hα.2 hα₁H
  have hA_neg : A < 0 := lt_of_le_of_lt hA hA₀
  have hnegA : 0 < -A := neg_pos.mpr hA_neg
  obtain ⟨Ceig, hCeig, heig_bd⟩ := exists_abs_mittagLeffler_eigenmode_diff_le
    hα₀ hα₁_lt_one hα hA₀ hA
  obtain ⟨Cml, hCml, hml_lip⟩ := Real.exists_abs_mittagLefflerOne_neg_mul_rpow_sub_le
    hα₀ (hα.1.trans hα.2) hα₁_lt_one hA₀
  let Ceig' : ℝ := Ceig + (|A| + 1) * Cml
  have hCeig' : 0 < Ceig' := by dsimp only [Ceig']; positivity
  obtain ⟨Kmc, hKmc, hmc_bd⟩ := norm_marchaudCaputoDeriv_sub_le_of_holderOnWith (E := ℝ)
    hα₀ (hα.1.trans hα.2) hα₁H hH1
  let K : ℝ := Ceig' + Kmc * (2 / (-A)) + 1 + 1 / (-A)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨2 * K, by positivity,
    fun {T Cη η αHat AHat t} hT1 hη0 hη hαHat hAHat hA_close hlogT ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ht.1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hαHat0 : 0 < αHat := lt_of_lt_of_le hα₀ hαHat.1
  have hαHatH : αHat < (H : ℝ) := lt_of_le_of_lt hαHat.2 hα₁H
  have hH0 : 0 < (H : ℝ) := lt_trans hα0 hαH
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hTHα_ge1 : 1 ≤ T ^ ((H : ℝ) - α) := Real.one_le_rpow hT1 (sub_nonneg.mpr hαH.le)
  have hTH_nn : 0 ≤ T ^ (H : ℝ) := Real.rpow_nonneg hT0.le _
  have hconv_bd : |mittagLefflerConv α A η t| ≤ (1 / (-A)) * (Cη : ℝ) * T ^ (H : ℝ) := by
    have hb := abs_mittagLefflerConv_le_of_neg_of_holderOnWith hα0 (lt_of_lt_of_le hαH hH1)
      hA_neg hH0 hη0 hη ⟨ht0.le, ht.2⟩
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht0.le ht.2 H.coe_nonneg) (by positivity))
  have hconv_hol := holderOnWith_mittagLefflerConv_of_neg hα0 (lt_of_lt_of_le hαH hH1)
    hA_neg hH0 hη0 hη
  have hmc_diff : |marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η) t -
      marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t| ≤
      Kmc * (2 / (-A) * (Cη : ℝ)) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by
    have hb := hmc_bd (μ := α) (μHat := αHat) (a := 0) (t := t) (T := T)
      hα hαHat (by linarith) (by linarith [ht.2]) hlogT (hconv_hol.mono (Icc_subset_Icc_right ht.2))
    rw [Real.norm_eq_abs, NNReal.coe_mul, Real.coe_toNNReal (2 / (-A)) (by positivity),
      abs_sub_comm αHat α] at hb
    exact hb
  rw [hatEtaCorrected_sub_eq hα0 hαH hH1 hA_neg hαHat0 hαHatH hη0 hη AHat ⟨ht0, ht.2⟩]
  have htri1 := abs_add_le
    ((A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
        AHat * Real.mittagLefflerOne α (A * t ^ α)) +
      (A - AHat) * mittagLefflerConv α A η t)
    (marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η) t -
      marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t)
  have htri2 := abs_add_le
    (A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
      AHat * Real.mittagLefflerOne α (A * t ^ α))
    ((A - AHat) * mittagLefflerConv α A η t)
  have hdrift_bd : |(A - AHat) * mittagLefflerConv α A η t| ≤
      (1 / (-A)) * ((Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| := by
    rw [abs_mul, mul_comm |A - AHat|]
    calc |mittagLefflerConv α A η t| * |A - AHat|
        ≤ ((1 / (-A)) * (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| :=
          mul_le_mul_of_nonneg_right hconv_bd (abs_nonneg _)
      _ = (1 / (-A)) * ((Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| := by ring
  have h1_le_max : 1 ≤ max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) :=
          mul_le_mul (le_max_left _ _) hTHα_ge1 zero_le_one (by positivity)
  have hC_le_max : (Cη : ℝ) ≤ max 1 (Cη : ℝ) := le_max_right _ _
  have hα_fac_nn : 0 ≤ (1 + Real.log T) * |α - αHat| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have hα_dom : (1 + Real.log T) * |α - αHat| ≤
      max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by
    calc (1 + Real.log T) * |α - αHat|
        ≤ (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α)) * ((1 + Real.log T) * |α - αHat|) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_max hα_fac_nn
      _ = max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by ring
  have hmc_dom : Kmc * (2 / (-A) * (Cη : ℝ)) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| ≤
      (Kmc * (2 / (-A))) *
        (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|) := by
    calc Kmc * (2 / (-A) * (Cη : ℝ)) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|
        = (Kmc * (2 / (-A))) *
            ((Cη : ℝ) * (T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|)) := by ring
      _ ≤ (Kmc * (2 / (-A))) *
            (max 1 (Cη : ℝ) * (T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC_le_max (by positivity)) (by positivity)
      _ = (Kmc * (2 / (-A))) *
            (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|) := by ring
  have hA1_dom : |A - AHat| ≤ (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith [mul_nonneg Cη.coe_nonneg hTH_nn])
  have hA2_dom : (1 / (-A)) * ((Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| ≤
      (1 / (-A)) * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
    have : 0 ≤ (1 / (-A)) * |A - AHat| := by positivity
    nlinarith [mul_nonneg Cη.coe_nonneg hTH_nn]
  have heig_t : |A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
      AHat * Real.mittagLefflerOne α (A * t ^ α)| ≤
      Ceig' * ((1 + Real.log T) * |α - αHat| + |A - AHat|) := by
    have h1 := heig_bd hαHat hAHat hA_close hlogT ht
    have h2 := hml_lip α hα αHat hαHat A hA AHat hAHat t ht1
    have hAHat_bd : |AHat| ≤ |A| + 1 := by
      calc |AHat| = |A - (A - AHat)| := by ring_nf
        _ ≤ |A| + |A - AHat| := abs_sub _ _
        _ ≤ |A| + 1 := add_le_add le_rfl hA_close
    have h1_le : |α - αHat| ≤ (1 + Real.log T) * |α - αHat| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    calc |A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
            AHat * Real.mittagLefflerOne α (A * t ^ α)|
        = |(A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
              AHat * Real.mittagLefflerOne αHat (AHat * t ^ αHat)) +
            (-AHat) * (Real.mittagLefflerOne α (A * t ^ α) -
              Real.mittagLefflerOne αHat (AHat * t ^ αHat))| := by ring_nf
      _ ≤ |A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
              AHat * Real.mittagLefflerOne αHat (AHat * t ^ αHat)| +
            |(-AHat) * (Real.mittagLefflerOne α (A * t ^ α) -
              Real.mittagLefflerOne αHat (AHat * t ^ αHat))| := abs_add_le _ _
      _ ≤ Ceig * ((1 + Real.log T) * |α - αHat| + |A - AHat|) +
            (|A| + 1) * (Cml * (|A - AHat| + |α - αHat|)) := by
          rw [abs_mul, abs_neg]
          gcongr
      _ ≤ Ceig * ((1 + Real.log T) * |α - αHat| + |A - AHat|) +
            (|A| + 1) * Cml * ((1 + Real.log T) * |α - αHat| + |A - AHat|) := by
          have : 0 ≤ (|A| + 1) * Cml := by positivity
          nlinarith
      _ = Ceig' * ((1 + Real.log T) * |α - αHat| + |A - AHat|) := by
          dsimp only [Ceig']; ring
  have hBα_nn : 0 ≤ max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by
    positivity
  have hBA_nn : 0 ≤ (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| := by positivity
  have hK1_nn : 0 ≤ Kmc * (2 / (-A)) := by positivity
  have hK2_nn : 0 ≤ 1 / (-A) := by positivity
  have hK_ge1 : Ceig' ≤ K := by dsimp only [K]; linarith
  have hK_ge2 : Kmc * (2 / (-A)) ≤ K := by dsimp only [K]; linarith [hCeig']
  have hK_ge3 : 1 / (-A) ≤ K := by dsimp only [K]; linarith [hCeig']
  calc |(A * t ^ (α - αHat) * Real.mittagLeffler α (α + 1 - αHat) (A * t ^ α) -
          AHat * Real.mittagLefflerOne α (A * t ^ α)) +
        (A - AHat) * mittagLefflerConv α A η t +
        (marchaudCaputoDeriv αHat 0 (mittagLefflerConv α A η) t -
          marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t)|
      ≤ Ceig' * ((1 + Real.log T) * |α - αHat| + |A - AHat|) +
          (1 / (-A)) * ((Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| +
          Kmc * (2 / (-A) * (Cη : ℝ)) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by
        linarith
    _ = Ceig' * ((1 + Real.log T) * |α - αHat|) +
          Kmc * (2 / (-A) * (Cη : ℝ)) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          Ceig' * |A - AHat| + (1 / (-A)) * ((Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| := by ring
    _ ≤ Ceig' * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|) +
          (Kmc * (2 / (-A))) *
            (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|) +
          Ceig' * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) +
          (1 / (-A)) * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
        gcongr
    _ ≤ K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|) +
          K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat|) +
          K * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) +
          K * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
        gcongr
    _ = (2 * K) * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by ring

/-- **Companion error bound for the drift-uncompensated `hatEtaProxy`**: includes the exact
residual $|A| \lvert (\mathcal{K}_{\alpha, A}\eta)(t) \rvert$ omitted in Theorem 2.4. -/
theorem norm_hatEtaProxy_sub_le {α α₀ α₁ A A₀ : ℝ} {H : ℝ≥0}
    (hα₀ : 0 < α₀) (hα : α ∈ Icc α₀ α₁) (hα₁H : α₁ < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hA₀ : A₀ < 0) (hA : A ≤ A₀) :
    ∃ K > 0, ∀ {T : ℝ} {Cη : ℝ≥0} {η : ℝ → ℝ} {αHat AHat t : ℝ},
      1 ≤ T → η 0 = 0 → HolderOnWith Cη H η (Icc 0 T) →
      αHat ∈ Icc α₀ α₁ → AHat ≤ A₀ → |A - AHat| ≤ 1 → |αHat - α| * Real.log T ≤ 1 →
      t ∈ Icc 1 T →
      |hatEtaProxy αHat AHat (fractionalNeuronalState α A η) t - η t| ≤
        K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) +
          |A| * |mittagLefflerConv α A η t| := by
  obtain ⟨K, hK, hbd⟩ := norm_hatEtaCorrected_sub_le hα₀ hα hα₁H hH1 hA₀ hA
  obtain ⟨Cml, hCml, hml_lip⟩ := Real.exists_abs_mittagLefflerOne_neg_mul_rpow_sub_le
    hα₀ (hα.1.trans hα.2) (lt_of_lt_of_le hα₁H hH1) hA₀
  have hA_neg : A < 0 := lt_of_le_of_lt hA hA₀
  have hnegA : 0 < -A := neg_pos.mpr hA_neg
  refine ⟨K + 1 / (-A) + (|A| + 1) * Cml, by positivity,
    fun {T Cη η αHat AHat t} hT1 hη0 hη hαHat hAHat hA_close hlogT ht ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
  have hαH : α < (H : ℝ) := lt_of_le_of_lt hα.2 hα₁H
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hH0 : 0 < (H : ℝ) := lt_trans hα0 hαH
  have hconv_bd : |mittagLefflerConv α A η t| ≤ (1 / (-A)) * (Cη : ℝ) * T ^ (H : ℝ) :=
    (abs_mittagLefflerConv_le_of_neg_of_holderOnWith hα0 (lt_of_lt_of_le hαH hH1)
      hA_neg hH0 hη0 hη ⟨ht0.le, ht.2⟩).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht0.le ht.2 H.coe_nonneg) (by positivity))
  have hrewrite : hatEtaProxy αHat AHat (fractionalNeuronalState α A η) t - η t =
      (hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t) +
        A * mittagLefflerConv α A η t - (A - AHat) * mittagLefflerConv α A η t +
        AHat * (Real.mittagLefflerOne α (A * t ^ α) -
          Real.mittagLefflerOne αHat (AHat * t ^ αHat)) := by
    rw [hatEtaCorrected_def, stabilizedPotential_of_pos ht0,
      fractionalNeuronalState_of_pos ht0]
    ring
  have htri0 := abs_add_le
    ((hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t) +
      A * mittagLefflerConv α A η t - (A - AHat) * mittagLefflerConv α A η t)
    (AHat * (Real.mittagLefflerOne α (A * t ^ α) -
      Real.mittagLefflerOne αHat (AHat * t ^ αHat)))
  have htri1 : |(hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t) +
      A * mittagLefflerConv α A η t - (A - AHat) * mittagLefflerConv α A η t| ≤
      |(hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t) +
        A * mittagLefflerConv α A η t| +
      |(A - AHat) * mittagLefflerConv α A η t| := by
    have h := abs_sub_le
      ((hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t) +
        A * mittagLefflerConv α A η t)
      0
      ((A - AHat) * mittagLefflerConv α A η t)
    simpa only [sub_zero, zero_sub, abs_neg] using h
  have htri2 := abs_add_le
    (hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t)
    (A * mittagLefflerConv α A η t)
  have htri : |(hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t) +
      A * mittagLefflerConv α A η t - (A - AHat) * mittagLefflerConv α A η t +
      AHat * (Real.mittagLefflerOne α (A * t ^ α) -
        Real.mittagLefflerOne αHat (AHat * t ^ αHat))| ≤
      |hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t| +
        |A * mittagLefflerConv α A η t| +
        |(A - AHat) * mittagLefflerConv α A η t| +
        |AHat * (Real.mittagLefflerOne α (A * t ^ α) -
          Real.mittagLefflerOne αHat (AHat * t ^ αHat))| := by
    linarith [htri0, htri1, htri2]
  have hdrift_bd : |(A - AHat) * mittagLefflerConv α A η t| ≤
      (1 / (-A)) * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
    rw [abs_mul, mul_comm |A - AHat|]
    have hTH_nn : 0 ≤ T ^ (H : ℝ) := Real.rpow_nonneg (zero_le_one.trans hT1) _
    calc |mittagLefflerConv α A η t| * |A - AHat|
        ≤ ((1 / (-A)) * (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| :=
          mul_le_mul_of_nonneg_right hconv_bd (abs_nonneg _)
      _ ≤ (1 / (-A)) * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
          have : 0 ≤ (1 / (-A)) * |A - AHat| := by positivity
          nlinarith [mul_nonneg Cη.coe_nonneg hTH_nn]
  have hml_term : |AHat * (Real.mittagLefflerOne α (A * t ^ α) -
      Real.mittagLefflerOne αHat (AHat * t ^ αHat))| ≤
      ((|A| + 1) * Cml) * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
        (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
    have hAHat_bd : |AHat| ≤ |A| + 1 := by
      calc |AHat| = |A - (A - AHat)| := by ring_nf
        _ ≤ |A| + |A - AHat| := abs_sub _ _
        _ ≤ |A| + 1 := add_le_add le_rfl hA_close
    have h1_le_max : 1 ≤ max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) := by
      simpa only [one_mul] using mul_le_mul (le_max_left (1 : ℝ) (Cη : ℝ))
        (Real.one_le_rpow hT1 (sub_nonneg.mpr hαH.le)) zero_le_one (by positivity)
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
    have hTH_nn : 0 ≤ T ^ (H : ℝ) := Real.rpow_nonneg (zero_le_one.trans hT1) _
    have hα_dom : |α - αHat| ≤
        max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by
      have h1 : |α - αHat| ≤ (1 + Real.log T) * |α - αHat| :=
        le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      calc |α - αHat| ≤ 1 * ((1 + Real.log T) * |α - αHat|) := by simpa only [one_mul] using h1
        _ ≤ (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α)) * ((1 + Real.log T) * |α - αHat|) :=
            mul_le_mul_of_nonneg_right h1_le_max (mul_nonneg (by linarith) (abs_nonneg _))
        _ = max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by ring
    have hA_dom : |A - AHat| ≤ (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [mul_nonneg Cη.coe_nonneg hTH_nn])
    rw [abs_mul]
    calc |AHat| * |Real.mittagLefflerOne α (A * t ^ α) -
            Real.mittagLefflerOne αHat (AHat * t ^ αHat)|
        ≤ (|A| + 1) * (Cml * (|A - AHat| + |α - αHat|)) :=
          mul_le_mul hAHat_bd (hml_lip α hα αHat hαHat A hA AHat hAHat t ht.1)
            (abs_nonneg _) (by positivity)
      _ = ((|A| + 1) * Cml) * (|α - αHat| + |A - AHat|) := by ring
      _ ≤ ((|A| + 1) * Cml) * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
            (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
          gcongr
  have hest := hbd hT1 hη0 hη hαHat hAHat hA_close hlogT ht
  calc |hatEtaProxy αHat AHat (fractionalNeuronalState α A η) t - η t|
      ≤ |hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t - η t| +
          |A * mittagLefflerConv α A η t| +
          |(A - AHat) * mittagLefflerConv α A η t| +
          |AHat * (Real.mittagLefflerOne α (A * t ^ α) -
            Real.mittagLefflerOne αHat (AHat * t ^ αHat))| := by
        rw [hrewrite]; exact htri
    _ ≤ K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) +
        |A| * |mittagLefflerConv α A η t| +
        (1 / (-A)) * ((1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) +
        ((|A| + 1) * Cml) * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) := by
        rw [abs_mul]; gcongr
    _ ≤ (K + 1 / (-A) + (|A| + 1) * Cml) *
          (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - AHat|) +
        |A| * |mittagLefflerConv α A η t| := by
        have hpos_α : 0 ≤ max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - αHat| := by
          have : 0 ≤ Real.log T := Real.log_nonneg hT1
          have : 0 ≤ T ^ ((H : ℝ) - α) := Real.rpow_nonneg (zero_le_one.trans hT1) _
          positivity
        have hinv_nn : 0 ≤ 1 / (-A) := by positivity
        nlinarith

/-- **Discrepancy counterexample for the literal `hatEtaProxy` bound in Theorem 2.4**:
at $\alpha = 1/2$, $A = -1 < 0$, $H = 3/4 \in (\alpha, 1)$, $T = 2 > 1$, admissible linear forcing
$\eta(t) = t$ ($\eta(0) = 0$, $C^\eta_T = 2$, realized by $\mathrm{d}\eta_t = \mathrm{d}G_t$ with
stationary-increment $G_t = t$), and exact parameters $(\hat\alpha, \hat A) = (\alpha, A)$,
the literal Theorem 2.4 upper bound evaluates to $0$ for every constant $K > 0$, whereas
$\lvert \hat\eta_{\mathrm{proxy}}(2) - \eta(2) \rvert = (\mathcal{K}_{1/2, -1} \eta)(2) > 0$. -/
theorem hatEtaProxy_erratum_counterexample :
    let α : ℝ := 1 / 2
    let A : ℝ := -1
    let H : ℝ≥0 := (3 : ℝ≥0) / 4
    let Cη : ℝ≥0 := 2
    let T : ℝ := 2
    let η : ℝ → ℝ := fun t ↦ t
    0 < α ∧ α < (H : ℝ) ∧ (H : ℝ) < 1 ∧ A < 0 ∧ 1 < T ∧ η 0 = 0 ∧
      HolderOnWith Cη H η (Icc 0 T) ∧
      (∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (G : ℝ≥0 → ℝ → ℝ),
        HasStationaryIncrements G P ∧
        ∀ ω, EqOn (fractionalNeuronalNoiseReal 0 0 1 G ω) η (Icc 0 T)) ∧
      ∀ K : ℝ,
        K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * Real.log T * |α - α| + |A - A|) <
          |hatEtaProxy α A (fractionalNeuronalState α A η) 2 - η 2| := by
  dsimp only
  have hhol_of : ∀ M : ℝ, 0 ≤ M →
      HolderOnWith (Real.toNNReal (max M 1)) ((3 : ℝ≥0) / 4) (fun t : ℝ ↦ t) (Icc 0 M) := by
    intro M hM
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hd_pos : 0 < dist x y := dist_pos.mpr hne
      have hd_le : dist x y ≤ max M 1 := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, le_max_left M 1]
      have hpow : (dist x y) ^ (1 / 4 : ℝ) ≤ max M 1 := by
        calc (dist x y) ^ (1 / 4 : ℝ) ≤ (max M 1) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hd_pos.le hd_le (by norm_num)
          _ ≤ (max M 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_right M 1) (by norm_num)
          _ = max M 1 := Real.rpow_one _
      calc dist x y = (dist x y) ^ (1 / 4 : ℝ) * (dist x y) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hd_pos]; norm_num
        _ ≤ (Real.toNNReal (max M 1) : ℝ) * (dist x y) ^ (((3 : ℝ≥0) / 4 : ℝ≥0) : ℝ) := by
            rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right M 1))]
            push_cast
            exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hd_pos.le _)
  have hhol : HolderOnWith (2 : ℝ≥0) ((3 : ℝ≥0) / 4) (fun t : ℝ ↦ t) (Icc 0 2) := by
    simpa [show Real.toNNReal (max (2 : ℝ) 1) = 2 by norm_num] using hhol_of 2 (by norm_num)
  have hrealize : ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (G : ℝ≥0 → ℝ → ℝ),
      HasStationaryIncrements G P ∧
      ∀ ω, EqOn (fractionalNeuronalNoiseReal 0 0 1 G ω) (fun t ↦ t) (Icc 0 2) := by
    refine ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by simp⟩, fun t _ ↦ (t : ℝ),
      fun n h s t ↦ ?_, fun ω t ht ↦ ?_⟩
    · congr 1; ext ω i; push_cast; ring
    · rw [fractionalNeuronalNoiseReal_def, fractionalNeuronalNoise_apply]
      simp [Real.coe_toNNReal t ht.1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl, hhol, hrealize,
    fun K ↦ ?_⟩
  simp only [sub_self, abs_zero, mul_zero, add_zero]
  have hhol3 : HolderOnWith (3 : ℝ≥0) ((3 : ℝ≥0) / 4) (fun t : ℝ ↦ t) (Icc 0 3) := by
    simpa [show Real.toNNReal (max (3 : ℝ) 1) = 3 by norm_num] using hhol_of 3 (by norm_num)
  have hproxy := hatEtaProxy_true_params (α := 1 / 2) (A := -1) (T := 3) (t := 2)
    (by norm_num) (by norm_num) (by norm_num) hhol3 ⟨by norm_num, by norm_num⟩
  rw [hproxy, show (-1 : ℝ) * mittagLefflerConv (1 / 2) (-1) (fun t ↦ t) 2 + 2 - 2 =
      -(mittagLefflerConv (1 / 2) (-1) (fun t ↦ t) 2) by ring, abs_neg]
  rw [mittagLefflerConv_eq_reverse]
  have hint_pos : 0 < ∫ s in Ioo (0 : ℝ) 2,
      s ^ ((1 / 2 : ℝ) - 1) * Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ)) *
        (2 - s) := by
    have hint_on : IntegrableOn (fun s : ℝ ↦
        s ^ ((1 / 2 : ℝ) - 1) * Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ)) *
          (2 - s)) (Ioo 0 2) := by
      have hcont : ContinuousOn (fun s : ℝ ↦
          Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ))) (Icc 0 2) :=
        (Real.contDiff_mittagLeffler (by norm_num) _).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const (continuousOn_id (s := Icc (0 : ℝ) 2))
              (fun _ _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ ((1 / 2 : ℝ) - 1)) (Ioo 0 2) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      refine (hrpow.const_mul (max M 0 * 2)).mono'
        (((measurable_id.pow_const ((1 / 2 : ℝ) - 1)).mul
          ((Real.contDiff_mittagLeffler (by norm_num) _).continuous.measurable.comp
            (measurable_const.mul (measurable_id.pow_const (1 / 2 : ℝ))))).mul
          (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h2s : |2 - s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      calc s ^ ((1 / 2 : ℝ) - 1) *
              |Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ))| * |2 - s|
          ≤ s ^ ((1 / 2 : ℝ) - 1) * (max M 0) * 2 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
                (Real.rpow_nonneg hs.1.le ((1 / 2 : ℝ) - 1)))
              h2s (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hs.1.le _) (le_max_right M 0))
        _ = max M 0 * 2 * s ^ ((1 / 2 : ℝ) - 1) := by ring
    have hpos_ae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 2)),
        0 < s ^ ((1 / 2 : ℝ) - 1) *
          Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ)) * (2 - s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hml_p : 0 < Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ)) := by
        rw [show (-1 : ℝ) * s ^ (1 / 2 : ℝ) = -(1 * s ^ (1 / 2 : ℝ)) by ring]
        exact Real.mittagLeffler_neg_pos (by norm_num) (by norm_num) le_rfl
          (mul_nonneg zero_le_one (Real.rpow_nonneg hs.1.le (1 / 2 : ℝ)))
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hs.1 _) hml_p) (sub_pos.mpr hs.2)
    exact (setIntegral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hint_on).mpr (by
      have hsub : Ioo (0 : ℝ) 2 ⊆ Function.support (fun s : ℝ ↦
          s ^ ((1 / 2 : ℝ) - 1) *
            Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ)) * (2 - s)) ∩
            Ioo 0 2 := fun s hs ↦ by
        refine ⟨?_, hs⟩
        have hml_p : 0 < Real.mittagLeffler (1 / 2) (1 / 2) ((-1) * s ^ (1 / 2 : ℝ)) := by
          rw [show (-1 : ℝ) * s ^ (1 / 2 : ℝ) = -(1 * s ^ (1 / 2 : ℝ)) by ring]
          exact Real.mittagLeffler_neg_pos (by norm_num) (by norm_num) le_rfl
            (mul_nonneg zero_le_one (Real.rpow_nonneg hs.1.le (1 / 2 : ℝ)))
        exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hs.1 _) hml_p) (sub_pos.mpr hs.2)).ne'
      exact lt_of_lt_of_le (by norm_num [Real.volume_Ioo]) (measure_mono hsub))
  rw [abs_of_pos hint_pos]
  exact hint_pos

end Theorem24

/-! ### 4. Two-Step Plug-in Consistency of Latent Noise Recovery -/

section TwoStepConsistency

/-- **Two-step uniform noise-recovery consistency on `[1, T]`**: plugging the small-time
estimators `(hatAlpha V δ, hatA V δ)` (`δ → 0⁺`) from Theorem 2.3 into `hatEtaCorrected` yields
uniform convergence of `hatEtaCorrected (hatAlpha V δ) (hatA V δ) V t` to `η t` across all
`t ∈ [1, T]` as `δ → 0⁺`. -/
theorem twoStep_noiseRecovery_consistency {α A T : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0) (hT1 : 1 ≤ T)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 1 T,
      |hatEtaCorrected (hatAlpha (fractionalNeuronalState α A η) δ)
          (hatA (fractionalNeuronalState α A η) δ)
          (fractionalNeuronalState α A η) t - η t| < ε := by
  let V : ℝ → ℝ := fractionalNeuronalState α A η
  have hη_unit : HolderOnWith Cη H η (Icc 0 1) := hη.mono (Icc_subset_Icc_right hT1)
  have hlim_α : Tendsto (hatAlpha V) (𝓝[>] 0) (𝓝 α) :=
    tendsto_hatAlpha_nhdsWithin_zero hα0 hαH hH1 hA hη0 hη_unit
  have hlim_A : Tendsto (hatA V) (𝓝[>] 0) (𝓝 A) :=
    tendsto_hatA_nhdsWithin_zero hα0 hαH hH1 hA hη0 hη_unit
  obtain ⟨K, hK, hbound⟩ := norm_hatEtaCorrected_sub_le
    (α := α) (α₀ := α / 2) (α₁ := (α + (H : ℝ)) / 2) (A := A) (A₀ := A / 2) (H := H)
    (half_pos hα0) ⟨by linarith, by linarith⟩ (by linarith) hH1 (by linarith) (by linarith)
  intro ε hε
  let M_scale : ℝ := K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) +
    (1 + (Cη : ℝ) * T ^ (H : ℝ))) + 1
  have hM_pos : 0 < M_scale := by
    have : 0 ≤ Real.log T := Real.log_nonneg hT1
    have : 0 ≤ T ^ ((H : ℝ) - α) := Real.rpow_nonneg (zero_le_one.trans hT1) _
    have : 0 ≤ T ^ (H : ℝ) := Real.rpow_nonneg (zero_le_one.trans hT1) _
    dsimp only [M_scale]; positivity
  let r : ℝ := min (min (α / 2) (((H : ℝ) - α) / 2))
    (min (min (-A / 2) 1) (min (1 / (Real.log T + 1)) (ε / M_scale)))
  have hr : 0 < r := by
    have hlog_pos : 0 < Real.log T + 1 := by linarith [Real.log_nonneg hT1]
    have hHα_pos : 0 < (H : ℝ) - α := sub_pos.mpr hαH
    have hnegA_pos : 0 < -A := neg_pos.mpr hA
    exact lt_min (lt_min (half_pos hα0) (half_pos hHα_pos))
      (lt_min (lt_min (half_pos hnegA_pos) zero_lt_one)
        (lt_min (div_pos zero_lt_one hlog_pos) (div_pos hε hM_pos)))
  have hev_α : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |hatAlpha V δ - α| < r :=
    (Metric.tendsto_nhds.mp hlim_α r hr).mono fun δ h ↦ by simpa [Real.dist_eq] using h
  have hev_A : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |hatA V δ - A| < r :=
    (Metric.tendsto_nhds.mp hlim_A r hr).mono fun δ h ↦ by simpa [Real.dist_eq] using h
  filter_upwards [hev_α, hev_A] with δ hδα hδA t ht
  have hr_α2 : r ≤ α / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_Hα2 : r ≤ ((H : ℝ) - α) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_A2 : r ≤ -A / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_1 : r ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_log : r ≤ 1 / (Real.log T + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_eps : r ≤ ε / M_scale :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα_mem : hatAlpha V δ ∈ Icc (α / 2) ((α + (H : ℝ)) / 2) := by
    have hb := abs_le.mp (hδα.le.trans hr_α2)
    have hb' := abs_le.mp (hδα.le.trans hr_Hα2)
    exact ⟨by linarith, by linarith⟩
  have hA_mem : hatA V δ ≤ A / 2 := by
    have hb := abs_le.mp (hδA.le.trans hr_A2)
    linarith
  have hA_close : |A - hatA V δ| ≤ 1 := by
    rw [abs_sub_comm]; exact hδA.le.trans hr_1
  have hlog_ok : |hatAlpha V δ - α| * Real.log T ≤ 1 := by
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
    calc |hatAlpha V δ - α| * Real.log T ≤ r * (Real.log T + 1) :=
          mul_le_mul hδα.le (by linarith) hlog_nn hr.le
      _ ≤ (1 / (Real.log T + 1)) * (Real.log T + 1) :=
          mul_le_mul_of_nonneg_right hr_log (by linarith)
      _ = 1 := by field_simp [show Real.log T + 1 ≠ 0 by linarith]
  have hest := hbound hT1 hη0 hη hα_mem hA_mem hA_close hlog_ok ht
  have hBα_nn : 0 ≤ max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) := by
    have : 0 ≤ Real.log T := Real.log_nonneg hT1
    have : 0 ≤ T ^ ((H : ℝ) - α) := Real.rpow_nonneg (zero_le_one.trans hT1) _
    positivity
  have hBA_nn : 0 ≤ 1 + (Cη : ℝ) * T ^ (H : ℝ) := by
    have : 0 ≤ T ^ (H : ℝ) := Real.rpow_nonneg (zero_le_one.trans hT1) _
    positivity
  have hsub_α : |α - hatAlpha V δ| ≤ r := by rw [abs_sub_comm]; exact hδα.le
  have hsub_A : |A - hatA V δ| ≤ r := by rw [abs_sub_comm]; exact hδA.le
  calc |hatEtaCorrected (hatAlpha V δ) (hatA V δ) V t - η t|
      ≤ K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * |α - hatAlpha V δ| +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * |A - hatA V δ|) := hest
    _ ≤ K * (max 1 (Cη : ℝ) * T ^ ((H : ℝ) - α) * (1 + Real.log T) * r +
          (1 + (Cη : ℝ) * T ^ (H : ℝ)) * r) := by gcongr
    _ = (M_scale - 1) * r := by dsimp only [M_scale]; ring
    _ < M_scale * r := by linarith
    _ ≤ M_scale * (ε / M_scale) := mul_le_mul_of_nonneg_left hr_eps hM_pos.le
    _ = ε := by field_simp [hM_pos.ne']

/-- **Two-step latent noise recovery on the canonical fractional-Brownian neuronal model**:
for `0 < α < H < H₀ ≤ 1`, `A < 0`, and `Θ, b, σ ∈ ℝ`, exhibits a probability space `(Ω, P)` and
an fBm `G` such that on every sample path `ω` and every horizon `T ≥ 1`, plugging in the
small-time estimators `(hatAlpha V_ω δ, hatA V_ω δ)` recovers the latent OU noise path `η_ω`
uniformly on `[1, T]` as `δ → 0⁺`. -/
theorem fbm_twoStep_noiseRecovery_consistency {α H₀ A : ℝ} {H : ℝ≥0}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hHH₀ : (H : ℝ) < H₀) (hH₀1 : H₀ ≤ 1) (hA : A < 0)
    (Θ b σ : ℝ) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (G : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      ProbabilityTheory.IsFractionalBrownianMotion H₀ G P ∧
      ∀ ω {T : ℝ}, 1 ≤ T → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 1 T,
        |hatEtaCorrected
            (hatAlpha (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) δ)
            (hatA (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) δ)
            (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) t -
          fractionalNeuronalNoiseReal Θ b σ G ω t| < ε := by
  have hH1 : (H : ℝ) ≤ 1 := hHH₀.le.trans hH₀1
  obtain ⟨P, hP, G, ⟨hG_fbm, _, _⟩, _, ⟨hη_hold, _⟩, _⟩ :=
    exists_fbm_fractionalNeuronalSystem hα0 hαH hHH₀ hH₀1 hA Θ b σ
  refine ⟨P, hP, G, hG_fbm, fun ω {T} hT1 ε hε ↦ ?_⟩
  obtain ⟨Cη, hη⟩ := hη_hold ω T
  exact twoStep_noiseRecovery_consistency hα0 hαH hH1 hA hT1
    (fractionalNeuronalNoiseReal_zero Θ b σ G ω) hη ε hε

end TwoStepConsistency

end Papers.arxiv_2606_09328
