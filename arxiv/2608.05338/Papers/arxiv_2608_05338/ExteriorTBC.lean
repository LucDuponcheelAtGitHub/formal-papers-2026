module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs
public import Papers.arxiv_2608_05338.ExteriorCharRoots

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.LaplaceTransform.BesselKernel

/-!
# Exterior Laplace Solver, Time-Domain `\eqref{tbc1}`, and Repaired TBCs

Formalizes Section 2.2 (`paper.tex:212-292`) of `arXiv:2608.05338v1` under standard Lean axioms:
Laplace transformation of `IsRightExteriorSol`, decaying recurrence solution
$\hat{\Phi}_{J+k}(s) = \xi_+(h, s)^k \hat{\Phi}_J(s)$, DtN symbol identity `\eqref{eq1}`,
time-domain equivalence `\eqref{tbc1}` via Lerch uniqueness, and repaired TBCs
`repairedRightTBC` and `repairedLeftTBC`.

## Main declarations

- `Papers.arxiv_2608_05338.exterior_laplace_of_sol`, `eq_xiPlus_pow_mul_of_recurrence`,
  `complexLaplace_forwardDiff_rightExterior`, `exteriorDtNSymbol_eq_laplace_tbcKernel`
- `Papers.arxiv_2608_05338.forwardDiff_rightExterior_eq_exteriorForwardDtN`,
  `backwardDiff_wholeLattice_eq_repairedRightTBC`,
  `forwardDiff_wholeLattice_zero_eq_repairedLeftTBC`

## Source correspondence

- `\eqref{exterior_laplace}`–`\eqref{eq1}` (`paper.tex:221-254`): `exterior_laplace_of_sol`,
  `eq_xiPlus_pow_mul_of_recurrence`, `complexLaplace_forwardDiff_rightExterior`
- Repaired L278, `\eqref{tbc1}`, and L212–213 (`paper.tex:212-213, 278-290`):
  `exteriorDtNSymbol_eq_laplace_tbcKernel`, `forwardDiff_rightExterior_eq_exteriorForwardDtN`,
  `backwardDiff_wholeLattice_eq_repairedRightTBC`,
  `forwardDiff_wholeLattice_zero_eq_repairedLeftTBC`
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Topology

/-- Laplace-transformed exterior difference equation `\eqref{exterior_laplace}`
(`paper.tex:221-225`): for every $j > J$,
$\frac{1}{2 h^2}(\hat{\Phi}_{j-1}(s) - 2\hat{\Phi}_j(s) + \hat{\Phi}_{j+1}(s))
+ \mathrm{i} s \hat{\Phi}_j(s) = 0$. -/
theorem exterior_laplace_of_sol {h : ℝ} {J : ℤ} {Ψ_J : ℝ → ℂ} {Φ : ℤ → ℝ → ℂ}
    (hsol : IsRightExteriorSol h J Ψ_J Φ) {s : ℂ}
    (hΦ_int : ∀ j : ℤ, J ≤ j →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Φ j t) (Ioi 0)) :
    ∀ j : ℤ, J < j →
      discreteLaplacian h (fun k ↦ LaplaceTransform.complexLaplace (Φ k) s) j +
        Complex.I * s * LaplaceTransform.complexLaplace (Φ j) s = 0 := by
  obtain ⟨hh, hcont, hschrod, hinit, -, -⟩ := isRightExteriorSol_iff.mp hsol
  intro j hj
  have hjm : J ≤ j - 1 := by omega
  have hjle : J ≤ j := hj.le
  have hjp : J ≤ j + 1 := by omega
  let f' : ℝ → ℂ := fun t ↦ Complex.I * discreteLaplacian h (fun k ↦ Φ k t) j
  have hf'_eq : f' = fun t ↦ (Complex.I / ((2 : ℂ) * (h : ℂ) ^ 2)) *
      (Φ (j - 1) t - 2 * Φ j t + Φ (j + 1) t) := by
    ext t
    simp only [f', discreteLaplacian_def]
    ring
  have h2_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (2 * Φ j t)) (Ioi 0) := by
    have hmul : IntegrableOn (fun t : ℝ ↦ 2 * (Complex.exp (-s * (t : ℂ)) * Φ j t)) (Ioi 0) :=
      (hΦ_int j hjle).const_mul 2
    exact hmul.congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f' t) (Ioi 0) := by
    have hcomb : IntegrableOn (fun t : ℝ ↦
        (Complex.I / ((2 : ℂ) * (h : ℂ) ^ 2)) *
          ((Complex.exp (-s * (t : ℂ)) * Φ (j - 1) t -
            Complex.exp (-s * (t : ℂ)) * (2 * Φ j t)) +
            Complex.exp (-s * (t : ℂ)) * Φ (j + 1) t)) (Ioi 0) :=
      (((hΦ_int (j - 1) hjm).sub h2_int).add (hΦ_int (j + 1) hjp)).const_mul _
    refine hcomb.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hf'_eq]
    ring
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (Φ j) (f' t) t := fun t ht ↦
    (isDiscreteSchrodingerAt_iff.mp (hschrod j hj t ht))
  have hL_deriv := LaplaceTransform.complexLaplace_deriv_eq (hcont j hjle) hderiv
    (hΦ_int j hjle) hf'_int
  rw [hinit j hjle, sub_zero] at hL_deriv
  have hL_f' : LaplaceTransform.complexLaplace f' s =
      Complex.I * discreteLaplacian h (fun k ↦ LaplaceTransform.complexLaplace (Φ k) s) j := by
    have hsub_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (Φ (j - 1) - (2 : ℂ) • Φ j) t) (Ioi 0) :=
      ((hΦ_int (j - 1) hjm).sub h2_int).congr_fun
        (fun t _ ↦ by simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring) measurableSet_Ioi
    have h1 := LaplaceTransform.complexLaplace_sub (g := (2 : ℂ) • Φ j)
      (hΦ_int (j - 1) hjm) h2_int
    have h2 := LaplaceTransform.complexLaplace_add hsub_int (hΦ_int (j + 1) hjp)
    have hf'_congr : LaplaceTransform.complexLaplace f' s =
        (Complex.I / ((2 : ℂ) * (h : ℂ) ^ 2)) * LaplaceTransform.complexLaplace
          ((Φ (j - 1) - (2 : ℂ) • Φ j) + Φ (j + 1)) s := by
      rw [← LaplaceTransform.complexLaplace_const_mul]
      refine LaplaceTransform.complexLaplace_congr_Ioi fun t _ ↦ ?_
      rw [hf'_eq]
      simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf'_congr, h2, h1, LaplaceTransform.complexLaplace_smul, discreteLaplacian_def]
    ring
  rw [hL_f'] at hL_deriv
  have hmul_I := congrArg (fun z : ℂ ↦ -Complex.I * z) hL_deriv
  linear_combination hmul_I +
    discreteLaplacian h (fun k ↦ LaplaceTransform.complexLaplace (Φ k) s) j * Complex.I_sq

/-- Unique decaying solution of the transformed exterior second-order difference equation on
$j \ge J$: $a_{J + k} = \xi_+(h, s)^k a_J$ for all $k \in \mathbb{N}$
(`paper.tex:233-246`). -/
theorem eq_xiPlus_pow_mul_of_recurrence {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) (J : ℤ)
    {a : ℤ → ℂ}
    (hrec : ∀ j : ℤ, J < j → discreteLaplacian h a j + Complex.I * s * a j = 0)
    (hlim : Tendsto (fun k : ℕ ↦ a (J + (k : ℤ))) atTop (𝓝 0)) :
    ∀ k : ℕ, a (J + (k : ℤ)) = xiPlus h s ^ k * a J := by
  let r₁ : ℂ := xiPlus h s
  let r₂ : ℂ := xiMinus h s
  let d : ℕ → ℂ := fun k ↦ a (J + (k : ℤ) + 1) - r₁ * a (J + (k : ℤ))
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hd_step : ∀ k : ℕ, d (k + 1) = r₂ * d k := fun k ↦ by
    have hk := hrec (J + (k : ℤ) + 1) (by omega)
    rw [discreteLaplacian_def] at hk
    have hk_alg : a (J + (k : ℤ)) -
        2 * (1 - Complex.I * (h : ℂ) ^ 2 * s) * a (J + (k : ℤ) + 1) +
        a (J + (k : ℤ) + 2) = 0 := by
      have hmul := congrArg (fun z : ℂ ↦ 2 * (h : ℂ) ^ 2 * z) hk
      have hidx1 : J + (k : ℤ) + 1 - 1 = J + (k : ℤ) := by omega
      have hidx2 : J + (k : ℤ) + 1 + 1 = J + (k : ℤ) + 2 := by omega
      rw [hidx1, hidx2] at hmul
      field_simp [hc] at hmul
      linear_combination hmul
    have hadd := xiPlus_add_xiMinus h s
    have hmul := xiPlus_mul_xiMinus h s
    dsimp only [d, r₁, r₂]
    have hidx : J + ((k + 1 : ℕ) : ℤ) = J + (k : ℤ) + 1 := by push_cast; omega
    have hidx2 : J + (k : ℤ) + 1 + 1 = J + (k : ℤ) + 2 := by omega
    rw [hidx, hidx2]
    linear_combination hk_alg - a (J + (k : ℤ) + 1) * hadd + a (J + (k : ℤ)) * hmul
  have hd_pow : ∀ k : ℕ, d k = r₂ ^ k * d 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hd_step k, ih, pow_succ']; ring
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun k : ℕ ↦ a (J + (k : ℤ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_add_atTop_iff_nat 1).mpr hlim
      refine h.congr fun k ↦ ?_
      congr 1; omega
    simpa [d] using hlim1.sub (hlim.const_mul r₁)
  have hd0 : d 0 = 0 := by
    have hr2_le : 1 ≤ ‖r₂‖ := (one_lt_norm_xiMinus hh hs).le
    have hnorm_le : ∀ k : ℕ, ‖d 0‖ ≤ ‖d k‖ := fun k ↦ by
      rw [hd_pow k, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr2_le)
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖d k‖) atTop (𝓝 0) :=
      (continuous_norm.tendsto 0).comp hd_lim |>.trans (by simp)
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim hnorm_le)
  have hd_zero : ∀ k : ℕ, a (J + (k : ℤ) + 1) = r₁ * a (J + (k : ℤ)) := fun k ↦ by
    have hk : d k = 0 := by rw [hd_pow k, hd0, mul_zero]
    exact sub_eq_zero.mp hk
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hidx : J + ((k + 1 : ℕ) : ℤ) = J + (k : ℤ) + 1 := by push_cast; omega
      rw [hidx, hd_zero k, ih, pow_succ']
      ring

/-- Laplace-transformed exterior Dirichlet-to-Neumann relation `\eqref{eq1}` (`paper.tex:249-254`):
$\mathcal{L}[D_x^+ \Phi_J](s) = \frac{\xi_+(h, s) - 1}{h}\,\mathcal{L}[\Psi_J](s)$. -/
theorem complexLaplace_forwardDiff_rightExterior {h : ℝ} {J : ℤ} {Ψ_J : ℝ → ℂ}
    {Φ : ℤ → ℝ → ℂ} (hsol : IsRightExteriorSol h J Ψ_J Φ) {s : ℂ} (hs : 0 < s.re)
    (hΦ_int : ∀ j : ℤ, J ≤ j →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Φ j t) (Ioi 0))
    (htend : Tendsto (fun k : ℕ ↦ LaplaceTransform.complexLaplace (Φ (J + (k : ℤ))) s)
      atTop (𝓝 0)) :
    LaplaceTransform.complexLaplace (fun t ↦ forwardDiff h (fun j ↦ Φ j t) J) s =
      exteriorDtNSymbol h s * LaplaceTransform.complexLaplace Ψ_J s := by
  obtain ⟨hh, -, -, -, hbc, -⟩ := isRightExteriorSol_iff.mp hsol
  have hrec := exterior_laplace_of_sol hsol hΦ_int
  have hpow := eq_xiPlus_pow_mul_of_recurrence hh hs J hrec htend
  have h1 := hpow 1
  simp only [Nat.cast_one, pow_one] at h1
  have hJ : LaplaceTransform.complexLaplace (Φ J) s = LaplaceTransform.complexLaplace Ψ_J s :=
    LaplaceTransform.complexLaplace_congr_Ioi fun t ht ↦ hbc t (mem_Ioi.mp ht).le
  have hfwd : LaplaceTransform.complexLaplace (fun t ↦ forwardDiff h (fun j ↦ Φ j t) J) s =
      (LaplaceTransform.complexLaplace (Φ (J + 1)) s -
        LaplaceTransform.complexLaplace (Φ J) s) / (h : ℂ) := by
    have heq : (fun t ↦ forwardDiff h (fun j ↦ Φ j t) J) =
        fun t ↦ (1 / (h : ℂ)) * ((Φ (J + 1) - Φ J) t) := by
      ext t
      rw [forwardDiff_def, Pi.sub_apply]
      ring
    rw [heq, LaplaceTransform.complexLaplace_const_mul,
      LaplaceTransform.complexLaplace_sub (hΦ_int (J + 1) (by omega)) (hΦ_int J le_rfl)]
    ring
  rw [hfwd, h1, hJ, exteriorDtNSymbol_def]
  ring

/-- Repaired Bessel-kernel identity for `exteriorDtNSymbol` (`paper.tex:278, 286-290`):
for $h > 0$ and $\mathrm{Re}(s) > 0$,
$\frac{\xi_+(h, s) - 1}{h} = -\frac{1}{h} + \frac{\mathrm{i}}{h}\,\mathcal{L}[K_h](s)$. -/
theorem exteriorDtNSymbol_eq_laplace_tbcKernel {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    exteriorDtNSymbol h s =
      -(1 / (h : ℂ)) + (Complex.I / (h : ℂ)) * LaplaceTransform.complexLaplace (tbcKernel h) s := by
  rw [exteriorDtNSymbol_def, xiPlus_eq_I_mul_complexLaplace_tbcKernel hh hs]
  ring

private lemma continuousOn_tbcConv (h : ℝ) {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (tbcConv h ψ) (Ici 0) := by
  intro t₀ ht₀
  have ht₀0 : 0 ≤ t₀ := mem_Ici.mp ht₀
  let b : ℝ := t₀ + 1
  have hb : 0 < b := by linarith
  let clamp : ℝ → ℝ := fun τ ↦ max 0 (min b τ)
  have hmem : ∀ τ, clamp τ ∈ Icc 0 b :=
    fun τ ↦ ⟨le_max_left _ _, max_le hb.le (min_le_left _ _)⟩
  let ψext : ℝ → ℂ := fun τ ↦ ψ (clamp τ)
  have hψext_cont : Continuous ψext :=
    hψ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun τ ↦ (hmem τ).1)
  have hψext_eq : EqOn ψext ψ (Icc 0 b) := fun τ hτ ↦ by
    simp [ψext, clamp, min_eq_right hτ.2, max_eq_right hτ.1]
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.mono Icc_subset_Ici_self)
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM_bound 0 ⟨le_rfl, hb.le⟩)
  have hψext_le : ∀ τ, ‖ψext τ‖ ≤ M := fun τ ↦ hM_bound (clamp τ) (hmem τ)
  obtain ⟨K, hK_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_tbcKernel h).continuousOn (s := Icc 0 b)
  have hK_nn : 0 ≤ K := (norm_nonneg (tbcKernel h 0)).trans (hK_bound 0 ⟨le_rfl, hb.le⟩)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) b)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let F : ℝ → ℝ → ℂ :=
    fun t τ ↦ (Ioo 0 t).indicator (fun τ ↦ tbcKernel h (clamp (t - τ)) * ψext τ) τ
  have hdom : Integrable (fun _ : ℝ ↦ K * M) μ := integrable_const (K * M)
  have hcont : Continuous (fun t ↦ ∫ τ, F t τ ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated ?_ ?_ hdom ?_
    · refine Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
      exact ((continuous_tbcKernel h).comp
        (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))).mul
        hψext_cont |>.aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) b))] with τ _
      by_cases hτ : τ ∈ Ioo 0 t
      · simp only [F, indicator_of_mem hτ, norm_mul]
        exact mul_le_mul (hK_bound (clamp (t - τ)) (hmem _)) (hψext_le τ)
          (norm_nonneg _) hK_nn
      · simp only [F, indicator_of_notMem hτ, norm_zero]
        exact mul_nonneg hK_nn hM_nn
    · have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ x₀ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) b)),
        ae_restrict_of_ae hne] with τ hτ hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hpt : ContinuousAt (fun t ↦ tbcKernel h (clamp (t - τ)) * ψext τ) x₀ :=
          ((continuous_tbcKernel h).continuousAt.comp
            (continuousAt_const.max (continuousAt_const.min
              (continuousAt_id.sub continuousAt_const)))).mul continuousAt_const
        refine hpt.congr ?_
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [F, indicator_of_mem (s := Ioo 0 t) ⟨hτ.1, mem_Ioi.mp ht⟩]
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [Iio_mem_nhds hgt] with t ht
        simp only [F]
        rw [indicator_of_notMem (s := Ioo 0 t) fun hmem' ↦ by linarith [hmem'.2, mem_Iio.mp ht]]
  have heq : EqOn (fun t ↦ ∫ τ, F t τ ∂μ) (tbcConv h ψ) (Icc 0 b) := fun t ht ↦ by
    have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) b := Ioo_subset_Ioo_right ht.2
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      tbcConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have h1 : t - τ ∈ Icc 0 b := ⟨sub_nonneg.mpr hτ.2.le, by linarith [hτ.1, ht.2]⟩
    have h2 : τ ∈ Icc 0 b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    rw [show clamp (t - τ) = t - τ by simp [clamp, min_eq_right h1.2, max_eq_right h1.1],
      hψext_eq h2]
  have hmem_nhds : Icc (0 : ℝ) b ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Iio b, isOpen_Iio, show t₀ < b by linarith, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  have hc : ContinuousWithinAt (tbcConv h ψ) (Icc 0 b) t₀ :=
    hcont.continuousWithinAt.congr (fun y hy ↦ (heq hy).symm) (heq ⟨ht₀0, by linarith⟩).symm
  exact (continuousWithinAt_inter' hmem_nhds).mp (hc.mono inter_subset_right)

private lemma integrableOn_tbcKernel_of_re_pos {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * tbcKernel h t) (Ioi 0) := by
  have h1 := LaplaceTransform.integrableOn_cexp_neg_mul_besselJOneDiv
    (inv_pos.mpr (sq_pos_of_pos hh)) (s := s + Complex.I / (h : ℂ) ^ 2) (by
      have him : (Complex.I / (h : ℂ) ^ 2).re = 0 := by
        rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
        ring
      simp [Complex.add_re, him, hs.le])
  refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [tbcKernel_def, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma integrableOn_of_exp_bound {f : ℝ → ℂ} {s : ℂ} {C α : ℝ} (_hC : 0 ≤ C)
    (hα : α < s.re) (hcont : ContinuousOn f (Ici 0))
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (α * t)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0) := by
  have hσ : 0 < s.re - α := sub_pos.mpr hα
  have h0 : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-((s.re - α) * t))) (Ioi 0) := by
    have hmul : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s.re - α) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0).const_mul C
    exact hmul.congr_fun (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine h0.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
  calc Real.exp (-s.re * t) * ‖f t‖
      ≤ Real.exp (-s.re * t) * (C * Real.exp (α * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht0.le) (Real.exp_pos _).le
    _ = C * (Real.exp (-s.re * t) * Real.exp (α * t)) := by ring
    _ = C * Real.exp (-((s.re - α) * t)) := by rw [← Real.exp_add]; congr 2; ring

private lemma tendsto_complexLaplace_of_memℓp_of_exp_bound {J : ℤ} {Φ : ℤ → ℝ → ℂ} {s : ℂ}
    {C α : ℝ} (hC : 0 ≤ C) (hα : α < s.re)
    (hcont : ∀ j : ℤ, J ≤ j → ContinuousOn (Φ j) (Ici 0))
    (hℓ2 : ∀ t : ℝ, 0 ≤ t → Memℓp (fun k : ℕ ↦ Φ (J + (k : ℤ)) t) 2)
    (hbound : ∀ j : ℤ, J ≤ j → ∀ t : ℝ, 0 ≤ t → ‖Φ j t‖ ≤ C * Real.exp (α * t)) :
    Tendsto (fun k : ℕ ↦ LaplaceTransform.complexLaplace (Φ (J + (k : ℤ))) s) atTop (𝓝 0) := by
  have hσ : 0 < s.re - α := sub_pos.mpr hα
  let dom : ℝ → ℝ := fun t ↦ C * Real.exp (-((s.re - α) * t))
  have hdom_int : Integrable dom (volume.restrict (Ioi 0)) := by
    have hmul : Integrable (fun t : ℝ ↦ C * Real.exp (-(s.re - α) * t))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0).const_mul C
    exact hmul.congr (ae_of_all _ fun t ↦ by dsimp only [dom]; rw [neg_mul])
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Φ (J + (k : ℤ)) t)
      (volume.restrict (Ioi 0)) := fun k ↦
    (integrableOn_of_exp_bound hC hα (hcont (J + (k : ℤ)) (by omega))
      (hbound (J + (k : ℤ)) (by omega))).aestronglyMeasurable
  have hle : ∀ k : ℕ, ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Complex.exp (-s * (t : ℂ)) * Φ (J + (k : ℤ)) t‖ ≤ dom t := by
    intro k
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
    calc Real.exp (-s.re * t) * ‖Φ (J + (k : ℤ)) t‖
        ≤ Real.exp (-s.re * t) * (C * Real.exp (α * t)) :=
          mul_le_mul_of_nonneg_left (hbound (J + (k : ℤ)) (by omega) t ht0.le)
            (Real.exp_pos _).le
      _ = dom t := by dsimp only [dom]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hlim : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun k : ℕ ↦ Complex.exp (-s * (t : ℂ)) * Φ (J + (k : ℤ)) t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hsum : Summable fun k : ℕ ↦ ‖Φ (J + (k : ℤ)) t‖ ^ (2 : ℝ) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).mp (hℓ2 t ht0.le)
    have hsq_lim : Tendsto (fun k : ℕ ↦ ‖Φ (J + (k : ℤ)) t‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Real.rpow_two] using hsum.tendsto_atTop_zero
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖Φ (J + (k : ℤ)) t‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
    have hΦ_lim : Tendsto (fun k : ℕ ↦ Φ (J + (k : ℤ)) t) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
    simpa only [mul_zero] using hΦ_lim.const_mul (Complex.exp (-s * (t : ℂ)))
  have hres := tendsto_integral_of_dominated_convergence dom hmeas hdom_int hle hlim
  simpa only [LaplaceTransform.complexLaplace_def, integral_zero] using hres

private lemma integrableOn_re_of_complex {f : ℝ → ℂ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * (f t).re) (Ioi 0) := by
  have h : IntegrableOn
      (fun t : ℝ ↦ Complex.reCLM (Complex.exp (-(s : ℂ) * (t : ℂ)) * f t)) (Ioi 0) :=
    Complex.reCLM.integrable_comp hf
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma integrableOn_im_of_complex {f : ℝ → ℂ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * (f t).im) (Ioi 0) := by
  have h : IntegrableOn
      (fun t : ℝ ↦ Complex.imCLM (Complex.exp (-(s : ℂ) * (t : ℂ)) * f t)) (Ioi 0) :=
    Complex.imCLM.integrable_comp hf
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [Complex.imCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma complexLaplace_re_eq {f : ℝ → ℂ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0)) :
    (LaplaceTransform.complexLaplace f (s : ℂ)).re =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * (f t).re := by
  rw [LaplaceTransform.complexLaplace_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma complexLaplace_im_eq {f : ℝ → ℂ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0)) :
    (LaplaceTransform.complexLaplace f (s : ℂ)).im =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * (f t).im := by
  rw [LaplaceTransform.complexLaplace_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [Complex.imCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma memℓp_comp_of_injective {α β E : Type*} [NormedAddCommGroup E]
    (f : β → E) (g : α → β) (hf : Memℓp f 2) (hg : Function.Injective g) :
    Memℓp (fun a ↦ f (g a)) 2 := by
  rw [memℓp_gen_iff (p := 2) (by norm_num)] at hf ⊢
  exact hf.comp_injective hg

/-- Time-domain equivalence `\eqref{tbc1}` (`paper.tex:286-290`) for the right exterior
forward difference: for any continuous, exponentially bounded right-exterior solution
`IsRightExteriorSol h J Ψ_J Φ`,
$D_x^+ \Phi_J(t) = -\frac{1}{h} \Psi_J(t)
+ \frac{\mathrm{i}}{h}\int_0^t K_h(t - \tau)\Psi_J(\tau)\,\mathrm{d}\tau$
for all $t \ge 0$. -/
theorem forwardDiff_rightExterior_eq_exteriorForwardDtN {h : ℝ} {J : ℤ} {Ψ_J : ℝ → ℂ}
    {Φ : ℤ → ℝ → ℂ} (hsol : IsRightExteriorSol h J Ψ_J Φ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hbound : ∃ C ≥ 0, ∃ α < s₀, ∀ j : ℤ, J ≤ j → ∀ t : ℝ, 0 ≤ t →
      ‖Φ j t‖ ≤ C * Real.exp (α * t)) :
    ∀ t : ℝ, 0 ≤ t → forwardDiff h (fun j ↦ Φ j t) J = exteriorForwardDtN h Ψ_J t := by
  obtain ⟨hh, hcont, -, hinit, hbc, hℓ2⟩ := isRightExteriorSol_iff.mp hsol
  obtain ⟨C, hC, α, hα, hbd⟩ := hbound
  let f : ℝ → ℂ := fun t ↦ forwardDiff h (fun j ↦ Φ j t) J
  let g : ℝ → ℂ := exteriorForwardDtN h Ψ_J
  have hΨ_cont : ContinuousOn Ψ_J (Ici 0) :=
    (hcont J le_rfl).congr fun t ht ↦ (hbc t (mem_Ici.mp ht)).symm
  have hconv_cont : ContinuousOn (tbcConv h Ψ_J) (Ici 0) := continuousOn_tbcConv h hΨ_cont
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have hf_cont_Ici : ContinuousOn f (Ici 0) := by
      have heq : f = fun t ↦ (Φ (J + 1) t - Φ J t) / (h : ℂ) := by
        ext t; exact forwardDiff_def h (fun j ↦ Φ j t) J
      rw [heq]
      exact ((hcont (J + 1) (by omega)).sub (hcont J le_rfl)).div_const (h : ℂ)
    exact hf_cont_Ici.mono Ioi_subset_Ici_self
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have hg_cont_Ici : ContinuousOn g (Ici 0) := by
      have heq : g = fun t ↦ -(1 / (h : ℂ)) * Ψ_J t + (Complex.I / (h : ℂ)) * tbcConv h Ψ_J t := by
        ext t; exact exteriorForwardDtN_def h Ψ_J t
      rw [heq]
      exact (continuousOn_const.mul hΨ_cont).add (continuousOn_const.mul hconv_cont)
    exact hg_cont_Ici.mono Ioi_subset_Ici_self
  have hf_int_s : ∀ s : ℝ, s₀ ≤ s →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0) := by
    intro s hs
    have hαs : α < (s : ℂ).re := by simpa using hα.trans_le hs
    have h1 := integrableOn_of_exp_bound hC hαs (hcont (J + 1) (by omega))
      (hbd (J + 1) (by omega))
    have h2 := integrableOn_of_exp_bound hC hαs (hcont J le_rfl) (hbd J le_rfl)
    have hmul : IntegrableOn (fun t : ℝ ↦ (1 / (h : ℂ)) *
        (Complex.exp (-(s : ℂ) * (t : ℂ)) * Φ (J + 1) t -
          Complex.exp (-(s : ℂ) * (t : ℂ)) * Φ J t)) (Ioi 0) :=
      (h1.sub h2).const_mul (1 / (h : ℂ))
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [forwardDiff_def]
    ring
  have hg_int_s : ∀ s : ℝ, s₀ ≤ s →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * g t) (Ioi 0) := by
    intro s hs
    have hs_pos : 0 < (s : ℂ).re := by simpa using hs₀.trans_le hs
    have hαs : α < (s : ℂ).re := by simpa using hα.trans_le hs
    have hΨ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * Ψ_J t) (Ioi 0) :=
      (integrableOn_of_exp_bound hC hαs (hcont J le_rfl) (hbd J le_rfl)).congr_fun
        (fun t ht ↦ by dsimp only; rw [hbc t (mem_Ioi.mp ht).le]) measurableSet_Ioi
    have hK_int := integrableOn_tbcKernel_of_re_pos hh hs_pos
    have hconv_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * tbcConv h Ψ_J t) (Ioi 0) := by
      simpa only [tbcConv_def] using LaplaceTransform.integrableOn_causalConvolution hK_int hΨ_int
    have hsum : IntegrableOn (fun t : ℝ ↦
        -(1 / (h : ℂ)) * (Complex.exp (-(s : ℂ) * (t : ℂ)) * Ψ_J t) +
          (Complex.I / (h : ℂ)) *
            (Complex.exp (-(s : ℂ) * (t : ℂ)) * tbcConv h Ψ_J t)) (Ioi 0) :=
      (hΨ_int.const_mul (-(1 / (h : ℂ)))).add (hconv_int.const_mul (Complex.I / (h : ℂ)))
    refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [exteriorForwardDtN_def]
    ring
  have hlap_eq : ∀ s : ℝ, s₀ ≤ s →
      LaplaceTransform.complexLaplace f (s : ℂ) = LaplaceTransform.complexLaplace g (s : ℂ) := by
    intro s hs
    have hs_pos : 0 < (s : ℂ).re := by simpa using hs₀.trans_le hs
    have hαs : α < (s : ℂ).re := by simpa using hα.trans_le hs
    have hΦ_int : ∀ j : ℤ, J ≤ j →
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * Φ j t) (Ioi 0) :=
      fun j hj ↦ integrableOn_of_exp_bound hC hαs (hcont j hj) (hbd j hj)
    have htend : Tendsto (fun k : ℕ ↦ LaplaceTransform.complexLaplace (Φ (J + (k : ℤ))) (s : ℂ))
        atTop (𝓝 0) :=
      tendsto_complexLaplace_of_memℓp_of_exp_bound hC hαs hcont hℓ2 hbd
    have hL_f := complexLaplace_forwardDiff_rightExterior hsol hs_pos hΦ_int htend
    have hΨ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * Ψ_J t) (Ioi 0) :=
      (hΦ_int J le_rfl).congr_fun
        (fun t ht ↦ by dsimp only; rw [hbc t (mem_Ioi.mp ht).le]) measurableSet_Ioi
    have hK_int := integrableOn_tbcKernel_of_re_pos hh hs_pos
    have hconv_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * tbcConv h Ψ_J t) (Ioi 0) := by
      simpa only [tbcConv_def] using LaplaceTransform.integrableOn_causalConvolution hK_int hΨ_int
    have hconv_eq : tbcConv h Ψ_J = fun t ↦ ∫ τ in Ioo (0 : ℝ) t, tbcKernel h (t - τ) * Ψ_J τ :=
      funext (tbcConv_def h Ψ_J)
    have hL_conv : LaplaceTransform.complexLaplace (tbcConv h Ψ_J) (s : ℂ) =
        LaplaceTransform.complexLaplace (tbcKernel h) (s : ℂ) *
          LaplaceTransform.complexLaplace Ψ_J (s : ℂ) := by
      rw [hconv_eq]
      exact LaplaceTransform.complexLaplace_causalConvolution hK_int hΨ_int
    have hL_g : LaplaceTransform.complexLaplace g (s : ℂ) =
        -(1 / (h : ℂ)) * LaplaceTransform.complexLaplace Ψ_J (s : ℂ) +
          (Complex.I / (h : ℂ)) * LaplaceTransform.complexLaplace (tbcConv h Ψ_J) (s : ℂ) := by
      have hg_eq : g = ((-(1 / (h : ℂ))) • Ψ_J) + ((Complex.I / (h : ℂ)) • tbcConv h Ψ_J) := by
        ext t
        dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact exteriorForwardDtN_def h Ψ_J t
      have h1 : IntegrableOn
          (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((-(1 / (h : ℂ))) • Ψ_J) t) (Ioi 0) :=
        IntegrableOn.congr_fun (hΨ_int.const_mul (-(1 / (h : ℂ))))
          (fun t _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring) measurableSet_Ioi
      have h2 : IntegrableOn
          (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((Complex.I / (h : ℂ)) • tbcConv h Ψ_J) t)
          (Ioi 0) :=
        IntegrableOn.congr_fun (hconv_int.const_mul (Complex.I / (h : ℂ)))
          (fun t _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring) measurableSet_Ioi
      rw [hg_eq, LaplaceTransform.complexLaplace_add h1 h2,
        LaplaceTransform.complexLaplace_smul, LaplaceTransform.complexLaplace_smul]
    rw [hL_f, exteriorDtNSymbol_eq_laplace_tbcKernel hh hs_pos, hL_g, hL_conv]
    ring
  have hre_on := eq_of_laplace_eq_of_continuousOn
    (Complex.continuous_re.comp_continuousOn hf_cont)
    (Complex.continuous_re.comp_continuousOn hg_cont)
    (integrableOn_re_of_complex (hf_int_s s₀ le_rfl))
    (integrableOn_re_of_complex (hg_int_s s₀ le_rfl))
    (fun s hs ↦ by
      dsimp [Function.comp]
      rw [← complexLaplace_re_eq (hf_int_s s hs), ← complexLaplace_re_eq (hg_int_s s hs),
        hlap_eq s hs])
  have him_on := eq_of_laplace_eq_of_continuousOn
    (Complex.continuous_im.comp_continuousOn hf_cont)
    (Complex.continuous_im.comp_continuousOn hg_cont)
    (integrableOn_im_of_complex (hf_int_s s₀ le_rfl))
    (integrableOn_im_of_complex (hg_int_s s₀ le_rfl))
    (fun s hs ↦ by
      dsimp [Function.comp]
      rw [← complexLaplace_im_eq (hf_int_s s hs), ← complexLaplace_im_eq (hg_int_s s hs),
        hlap_eq s hs])
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hf0 : f 0 = 0 := by
      simp [f, forwardDiff_def, hinit (J + 1) (by omega), hinit J le_rfl]
    have hg0 : g 0 = 0 := by
      simp [g, exteriorForwardDtN_def, tbcConv_def, ← hbc 0 le_rfl, hinit J le_rfl]
    exact hf0.trans hg0.symm
  · exact Complex.ext (hre_on ht_pos) (him_on ht_pos)

/-- Repaired exact right transparent boundary condition (`paper.tex:212, 286`):
for any exponentially bounded whole-lattice solution $\Psi$ with zero right-exterior initial
data $\Psi_j(0) = 0$ ($j \ge J$),
$D_x^- \Psi_J(t) = 2\mathrm{i} h \frac{d\Psi_J}{dt}(t) + \mathrm{exteriorForwardDtN}\ h\ \Psi_J\ t$
for all $t > 0$. -/
theorem backwardDiff_wholeLattice_eq_repairedRightTBC {h : ℝ} (J : ℤ) {Ψ : ℤ → ℝ → ℂ}
    (hsol : IsWholeLatticeSchrodingerSol h Ψ) (hinit : ∀ j : ℤ, J ≤ j → Ψ j 0 = 0)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hbound : ∃ C ≥ 0, ∃ α < s₀, ∀ j : ℤ, J ≤ j → ∀ t : ℝ, 0 ≤ t →
      ‖Ψ j t‖ ≤ C * Real.exp (α * t))
    {t : ℝ} (ht : 0 < t) :
    backwardDiff h (fun j ↦ Ψ j t) J = repairedRightTBC h (Ψ J) t := by
  obtain ⟨hh, hℓ2, hcont, hschrod⟩ := isWholeLatticeSchrodingerSol_iff.mp hsol
  have hext : IsRightExteriorSol h J (Ψ J) Ψ := by
    rw [isRightExteriorSol_iff]
    refine ⟨hh, fun j _ ↦ hcont j, fun j _ τ hτ ↦ hschrod j τ hτ, hinit, fun _ _ ↦ rfl,
      fun τ hτ ↦ memℓp_comp_of_injective (fun j ↦ Ψ j τ) (fun k : ℕ ↦ J + (k : ℤ))
        (hℓ2 τ hτ) fun a b hab ↦ by dsimp only at hab; omega⟩
  have hfwd := forwardDiff_rightExterior_eq_exteriorForwardDtN hext hs₀ hbound t ht.le
  obtain ⟨_, heq⟩ := isDiscreteSchrodingerAt_iff_deriv.mp (hschrod J t ht)
  rw [discreteLaplacian_eq_forward_sub_backward hh.ne'] at heq
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hmul := congrArg (fun z : ℂ ↦ 2 * (h : ℂ) * z) heq
  field_simp [hc] at hmul
  rw [mul_zero] at hmul
  rw [repairedRightTBC_def, ← hfwd]
  linear_combination -hmul

/-- Repaired exact left transparent boundary condition (`paper.tex:213`):
for any exponentially bounded whole-lattice solution $\Psi$ with zero left-exterior initial
data $\Psi_j(0) = 0$ ($j \le 0$),
$D_x^+ \Psi_0(t) = -2\mathrm{i} h \frac{d\Psi_0}{dt}(t) - \mathrm{exteriorForwardDtN}\ h\ \Psi_0\ t$
for all $t > 0$. -/
theorem forwardDiff_wholeLattice_zero_eq_repairedLeftTBC {h : ℝ} {Ψ : ℤ → ℝ → ℂ}
    (hsol : IsWholeLatticeSchrodingerSol h Ψ) (hinit : ∀ j : ℤ, j ≤ 0 → Ψ j 0 = 0)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hbound : ∃ C ≥ 0, ∃ α < s₀, ∀ j : ℤ, j ≤ 0 → ∀ t : ℝ, 0 ≤ t →
      ‖Ψ j t‖ ≤ C * Real.exp (α * t))
    {t : ℝ} (ht : 0 < t) :
    forwardDiff h (fun j ↦ Ψ j t) 0 = repairedLeftTBC h (Ψ 0) t := by
  obtain ⟨hh, hℓ2, hcont, hschrod⟩ := isWholeLatticeSchrodingerSol_iff.mp hsol
  let Ψ_refl : ℤ → ℝ → ℂ := fun k τ ↦ Ψ (-k) τ
  have hext : IsRightExteriorSol h 0 (Ψ 0) Ψ_refl := by
    rw [isRightExteriorSol_iff]
    refine ⟨hh, fun k _ ↦ hcont (-k), fun k _ τ hτ ↦ ?_, fun k hk ↦ hinit (-k) (by omega),
      fun _ _ ↦ by simp [Ψ_refl],
      fun τ hτ ↦ memℓp_comp_of_injective (fun j ↦ Ψ j τ) (fun k : ℕ ↦ -(0 + (k : ℤ)))
        (hℓ2 τ hτ) fun a b hab ↦ by dsimp only at hab; omega⟩
    rw [isDiscreteSchrodingerAt_iff]
    have hlap : discreteLaplacian h (fun m ↦ Ψ_refl m τ) k =
        discreteLaplacian h (fun m ↦ Ψ m τ) (-k) := by
      simp only [Ψ_refl, discreteLaplacian_def]
      have h1 : -k - 1 = -(k + 1) := by omega
      have h2 : -k + 1 = -(k - 1) := by omega
      rw [h1, h2]
      ring
    rw [hlap]
    exact isDiscreteSchrodingerAt_iff.mp (hschrod (-k) τ hτ)
  have hbound_refl : ∃ C ≥ 0, ∃ α < s₀, ∀ k : ℤ, 0 ≤ k → ∀ τ : ℝ, 0 ≤ τ →
      ‖Ψ_refl k τ‖ ≤ C * Real.exp (α * τ) := by
    obtain ⟨C, hC, α, hα, hbd⟩ := hbound
    exact ⟨C, hC, α, hα, fun k hk τ hτ ↦ hbd (-k) (by omega) τ hτ⟩
  have hfwd_refl := forwardDiff_rightExterior_eq_exteriorForwardDtN hext hs₀ hbound_refl t ht.le
  have hneg_bwd : forwardDiff h (fun k ↦ Ψ_refl k t) 0 = -backwardDiff h (fun j ↦ Ψ j t) 0 := by
    rw [forwardDiff_def, backwardDiff_def]
    simp only [Ψ_refl, zero_add, neg_zero, zero_sub]
    ring
  rw [hneg_bwd] at hfwd_refl
  obtain ⟨_, heq⟩ := isDiscreteSchrodingerAt_iff_deriv.mp (hschrod 0 t ht)
  rw [discreteLaplacian_eq_forward_sub_backward hh.ne'] at heq
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hmul := congrArg (fun z : ℂ ↦ 2 * (h : ℂ) * z) heq
  field_simp [hc] at hmul
  rw [mul_zero] at hmul
  rw [repairedLeftTBC_def]
  have hbwd : backwardDiff h (fun j ↦ Ψ j t) 0 = -exteriorForwardDtN h (Ψ 0) t := by
    linear_combination -hfwd_refl
  rw [hbwd] at hmul
  linear_combination hmul

end Papers.arxiv_2608_05338

end
