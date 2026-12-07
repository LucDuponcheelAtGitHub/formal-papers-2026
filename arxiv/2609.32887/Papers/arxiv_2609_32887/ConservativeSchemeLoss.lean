module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Ferenc Izsák, Vendel P.
   Kupás, "Neural Network-Assisted Refinement of Traditional Schemes for One-Dimensional Scalar
   Conservation Laws", arXiv:2609.32887v1, https://arxiv.org/abs/2609.32887v1, DOI:
   https://doi.org/10.1007/s10444-026-10357-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2609_32887.GodunovClosedForm
public import Papers.arxiv_2609_32887.PiecewiseLimiter

/-!
# Conservative Finite-Volume Residual Schemes, Sweby TVD Bounds, and TV-Regularized Loss

Formalization of non-uniform and general-stencil conservative finite-volume updates, deep
$N$-step residual time marching, MUSCL cell-edge reconstructions, complete four-quadrant formulas
and the Sweby TVD hierarchy for classical piecewise-linear limiters, the sharp-CFL local-Lipschitz
Godunov $N$-step invariant-domain and total-variation-diminishing (TVD) theorem, the finite-grid
total-variation `Seminorm`, the TV-regularized Euclidean $L^2$ training loss, the five-epoch
relative stopping criterion, and unrolled network depth and discretization identities from
Fekete, Izsák, and Kupás (`main.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_32887`:

- **Non-uniform conservative updates and deep $N$-step residual time marching**:
  `nonuniformConservativeStep`, `nonuniformConservativeStep_def`,
  `nonuniformConservativeStep_apply`, `nonuniformConservativeStep_zero_dt`,
  `nonuniformConservativeStep_const_cellLen`, `sum_Icc_nonuniformConservativeStep`,
  `sum_Icc_nonuniformConservativeStep_eq_of_flux_eq`, `generalFVStep`, `generalFVStep_def`,
  `generalFVStep_apply`, `generalFVStep_zero_lam`, `generalFVStep_twoPoint_eq_conservativeFVStep`,
  `sum_Icc_generalFVStep`, `sum_Icc_generalFVStep_eq_of_flux_eq`, `fvDeepMarch`,
  `fvDeepMarch_def`, `fvDeepMarch_zero`, `fvDeepMarch_succ`,
  `fvDeepMarch_twoPoint_eq_iterate_conservativeFVStep`, `sum_Icc_fvDeepMarch_eq_of_flux_eq`,
  `periodic_generalFVStep`, `periodic_fvDeepMarch`, `sum_Icc_fvDeepMarch_periodic`.
- **MUSCL cell-edge reconstruction, 4-quadrant limiters, and Sweby TVD hierarchy**:
  `limiterLeftEdge`, `limiterLeftEdge_def`, `limiterRightEdge`, `limiterRightEdge_def`,
  `limiterLeftEdge_const`, `limiterRightEdge_const`, `limiterLeftEdge_add_limiterRightEdge_div_two`,
  `limiterLeftEdge_eq_of_extremum`, `limiterRightEdge_eq_of_extremum`,
  `limiterLeftEdge_paperMinmod_eq_musclLeftPlus`, `limiterRightEdge_paperMinmod_eq_musclRightMinus`,
  `reconstructedSlope_paperMC_eq_zero_of_mul_nonpos`, `reconstructedSlope_paperMC_of_nonpos`,
  `reconstructedSlope_paperMC_all`, `reconstructedSlope_paperSuperbee_eq_zero_of_mul_nonpos`,
  `reconstructedSlope_paperSuperbee_of_nonpos`, `reconstructedSlope_paperSuperbee_all`,
  `reconstructedSlope_self`, `limiterLeftEdge_affine`, `limiterRightEdge_affine`,
  `piecewiseLinearLimiter_paperMinmod_half`, `piecewiseLinearLimiter_paperMC_half`,
  `piecewiseLinearLimiter_paperSuperbee_half`, `swebyUpperEnvelope`, `swebyUpperEnvelope_def`,
  `swebyUpperEnvelope_of_mem_Icc`, `swebyUpperEnvelope_of_notMem_Icc`, `swebyUpperEnvelope_zero`,
  `swebyUpperEnvelope_one`, `swebyUpperEnvelope_symm`, `IsSwebyTVDLimiter`,
  `isSwebyTVDLimiter_def`, `isSwebyTVDLimiter_iff`, `piecewiseLinearLimiter_paper_hierarchy`,
  `isSwebyTVDLimiter_paperMinmod`, `isSwebyTVDLimiter_paperMC`,
  `isSwebyTVDLimiter_paperSuperbee`, `not_isSwebyTVDLimiter_const_one`,
  `piecewiseLinearLimiter_paper_quarter`, `piecewiseLinearLimiter_paper_third`,
  `limiterLeftEdge_mem_uIcc`, `limiterRightEdge_mem_uIcc`, `limiterLeftEdge_mem_Icc`,
  `limiterRightEdge_mem_Icc`.
- **Sharp-CFL local-Lipschitz Godunov $N$-step invariant-domain and TVD theorem**:
  `godunovFlux_mono_left_on_Icc`, `godunovFlux_anti_right_on_Icc`,
  `conservativeFVStep_godunovFlux_mono_threePoint`, `conservativeFVStep_godunovFlux_mem_Icc`,
  `iterate_conservativeFVStep_godunovFlux_mem_Icc`,
  `hasBoundedDiscreteTV_conservativeFVStep_godunovFlux`,
  `discreteTotalVariation_conservativeFVStep_godunovFlux_le`,
  `hasBoundedDiscreteTV_iterate_conservativeFVStep_godunovFlux`,
  `discreteTotalVariation_iterate_conservativeFVStep_godunovFlux_le`.
- **Finite-grid TV seminorm, TV-regularized Euclidean $L^2$ loss, 5-epoch stop, and complexity**:
  `finiteGridTVSeminorm`, `finiteGridTVSeminorm_apply`, `finiteGridTVSeminorm_succ`,
  `finiteGridTVSeminorm_const`, `exists_ne_zero_finiteGridTVSeminorm_eq_zero`,
  `finiteGridTVSeminorm_step_eq_one`, `extendClampedToInt`, `extendClampedToInt_def`,
  `extendClampedToInt_of_nonpos`, `extendClampedToInt_coe_fin`, `extendClampedToInt_of_ge`,
  `hasBoundedDiscreteTV_extendClampedToInt`, `discreteTotalVariation_extendClampedToInt`,
  `tvRegularizedLoss`, `tvRegularizedLoss_def`, `tvRegularizedLoss_eq_coord_sum`,
  `tvRegularizedLoss_self`, `tvRegularizedLoss_zero_weight`, `tvRegularizedLoss_nonneg`,
  `tvRegularizedLoss_eq_zero_iff`, `tvRegularizedLoss_mono_weight`,
  `norm_sub_sq_lt_tvRegularizedLoss`, `SatisfiesFiveEpochStop`, `satisfiesFiveEpochStop_def`,
  `satisfiesFiveEpochStop_iff`, `satisfiesFiveEpochStop_iff_mul`,
  `not_satisfiesFiveEpochStop_of_lt_five`, `firstStoppingEpoch`, `firstStoppingEpoch_def`,
  `firstStoppingEpoch_spec`, `firstStoppingEpoch_min`, `firstStoppingEpoch_le`,
  `five_le_firstStoppingEpoch`, `not_satisfiesFiveEpochStop_half_pow`,
  `satisfiesFiveEpochStop_geomFloor_fifteen`, `firstStoppingEpoch_geomFloor_eq_fifteen`,
  `godunovUnrolledLayerCount`, `godunovUnrolledLayerCount_def`, `godunovUnrolledLayerCount_zero`,
  `godunovUnrolledLayerCount_succ`, `godunovUnrolledLayerCount_sixtyFour`,
  `reconstructionUnrolledLayerCount`, `reconstructionUnrolledLayerCount_def`,
  `reconstructionUnrolledLayerCount_zero`, `reconstructionUnrolledLayerCount_succ`,
  `reconstructionUnrolledLayerCount_sixtyFour`,
  `godunovUnrolledLayerCount_lt_reconstructionUnrolledLayerCount`,
  `lipschitzOnWith_burgers_Icc_neg_one_one`, `lipschitzOnWith_lwr_Icc_zero_one`,
  `benchmark_mesh_cfl_identities`, `satisfiesCFLCondition_benchmark_burgers`,
  `satisfiesCFLCondition_benchmark_lwr`, `benchmark_burgers_godunov_nonvacuity`.

## Source correspondence

- `main.tex`, `\eqref{cons_form}` (lines 136–154) and residual
  skip-connection time marching `\label{res_fig}`, `\label{res_fig_full}` (lines 326–360, 610–697):
  `nonuniformConservativeStep`, `nonuniformConservativeStep_const_cellLen`,
  `sum_Icc_nonuniformConservativeStep`, `generalFVStep`,
  `generalFVStep_twoPoint_eq_conservativeFVStep`, `fvDeepMarch`,
  `sum_Icc_fvDeepMarch_eq_of_flux_eq`, `periodic_fvDeepMarch`, `sum_Icc_fvDeepMarch_periodic`.
- `main.tex`, `\eqref{final_rec_step}`, `\eqref{slope_basic}`
  (lines 197–212) and limiter comparison `\label{learning_R_sect}`, `\label{tab:cfl_limiters}`
  (lines 1285–1406): `limiterLeftEdge`, `limiterRightEdge`,
  `limiterLeftEdge_add_limiterRightEdge_div_two`, `limiterLeftEdge_eq_of_extremum`,
  `limiterRightEdge_eq_of_extremum`, `limiterLeftEdge_paperMinmod_eq_musclLeftPlus`,
  `limiterRightEdge_paperMinmod_eq_musclRightMinus`, `reconstructedSlope_paperMC_all`,
  `reconstructedSlope_paperSuperbee_all`, `reconstructedSlope_self`, `limiterLeftEdge_affine`,
  `limiterRightEdge_affine`, `swebyUpperEnvelope`, `IsSwebyTVDLimiter`,
  `piecewiseLinearLimiter_paper_hierarchy`, `isSwebyTVDLimiter_paperMinmod`,
  `isSwebyTVDLimiter_paperMC`, `isSwebyTVDLimiter_paperSuperbee`, `limiterLeftEdge_mem_uIcc`,
  `limiterRightEdge_mem_uIcc`.
- `main.tex`, Godunov stability and CFL scaling `\eqref{G_scheme}`
  (lines 156–183, 344–358, 1316–1319): `conservativeFVStep_godunovFlux_mono_threePoint`,
  `iterate_conservativeFVStep_godunovFlux_mem_Icc`,
  `hasBoundedDiscreteTV_iterate_conservativeFVStep_godunovFlux`,
  `discreteTotalVariation_iterate_conservativeFVStep_godunovFlux_le`.
- `main.tex`, TV-regularized loss `\eqref{loss_def}` (lines
  1056–1075), 5-epoch stopping rule `\label{training_sect}` (lines 1184–1189), and discretization /
  unrolled depth `\label{disc_par_sect}`, `\label{table_gr}`, `\label{compare_no_par}` (lines
  1120–1125, 1254–1281, 1511–1567): `finiteGridTVSeminorm`, `extendClampedToInt`,
  `discreteTotalVariation_extendClampedToInt`, `tvRegularizedLoss`,
  `tvRegularizedLoss_eq_coord_sum`, `tvRegularizedLoss_eq_zero_iff`,
  `norm_sub_sq_lt_tvRegularizedLoss`, `SatisfiesFiveEpochStop`, `firstStoppingEpoch`,
  `godunovUnrolledLayerCount`, `reconstructionUnrolledLayerCount`, `benchmark_mesh_cfl_identities`,
  `benchmark_burgers_godunov_nonvacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2609_32887

/-! ### 1. Non-Uniform Conservative Scheme and Deep $N$-Step Residual Time Marching -/

section NonuniformAndDeepMarch

/-- Explicit conservative finite-volume step on a 1D cell partition with cell lengths `cellLen j`
(`|I_j|`) and time step `dt` (`\delta`):
$u_j^{n+1} = u_j^n - \frac{\delta}{|I_j|}(\hat f_{j+1/2} - \hat f_{j-1/2})$, where `flux j` denotes
the interface numerical flux $\hat f_{j+1/2}$. -/
noncomputable def nonuniformConservativeStep (dt : ℝ) (cellLen u flux : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j - (dt / cellLen j) * (flux j - flux (j - 1))
theorem nonuniformConservativeStep_def (dt : ℝ) (cellLen u flux : ℤ → ℝ) :
    nonuniformConservativeStep dt cellLen u flux =
      fun j ↦ u j - (dt / cellLen j) * (flux j - flux (j - 1)) := rfl
@[simp, grind =] theorem nonuniformConservativeStep_apply (dt : ℝ) (cellLen u flux : ℤ → ℝ)
    (j : ℤ) : nonuniformConservativeStep dt cellLen u flux j =
      u j - (dt / cellLen j) * (flux j - flux (j - 1)) := rfl
@[grind =] theorem nonuniformConservativeStep_zero_dt (cellLen u flux : ℤ → ℝ) (j : ℤ) :
    nonuniformConservativeStep 0 cellLen u flux j = u j := by simp

/-- On a uniform grid `cellLen ≡ dx`, `nonuniformConservativeStep` reduces identically to
`NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
theorem nonuniformConservativeStep_const_cellLen (dt dx : ℝ) (u flux : ℤ → ℝ) (j : ℤ) :
    nonuniformConservativeStep dt (fun _ ↦ dx) u flux j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx u flux j := by
  rw [nonuniformConservativeStep_apply, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    smul_eq_mul]

/-- Exact cell-weighted discrete mass conservation on `jMin ≤ jMax` whenever every cell length
`cellLen j` in `[jMin, jMax]` is nonzero:
$\sum_{j=j_-}^{j_+} |I_j| u_j^{n+1} = \sum_{j=j_-}^{j_+} |I_j| u_j^n -
\delta (\hat f_{j_+ + 1/2} - \hat f_{j_- - 1/2})$. -/
theorem sum_Icc_nonuniformConservativeStep (dt : ℝ) {cellLen : ℤ → ℝ} (u flux : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) (hlen : ∀ j ∈ Finset.Icc jMin jMax, cellLen j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax, cellLen j * nonuniformConservativeStep dt cellLen u flux j =
      (∑ j ∈ Finset.Icc jMin jMax, cellLen j * u j) - dt * (flux jMax - flux (jMin - 1)) := by
  have hcongr : ∀ j ∈ Finset.Icc jMin jMax,
      cellLen j * nonuniformConservativeStep dt cellLen u flux j =
        cellLen j * u j - dt * (flux j - flux (j - 1)) := fun j hj ↦ by
    rw [nonuniformConservativeStep_apply, mul_sub, ← mul_assoc, mul_div_cancel₀ dt (hlen j hj)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum,
    NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int flux h]

/-- Exact preservation of cell-weighted discrete mass on `[jMin, jMax]` when outgoing and incoming
boundary fluxes agree (`flux jMax = flux (jMin - 1)`). -/
theorem sum_Icc_nonuniformConservativeStep_eq_of_flux_eq (dt : ℝ) {cellLen : ℤ → ℝ}
    (u flux : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hlen : ∀ j ∈ Finset.Icc jMin jMax, cellLen j ≠ 0) (hflux : flux jMax = flux (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, cellLen j * nonuniformConservativeStep dt cellLen u flux j =
      ∑ j ∈ Finset.Icc jMin jMax, cellLen j * u j := by
  rw [sum_Icc_nonuniformConservativeStep dt u flux h hlen, hflux, sub_self, mul_zero, sub_zero]

/-- Single conservative residual step $u_j \mapsto u_j - \lambda (\hat f_j(u) - \hat f_{j-1}(u))$
for a general interface flux operator `numFlux : (ℤ → ℝ) → ℤ → ℝ` and mesh ratio `lam = \delta / h`.
-/
def generalFVStep (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j - lam * (numFlux u j - numFlux u (j - 1))
theorem generalFVStep_def (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ) :
    generalFVStep lam numFlux u = fun j ↦ u j - lam * (numFlux u j - numFlux u (j - 1)) := rfl
@[simp, grind =] theorem generalFVStep_apply (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ)
    (j : ℤ) : generalFVStep lam numFlux u j = u j - lam * (numFlux u j - numFlux u (j - 1)) := rfl
@[grind =] theorem generalFVStep_zero_lam (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    generalFVStep 0 numFlux u j = u j := by simp

/-- When the interface flux depends only on the adjacent two-cell stencil `(u j, u (j + 1))`,
`generalFVStep` reduces identically to `conservativeFVStep`. -/
theorem generalFVStep_twoPoint_eq_conservativeFVStep (lam : ℝ) (fHat : ℝ → ℝ → ℝ) (u : ℤ → ℝ) :
    generalFVStep lam (fun v j ↦ fHat (v j) (v (j + 1))) u = conservativeFVStep lam fHat u := by
  ext j; rw [generalFVStep_apply, conservativeFVStep_apply, show j - 1 + 1 = j by omega]

/-- Single-step discrete telescoping conservation identity for `generalFVStep` on `jMin ≤ jMax`. -/
theorem sum_Icc_generalFVStep (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, generalFVStep lam numFlux u j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) - lam * (numFlux u jMax - numFlux u (jMin - 1)) := by
  simp_rw [generalFVStep_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (numFlux u) h]

/-- Single-step total discrete mass preservation for `generalFVStep` under matching boundary fluxes.
-/
theorem sum_Icc_generalFVStep_eq_of_flux_eq (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) (hflux : numFlux u jMax = numFlux u (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, generalFVStep lam numFlux u j =
      ∑ j ∈ Finset.Icc jMin jMax, u j := by
  rw [sum_Icc_generalFVStep lam numFlux u h, hflux, sub_self, mul_zero, sub_zero]

/-- Deep $N$-step residual finite-volume time march `u⁰ ↦ u^N`, iterating the weight-shared
single-step residual block `generalFVStep lam numFlux` $N$ times. -/
def fvDeepMarch (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (N : ℕ) (u₀ : ℤ → ℝ) : ℤ → ℝ :=
  (generalFVStep lam numFlux)^[N] u₀
theorem fvDeepMarch_def (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam numFlux N u₀ = (generalFVStep lam numFlux)^[N] u₀ := rfl
@[simp, grind =] theorem fvDeepMarch_zero (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam numFlux 0 u₀ = u₀ := rfl

/-- Step recurrence $u^{N+1} = \mathrm{generalFVStep}(u^N)$ of `fvDeepMarch`. -/
theorem fvDeepMarch_succ (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam numFlux (N + 1) u₀ =
      generalFVStep lam numFlux (fvDeepMarch lam numFlux N u₀) :=
  Function.iterate_succ_apply' (generalFVStep lam numFlux) N u₀

/-- For a two-point numerical flux `fHat`, `fvDeepMarch` coincides with `(conservativeFVStep)^[N]`.
-/
theorem fvDeepMarch_twoPoint_eq_iterate_conservativeFVStep (lam : ℝ) (fHat : ℝ → ℝ → ℝ)
    (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (fun v j ↦ fHat (v j) (v (j + 1))) N u₀ =
      (conservativeFVStep lam fHat)^[N] u₀ := by
  rw [fvDeepMarch_def, funext (generalFVStep_twoPoint_eq_conservativeFVStep lam fHat)]

/-- Exact $N$-step discrete conservation for `fvDeepMarch`: if outgoing and incoming boundary fluxes
match at every intermediate step $k < N$, total discrete mass on `[jMin, jMax]` is conserved. -/
theorem sum_Icc_fvDeepMarch_eq_of_flux_eq (lam : ℝ) (numFlux : (ℤ → ℝ) → ℤ → ℝ) (N : ℕ)
    (u₀ : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : ∀ k < N, numFlux (fvDeepMarch lam numFlux k u₀) jMax =
      numFlux (fvDeepMarch lam numFlux k u₀) (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, fvDeepMarch lam numFlux N u₀ j =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [fvDeepMarch_succ, sum_Icc_generalFVStep_eq_of_flux_eq lam numFlux _ h
      (hflux n (Nat.lt_succ_self n)), ih (fun k hk ↦ hflux k (Nat.lt_succ_of_lt hk))]

/-- Spatial $P$-periodicity preservation under a single conservative residual step `generalFVStep`
when `numFlux` maps $P$-periodic profiles to $P$-periodic interface fluxes. -/
theorem periodic_generalFVStep (lam : ℝ) {numFlux : (ℤ → ℝ) → ℤ → ℝ} {P : ℤ}
    (hper_flux : ∀ v : ℤ → ℝ, Function.Periodic v P → Function.Periodic (numFlux v) P)
    {u : ℤ → ℝ} (hu : Function.Periodic u P) :
    Function.Periodic (generalFVStep lam numFlux u) P := fun j ↦ by
  have hf := hper_flux u hu
  rw [generalFVStep_apply, generalFVStep_apply, hu j, hf j,
    show j + P - 1 = j - 1 + P by omega, hf (j - 1)]

/-- Spatial $P$-periodicity preservation across all $N$ steps of `fvDeepMarch`. -/
theorem periodic_fvDeepMarch (lam : ℝ) {numFlux : (ℤ → ℝ) → ℤ → ℝ} {P : ℤ}
    (hper_flux : ∀ v : ℤ → ℝ, Function.Periodic v P → Function.Periodic (numFlux v) P)
    {u₀ : ℤ → ℝ} (hu₀ : Function.Periodic u₀ P) (N : ℕ) :
    Function.Periodic (fvDeepMarch lam numFlux N u₀) P := by
  induction N with
  | zero => exact hu₀
  | succ n ih => rw [fvDeepMarch_succ]; exact periodic_generalFVStep lam hper_flux ih

/-- Exact single-period discrete mass conservation for $P$-periodic `fvDeepMarch` over any period
window `[j₀, j₀ + P - 1]` of positive integer period `0 < P`. -/
theorem sum_Icc_fvDeepMarch_periodic (lam : ℝ) {numFlux : (ℤ → ℝ) → ℤ → ℝ} {P : ℕ} (hP : 0 < P)
    (hper_flux : ∀ v : ℤ → ℝ, Function.Periodic v (P : ℤ) →
      Function.Periodic (numFlux v) (P : ℤ))
    {u₀ : ℤ → ℝ} (hu₀ : Function.Periodic u₀ (P : ℤ)) (N : ℕ) (j₀ : ℤ) :
    ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1), fvDeepMarch lam numFlux N u₀ j =
      ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1), u₀ j := by
  refine sum_Icc_fvDeepMarch_eq_of_flux_eq lam numFlux N u₀ (by omega) fun k _ ↦ ?_
  have hf := hper_flux _ (periodic_fvDeepMarch lam hper_flux hu₀ k)
  simpa [show j₀ + (P : ℤ) - 1 = j₀ - 1 + (P : ℤ) by omega] using hf (j₀ - 1)

end NonuniformAndDeepMarch

/-! ### 2. MUSCL Cell-Edge Reconstruction, 4-Quadrant Limiters, and Sweby TVD Hierarchy -/

section MUSCLAndSweby

/-- Reconstructed state $u_j^L = u_C - s(u_C - u_L, u_R - u_C)/2$ at the left edge of the central
cell from the three-cell stencil `(uL, uC, uR)` and slope limiter `Φ`. -/
noncomputable def limiterLeftEdge (Φ : ℝ → ℝ) (uL uC uR : ℝ) : ℝ :=
  uC - reconstructedSlope Φ (uC - uL) (uR - uC) / 2
theorem limiterLeftEdge_def (Φ : ℝ → ℝ) (uL uC uR : ℝ) :
    limiterLeftEdge Φ uL uC uR = uC - reconstructedSlope Φ (uC - uL) (uR - uC) / 2 := rfl

/-- Reconstructed state $u_j^R = u_C + s(u_C - u_L, u_R - u_C)/2$ at the right edge of the central
cell from the three-cell stencil `(uL, uC, uR)` and slope limiter `Φ`. -/
noncomputable def limiterRightEdge (Φ : ℝ → ℝ) (uL uC uR : ℝ) : ℝ :=
  uC + reconstructedSlope Φ (uC - uL) (uR - uC) / 2
theorem limiterRightEdge_def (Φ : ℝ → ℝ) (uL uC uR : ℝ) :
    limiterRightEdge Φ uL uC uR = uC + reconstructedSlope Φ (uC - uL) (uR - uC) / 2 := rfl

@[simp, grind =] theorem limiterLeftEdge_const (Φ : ℝ → ℝ) (u : ℝ) :
    limiterLeftEdge Φ u u u = u := by
  rw [limiterLeftEdge_def, sub_self, reconstructedSlope_zero_zero, zero_div, sub_zero]
@[simp, grind =] theorem limiterRightEdge_const (Φ : ℝ → ℝ) (u : ℝ) :
    limiterRightEdge Φ u u u = u := by
  rw [limiterRightEdge_def, sub_self, reconstructedSlope_zero_zero, zero_div, add_zero]

/-- Cell-average conservation: the arithmetic midpoint of `limiterLeftEdge` and `limiterRightEdge`
equals the cell average $u_C$ for every limiter $\Phi$. -/
theorem limiterLeftEdge_add_limiterRightEdge_div_two (Φ : ℝ → ℝ) (uL uC uR : ℝ) :
    (limiterLeftEdge Φ uL uC uR + limiterRightEdge Φ uL uC uR) / 2 = uC := by
  rw [limiterLeftEdge_def, limiterRightEdge_def]; ring

/-- First-order extremum clipping at the left cell edge: if $\Phi(0) = \Phi(1) = 0$ and $\Phi$
vanishes outside $[0, 1]$, then `limiterLeftEdge Φ uL uC uR = uC` whenever
$(u_C - u_L)(u_R - u_C) \le 0$. -/
theorem limiterLeftEdge_eq_of_extremum {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0) (hΦ1 : Φ 1 = 0)
    (hΦout : ∀ r, r ∉ Set.Icc (0 : ℝ) 1 → Φ r = 0) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : limiterLeftEdge Φ uL uC uR = uC := by
  rw [limiterLeftEdge_def, reconstructedSlope_eq_zero_of_mul_nonpos hΦ0 hΦ1 hΦout hext,
    zero_div, sub_zero]

/-- First-order extremum clipping at the right cell edge: if $\Phi(0) = \Phi(1) = 0$ and $\Phi$
vanishes outside $[0, 1]$, then `limiterRightEdge Φ uL uC uR = uC` whenever
$(u_C - u_L)(u_R - u_C) \le 0$. -/
theorem limiterRightEdge_eq_of_extremum {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0) (hΦ1 : Φ 1 = 0)
    (hΦout : ∀ r, r ∉ Set.Icc (0 : ℝ) 1 → Φ r = 0) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : limiterRightEdge Φ uL uC uR = uC := by
  rw [limiterRightEdge_def, reconstructedSlope_eq_zero_of_mul_nonpos hΦ0 hΦ1 hΦout hext,
    zero_div, add_zero]

/-- On `paperLimiterNodes`, `limiterLeftEdge` with `paperMinmodSlopes` reduces identically to
`NumericalAnalysis.FiniteVolume.musclLeftPlus`. -/
theorem limiterLeftEdge_paperMinmod_eq_musclLeftPlus (uL uC uR : ℝ) :
    limiterLeftEdge (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) uL uC uR =
      NumericalAnalysis.FiniteVolume.musclLeftPlus uL uC uR := by
  rw [limiterLeftEdge_def, reconstructedSlope_paperMinmod,
    NumericalAnalysis.FiniteVolume.musclLeftPlus_def]; ring

/-- On `paperLimiterNodes`, `limiterRightEdge` with `paperMinmodSlopes` reduces identically to
`NumericalAnalysis.FiniteVolume.musclRightMinus`. -/
theorem limiterRightEdge_paperMinmod_eq_musclRightMinus (uL uC uR : ℝ) :
    limiterRightEdge (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) uL uC uR =
      NumericalAnalysis.FiniteVolume.musclRightMinus uL uC uR := by
  rw [limiterRightEdge_def, reconstructedSlope_paperMinmod,
    NumericalAnalysis.FiniteVolume.musclRightMinus_def]; ring

private lemma reconstructedSlope_unit_sum (Φ : ℝ → ℝ) (r : ℝ) :
    reconstructedSlope Φ r (1 - r) = Φ r := by
  rw [reconstructedSlope_def]; have hsum : r + (1 - r) = 1 := by ring
  simp [hsum]

private lemma reconstructedSlope_paper_eq_zero_of_mul_nonpos {m : Fin 6 → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter paperLimiterNodes m)) {a b : ℝ}
    (hab : a * b ≤ 0) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes m) a b = 0 := by
  have hlast := (continuous_piecewiseLinearLimiter_iff paperLimiterNodes_zero paperLimiterNodes_last
    strictMono_paperLimiterNodes m).mp hcont
  refine reconstructedSlope_eq_zero_of_mul_nonpos ?_ ?_
    (fun _ hr ↦ piecewiseLinearLimiter_of_notMem_Icc paperLimiterNodes_zero paperLimiterNodes_last
      strictMono_paperLimiterNodes m hr) hab
  · simpa [paperLimiterNodes_zero] using
      piecewiseLinearLimiter_node strictMono_paperLimiterNodes m 0
  · rw [← paperLimiterNodes_last, piecewiseLinearLimiter_node strictMono_paperLimiterNodes, hlast]

/-- Opposite-sign and axis vanishing of the MC reconstructed slope on `paperLimiterNodes`. -/
theorem reconstructedSlope_paperMC_eq_zero_of_mul_nonpos {a b : ℝ} (hab : a * b ≤ 0) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) a b = 0 :=
  reconstructedSlope_paper_eq_zero_of_mul_nonpos continuous_piecewiseLinearLimiter_paperMC hab

/-- Third-quadrant ($a \le 0$, $b \le 0$) closed form of the MC reconstructed slope on
`paperLimiterNodes`: $\max(2a, \max((a + b)/2, 2b))$. -/
theorem reconstructedSlope_paperMC_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) a b =
      max (2 * a) (max ((a + b) / 2) (2 * b)) := by
  have hneg := reconstructedSlope_neg (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) a b
  rw [reconstructedSlope_paperMC (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)] at hneg
  have h1 : -(min (2 * -a) (min ((-a + -b) / 2) (2 * -b))) =
      max (2 * a) (max ((a + b) / 2) (2 * b)) := by
    rw [show 2 * -a = -(2 * a) by ring, show (-a + -b) / 2 = -((a + b) / 2) by ring,
      show 2 * -b = -(2 * b) by ring, min_neg_neg, min_neg_neg, neg_neg]
  linarith

/-- Complete four-quadrant closed form of the MC reconstructed slope on all of $\mathbb{R}^2$. -/
theorem reconstructedSlope_paperMC_all (a b : ℝ) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) a b =
      if 0 < a ∧ 0 < b then min (2 * a) (min ((a + b) / 2) (2 * b))
      else if a < 0 ∧ b < 0 then max (2 * a) (max ((a + b) / 2) (2 * b)) else 0 := by
  split_ifs with hp hn
  · exact reconstructedSlope_paperMC hp.1.le hp.2.le
  · exact reconstructedSlope_paperMC_of_nonpos hn.1.le hn.2.le
  · refine reconstructedSlope_paperMC_eq_zero_of_mul_nonpos ?_
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact mul_nonpos_of_nonpos_of_nonneg ha.le (le_of_not_gt fun hb ↦ hn ⟨ha, hb⟩)
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt fun hb ↦ hp ⟨ha, hb⟩)

/-- Opposite-sign and axis vanishing of the Superbee reconstructed slope on `paperLimiterNodes`. -/
theorem reconstructedSlope_paperSuperbee_eq_zero_of_mul_nonpos {a b : ℝ} (hab : a * b ≤ 0) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) a b = 0 :=
  reconstructedSlope_paper_eq_zero_of_mul_nonpos continuous_piecewiseLinearLimiter_paperSuperbee hab

/-- Third-quadrant ($a \le 0$, $b \le 0$) closed form of the Superbee reconstructed slope on
`paperLimiterNodes`: $\min(\max(2a, b), \max(a, 2b))$. -/
theorem reconstructedSlope_paperSuperbee_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) a b =
      min (max (2 * a) b) (max a (2 * b)) := by
  have hneg := reconstructedSlope_neg
    (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) a b
  rw [reconstructedSlope_paperSuperbee (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)] at hneg
  have h1 : -(max (min (2 * -a) (-b)) (min (-a) (2 * -b))) =
      min (max (2 * a) b) (max a (2 * b)) := by
    rw [show 2 * -a = -(2 * a) by ring, show 2 * -b = -(2 * b) by ring,
      min_neg_neg, min_neg_neg, max_neg_neg, neg_neg]
  linarith

/-- Complete four-quadrant closed form of the Superbee reconstructed slope on all of $\mathbb{R}^2$.
-/
theorem reconstructedSlope_paperSuperbee_all (a b : ℝ) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) a b =
      if 0 < a ∧ 0 < b then max (min (2 * a) b) (min a (2 * b))
      else if a < 0 ∧ b < 0 then min (max (2 * a) b) (max a (2 * b)) else 0 := by
  split_ifs with hp hn
  · exact reconstructedSlope_paperSuperbee hp.1.le hp.2.le
  · exact reconstructedSlope_paperSuperbee_of_nonpos hn.1.le hn.2.le
  · refine reconstructedSlope_paperSuperbee_eq_zero_of_mul_nonpos ?_
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact mul_nonpos_of_nonpos_of_nonneg ha.le (le_of_not_gt fun hb ↦ hn ⟨ha, hb⟩)
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt fun hb ↦ hp ⟨ha, hb⟩)

/-- Second-order affine slope exactness: if $\Phi(1/2) = 1/2$, then `reconstructedSlope Φ d d = d`
for every $d \in \mathbb{R}$ (including $d = 0$). -/
theorem reconstructedSlope_self {Φ : ℝ → ℝ} (hΦ : Φ (1 / 2) = 1 / 2) (d : ℝ) :
    reconstructedSlope Φ d d = d := by
  rw [reconstructedSlope_def]; by_cases hd : d = 0
  · simp [hd]
  · have hsum : d + d ≠ 0 := fun h ↦ hd (by linarith)
    simp only [hsum, ↓reduceIte]
    rw [show d / (d + d) = 1 / 2 by field_simp [hd]; ring, hΦ]; ring

/-- Second-order affine exactness at the left cell edge: if $\Phi(1/2) = 1/2$, then on any uniform
affine stencil $(u_C - d, u_C, u_C + d)$, `limiterLeftEdge` recovers $u_C - d/2$. -/
theorem limiterLeftEdge_affine {Φ : ℝ → ℝ} (hΦ : Φ (1 / 2) = 1 / 2) (uC d : ℝ) :
    limiterLeftEdge Φ (uC - d) uC (uC + d) = uC - d / 2 := by
  rw [limiterLeftEdge_def, show uC - (uC - d) = d by ring, show uC + d - uC = d by ring,
    reconstructedSlope_self hΦ]

/-- Second-order affine exactness at the right cell edge: if $\Phi(1/2) = 1/2$, then on any uniform
affine stencil $(u_C - d, u_C, u_C + d)$, `limiterRightEdge` recovers $u_C + d/2$. -/
theorem limiterRightEdge_affine {Φ : ℝ → ℝ} (hΦ : Φ (1 / 2) = 1 / 2) (uC d : ℝ) :
    limiterRightEdge Φ (uC - d) uC (uC + d) = uC + d / 2 := by
  rw [limiterRightEdge_def, show uC - (uC - d) = d by ring, show uC + d - uC = d by ring,
    reconstructedSlope_self hΦ]

private lemma paperMinmod_eval_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes r = min r (1 - r) := by
  rw [← reconstructedSlope_unit_sum (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) r,
    reconstructedSlope_paperMinmod]
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simp
    · rw [NumericalAnalysis.FiniteVolume.minmod_def]; simp [hr0, sub_pos.mpr hr1]

private lemma paperMC_eval_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    piecewiseLinearLimiter paperLimiterNodes paperMCSlopes r =
      min (2 * r) (min (1 / 2) (2 * (1 - r))) := by
  rw [← reconstructedSlope_unit_sum (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) r,
    reconstructedSlope_paperMC hr.1 (sub_nonneg.mpr hr.2)]
  congr 2; ring

private lemma paperSuperbee_eval_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes r =
      max (min (2 * r) (1 - r)) (min r (2 * (1 - r))) := by
  rw [← reconstructedSlope_unit_sum
    (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) r,
    reconstructedSlope_paperSuperbee hr.1 (sub_nonneg.mpr hr.2)]

/-- Second-order midpoint condition $\Phi(1/2) = 1/2$ for Minmod on `paperLimiterNodes`. -/
theorem piecewiseLinearLimiter_paperMinmod_half :
    piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes (1 / 2) = 1 / 2 := by
  rw [paperMinmod_eval_Icc ⟨by norm_num, by norm_num⟩]; norm_num

/-- Second-order midpoint condition $\Phi(1/2) = 1/2$ for MC on `paperLimiterNodes`. -/
theorem piecewiseLinearLimiter_paperMC_half :
    piecewiseLinearLimiter paperLimiterNodes paperMCSlopes (1 / 2) = 1 / 2 := by
  rw [paperMC_eval_Icc ⟨by norm_num, by norm_num⟩]; norm_num

/-- Second-order midpoint condition $\Phi(1/2) = 1/2$ for Superbee on `paperLimiterNodes`. -/
theorem piecewiseLinearLimiter_paperSuperbee_half :
    piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes (1 / 2) = 1 / 2 := by
  rw [paperSuperbee_eval_Icc ⟨by norm_num, by norm_num⟩]; norm_num

/-- Upper boundary $\Phi_{\mathrm{Sweby}}(r) = \min(2r, 2(1 - r))$ on $[0, 1]$ (and $0$ outside
$[0, 1]$) of Sweby's second-order TVD limiter region in Berger's normalized ratio
$r = a / (a + b)$. -/
noncomputable def swebyUpperEnvelope (r : ℝ) : ℝ :=
  if r ∈ Set.Icc (0 : ℝ) 1 then min (2 * r) (2 * (1 - r)) else 0
theorem swebyUpperEnvelope_def (r : ℝ) :
    swebyUpperEnvelope r = if r ∈ Set.Icc (0 : ℝ) 1 then min (2 * r) (2 * (1 - r)) else 0 := rfl
theorem swebyUpperEnvelope_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    swebyUpperEnvelope r = min (2 * r) (2 * (1 - r)) := by simp [swebyUpperEnvelope_def, hr]
theorem swebyUpperEnvelope_of_notMem_Icc {r : ℝ} (hr : r ∉ Set.Icc (0 : ℝ) 1) :
    swebyUpperEnvelope r = 0 := by simp [swebyUpperEnvelope_def, hr]
@[simp, grind =] theorem swebyUpperEnvelope_zero : swebyUpperEnvelope 0 = 0 := by
  rw [swebyUpperEnvelope_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num
@[simp, grind =] theorem swebyUpperEnvelope_one : swebyUpperEnvelope 1 = 0 := by
  rw [swebyUpperEnvelope_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; norm_num

/-- Reflection symmetry $\Phi_{\mathrm{Sweby}}(1 - r) = \Phi_{\mathrm{Sweby}}(r)$ across $r = 1/2$.
-/
theorem swebyUpperEnvelope_symm (r : ℝ) : swebyUpperEnvelope (1 - r) = swebyUpperEnvelope r := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
  · rw [swebyUpperEnvelope_of_mem_Icc hr,
      swebyUpperEnvelope_of_mem_Icc ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      show 1 - (1 - r) = r by ring, min_comm]
  · rw [swebyUpperEnvelope_of_notMem_Icc hr,
      swebyUpperEnvelope_of_notMem_Icc fun h ↦ hr ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- Predicate asserting that $\Phi : \mathbb{R} \to \mathbb{R}$ lies globally inside Sweby's TVD
limiter region $0 \le \Phi(r) \le \Phi_{\mathrm{Sweby}}(r)$ in Berger's ratio $r = a / (a + b)$. -/
def IsSwebyTVDLimiter (Φ : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ Φ r ∧ Φ r ≤ swebyUpperEnvelope r
theorem isSwebyTVDLimiter_def (Φ : ℝ → ℝ) :
    IsSwebyTVDLimiter Φ = (∀ r : ℝ, 0 ≤ Φ r ∧ Φ r ≤ swebyUpperEnvelope r) := rfl
@[simp, grind =] theorem isSwebyTVDLimiter_iff (Φ : ℝ → ℝ) :
    IsSwebyTVDLimiter Φ ↔ ∀ r : ℝ, 0 ≤ Φ r ∧ Φ r ≤ swebyUpperEnvelope r := Iff.rfl

/-- Complete pointwise Sweby hierarchy across all $r \in \mathbb{R}$ on `paperLimiterNodes`:
$0 \le \Phi_{\mathrm{MM}}(r) \le \Phi_{\mathrm{MC}}(r) \le \Phi_{\mathrm{SB}}(r) \le
\Phi_{\mathrm{Sweby}}(r)$. -/
theorem piecewiseLinearLimiter_paper_hierarchy (r : ℝ) :
    0 ≤ piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes r ∧
      piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes r ≤
        piecewiseLinearLimiter paperLimiterNodes paperMCSlopes r ∧
      piecewiseLinearLimiter paperLimiterNodes paperMCSlopes r ≤
        piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes r ∧
      piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes r ≤ swebyUpperEnvelope r := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
  · rw [paperMinmod_eval_Icc hr, paperMC_eval_Icc hr, paperSuperbee_eval_Icc hr,
      swebyUpperEnvelope_of_mem_Icc hr]
    rcases hr with ⟨hr0, hr1⟩
    refine ⟨le_min hr0 (by linarith), ?_, ?_, ?_⟩
    · refine le_min ((min_le_left _ _).trans (by linarith))
        (le_min ?_ ((min_le_right _ _).trans (by linarith)))
      rcases le_total r (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    · rcases le_total r (1 / 2) with h | h
      · refine le_trans ?_ (le_max_left (min (2 * r) (1 - r)) (min r (2 * (1 - r))))
        exact le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_left _ _).trans
          (by linarith)))
      · refine le_trans ?_ (le_max_right (min (2 * r) (1 - r)) (min r (2 * (1 - r))))
        exact le_min ((min_le_right _ _).trans ((min_le_left _ _).trans h))
          ((min_le_right _ _).trans (min_le_right _ _))
    · exact max_le (le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith)))
        (le_min ((min_le_left _ _).trans (by linarith)) (min_le_right _ _))
  · rw [piecewiseLinearLimiter_of_notMem_Icc paperLimiterNodes_zero paperLimiterNodes_last
        strictMono_paperLimiterNodes paperMinmodSlopes hr,
      piecewiseLinearLimiter_of_notMem_Icc paperLimiterNodes_zero paperLimiterNodes_last
        strictMono_paperLimiterNodes paperMCSlopes hr,
      piecewiseLinearLimiter_of_notMem_Icc paperLimiterNodes_zero paperLimiterNodes_last
        strictMono_paperLimiterNodes paperSuperbeeSlopes hr,
      swebyUpperEnvelope_of_notMem_Icc hr]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- The Minmod limiter on `paperLimiterNodes` satisfies `IsSwebyTVDLimiter`. -/
theorem isSwebyTVDLimiter_paperMinmod :
    IsSwebyTVDLimiter (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) := fun r ↦ by
  obtain ⟨h0, h1, h2, h3⟩ := piecewiseLinearLimiter_paper_hierarchy r
  exact ⟨h0, h1.trans (h2.trans h3)⟩

/-- The MC limiter on `paperLimiterNodes` satisfies `IsSwebyTVDLimiter`. -/
theorem isSwebyTVDLimiter_paperMC :
    IsSwebyTVDLimiter (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) := fun r ↦ by
  obtain ⟨h0, h1, h2, h3⟩ := piecewiseLinearLimiter_paper_hierarchy r
  exact ⟨h0.trans h1, h2.trans h3⟩

/-- The Superbee limiter on `paperLimiterNodes` satisfies `IsSwebyTVDLimiter`. -/
theorem isSwebyTVDLimiter_paperSuperbee :
    IsSwebyTVDLimiter (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) := fun r ↦ by
  obtain ⟨h0, h1, h2, h3⟩ := piecewiseLinearLimiter_paper_hierarchy r
  exact ⟨h0.trans (h1.trans h2), h3⟩

/-- Negative witness: the nonzero constant function $\Phi \equiv 1$ violates `IsSwebyTVDLimiter`
(failing boundary clipping at $r = 0$). -/
theorem not_isSwebyTVDLimiter_const_one : ¬ IsSwebyTVDLimiter (fun _ ↦ (1 : ℝ)) := by
  rw [isSwebyTVDLimiter_iff]; intro h; have h0 := (h 0).2
  rw [swebyUpperEnvelope_zero] at h0; linarith

/-- Strict separation at $r = 1/4$: $\Phi_{\mathrm{MM}}(1/4) = 1/4 < 1/2 =
\Phi_{\mathrm{MC}}(1/4) = \Phi_{\mathrm{SB}}(1/4)$. -/
theorem piecewiseLinearLimiter_paper_quarter :
    piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes (1 / 4) <
        piecewiseLinearLimiter paperLimiterNodes paperMCSlopes (1 / 4) ∧
      piecewiseLinearLimiter paperLimiterNodes paperMCSlopes (1 / 4) =
        piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes (1 / 4) := by
  have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [paperMinmod_eval_Icc hmem, paperMC_eval_Icc hmem, paperSuperbee_eval_Icc hmem]; norm_num

/-- Strict separation at $r = 1/3$: $\Phi_{\mathrm{MC}}(1/3) = 1/2 < 2/3 =
\Phi_{\mathrm{SB}}(1/3)$. -/
theorem piecewiseLinearLimiter_paper_third :
    piecewiseLinearLimiter paperLimiterNodes paperMCSlopes (1 / 3) <
      piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes (1 / 3) := by
  have hmem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [paperMC_eval_Icc hmem, paperSuperbee_eval_Icc hmem]; norm_num

private lemma reconstructedSlope_bounds_of_isSwebyTVDLimiter_nonneg {Φ : ℝ → ℝ}
    (hΦ : IsSwebyTVDLimiter Φ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ reconstructedSlope Φ a b ∧ reconstructedSlope Φ a b ≤ min (2 * a) (2 * b) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simp
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hr : a / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    obtain ⟨hlo, hhi⟩ := hΦ (a / (a + b))
    rw [swebyUpperEnvelope_of_mem_Icc hr] at hhi
    rw [reconstructedSlope_def]; simp only [hab, ↓reduceIte]
    refine ⟨mul_nonneg hpos.le hlo, le_min ?_ ?_⟩
    · calc (a + b) * Φ (a / (a + b))
        _ ≤ (a + b) * (2 * (a / (a + b))) :=
            mul_le_mul_of_nonneg_left (hhi.trans (min_le_left _ _)) hpos.le
        _ = 2 * a := by field_simp [hab]
    · calc (a + b) * Φ (a / (a + b))
        _ ≤ (a + b) * (2 * (1 - a / (a + b))) :=
            mul_le_mul_of_nonneg_left (hhi.trans (min_le_right _ _)) hpos.le
        _ = 2 * b := by field_simp [hab]; ring

private lemma reconstructedSlope_eq_zero_of_isSwebyTVDLimiter {Φ : ℝ → ℝ}
    (hΦ : IsSwebyTVDLimiter Φ) {a b : ℝ} (hab : a * b ≤ 0) : reconstructedSlope Φ a b = 0 :=
  reconstructedSlope_eq_zero_of_mul_nonpos (le_antisymm (by simpa using (hΦ 0).2) (hΦ 0).1)
    (le_antisymm (by simpa using (hΦ 1).2) (hΦ 1).1)
    (fun r hr ↦ le_antisymm (by simpa [swebyUpperEnvelope_of_notMem_Icc hr] using (hΦ r).2)
      (hΦ r).1) hab

/-- Neighbor-interval monotonicity bound at the left cell edge: for any `IsSwebyTVDLimiter Φ`,
`limiterLeftEdge Φ uL uC uR` lies in the unordered closed interval `Set.uIcc uL uC`. -/
theorem limiterLeftEdge_mem_uIcc {Φ : ℝ → ℝ} (hΦ : IsSwebyTVDLimiter Φ) (uL uC uR : ℝ) :
    limiterLeftEdge Φ uL uC uR ∈ Set.uIcc uL uC := by
  by_cases hp : 0 ≤ uC - uL ∧ 0 ≤ uR - uC
  · obtain ⟨h0, hle⟩ := reconstructedSlope_bounds_of_isSwebyTVDLimiter_nonneg hΦ hp.1 hp.2
    have ha := hle.trans (min_le_left _ _)
    rw [Set.uIcc_of_le (by linarith [hp.1]), limiterLeftEdge_def, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · by_cases hn : uC - uL ≤ 0 ∧ uR - uC ≤ 0
    · obtain ⟨h0, hle⟩ := reconstructedSlope_bounds_of_isSwebyTVDLimiter_nonneg hΦ
        (neg_nonneg.mpr hn.1) (neg_nonneg.mpr hn.2)
      have ha := hle.trans (min_le_left _ _)
      rw [reconstructedSlope_neg] at h0 ha
      rw [Set.uIcc_of_ge (by linarith [hn.1]), limiterLeftEdge_def, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · have hmul : (uC - uL) * (uR - uC) ≤ 0 := by
        rcases le_total 0 (uC - uL) with h1 | h1
        · exact mul_nonpos_of_nonneg_of_nonpos h1 (le_of_not_ge fun h2 ↦ hp ⟨h1, h2⟩)
        · exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_not_ge fun h2 ↦ hn ⟨h1, h2⟩)
      rw [limiterLeftEdge_def, reconstructedSlope_eq_zero_of_isSwebyTVDLimiter hΦ hmul,
        zero_div, sub_zero]
      exact Set.right_mem_uIcc

/-- Neighbor-interval monotonicity bound at the right cell edge: for any `IsSwebyTVDLimiter Φ`,
`limiterRightEdge Φ uL uC uR` lies in the unordered closed interval `Set.uIcc uC uR`. -/
theorem limiterRightEdge_mem_uIcc {Φ : ℝ → ℝ} (hΦ : IsSwebyTVDLimiter Φ) (uL uC uR : ℝ) :
    limiterRightEdge Φ uL uC uR ∈ Set.uIcc uC uR := by
  by_cases hp : 0 ≤ uC - uL ∧ 0 ≤ uR - uC
  · obtain ⟨h0, hle⟩ := reconstructedSlope_bounds_of_isSwebyTVDLimiter_nonneg hΦ hp.1 hp.2
    have hb := hle.trans (min_le_right _ _)
    rw [Set.uIcc_of_le (by linarith [hp.2]), limiterRightEdge_def, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · by_cases hn : uC - uL ≤ 0 ∧ uR - uC ≤ 0
    · obtain ⟨h0, hle⟩ := reconstructedSlope_bounds_of_isSwebyTVDLimiter_nonneg hΦ
        (neg_nonneg.mpr hn.1) (neg_nonneg.mpr hn.2)
      have hb := hle.trans (min_le_right _ _)
      rw [reconstructedSlope_neg] at h0 hb
      rw [Set.uIcc_of_ge (by linarith [hn.2]), limiterRightEdge_def, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · have hmul : (uC - uL) * (uR - uC) ≤ 0 := by
        rcases le_total 0 (uC - uL) with h1 | h1
        · exact mul_nonpos_of_nonneg_of_nonpos h1 (le_of_not_ge fun h2 ↦ hp ⟨h1, h2⟩)
        · exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_not_ge fun h2 ↦ hn ⟨h1, h2⟩)
      rw [limiterRightEdge_def, reconstructedSlope_eq_zero_of_isSwebyTVDLimiter hΦ hmul,
        zero_div, add_zero]
      exact Set.left_mem_uIcc

/-- Invariant-interval preservation for `limiterLeftEdge` under `IsSwebyTVDLimiter Φ`. -/
theorem limiterLeftEdge_mem_Icc {Φ : ℝ → ℝ} (hΦ : IsSwebyTVDLimiter Φ) {m M uL uC : ℝ}
    (huL : uL ∈ Set.Icc m M) (huC : uC ∈ Set.Icc m M) (uR : ℝ) :
    limiterLeftEdge Φ uL uC uR ∈ Set.Icc m M :=
  Set.uIcc_subset_Icc huL huC (limiterLeftEdge_mem_uIcc hΦ uL uC uR)

/-- Invariant-interval preservation for `limiterRightEdge` under `IsSwebyTVDLimiter Φ`. -/
theorem limiterRightEdge_mem_Icc {Φ : ℝ → ℝ} (hΦ : IsSwebyTVDLimiter Φ) {m M uC uR : ℝ}
    (uL : ℝ) (huC : uC ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    limiterRightEdge Φ uL uC uR ∈ Set.Icc m M :=
  Set.uIcc_subset_Icc huC huR (limiterRightEdge_mem_uIcc hΦ uL uC uR)

end MUSCLAndSweby

/-! ### 3. Sharp-CFL Local-Lipschitz Godunov $N$-Step Invariant-Domain and TVD Theorem -/

section SharpCFLGodunov

open NumericalAnalysis.FiniteVolume

/-- Interval-localized left monotonicity of `godunovFlux` on $[m, M]$. -/
theorem godunovFlux_mono_left_on_Icc {f : ℝ → ℝ} {m M : ℝ} (hf : ContinuousOn f (Set.Icc m M))
    {a₁ a₂ c : ℝ} (ha₁ : a₁ ∈ Set.Icc m M) (ha₂ : a₂ ∈ Set.Icc m M) (hc : c ∈ Set.Icc m M)
    (ha : a₁ ≤ a₂) : godunovFlux f a₁ c ≤ godunovFlux f a₂ c := by
  rcases le_or_gt c a₁ with hca₁ | ha₁c
  · obtain ⟨⟨x, hx, hfx⟩, -⟩ :=
      isGreatest_godunovFlux_of_ge hca₁ (hf.mono (Set.Icc_subset_Icc hc.1 ha₁.2))
    have hG₂ := isGreatest_godunovFlux_of_ge (hca₁.trans ha)
      (hf.mono (Set.Icc_subset_Icc hc.1 ha₂.2))
    rw [← hfx]; exact hG₂.2 (Set.mem_image_of_mem f ⟨hx.1, hx.2.trans ha⟩)
  · rcases le_or_gt a₂ c with ha₂c | hca₂
    · obtain ⟨⟨x, hx, hfx⟩, -⟩ :=
        isLeast_godunovFlux_of_le ha₂c (hf.mono (Set.Icc_subset_Icc ha₂.1 hc.2))
      have hL₁ := isLeast_godunovFlux_of_le ha₁c.le (hf.mono (Set.Icc_subset_Icc ha₁.1 hc.2))
      rw [← hfx]; exact hL₁.2 (Set.mem_image_of_mem f ⟨ha.trans hx.1, hx.2⟩)
    · have hL₁ := isLeast_godunovFlux_of_le ha₁c.le (hf.mono (Set.Icc_subset_Icc ha₁.1 hc.2))
      have hG₂ := isGreatest_godunovFlux_of_ge hca₂.le (hf.mono (Set.Icc_subset_Icc hc.1 ha₂.2))
      exact (hL₁.2 (Set.mem_image_of_mem f ⟨ha₁c.le, le_rfl⟩)).trans
        (hG₂.2 (Set.mem_image_of_mem f ⟨le_rfl, hca₂.le⟩))

/-- Interval-localized right antitonicity of `godunovFlux` on $[m, M]$. -/
theorem godunovFlux_anti_right_on_Icc {f : ℝ → ℝ} {m M : ℝ} (hf : ContinuousOn f (Set.Icc m M))
    {a c₁ c₂ : ℝ} (ha : a ∈ Set.Icc m M) (hc₁ : c₁ ∈ Set.Icc m M) (hc₂ : c₂ ∈ Set.Icc m M)
    (hc : c₁ ≤ c₂) : godunovFlux f a c₂ ≤ godunovFlux f a c₁ := by
  have h := godunovFlux_mono_left_on_Icc (f := fun u ↦ -f u) hf.neg hc₁ hc₂ ha hc
  rwa [godunovFlux_neg_swap, godunovFlux_neg_swap, neg_le_neg_iff] at h

private lemma exists_subinterval_godunovFlux_sub_left {f : ℝ → ℝ} {m M : ℝ}
    (hf : ContinuousOn f (Set.Icc m M)) {b₁ b₂ c : ℝ}
    (hb₁ : b₁ ∈ Set.Icc m M) (hb₂ : b₂ ∈ Set.Icc m M) (hc : c ∈ Set.Icc m M) (hb : b₁ ≤ b₂) :
    ∃ y x : ℝ, b₁ ≤ y ∧ y ≤ x ∧ x ≤ b₂ ∧
      godunovFlux f b₂ c - godunovFlux f b₁ c ≤ f x - f y := by
  rcases le_or_gt c b₁ with hcb₁ | hb₁c
  · obtain ⟨⟨x, hx, hfx⟩, -⟩ :=
      isGreatest_godunovFlux_of_ge (hcb₁.trans hb) (hf.mono (Set.Icc_subset_Icc hc.1 hb₂.2))
    have hG₁ := isGreatest_godunovFlux_of_ge hcb₁ (hf.mono (Set.Icc_subset_Icc hc.1 hb₁.2))
    rcases le_or_gt x b₁ with hxb₁ | hb₁x
    · refine ⟨b₁, b₁, le_rfl, le_rfl, hb, ?_⟩
      linarith [hG₁.2 (Set.mem_image_of_mem f ⟨hx.1, hxb₁⟩)]
    · refine ⟨b₁, x, le_rfl, hb₁x.le, hx.2, ?_⟩
      linarith [hG₁.2 (Set.mem_image_of_mem f ⟨hcb₁, le_rfl⟩)]
  · rcases le_or_gt b₂ c with hb₂c | hcb₂
    · obtain ⟨⟨y, hy, hfy⟩, -⟩ :=
        isLeast_godunovFlux_of_le hb₁c.le (hf.mono (Set.Icc_subset_Icc hb₁.1 hc.2))
      have hL₂ := isLeast_godunovFlux_of_le hb₂c (hf.mono (Set.Icc_subset_Icc hb₂.1 hc.2))
      rcases le_or_gt b₂ y with hb₂y | hyb₂
      · refine ⟨b₂, b₂, hb, le_rfl, le_rfl, ?_⟩
        linarith [hL₂.2 (Set.mem_image_of_mem f ⟨hb₂y, hy.2⟩)]
      · refine ⟨y, b₂, hy.1, hyb₂.le, le_rfl, ?_⟩
        linarith [hL₂.2 (Set.mem_image_of_mem f ⟨le_rfl, hb₂c⟩)]
    · obtain ⟨⟨x, hx, hfx⟩, -⟩ :=
        isGreatest_godunovFlux_of_ge hcb₂.le (hf.mono (Set.Icc_subset_Icc hc.1 hb₂.2))
      obtain ⟨⟨y, hy, hfy⟩, -⟩ :=
        isLeast_godunovFlux_of_le hb₁c.le (hf.mono (Set.Icc_subset_Icc hb₁.1 hc.2))
      exact ⟨y, x, hy.1, hy.2.trans hx.1, hx.2, by linarith⟩

private lemma exists_subinterval_godunovFlux_sub_right {f : ℝ → ℝ} {m M : ℝ}
    (hf : ContinuousOn f (Set.Icc m M)) {a b₁ b₂ : ℝ}
    (ha : a ∈ Set.Icc m M) (hb₁ : b₁ ∈ Set.Icc m M) (hb₂ : b₂ ∈ Set.Icc m M) (hb : b₁ ≤ b₂) :
    ∃ y x : ℝ, b₁ ≤ y ∧ y ≤ x ∧ x ≤ b₂ ∧
      godunovFlux f a b₁ - godunovFlux f a b₂ ≤ f y - f x := by
  obtain ⟨y, x, hy₁, hyx, hxb₂, hbound⟩ :=
    exists_subinterval_godunovFlux_sub_left (f := fun u ↦ -f u) hf.neg hb₁ hb₂ ha hb
  rw [godunovFlux_neg_swap, godunovFlux_neg_swap] at hbound
  exact ⟨y, x, hy₁, hyx, hxb₂, by linarith⟩

private lemma godunovFlux_center_jump_le {f : ℝ → ℝ} {K : NNReal} {m M : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc m M)) {a b₁ b₂ c : ℝ}
    (ha : a ∈ Set.Icc m M) (hb₁ : b₁ ∈ Set.Icc m M) (hb₂ : b₂ ∈ Set.Icc m M)
    (hc : c ∈ Set.Icc m M) (hb : b₁ ≤ b₂) :
    (godunovFlux f b₂ c - godunovFlux f b₁ c) + (godunovFlux f a b₁ - godunovFlux f a b₂) ≤
      (K : ℝ) * (b₂ - b₁) := by
  obtain ⟨y₁, x₁, hb₁y₁, hy₁x₁, hx₁b₂, h₁⟩ :=
    exists_subinterval_godunovFlux_sub_left hf.continuousOn hb₁ hb₂ hc hb
  obtain ⟨y₂, x₂, hb₁y₂, hy₂x₂, hx₂b₂, h₂⟩ :=
    exists_subinterval_godunovFlux_sub_right hf.continuousOn ha hb₁ hb₂ hb
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have hlip : ∀ p ∈ Set.Icc m M, ∀ q ∈ Set.Icc m M, f p - f q ≤ (K : ℝ) * |p - q| :=
    fun p hp q hq ↦ (le_abs_self _).trans (by simpa [Real.dist_eq] using hf.dist_le_mul p hp q hq)
  have hy₁_mem : y₁ ∈ Set.Icc m M := ⟨hb₁.1.trans hb₁y₁, (hy₁x₁.trans hx₁b₂).trans hb₂.2⟩
  have hx₁_mem : x₁ ∈ Set.Icc m M := ⟨hb₁.1.trans (hb₁y₁.trans hy₁x₁), hx₁b₂.trans hb₂.2⟩
  have hy₂_mem : y₂ ∈ Set.Icc m M := ⟨hb₁.1.trans hb₁y₂, (hy₂x₂.trans hx₂b₂).trans hb₂.2⟩
  have hx₂_mem : x₂ ∈ Set.Icc m M := ⟨hb₁.1.trans (hb₁y₂.trans hy₂x₂), hx₂b₂.trans hb₂.2⟩
  suffices (f x₁ - f y₁) + (f y₂ - f x₂) ≤ (K : ℝ) * (b₂ - b₁) by linarith
  by_cases hdisj₁ : x₁ ≤ y₂
  · have hd₁ := hlip x₁ hx₁_mem y₁ hy₁_mem; have hd₂ := hlip y₂ hy₂_mem x₂ hx₂_mem
    rw [abs_of_nonneg (sub_nonneg.mpr hy₁x₁)] at hd₁
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy₂x₂)] at hd₂
    linarith [mul_le_mul_of_nonneg_left (show (x₁ - y₁) + (x₂ - y₂) ≤ b₂ - b₁ by linarith) hK]
  · by_cases hdisj₂ : x₂ ≤ y₁
    · have hd₁ := hlip x₁ hx₁_mem y₁ hy₁_mem; have hd₂ := hlip y₂ hy₂_mem x₂ hx₂_mem
      rw [abs_of_nonneg (sub_nonneg.mpr hy₁x₁)] at hd₁
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy₂x₂)] at hd₂
      linarith [mul_le_mul_of_nonneg_left (show (x₁ - y₁) + (x₂ - y₂) ≤ b₂ - b₁ by linarith) hK]
    · push Not at hdisj₁ hdisj₂
      have hd₁ := hlip y₂ hy₂_mem y₁ hy₁_mem; have hd₂ := hlip x₁ hx₁_mem x₂ hx₂_mem
      have hlen : |y₂ - y₁| + |x₁ - x₂| ≤ b₂ - b₁ := by
        rcases le_total y₁ y₂ with hy | hy <;> rcases le_total x₂ x₁ with hx | hx
        · rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
          linarith
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx)]
          linarith
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy),
            abs_sub_comm (x₁ : ℝ) x₂, abs_of_nonneg (sub_nonneg.mpr hx)]; linarith
      rw [show (f x₁ - f y₁) + (f y₂ - f x₂) = (f y₂ - f y₁) + (f x₁ - f x₂) by ring]
      linarith [mul_le_mul_of_nonneg_left hlen hK]

/-- Single-step three-point monotonicity of Godunov's conservative finite-volume update on $[m, M]$
under local `LipschitzOnWith K f (Set.Icc m M)`, `0 ≤ lam`, and sharp unit CFL `lam * K ≤ 1`. -/
theorem conservativeFVStep_godunovFlux_mono_threePoint {f : ℝ → ℝ} {K : NNReal} {m M lam : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha₁ : a₁ ∈ Set.Icc m M) (ha₂ : a₂ ∈ Set.Icc m M)
    (hb₁ : b₁ ∈ Set.Icc m M) (hb₂ : b₂ ∈ Set.Icc m M)
    (hc₁ : c₁ ∈ Set.Icc m M) (hc₂ : c₂ ∈ Set.Icc m M)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    b₁ - lam * (godunovFlux f b₁ c₁ - godunovFlux f a₁ b₁) ≤
      b₂ - lam * (godunovFlux f b₂ c₂ - godunovFlux f a₂ b₂) := by
  have hleft := godunovFlux_mono_left_on_Icc hf.continuousOn ha₁ ha₂ hb₁ ha
  have hright := godunovFlux_anti_right_on_Icc hf.continuousOn hb₁ hc₁ hc₂ hc
  have hsub : godunovFlux f b₁ c₂ - godunovFlux f a₂ b₁ ≤
      godunovFlux f b₁ c₁ - godunovFlux f a₁ b₁ := by linarith
  have hcenter := godunovFlux_center_jump_le hf ha₂ hb₁ hb₂ hc₂ hb
  have hlam_center : lam * ((godunovFlux f b₂ c₂ - godunovFlux f b₁ c₂) +
      (godunovFlux f a₂ b₁ - godunovFlux f a₂ b₂)) ≤ b₂ - b₁ := by
    calc lam * ((godunovFlux f b₂ c₂ - godunovFlux f b₁ c₂) +
          (godunovFlux f a₂ b₁ - godunovFlux f a₂ b₂))
      _ ≤ lam * ((K : ℝ) * (b₂ - b₁)) := mul_le_mul_of_nonneg_left hcenter hlam
      _ = (lam * (K : ℝ)) * (b₂ - b₁) := by ring
      _ ≤ 1 * (b₂ - b₁) := mul_le_mul_of_nonneg_right hcfl (sub_nonneg.mpr hb)
      _ = b₂ - b₁ := one_mul _
  linarith [mul_le_mul_of_nonneg_left hsub hlam]

/-- Single-step invariant-domain preservation on $[m, M]$ for Godunov's conservative scheme under
sharp CFL `lam * K ≤ 1`. -/
theorem conservativeFVStep_godunovFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal} {m M lam : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc m M) (j : ℤ) :
    conservativeFVStep lam (godunovFlux f) u j ∈ Set.Icc m M := by
  have hmM : m ≤ M := (hu j).1.trans (hu j).2
  have hm_mem : m ∈ Set.Icc m M := ⟨le_rfl, hmM⟩
  have hM_mem : M ∈ Set.Icc m M := ⟨hmM, le_rfl⟩
  rw [conservativeFVStep_apply, Set.mem_Icc]; constructor
  · simpa [godunovFlux_self] using conservativeFVStep_godunovFlux_mono_threePoint hf hlam hcfl
      hm_mem (hu (j - 1)) hm_mem (hu j) hm_mem (hu (j + 1))
      (hu (j - 1)).1 (hu j).1 (hu (j + 1)).1
  · simpa [godunovFlux_self] using conservativeFVStep_godunovFlux_mono_threePoint hf hlam hcfl
      (hu (j - 1)) hM_mem (hu j) hM_mem (hu (j + 1)) hM_mem
      (hu (j - 1)).2 (hu j).2 (hu (j + 1)).2

/-- $N$-step invariant-domain preservation on $[m, M]$ for Godunov's conservative scheme under
`LipschitzOnWith K f (Set.Icc m M)`, `0 ≤ lam`, and sharp CFL `lam * K ≤ 1`. -/
theorem iterate_conservativeFVStep_godunovFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal} {m M lam : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc m M) (N : ℕ) (j : ℤ) :
    (conservativeFVStep lam (godunovFlux f))^[N] u₀ j ∈ Set.Icc m M := by
  induction N generalizing j with
  | zero => exact hu₀ j
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact conservativeFVStep_godunovFlux_mem_Icc hf hlam hcfl ih j

private lemma godunov_harten_coeffs {f : ℝ → ℝ} {K : NNReal} {m M lam : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc m M) :
    ∃ C D : ℤ → ℝ,
      (∀ j : ℤ, conservativeFVStep lam (godunovFlux f) u j =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ C j) ∧ (∀ j : ℤ, 0 ≤ D j) ∧ (∀ j : ℤ, C j + D j ≤ 1) := by
  let C : ℤ → ℝ := fun k ↦ if u (k + 1) = u k then 0
    else lam * (f (u k) - godunovFlux f (u k) (u (k + 1))) / (u (k + 1) - u k)
  let D : ℤ → ℝ := fun k ↦ if u (k + 1) = u k then 0
    else lam * (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1))) / (u (k + 1) - u k)
  have hC_mul : ∀ k : ℤ, C k * (u (k + 1) - u k) =
      lam * (f (u k) - godunovFlux f (u k) (u (k + 1))) := fun k ↦ by
    dsimp only [C]; split_ifs with heq; · simp [heq]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)
  have hD_mul : ∀ k : ℤ, D k * (u (k + 1) - u k) =
      lam * (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1))) := fun k ↦ by
    dsimp only [D]; split_ifs with heq; · simp [heq]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)
  have hlip : ∀ x ∈ Set.Icc m M, ∀ y ∈ Set.Icc m M, |f x - f y| ≤ (K : ℝ) * |x - y| :=
    fun x hx y hy ↦ by simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy
  have hbounds : ∀ k : ℤ, 0 ≤ C k ∧ 0 ≤ D k ∧ C k + D k ≤ 1 := fun k ↦ by
    dsimp only [C, D]; split_ifs with heq
    · exact ⟨le_rfl, le_rfl, by norm_num⟩
    · rcases lt_or_gt_of_ne (Ne.symm heq) with hlt | hgt
      · have hden : 0 < u (k + 1) - u k := sub_pos.mpr hlt
        obtain ⟨⟨z, hz, hfz⟩, hmin⟩ := isLeast_godunovFlux_of_le hlt.le
          (hf.continuousOn.mono (Set.Icc_subset_Icc (hu k).1 (hu (k + 1)).2))
        have hz_mem : z ∈ Set.Icc m M := ⟨(hu k).1.trans hz.1, hz.2.trans (hu (k + 1)).2⟩
        have hfk := hmin (Set.mem_image_of_mem f ⟨le_rfl, hlt.le⟩)
        have hfk1 := hmin (Set.mem_image_of_mem f ⟨hlt.le, le_rfl⟩)
        have h1 : f (u k) - godunovFlux f (u k) (u (k + 1)) ≤ (K : ℝ) * (z - u k) := by
          rw [← hfz]; exact (le_abs_self _).trans ((hlip (u k) (hu k) z hz_mem).trans_eq
            (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.1)]))
        have h2 : f (u (k + 1)) - godunovFlux f (u k) (u (k + 1)) ≤ (K : ℝ) * (u (k + 1) - z) := by
          rw [← hfz]; exact (le_abs_self _).trans ((hlip (u (k + 1)) (hu (k + 1)) z hz_mem).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]))
        refine ⟨div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hfk)) hden.le,
          div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hfk1)) hden.le, ?_⟩
        rw [← add_div, div_le_iff₀ hden]
        have hsum : (f (u k) - godunovFlux f (u k) (u (k + 1))) +
            (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1))) ≤
              (K : ℝ) * (u (k + 1) - u k) := by linarith
        calc lam * (f (u k) - godunovFlux f (u k) (u (k + 1))) +
              lam * (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1)))
          _ = lam * ((f (u k) - godunovFlux f (u k) (u (k + 1))) +
                (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1)))) := by ring
          _ ≤ lam * ((K : ℝ) * (u (k + 1) - u k)) := mul_le_mul_of_nonneg_left hsum hlam
          _ = (lam * (K : ℝ)) * (u (k + 1) - u k) := by ring
          _ ≤ 1 * (u (k + 1) - u k) := mul_le_mul_of_nonneg_right hcfl hden.le
      · have hden : 0 < u k - u (k + 1) := sub_pos.mpr hgt
        obtain ⟨⟨z, hz, hfz⟩, hmax⟩ := isGreatest_godunovFlux_of_ge hgt.le
          (hf.continuousOn.mono (Set.Icc_subset_Icc (hu (k + 1)).1 (hu k).2))
        have hz_mem : z ∈ Set.Icc m M := ⟨(hu (k + 1)).1.trans hz.1, hz.2.trans (hu k).2⟩
        have hfk := hmax (Set.mem_image_of_mem f ⟨hgt.le, le_rfl⟩)
        have hfk1 := hmax (Set.mem_image_of_mem f ⟨le_rfl, hgt.le⟩)
        have hC_pos : lam * (f (u k) - godunovFlux f (u k) (u (k + 1))) / (u (k + 1) - u k) =
            lam * (godunovFlux f (u k) (u (k + 1)) - f (u k)) / (u k - u (k + 1)) := by
          rw [show u (k + 1) - u k = -(u k - u (k + 1)) by ring,
            show lam * (f (u k) - godunovFlux f (u k) (u (k + 1))) =
              -(lam * (godunovFlux f (u k) (u (k + 1)) - f (u k))) by ring, neg_div_neg_eq]
        have hD_pos :
            lam * (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1))) / (u (k + 1) - u k) =
            lam * (godunovFlux f (u k) (u (k + 1)) - f (u (k + 1))) / (u k - u (k + 1)) := by
          rw [show u (k + 1) - u k = -(u k - u (k + 1)) by ring,
            show lam * (f (u (k + 1)) - godunovFlux f (u k) (u (k + 1))) =
              -(lam * (godunovFlux f (u k) (u (k + 1)) - f (u (k + 1)))) by ring, neg_div_neg_eq]
        rw [hC_pos, hD_pos]
        have h1 : godunovFlux f (u k) (u (k + 1)) - f (u k) ≤ (K : ℝ) * (u k - z) := by
          rw [← hfz]; exact (le_abs_self _).trans ((hlip z hz_mem (u k) (hu k)).trans_eq
            (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)]))
        have h2 : godunovFlux f (u k) (u (k + 1)) - f (u (k + 1)) ≤ (K : ℝ) * (z - u (k + 1)) := by
          rw [← hfz]; exact (le_abs_self _).trans ((hlip z hz_mem (u (k + 1)) (hu (k + 1))).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]))
        refine ⟨div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hfk)) hden.le,
          div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hfk1)) hden.le, ?_⟩
        rw [← add_div, div_le_iff₀ hden]
        have hsum : (godunovFlux f (u k) (u (k + 1)) - f (u k)) +
            (godunovFlux f (u k) (u (k + 1)) - f (u (k + 1))) ≤
              (K : ℝ) * (u k - u (k + 1)) := by linarith
        calc lam * (godunovFlux f (u k) (u (k + 1)) - f (u k)) +
              lam * (godunovFlux f (u k) (u (k + 1)) - f (u (k + 1)))
          _ = lam * ((godunovFlux f (u k) (u (k + 1)) - f (u k)) +
                (godunovFlux f (u k) (u (k + 1)) - f (u (k + 1)))) := by ring
          _ ≤ lam * ((K : ℝ) * (u k - u (k + 1))) := mul_le_mul_of_nonneg_left hsum hlam
          _ = (lam * (K : ℝ)) * (u k - u (k + 1)) := by ring
          _ ≤ 1 * (u k - u (k + 1)) := mul_le_mul_of_nonneg_right hcfl hden.le
  refine ⟨C, D, fun j ↦ ?_, fun k ↦ (hbounds k).1, fun k ↦ (hbounds k).2.1,
    fun k ↦ (hbounds k).2.2⟩
  have hd := hD_mul (j - 1); rw [show j - 1 + 1 = j by omega] at hd
  rw [conservativeFVStep_apply, hC_mul j, hd]; ring

/-- Single-step discrete total-variation summability for Godunov's conservative scheme under
`LipschitzOnWith K f (Set.Icc m M)`, `0 ≤ lam`, and sharp CFL `lam * K ≤ 1`. -/
theorem hasBoundedDiscreteTV_conservativeFVStep_godunovFlux {f : ℝ → ℝ} {K : NNReal} {m M lam : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc m M) (htv : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (conservativeFVStep lam (godunovFlux f) u) := by
  obtain ⟨C, D, hinc, hC, hD, hCD⟩ := godunov_harten_coeffs hf hlam hcfl hu
  exact hasBoundedDiscreteTV_of_hartenIncremental htv hinc hC hD hCD

/-- Single-step Harten TVD contraction bound for Godunov's conservative scheme under
`LipschitzOnWith K f (Set.Icc m M)`, `0 ≤ lam`, and sharp CFL `lam * K ≤ 1`. -/
theorem discreteTotalVariation_conservativeFVStep_godunovFlux_le {f : ℝ → ℝ} {K : NNReal}
    {m M lam : ℝ} (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam)
    (hcfl : lam * (K : ℝ) ≤ 1) {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc m M)
    (htv : HasBoundedDiscreteTV u) :
    discreteTotalVariation (conservativeFVStep lam (godunovFlux f) u) ≤
      discreteTotalVariation u := by
  obtain ⟨C, D, hinc, hC, hD, hCD⟩ := godunov_harten_coeffs hf hlam hcfl hu
  exact discreteTotalVariation_le_of_hartenIncremental htv hinc hC hD hCD

/-- $N$-step discrete total-variation summability for Godunov's conservative scheme on $[m, M]$
under `LipschitzOnWith K f (Set.Icc m M)`, `0 ≤ lam`, and sharp CFL `lam * K ≤ 1`. -/
theorem hasBoundedDiscreteTV_iterate_conservativeFVStep_godunovFlux {f : ℝ → ℝ} {K : NNReal}
    {m M lam : ℝ} (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam)
    (hcfl : lam * (K : ℝ) ≤ 1) {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc m M)
    (htv : HasBoundedDiscreteTV u₀) (N : ℕ) :
    HasBoundedDiscreteTV ((conservativeFVStep lam (godunovFlux f))^[N] u₀) := by
  induction N with
  | zero => exact htv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hasBoundedDiscreteTV_conservativeFVStep_godunovFlux hf hlam hcfl
      (iterate_conservativeFVStep_godunovFlux_mem_Icc hf hlam hcfl hu₀ n) ih

/-- $N$-step Harten TVD bound for Godunov's conservative scheme on $[m, M]$ under
`LipschitzOnWith K f (Set.Icc m M)`, `0 ≤ lam`, and sharp CFL `lam * K ≤ 1`:
$\mathrm{TV}(u^N) \le \mathrm{TV}(u^0)$ for all $N \in \mathbb{N}$. -/
theorem discreteTotalVariation_iterate_conservativeFVStep_godunovFlux_le {f : ℝ → ℝ} {K : NNReal}
    {m M lam : ℝ} (hf : LipschitzOnWith K f (Set.Icc m M)) (hlam : 0 ≤ lam)
    (hcfl : lam * (K : ℝ) ≤ 1) {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc m M)
    (htv : HasBoundedDiscreteTV u₀) (N : ℕ) :
    discreteTotalVariation ((conservativeFVStep lam (godunovFlux f))^[N] u₀) ≤
      discreteTotalVariation u₀ := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (discreteTotalVariation_conservativeFVStep_godunovFlux_le hf hlam hcfl
      (iterate_conservativeFVStep_godunovFlux_mem_Icc hf hlam hcfl hu₀ n)
      (hasBoundedDiscreteTV_iterate_conservativeFVStep_godunovFlux hf hlam hcfl hu₀ htv n)).trans ih

end SharpCFLGodunov

/-! ### 4. Finite-Grid TV Seminorm, TV-Regularized Loss, 5-Epoch Stop, and Complexity -/

section LossStoppingAndComplexity

/-- Finite-grid total variation seminorm $\|\mathbf{w}\|_{\mathrm{TV}} =
\sum_{j : j + 1 < N} |w_{j+1} - w_j|$ on canonical Euclidean space `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def finiteGridTVSeminorm (N : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin N)) :=
  Seminorm.of
    (fun w ↦ ∑ k : {i : Fin N // i.val + 1 < N}, |w ⟨k.1.val + 1, k.2⟩ - w k.1|)
    (fun u v ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [PiLp.add_apply]
      rw [show u ⟨k.1.val + 1, k.2⟩ + v ⟨k.1.val + 1, k.2⟩ - (u k.1 + v k.1) =
        (u ⟨k.1.val + 1, k.2⟩ - u k.1) + (v ⟨k.1.val + 1, k.2⟩ - v k.1) by ring]
      exact abs_add_le _ _)
    (fun a u ↦ by
      rw [Real.norm_eq_abs, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul])

@[simp, grind =] theorem finiteGridTVSeminorm_apply (N : ℕ) (w : EuclideanSpace ℝ (Fin N)) :
    finiteGridTVSeminorm N w =
      ∑ k : {i : Fin N // i.val + 1 < N}, |w ⟨k.1.val + 1, k.2⟩ - w k.1| := rfl

/-- Evaluation of `finiteGridTVSeminorm (N + 1)` as $\sum_{j=0}^{N-1} |w_{j+1} - w_j|$. -/
theorem finiteGridTVSeminorm_succ (N : ℕ) (w : EuclideanSpace ℝ (Fin (N + 1))) :
    finiteGridTVSeminorm (N + 1) w = ∑ j : Fin N, |w j.succ - w j.castSucc| := by
  rw [finiteGridTVSeminorm_apply]
  let e : Fin N ≃ {i : Fin (N + 1) // i.val + 1 < N + 1} :=
    { toFun := fun j ↦ ⟨j.castSucc, Nat.succ_lt_succ j.isLt⟩
      invFun := fun k ↦ ⟨k.1.val, Nat.lt_of_succ_lt_succ k.2⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun k ↦ by ext; rfl }
  rw [← e.sum_comp]; rfl

/-- Constant Euclidean vectors have zero finite-grid total variation. -/
theorem finiteGridTVSeminorm_const (N : ℕ) (c : ℝ) :
    finiteGridTVSeminorm N (WithLp.toLp 2 (fun _ : Fin N ↦ c)) = 0 := by
  simp [finiteGridTVSeminorm_apply]

/-- For $N \ge 2$, `finiteGridTVSeminorm N` has a nontrivial kernel (hence is a proper seminorm):
the nonzero constant vector $(1, \dots, 1)$ has zero total variation. -/
theorem exists_ne_zero_finiteGridTVSeminorm_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∃ v : EuclideanSpace ℝ (Fin N), v ≠ 0 ∧ finiteGridTVSeminorm N v = 0 := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)), fun hv ↦ ?_, finiteGridTVSeminorm_const N 1⟩
  have h0 : (WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin N))
      ⟨0, by omega⟩ = (0 : EuclideanSpace ℝ (Fin N)) ⟨0, by omega⟩ := by rw [hv]
  norm_num at h0

/-- For $N \ge 2$, the discrete step vector $(0, 1, \dots, 1) \in \mathbb{R}^N$ has finite-grid
total variation equal to $1$. -/
theorem finiteGridTVSeminorm_step_eq_one {N : ℕ} (hN : 2 ≤ N) :
    finiteGridTVSeminorm N
      (WithLp.toLp 2 (fun i : Fin N ↦ if i.val = 0 then (0 : ℝ) else 1)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  rw [finiteGridTVSeminorm_succ (m + 1), Fin.sum_univ_succ]; simp

/-- Clamped constant-boundary extension of `w : EuclideanSpace ℝ (Fin (N + 1))` to `ℤ → ℝ`, equal
to `w 0` for $j \le 0$, `w j` on $0 \le j \le N$, and `w (Fin.last N)` for $j \ge N$. -/
def extendClampedToInt {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) (j : ℤ) : ℝ :=
  if j ≤ 0 then w 0 else if h : j.natAbs < N + 1 then w ⟨j.natAbs, h⟩ else w (Fin.last N)
theorem extendClampedToInt_def {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) (j : ℤ) :
    extendClampedToInt w j =
      if j ≤ 0 then w 0 else if h : j.natAbs < N + 1 then w ⟨j.natAbs, h⟩ else w (Fin.last N) := rfl

/-- Left-clamping evaluation of `extendClampedToInt` for $j \le 0$. -/
theorem extendClampedToInt_of_nonpos {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) {j : ℤ}
    (hj : j ≤ 0) : extendClampedToInt w j = w 0 := by simp [extendClampedToInt_def, hj]

/-- Interior evaluation: `extendClampedToInt w k` recovers `w k` for every `k : Fin (N + 1)`. -/
@[simp, grind =] theorem extendClampedToInt_coe_fin {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1)))
    (k : Fin (N + 1)) : extendClampedToInt w (k.val : ℤ) = w k := by
  rw [extendClampedToInt_def]; split_ifs with h0 hlt
  · exact congr_arg w.ofLp (by simpa using h0 : k = 0).symm
  · exact congr_arg w.ofLp (Fin.ext (Int.natAbs_natCast k.val))
  · exact absurd (by simpa using k.isLt) hlt

/-- Right-clamping evaluation of `extendClampedToInt` for $j \ge N$. -/
theorem extendClampedToInt_of_ge {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) {j : ℤ}
    (hj : (N : ℤ) ≤ j) : extendClampedToInt w j = w (Fin.last N) := by
  rw [extendClampedToInt_def]; split_ifs with h0 hlt
  · have hN0 : N = 0 := by omega
    subst hN0; rfl
  · exact congr_arg w.ofLp (Fin.ext (by simp [Fin.last]; omega))
  · rfl

private lemma extendClampedToInt_diff_eq_zero_of_out {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1)))
    {j : ℤ} (hj : j ∉ Finset.Ico (0 : ℤ) (N : ℤ)) :
    |extendClampedToInt w (j + 1) - extendClampedToInt w j| = 0 := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj; rcases hj with hjneg | hjge
  · rw [extendClampedToInt_of_nonpos w (by omega), extendClampedToInt_of_nonpos w (by omega),
      sub_self, abs_zero]
  · rw [extendClampedToInt_of_ge w (by omega), extendClampedToInt_of_ge w hjge, sub_self, abs_zero]

/-- Every clamped finite-grid vector extension `extendClampedToInt w` has bounded discrete total
variation on `ℤ`. -/
theorem hasBoundedDiscreteTV_extendClampedToInt {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) :
    HasBoundedDiscreteTV (extendClampedToInt w) :=
  summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (N : ℤ))
    (fun _ hj ↦ extendClampedToInt_diff_eq_zero_of_out w hj)

/-- Exact agreement between `discreteTotalVariation` on `ℤ` and `finiteGridTVSeminorm (N + 1)`
under clamped boundary extension `extendClampedToInt`. -/
theorem discreteTotalVariation_extendClampedToInt {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) :
    discreteTotalVariation (extendClampedToInt w) = finiteGridTVSeminorm (N + 1) w := by
  rw [discreteTotalVariation_def, tsum_eq_sum (s := Finset.Ico (0 : ℤ) (N : ℤ))
    (fun _ hj ↦ extendClampedToInt_diff_eq_zero_of_out w hj), finiteGridTVSeminorm_succ]
  refine Finset.sum_bij (fun (j : ℤ) (hj : j ∈ Finset.Ico (0 : ℤ) (N : ℤ)) ↦
      (⟨j.natAbs, by rw [Finset.mem_Ico] at hj; omega⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      rw [Finset.mem_Ico] at hj₁ hj₂; have hval := congr_arg Fin.val hEq; dsimp only at hval; omega)
    (fun k _ ↦ ⟨(k.val : ℤ), Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩,
      by ext; simp⟩)
    (fun j hj ↦ ?_)
  have hj' := Finset.mem_Ico.mp hj
  let k : Fin N := ⟨j.natAbs, by omega⟩
  have h0 : extendClampedToInt w j = w k.castSucc := by
    rw [show j = (k.castSucc.val : ℤ) by dsimp [k]; omega, extendClampedToInt_coe_fin]
  have h1 : extendClampedToInt w (j + 1) = w k.succ := by
    rw [show j + 1 = (k.succ.val : ℤ) by dsimp [k]; omega, extendClampedToInt_coe_fin]
  rw [h1, h0]

/-- Total-variation-regularized Euclidean $L^2$ training loss
$L(u_{\mathrm{pred}}) = \|u_{\mathrm{pred}} - u_{\mathrm{target}}\|_2^2 +
w\,(\|u_{\mathrm{pred}}\|_{\mathrm{TV}} - \|u_{\mathrm{target}}\|_{\mathrm{TV}})^2$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def tvRegularizedLoss {N : ℕ} (w : ℝ)
    (uTarget uPred : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖uPred - uTarget‖ ^ 2 + w * (finiteGridTVSeminorm N uPred - finiteGridTVSeminorm N uTarget) ^ 2
theorem tvRegularizedLoss_def {N : ℕ} (w : ℝ) (uTarget uPred : EuclideanSpace ℝ (Fin N)) :
    tvRegularizedLoss w uTarget uPred = ‖uPred - uTarget‖ ^ 2 +
      w * (finiteGridTVSeminorm N uPred - finiteGridTVSeminorm N uTarget) ^ 2 := rfl

/-- Coordinate $\ell^2$ expansion of `tvRegularizedLoss`. -/
theorem tvRegularizedLoss_eq_coord_sum {N : ℕ} (w : ℝ) (uTarget uPred : EuclideanSpace ℝ (Fin N)) :
    tvRegularizedLoss w uTarget uPred = (∑ i : Fin N, (uPred i - uTarget i) ^ 2) +
      w * (finiteGridTVSeminorm N uPred - finiteGridTVSeminorm N uTarget) ^ 2 := by
  rw [tvRegularizedLoss_def, EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]

@[simp, grind =] theorem tvRegularizedLoss_self {N : ℕ} (w : ℝ)
    (uTarget : EuclideanSpace ℝ (Fin N)) : tvRegularizedLoss w uTarget uTarget = 0 := by
  simp [tvRegularizedLoss_def]
@[simp, grind =] theorem tvRegularizedLoss_zero_weight {N : ℕ}
    (uTarget uPred : EuclideanSpace ℝ (Fin N)) :
    tvRegularizedLoss 0 uTarget uPred = ‖uPred - uTarget‖ ^ 2 := by simp [tvRegularizedLoss_def]

/-- Nonnegativity of `tvRegularizedLoss` for nonnegative regularization weight $w \ge 0$. -/
theorem tvRegularizedLoss_nonneg {N : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (uTarget uPred : EuclideanSpace ℝ (Fin N)) : 0 ≤ tvRegularizedLoss w uTarget uPred := by
  rw [tvRegularizedLoss_def]; exact add_nonneg (sq_nonneg _) (mul_nonneg hw (sq_nonneg _))

/-- Exact target identifiability of `tvRegularizedLoss`: for $w \ge 0$, the loss vanishes if and
only if $u_{\mathrm{pred}} = u_{\mathrm{target}}$. -/
theorem tvRegularizedLoss_eq_zero_iff {N : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (uTarget uPred : EuclideanSpace ℝ (Fin N)) :
    tvRegularizedLoss w uTarget uPred = 0 ↔ uPred = uTarget := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [tvRegularizedLoss_def] at h0
    have hnorm_sq : ‖uPred - uTarget‖ ^ 2 = 0 := le_antisymm
      (by linarith [mul_nonneg hw (sq_nonneg
        (finiteGridTVSeminorm N uPred - finiteGridTVSeminorm N uTarget))]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  · rintro rfl; exact tvRegularizedLoss_self w uPred

/-- Monotonicity of `tvRegularizedLoss` with respect to the penalty weight $w_1 \le w_2$. -/
theorem tvRegularizedLoss_mono_weight {N : ℕ} {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
    (uTarget uPred : EuclideanSpace ℝ (Fin N)) :
    tvRegularizedLoss w₁ uTarget uPred ≤ tvRegularizedLoss w₂ uTarget uPred := by
  rw [tvRegularizedLoss_def, tvRegularizedLoss_def]
  linarith [mul_le_mul_of_nonneg_right hw
    (sq_nonneg (finiteGridTVSeminorm N uPred - finiteGridTVSeminorm N uTarget))]

/-- Strict oscillation penalty: when $w > 0$ and predicted TV differs from target TV,
`tvRegularizedLoss` strictly exceeds the pure Euclidean $L^2$ error. -/
theorem norm_sub_sq_lt_tvRegularizedLoss {N : ℕ} {w : ℝ} (hw : 0 < w)
    {uTarget uPred : EuclideanSpace ℝ (Fin N)}
    (htv : finiteGridTVSeminorm N uPred ≠ finiteGridTVSeminorm N uTarget) :
    ‖uPred - uTarget‖ ^ 2 < tvRegularizedLoss w uTarget uPred := by
  rw [tvRegularizedLoss_def]; linarith [mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr htv))]

/-- Five-epoch relative stopping criterion for training reconstruction networks: epoch $n \ge 5$
satisfies $\mathrm{error}_{n-5} > 0$ and
$|\mathrm{error}_n - \mathrm{error}_{n-5}| / \mathrm{error}_{n-5} < 10^{-3}$. -/
def SatisfiesFiveEpochStop (err : ℕ → ℝ) (n : ℕ) : Prop :=
  5 ≤ n ∧ 0 < err (n - 5) ∧ |err n - err (n - 5)| / err (n - 5) < 1 / 1000
theorem satisfiesFiveEpochStop_def (err : ℕ → ℝ) (n : ℕ) :
    SatisfiesFiveEpochStop err n =
      (5 ≤ n ∧ 0 < err (n - 5) ∧ |err n - err (n - 5)| / err (n - 5) < 1 / 1000) := rfl
@[simp, grind =] theorem satisfiesFiveEpochStop_iff (err : ℕ → ℝ) (n : ℕ) :
    SatisfiesFiveEpochStop err n ↔
      5 ≤ n ∧ 0 < err (n - 5) ∧ |err n - err (n - 5)| / err (n - 5) < 1 / 1000 := Iff.rfl

/-- Division-free characterization of `SatisfiesFiveEpochStop`. -/
theorem satisfiesFiveEpochStop_iff_mul (err : ℕ → ℝ) (n : ℕ) :
    SatisfiesFiveEpochStop err n ↔
      5 ≤ n ∧ 0 < err (n - 5) ∧ 1000 * |err n - err (n - 5)| < err (n - 5) := by
  rw [satisfiesFiveEpochStop_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ ?_
  rw [div_lt_iff₀ hpos]; constructor <;> intro h <;> linarith

/-- No epoch $n < 5$ can satisfy `SatisfiesFiveEpochStop`. -/
theorem not_satisfiesFiveEpochStop_of_lt_five {err : ℕ → ℝ} {n : ℕ} (hn : n < 5) :
    ¬ SatisfiesFiveEpochStop err n := fun h ↦ by have h5 := h.1; omega

/-- First stopping epoch $\min \{n \in \mathbb{N} \mid \mathrm{SatisfiesFiveEpochStop}(\mathrm{err},
n)\}$ given existence of a stopping epoch. -/
noncomputable def firstStoppingEpoch {err : ℕ → ℝ} (h : ∃ n, SatisfiesFiveEpochStop err n) : ℕ :=
  @Nat.find (SatisfiesFiveEpochStop err) (Classical.decPred _) h
theorem firstStoppingEpoch_def {err : ℕ → ℝ} (h : ∃ n, SatisfiesFiveEpochStop err n) :
    firstStoppingEpoch h = @Nat.find (SatisfiesFiveEpochStop err) (Classical.decPred _) h := rfl

/-- Specification: `firstStoppingEpoch h` satisfies `SatisfiesFiveEpochStop`. -/
theorem firstStoppingEpoch_spec {err : ℕ → ℝ} (h : ∃ n, SatisfiesFiveEpochStop err n) :
    SatisfiesFiveEpochStop err (firstStoppingEpoch h) :=
  @Nat.find_spec (SatisfiesFiveEpochStop err) (Classical.decPred _) h

/-- Minimality: no epoch strictly preceding `firstStoppingEpoch h` satisfies
`SatisfiesFiveEpochStop`. -/
theorem firstStoppingEpoch_min {err : ℕ → ℝ} (h : ∃ n, SatisfiesFiveEpochStop err n)
    {m : ℕ} (hm : m < firstStoppingEpoch h) : ¬ SatisfiesFiveEpochStop err m :=
  @Nat.find_min (SatisfiesFiveEpochStop err) (Classical.decPred _) h m hm

/-- Every stopping epoch is at least `firstStoppingEpoch h`. -/
theorem firstStoppingEpoch_le {err : ℕ → ℝ} (h : ∃ n, SatisfiesFiveEpochStop err n)
    {m : ℕ} (hm : SatisfiesFiveEpochStop err m) : firstStoppingEpoch h ≤ m :=
  @Nat.find_min' (SatisfiesFiveEpochStop err) (Classical.decPred _) h m hm

/-- Lower bound `5 ≤ firstStoppingEpoch h`. -/
theorem five_le_firstStoppingEpoch {err : ℕ → ℝ} (h : ∃ n, SatisfiesFiveEpochStop err n) :
    5 ≤ firstStoppingEpoch h := (firstStoppingEpoch_spec h).1

/-- Negative separation witness: pure zero-limit geometric decay $n \mapsto (1/2)^n$ has constant
5-epoch relative change $31/32 \ge 10^{-3}$ and never triggers `SatisfiesFiveEpochStop`. -/
theorem not_satisfiesFiveEpochStop_half_pow (n : ℕ) :
    ¬ SatisfiesFiveEpochStop (fun k ↦ (1 / 2 : ℝ) ^ k) n := by
  rw [satisfiesFiveEpochStop_iff_mul]; rintro ⟨hn5, _, hlt⟩
  have hpow_eq : (1 / 2 : ℝ) ^ n = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n - 5) := by
    conv_lhs => rw [show n = (n - 5) + 5 by omega, pow_add]
    ring
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n - 5) := by positivity
  rw [hpow_eq, show |(1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n - 5) - (1 / 2 : ℝ) ^ (n - 5)| =
    (31 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n - 5) by
      rw [show (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n - 5) - (1 / 2 : ℝ) ^ (n - 5) =
        -((31 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n - 5)) by ring, abs_neg, abs_of_pos (by positivity)]]
    at hlt
  linarith

/-- Positive witness: geometric decay $n \mapsto 1 + (1/2)^n$ toward a positive asymptotic error
floor satisfies `SatisfiesFiveEpochStop` at epoch $n = 15$. -/
theorem satisfiesFiveEpochStop_geomFloor_fifteen :
    SatisfiesFiveEpochStop (fun k ↦ 1 + (1 / 2 : ℝ) ^ k) 15 := by
  rw [satisfiesFiveEpochStop_iff_mul]; norm_num

/-- Exact stopping time witness: for $n \mapsto 1 + (1/2)^n$, `firstStoppingEpoch` equals $15$. -/
theorem firstStoppingEpoch_geomFloor_eq_fifteen :
    firstStoppingEpoch ⟨15, satisfiesFiveEpochStop_geomFloor_fifteen⟩ = 15 := by
  refine le_antisymm (firstStoppingEpoch_le _ satisfiesFiveEpochStop_geomFloor_fifteen) ?_
  by_contra hlt; push Not at hlt
  set m := firstStoppingEpoch ⟨15, satisfiesFiveEpochStop_geomFloor_fifteen⟩
  have hspec := firstStoppingEpoch_spec ⟨15, satisfiesFiveEpochStop_geomFloor_fifteen⟩
  change SatisfiesFiveEpochStop (fun k ↦ 1 + (1 / 2 : ℝ) ^ k) m at hspec
  rw [satisfiesFiveEpochStop_iff_mul] at hspec; rcases hspec with ⟨hm5, _, hrel⟩
  have hm9 : m - 5 ≤ 9 := by omega
  have hx_ge : (1 / 512 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - 5) :=
    (show (1 / 512 : ℝ) = (1 / 2) ^ 9 by norm_num).trans_le
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm9)
  have hdiff : |(1 + (1 / 2 : ℝ) ^ m) - (1 + (1 / 2 : ℝ) ^ (m - 5))| =
      (31 / 32 : ℝ) * (1 / 2 : ℝ) ^ (m - 5) := by
    have hm_eq : (1 / 2 : ℝ) ^ m = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (m - 5) := by
      conv_lhs => rw [show m = (m - 5) + 5 by omega, pow_add]
      ring
    rw [hm_eq, show (1 + (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (m - 5)) - (1 + (1 / 2 : ℝ) ^ (m - 5)) =
      -((31 / 32 : ℝ) * (1 / 2 : ℝ) ^ (m - 5)) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [hdiff] at hrel; linarith

/-- Total layer count $6 N$ of the unrolled $N$-step neural Godunov residual network. -/
def godunovUnrolledLayerCount (N : ℕ) : ℕ := N * 6
theorem godunovUnrolledLayerCount_def (N : ℕ) : godunovUnrolledLayerCount N = N * 6 := rfl
@[simp, grind =] theorem godunovUnrolledLayerCount_zero : godunovUnrolledLayerCount 0 = 0 := rfl
theorem godunovUnrolledLayerCount_succ (N : ℕ) :
    godunovUnrolledLayerCount (N + 1) = godunovUnrolledLayerCount N + 6 := by
  rw [godunovUnrolledLayerCount_def, godunovUnrolledLayerCount_def, Nat.add_mul, Nat.one_mul]

/-- Unrolled depth of the 64-step neural Godunov residual network: $64 \times 6 = 384$ layers. -/
theorem godunovUnrolledLayerCount_sixtyFour : godunovUnrolledLayerCount 64 = 384 := rfl

/-- Total layer count $13 N$ of the unrolled $N$-step neural MUSCL-Godunov reconstruction network.
-/
def reconstructionUnrolledLayerCount (N : ℕ) : ℕ := N * 13
theorem reconstructionUnrolledLayerCount_def (N : ℕ) :
    reconstructionUnrolledLayerCount N = N * 13 := rfl
@[simp, grind =] theorem reconstructionUnrolledLayerCount_zero :
    reconstructionUnrolledLayerCount 0 = 0 := rfl
theorem reconstructionUnrolledLayerCount_succ (N : ℕ) :
    reconstructionUnrolledLayerCount (N + 1) = reconstructionUnrolledLayerCount N + 13 := by
  rw [reconstructionUnrolledLayerCount_def, reconstructionUnrolledLayerCount_def,
    Nat.add_mul, Nat.one_mul]

/-- Unrolled depth of the 64-step neural reconstruction network: $64 \times 13 = 832$ layers. -/
theorem reconstructionUnrolledLayerCount_sixtyFour : reconstructionUnrolledLayerCount 64 = 832 :=
  rfl

/-- For any positive step count $N > 0$, the unrolled reconstruction network is strictly deeper
than the unrolled Godunov network ($6 N < 13 N$). -/
theorem godunovUnrolledLayerCount_lt_reconstructionUnrolledLayerCount {N : ℕ} (hN : 0 < N) :
    godunovUnrolledLayerCount N < reconstructionUnrolledLayerCount N := by
  rw [godunovUnrolledLayerCount_def, reconstructionUnrolledLayerCount_def]; omega

/-- Local $1$-Lipschitz regularity of the inviscid Burgers flux $u \mapsto u^2/2$ on $[-1, 1]$. -/
theorem lipschitzOnWith_burgers_Icc_neg_one_one :
    LipschitzOnWith 1 (fun u : ℝ ↦ u ^ 2 / 2) (Set.Icc (-1 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show x ^ 2 / 2 - y ^ 2 / 2 = ((x + y) / 2) * (x - y) by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)

/-- Local $1$-Lipschitz regularity of the Lighthill–Whitham–Richards traffic flux
$u \mapsto u - u^2$ on $[0, 1]$. -/
theorem lipschitzOnWith_lwr_Icc_zero_one :
    LipschitzOnWith 1 (fun u : ℝ ↦ u - u ^ 2) (Set.Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show (x - x ^ 2) - (y - y ^ 2) = (1 - (x + y)) * (x - y) by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩)

/-- Benchmark spatial mesh and CFL discretization identities for $128$ cells (`nx = 129` interfaces)
on $[-1, 1]$ evolved for $64$ time steps to $t_{\mathrm{end}} = 1/4$: cell width $h = 1/64$, time
step $\delta = 1/256$, and mesh ratio $\mathrm{CFL} = \delta / h = 1/4$. -/
theorem benchmark_mesh_cfl_identities :
    129 - 1 = 128 ∧ ((1 : ℝ) - (-1)) / 128 = 1 / 64 ∧ ((1 / 4 : ℝ) / 64) = 1 / 256 ∧
      NumericalAnalysis.FiniteVolume.timePoint (1 / 256) 64 = 1 / 4 ∧
      ((1 / 256 : ℝ) / (1 / 64)) = 1 / 4 ∧
      NumericalAnalysis.FiniteVolume.cflTimeStep (1 / 4) (1 / 64) 1 = 1 / 256 := by
  rw [NumericalAnalysis.FiniteVolume.timePoint_def, NumericalAnalysis.FiniteVolume.cflTimeStep_def]
  norm_num

/-- CFL stability verification on the benchmark discretization $(\delta, h, L, \nu) =
(1/256, 1/64, 1, 1/4)$ for inviscid Burgers on $[-1, 1]$. -/
theorem satisfiesCFLCondition_benchmark_burgers :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition (1 / 256) (1 / 64) 1 (1 / 4) := by
  rw [NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff]; norm_num

/-- CFL stability verification on the benchmark discretization $(\delta, h, L, \nu) =
(1/256, 1/64, 1, 1/4)$ for Lighthill–Whitham–Richards traffic flow on $[0, 1]$. -/
theorem satisfiesCFLCondition_benchmark_lwr :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition (1 / 256) (1 / 64) 1 (1 / 4) :=
  satisfiesCFLCondition_benchmark_burgers

/-- Joint intended-domain non-vacuity synthesis on the benchmark 64-step inviscid Burgers Godunov
scheme (`lam = 1 / 4`) starting from the discontinuous Riemann step $u_0 = \mathbf{1}_{j \ge 0}$:
all hypotheses of the sharp-CFL Godunov $N$-step theorem hold simultaneously, every cell state at
step $64$ remains in $[-1, 1]$, and the 64-step discrete total variation is bounded by
$\mathrm{TV}(u_0) = 1$. -/
theorem benchmark_burgers_godunov_nonvacuity :
    let u₀ : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    (∀ j : ℤ, u₀ j ∈ Set.Icc (-1 : ℝ) 1) ∧ discreteTotalVariation u₀ = 1 ∧
      (∀ j : ℤ,
        (conservativeFVStep (1 / 4) (NumericalAnalysis.FiniteVolume.godunovFlux f))^[64] u₀ j ∈
          Set.Icc (-1 : ℝ) 1) ∧
      HasBoundedDiscreteTV
        ((conservativeFVStep (1 / 4) (NumericalAnalysis.FiniteVolume.godunovFlux f))^[64] u₀) ∧
      discreteTotalVariation
        ((conservativeFVStep (1 / 4) (NumericalAnalysis.FiniteVolume.godunovFlux f))^[64] u₀) ≤
          1 := by
  intro u₀ f
  have hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    dsimp only [u₀]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hlam : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hcfl : (1 / 4 : ℝ) * ((1 : NNReal) : ℝ) ≤ 1 := by norm_num
  refine ⟨hu₀, discreteTotalVariation_unitStep,
    iterate_conservativeFVStep_godunovFlux_mem_Icc
      lipschitzOnWith_burgers_Icc_neg_one_one hlam hcfl hu₀ 64,
    hasBoundedDiscreteTV_iterate_conservativeFVStep_godunovFlux
      lipschitzOnWith_burgers_Icc_neg_one_one hlam hcfl hu₀ hasBoundedDiscreteTV_unitStep 64, ?_⟩
  exact (discreteTotalVariation_iterate_conservativeFVStep_godunovFlux_le
    lipschitzOnWith_burgers_Icc_neg_one_one hlam hcfl hu₀ hasBoundedDiscreteTV_unitStep 64).trans_eq
    discreteTotalVariation_unitStep

end LossStoppingAndComplexity

end Papers.arxiv_2609_32887
