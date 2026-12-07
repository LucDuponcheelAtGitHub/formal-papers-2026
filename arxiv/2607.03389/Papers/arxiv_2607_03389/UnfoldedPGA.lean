module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolrasoul Sakhaei Gharagezlou, Pouya
   Mobaraki, Mehdi Monemi, Nhan T. Nguyen, Mehdi Rasti, Samad Ali, Matti Latva-aho,
   "Deep-Unfolded Wideband ISAC Beamforming for DMA Under Frequency-Selective Lorentzian Model",
   arXiv:2607.03389 (v1), https://arxiv.org/abs/2607.03389. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03389.LorentzianGradients
public import Papers.arxiv_2607_03389.BeamformingGradients

/-!
# Deep-Unfolded PGA Framework, Complexity Analysis, and Model Non-Vacuity

This module formalizes Section III of Gharagezlou et al., covering:
- The alternating projected gradient ascent (PGA) update rules for the resonance frequencies
  $\mathbf{f}^{\mathsf R}$, damping factors $\boldsymbol{\kappa}$, and digital beamformers
  $\mathbf{W}_m$, together with Frobenius-norm power projection (`eq19`, `eq21`, `eq17`, `eq18`).
- The $I$-layer deep-unfolded PGA architecture (`fig_deep`, `Algorithm1`) and unsupervised
  training loss (`eq35`).
- Exact per-task and overall arithmetic operation counts from `Table I`, including the algebraic
  reconciliation of the reported `Overall` polynomial and asymptotic complexity comparisons against
  line-search PGA and successive convex approximation (SCA) (`Section III-C`).
- A joint intended-domain non-vacuity construction (`joint_model_nonvacuous`) on a multi-subcarrier,
  multi-microstrip, multi-element, multi-user ISAC system (`Nd = 2`, `Ne = 2`, `K = 2`, `M = 2`).

## Main declarations

- `pgaUpdateFR`, `pgaUpdateKappa`, `pgaGradientStepW`, and `projectBeamformer`: PGA gradient
  ascent updates and transmit-power projection (`eq19`, `eq21`, `eq17`, `eq18`).
- `systemPower_projectBeamformer_eq` and `systemPower_projectBeamformer_le`: power normalization
  and unconditional feasibility of projected beamformers.
- `PGAIterate`, `pgaLayerStep`, `unfoldedPGA`, `unfoldedPGA_power_feasible`,
  `unfoldedPGA_feasible15`, `unfoldedTrainingLoss`, and `datasetTrainingLoss`: deep-unfolded
  network layer recursion, feasibility preservation, and training objective (`fig_deep`,
  `Algorithm1`, `eq35`).
- `opsEq29`, `opsEq30`, `opsEq32`, `opsEq33`, `opsEq23`, `opsEq24`, `opsEq25`,
  `tableISumOfTasks`, and `tableIOverallReported`: arithmetic operation counts in `Table I`.
- `tableISumOfTasks_eq_overall_add_diff`, `tableI_sum_vs_overall_witness`,
  `unfoldedPGA_ops_le_const`, `unfoldedPGA_le_lineSearch`, and `unfoldedPGA_le_sca`: exact
  complexity identities and dominance bounds (`Section III-C`).
- `joint_model_nonvacuous`: simultaneous non-vacuity of `IsFeasible15`, `IsBarrierDomain`,
  positive user SINRs, positive radar SNRs, and 1-layer `unfoldedPGA` feasibility on a
  non-degenerate system.

## Source correspondence

- `main.tex` (`arXiv:2607.03389v1`), Section III-A (Eqs. (23), (24), (15), (19)),
  Section III-B (Fig. 3, Eq. (30)), and Section III-C.
-/

public section

namespace Papers.arxiv_2607_03389

open scoped Matrix ComplexConjugate

/-! ### Section III-A: PGA Update Equations and Power Projection -/

/-- PGA gradient ascent update for the DMA element resonance frequencies
$(\mathbf{f}^{\mathsf R})^{(i+1)} = (\mathbf{f}^{\mathsf R})^{(i)} +
  \mu_{\mathbf{f}^{\mathsf R}}^{(i)} \big(\xi \nabla_{\mathbf{f}^{\mathsf R}}
  \gamma^{\mathsf u,\mathsf{tot}} + (1 - \xi)\nabla_{\mathbf{f}^{\mathsf R}}
  \gamma^{\mathsf r,\mathsf{tot}} + \omega \nabla_{\mathbf{f}^{\mathsf R}} \Lambda\big)$
(`eq19`). -/
noncomputable def pgaUpdateFR {Nd Ne K M : ℕ} (ξ ω μfR : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    Fin Nd → Fin Ne → ℝ :=
  fun i l ↦ fR i l + μfR *
    (ξ * gradFRUserSINRTot gu H F fm fR κ W σuSq (i, l) +
     (1 - ξ) * gradFRRadarSNRTot σrSq Gr H F fm fR κ W (i, l) +
     ω * gradFRBarrier gu H F fm fR κ W σuSq Γmin (i, l))

@[simp]
lemma pgaUpdateFR_apply {Nd Ne K M : ℕ} (ξ ω μfR : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (i : Fin Nd) (l : Fin Ne) :
    pgaUpdateFR ξ ω μfR gu Gr H F fm fR κ W σuSq σrSq Γmin i l =
      fR i l + μfR *
        (ξ * gradFRUserSINRTot gu H F fm fR κ W σuSq (i, l) +
         (1 - ξ) * gradFRRadarSNRTot σrSq Gr H F fm fR κ W (i, l) +
         ω * gradFRBarrier gu H F fm fR κ W σuSq Γmin (i, l)) := by
  simp only [pgaUpdateFR]

lemma pgaUpdateFR_zero_step {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    pgaUpdateFR ξ ω 0 gu Gr H F fm fR κ W σuSq σrSq Γmin = fR := by
  ext i l
  simp

/-- PGA gradient ascent update for the DMA element damping factors
$\boldsymbol{\kappa}^{(i+1)} = \boldsymbol{\kappa}^{(i)} +
  \mu_{\boldsymbol{\kappa}}^{(i)} \big(\xi \nabla_{\boldsymbol{\kappa}}
  \gamma^{\mathsf u,\mathsf{tot}} + (1 - \xi)\nabla_{\boldsymbol{\kappa}}
  \gamma^{\mathsf r,\mathsf{tot}} + \omega \nabla_{\boldsymbol{\kappa}} \Lambda\big)$
(`eq21`). -/
noncomputable def pgaUpdateKappa {Nd Ne K M : ℕ} (ξ ω μκ : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    Fin Nd → Fin Ne → ℝ :=
  fun i l ↦ κ i l + μκ *
    (ξ * gradKappaUserSINRTot gu H F fm fR κ W σuSq (i, l) +
     (1 - ξ) * gradKappaRadarSNRTot σrSq Gr H F fm fR κ W (i, l) +
     ω * gradKappaBarrier gu H F fm fR κ W σuSq Γmin (i, l))

@[simp]
lemma pgaUpdateKappa_apply {Nd Ne K M : ℕ} (ξ ω μκ : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (i : Fin Nd) (l : Fin Ne) :
    pgaUpdateKappa ξ ω μκ gu Gr H F fm fR κ W σuSq σrSq Γmin i l =
      κ i l + μκ *
        (ξ * gradKappaUserSINRTot gu H F fm fR κ W σuSq (i, l) +
         (1 - ξ) * gradKappaRadarSNRTot σrSq Gr H F fm fR κ W (i, l) +
         ω * gradKappaBarrier gu H F fm fR κ W σuSq Γmin (i, l)) := by
  simp only [pgaUpdateKappa]

lemma pgaUpdateKappa_zero_step {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    pgaUpdateKappa ξ ω 0 gu Gr H F fm fR κ W σuSq σrSq Γmin = κ := by
  ext i l
  simp

/-- Unprojected gradient ascent step for the joint digital precoding matrices
$\tilde{\mathbf{W}}_m = \mathbf{W}_m^{(i)} + \mu_{\mathbf{W}}^{(i)}
  \big(\xi \nabla_{\mathbf{W}_m} \gamma^{\mathsf u,\mathsf{tot}} +
  (1 - \xi)\nabla_{\mathbf{W}_m} \gamma^{\mathsf r,\mathsf{tot}} +
  \omega \nabla_{\mathbf{W}_m} \Lambda\big)$ (`eq17`). -/
noncomputable def pgaGradientStepW {Nd Ne K M : ℕ} (ξ ω μW : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  fun m ↦ W m + (μW : ℂ) •
    ((ξ : ℂ) • gradWUserSINRTot gu H F fm fR κ W σuSq m +
     ((1 - ξ : ℝ) : ℂ) • gradWRadarSNRTot σrSq Gr H F fm fR κ W m +
     (ω : ℂ) • gradWBarrier gu H F fm fR κ W σuSq Γmin m)

@[simp]
lemma pgaGradientStepW_apply {Nd Ne K M : ℕ} (ξ ω μW : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (m : Fin M) :
    pgaGradientStepW ξ ω μW gu Gr H F fm fR κ W σuSq σrSq Γmin m =
      W m + (μW : ℂ) •
        ((ξ : ℂ) • gradWUserSINRTot gu H F fm fR κ W σuSq m +
         ((1 - ξ : ℝ) : ℂ) • gradWRadarSNRTot σrSq Gr H F fm fR κ W m +
         (ω : ℂ) • gradWBarrier gu H F fm fR κ W σuSq Γmin m) := by
  simp only [pgaGradientStepW]

lemma pgaGradientStepW_zero_step {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    pgaGradientStepW ξ ω 0 gu Gr H F fm fR κ W σuSq σrSq Γmin = W := by
  ext m n c
  simp

/-- Frobenius-norm transmit-power projection
$\mathbf{W}_m^{\mathrm{proj}} = \sqrt{\frac{P^{\mathsf{max}}}{\sum_{\ell=1}^M
  \Vert \mathbf{H}_\ell \mathbf{Q}_\ell \mathbf{W}_\ell \Vert_{\mathcal{F}}^2}}\, \mathbf{W}_m$
(`eq18`). -/
noncomputable def projectBeamformer {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (Pmax : ℝ) : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  fun m ↦ (Real.sqrt (Pmax / systemPower H Q W) : ℂ) • W m

@[simp]
lemma projectBeamformer_apply {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (Pmax : ℝ) (m : Fin M) :
    projectBeamformer H Q W Pmax m =
      (Real.sqrt (Pmax / systemPower H Q W) : ℂ) • W m := by
  simp only [projectBeamformer]

private lemma frobNormSq_smul_complex {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (A : Matrix α β ℂ) :
    frobNormSq (c • A) = Complex.normSq c * frobNormSq A := by
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- When total radiated power is strictly positive and $P^{\mathsf{max}} \ge 0$, projecting onto
the power ball achieves exact equality $P(\mathbf{W}^{\mathrm{proj}}) = P^{\mathsf{max}}$
(`eq18`). -/
theorem systemPower_projectBeamformer_eq {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (hP : 0 < systemPower H Q W) :
    systemPower H Q (projectBeamformer H Q W Pmax) = Pmax := by
  have hscale :
      systemPower H Q (projectBeamformer H Q W Pmax) =
        (Real.sqrt (Pmax / systemPower H Q W)) ^ 2 * systemPower H Q W := by
    simp only [systemPower_def, projectBeamformer_apply, Matrix.mul_smul,
      frobNormSq_smul_complex, Complex.normSq_ofReal, sq, Finset.mul_sum]
  rw [hscale, Real.sq_sqrt (div_nonneg hPmax hP.le), div_mul_cancel₀ Pmax hP.ne']

/-- Unconditionally for any $P^{\mathsf{max}} \ge 0$ (including when total input power is zero),
the projected beamformer satisfies the transmit-power constraint (`eq15b`, `eq18`). -/
theorem systemPower_projectBeamformer_le {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {Pmax : ℝ} (hPmax : 0 ≤ Pmax) :
    systemPower H Q (projectBeamformer H Q W Pmax) ≤ Pmax := by
  rcases eq_or_lt_of_le (systemPower_nonneg H Q W) with hzero | hpos
  · have hscale :
        systemPower H Q (projectBeamformer H Q W Pmax) =
          (Real.sqrt (Pmax / systemPower H Q W)) ^ 2 * systemPower H Q W := by
      simp only [systemPower_def, projectBeamformer_apply, Matrix.mul_smul,
        frobNormSq_smul_complex, Complex.normSq_ofReal, sq, Finset.mul_sum]
    rw [hscale, ← hzero, mul_zero]
    exact hPmax
  · exact le_of_eq (systemPower_projectBeamformer_eq H Q W hPmax hpos)

/-! ### Section III-B: Deep-Unfolded PGA Model, Algorithm 1, and Training Loss -/

/-- Optimization iterate state $(\mathbf{f}^{\mathsf R}, \boldsymbol{\kappa}, \mathbf{W})$
propagated across layers of the deep-unfolded PGA architecture (`fig_deep`, `Algorithm1`). -/
@[ext]
structure PGAIterate (Nd Ne K M : ℕ) where
  /-- DMA element resonance frequencies $f_{i,l}^{\mathsf R}$ (`eq6`). -/
  fR : Fin Nd → Fin Ne → ℝ
  /-- DMA element damping factors $\kappa_{i,l}$ (`eq6`). -/
  κ : Fin Nd → Fin Ne → ℝ
  /-- Joint digital precoding matrices $\mathbf{W}_m$ across all $M$ subcarriers (`eq8`). -/
  W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ

/-- Single layer of the deep-unfolded PGA network (`fig_deep`, `Algorithm1` steps 4–7):
1. Update $\mathbf{f}^{\mathsf R}$ via `pgaUpdateFR` (`eq19`).
2. Update $\boldsymbol{\kappa}$ via `pgaUpdateKappa` (`eq21`).
3. Reconstruct $\mathbf{Q}_m$ at the updated $((\mathbf{f}^{\mathsf R})', \boldsymbol{\kappa}')$
   via `dmaWeightMatrix` (`eq6`, `eq7`).
4. Step $\mathbf{W}_m$ via `pgaGradientStepW` at $((\mathbf{f}^{\mathsf R})', \boldsymbol{\kappa}')$
   (`eq17`) and project onto the power constraint via `projectBeamformer` (`eq18`). -/
noncomputable def pgaLayerStep {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax μfR μκ μW : ℝ) (st : PGAIterate Nd Ne K M) : PGAIterate Nd Ne K M :=
  let fR' := pgaUpdateFR ξ ω μfR gu Gr H F fm st.fR st.κ st.W σuSq σrSq Γmin
  let κ' := pgaUpdateKappa ξ ω μκ gu Gr H F fm st.fR st.κ st.W σuSq σrSq Γmin
  let Q' := fun m ↦ dmaWeightMatrix F (fm m) fR' κ'
  let Wtilde := pgaGradientStepW ξ ω μW gu Gr H F fm fR' κ' st.W σuSq σrSq Γmin
  { fR := fR'
    κ := κ'
    W := projectBeamformer H Q' Wtilde Pmax }

lemma pgaLayerStep_def {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax μfR μκ μW : ℝ) (st : PGAIterate Nd Ne K M) :
    pgaLayerStep ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW st =
      let fR' := pgaUpdateFR ξ ω μfR gu Gr H F fm st.fR st.κ st.W σuSq σrSq Γmin
      let κ' := pgaUpdateKappa ξ ω μκ gu Gr H F fm st.fR st.κ st.W σuSq σrSq Γmin
      { fR := fR'
        κ := κ'
        W := projectBeamformer H (fun m ↦ dmaWeightMatrix F (fm m) fR' κ')
          (pgaGradientStepW ξ ω μW gu Gr H F fm fR' κ' st.W σuSq σrSq Γmin) Pmax } := by
  simp only [pgaLayerStep]

/-- $I$-layer deep-unfolded PGA forward pass (`fig_deep`, `Algorithm1`), unrolling $I$ layers
with trainable step-size schedules $\{\mu_{\mathbf{f}^{\mathsf R}}^{(i)},
\mu_{\boldsymbol{\kappa}}^{(i)}, \mu_{\mathbf{W}}^{(i)}\}_{i=0}^{I-1}$. -/
noncomputable def unfoldedPGA {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (μfR μκ μW : ℕ → ℝ) : ℕ → PGAIterate Nd Ne K M → PGAIterate Nd Ne K M
  | 0, init => init
  | I + 1, init =>
      pgaLayerStep ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax (μfR I) (μκ I) (μW I)
        (unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init)

@[simp]
lemma unfoldedPGA_zero {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (μfR μκ μW : ℕ → ℝ) (init : PGAIterate Nd Ne K M) :
    unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW 0 init = init := by
  cases init
  simp only [unfoldedPGA]

@[simp]
lemma unfoldedPGA_succ {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (μfR μκ μW : ℕ → ℝ) (I : ℕ) (init : PGAIterate Nd Ne K M) :
    unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW (I + 1) init =
      pgaLayerStep ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax (μfR I) (μκ I) (μW I)
        (unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init) := by
  cases init
  simp only [unfoldedPGA]

/-- When step sizes are constant across layers (classical fixed-step PGA), `unfoldedPGA`
coincides with `Nat.iterate` of `pgaLayerStep`. -/
theorem unfoldedPGA_eq_iterate_const {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax cFR cKappa cW : ℝ) (I : ℕ) (init : PGAIterate Nd Ne K M) :
    unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax
      (fun _ ↦ cFR) (fun _ ↦ cKappa) (fun _ ↦ cW) I init =
      (pgaLayerStep ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax cFR cKappa cW)^[I] init := by
  induction I generalizing init with
  | zero => simp
  | succ I ih =>
      rw [unfoldedPGA_succ, ih, Function.iterate_succ_apply']

/-- For any depth $I \ge 1$ and power budget $P^{\mathsf{max}} \ge 0$, the output of the
$I$-layer deep-unfolded PGA network satisfies the transmit-power constraint (`eq15b`, `eq18`). -/
theorem unfoldedPGA_power_feasible {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (μfR μκ μW : ℕ → ℝ)
    {I : ℕ} (hI : 1 ≤ I) (init : PGAIterate Nd Ne K M) :
    let out := unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init
    systemPower H (fun m ↦ dmaWeightMatrix F (fm m) out.fR out.κ) out.W ≤ Pmax := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : I ≠ 0)
  dsimp only [unfoldedPGA_succ, pgaLayerStep]
  exact systemPower_projectBeamformer_le H _ _ hPmax

/-- When $I \ge 1$, $P^{\mathsf{max}} \ge 0$, the $I$-layer output resonance frequencies and
damping factors remain strictly positive, and the output user SINRs meet the QoS thresholds
$\Gamma_k^{\mathsf{min}}$, the $I$-layer output satisfies full problem feasibility
`IsFeasible15` (`eq15b`–`eq15d`). -/
theorem unfoldedPGA_feasible15 {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (μfR μκ μW : ℕ → ℝ)
    {I : ℕ} (hI : 1 ≤ I) (init : PGAIterate Nd Ne K M)
    (hfR : ∀ i l,
      0 < (unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init).fR i l)
    (hκ : ∀ i l,
      0 < (unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init).κ i l)
    (hqos : ∀ k : Fin K,
      let out := unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init
      Γmin k ≤ ∑ m : Fin M, systemUserSINR gu H F fm out.fR out.κ out.W σuSq m k) :
    let out := unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init
    IsFeasible15 gu H F fm out.fR out.κ out.W σuSq Pmax Γmin := by
  dsimp only
  refine ⟨unfoldedPGA_power_feasible ξ ω gu Gr H F fm σuSq σrSq Γmin hPmax μfR μκ μW hI init,
    ?_, hqos⟩
  intro m i l
  exact lorentzResponse_mem_lorentzFeasibleSet (F i l) (fm m) (hfR i l) (hκ i l)

/-- Unsupervised per-realization training loss
$\mathcal{L}(\boldsymbol{\mu}_{\mathbf{f}^{\mathsf R}}, \boldsymbol{\mu}_{\boldsymbol{\kappa}},
  \boldsymbol{\mu}_{\mathbf{W}}) = -f((\mathbf{f}^{\mathsf R})^{(I)}, \boldsymbol{\kappa}^{(I)},
  \mathbf{W}^{(I)})$
of the $I$-layer deep-unfolded PGA model (`eq35`). -/
noncomputable def unfoldedTrainingLoss {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (I : ℕ) (init : PGAIterate Nd Ne K M)
    (μfR μκ μW : ℕ → ℝ) : ℝ :=
  let out := unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init;
  -systemObjective16 ξ ω gu Gr H F fm out.fR out.κ out.W σuSq σrSq Γmin

lemma unfoldedTrainingLoss_def {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (I : ℕ) (init : PGAIterate Nd Ne K M)
    (μfR μκ μW : ℕ → ℝ) :
    unfoldedTrainingLoss ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax I init μfR μκ μW =
      let out := unfoldedPGA ξ ω gu Gr H F fm σuSq σrSq Γmin Pmax μfR μκ μW I init;
      -systemObjective16 ξ ω gu Gr H F fm out.fR out.κ out.W σuSq σrSq Γmin := by
  simp only [unfoldedTrainingLoss]

/-- Empirical dataset training loss across $S$ channel realizations under normalized unit noise
powers $\sigma_{m,k}^2 = 1$ and $\tilde{\sigma}_m^2 = 1$ (`Section III-B2`). -/
noncomputable def datasetTrainingLoss {Nd Ne K M S : ℕ} (ξ ω : ℝ)
    (gu : Fin S → Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin S → Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (I : ℕ) (init : Fin S → PGAIterate Nd Ne K M)
    (μfR μκ μW : ℕ → ℝ) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S,
    unfoldedTrainingLoss ξ ω (gu s) (Gr s) (H s) F fm
      (fun _ _ ↦ 1) (fun _ ↦ 1) Γmin Pmax I (init s) μfR μκ μW

lemma datasetTrainingLoss_def {Nd Ne K M S : ℕ} (ξ ω : ℝ)
    (gu : Fin S → Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin S → Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (I : ℕ) (init : Fin S → PGAIterate Nd Ne K M)
    (μfR μκ μW : ℕ → ℝ) :
    datasetTrainingLoss ξ ω gu Gr H F fm Γmin Pmax I init μfR μκ μW =
      (1 / (S : ℝ)) * ∑ s : Fin S,
        unfoldedTrainingLoss ξ ω (gu s) (Gr s) (H s) F fm
          (fun _ _ ↦ 1) (fun _ ↦ 1) Γmin Pmax I (init s) μfR μκ μW := by
  simp only [datasetTrainingLoss]

lemma datasetTrainingLoss_one {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin 1 → Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin 1 → Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (Γmin : Fin K → ℝ)
    (Pmax : ℝ) (I : ℕ) (init : Fin 1 → PGAIterate Nd Ne K M)
    (μfR μκ μW : ℕ → ℝ) :
    datasetTrainingLoss ξ ω gu Gr H F fm Γmin Pmax I init μfR μκ μW =
      unfoldedTrainingLoss ξ ω (gu 0) (Gr 0) (H 0) F fm
        (fun _ _ ↦ 1) (fun _ ↦ 1) Γmin Pmax I (init 0) μfR μκ μW := by
  simp [datasetTrainingLoss_def]

/-! ### Section III-C: Computational Complexity (`Table I`) -/

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\mathbf{f}^{\mathsf R}} \gamma^{\mathsf u,\mathsf{tot}}$ (`eq29`, `Table I`). -/
@[expose]
def opsEq29 (K Nd N : ℕ) : ℕ :=
  3 * Nd ^ 2 * N + K * Nd * N + K ^ 2 * Nd * N + K ^ 2 * N + 3 * K * N ^ 2 + K * N

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\mathbf{f}^{\mathsf R}} \gamma^{\mathsf r,\mathsf{tot}}$ (`eq30`, `Table I`). -/
@[expose]
def opsEq30 (K Nd N : ℕ) : ℕ :=
  Nd * (Nd + K) ^ 2 + 3 * N ^ 2

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\boldsymbol{\kappa}} \gamma^{\mathsf u,\mathsf{tot}}$ (`eq32`, `Table I`). -/
@[expose]
def opsEq32 (K Nd N : ℕ) : ℕ :=
  opsEq29 K Nd N

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\boldsymbol{\kappa}} \gamma^{\mathsf r,\mathsf{tot}}$ (`eq33`, `Table I`). -/
@[expose]
def opsEq33 (K Nd N : ℕ) : ℕ :=
  opsEq30 K Nd N

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\mathbf{w}_{m,k}^{\mathsf u}} \gamma^{\mathsf u,\mathsf{tot}}$ (`eq23`, `Table I`). -/
@[expose]
def opsEq23 (K Nd N : ℕ) : ℕ :=
  K * Nd ^ 2 + K ^ 2 * Nd + K * N

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\mathbf{w}_{m,j}^{\mathsf r}} \gamma^{\mathsf u,\mathsf{tot}}$ (`eq24`, `Table I`). -/
@[expose]
def opsEq24 (K Nd : ℕ) : ℕ :=
  K * Nd * (Nd + 1)

/-- Arithmetic operation count per subcarrier for computing
$\nabla_{\mathbf{W}_m} \gamma^{\mathsf r,\mathsf{tot}}$ (`eq25`, `Table I`). -/
@[expose]
def opsEq25 (K Nd N : ℕ) : ℕ :=
  N * Nd * K + 2 * N * Nd ^ 2 + N ^ 2 + N

/-- Sum across all $M$ subcarriers of the seven gradient-task operation counts listed in
`Table I`. -/
@[expose]
def tableISumOfTasks (M K Nd N : ℕ) : ℕ :=
  M * (opsEq29 K Nd N + opsEq30 K Nd N + opsEq32 K Nd N + opsEq33 K Nd N +
    opsEq23 K Nd N + opsEq24 K Nd + opsEq25 K Nd N)

/-- Overall per-iteration operation count reported in the bottom row of `Table I`. -/
@[expose]
def tableIOverallReported (M K Nd N : ℕ) : ℕ :=
  M * (6 * K * Nd ^ 2 + 8 * N * Nd ^ 2 + 3 * K * N * Nd + 7 * N ^ 2 + K ^ 2 + K * Nd +
    2 * Nd ^ 3 + 2 * K * N + 2 * K ^ 2 * Nd + 6 * K * N ^ 2 + 2 * K ^ 2 * N +
    2 * K ^ 2 * N * Nd + N)

/-- Exact algebraic reconciliation between the sum of the seven rows in `Table I` and the
reported `Overall` formula (`Section III-C`, `Table I`). -/
theorem tableISumOfTasks_eq_overall_add_diff (M K Nd N : ℕ) :
    (tableISumOfTasks M K Nd N : ℤ) - (tableIOverallReported M K Nd N : ℤ) =
      (M : ℤ) * ((K : ℤ) * (N : ℤ) + (K : ℤ) ^ 2 * (Nd : ℤ) - (K : ℤ) ^ 2) := by
  simp only [tableISumOfTasks, tableIOverallReported, opsEq29, opsEq30, opsEq32, opsEq33,
    opsEq23, opsEq24, opsEq25]
  push_cast
  ring

/-- Concrete witness showing that at $(M, K, N^{\mathsf d}, N) = (1, 2, 1, 2)$, the sum of the
seven task rows in `Table I` is $178$ whereas the reported `Overall` row evaluates to $174$. -/
theorem tableI_sum_vs_overall_witness :
    tableISumOfTasks 1 2 1 2 = 178 ∧
    tableIOverallReported 1 2 1 2 = 174 ∧
    tableISumOfTasks 1 2 1 2 ≠ tableIOverallReported 1 2 1 2 := by
  decide

/-- Asymptotic upper bound $\mathcal{O}\big(M I (K^2 N N^{\mathsf d} + K N^2)\big)$ on the
$I$-layer operation count of deep-unfolded PGA in the regime $1 \le N^{\mathsf d} \le N$ and
$(N^{\mathsf d})^2 \le K N$ (equivalently $N^{\mathsf d} \le K N^{\mathsf e}$ when
$N = N^{\mathsf d} N^{\mathsf e}$, covering e.g. the Section IV simulation setting
$N^{\mathsf d} = 5, N^{\mathsf e} = 10, N = 50, K = 3$) (`Section III-C`). -/
theorem unfoldedPGA_ops_le_const {M I K Nd N : ℕ}
    (hNd1 : 1 ≤ Nd) (hNdN : Nd ≤ N) (hNd2 : Nd ^ 2 ≤ K * N) :
    I * tableISumOfTasks M K Nd N ≤ 44 * (M * I * (K ^ 2 * N * Nd + K * N ^ 2)) := by
  have hN1 : 1 ≤ N := le_trans hNd1 hNdN
  have hKN1 : 1 ≤ K * N := le_trans (one_le_pow₀ hNd1) hNd2
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero (fun hK0 ↦ by simp [hK0] at hKN1)
  have h2 : N * Nd ^ 2 ≤ K * N ^ 2 := by
    calc
      N * Nd ^ 2 ≤ N * (K * N) := Nat.mul_le_mul_left N hNd2
      _ = K * N ^ 2 := by ring
  have h3 : Nd ^ 3 ≤ K * N ^ 2 := by
    calc
      Nd ^ 3 = Nd * Nd ^ 2 := by ring
      _ ≤ N * Nd ^ 2 := Nat.mul_le_mul_right (Nd ^ 2) hNdN
      _ ≤ K * N ^ 2 := h2
  have h4 : K * Nd ^ 2 ≤ K ^ 2 * N * Nd + K * N ^ 2 := by
    calc
      K * Nd ^ 2 ≤ K * (K * N) := Nat.mul_le_mul_left K hNd2
      _ = K ^ 2 * N := by ring
      _ ≤ K ^ 2 * (N * Nd) := Nat.mul_le_mul_left (K ^ 2) (Nat.le_mul_of_pos_right N hNd1)
      _ = K ^ 2 * N * Nd := by ring
      _ ≤ K ^ 2 * N * Nd + K * N ^ 2 := Nat.le_add_right _ _
  have h5 : K * N * Nd ≤ K * N ^ 2 := by
    calc
      K * N * Nd = K * (N * Nd) := by ring
      _ ≤ K * (N * N) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left N hNdN)
      _ = K * N ^ 2 := by ring
  have h6 : N ^ 2 ≤ K * N ^ 2 := Nat.le_mul_of_pos_left (N ^ 2) hK1
  have h7 : K * Nd ≤ K ^ 2 * N * Nd := by
    calc
      K * Nd = 1 * (K * Nd) := (one_mul _).symm
      _ ≤ (K * N) * (K * Nd) :=
        Nat.mul_le_mul_right (K * Nd) (Nat.mul_le_mul hK1 hN1)
      _ = K ^ 2 * N * Nd := by ring
  have h8 : K * N ≤ K * N ^ 2 := by
    calc
      K * N = K * (N * 1) := by ring
      _ ≤ K * (N * N) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left N hN1)
      _ = K * N ^ 2 := by ring
  have h9 : K ^ 2 * Nd ≤ K ^ 2 * N * Nd := by
    calc
      K ^ 2 * Nd = K ^ 2 * 1 * Nd := by ring
      _ ≤ K ^ 2 * N * Nd :=
        Nat.mul_le_mul_right Nd (Nat.mul_le_mul_left (K ^ 2) hN1)
  have h10 : K ^ 2 * N ≤ K ^ 2 * N * Nd :=
    Nat.le_mul_of_pos_right (K ^ 2 * N) hNd1
  have h11 : N ≤ K * N ^ 2 := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) N) h6
  have hper :
      opsEq29 K Nd N + opsEq30 K Nd N + opsEq32 K Nd N + opsEq33 K Nd N +
        opsEq23 K Nd N + opsEq24 K Nd + opsEq25 K Nd N ≤
        44 * (K ^ 2 * N * Nd + K * N ^ 2) := by
    simp only [opsEq29, opsEq30, opsEq32, opsEq33, opsEq23, opsEq24, opsEq25]
    zify at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
    ring_nf at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
    have hp1 : (0 : ℤ) ≤ (N : ℤ) * (Nd : ℤ) * (K : ℤ) ^ 2 := by positivity
    have hp2 : (0 : ℤ) ≤ (N : ℤ) ^ 2 * (K : ℤ) := by positivity
    linarith
  calc
    I * tableISumOfTasks M K Nd N
        = M * I * (opsEq29 K Nd N + opsEq30 K Nd N + opsEq32 K Nd N + opsEq33 K Nd N +
            opsEq23 K Nd N + opsEq24 K Nd + opsEq25 K Nd N) := by
          simp only [tableISumOfTasks]
          ring
    _ ≤ M * I * (44 * (K ^ 2 * N * Nd + K * N ^ 2)) :=
          Nat.mul_le_mul_left (M * I) hper
    _ = 44 * (M * I * (K ^ 2 * N * Nd + K * N ^ 2)) := by ring

example (I : ℕ) :
    I * tableISumOfTasks 11 3 5 50 ≤ 44 * (11 * I * (3 ^ 2 * 50 * 5 + 3 * 50 ^ 2)) :=
  unfoldedPGA_ops_le_const (by decide) (by decide) (by decide)

/-- Deep-unfolded PGA complexity is bounded by line-search PGA complexity
$\mathcal{O}\big(M I L (K^2 N N^{\mathsf d} + K N^2)\big)$ whenever $L \ge 1$ (`Section III-C`). -/
theorem unfoldedPGA_le_lineSearch (M I L K Nd N : ℕ) (hL : 1 ≤ L) :
    M * I * (K ^ 2 * N * Nd + K * N ^ 2) ≤
      M * I * L * (K ^ 2 * N * Nd + K * N ^ 2) := by
  have hmul : M * I ≤ M * I * L := Nat.le_mul_of_pos_right (M * I) hL
  exact Nat.mul_le_mul_right _ hmul

/-- Deep-unfolded PGA leading complexity term is bounded by the SCA benchmark complexity
$I (M N^{\mathsf d} K + M (N^{\mathsf d})^2 + 2 N)^3$ whenever $M \ge 1$ and
$N^{\mathsf d} \ge 1$ (`Section III-C`). -/
theorem unfoldedPGA_le_sca (M I K Nd N : ℕ) (hM : 1 ≤ M) (hNd : 1 ≤ Nd) :
    M * I * (K ^ 2 * N * Nd + K * N ^ 2) ≤
      I * (M * Nd * K + M * Nd ^ 2 + 2 * N) ^ 3 := by
  have h1 : M * (K ^ 2 * N * Nd) ≤ 6 * M ^ 2 * Nd ^ 2 * K ^ 2 * N := by
    calc
      M * (K ^ 2 * N * Nd) = 1 * (M * Nd * K ^ 2 * N) := by ring
      _ ≤ (6 * M * Nd) * (M * Nd * K ^ 2 * N) := by
        refine Nat.mul_le_mul_right _ ?_
        nlinarith
      _ = 6 * M ^ 2 * Nd ^ 2 * K ^ 2 * N := by ring
  have h2 : M * (K * N ^ 2) ≤ 12 * M * Nd * K * N ^ 2 := by
    calc
      M * (K * N ^ 2) = 1 * (M * K * N ^ 2) := by ring
      _ ≤ (12 * Nd) * (M * K * N ^ 2) := by
        refine Nat.mul_le_mul_right _ (by linarith)
      _ = 12 * M * Nd * K * N ^ 2 := by ring
  have hexp :
      (M * Nd * K + M * Nd ^ 2 + 2 * N) ^ 3 =
        6 * M ^ 2 * Nd ^ 2 * K ^ 2 * N + 12 * M * Nd * K * N ^ 2 +
          (M ^ 3 * Nd ^ 3 * K ^ 3 + 3 * M ^ 3 * Nd ^ 4 * K ^ 2 + 3 * M ^ 3 * Nd ^ 5 * K +
           M ^ 3 * Nd ^ 6 + 12 * M ^ 2 * Nd ^ 3 * K * N + 6 * M ^ 2 * Nd ^ 4 * N +
           12 * M * Nd ^ 2 * N ^ 2 + 8 * N ^ 3) := by ring
  have hinner : M * (K ^ 2 * N * Nd + K * N ^ 2) ≤ (M * Nd * K + M * Nd ^ 2 + 2 * N) ^ 3 := by
    rw [hexp, mul_add]
    exact le_trans (Nat.add_le_add h1 h2) (Nat.le_add_right _ _)
  calc
    M * I * (K ^ 2 * N * Nd + K * N ^ 2)
        = I * (M * (K ^ 2 * N * Nd + K * N ^ 2)) := by ring
    _ ≤ I * (M * Nd * K + M * Nd ^ 2 + 2 * N) ^ 3 := Nat.mul_le_mul_left I hinner

/-! ### Section IV: Joint Intended-Domain Non-Vacuity Instantiation -/

private lemma userSINR_le_smul_of_one_le {Nd K : ℕ}
    (v : Fin Nd → ℂ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq s : ℝ} (hσ : 0 < σSq) (hs : 1 ≤ s) (k : Fin K) :
    userSINR v Wu Wr σSq k ≤ userSINR v ((s : ℂ) • Wu) ((s : ℂ) • Wr) σSq k := by
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hnum :
      Complex.normSq (∑ n : Fin Nd, v n * ((s : ℂ) • Wu) n k) =
        s ^ 2 * Complex.normSq (∑ n : Fin Nd, v n * Wu n k) := by
    have hsum :
        (∑ n : Fin Nd, v n * ((s : ℂ) • Wu) n k) = (s : ℂ) * ∑ n : Fin Nd, v n * Wu n k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsum, Complex.normSq_mul, Complex.normSq_ofReal, sq]
  let interf : ℝ :=
    (∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * Wu n i)) +
      (∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * Wr n j))
  have hden0 : userSINRDenom v Wu Wr σSq k = interf + σSq := by
    simp only [userSINRDenom_def, interf]
  have hden1 : userSINRDenom v ((s : ℂ) • Wu) ((s : ℂ) • Wr) σSq k = s ^ 2 * interf + σSq := by
    dsimp only [interf]
    simp only [userSINRDenom_def, Matrix.smul_apply, smul_eq_mul]
    have hu :
        (∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * ((s : ℂ) * Wu n i))) =
          s ^ 2 * ∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * Wu n i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum : (∑ n : Fin Nd, v n * ((s : ℂ) * Wu n i)) =
          (s : ℂ) * ∑ n : Fin Nd, v n * Wu n i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hsum, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have hr :
        (∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * ((s : ℂ) * Wr n j))) =
          s ^ 2 * ∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * Wr n j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum : (∑ n : Fin Nd, v n * ((s : ℂ) * Wr n j)) =
          (s : ℂ) * ∑ n : Fin Nd, v n * Wr n j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hsum, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    rw [hu, hr]
    ring
  rw [userSINR_def, userSINR_def, hnum, hden0, hden1]
  have hd0 : 0 < interf + σSq := by
    have : 0 ≤ interf := add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    linarith
  have hd1 : 0 < s ^ 2 * interf + σSq := by
    have : 0 ≤ s ^ 2 * interf := mul_nonneg (sq_nonneg s)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))
    linarith
  rw [div_le_div_iff₀ hd0 hd1]
  have hprod : 0 ≤ Complex.normSq (∑ n : Fin Nd, v n * Wu n k) * σSq :=
    mul_nonneg (Complex.normSq_nonneg _) hσ.le
  nlinarith

private lemma normSq_lorentzResponse_unit (fm : ℝ) :
    Complex.normSq (lorentzResponse 1 fm 10 1) =
      fm ^ 4 / ((100 - fm ^ 2) ^ 2 + fm ^ 2) := by
  rw [lorentzResponse_def, Complex.normSq_div]
  have hnum : Complex.normSq ((1 : ℂ) * (fm : ℂ) ^ 2) = fm ^ 4 := by
    rw [one_mul, sq, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have hden :
      Complex.normSq (((10 : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (1 : ℂ) * (fm : ℂ)) =
        (100 - fm ^ 2) ^ 2 + fm ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hnum, hden]

/-- Joint intended-domain non-vacuity instantiation on a non-degenerate multi-subcarrier,
multi-microstrip, multi-element, multi-user ISAC system ($N^{\mathsf d} = 2$, $N^{\mathsf e} = 2$,
$K = 2$, $M = 2$):
1. All physical parameters ($f_m$, $F_{i,l}$, $f_{i,l}^{\mathsf R}$, $\kappa_{i,l}$,
   $\sigma_{m,k}^2$, $\tilde{\sigma}_m^2$, $P^{\mathsf{max}}$, $\Gamma_k^{\mathsf{min}}$) are
   strictly positive.
2. Constrained feasibility `IsFeasible15` (`eq15b`–`eq15d`) and barrier strict interior
   `IsBarrierDomain` (`eq16`) hold simultaneously.
3. Every user SINR $\gamma_{m,k}^{\mathsf u}$ and every radar SNR $\gamma_m^{\mathsf r}$ is
   strictly positive.
4. A 1-layer `unfoldedPGA` forward pass preserves `IsFeasible15` and `IsBarrierDomain` while
   achieving exact transmit power $P^{\mathsf{max}}$. -/
theorem joint_model_nonvacuous :
    let Nd := 2
    let Ne := 2
    let K := 2
    let M := 2
    let fm : Fin M → ℝ := subcarrierFreq 10 1 2
    let F : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let fR : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 10
    let κ : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
      dmaPropMatrix (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    let Gr : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
      fun _ ↦ radarChannelMatrix 1 (fun _ ↦ 1)
    let gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ :=
      fun _ k p ↦ if p = (k, 0) then 1 else 0
    let W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
      fun _ n c ↦ match c with
        | Sum.inl j => if n = 0 ∧ j = 0 then 1 else 0
        | Sum.inr k => if n = k then 1 else 0
    let σuSq : Fin M → Fin K → ℝ := fun _ _ ↦ 1
    let σrSq : Fin M → ℝ := fun _ ↦ 1
    let Pmax : ℝ := 1000
    let Γmin : Fin K → ℝ := fun _ ↦ 1
    let init : PGAIterate Nd Ne K M := { fR := fR, κ := κ, W := W }
    let out := unfoldedPGA (1 / 2) 1 gu Gr H F fm σuSq σrSq Γmin Pmax
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 1 init
    (∀ m, 0 < fm m) ∧
    (∀ i l, 0 < F i l ∧ 0 < fR i l ∧ 0 < κ i l) ∧
    (∀ m k, 0 < σuSq m k) ∧
    (∀ m, 0 < σrSq m) ∧
    0 < Pmax ∧
    (∀ k, 0 < Γmin k) ∧
    IsFeasible15 gu H F fm fR κ W σuSq Pmax Γmin ∧
    IsBarrierDomain (systemUserSINR gu H F fm fR κ W σuSq) Γmin ∧
    (∀ m k, 0 < systemUserSINR gu H F fm fR κ W σuSq m k) ∧
    (∀ m, 0 < systemRadarSNR σrSq Gr H F fm fR κ W m) ∧
    IsFeasible15 gu H F fm out.fR out.κ out.W σuSq Pmax Γmin ∧
    IsBarrierDomain (systemUserSINR gu H F fm out.fR out.κ out.W σuSq) Γmin ∧
    systemPower H (fun m ↦ dmaWeightMatrix F (fm m) out.fR out.κ) out.W = Pmax := by
  intro Nd Ne K M fm F fR κ H Gr gu W σuSq σrSq Pmax Γmin init out
  dsimp only [Nd, Ne, K, M] at *
  have hfm0 : fm 0 = 39 / 4 := by
    simp only [fm, subcarrierFreq_apply, Fin.val_zero]
    norm_num
  have hfm1 : fm 1 = 41 / 4 := by
    simp only [fm, subcarrierFreq_apply, Fin.val_one]
    norm_num
  have hfm_pos : ∀ m : Fin 2, 0 < fm m := by
    intro m
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hq0_sq : Complex.normSq (lorentzResponse 1 (fm 0) 10 1) = 2313441 / 30577 := by
    rw [normSq_lorentzResponse_unit, hfm0]
    norm_num
  have hq1_sq : Complex.normSq (lorentzResponse 1 (fm 1) 10 1) = 2825761 / 33457 := by
    rw [normSq_lorentzResponse_unit, hfm1]
    norm_num
  have hq_sq_bounds : ∀ m : Fin 2,
      75 < Complex.normSq (lorentzResponse 1 (fm m) 10 1) ∧
      Complex.normSq (lorentzResponse 1 (fm m) 10 1) < 85 := by
    intro m
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith
  have hH_id : ∀ m : Fin 2, H m = 1 := by
    intro m
    ext p q
    simp only [H, dmaPropMatrix_apply, microstripCoeff_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hv0 : ∀ m : Fin 2,
      effUserChannel (gu m 0) (H m) (dmaWeightMatrix F (fm m) fR κ) =
        fun n ↦ if n = 0 then lorentzResponse 1 (fm m) 10 1 else 0 := by
    intro m
    ext n
    rw [effUserChannel_apply, hH_id m, Matrix.one_mul]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases n <;> simp [gu, dmaWeightMatrix_apply, F, fR, κ]
  have hv1 : ∀ m : Fin 2,
      effUserChannel (gu m 1) (H m) (dmaWeightMatrix F (fm m) fR κ) =
        fun n ↦ if n = 1 then lorentzResponse 1 (fm m) 10 1 else 0 := by
    intro m
    ext n
    rw [effUserChannel_apply, hH_id m, Matrix.one_mul]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases n <;> simp [gu, dmaWeightMatrix_apply, F, fR, κ]
  have hsinr0 : ∀ m : Fin 2,
      systemUserSINR gu H F fm fR κ W σuSq m 0 =
        Complex.normSq (lorentzResponse 1 (fm m) 10 1) /
          (Complex.normSq (lorentzResponse 1 (fm m) 10 1) + 1) := by
    intro m
    rw [systemUserSINR_def, userSINR_def, userSINRDenom_def, hv0 m]
    dsimp only
    have hnum :
        (∑ n : Fin 2, (if n = 0 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wuBlock (W m) n 0) = lorentzResponse 1 (fm m) 10 1 := by
      rw [Fin.sum_univ_two, wuBlock_apply, wuBlock_apply]; simp [W]
    have hint1 :
        (∑ n : Fin 2, (if n = 0 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wuBlock (W m) n 1) = 0 := by
      rw [Fin.sum_univ_two, wuBlock_apply, wuBlock_apply]; simp [W]
    have hrad0 :
        (∑ n : Fin 2, (if n = 0 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wrBlock (W m) n 0) = lorentzResponse 1 (fm m) 10 1 := by
      rw [Fin.sum_univ_two, wrBlock_apply, wrBlock_apply]; simp [W]
    have hrad1 :
        (∑ n : Fin 2, (if n = 0 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wrBlock (W m) n 1) = 0 := by
      rw [Fin.sum_univ_two, wrBlock_apply, wrBlock_apply]; simp [W]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hnum, hint1, Fin.sum_univ_two, hrad0, hrad1]
    simp [σuSq]
  have hsinr1 : ∀ m : Fin 2,
      systemUserSINR gu H F fm fR κ W σuSq m 1 =
        Complex.normSq (lorentzResponse 1 (fm m) 10 1) := by
    intro m
    rw [systemUserSINR_def, userSINR_def, userSINRDenom_def, hv1 m]
    dsimp only
    have hnum :
        (∑ n : Fin 2, (if n = 1 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wuBlock (W m) n 1) = lorentzResponse 1 (fm m) 10 1 := by
      rw [Fin.sum_univ_two, wuBlock_apply, wuBlock_apply]; simp [W]
    have hint0 :
        (∑ n : Fin 2, (if n = 1 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wuBlock (W m) n 0) = 0 := by
      rw [Fin.sum_univ_two, wuBlock_apply, wuBlock_apply]; simp [W]
    have hrad0 :
        (∑ n : Fin 2, (if n = 1 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wrBlock (W m) n 0) = 0 := by
      rw [Fin.sum_univ_two, wrBlock_apply, wrBlock_apply]; simp [W]
    have hrad1 :
        (∑ n : Fin 2, (if n = 1 then lorentzResponse 1 (fm m) 10 1 else 0) *
          wrBlock (W m) n 1) = 0 := by
      rw [Fin.sum_univ_two, wrBlock_apply, wrBlock_apply]; simp [W]
    have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [herase, Finset.sum_singleton, hnum, hint0, Fin.sum_univ_two, hrad0, hrad1]
    simp [σuSq]
  have hsinr_pos : ∀ m k, 0 < systemUserSINR gu H F fm fR κ W σuSq m k := by
    intro m k
    have hq := (hq_sq_bounds m).1
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hsinr0 m]; positivity
    · rw [hsinr1 m]; linarith
  have hbar : IsBarrierDomain (systemUserSINR gu H F fm fR κ W σuSq) Γmin := by
    intro k
    rw [Fin.sum_univ_two]
    have hq0 := (hq_sq_bounds 0).1
    have hq1 := (hq_sq_bounds 1).1
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hsinr0 0, hsinr0 1]
      have h0 : (1 / 2 : ℝ) < Complex.normSq (lorentzResponse 1 (fm 0) 10 1) /
          (Complex.normSq (lorentzResponse 1 (fm 0) 10 1) + 1) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have h1 : (1 / 2 : ℝ) < Complex.normSq (lorentzResponse 1 (fm 1) 10 1) /
          (Complex.normSq (lorentzResponse 1 (fm 1) 10 1) + 1) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      dsimp only [Γmin]; linarith
    · rw [hsinr1 0, hsinr1 1]
      dsimp only [Γmin]; linarith
  have hQW_entry : ∀ (m : Fin 2) (p : Fin 2 × Fin 2) (c : Fin 2 ⊕ Fin 2),
      (dmaWeightMatrix F (fm m) fR κ * W m) p c = match c with
        | Sum.inl j => if p.1 = 0 ∧ j = 0 then lorentzResponse 1 (fm m) 10 1 else 0
        | Sum.inr k => if p.1 = k then lorentzResponse 1 (fm m) 10 1 else 0 := by
    intro m p c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    cases c with
    | inl j =>
      fin_cases p <;> fin_cases j <;> simp [dmaWeightMatrix_apply, F, fR, κ, W]
    | inr k =>
      fin_cases p <;> fin_cases k <;> simp [dmaWeightMatrix_apply, F, fR, κ, W]
  have hpow_m : ∀ m : Fin 2,
      frobNormSq (H m * dmaWeightMatrix F (fm m) fR κ * W m) =
        6 * Complex.normSq (lorentzResponse 1 (fm m) 10 1) := by
    intro m
    rw [hH_id m, Matrix.one_mul, frobNormSq_def]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fintype.sum_sum_type, hQW_entry]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    rw [Fin.sum_univ_two]
    simp
    ring
  have hpow_pos : 0 < systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W := by
    rw [systemPower_def, Fin.sum_univ_two, hpow_m 0, hpow_m 1]
    have := (hq_sq_bounds 0).1
    have := (hq_sq_bounds 1).1
    linarith
  have hpow_le : systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W ≤ Pmax := by
    rw [systemPower_def, Fin.sum_univ_two, hpow_m 0, hpow_m 1]
    have := (hq_sq_bounds 0).2
    have := (hq_sq_bounds 1).2
    dsimp only [Pmax]
    linarith
  have hfeas : IsFeasible15 gu H F fm fR κ W σuSq Pmax Γmin := by
    refine ⟨hpow_le, ?_, ?_⟩
    · intro m i l
      exact lorentzResponse_mem_lorentzFeasibleSet (F i l) (fm m) (by norm_num) (by norm_num)
    · intro k
      exact le_of_lt (hbar k)
  have hradar_pos : ∀ m : Fin 2, 0 < systemRadarSNR σrSq Gr H F fm fR κ W m := by
    intro m
    rw [systemRadarSNR_def, radarSNR_def, trace_radarCov_eq_frobNormSq, Complex.ofReal_re]
    have hcoeff : 0 < 1 / (((2 * 2 : ℕ) : ℝ) * σrSq m) := by
      dsimp only [σrSq]; norm_num
    refine mul_pos hcoeff ?_
    rw [frobNormSq_def]
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) ?_
    refine ⟨(0, 0), Finset.mem_univ _, Finset.sum_pos'
      (fun _ _ ↦ Complex.normSq_nonneg _) ⟨Sum.inl 0, Finset.mem_univ _, ?_⟩⟩
    have hentry :
        (Gr m * H m * dmaWeightMatrix F (fm m) fR κ * W m) (0, 0) (Sum.inl 0) =
          2 * lorentzResponse 1 (fm m) 10 1 := by
      rw [hH_id m, Matrix.mul_one, Matrix.mul_assoc (Gr m)]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hQW_entry, Gr, radarChannelMatrix_apply]
      norm_num
      ring
    rw [hentry, Complex.normSq_mul]
    have hq := (hq_sq_bounds m).1
    have h4 : (0 : ℝ) < Complex.normSq (2 : ℂ) := by
      rw [Complex.normSq_ofNat]; norm_num
    exact mul_pos h4 (by linarith)
  have hout_eq :
      out =
        { fR := fR
          κ := κ
          W := projectBeamformer H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W Pmax } := by
    dsimp only [out, init]
    rw [unfoldedPGA_succ, unfoldedPGA_zero, pgaLayerStep_def]
    dsimp only
    rw [pgaUpdateFR_zero_step, pgaUpdateKappa_zero_step, pgaGradientStepW_zero_step]
  have hs_ge_one :
      1 ≤ Real.sqrt (Pmax / systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hpow_pos).mpr hpow_le)
  have hbar_out :
      IsBarrierDomain (systemUserSINR gu H F fm out.fR out.κ out.W σuSq) Γmin := by
    rw [hout_eq]
    intro k
    refine lt_of_lt_of_le (hbar k) (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [systemUserSINR_def, systemUserSINR_def]
    have hwu :
        wuBlock (projectBeamformer H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W Pmax m) =
          ((Real.sqrt
            (Pmax / systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W) : ℂ) •
            wuBlock (W m)) := by
      ext n k
      simp
    have hwr :
        wrBlock (projectBeamformer H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W Pmax m) =
          ((Real.sqrt
            (Pmax / systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W) : ℂ) •
            wrBlock (W m)) := by
      ext n j
      simp
    rw [hwu, hwr]
    exact userSINR_le_smul_of_one_le _ _ _ (by norm_num) hs_ge_one k
  have hfeas_out : IsFeasible15 gu H F fm out.fR out.κ out.W σuSq Pmax Γmin := by
    refine ⟨unfoldedPGA_power_feasible (1 / 2) 1 gu Gr H F fm σuSq σrSq Γmin
      (by dsimp only [Pmax]; norm_num) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (by norm_num) init, ?_, ?_⟩
    · rw [hout_eq]
      intro m i l
      exact lorentzResponse_mem_lorentzFeasibleSet (F i l) (fm m) (by norm_num) (by norm_num)
    · intro k
      exact le_of_lt (hbar_out k)
  have hpow_out :
      systemPower H (fun m ↦ dmaWeightMatrix F (fm m) out.fR out.κ) out.W = Pmax := by
    rw [hout_eq]
    exact systemPower_projectBeamformer_eq H _ W (by dsimp only [Pmax]; norm_num) hpow_pos
  exact ⟨hfm_pos, fun _ _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, by dsimp only [Pmax]; norm_num,
    fun _ ↦ by norm_num, hfeas, hbar, hsinr_pos, hradar_pos, hfeas_out, hbar_out, hpow_out⟩

end Papers.arxiv_2607_03389
