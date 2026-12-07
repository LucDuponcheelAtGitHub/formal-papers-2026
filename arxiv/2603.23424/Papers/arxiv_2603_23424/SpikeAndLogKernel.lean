module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.WeightedGram
public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Spike Vector, Logarithmic Singularity, and Toeplitz Kernel Removal

This module constructs the intrinsic and weighted rank-one spike vector, the logarithmic divergence
factor `L(ζ)`, the Hilbert--Schmidt kernel operator builder on `L2Nat`, and the Toeplitz damping
removal lemma from Section `\ref{subsec:rankone-spike}` and Appendix `\ref{app:rankone-form}` of
Oleg Alekseev, *Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* `kernelOp`: reusable Hilbert--Schmidt integral/matrix operator realization via
  `HilbertBasis.columnOperator`, with exact matrix-entry recovery, self-adjointness from kernel
  symmetry, and dominated-convergence convergence in Hilbert--Schmidt norm.
* `spikeAmp` and `weightedSpikeVecCoeff` (`d^{(q)}_j` and `\widetilde d^{(q)}_j`,
  `\eqref{eq:app-d-def}`), closed-form decay `\widetilde d^{(q)}_j = c_s p_j^{-1-\beta}`,
  `weightedSpikeVec` (`\widetilde{\bm d}^{(q)} \in \ell^2(\mathbb N_0)`), `spikeNormSq`
  (`\Gamma^{(q)}`), and `unitSpikeVec` (`\widehat{\bm d}^{(q)}`).
* `logSpike` (`L(\zeta) = \log((1 - \zeta^2/\zeta_c^2)^{-1})`), `logGapRem`, and exact Mercator
  series relation.
* `toeplitzKernelOp` (`K_\eta`), identification `K_1 = \widetilde{\bm d}^{(q)} \otimes
  \widetilde{\bm d}^{(q)*}`, and Lemma `\ref{lem:toeplitz-removal}`:
  `\|K_\eta - K_1\|_{\mathrm{HS}} \to 0` and `L(\zeta) \|K_\eta - K_1\| \to 0` as
  `\zeta \uparrow \zeta_c`.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Hilbert--Schmidt matrix-kernel operators on `L2Nat` -/

lemma l2Basis_inner_eq (v : L2Nat) (j : ℕ) :
    ⟪l2Basis j, v⟫_ℂ = v j := by
  rw [← l2Basis.repr_apply_apply v j, l2Basis_repr_apply]

lemma l2Basis_eq_of_inner {T₁ T₂ : L2Nat →L[ℂ] L2Nat}
    (h : ∀ j₁ j₂ : ℕ, ⟪l2Basis j₁, T₁ (l2Basis j₂)⟫_ℂ = ⟪l2Basis j₁, T₂ (l2Basis j₂)⟫_ℂ) :
    T₁ = T₂ :=
  HilbertBasis.ext_inner_apply l2Basis l2Basis h

lemma memℓp_kernelCol (K : ℕ → ℕ → ℝ) (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (j₂ : ℕ) : Memℓp (fun j₁ : ℕ ↦ (K j₁ j₂ : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hcol j₂

/-- Column `j₂` of a real kernel `K : ℕ → ℕ → ℝ` whose entries are square-summable in `j₁`. -/
def kernelCol (K : ℕ → ℕ → ℝ) (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (j₂ : ℕ) : L2Nat :=
  ⟨fun j₁ : ℕ ↦ (K j₁ j₂ : ℂ), memℓp_kernelCol K hcol j₂⟩

@[simp]
theorem kernelCol_apply (K : ℕ → ℕ → ℝ) (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (j₁ j₂ : ℕ) : kernelCol K hcol j₂ j₁ = (K j₁ j₂ : ℂ) :=
  rfl

theorem norm_sq_kernelCol (K : ℕ → ℕ → ℝ) (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (j₂ : ℕ) : ‖kernelCol K hcol j₂‖ ^ 2 = ∑' j₁ : ℕ, K j₁ j₂ ^ 2 := by
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) (kernelCol K hcol j₂)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have hr : ‖kernelCol K hcol j₂‖ ^ 2 = ∑' j₁ : ℕ, ‖kernelCol K hcol j₂ j₁‖ ^ 2 := by
    simpa [← sq, Real.rpow_two] using hsum.tsum_eq.symm
  rw [hr]
  refine tsum_congr fun j₁ ↦ ?_
  simp [kernelCol_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma memℓp_kernelCols (K : ℕ → ℕ → ℝ) (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) :
    Memℓp (kernelCol K hcol) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact hrow.congr fun j₂ ↦ (norm_sq_kernelCol K hcol j₂).symm

/-- Bounded Hilbert--Schmidt operator on `L2Nat` defined by a real matrix kernel `K j₁ j₂`. -/
def kernelOp (K : ℕ → ℕ → ℝ) (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) : L2Nat →L[ℂ] L2Nat :=
  l2Basis.columnOperator ⟨kernelCol K hcol, memℓp_kernelCols K hcol hrow⟩

theorem kernelOp_matrixEntry (K : ℕ → ℕ → ℝ)
    (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) (j₁ j₂ : ℕ) :
    ⟪l2Basis j₁, kernelOp K hcol hrow (l2Basis j₂)⟫_ℂ = ((K j₁ j₂ : ℝ) : ℂ) := by
  rw [kernelOp, l2Basis.columnOperator_apply_self, l2Basis_inner_eq, kernelCol_apply]

theorem isHilbertSchmidt_kernelOp (K : ℕ → ℕ → ℝ)
    (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) :
    (kernelOp K hcol hrow).IsHilbertSchmidt := by
  rw [kernelOp, ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2Basis,
    l2Basis.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

theorem isCompactOperator_kernelOp (K : ℕ → ℕ → ℝ)
    (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) :
    IsCompactOperator (kernelOp K hcol hrow) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_kernelOp K hcol hrow)

theorem hilbertSchmidtNorm_sq_kernelOp (K : ℕ → ℕ → ℝ)
    (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) :
    (kernelOp K hcol hrow).hilbertSchmidtNorm ^ 2 = ∑' j₂ : ℕ, ∑' j₁ : ℕ, K j₁ j₂ ^ 2 := by
  have hHS := isHilbertSchmidt_kernelOp K hcol hrow
  rw [← hHS.tsum_norm_sq_apply l2Basis]
  refine tsum_congr fun j₂ ↦ ?_
  rw [kernelOp, l2Basis.columnOperator_apply_self, norm_sq_kernelCol]

theorem norm_kernelOp_le_hilbertSchmidtNorm (K : ℕ → ℕ → ℝ)
    (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2) :
    ‖kernelOp K hcol hrow‖ ≤ (kernelOp K hcol hrow).hilbertSchmidtNorm := by
  have hne : (kernelOp K hcol hrow).hilbertSchmidtEnergy l2Basis ≠ ∞ := by
    rw [kernelOp, l2Basis.hilbertSchmidtEnergy_columnOperator]
    exact ENNReal.pow_ne_top eNorm_ne_top
  exact (kernelOp K hcol hrow).norm_le_hilbertSchmidtNorm l2Basis hne

theorem isSelfAdjoint_kernelOp (K : ℕ → ℕ → ℝ)
    (hcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K j₁ j₂ ^ 2)
    (hrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K j₁ j₂ ^ 2)
    (hsym : ∀ j₁ j₂ : ℕ, K j₁ j₂ = K j₂ j₁) :
    IsSelfAdjoint (kernelOp K hcol hrow) := by
  change ContinuousLinearMap.adjoint (kernelOp K hcol hrow) = kernelOp K hcol hrow
  refine l2Basis_eq_of_inner fun j₁ j₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    kernelOp_matrixEntry, kernelOp_matrixEntry, Complex.conj_ofReal, hsym j₁ j₂]

theorem kernelOp_sub_eq_kernelOp (K₁ K₂ : ℕ → ℕ → ℝ)
    (hcol₁ : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K₁ j₁ j₂ ^ 2)
    (hrow₁ : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K₁ j₁ j₂ ^ 2)
    (hcol₂ : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K₂ j₁ j₂ ^ 2)
    (hrow₂ : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K₂ j₁ j₂ ^ 2)
    (hcol_sub : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ (K₁ j₁ j₂ - K₂ j₁ j₂) ^ 2)
    (hrow_sub : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, (K₁ j₁ j₂ - K₂ j₁ j₂) ^ 2) :
    kernelOp K₁ hcol₁ hrow₁ - kernelOp K₂ hcol₂ hrow₂ =
      kernelOp (fun j₁ j₂ ↦ K₁ j₁ j₂ - K₂ j₁ j₂) hcol_sub hrow_sub := by
  refine l2Basis_eq_of_inner fun j₁ j₂ ↦ ?_
  rw [sub_apply, inner_sub_right, kernelOp_matrixEntry, kernelOp_matrixEntry,
    kernelOp_matrixEntry]
  push_cast
  rfl

/-- Dominated convergence in Hilbert--Schmidt norm for families of real matrix kernels. -/
theorem tendsto_hilbertSchmidtNorm_kernelOp_sub {ι : Type*} {𝓕 : Filter ι}
    (K : ι → ℕ → ℕ → ℝ) (K₀ : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℝ)
    (hcol : ∀ a : ι, ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K a j₁ j₂ ^ 2)
    (hrow : ∀ a : ι, Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K a j₁ j₂ ^ 2)
    (hcol₀ : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ K₀ j₁ j₂ ^ 2)
    (hrow₀ : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K₀ j₁ j₂ ^ 2)
    (hMcol : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ M j₁ j₂ ^ 2)
    (hMrow : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, M j₁ j₂ ^ 2)
    (hdom : ∀ᶠ a in 𝓕, ∀ j₁ j₂ : ℕ, |K a j₁ j₂ - K₀ j₁ j₂| ≤ M j₁ j₂)
    (hlim : ∀ j₁ j₂ : ℕ, Tendsto (fun a : ι ↦ K a j₁ j₂) 𝓕 (𝓝 (K₀ j₁ j₂))) :
    Tendsto (fun a : ι ↦
      (kernelOp (K a) (hcol a) (hrow a) - kernelOp K₀ hcol₀ hrow₀).hilbertSchmidtNorm)
      𝓕 (𝓝 0) := by
  have hcol_sub : ∀ a : ι, ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦ (K a j₁ j₂ - K₀ j₁ j₂) ^ 2 := by
    intro a j₂
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j₁ ↦ ?_)
      (((hcol a j₂).add (hcol₀ j₂)).mul_left 2)
    have : (K a j₁ j₂ - K₀ j₁ j₂) ^ 2 ≤ 2 * (K a j₁ j₂ ^ 2 + K₀ j₁ j₂ ^ 2) := by
      nlinarith [sq_nonneg (K a j₁ j₂ + K₀ j₁ j₂)]
    exact this
  have hrow_sub : ∀ a : ι, Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, (K a j₁ j₂ - K₀ j₁ j₂) ^ 2 := by
    intro a
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun j₂ ↦ ?_)
      (((hrow a).add hrow₀).mul_left 2)
    calc
      ∑' j₁ : ℕ, (K a j₁ j₂ - K₀ j₁ j₂) ^ 2
        ≤ ∑' j₁ : ℕ, 2 * (K a j₁ j₂ ^ 2 + K₀ j₁ j₂ ^ 2) :=
          (hcol_sub a j₂).tsum_le_tsum
            (fun j₁ ↦ by nlinarith [sq_nonneg (K a j₁ j₂ + K₀ j₁ j₂)])
            (((hcol a j₂).add (hcol₀ j₂)).mul_left 2)
      _ = 2 * ((∑' j₁ : ℕ, K a j₁ j₂ ^ 2) + ∑' j₁ : ℕ, K₀ j₁ j₂ ^ 2) := by
          rw [tsum_mul_left, (hcol a j₂).tsum_add (hcol₀ j₂)]
  have hinner : ∀ j₂ : ℕ,
      Tendsto (fun a : ι ↦ ∑' j₁ : ℕ, (K a j₁ j₂ - K₀ j₁ j₂) ^ 2) 𝓕 (𝓝 0) := by
    intro j₂
    have h0 : ∑' j₁ : ℕ, (0 : ℝ) = 0 := tsum_zero
    rw [← h0]
    refine tendsto_tsum_of_dominated_convergence (hMcol j₂) (fun j₁ ↦ ?_) ?_
    · have hsub := (hlim j₁ j₂).sub_const (K₀ j₁ j₂)
      simpa only [sub_self, zero_pow two_ne_zero] using hsub.pow 2
    · filter_upwards [hdom] with a ha j₁
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha j₁ j₂) 2
  have houter : Tendsto (fun a : ι ↦
      ∑' j₂ : ℕ, ∑' j₁ : ℕ, (K a j₁ j₂ - K₀ j₁ j₂) ^ 2) 𝓕 (𝓝 0) := by
    have h0 : ∑' j₂ : ℕ, (0 : ℝ) = 0 := tsum_zero
    rw [← h0]
    refine tendsto_tsum_of_dominated_convergence hMrow hinner ?_
    filter_upwards [hdom] with a ha j₂
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
    refine (hcol_sub a j₂).tsum_le_tsum (fun j₁ ↦ ?_) (hMcol j₂)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha j₁ j₂) 2
  have hsqrt : Tendsto (fun a : ι ↦
      Real.sqrt (∑' j₂ : ℕ, ∑' j₁ : ℕ, (K a j₁ j₂ - K₀ j₁ j₂) ^ 2)) 𝓕 (𝓝 0) := by
    simpa only [Real.sqrt_zero] using houter.sqrt
  refine hsqrt.congr fun a ↦ ?_
  rw [kernelOp_sub_eq_kernelOp (K a) K₀ (hcol a) (hrow a) hcol₀ hrow₀ (hcol_sub a) (hrow_sub a),
    ← hilbertSchmidtNorm_sq_kernelOp _ (hcol_sub a) (hrow_sub a),
    Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]

/-! ### Intrinsic and weighted spike vector (`\eqref{eq:app-d-def}`) -/

/-- Intrinsic block spike amplitude `d^{(q)}_j := s A_{s, p_j} / \sqrt{p_j}`
(`\eqref{eq:app-d-def}`). -/
def spikeAmp (s q j : ℕ) : ℝ :=
  (s : ℝ) * raneyAmp s (blockIndex s q j) / Real.sqrt (blockIndex s q j : ℝ)

/-- Weighted spike coordinate `\widetilde d^{(q)}_j := d^{(q)}_j / w_j`
(`\eqref{eq:app-d-def}`). -/
def weightedSpikeVecCoeff (s q : ℕ) (β : ℝ) (j : ℕ) : ℝ :=
  spikeAmp s q j / blockWeight s q β j

theorem weightedSpikeVecCoeff_eq_const_mul_rpow {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    (β : ℝ) (j : ℕ) :
    weightedSpikeVecCoeff s q β j =
      Real.sqrt ((s : ℝ) / (2 * Real.pi * ((s : ℝ) - 1))) *
        (blockIndex s q j : ℝ) ^ (-(1 : ℝ) - β) := by
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hp_pos : (0 : ℝ) < (blockIndex s q j : ℝ) := Nat.cast_pos.mpr (blockIndex_pos s hq j)
  have hM_pos : 0 < MVal s := MVal_pos hs
  have hMpow_ne : MVal s ^ blockIndex s q j ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (blockIndex s q j : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hp_pos
  have hpi_ne : Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1)) ≠ 0 := by positivity
  have hsqrt_id : (s : ℝ) / Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1)) =
      Real.sqrt ((s : ℝ) / (2 * Real.pi * ((s : ℝ) - 1))) := by
    have hs_sq_ne : Real.sqrt (s : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hs_pos
    have hden_ne : Real.sqrt (2 * Real.pi * ((s : ℝ) - 1)) ≠ 0 := by positivity
    calc
      (s : ℝ) / Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1))
        = (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) /
            Real.sqrt ((s : ℝ) * (2 * Real.pi * ((s : ℝ) - 1))) := by
            rw [Real.mul_self_sqrt hs_pos.le]
            congr 2; ring
      _ = (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) /
            (Real.sqrt (s : ℝ) * Real.sqrt (2 * Real.pi * ((s : ℝ) - 1))) := by
            rw [Real.sqrt_mul hs_pos.le]
      _ = Real.sqrt (s : ℝ) / Real.sqrt (2 * Real.pi * ((s : ℝ) - 1)) := by
            field_simp [hs_sq_ne, hden_ne]
      _ = Real.sqrt ((s : ℝ) / (2 * Real.pi * ((s : ℝ) - 1))) :=
            (Real.sqrt_div hs_pos.le _).symm
  have hrpow_id : (blockIndex s q j : ℝ) /
      (Real.sqrt (blockIndex s q j : ℝ) * (blockIndex s q j : ℝ) ^ ((3 : ℝ) / 2 + β)) =
      (blockIndex s q j : ℝ) ^ (-(1 : ℝ) - β) := by
    let x : ℝ := (blockIndex s q j : ℝ)
    have hx : 0 < x := hp_pos
    calc
      x / (Real.sqrt x * x ^ ((3 : ℝ) / 2 + β))
        = x ^ (1 : ℝ) / (x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2 + β)) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = x ^ (1 : ℝ) / x ^ ((1 : ℝ) / 2 + ((3 : ℝ) / 2 + β)) := by
            rw [← Real.rpow_add hx]
      _ = x ^ ((1 : ℝ) - ((1 : ℝ) / 2 + ((3 : ℝ) / 2 + β))) := by
            rw [← Real.rpow_sub hx]
      _ = x ^ (-(1 : ℝ) - β) := by
            congr 1; ring
  rw [weightedSpikeVecCoeff, spikeAmp, raneyAmp_def, blockWeight_def]
  calc
    (s : ℝ) * ((blockIndex s q j : ℝ) * MVal s ^ blockIndex s q j /
        Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1))) /
        Real.sqrt (blockIndex s q j : ℝ) /
        ((blockIndex s q j : ℝ) ^ ((3 : ℝ) / 2 + β) * MVal s ^ blockIndex s q j)
      = ((s : ℝ) / Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1))) *
          ((blockIndex s q j : ℝ) /
            (Real.sqrt (blockIndex s q j : ℝ) * (blockIndex s q j : ℝ) ^ ((3 : ℝ) / 2 + β))) := by
          field_simp [hMpow_ne, hsqrt_ne, hpi_ne]
    _ = Real.sqrt ((s : ℝ) / (2 * Real.pi * ((s : ℝ) - 1))) *
          (blockIndex s q j : ℝ) ^ (-(1 : ℝ) - β) := by
          rw [hsqrt_id, hrpow_id]

theorem weightedSpikeVecCoeff_pos {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) (β : ℝ) (j : ℕ) :
    0 < weightedSpikeVecCoeff s q β j := by
  rw [weightedSpikeVecCoeff_eq_const_mul_rpow hs hq β j]
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hs_pos : (0 : ℝ) < s := by positivity
  have hp_pos : (0 : ℝ) < (blockIndex s q j : ℝ) := Nat.cast_pos.mpr (blockIndex_pos s hq j)
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hp_pos _)

theorem summable_rpow_mul_weightedSpikeVecCoeff_sq {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β r : ℝ} (hβ : 0 < β) (_hr0 : 0 ≤ r) (hr : r ≤ β) :
    Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ r * weightedSpikeVecCoeff s q β j ^ 2 := by
  let cs := Real.sqrt ((s : ℝ) / (2 * Real.pi * ((s : ℝ) - 1)))
  have h1 : 1 < 2 + (2 * β - r) := by linarith
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 + (2 * β - r)))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr h1
  have hshift : Summable fun j : ℕ ↦ cs ^ 2 * (((j + 1 : ℕ) : ℝ) ^ (2 + (2 * β - r)))⁻¹ :=
    (((summable_nat_add_iff 1).mpr hbase).congr fun j ↦ by simp [Nat.cast_add]).mul_left (cs ^ 2)
  refine hshift.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
  rw [weightedSpikeVecCoeff_eq_const_mul_rpow hs hq β j, mul_pow]
  have hp_pos : (0 : ℝ) < (blockIndex s q j : ℝ) := Nat.cast_pos.mpr (blockIndex_pos s hq j)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj_le_p : ((j + 1 : ℕ) : ℝ) ≤ (blockIndex s q j : ℝ) := by
    have : j + 1 ≤ blockIndex s q j := by rw [blockIndex_def]; nlinarith
    exact_mod_cast this
  have hrpow_sq : ((blockIndex s q j : ℝ) ^ (-(1 : ℝ) - β)) ^ 2 =
      (blockIndex s q j : ℝ) ^ (-(2 + 2 * β)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hle_j : (blockIndex s q j : ℝ) ^ (-(2 + 2 * β)) ≤
      ((j + 1 : ℕ) : ℝ) ^ (-(2 + 2 * β)) := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hj1_pos.le]
    refine inv_anti₀ (by positivity) ?_
    exact Real.rpow_le_rpow hj1_pos.le hj_le_p (by linarith)
  have hr_comb : ((j + 1 : ℕ) : ℝ) ^ r * ((j + 1 : ℕ) : ℝ) ^ (-(2 + 2 * β)) =
      (((j + 1 : ℕ) : ℝ) ^ (2 + (2 * β - r)))⁻¹ := by
    rw [← Real.rpow_add hj1_pos, ← Real.rpow_neg hj1_pos.le]
    congr 1; ring
  rw [hrpow_sq]
  calc
    ((j + 1 : ℕ) : ℝ) ^ r * (cs ^ 2 * (blockIndex s q j : ℝ) ^ (-(2 + 2 * β)))
      = cs ^ 2 * (((j + 1 : ℕ) : ℝ) ^ r * (blockIndex s q j : ℝ) ^ (-(2 + 2 * β))) := by ring
    _ ≤ cs ^ 2 * (((j + 1 : ℕ) : ℝ) ^ r * ((j + 1 : ℕ) : ℝ) ^ (-(2 + 2 * β))) := by gcongr
    _ = cs ^ 2 * (((j + 1 : ℕ) : ℝ) ^ (2 + (2 * β - r)))⁻¹ := by rw [hr_comb]

theorem summable_weightedSpikeVecCoeff_sq {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    Summable fun j : ℕ ↦ weightedSpikeVecCoeff s q β j ^ 2 := by
  simpa only [Real.rpow_zero, one_mul] using
    summable_rpow_mul_weightedSpikeVecCoeff_sq hs hq hβ le_rfl hβ.le

lemma memℓp_weightedSpikeVecCoeff {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    Memℓp (fun j : ℕ ↦ (weightedSpikeVecCoeff s q β j : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact summable_weightedSpikeVecCoeff_sq hs hq hβ

/-- The weighted spike vector `\widetilde{\bm d}^{(q)} \in \ell^2(\mathbb N_0)`
(totalized to `0` outside `2 ≤ s, 1 ≤ q, 0 < β`). -/
def weightedSpikeVec (s q : ℕ) (β : ℝ) : L2Nat :=
  if h : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β then
    ⟨fun j : ℕ ↦ (weightedSpikeVecCoeff s q β j : ℂ),
      memℓp_weightedSpikeVecCoeff h.1 h.2.1 h.2.2⟩
  else 0

theorem weightedSpikeVec_apply {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    (j : ℕ) : weightedSpikeVec s q β j = (weightedSpikeVecCoeff s q β j : ℂ) := by
  simp [weightedSpikeVec, hs, hq, hβ]

theorem weightedSpikeVec_ne_zero {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    weightedSpikeVec s q β ≠ 0 := by
  intro h0
  have hj := congrArg (fun x : L2Nat ↦ x 0) h0
  rw [weightedSpikeVec_apply hs hq hβ 0, lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at hj
  exact (weightedSpikeVecCoeff_pos hs hq β 0).ne' hj

/-- Squared norm `\Gamma^{(q)} := \|\widetilde{\bm d}^{(q)}\|_{\ell^2}^2`. -/
def spikeNormSq (s q : ℕ) (β : ℝ) : ℝ :=
  ‖weightedSpikeVec s q β‖ ^ 2

theorem spikeNormSq_pos {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    0 < spikeNormSq s q β :=
  sq_pos_of_pos (norm_pos_iff.mpr (weightedSpikeVec_ne_zero hs hq hβ))

theorem spikeNormSq_eq_tsum {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    spikeNormSq s q β = ∑' j : ℕ, weightedSpikeVecCoeff s q β j ^ 2 := by
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) (weightedSpikeVec s q β)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have hr : ‖weightedSpikeVec s q β‖ ^ 2 = ∑' j : ℕ, ‖weightedSpikeVec s q β j‖ ^ 2 := by
    simpa [← sq, Real.rpow_two] using hsum.tsum_eq.symm
  rw [spikeNormSq, hr]
  refine tsum_congr fun j ↦ ?_
  rw [weightedSpikeVec_apply hs hq hβ j, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Normalized spike vector `\widehat{\bm d}^{(q)} := \widetilde{\bm d}^{(q)} /
\|\widetilde{\bm d}^{(q)}\|_{\ell^2}`. -/
def unitSpikeVec (s q : ℕ) (β : ℝ) : L2Nat :=
  ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ) • weightedSpikeVec s q β

theorem norm_unitSpikeVec {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ‖unitSpikeVec s q β‖ = 1 := by
  have hn : 0 < ‖weightedSpikeVec s q β‖ := norm_pos_iff.mpr (weightedSpikeVec_ne_zero hs hq hβ)
  rw [unitSpikeVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne']

theorem rankOneProj_weightedSpikeVec_eq (s q : ℕ) (β : ℝ) :
    ContinuousLinearMap.rankOneProj (weightedSpikeVec s q β) =
      ((spikeNormSq s q β : ℝ) : ℂ) • ContinuousLinearMap.rankOneProj (unitSpikeVec s q β) := by
  by_cases h0 : weightedSpikeVec s q β = 0
  · simp [h0, spikeNormSq, ContinuousLinearMap.rankOneProj_def]
  · have hn : 0 < ‖weightedSpikeVec s q β‖ := norm_pos_iff.mpr h0
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.rankOneProj_apply, FunLike.coe_smul,
      Pi.smul_apply, unitSpikeVec, inner_smul_left, Complex.conj_ofReal, smul_smul, spikeNormSq]
    have hcoeff : ((‖weightedSpikeVec s q β‖ ^ 2 : ℝ) : ℂ) *
        ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ) * ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp [hn.ne']
    have hscal : ⟪weightedSpikeVec s q β, x⟫_ℂ =
        ((‖weightedSpikeVec s q β‖ ^ 2 : ℝ) : ℂ) *
          (((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ) * ⟪weightedSpikeVec s q β, x⟫_ℂ *
            ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ)) := by
      calc
        ⟪weightedSpikeVec s q β, x⟫_ℂ = 1 * ⟪weightedSpikeVec s q β, x⟫_ℂ := (one_mul _).symm
        _ = (((‖weightedSpikeVec s q β‖ ^ 2 : ℝ) : ℂ) *
              ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ) *
              ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ)) * ⟪weightedSpikeVec s q β, x⟫_ℂ := by
            rw [hcoeff]
        _ = _ := by ring
    conv_lhs => rw [hscal]

/-! ### Logarithmic divergence factor `L(ζ)` and Mercator remainder -/

/-- Logarithmic divergence factor `L(\zeta) := \log((1 - \zeta^2/\zeta_c^2)^{-1})`
(`\eqref{eq:rankone-decomp}`). -/
def logSpike (s : ℕ) (ζ : ℝ) : ℝ :=
  Real.log (1 / (1 - (ζ / zetaC s) ^ 2))

theorem logSpike_nonneg {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    0 ≤ logSpike s ζ := by
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  have hsq : (ζ / zetaC s) ^ 2 < 1 := by nlinarith
  have hge : 1 ≤ 1 / (1 - (ζ / zetaC s) ^ 2) :=
    (one_le_div (by linarith)).mpr (by linarith [sq_nonneg (ζ / zetaC s)])
  exact Real.log_nonneg hge

theorem hasSum_logSpike {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    HasSum (fun m : ℕ ↦ ((ζ / zetaC s) ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (logSpike s ζ) := by
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  have habs : |(ζ / zetaC s) ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hlog : -Real.log (1 - (ζ / zetaC s) ^ 2) = logSpike s ζ := by
    rw [logSpike, one_div, Real.log_inv]
  simpa [hlog, Nat.cast_add, Nat.cast_one] using h

theorem tendsto_logSpike_atTop {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (logSpike s) (𝓝[<] zetaC s) atTop := by
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hratio : Tendsto (fun ζ : ℝ ↦ (ζ / zetaC s) ^ 2) (𝓝[<] zetaC s) (𝓝[<] 1) := by
    have hcont :
        ContinuousWithinAt (fun ζ : ℝ ↦ (ζ / zetaC s) ^ 2) (Set.Iio (zetaC s)) (zetaC s) :=
      ((continuous_id.div_const (zetaC s)).pow 2).continuousWithinAt
    have hval : (zetaC s / zetaC s) ^ 2 = 1 := by rw [div_self hzc.ne', one_pow]
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [hval] using hcont.tendsto, ?_⟩
    filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
    exact pow_lt_one₀ (div_nonneg hζ0.le hzc.le) ((div_lt_one hzc).mpr hζ) two_ne_zero
  have hone_sub : Tendsto (fun ζ : ℝ ↦ 1 - (ζ / zetaC s) ^ 2) (𝓝[<] zetaC s) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_nhdsWithin_iff.mp hratio).1
      simpa only [sub_self] using this
    · filter_upwards [(tendsto_nhdsWithin_iff.mp hratio).2] with ζ hζ
      exact sub_pos.mpr hζ
  have hinv : Tendsto (fun ζ : ℝ ↦ (1 - (ζ / zetaC s) ^ 2)⁻¹) (𝓝[<] zetaC s) atTop :=
    tendsto_inv_nhdsGT_zero.comp hone_sub
  refine (Real.tendsto_log_atTop.comp hinv).congr fun ζ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [logSpike, one_div]

/-- Regular remainder `1 - ∑_{m ≥ 1} η^{2m} / (m(m+1))` relating `∑_{m ≥ 0} η^{2m}/(m+1)` to
`L(ζ)` without division by `η = 0`. -/
def logGapRem (s : ℕ) (ζ : ℝ) : ℝ :=
  1 - ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))

theorem hasSum_inv_mul_succ_one :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) 1 := by
  have htel : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    have hsplit : ∀ m : ℕ,
        (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) =
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := fun m ↦ by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hm2]
      push_cast; ring
    simp_rw [hsplit]
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) N]
    simp
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  simp_rw [htel]
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

theorem summable_logGapRem_term {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ < zetaC s) :
    Summable fun m : ℕ ↦
      ((ζ / zetaC s) ^ 2) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  refine hasSum_inv_mul_succ_one.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hpow : ((ζ / zetaC s) ^ 2) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  exact div_le_div_of_nonneg_right hpow (by positivity)

theorem tsum_inv_mul_logSpike_eq_add {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ < zetaC s) :
    (∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ)) =
      logSpike s ζ + logGapRem s ζ := by
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  have hsq_lt : (ζ / zetaC s) ^ 2 < 1 := pow_lt_one₀ hη0 hη1 two_ne_zero
  have hsL := hasSum_logSpike hs hζ0 hζ
  have hgap := summable_logGapRem_term hs hζ0 hζ
  have hsum_lhs : Summable fun m : ℕ ↦ ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ) := by
    refine (summable_geometric_of_lt_one (sq_nonneg (ζ / zetaC s)) hsq_lt).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact div_le_self (pow_nonneg (sq_nonneg _) m) hm
  have h1 : ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) / ((m + 2 : ℕ) : ℝ) =
      ∑' m : ℕ, (((ζ / zetaC s) ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) -
        ((ζ / zetaC s) ^ 2) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
    refine tsum_congr fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hm2]
    push_cast; ring
  have hshift : (∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ)) =
      1 + ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) / ((m + 2 : ℕ) : ℝ) := by
    rw [hsum_lhs.tsum_eq_zero_add]
    simp only [pow_zero, zero_add, Nat.cast_one, div_one]
  rw [hshift, h1, hsL.summable.tsum_sub hgap, hsL.tsum_eq, logGapRem]
  ring

theorem abs_logGapRem_le_one {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ < zetaC s) : |logGapRem s ζ| ≤ 1 := by
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  have hsum := summable_logGapRem_term hs hζ0 hζ
  have hle : ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) /
      (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ 1 := by
    calc
      ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
        ≤ ∑' m : ℕ, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
          hsum.tsum_le_tsum (fun m ↦ div_le_div_of_nonneg_right
            (pow_le_one₀ (by positivity) (by nlinarith)) (by positivity))
            hasSum_inv_mul_succ_one.summable
      _ = 1 := hasSum_inv_mul_succ_one.tsum_eq
  have hnn : 0 ≤ ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) /
      (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := tsum_nonneg fun _ ↦ by positivity
  rw [logGapRem, abs_le]
  constructor <;> linarith

theorem tendsto_logGapRem_zero {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (logGapRem s) (𝓝[<] zetaC s) (𝓝 0) := by
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hlim_sum : Tendsto (fun ζ : ℝ ↦ ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) /
      (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) (𝓝[<] zetaC s) (𝓝 1) := by
    rw [← hasSum_inv_mul_succ_one.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hasSum_inv_mul_succ_one.summable (fun m ↦ ?_) ?_
    · have hcont : Continuous fun ζ : ℝ ↦ ((ζ / zetaC s) ^ 2) ^ (m + 1) /
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by fun_prop
      have hev : Tendsto (fun ζ : ℝ ↦ ((ζ / zetaC s) ^ 2) ^ (m + 1) /
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) (𝓝 (zetaC s))
          (𝓝 (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)))) := by
        simpa [div_self hzc.ne'] using hcont.tendsto (zetaC s)
      exact hev.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩ m
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hη_lt : ζ / zetaC s < 1 := (div_lt_one hzc).mpr hζ
      have hη_nn : 0 ≤ ζ / zetaC s := div_nonneg hζ0.le hzc.le
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hη_nn hη_lt.le)) (by positivity)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_sum
  rw [sub_self] at hsub
  exact hsub

/-! ### Toeplitz rank-one kernel and removal lemma (`\label{lem:toeplitz-removal}`) -/

/-- Matrix entry `(K_\eta)_{j_1 j_2} = \eta^{|j_1 - j_2|} \widetilde d^{(q)}_{j_1}
\widetilde d^{(q)}_{j_2}`. -/
def toeplitzKernel (s q : ℕ) (β η : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  η ^ Int.natAbs ((j₁ : ℤ) - j₂) * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂

lemma toeplitzKernel_col_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β η : ℝ}
    (hβ : 0 < β) (hη : |η| ≤ 1) (j₂ : ℕ) :
    Summable fun j₁ : ℕ ↦ toeplitzKernel s q β η j₁ j₂ ^ 2 := by
  have hsum := (summable_weightedSpikeVecCoeff_sq hs hq hβ).mul_right
    (weightedSpikeVecCoeff s q β j₂ ^ 2)
  refine hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j₁ ↦ ?_
  rw [toeplitzKernel, mul_pow, mul_pow, ← sq_abs (η ^ _), abs_pow]
  have h1 : (|η| ^ Int.natAbs ((j₁ : ℤ) - j₂)) ^ 2 ≤ 1 := by
    have : |η| ^ Int.natAbs ((j₁ : ℤ) - j₂) ≤ 1 := pow_le_one₀ (abs_nonneg η) hη
    nlinarith [pow_nonneg (abs_nonneg η) (Int.natAbs ((j₁ : ℤ) - j₂))]
  calc
    (|η| ^ Int.natAbs ((j₁ : ℤ) - j₂)) ^ 2 * weightedSpikeVecCoeff s q β j₁ ^ 2 *
        weightedSpikeVecCoeff s q β j₂ ^ 2
      ≤ 1 * weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2 := by gcongr
    _ = weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2 := by rw [one_mul]

lemma toeplitzKernel_row_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β η : ℝ}
    (hβ : 0 < β) (hη : |η| ≤ 1) :
    Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, toeplitzKernel s q β η j₁ j₂ ^ 2 := by
  let S : ℝ := ∑' j₁ : ℕ, weightedSpikeVecCoeff s q β j₁ ^ 2
  have hsum := (summable_weightedSpikeVecCoeff_sq hs hq hβ).mul_left S
  refine hsum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun j₂ ↦ ?_
  have hcol := toeplitzKernel_col_summable hs hq hβ hη j₂
  have hbound : Summable fun j₁ : ℕ ↦
      weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2 :=
    (summable_weightedSpikeVecCoeff_sq hs hq hβ).mul_right _
  calc
    ∑' j₁ : ℕ, toeplitzKernel s q β η j₁ j₂ ^ 2
      ≤ ∑' j₁ : ℕ, weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2 := by
        refine hcol.tsum_le_tsum (fun j₁ ↦ ?_) hbound
        rw [toeplitzKernel, mul_pow, mul_pow, ← sq_abs (η ^ _), abs_pow]
        have : |η| ^ Int.natAbs ((j₁ : ℤ) - j₂) ≤ 1 := pow_le_one₀ (abs_nonneg η) hη
        have h1 : (|η| ^ Int.natAbs ((j₁ : ℤ) - j₂)) ^ 2 ≤ 1 := by
          nlinarith [pow_nonneg (abs_nonneg η) (Int.natAbs ((j₁ : ℤ) - j₂))]
        calc
          (|η| ^ Int.natAbs ((j₁ : ℤ) - j₂)) ^ 2 * weightedSpikeVecCoeff s q β j₁ ^ 2 *
              weightedSpikeVecCoeff s q β j₂ ^ 2
            ≤ 1 * weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2 := by
                gcongr
          _ = weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2 := by
              rw [one_mul]
    _ = S * weightedSpikeVecCoeff s q β j₂ ^ 2 := tsum_mul_right

/-- The Toeplitz rank-one kernel operator `K_\eta` on `L2Nat` (`\label{lem:toeplitz-removal}`). -/
def toeplitzKernelOp (s q : ℕ) (β η : ℝ) : L2Nat →L[ℂ] L2Nat :=
  if h : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β ∧ |η| ≤ 1 then
    kernelOp (toeplitzKernel s q β η)
      (toeplitzKernel_col_summable h.1 h.2.1 h.2.2.1 h.2.2.2)
      (toeplitzKernel_row_summable h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

theorem toeplitzKernelOp_matrixEntry {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β η : ℝ}
    (hβ : 0 < β) (hη : |η| ≤ 1) (j₁ j₂ : ℕ) :
    ⟪l2Basis j₁, toeplitzKernelOp s q β η (l2Basis j₂)⟫_ℂ =
      ((toeplitzKernel s q β η j₁ j₂ : ℝ) : ℂ) := by
  have hdef : toeplitzKernelOp s q β η =
      kernelOp (toeplitzKernel s q β η) (toeplitzKernel_col_summable hs hq hβ hη)
        (toeplitzKernel_row_summable hs hq hβ hη) := by
    simp [toeplitzKernelOp, hs, hq, hβ, hη]
  rw [hdef, kernelOp_matrixEntry]

theorem isHilbertSchmidt_toeplitzKernelOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β η : ℝ}
    (hβ : 0 < β) (hη : |η| ≤ 1) :
    (toeplitzKernelOp s q β η).IsHilbertSchmidt := by
  have hdef : toeplitzKernelOp s q β η =
      kernelOp (toeplitzKernel s q β η) (toeplitzKernel_col_summable hs hq hβ hη)
        (toeplitzKernel_row_summable hs hq hβ hη) := by
    simp [toeplitzKernelOp, hs, hq, hβ, hη]
  rw [hdef]
  exact isHilbertSchmidt_kernelOp _ _ _

theorem hilbertSchmidtNorm_toeplitzKernelOp_le {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β η : ℝ}
    (hβ : 0 < β) (hη : |η| ≤ 1) :
    (toeplitzKernelOp s q β η).hilbertSchmidtNorm ≤ spikeNormSq s q β := by
  have hdef : toeplitzKernelOp s q β η =
      kernelOp (toeplitzKernel s q β η) (toeplitzKernel_col_summable hs hq hβ hη)
        (toeplitzKernel_row_summable hs hq hβ hη) := by
    simp [toeplitzKernelOp, hs, hq, hβ, hη]
  rw [hdef]
  have hsq : (kernelOp (toeplitzKernel s q β η) (toeplitzKernel_col_summable hs hq hβ hη)
      (toeplitzKernel_row_summable hs hq hβ hη)).hilbertSchmidtNorm ^ 2 ≤
      spikeNormSq s q β ^ 2 := by
    rw [hilbertSchmidtNorm_sq_kernelOp, spikeNormSq_eq_tsum hs hq hβ, sq]
    let S : ℝ := ∑' j₁ : ℕ, weightedSpikeVecCoeff s q β j₁ ^ 2
    calc
      ∑' j₂ : ℕ, ∑' j₁ : ℕ, toeplitzKernel s q β η j₁ j₂ ^ 2
        ≤ ∑' j₂ : ℕ, S * weightedSpikeVecCoeff s q β j₂ ^ 2 := by
          refine (toeplitzKernel_row_summable hs hq hβ hη).tsum_le_tsum (fun j₂ ↦ ?_)
            ((summable_weightedSpikeVecCoeff_sq hs hq hβ).mul_left S)
          have hcol := toeplitzKernel_col_summable hs hq hβ hη j₂
          calc
            ∑' j₁ : ℕ, toeplitzKernel s q β η j₁ j₂ ^ 2
              ≤ ∑' j₁ : ℕ, weightedSpikeVecCoeff s q β j₁ ^ 2 *
                  weightedSpikeVecCoeff s q β j₂ ^ 2 :=
                hcol.tsum_le_tsum (fun j₁ ↦ by
                  rw [toeplitzKernel, mul_pow, mul_pow, ← sq_abs (η ^ _), abs_pow]
                  have : |η| ^ Int.natAbs ((j₁ : ℤ) - j₂) ≤ 1 := pow_le_one₀ (abs_nonneg η) hη
                  have h1 : (|η| ^ Int.natAbs ((j₁ : ℤ) - j₂)) ^ 2 ≤ 1 := by
                    nlinarith [pow_nonneg (abs_nonneg η) (Int.natAbs ((j₁ : ℤ) - j₂))]
                  calc
                    (|η| ^ Int.natAbs ((j₁ : ℤ) - j₂)) ^ 2 * weightedSpikeVecCoeff s q β j₁ ^ 2 *
                        weightedSpikeVecCoeff s q β j₂ ^ 2
                      ≤ 1 * weightedSpikeVecCoeff s q β j₁ ^ 2 *
                          weightedSpikeVecCoeff s q β j₂ ^ 2 := by gcongr
                    _ = weightedSpikeVecCoeff s q β j₁ ^ 2 *
                          weightedSpikeVecCoeff s q β j₂ ^ 2 := by rw [one_mul])
                  ((summable_weightedSpikeVecCoeff_sq hs hq hβ).mul_right _)
            _ = S * weightedSpikeVecCoeff s q β j₂ ^ 2 := tsum_mul_right
      _ = S * S := tsum_mul_left
  exact (abs_le_of_sq_le_sq' hsq (spikeNormSq_pos hs hq hβ).le).2

theorem toeplitzKernelOp_one_eq_rankOneProj {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    toeplitzKernelOp s q β 1 = ContinuousLinearMap.rankOneProj (weightedSpikeVec s q β) := by
  refine l2Basis_eq_of_inner fun j₁ j₂ ↦ ?_
  rw [toeplitzKernelOp_matrixEntry hs hq hβ (by norm_num : |(1 : ℝ)| ≤ 1) j₁ j₂,
    ContinuousLinearMap.rankOneProj_apply, inner_smul_right, l2Basis_inner_eq,
    ← inner_conj_symm (weightedSpikeVec s q β) (l2Basis j₂), l2Basis_inner_eq,
    weightedSpikeVec_apply hs hq hβ j₁, weightedSpikeVec_apply hs hq hβ j₂,
    Complex.conj_ofReal, toeplitzKernel, one_pow, one_mul]
  push_cast
  ring

private lemma one_sub_pow_le_rpow {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (d : ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - η ^ d ≤ ((d : ℝ) * (1 - η)) ^ α := by
  have hlin : 1 - η ^ d ≤ (d : ℝ) * (1 - η) := by
    rw [← geom_sum_mul_neg η d]
    have hsum : ∑ i ∈ Finset.range d, η ^ i ≤ d := by
      calc
        ∑ i ∈ Finset.range d, η ^ i ≤ ∑ _i ∈ Finset.range d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hη0 hη1
        _ = d := by simp
    exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hη1)
  have hx0 : 0 ≤ 1 - η ^ d := sub_nonneg.mpr (pow_le_one₀ hη0 hη1)
  have hx1 : 1 - η ^ d ≤ 1 := by linarith [pow_nonneg hη0 d]
  rcases eq_or_lt_of_le hx0 with hx | hpos
  · rw [← hx]
    positivity
  · have hpow_le : 1 - η ^ d ≤ (1 - η ^ d) ^ α := by
      conv_lhs => rw [← Real.rpow_one (1 - η ^ d)]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 hα1
    exact hpow_le.trans (Real.rpow_le_rpow hx0 hlin hα0.le)

/-- Quantitative Hilbert--Schmidt bound for Toeplitz damping removal
(`\label{lem:toeplitz-removal}`). -/
theorem hilbertSchmidtNorm_toeplitzKernelOp_sub_le {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (toeplitzKernelOp s q β η - toeplitzKernelOp s q β 1).hilbertSchmidtNorm ≤
        C * (1 - η) ^ α := by
  let α : ℝ := min (1 / 2) (β / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have h2α1 : 2 * α ≤ 1 := by
    have : α ≤ 1 / 2 := min_le_left _ _
    linarith
  have h2αβ : 2 * α ≤ β := by
    have : α ≤ β / 2 := min_le_right _ _
    linarith
  have hsumD := summable_weightedSpikeVecCoeff_sq hs hq hβ
  have hsumW := summable_rpow_mul_weightedSpikeVecCoeff_sq hs hq hβ (by positivity) h2αβ
  let S₀ : ℝ := ∑' j : ℕ, weightedSpikeVecCoeff s q β j ^ 2
  let S₁ : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j ^ 2
  have hS₀_pos : 0 < S₀ := by
    have h0 := sq_pos_of_pos (weightedSpikeVecCoeff_pos hs hq β 0)
    exact lt_of_lt_of_le h0 (hsumD.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  have hS₁_pos : 0 < S₁ := by
    have h0 : 0 < ((0 + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β 0 ^ 2 := by
      have := weightedSpikeVecCoeff_pos hs hq β 0
      positivity
    exact lt_of_lt_of_le h0 (hsumW.le_tsum 0 fun _ _ ↦ by positivity)
  let C : ℝ := Real.sqrt (2 * S₁ * S₀)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), α, hα0, fun η hη0 hη1 ↦ ?_⟩
  have hηabs : |η| ≤ 1 := by rwa [abs_of_nonneg hη0]
  have h1abs : |(1 : ℝ)| ≤ 1 := by norm_num
  have hdefη : toeplitzKernelOp s q β η =
      kernelOp (toeplitzKernel s q β η) (toeplitzKernel_col_summable hs hq hβ hηabs)
        (toeplitzKernel_row_summable hs hq hβ hηabs) := by
    simp [toeplitzKernelOp, hs, hq, hβ, hηabs]
  have hdef1 : toeplitzKernelOp s q β 1 =
      kernelOp (toeplitzKernel s q β 1) (toeplitzKernel_col_summable hs hq hβ h1abs)
        (toeplitzKernel_row_summable hs hq hβ h1abs) := by
    simp [toeplitzKernelOp, hs, hq, hβ]
  have hcol_sub : ∀ j₂ : ℕ, Summable fun j₁ : ℕ ↦
      (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2 := fun j₂ ↦ by
    refine ((toeplitzKernel_col_summable hs hq hβ h1abs j₂).mul_left 4).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun j₁ ↦ ?_
    rw [toeplitzKernel, toeplitzKernel, one_pow, one_mul]
    have hpow1 : η ^ Int.natAbs ((j₁ : ℤ) - j₂) ≤ 1 := pow_le_one₀ hη0 hη1
    have hpow0 : 0 ≤ η ^ Int.natAbs ((j₁ : ℤ) - j₂) := pow_nonneg hη0 _
    have hsq1 : (η ^ Int.natAbs ((j₁ : ℤ) - j₂) - 1) ^ 2 ≤ 4 := by nlinarith
    calc
      (η ^ Int.natAbs ((j₁ : ℤ) - j₂) * weightedSpikeVecCoeff s q β j₁ *
            weightedSpikeVecCoeff s q β j₂ -
          weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2
        = (η ^ Int.natAbs ((j₁ : ℤ) - j₂) - 1) ^ 2 *
            (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2 := by ring
      _ ≤ 4 * (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2 := by gcongr
  have hrow_sub : Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ,
      (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2 := by
    refine ((toeplitzKernel_row_summable hs hq hβ h1abs).mul_left 4).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun j₂ ↦ ?_
    calc
      ∑' j₁ : ℕ, (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2
        ≤ ∑' j₁ : ℕ, 4 * toeplitzKernel s q β 1 j₁ j₂ ^ 2 := by
          refine (hcol_sub j₂).tsum_le_tsum (fun j₁ ↦ ?_)
            ((toeplitzKernel_col_summable hs hq hβ h1abs j₂).mul_left 4)
          rw [toeplitzKernel, toeplitzKernel, one_pow, one_mul]
          have hpow1 : η ^ Int.natAbs ((j₁ : ℤ) - j₂) ≤ 1 := pow_le_one₀ hη0 hη1
          have hpow0 : 0 ≤ η ^ Int.natAbs ((j₁ : ℤ) - j₂) := pow_nonneg hη0 _
          have hsq1 : (η ^ Int.natAbs ((j₁ : ℤ) - j₂) - 1) ^ 2 ≤ 4 := by nlinarith
          calc
            (η ^ Int.natAbs ((j₁ : ℤ) - j₂) * weightedSpikeVecCoeff s q β j₁ *
                  weightedSpikeVecCoeff s q β j₂ -
                weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2
              = (η ^ Int.natAbs ((j₁ : ℤ) - j₂) - 1) ^ 2 *
                  (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2 := by ring
            _ ≤ 4 * (weightedSpikeVecCoeff s q β j₁ *
                  weightedSpikeVecCoeff s q β j₂) ^ 2 := by gcongr
      _ = 4 * ∑' j₁ : ℕ, toeplitzKernel s q β 1 j₁ j₂ ^ 2 := tsum_mul_left
  have hbound_entry : ∀ j₁ j₂ : ℕ,
      (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2 ≤
        (1 - η) ^ (2 * α) *
          (((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₁ ^ 2 *
              weightedSpikeVecCoeff s q β j₂ ^ 2 +
            weightedSpikeVecCoeff s q β j₁ ^ 2 *
              (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2)) := by
    intro j₁ j₂
    let d := Int.natAbs ((j₁ : ℤ) - j₂)
    have hdiff := one_sub_pow_le_rpow hη0 hη1 d hα0 (by linarith)
    have hdiff_sq : (1 - η ^ d) ^ 2 ≤ ((d : ℝ) * (1 - η)) ^ (2 * α) := by
      have h1 : (1 - η ^ d) ^ 2 ≤ (((d : ℝ) * (1 - η)) ^ α) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hη0 hη1)) hdiff 2
      have h2 : (((d : ℝ) * (1 - η)) ^ α) ^ 2 = ((d : ℝ) * (1 - η)) ^ (2 * α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg d)
          (sub_nonneg.mpr hη1))]
        congr 1; ring
      exact h1.trans_eq h2
    have hmul_rpow : ((d : ℝ) * (1 - η)) ^ (2 * α) =
        (1 - η) ^ (2 * α) * (d : ℝ) ^ (2 * α) := by
      rw [Real.mul_rpow (Nat.cast_nonneg d) (sub_nonneg.mpr hη1), mul_comm]
    have hd_max : (d : ℝ) ^ (2 * α) ≤
        ((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) + ((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) := by
      have hd_le : d ≤ max (j₁ + 1) (j₂ + 1) := by dsimp only [d]; omega
      rcases le_max_iff.mp hd_le with h1 | h2
      · have hr : (d : ℝ) ^ (2 * α) ≤ ((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast h1) (by positivity)
        linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((j₂ + 1 : ℕ) : ℝ)) (2 * α)]
      · have hr : (d : ℝ) ^ (2 * α) ≤ ((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast h2) (by positivity)
        linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((j₁ + 1 : ℕ) : ℝ)) (2 * α)]
    rw [toeplitzKernel, toeplitzKernel, one_pow, one_mul]
    have hfac : (η ^ d * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ -
          weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2 =
        (1 - η ^ d) ^ 2 * (weightedSpikeVecCoeff s q β j₁ ^ 2 *
          weightedSpikeVecCoeff s q β j₂ ^ 2) := by ring
    change (η ^ d * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ -
        weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ^ 2 ≤ _
    rw [hfac]
    calc
      (1 - η ^ d) ^ 2 * (weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2)
        ≤ (1 - η) ^ (2 * α) * (d : ℝ) ^ (2 * α) *
            (weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2) := by
            gcongr; exact hdiff_sq.trans_eq hmul_rpow
      _ ≤ (1 - η) ^ (2 * α) * (((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) + ((j₂ + 1 : ℕ) : ℝ) ^ (2 * α)) *
            (weightedSpikeVecCoeff s q β j₁ ^ 2 * weightedSpikeVecCoeff s q β j₂ ^ 2) := by
            have h0 : 0 ≤ (1 - η) ^ (2 * α) := Real.rpow_nonneg (sub_nonneg.mpr hη1) _
            gcongr
      _ = _ := by ring
  have hcol_bound : ∀ j₂ : ℕ,
      (∑' j₁ : ℕ, (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2) ≤
        (1 - η) ^ (2 * α) *
          (S₁ * weightedSpikeVecCoeff s q β j₂ ^ 2 +
            S₀ * (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2)) := by
    intro j₂
    have hsum1 : Summable fun j₁ : ℕ ↦
        ((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₁ ^ 2 *
          weightedSpikeVecCoeff s q β j₂ ^ 2 := hsumW.mul_right _
    have hsum2 : Summable fun j₁ : ℕ ↦
        weightedSpikeVecCoeff s q β j₁ ^ 2 *
          (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2) :=
      hsumD.mul_right _
    have hrhs_sum := (hsum1.add hsum2).mul_left ((1 - η) ^ (2 * α))
    calc
      ∑' j₁ : ℕ, (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2
        ≤ ∑' j₁ : ℕ, (1 - η) ^ (2 * α) *
            (((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₁ ^ 2 *
                weightedSpikeVecCoeff s q β j₂ ^ 2 +
              weightedSpikeVecCoeff s q β j₁ ^ 2 *
                (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2)) :=
          (hcol_sub j₂).tsum_le_tsum (fun j₁ ↦ hbound_entry j₁ j₂) hrhs_sum
      _ = (1 - η) ^ (2 * α) *
            ((∑' j₁ : ℕ, ((j₁ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₁ ^ 2 *
                weightedSpikeVecCoeff s q β j₂ ^ 2) +
              ∑' j₁ : ℕ, weightedSpikeVecCoeff s q β j₁ ^ 2 *
                (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2)) := by
          rw [tsum_mul_left, hsum1.tsum_add hsum2]
      _ = (1 - η) ^ (2 * α) *
            (S₁ * weightedSpikeVecCoeff s q β j₂ ^ 2 +
              S₀ * (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2)) := by
          rw [tsum_mul_right, tsum_mul_right]
  have hnorm_sq : (toeplitzKernelOp s q β η - toeplitzKernelOp s q β 1).hilbertSchmidtNorm ^ 2 ≤
      (C * (1 - η) ^ α) ^ 2 := by
    rw [hdefη, hdef1, kernelOp_sub_eq_kernelOp _ _ _ _ _ _ hcol_sub hrow_sub,
      hilbertSchmidtNorm_sq_kernelOp]
    have hsumA : Summable fun j₂ : ℕ ↦ S₁ * weightedSpikeVecCoeff s q β j₂ ^ 2 :=
      hsumD.mul_left S₁
    have hsumB : Summable fun j₂ : ℕ ↦
        S₀ * (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2) :=
      hsumW.mul_left S₀
    have htot := (hsumA.add hsumB).mul_left ((1 - η) ^ (2 * α))
    have hrpow2 : ((1 - η) ^ α) ^ 2 = (1 - η) ^ (2 * α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (sub_nonneg.mpr hη1)]
      congr 1; ring
    have hC2 : C ^ 2 = 2 * S₁ * S₀ := Real.sq_sqrt (by positivity)
    calc
      ∑' j₂ : ℕ, ∑' j₁ : ℕ, (toeplitzKernel s q β η j₁ j₂ - toeplitzKernel s q β 1 j₁ j₂) ^ 2
        ≤ ∑' j₂ : ℕ, (1 - η) ^ (2 * α) *
            (S₁ * weightedSpikeVecCoeff s q β j₂ ^ 2 +
              S₀ * (((j₂ + 1 : ℕ) : ℝ) ^ (2 * α) * weightedSpikeVecCoeff s q β j₂ ^ 2)) :=
          hrow_sub.tsum_le_tsum hcol_bound htot
      _ = (1 - η) ^ (2 * α) * (S₁ * S₀ + S₀ * S₁) := by
          rw [tsum_mul_left, hsumA.tsum_add hsumB, tsum_mul_left, tsum_mul_left]
      _ = (C * (1 - η) ^ α) ^ 2 := by rw [mul_pow, hrpow2, hC2]; ring
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2

/-- **Toeplitz removal (`\label{lem:toeplitz-removal}`):**
`‖K_η - K_1‖_HS → 0` and `L(ζ) ‖K_η - K_1‖ → 0` as `ζ ↑ ζ_c`. -/
theorem tendsto_hilbertSchmidtNorm_toeplitzKernelOp_sub_zero {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦
      (toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1).hilbertSchmidtNorm)
      (𝓝[<] zetaC s) (𝓝 0) := by
  obtain ⟨C, _hC, α, hα, hbd⟩ := hilbertSchmidtNorm_toeplitzKernelOp_sub_le hs hq hβ
  have hzc : 0 < zetaC s := zetaC_pos hs
  have h1m_nhds : Tendsto (fun ζ : ℝ ↦ 1 - ζ / zetaC s) (𝓝 (zetaC s)) (𝓝 0) := by
    have hcont : Continuous fun ζ : ℝ ↦ 1 - ζ / zetaC s := by fun_prop
    have hval : 1 - zetaC s / zetaC s = 0 := by rw [div_self hzc.ne', sub_self]
    simpa [hval] using hcont.continuousAt.tendsto (x := zetaC s)
  have h1m : Tendsto (fun ζ : ℝ ↦ 1 - ζ / zetaC s) (𝓝[<] zetaC s) (𝓝 0) :=
    h1m_nhds.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun ζ : ℝ ↦ C * (1 - ζ / zetaC s) ^ α) (𝓝[<] zetaC s) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const (0 : ℝ) α (Or.inr hα.le)).tendsto.comp h1m
    rw [Real.zero_rpow hα.ne'] at h0
    simpa only [Function.comp_apply, mul_zero] using h0.const_mul C
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  refine squeeze_zero' ?_ ?_ hpow
  · exact Eventually.of_forall fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  · filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
    exact hbd (ζ / zetaC s) (div_nonneg hζ0.le hzc.le) (div_le_one_of_le₀ hζ.le hzc.le)

/-- **Toeplitz removal (`\label{lem:toeplitz-removal}`):**
`L(\zeta) \|K_\eta - K_1\| \to 0` as `\zeta \uparrow \zeta_c`. -/
theorem tendsto_logSpike_mul_norm_toeplitzKernelOp_sub_zero {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦
      logSpike s ζ * ‖toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1‖)
      (𝓝[<] zetaC s) (𝓝 0) := by
  obtain ⟨C, _hC, α, hα, hbd⟩ := hilbertSchmidtNorm_toeplitzKernelOp_sub_le hs hq hβ
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have h1m : Tendsto (fun ζ : ℝ ↦ 1 - ζ / zetaC s) (𝓝[<] zetaC s) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1m_nhds : Tendsto (fun ζ : ℝ ↦ 1 - ζ / zetaC s) (𝓝 (zetaC s)) (𝓝 0) := by
        have hcont : Continuous fun ζ : ℝ ↦ 1 - ζ / zetaC s := by fun_prop
        have hval : 1 - zetaC s / zetaC s = 0 := by rw [div_self hzc.ne', sub_self]
        simpa [hval] using hcont.continuousAt.tendsto (x := zetaC s)
      exact h1m_nhds.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with ζ ⟨_, hζ⟩
      exact sub_pos.mpr ((div_lt_one hzc).mpr hζ)
  have hasymp : Tendsto (fun x : ℝ ↦ C * (-(Real.log x / x ^ (-α)))) (𝓝[>] 0) (𝓝 0) := by
    have hlog := tendsto_log_div_rpow_nhdsGT_zero (r := -α) (neg_lt_zero.mpr hα)
    simpa only [neg_zero, mul_zero] using hlog.neg.const_mul C
  have hrhs := hasymp.comp h1m
  refine squeeze_zero' ?_ ?_ hrhs
  · filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
    exact mul_nonneg (logSpike_nonneg hs hζ0.le hζ) (norm_nonneg _)
  · filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
    have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0.le hzc.le
    have hη1 : ζ / zetaC s < 1 := (div_lt_one hzc).mpr hζ
    have h1η : 0 < 1 - ζ / zetaC s := sub_pos.mpr hη1
    have hne : (toeplitzKernelOp s q β (ζ / zetaC s) -
        toeplitzKernelOp s q β 1).hilbertSchmidtEnergy l2Basis ≠ ∞ := by
      have hHS : (toeplitzKernelOp s q β (ζ / zetaC s) -
          toeplitzKernelOp s q β 1).IsHilbertSchmidt :=
        (isHilbertSchmidt_toeplitzKernelOp hs hq hβ
          (by rw [abs_of_nonneg hη0]; exact hη1.le)).sub
          (isHilbertSchmidt_toeplitzKernelOp hs hq hβ (by norm_num))
      exact (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2Basis).mp hHS
    have hnorm_le : ‖toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1‖ ≤
        C * (1 - ζ / zetaC s) ^ α :=
      (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ l2Basis hne).trans
        (hbd (ζ / zetaC s) hη0 hη1.le)
    have hlog_le : logSpike s ζ ≤ -Real.log (1 - ζ / zetaC s) := by
      rw [logSpike, one_div, Real.log_inv]
      refine neg_le_neg (Real.log_le_log h1η ?_)
      have hsq : 1 - (ζ / zetaC s) ^ 2 = (1 - ζ / zetaC s) * (1 + ζ / zetaC s) := by ring
      rw [hsq]
      exact le_mul_of_one_le_right h1η.le (by linarith [hη0])
    have heq_rhs : C * (-(Real.log (1 - ζ / zetaC s) / (1 - ζ / zetaC s) ^ (-α))) =
        (-Real.log (1 - ζ / zetaC s)) * (C * (1 - ζ / zetaC s) ^ α) := by
      rw [Real.rpow_neg h1η.le, div_inv_eq_mul]
      ring
    dsimp only [Function.comp_apply]
    rw [heq_rhs]
    exact mul_le_mul hlog_le hnorm_le (norm_nonneg _)
      (neg_nonneg.mpr (Real.log_nonpos h1η.le (by linarith [hη0])))

/-! ### Definitional lemmas for cross-module APIs -/

theorem spikeAmp_def (s q j : ℕ) :
    spikeAmp s q j = (s : ℝ) * raneyAmp s (blockIndex s q j) /
      Real.sqrt (blockIndex s q j : ℝ) :=
  rfl

theorem weightedSpikeVecCoeff_def (s q : ℕ) (β : ℝ) (j : ℕ) :
    weightedSpikeVecCoeff s q β j = spikeAmp s q j / blockWeight s q β j :=
  rfl

theorem spikeNormSq_def (s q : ℕ) (β : ℝ) :
    spikeNormSq s q β = ‖weightedSpikeVec s q β‖ ^ 2 :=
  rfl

theorem unitSpikeVec_def (s q : ℕ) (β : ℝ) :
    unitSpikeVec s q β = ((‖weightedSpikeVec s q β‖⁻¹ : ℝ) : ℂ) • weightedSpikeVec s q β :=
  rfl

theorem logSpike_def (s : ℕ) (ζ : ℝ) :
    logSpike s ζ = Real.log (1 / (1 - (ζ / zetaC s) ^ 2)) :=
  rfl

theorem logGapRem_def (s : ℕ) (ζ : ℝ) :
    logGapRem s ζ =
      1 - ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ (m + 1) /
        (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
  rfl

theorem toeplitzKernel_def (s q : ℕ) (β η : ℝ) (j₁ j₂ : ℕ) :
    toeplitzKernel s q β η j₁ j₂ =
      η ^ Int.natAbs ((j₁ : ℤ) - j₂) * weightedSpikeVecCoeff s q β j₁ *
        weightedSpikeVecCoeff s q β j₂ :=
  rfl

end

end Papers.arxiv_2603_23424

