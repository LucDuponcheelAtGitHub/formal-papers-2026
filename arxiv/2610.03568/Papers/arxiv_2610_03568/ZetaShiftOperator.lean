module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import Papers.arxiv_2610_03568.CopsonAndDiagonal
public import Papers.arxiv_2610_03568.NymanBeurlingKernels

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Zeta-Shift Operator $T_\tau$ and Vertical Translations of $\zeta$-Kernels

This module formalizes Sections 3 and 4 of Juan Manzur and Waleed Noor,
*"A Hardy-space operator acting on $\zeta$-zeros"* (`arXiv:2610.03568v1`):

* `Papers.arxiv_2610_03568.zetaShiftOp` and `Papers.arxiv_2610_03568.norm_zetaShiftOp_le`:
  the bounded operator $T_\tau = D_\tau + \mathcal{C} Q_\tau$ on `TauCeti.HardySpace`
  (Equation 7) with operator norm bound $\|T_\tau\| \le 1 + 2|\tau|$ (Proposition 3.2, Equation 10)
  and Fourier coordinate expansion (Equation 11).
* `Papers.arxiv_2610_03568.diffShiftOp`: the injective difference operator $\Delta = I - S^*$
  built from the canonical unilateral shift `TauCeti.hardyShift` and its adjoint (Equation 12),
  satisfying the intertwining identity $\Delta T_\tau = D_\tau \Delta$ (Equation 13).
* `Papers.arxiv_2610_03568.zetaShiftOp_comp` and `Papers.arxiv_2610_03568.zetaShiftEquiv`: the
  one-parameter group law $T_\tau T_\sigma = T_{\tau + \sigma}$, $T_0 = I$,
  $T_\tau^{-1} = T_{-\tau}$ (Corollary 3.3, Equation 14).
* `Papers.arxiv_2610_03568.adjoint_zetaShiftOp_eq`,
  `Papers.arxiv_2610_03568.hardyBasis_repr_adjoint_zetaShiftOp_zero`, and
  `Papers.arxiv_2610_03568.hardyBasis_repr_adjoint_zetaShiftOp_succ`: the adjoint
  $T_\tau^* = D_{-\tau} + Q_\tau^* \mathcal{C}^*$ (Equation 16) and its partial-sum coordinate
  formulas (Proposition 3.4, Equations 17–18).
* `Papers.arxiv_2610_03568.adjoint_zetaShiftOp_zetaKernel`: vertical translation of reproducing
  kernels $T_\tau^* k_s = \frac{\bar{s} + i\tau}{\bar{s}} k_{s - i\tau}$ for
  $\mathrm{Re}\,s > 1/2$ (Section 4, Proposition 4.1, Equation 20).
-/

public section

namespace Papers.arxiv_2610_03568

noncomputable section

open Complex ENNReal Filter InnerProductSpace Topology

/-! ### Section 3: Definition, Boundedness, and Coordinate Formula for $T_\tau$ -/

/-- The bounded operator $T_\tau = D_\tau + \mathcal{C} Q_\tau$ on `TauCeti.HardySpace`. -/
def zetaShiftOp (τ : ℝ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  diagPhaseOp τ + copsonOp.comp (diagDiffOp τ)

/-- Unfolding identity `zetaShiftOp τ = diagPhaseOp τ + copsonOp.comp (diagDiffOp τ)`. -/
theorem zetaShiftOp_def (τ : ℝ) :
    zetaShiftOp τ = diagPhaseOp τ + copsonOp.comp (diagDiffOp τ) := by
  rw [zetaShiftOp]

/-- Operator norm bound $\|T_\tau\| \le 1 + 2|\tau|$ for every $\tau \in \mathbb{R}$. -/
theorem norm_zetaShiftOp_le (τ : ℝ) : ‖zetaShiftOp τ‖ ≤ 1 + 2 * |τ| := by
  rw [zetaShiftOp_def]
  calc
    ‖diagPhaseOp τ + copsonOp.comp (diagDiffOp τ)‖
      ≤ ‖diagPhaseOp τ‖ + ‖copsonOp.comp (diagDiffOp τ)‖ := norm_add_le _ _
    _ ≤ ‖diagPhaseOp τ‖ + ‖copsonOp‖ * ‖diagDiffOp τ‖ :=
        add_le_add_right (ContinuousLinearMap.opNorm_comp_le _ _) _
    _ ≤ 1 + 2 * |τ| := by
        rw [norm_diagPhaseOp]
        exact add_le_add_right
          (mul_le_mul norm_copsonOp_le (norm_diagDiffOp_le τ) (norm_nonneg _) (by norm_num)) 1

private lemma summable_zetaShiftTail (τ : ℝ) (f : TauCeti.HardySpace) (k : ℕ) :
    Summable fun j : ℕ ↦
      (((k + j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
        ((k + j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
        TauCeti.hardyBasis.repr f (k + j + 1) := by
  have hsum :=
    (TauCeti.hardyBasis.hasSum_inner_mul_inner (cesaroOp (TauCeti.hardyBasis k))
      (diagDiffOp τ f)).summable
  have hshift := (summable_nat_add_iff (k + 1)).mpr hsum
  refine hshift.congr fun j ↦ ?_
  have hidx : j + (k + 1) = k + j + 1 := by omega
  have hstar :
      star (((k + j : ℕ) : ℂ) + 1)⁻¹ = (((k + j : ℕ) : ℂ) + 1)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_add, Complex.conj_natCast, map_one]
  have hk_in : k ∈ Finset.range (k + j + 1) := by
    rw [Finset.mem_range]
    omega
  have hsum_k :
      ∑ x ∈ Finset.range (k + j + 1), TauCeti.hardyBasis.repr (TauCeti.hardyBasis k) x = 1 := by
    simp [TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_apply, eq_comm, hk_in]
  have hne : ((k + j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + j)
  rw [hidx, ← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply,
    hardyBasis_repr_cesaroOp_succ, starRingEnd_apply, star_mul, hstar, hsum_k, star_one, one_mul,
    ← TauCeti.hardyBasis.repr_apply_apply, hardyBasis_repr_diagDiffOp_succ]
  push_cast
  field_simp [hne]

/-- The $k$-th Hardy coordinate of $T_\tau f$ for $f \in H^2$ and $k \ge 0$. -/
theorem hardyBasis_repr_zetaShiftOp (τ : ℝ) (f : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (zetaShiftOp τ f) k =
      ((k + 1 : ℂ) ^ ((τ : ℂ) * Complex.I)) * TauCeti.hardyBasis.repr f k +
        ∑' j : ℕ,
          (((k + j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
            ((k + j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
            TauCeti.hardyBasis.repr f (k + j + 1) := by
  rw [zetaShiftOp_def, add_apply, map_add, lp.coeFn_add, Pi.add_apply,
    hardyBasis_repr_diagPhaseOp, ContinuousLinearMap.comp_apply, hardyBasis_repr_copsonOp]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hidx : k + 1 + j = (k + j) + 1 := by omega
  have hne : ((k + j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + j)
  rw [hidx, hardyBasis_repr_diagDiffOp_succ]
  push_cast
  field_simp [hne]

/-! ### Section 3: Difference Operator $\Delta = I - S^*$ and Intertwining Law -/

private lemma hardyBasis_repr_adjoint_hardyShift (f : TauCeti.HardySpace) (j : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.hardyShift.adjoint f) j =
      TauCeti.hardyBasis.repr f (j + 1) := by
  rw [TauCeti.hardyBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    TauCeti.hardyShift_hardyBasis, ← TauCeti.hardyBasis.repr_apply_apply]

/-- The backward-difference operator $\Delta := I - S^*$ on `TauCeti.HardySpace`. -/
def diffShiftOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  1 - TauCeti.hardyShift.adjoint

/-- Coordinate formula $(\Delta f)_k = a_k - a_{k+1}$ in `TauCeti.hardyBasis`. -/
@[simp]
theorem hardyBasis_repr_diffShiftOp (f : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (diffShiftOp f) k =
      TauCeti.hardyBasis.repr f k - TauCeti.hardyBasis.repr f (k + 1) := by
  rw [diffShiftOp, sub_apply, one_apply_eq_self, map_sub,
    lp.coeFn_sub, Pi.sub_apply, hardyBasis_repr_adjoint_hardyShift]

/-- The difference operator $\Delta = I - S^*$ is injective on `TauCeti.HardySpace`, since the
only constant $\ell^2(\mathbb{N})$ sequence is zero. -/
theorem injective_diffShiftOp : Function.Injective diffShiftOp := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hstep : ∀ k : ℕ, TauCeti.hardyBasis.repr f (k + 1) = TauCeti.hardyBasis.repr f k := by
    intro k
    have hk : TauCeti.hardyBasis.repr (diffShiftOp f) k = 0 := by rw [hf, map_zero]; rfl
    rw [hardyBasis_repr_diffShiftOp, sub_eq_zero] at hk
    exact hk.symm
  have hconst : ∀ n : ℕ, TauCeti.hardyBasis.repr f n = TauCeti.hardyBasis.repr f 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep n, ih]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have htend :
      Tendsto (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f n‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ((lp.memℓp (TauCeti.hardyBasis.repr f)).summable hp).tendsto_cofinite_zero
  have hfn :
      (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun _ ↦ ‖TauCeti.hardyBasis.repr f 0‖ ^ (2 : ℝ≥0∞).toReal := by
    ext n
    rw [hconst n]
  rw [hfn] at htend
  have hpow0 : ‖TauCeti.hardyBasis.repr f 0‖ ^ (2 : ℝ≥0∞).toReal = 0 :=
    tendsto_const_nhds_iff.mp htend
  have h0 : TauCeti.hardyBasis.repr f 0 = 0 := by
    simpa [hp.ne'] using hpow0
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [hconst n, h0, map_zero]
  rfl

/-- The intertwining relation $\Delta T_\tau = D_\tau \Delta$ on `TauCeti.HardySpace`. -/
theorem diffShiftOp_comp_zetaShiftOp (τ : ℝ) :
    diffShiftOp.comp (zetaShiftOp τ) = (diagPhaseOp τ).comp diffShiftOp := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply TauCeti.hardyBasis.repr.injective
  ext k
  simp only [ContinuousLinearMap.comp_apply, hardyBasis_repr_diffShiftOp,
    hardyBasis_repr_zetaShiftOp, hardyBasis_repr_diagPhaseOp]
  rw [(summable_zetaShiftTail τ f k).tsum_eq_zero_add]
  have htail :
      (∑' j : ℕ,
        ((((k : ℂ) + ((j + 1 : ℕ) : ℂ) + 2) ^ ((τ : ℂ) * Complex.I)) -
          (((k : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) ^ ((τ : ℂ) * Complex.I))) *
          TauCeti.hardyBasis.repr f (k + (j + 1) + 1)) =
        ∑' j : ℕ,
          ((((k + 1 : ℕ) : ℂ) + j + 2) ^ ((τ : ℂ) * Complex.I) -
            (((k + 1 : ℕ) : ℂ) + j + 1) ^ ((τ : ℂ) * Complex.I)) *
            TauCeti.hardyBasis.repr f (k + 1 + j + 1) := by
    refine tsum_congr fun j ↦ ?_
    have hidx : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
    have he1 : (k : ℂ) + ((j + 1 : ℕ) : ℂ) + 2 = ((k + 1 : ℕ) : ℂ) + j + 2 := by
      push_cast; ring
    have he2 : (k : ℂ) + ((j + 1 : ℕ) : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) + j + 1 := by
      push_cast; ring
    rw [hidx, he1, he2]
  rw [htail]
  have he0 : ((k : ℂ) + (0 : ℕ) + 2) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have he0' : ((k : ℂ) + (0 : ℕ) + 1) = (k : ℂ) + 1 := by push_cast; ring
  rw [he0, he0']
  ring

/-! ### Corollary 3.3: The One-Parameter Group $(T_\tau)_{\tau \in \mathbb{R}}$ -/

/-- Group composition law $T_\tau T_\sigma = T_{\tau + \sigma}$ for all
$\tau, \sigma \in \mathbb{R}$. -/
@[simp]
theorem zetaShiftOp_comp (τ σ : ℝ) :
    (zetaShiftOp τ).comp (zetaShiftOp σ) = zetaShiftOp (τ + σ) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply injective_diffShiftOp
  have h1 := DFunLike.congr_fun (diffShiftOp_comp_zetaShiftOp τ) (zetaShiftOp σ f)
  have h2 := DFunLike.congr_fun (diffShiftOp_comp_zetaShiftOp σ) f
  have h3 := DFunLike.congr_fun (diffShiftOp_comp_zetaShiftOp (τ + σ)) f
  simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, diagPhaseOp_apply_diagPhaseOp, ← h3]

/-- Pointwise group composition $T_\tau (T_\sigma f) = T_{\tau + \sigma} f$. -/
@[simp]
theorem zetaShiftOp_apply_zetaShiftOp (τ σ : ℝ) (f : TauCeti.HardySpace) :
    zetaShiftOp τ (zetaShiftOp σ f) = zetaShiftOp (τ + σ) f :=
  DFunLike.congr_fun (zetaShiftOp_comp τ σ) f

/-- Identity element $T_0 = I$ of the zeta-shift group. -/
@[simp]
theorem zetaShiftOp_zero : zetaShiftOp 0 = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply injective_diffShiftOp
  have h := DFunLike.congr_fun (diffShiftOp_comp_zetaShiftOp 0) f
  simp only [ContinuousLinearMap.comp_apply, diagPhaseOp_zero,
    one_apply_eq_self] at h ⊢
  exact h

/-- Right-inverse relation $T_\tau T_{-\tau} = I$. -/
theorem zetaShiftOp_comp_neg (τ : ℝ) :
    (zetaShiftOp τ).comp (zetaShiftOp (-τ)) = 1 := by
  rw [zetaShiftOp_comp, add_neg_cancel, zetaShiftOp_zero]

/-- Left-inverse relation $T_{-\tau} T_\tau = I$. -/
theorem zetaShiftOp_neg_comp (τ : ℝ) :
    (zetaShiftOp (-τ)).comp (zetaShiftOp τ) = 1 := by
  rw [zetaShiftOp_comp, neg_add_cancel, zetaShiftOp_zero]

/-- `zetaShiftOp τ` as a continuous linear automorphism of `TauCeti.HardySpace`
with inverse `zetaShiftOp (-τ)`. -/
def zetaShiftEquiv (τ : ℝ) : TauCeti.HardySpace ≃L[ℂ] TauCeti.HardySpace where
  toLinearEquiv :=
    { toFun := zetaShiftOp τ
      map_add' := map_add (zetaShiftOp τ)
      map_smul' := map_smul (zetaShiftOp τ)
      invFun := zetaShiftOp (-τ)
      left_inv := fun f ↦ by
        rw [zetaShiftOp_apply_zetaShiftOp, neg_add_cancel, zetaShiftOp_zero,
          one_apply_eq_self]
      right_inv := fun f ↦ by
        rw [zetaShiftOp_apply_zetaShiftOp, add_neg_cancel, zetaShiftOp_zero,
          one_apply_eq_self] }
  continuous_toFun := (zetaShiftOp τ).continuous
  continuous_invFun := (zetaShiftOp (-τ)).continuous

/-- Forward evaluation of `zetaShiftEquiv τ` is `zetaShiftOp τ`. -/
@[simp]
theorem zetaShiftEquiv_apply (τ : ℝ) (f : TauCeti.HardySpace) :
    zetaShiftEquiv τ f = zetaShiftOp τ f := by
  simp [zetaShiftEquiv]

/-- Inverse evaluation of `zetaShiftEquiv τ` is `zetaShiftOp (-τ)`. -/
@[simp]
theorem zetaShiftEquiv_symm_apply (τ : ℝ) (f : TauCeti.HardySpace) :
    (zetaShiftEquiv τ).symm f = zetaShiftOp (-τ) f := by
  rw [zetaShiftEquiv]
  rfl

/-! ### Section 3 (Proposition 3.4): Adjoint Operator $T_\tau^*$ -/

/-- Adjoint of the backward-difference operator: $\Delta^* = I - S$. -/
@[simp]
theorem adjoint_diffShiftOp : diffShiftOp.adjoint = 1 - TauCeti.hardyShift := by
  rw [diffShiftOp, map_sub, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_adjoint]

/-- Adjoint intertwining identity $T_\tau^* \Delta^* = \Delta^* D_{-\tau}$. -/
theorem adjoint_zetaShiftOp_comp_adjoint_diffShiftOp (τ : ℝ) :
    (zetaShiftOp τ).adjoint.comp diffShiftOp.adjoint =
      diffShiftOp.adjoint.comp (diagPhaseOp (-τ)) := by
  have h := congrArg ContinuousLinearMap.adjoint (diffShiftOp_comp_zetaShiftOp τ)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_diagPhaseOp] at h
  exact h

/-- Decomposition of the adjoint $T_\tau^* = D_{-\tau} + Q_\tau^* \mathcal{C}^*$. -/
theorem adjoint_zetaShiftOp_eq (τ : ℝ) :
    (zetaShiftOp τ).adjoint = diagPhaseOp (-τ) + (diagDiffOp (-τ)).comp cesaroOp := by
  rw [zetaShiftOp_def, map_add, ContinuousLinearMap.adjoint_comp, adjoint_diagPhaseOp,
    adjoint_diagDiffOp, adjoint_copsonOp]

/-- Zeroth Hardy coordinate of the adjoint: $(T_\tau^* g)_0 = b_0$. -/
@[simp]
theorem hardyBasis_repr_adjoint_zetaShiftOp_zero (τ : ℝ) (g : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) 0 = TauCeti.hardyBasis.repr g 0 := by
  rw [adjoint_zetaShiftOp_eq, add_apply, map_add, lp.coeFn_add,
    Pi.add_apply, hardyBasis_repr_diagPhaseOp, ContinuousLinearMap.comp_apply,
    hardyBasis_repr_diagDiffOp_zero, add_zero]
  simp [Complex.one_cpow]

/-- For every $j \ge 0$ (corresponding to index $j + 1 \ge 1$),
$(T_\tau^* g)_{j+1} = (j + 2)^{-i\tau} B_{j+1} - (j + 1)^{-i\tau} B_j$, where
$B_m = \sum_{k=0}^m b_k$. -/
theorem hardyBasis_repr_adjoint_zetaShiftOp_succ (τ : ℝ) (g : TauCeti.HardySpace) (j : ℕ) :
    TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1) =
      ((j + 2 : ℂ) ^ ((-τ : ℝ) * Complex.I)) *
        (∑ k ∈ Finset.range (j + 2), TauCeti.hardyBasis.repr g k) -
      ((j + 1 : ℂ) ^ ((-τ : ℝ) * Complex.I)) *
        (∑ k ∈ Finset.range (j + 1), TauCeti.hardyBasis.repr g k) := by
  rw [adjoint_zetaShiftOp_eq, add_apply, map_add, lp.coeFn_add,
    Pi.add_apply, hardyBasis_repr_diagPhaseOp, ContinuousLinearMap.comp_apply,
    hardyBasis_repr_diagDiffOp_succ, hardyBasis_repr_cesaroOp_succ,
    Finset.sum_range_succ _ (j + 1)]
  have hcast : ((j + 1 : ℕ) : ℂ) + 1 = (j + 2 : ℂ) := by push_cast; ring
  have hne : ((j + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [hcast]
  field_simp [hne]
  ring

/-! ### Section 4 (Proposition 4.1): Vertical Translations of Kernels $k_s$ -/

/-- For $\tau \in \mathbb{R}$ and $\mathrm{Re}\,s > 1/2$,
$T_\tau^* k_s = \frac{\bar{s} + i\tau}{\bar{s}} k_{s - i\tau}$. -/
theorem adjoint_zetaShiftOp_zetaKernel (τ : ℝ) {s : ℂ} (hs : 1 / 2 < s.re) :
    (zetaShiftOp τ).adjoint (zetaKernel s) =
      ((starRingEnd ℂ s + (τ : ℂ) * Complex.I) / starRingEnd ℂ s) •
        zetaKernel (s - (τ : ℂ) * Complex.I) := by
  have hs' : 1 / 2 < (s - (τ : ℂ) * Complex.I).re := by simpa using hs
  have hconj : starRingEnd ℂ (s - (τ : ℂ) * Complex.I) = starRingEnd ℂ s + (τ : ℂ) * Complex.I := by
    simp [Complex.conj_I]
  have hs_ne : starRingEnd ℂ s ≠ 0 := by
    intro h0
    have hre : s.re = 0 := by simpa using congrArg Complex.re h0
    linarith
  have hs'_ne : starRingEnd ℂ (s - (τ : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre : (s - (τ : ℂ) * Complex.I).re = 0 := by simpa using congrArg Complex.re h0
    linarith
  apply TauCeti.hardyBasis.repr.injective
  ext n
  cases n with
  | zero =>
    rw [hardyBasis_repr_adjoint_zetaShiftOp_zero, hardyBasis_repr_zetaKernel_zero hs, map_smul,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hardyBasis_repr_zetaKernel_zero hs', hconj]
    rw [hconj] at hs'_ne
    field_simp [hs_ne, hs'_ne]
  | succ j =>
    rw [hardyBasis_repr_adjoint_zetaShiftOp_succ, sum_hardyBasis_repr_zetaKernel hs (j + 1),
      sum_hardyBasis_repr_zetaKernel hs j, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hardyBasis_repr_zetaKernel_succ hs' j]
    have h1_ne : ((j + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h2_ne : ((j + 2 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + 1)
    have hcast2 : (((j + 1 : ℕ) : ℂ) + 1) = (j + 2 : ℂ) := by push_cast; ring
    have hexp :
        (-τ : ℝ) * Complex.I + (1 - starRingEnd ℂ s) =
          1 - starRingEnd ℂ (s - (τ : ℂ) * Complex.I) := by
      rw [hconj]
      push_cast
      ring
    rw [hcast2, mul_div, mul_neg, neg_div, ← Complex.cpow_add _ _ h2_ne, hexp,
      mul_div, mul_neg, neg_div, ← Complex.cpow_add _ _ h1_ne, hexp, hconj]
    rw [hconj] at hs'_ne
    field_simp [hs_ne, hs'_ne]
    ring

end

end Papers.arxiv_2610_03568
