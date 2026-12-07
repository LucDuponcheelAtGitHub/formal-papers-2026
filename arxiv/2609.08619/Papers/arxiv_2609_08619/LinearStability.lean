module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619, https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08619.SpectralDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Common-Eigenspace Diagonalization, Two-Oscillator Bifurcations, and Constant-Row-Sum Stability

Formalizes the linear stability analysis of phase-locked states with fixed delays from Section
III.A–C and Appendix B.1 of `arXiv:2609.08619v1`:

1. **Common-eigenspace diagonalization (Section III.A)**: the mode product
   $\mathcal{E}_\mu(z) = \prod_i (z - \gamma + k_i)$, its determinantal identity, the sharp
   constant-row-sum diagonalization theorem for $\mathcal{E}(z) = \det[z I_N + \mathcal{L}(z)]$,
   and a single-delay counterexample with heterogeneous row sums $k_i$.
2. **Symmetric two-oscillator network and parametric plotting (Section III.B & Appendix B.1)**:
   phase-locked equations, delay reappearance, reflection symmetry $\psi \mapsto -\psi$,
   synchronous ($\psi = 0$) and anti-synchronous ($\psi = \pi$) reduction, $2 \times 2$
   factorization $\mathcal{E}(z) = \mathcal{E}_+(z)\,\mathcal{E}_-(z)$, imaginary-axis balance and
   absence of dynamic instabilities, full complex stability for $\beta > 0$ and real instability
   for
   $\beta < 0$, stationary-point bifurcation formula, three coexisting stable synchronous states
   at
   $(\omega, a, r, \sigma, \tau) = (1, 0, 1, 1/10, 20)$, and the Appendix B.1 parametric curve
   equivalence.
3. **Constant-row-sum networks (Section III.C)**: synchronous reduction, all-ones eigenvector, mode
   characteristic function $\lambda + k[1 - (w_\mu / \Gamma)\,\mathrm{e}^{-\lambda \tau}]$, exact
   spectral equivalence with `Papers.arxiv_2609_08619.charDet`, Earl–Strogatz stability for
   $|w_\mu / \Gamma| \le 1$, Gershgorin's bound for nonnegative weights (including globally
   coupled
   $W_{ij} = 1/N$), and a signed-weight counterexample with instability at $k > 0$.

## Main declarations

- Section III.A: `Papers.arxiv_2609_08619.modeRowProd`,
  `Papers.arxiv_2609_08619.det_smul_one_add_diagonal_eq_modeRowProd`,
  `Papers.arxiv_2609_08619.charDet_eq_prod_of_const_rowSumZero`,
  `Papers.arxiv_2609_08619.modeRowProd_const_eq_zero_iff`,
  `Papers.arxiv_2609_08619.delayJacobian_singleDelay_eq_smul`,
  `Papers.arxiv_2609_08619.charDet_singleDelay_eq_prod_of_const_rowSumZero`,
  `Papers.arxiv_2609_08619.erratum1_singleDelay_heterogeneous_rowSum`.
- Section III.B & Appendix B.1: `Papers.arxiv_2609_08619.twoNodeWeight`,
  `Papers.arxiv_2609_08619.twoNodeDelay`,
  `Papers.arxiv_2609_08619.IsTwoNodePhaseLocked`,
  `Papers.arxiv_2609_08619.isPhaseLockedState_twoNode_iff`,
  `Papers.arxiv_2609_08619.IsTwoNodePhaseLocked.shift_delay`,
  `Papers.arxiv_2609_08619.IsTwoNodePhaseLocked.neg_psi`,
  `Papers.arxiv_2609_08619.isTwoNodePhaseLocked_zero_iff`,
  `Papers.arxiv_2609_08619.isTwoNodePhaseLocked_pi_iff`,
  `Papers.arxiv_2609_08619.twoNodeBeta`,
  `Papers.arxiv_2609_08619.twoNodeCharPlus`, `Papers.arxiv_2609_08619.twoNodeCharMinus`,
  `Papers.arxiv_2609_08619.charDet_twoNode_sync_or_antisync`,
  `Papers.arxiv_2609_08619.twoNodeCharPlus_ofReal_mul_I_eq_zero_iff_real_imag`,
  `Papers.arxiv_2609_08619.twoNodeCharMinus_ofReal_mul_I_eq_zero_iff_real_imag`,
  `Papers.arxiv_2609_08619.twoNodeCharPlus_ofReal_mul_I_eq_zero_iff`,
  `Papers.arxiv_2609_08619.twoNodeCharMinus_ofReal_mul_I_eq_zero_iff`,
  `Papers.arxiv_2609_08619.twoNodeCharPlus_zero`,
  `Papers.arxiv_2609_08619.twoNodeCharMinus_zero`,
  `Papers.arxiv_2609_08619.hasDerivAt_twoNodeCharPlus`,
  `Papers.arxiv_2609_08619.hasDerivAt_twoNodeCharMinus`,
  `Papers.arxiv_2609_08619.hasDerivAt_twoNodeCharPlus_zero`,
  `Papers.arxiv_2609_08619.hasDerivAt_twoNodeCharMinus_zero`,
  `Papers.arxiv_2609_08619.twoNodeCharMinus_re_lt_twoNodeCharPlus_re`,
  `Papers.arxiv_2609_08619.twoNode_linearly_stable_of_beta_pos`,
  `Papers.arxiv_2609_08619.twoNode_sync_or_antisync_charDet_re_neg_of_beta_pos`,
  `Papers.arxiv_2609_08619.exists_pos_root_twoNodeCharPlus_of_beta_neg`,
  `Papers.arxiv_2609_08619.twoNode_sync_or_antisync_charDet_pos_root_of_beta_neg`,
  `Papers.arxiv_2609_08619.hasDerivAt_twoNode_emergentFreq_branch`,
  `Papers.arxiv_2609_08619.exists_three_stable_sync_twoNode_fig1`,
  `Papers.arxiv_2609_08619.twoNodeParamFreq`, `Papers.arxiv_2609_08619.twoNodeParamDelay`,
  `Papers.arxiv_2609_08619.twoNode_parametric_iff`.
- Section III.C: `Papers.arxiv_2609_08619.HasConstRowSum`,
  `Papers.arxiv_2609_08619.isPhaseLockedState_const_of_hasConstRowSum`,
  `Papers.arxiv_2609_08619.mulVec_ones_of_hasConstRowSum`,
  `Papers.arxiv_2609_08619.rowSumCouplingSlope`,
  `Papers.arxiv_2609_08619.rowSumZero_of_hasConstRowSum`,
  `Papers.arxiv_2609_08619.rowSumModeChar`,
  `Papers.arxiv_2609_08619.rowSumModeChar_zero_of_ne_zero`,
  `Papers.arxiv_2609_08619.hasDerivAt_rowSum_emergentFreq_branch`,
  `Papers.arxiv_2609_08619.charMatrix_mulVec_eq_rowSumModeChar_smul`,
  `Papers.arxiv_2609_08619.charDet_eq_zero_of_eigenvalue_rowSumModeChar`,
  `Papers.arxiv_2609_08619.charDet_eq_zero_iff_exists_eigenvalue_rowSumModeChar`,
  `Papers.arxiv_2609_08619.rowSumModeChar_re_neg_of_norm_div_le_one`,
  `Papers.arxiv_2609_08619.norm_eigenvalue_le_rowSum_of_nonneg`,
  `Papers.arxiv_2609_08619.charDet_re_neg_of_hasConstRowSum_nonneg`,
  `Papers.arxiv_2609_08619.charDet_re_neg_of_globalCoupling`,
  `Papers.arxiv_2609_08619.erratum2_rowSum_signed_weights_unstable`.

## Source correspondence

Corresponds to `ChaosPaperPhaseDelays.tex`:
- Section III.A: , .
- Section III.B: , ,
  , , , .
- Section III.C: .
- Appendix B.1:
  , .

## Formalization Notes

1. Section III.A (, , lines 198–211 of `arXiv:2609.08619v1`): when
   $\mathcal{J}(z)$ and $\mathcal{J}(0)$ share right eigenvectors $u$, reducing
   $(z I_N + \mathcal{L}(z)) u = 0$ to $(z + k_i - \gamma_\mu(z)) u_i = 0$ and
   $\mathcal{E}_\mu(z) = \prod_i (z - \gamma_\mu(z) + k_i)$ requires constant zero-frequency row
   sums $k_i = k$ (proved in `Papers.arxiv_2609_08619.charDet_eq_prod_of_const_rowSumZero`);
   with
   heterogeneous $k_i$, $\mathcal{E}_\mu$ can have unstable roots even when $\mathcal{E}$ is
   linearly stable (`Papers.arxiv_2609_08619.erratum1_singleDelay_heterogeneous_rowSum`).
2. Section III.C (, lines 332–335 of `arXiv:2609.08619v1`): under a single
   delay and constant row sum $\sum_j W_{ij} = \Gamma$, $k = \sigma \Gamma H'(-\Omega\tau) > 0$
   implies stability when $|w_\mu / \Gamma| \le 1$ (automatic for $W_{ij} \ge 0$, $\Gamma > 0$ by
   Gershgorin's theorem, `Papers.arxiv_2609_08619.norm_eigenvalue_le_rowSum_of_nonneg`),
   whereas signed
   weights $W_{ij} < 0$ permit $|w_\mu / \Gamma| > 1$ and an unstable real root $z > 0$ despite
   $k > 0$ (`Papers.arxiv_2609_08619.erratum2_rowSum_signed_weights_unstable`).
-/

public section

namespace Papers.arxiv_2609_08619

/-! ### Shared analytic and algebraic helpers -/

private lemma eq_zero_of_add_ofReal_norm_le {z : ℂ} {k : ℝ}
    (hk : 0 < k) (hz : 0 ≤ z.re) (hle : ‖z + (k : ℂ)‖ ≤ k) : z = 0 := by
  have hsq : ‖z + (k : ℂ)‖ ^ 2 ≤ k ^ 2 := by nlinarith [norm_nonneg (z + (k : ℂ))]
  have hnorm : ‖z + (k : ℂ)‖ ^ 2 = (z.re + k) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]; ring
  rw [hnorm] at hsq
  exact Complex.ext (by simp only [Complex.zero_re]; nlinarith [sq_nonneg z.re, sq_nonneg z.im])
    (by simp only [Complex.zero_im]; nlinarith [sq_nonneg z.re, sq_nonneg z.im])

private lemma exists_pos_root_of_continuous_neg_pos {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : ContinuousOn g (Set.Icc a b))
    (hga : g a < 0) (hgb : 0 < g b) : ∃ x : ℝ, 0 < x ∧ g x = 0 := by
  obtain ⟨x, hxmem, hxg⟩ := intermediate_value_Icc hab hc ⟨hga.le, hgb.le⟩
  have hne : x ≠ a := fun hxa ↦ by rw [hxa] at hxg; linarith
  exact ⟨x, lt_of_le_of_lt ha (lt_of_le_of_ne hxmem.1 hne.symm), hxg⟩

private lemma deriv_periodic {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun x ↦ by
  rw [← deriv_comp_add_const f c x, show (fun y ↦ f (y + c)) = f from funext hf]

private lemma biharmonic_zero_one_neg_two_pi :
    biharmonic 0 1 (-2 * Real.pi) = 0 ∧ deriv (biharmonic 0 1) (-2 * Real.pi) = 1 := by
  rw [show (-2 * Real.pi : ℝ) = 0 - 2 * Real.pi by ring, (periodic_biharmonic 0 1).sub_eq,
    (deriv_periodic (periodic_biharmonic 0 1)).sub_eq, biharmonic_zero_at_zero, deriv_biharmonic]
  norm_num

private lemma cexp_neg_ofReal_mul (x t : ℝ) :
    Complex.exp (-(x : ℂ) * (t : ℂ)) = ((Real.exp (-x * t) : ℝ) : ℂ) := by
  rw [show (-(x : ℂ) * (t : ℂ)) = ((-x * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]

private lemma cexp_neg_ofReal_mul_I (θ : ℝ) :
    Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -((θ : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]; ring

private lemma twoNodeChar_imag_iff (β τ ϖ s : ℝ) :
    ((ϖ : ℂ) * Complex.I + (β : ℂ) *
      (1 + (s : ℂ) * ((Real.cos (ϖ * τ) : ℂ) - (Real.sin (ϖ * τ) : ℂ) * Complex.I)) = 0) ↔
      β * (1 + s * Real.cos (ϖ * τ)) = 0 ∧ ϖ - s * β * Real.sin (ϖ * τ) = 0 := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, Complex.one_re, Complex.sub_re,
    Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im, mul_one, add_zero, zero_add,
    sub_zero, Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Common-eigenspace diagonalization and heterogeneous row-sum discrepancy -/

section CommonEigenspace

/-- Mode characteristic product $\mathcal{E}_\mu(z) = \prod_i (z - \gamma + k_i)$ associated with
an eigenvalue $\gamma$ and zero-frequency delay-Jacobian row sums $k_i$. -/
def modeRowProd {ι : Type*} [Fintype ι] (k : ι → ℝ) (γ z : ℂ) : ℂ :=
  ∏ i : ι, (z - γ + (k i : ℂ))

theorem modeRowProd_def {ι : Type*} [Fintype ι] (k : ι → ℝ) (γ z : ℂ) :
    modeRowProd k γ z = ∏ i : ι, (z - γ + (k i : ℂ)) := by rfl

/-- Determinantal identity for the mode characteristic product:
$\det[(z - \gamma) I_N + \mathrm{diag}(k_1, \ldots, k_N)] = \prod_i (z - \gamma + k_i)$. -/
theorem det_smul_one_add_diagonal_eq_modeRowProd
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℝ) (γ z : ℂ) :
    ((z - γ) • (1 : Matrix ι ι ℂ) + Matrix.diagonal (fun i ↦ (k i : ℂ))).det =
      modeRowProd k γ z := by
  have hmat :
      (z - γ) • (1 : Matrix ι ι ℂ) + Matrix.diagonal (fun i ↦ (k i : ℂ)) =
        Matrix.diagonal (fun i ↦ z - γ + (k i : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, Matrix.det_diagonal, modeRowProd_def]

/-- Constant-row-sum diagonalization theorem: if `Papers.arxiv_2609_08619.rowSumZero` takes a
constant
value $k$ across all nodes and an invertible matrix $P \in \mathbb{C}^{\iota \times \iota}$
diagonalizes `Papers.arxiv_2609_08619.delayJacobian` at $z$ via
$\mathcal{J}(z) P = P\,\mathrm{diag}(\gamma(z))$, then:
1. every column $u_\mu = P_{\cdot \mu}$ satisfies
   $(z I_N + \mathcal{L}(z)) u_\mu = (z + k - \gamma_\mu(z)) u_\mu$;
2. the characteristic determinant factors as $\mathcal{E}(z) = \prod_\mu (z + k - \gamma_\mu(z))$;
3. for every mode $\mu$, `Papers.arxiv_2609_08619.modeRowProd` equals
$(z + k - \gamma_\mu(z))^{|\iota|}$.
-/
theorem charDet_eq_prod_of_const_rowSumZero
    {σ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W τ : ι → ι → ℝ} {H : ℝ → ℝ} {Ω : ℝ} {ϕ : ι → ℝ} {z : ℂ}
    {k : ℝ} (hk : ∀ i : ι, rowSumZero σ W τ H Ω ϕ i = k)
    {P : Matrix ι ι ℂ} (hP : IsUnit P.det) {γ : ℂ → ι → ℂ}
    (hdiag : delayJacobian σ W τ H Ω ϕ z * P = P * Matrix.diagonal (γ z)) :
    (∀ μ : ι, Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) (fun i ↦ P i μ) =
      (z + (k : ℂ) - γ z μ) • (fun i ↦ P i μ)) ∧
    charDet σ W τ H Ω ϕ z = ∏ μ : ι, (z + (k : ℂ) - γ z μ) ∧
    (∀ μ : ι, modeRowProd (rowSumZero σ W τ H Ω ϕ) (γ z μ) z =
      (z + (k : ℂ) - γ z μ) ^ Fintype.card ι) := by
  have hchar :
      charMatrix σ W τ H Ω ϕ z =
        (z + (k : ℂ)) • (1 : Matrix ι ι ℂ) - delayJacobian σ W τ H Ω ϕ z := by
    ext i j; rw [charMatrix_apply, hk i, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp only [smul_eq_mul, mul_one, mul_zero, zero_sub]
  have hmul :
      charMatrix σ W τ H Ω ϕ z * P = P * Matrix.diagonal (fun μ ↦ z + (k : ℂ) - γ z μ) := by
    rw [hchar, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hdiag]
    ext i μ; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]; ring
  refine ⟨fun μ ↦ ?_, ?_, fun μ ↦ ?_⟩
  · ext i
    have hcol := congrFun (congrFun hmul i) μ
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hcol
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (z + ↑k - γ z μ)]
      using hcol
  · have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← charDet_def] at hdet
    exact mul_right_cancel₀ hP.ne_zero (by simpa only [mul_comm P.det] using hdet)
  · rw [modeRowProd_def]
    have hcongr : (∏ i : ι, (z - γ z μ + (rowSumZero σ W τ H Ω ϕ i : ℂ))) =
        ∏ _i : ι, (z + (k : ℂ) - γ z μ) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hk i]; ring
    rw [hcongr, Finset.prod_const, Finset.card_univ]

/-- Under `[Nonempty ι]` and constant zero-frequency row sums $k_i = k$, the mode product
`Papers.arxiv_2609_08619.modeRowProd` vanishes if and only if $z + k - \gamma = 0$. -/
theorem modeRowProd_const_eq_zero_iff
    {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℝ} {f : ι → ℝ} (hf : ∀ i : ι, f i = k)
    (γ z : ℂ) : modeRowProd f γ z = 0 ↔ z + (k : ℂ) - γ = 0 := by
  rw [modeRowProd_def]
  have hcongr : (∏ i : ι, (z - γ + (f i : ℂ))) = ∏ _i : ι, (z + (k : ℂ) - γ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hf i]; ring
  rw [hcongr, Finset.prod_const, Finset.card_univ, pow_eq_zero_iff Fintype.card_ne_zero]

/-- For a uniform single delay $\tau_{ij} = \tau$, `Papers.arxiv_2609_08619.delayJacobian`
scales exponentially from $z = 0$: $\mathcal{J}(z) = \mathrm{e}^{-z\tau} \mathcal{J}(0)$. -/
theorem delayJacobian_singleDelay_eq_smul
    (σ : ℝ) {ι : Type*} (W : ι → ι → ℝ) (τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    delayJacobian σ W (fun _ _ ↦ τ) H Ω ϕ z =
      Complex.exp (-z * (τ : ℂ)) • delayJacobian σ W (fun _ _ ↦ τ) H Ω ϕ 0 := by
  ext i j
  rw [delayJacobian_apply, Matrix.smul_apply, smul_eq_mul, delayJacobian_zero_apply, mul_comm]

/-- Single-delay constant-row-sum diagonalization theorem: when $\tau_{ij} = \tau$ and
`Papers.arxiv_2609_08619.rowSumZero` equals a constant $k$, any invertible eigenvector matrix $P$
of $\mathcal{J}(0)$ ($\mathcal{J}(0) P = P\,\mathrm{diag}(\gamma_0)$) simultaneously diagonalizes
$\mathcal{J}(z)$ and factors
$\mathcal{E}(z) = \prod_\mu (z + k - \mathrm{e}^{-z\tau}\gamma_{0,\mu})$. -/
theorem charDet_singleDelay_eq_prod_of_const_rowSumZero
    {σ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → ι → ℝ} {τ : ℝ} {H : ℝ → ℝ} {Ω : ℝ} {ϕ : ι → ℝ}
    {k : ℝ} (hk : ∀ i : ι, rowSumZero σ W (fun _ _ ↦ τ) H Ω ϕ i = k)
    {P : Matrix ι ι ℂ} (hP : IsUnit P.det) {γ₀ : ι → ℂ}
    (hdiag : delayJacobian σ W (fun _ _ ↦ τ) H Ω ϕ 0 * P = P * Matrix.diagonal γ₀) (z : ℂ) :
    (∀ μ : ι, Matrix.mulVec (charMatrix σ W (fun _ _ ↦ τ) H Ω ϕ z) (fun i ↦ P i μ) =
      (z + (k : ℂ) - Complex.exp (-z * (τ : ℂ)) * γ₀ μ) • (fun i ↦ P i μ)) ∧
    charDet σ W (fun _ _ ↦ τ) H Ω ϕ z =
      ∏ μ : ι, (z + (k : ℂ) - Complex.exp (-z * (τ : ℂ)) * γ₀ μ) := by
  have hdiagz : delayJacobian σ W (fun _ _ ↦ τ) H Ω ϕ z * P =
      P * Matrix.diagonal (fun μ ↦ Complex.exp (-z * (τ : ℂ)) * γ₀ μ) := by
    rw [delayJacobian_singleDelay_eq_smul, Matrix.smul_mul, hdiag, ← Matrix.mul_smul]
    congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hprod := charDet_eq_prod_of_const_rowSumZero
    (γ := fun w μ ↦ Complex.exp (-w * (τ : ℂ)) * γ₀ μ) (z := z) hk hP hdiagz
  exact ⟨hprod.1, hprod.2.1⟩

/-- Heterogeneous row-sum counterexample for the mode product equation: on two nodes with
$\omega = 1$, $\sigma = 1$, $H = \mathrm{biharmonic}\,0\,1$, uniform delay $\tau_{ij} = 2\pi > 0$,
asymmetric weights $W = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}$, and synchronous state
$\Omega = 1, \phi = 0$:
1. $(\Omega, \phi)$ is phase-locked and $\mathcal{J}(z) = \mathrm{e}^{-2\pi z}\mathcal{J}(0)$
   admits a $z$-independent invertible eigenvector matrix $P$ with eigenvalues
   $\gamma_\pm(z) = \pm\sqrt{2}\,\mathrm{e}^{-2\pi z}$;
2. $\mathcal{E}(0) = 0$ and every $z \neq 0$ with $\mathcal{E}(z) = 0$ satisfies
   $\mathrm{Re}(z) < 0$ (the synchronous state is linearly stable);
3. yet neither mode product $\mathcal{E}_\pm(z) = \prod_i (z - \gamma_\pm(z) + k_i)$ vanishes at
   $z = 0$, and there exists a strictly positive real root $x > 0$ of $\mathcal{E}_+(x) = 0$. -/
theorem erratum1_singleDelay_heterogeneous_rowSum :
    let W : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, 1], ![2, 0]]
    let τ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2 * Real.pi
    let H : ℝ → ℝ := biharmonic 0 1
    let ϕ : Fin 2 → ℝ := fun _ ↦ 0
    let γp : ℂ → ℂ := fun z ↦ ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * z)
    let γm : ℂ → ℂ := fun z ↦ -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * z)
    IsPhaseLockedState 1 1 W τ H 1 ϕ ∧
    (∀ z : ℂ, delayJacobian 1 W τ H 1 ϕ z =
      Complex.exp (-2 * Real.pi * z) • delayJacobian 1 W τ H 1 ϕ 0) ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ ∀ z : ℂ,
      delayJacobian 1 W τ H 1 ϕ z * P = P * Matrix.diagonal ![γp z, γm z]) ∧
    charDet 1 W τ H 1 ϕ 0 = 0 ∧
    (∀ z : ℂ, z ≠ 0 → charDet 1 W τ H 1 ϕ z = 0 → z.re < 0) ∧
    modeRowProd (rowSumZero 1 W τ H 1 ϕ) (γp 0) 0 ≠ 0 ∧
    modeRowProd (rowSumZero 1 W τ H 1 ϕ) (γm 0) 0 ≠ 0 ∧
    (∃ x : ℝ, 0 < x ∧ modeRowProd (rowSumZero 1 W τ H 1 ϕ) (γp (x : ℂ)) (x : ℂ) = 0) := by
  intro W τ H ϕ γp γm
  obtain ⟨hH_val, hH_deriv⟩ := biharmonic_zero_one_neg_two_pi
  have hW00 : W 0 0 = 0 := rfl; have hW01 : W 0 1 = 1 := rfl
  have hW10 : W 1 0 = 2 := rfl; have hW11 : W 1 1 = 0 := rfl
  have hlag : ∀ i j : Fin 2, phaseLagMatrix τ 1 ϕ i j = -2 * Real.pi := fun _ _ ↦ by
    rw [phaseLagMatrix_apply]; change 0 - 0 - 1 * (2 * Real.pi) = -2 * Real.pi; ring
  have hlock : IsPhaseLockedState 1 1 W τ H 1 ϕ := by
    rw [isPhaseLockedState_iff]; intro i
    simp only [Fin.sum_univ_two, show ∀ j, ϕ j - ϕ i - 1 * τ i j = -2 * Real.pi from fun _ ↦ by
      change 0 - 0 - 1 * (2 * Real.pi) = -2 * Real.pi; ring]
    dsimp only [H]; rw [hH_val]; norm_num
  have hJ0_eval : ∀ i j : Fin 2, delayJacobian 1 W τ H 1 ϕ 0 i j = (W i j : ℂ) := fun i j ↦ by
    rw [delayJacobian_zero_apply, hlag, hH_deriv, one_mul, mul_one]
  have hτe : ∀ (i j : Fin 2) (z : ℂ), -z * ((τ i j : ℝ) : ℂ) = -2 * Real.pi * z := fun _ _ z ↦ by
    change -z * ((2 * Real.pi : ℝ) : ℂ) = -2 * Real.pi * z; push_cast; ring
  have hJ_smul : ∀ z : ℂ,
      delayJacobian 1 W τ H 1 ϕ z =
        Complex.exp (-2 * Real.pi * z) • delayJacobian 1 W τ H 1 ϕ 0 := fun z ↦ by
    ext i j; rw [delayJacobian_apply, Matrix.smul_apply, smul_eq_mul, hJ0_eval, hlag, hH_deriv,
      one_mul, mul_one, hτe i j z, mul_comm]
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hP : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ ∀ z : ℂ,
      delayJacobian 1 W τ H 1 ϕ z * P = P * Matrix.diagonal ![γp z, γm z] := by
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![s2, -s2]]
    have hP0 : delayJacobian 1 W τ H 1 ϕ 0 * P = P * Matrix.diagonal ![s2, -s2] := by
      ext i j; revert i j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · rw [Fin.forall_fin_two]; constructor <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hJ0_eval, W, P,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero,
            ite_true, ite_false, mul_zero, add_zero, zero_add, mul_one, one_mul,
            Complex.ofReal_zero, Complex.ofReal_one]
      · rw [Fin.forall_fin_two]; constructor <;>
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hJ0_eval, W, P,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero,
            ite_true, ite_false, mul_zero, add_zero, zero_add, mul_one, Complex.ofReal_zero,
            Complex.ofReal_ofNat]
          rw [← hs2_sq]; ring
    refine ⟨P, ?_, fun z ↦ ?_⟩
    · have hdet : P.det = -2 * s2 := by
        rw [Matrix.det_fin_two]; simp only [P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      have hs2_ne : s2 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact (by rw [hdet]; exact mul_ne_zero (by norm_num) hs2_ne : P.det ≠ 0).isUnit
    · rw [hJ_smul z, Matrix.smul_mul, hP0, ← Matrix.mul_smul]
      congr 1; ext i j; revert i j; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> constructor <;>
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, γp, γm, zero_ne_one,
          one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] <;>
        ring
  have hk0 : rowSumZero 1 W τ H 1 ϕ 0 = 1 := by
    rw [rowSumZero_def, Fin.sum_univ_two, hlag, hlag, hH_deriv, hW00, hW01]; norm_num
  have hk1 : rowSumZero 1 W τ H 1 ϕ 1 = 2 := by
    rw [rowSumZero_def, Fin.sum_univ_two, hlag, hlag, hH_deriv, hW10, hW11]; norm_num
  have hcharDet : ∀ z : ℂ,
      charDet 1 W τ H 1 ϕ z = (z + 1) * (z + 2) - 2 * Complex.exp (-4 * Real.pi * z) := fun z ↦ by
    have hH_d : deriv H (-2 * Real.pi) = 1 := hH_deriv
    have hc00 : charMatrix 1 W τ H 1 ϕ z 0 0 = z + 1 := by
      simp only [charMatrix_apply, ite_true, hk0, delayJacobian_apply, hlag, hH_d, hW00]; norm_num
    have hc11 : charMatrix 1 W τ H 1 ϕ z 1 1 = z + 2 := by
      simp only [charMatrix_apply, ite_true, hk1, delayJacobian_apply, hlag, hH_d, hW11]; norm_num
    have hc01 : charMatrix 1 W τ H 1 ϕ z 0 1 = -Complex.exp (-2 * Real.pi * z) := by
      simp only [charMatrix_apply, zero_ne_one, ite_false, delayJacobian_apply, hlag, hH_d, hW01,
        hτe 0 1 z]; norm_num
    have hc10 : charMatrix 1 W τ H 1 ϕ z 1 0 = -2 * Complex.exp (-2 * Real.pi * z) := by
      simp only [charMatrix_apply, one_ne_zero, ite_false, delayJacobian_apply, hlag, hH_d, hW10,
        hτe 1 0 z]; norm_num
    have hexp4 : Complex.exp (-2 * Real.pi * z) * Complex.exp (-2 * Real.pi * z) =
        Complex.exp (-4 * Real.pi * z) := by rw [← Complex.exp_add]; congr 1; ring
    rw [charDet_def, Matrix.det_fin_two, hc00, hc11, hc01, hc10]; linear_combination -2 * hexp4
  have hdet0 : charDet 1 W τ H 1 ϕ 0 = 0 := by
    rw [hcharDet 0]; simp only [zero_add, mul_zero, Complex.exp_zero]; norm_num
  have hstab : ∀ z : ℂ, z ≠ 0 → charDet 1 W τ H 1 ϕ z = 0 → z.re < 0 := by
    intro z hzne hdetz; by_contra hre_ge; push Not at hre_ge
    rw [hcharDet z, sub_eq_zero] at hdetz
    have hnorm := congrArg norm hdetz
    rw [Complex.norm_mul, Complex.norm_mul, show ‖(2 : ℂ)‖ = 2 from by simp,
      Complex.norm_exp] at hnorm
    have hexp_le : Real.exp ((-4 * (Real.pi : ℂ) * z).re) ≤ 1 := by
      rw [Real.exp_le_one_iff,
        show (-4 * (Real.pi : ℂ) * z) = ((-4 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
        Complex.re_ofReal_mul]
      nlinarith [Real.pi_pos]
    have h1 : 1 ≤ ‖z + 1‖ :=
      (by simp only [Complex.add_re, Complex.one_re]; linarith : (1 : ℝ) ≤ (z + 1).re).trans
        (Complex.re_le_norm (z + 1))
    have h2 : 2 ≤ ‖z + 2‖ :=
      (by simp only [Complex.add_re, Complex.re_ofNat]; linarith : (2 : ℝ) ≤ (z + 2).re).trans
        (Complex.re_le_norm (z + 2))
    have hle1 : ‖z + ((1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.ofReal_one]; nlinarith [norm_nonneg (z + 1), norm_nonneg (z + 2)]
    exact hzne (eq_zero_of_add_ofReal_norm_le one_pos hre_ge hle1)
  have hm_prod : ∀ γ z : ℂ,
      modeRowProd (rowSumZero 1 W τ H 1 ϕ) γ z = (z - γ + 1) * (z - γ + 2) := fun γ z ↦ by
    rw [modeRowProd_def, Fin.prod_univ_two, hk0, hk1]; norm_num
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp0 : modeRowProd (rowSumZero 1 W τ H 1 ϕ) (γp 0) 0 ≠ 0 := by
    rw [hm_prod]; simp only [γp, mul_zero, Complex.exp_zero, mul_one, zero_sub]
    norm_cast; nlinarith
  have hm0 : modeRowProd (rowSumZero 1 W τ H 1 ϕ) (γm 0) 0 ≠ 0 := by
    rw [hm_prod]; simp only [γm, mul_zero, Complex.exp_zero, mul_one, sub_neg_eq_add, zero_add]
    norm_cast; nlinarith [Real.sqrt_nonneg 2]
  have hpos_root : ∃ x : ℝ, 0 < x ∧
      modeRowProd (rowSumZero 1 W τ H 1 ϕ) (γp (x : ℂ)) (x : ℂ) = 0 := by
    let g : ℝ → ℝ := fun x ↦ x + 1 - Real.sqrt 2 * Real.exp (-2 * Real.pi * x)
    have hg0 : g 0 < 0 := by simp only [g, mul_zero, Real.exp_zero, mul_one, zero_add]; linarith
    have hg1 : 0 < g 1 := by
      have hexp1 : Real.exp (-2 * Real.pi * 1) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
      have hmul : Real.sqrt 2 * Real.exp (-2 * Real.pi * 1) < 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (-2 * Real.pi * 1)]
      simp only [g]; linarith
    obtain ⟨x, hxpos, hxg⟩ :=
      exists_pos_root_of_continuous_neg_pos le_rfl zero_le_one (by fun_prop) hg0 hg1
    refine ⟨x, hxpos, ?_⟩; rw [hm_prod]
    have hfac : (x : ℂ) - γp (x : ℂ) + 1 = 0 := by
      simp only [γp]
      rw [show (-2 * (Real.pi : ℂ) * (x : ℂ)) = -(x : ℂ) * ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; ring, cexp_neg_ofReal_mul]
      exact_mod_cast (by
        rw [show (-x * (2 * Real.pi) : ℝ) = -2 * Real.pi * x by ring]
        dsimp only [g] at hxg; linarith :
        x - Real.sqrt 2 * Real.exp (-x * (2 * Real.pi)) + 1 = 0)
    rw [hfac, zero_mul]
  exact ⟨hlock, hJ_smul, hP, hdet0, hstab, hp0, hm0, hpos_root⟩

end CommonEigenspace

/-! ### Symmetric two-oscillator network and Appendix B.1 parametric plotting -/

section TwoNode

/-- Coupling weight matrix $W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of a
symmetrically coupled two-oscillator network without self-coupling. -/
def twoNodeWeight : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1

theorem twoNodeWeight_def (i j : Fin 2) : twoNodeWeight i j = if i = j then 0 else 1 := by rfl

@[simp]
theorem twoNodeWeight_apply (i j : Fin 2) : twoNodeWeight i j = if i = j then 0 else 1 := by rfl

/-- Delay matrix $\tau_{12} = \tau_{21} = \tau$ (and $0$ on the diagonal) of a symmetric
two-oscillator network with interaction delay $\tau$. -/
def twoNodeDelay (τ : ℝ) : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else τ

theorem twoNodeDelay_def (τ : ℝ) (i j : Fin 2) :
    twoNodeDelay τ i j = if i = j then 0 else τ := by rfl

@[simp]
theorem twoNodeDelay_apply (τ : ℝ) (i j : Fin 2) :
    twoNodeDelay τ i j = if i = j then 0 else τ := by rfl

/-- Phase-locked state predicate for a symmetric two-oscillator network with emergent frequency
$\Omega$ and phase difference $\psi = \phi_2 - \phi_1$:
$\Omega = \omega + \sigma H(\psi - \Omega \tau)$ and
$\Omega = \omega + \sigma H(-\psi - \Omega \tau)$. -/
def IsTwoNodePhaseLocked (ω σ τ : ℝ) (H : ℝ → ℝ) (Ω ψ : ℝ) : Prop :=
  Ω = ω + σ * H (ψ - Ω * τ) ∧ Ω = ω + σ * H (-ψ - Ω * τ)

theorem isTwoNodePhaseLocked_def (ω σ τ : ℝ) (H : ℝ → ℝ) (Ω ψ : ℝ) :
    IsTwoNodePhaseLocked ω σ τ H Ω ψ =
      (Ω = ω + σ * H (ψ - Ω * τ) ∧ Ω = ω + σ * H (-ψ - Ω * τ)) := by rfl

@[simp]
theorem isTwoNodePhaseLocked_iff (ω σ τ : ℝ) (H : ℝ → ℝ) (Ω ψ : ℝ) :
    IsTwoNodePhaseLocked ω σ τ H Ω ψ ↔
      Ω = ω + σ * H (ψ - Ω * τ) ∧ Ω = ω + σ * H (-ψ - Ω * τ) := Iff.rfl

/-- Equivalence between `Papers.arxiv_2609_08619.IsPhaseLockedState` on the symmetric
two-oscillator
network and `Papers.arxiv_2609_08619.IsTwoNodePhaseLocked` for $\psi = \phi_1 - \phi_0$. -/
theorem isPhaseLockedState_twoNode_iff
    (ω σ τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : Fin 2 → ℝ) :
    IsPhaseLockedState ω σ twoNodeWeight (twoNodeDelay τ) H Ω ϕ ↔
      IsTwoNodePhaseLocked ω σ τ H Ω (ϕ 1 - ϕ 0) := by
  rw [isPhaseLockedState_iff, Fin.forall_fin_two, isTwoNodePhaseLocked_iff]
  simp only [Fin.sum_univ_two, twoNodeWeight_apply, twoNodeDelay_apply, ite_true, ite_false,
    zero_ne_one, one_ne_zero, zero_mul, one_mul, zero_add, add_zero]
  rw [show ϕ 0 - ϕ 1 - Ω * τ = -(ϕ 1 - ϕ 0) - Ω * τ by ring]

/-- Delay reappearance: for a $2\pi$-periodic interaction function $H$ and $\Omega \neq 0$, a
two-oscillator phase-locked solution at delay $\tau$ reappears at $\tau + 2\pi n / \Omega$. -/
theorem IsTwoNodePhaseLocked.shift_delay
    {ω σ τ : ℝ} {H : ℝ → ℝ} {Ω ψ : ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (hΩ : Ω ≠ 0)
    (h : IsTwoNodePhaseLocked ω σ τ H Ω ψ) (n : ℤ) :
    IsTwoNodePhaseLocked ω σ (τ + 2 * Real.pi * (n : ℝ) / Ω) H Ω ψ := by
  rw [isTwoNodePhaseLocked_iff] at h ⊢
  rw [show ψ - Ω * (τ + 2 * Real.pi * (n : ℝ) / Ω) = (ψ - Ω * τ) - (n : ℝ) * (2 * Real.pi) by
    field_simp [hΩ]; ring, hH.sub_int_mul_eq n,
    show -ψ - Ω * (τ + 2 * Real.pi * (n : ℝ) / Ω) = (-ψ - Ω * τ) - (n : ℝ) * (2 * Real.pi) by
    field_simp [hΩ]; ring, hH.sub_int_mul_eq n]
  exact h

/-- Reflection symmetry $\psi \mapsto -\psi$ of two-oscillator phase-locked states. -/
theorem IsTwoNodePhaseLocked.neg_psi (ω σ τ : ℝ) (H : ℝ → ℝ) (Ω ψ : ℝ) :
    IsTwoNodePhaseLocked ω σ τ H Ω (-ψ) ↔ IsTwoNodePhaseLocked ω σ τ H Ω ψ := by
  simp only [isTwoNodePhaseLocked_iff, neg_neg, and_comm]

/-- Single-equation reduction for synchronous ($\psi = 0$) two-oscillator phase-locked states. -/
theorem isTwoNodePhaseLocked_zero_iff (ω σ τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ) :
    IsTwoNodePhaseLocked ω σ τ H Ω 0 ↔ Ω = ω + σ * H (-Ω * τ) := by
  simp only [isTwoNodePhaseLocked_iff, zero_sub, neg_zero, neg_mul, and_self]

/-- Single-equation reduction for anti-synchronous ($\psi = \pi$) two-oscillator phase-locked
states when $H$ is $2\pi$-periodic. -/
theorem isTwoNodePhaseLocked_pi_iff
    (ω σ τ : ℝ) {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi)) (Ω : ℝ) :
    IsTwoNodePhaseLocked ω σ τ H Ω Real.pi ↔ Ω = ω + σ * H (Real.pi - Ω * τ) := by
  have hper : H (-Real.pi - Ω * τ) = H (Real.pi - Ω * τ) := by
    rw [show Real.pi - Ω * τ = (-Real.pi - Ω * τ) + 2 * Real.pi by ring, hH]
  simp only [isTwoNodePhaseLocked_iff, hper, and_self]

/-- Effective coupling slope $\beta = \sigma H'(\psi - \Omega \tau)$ governing linear stability of
synchronous ($\psi = 0$) and anti-synchronous ($\psi = \pi$) two-oscillator states. -/
noncomputable def twoNodeBeta (σ : ℝ) (H : ℝ → ℝ) (Ω τ ψ : ℝ) : ℝ := σ * deriv H (ψ - Ω * τ)

theorem twoNodeBeta_def (σ : ℝ) (H : ℝ → ℝ) (Ω τ ψ : ℝ) :
    twoNodeBeta σ H Ω τ ψ = σ * deriv H (ψ - Ω * τ) := by rfl

/-- Symmetric mode characteristic function
$\mathcal{E}_+(z) = z + \beta (1 + \mathrm{e}^{-z\tau})$ of a two-oscillator network. -/
noncomputable def twoNodeCharPlus (β τ : ℝ) (z : ℂ) : ℂ :=
  z + (β : ℂ) * (1 + Complex.exp (-z * (τ : ℂ)))

theorem twoNodeCharPlus_def (β τ : ℝ) (z : ℂ) :
    twoNodeCharPlus β τ z = z + (β : ℂ) * (1 + Complex.exp (-z * (τ : ℂ))) := by rfl

/-- Antisymmetric (phase-shift) mode characteristic function
$\mathcal{E}_-(z) = z + \beta (1 - \mathrm{e}^{-z\tau})$ of a two-oscillator network. -/
noncomputable def twoNodeCharMinus (β τ : ℝ) (z : ℂ) : ℂ :=
  z + (β : ℂ) * (1 - Complex.exp (-z * (τ : ℂ)))

theorem twoNodeCharMinus_def (β τ : ℝ) (z : ℂ) :
    twoNodeCharMinus β τ z = z + (β : ℂ) * (1 - Complex.exp (-z * (τ : ℂ))) := by rfl

/-- Exact $2 \times 2$ characteristic determinant factorization for synchronous ($\psi = 0$) and
anti-synchronous ($\psi = \pi$) two-oscillator states with $2\pi$-periodic $H$:
$\mathcal{E}(z) = \mathcal{E}_+(\beta, \tau, z)\,\mathcal{E}_-(\beta, \tau, z)$. -/
theorem charDet_twoNode_sync_or_antisync
    (σ τ : ℝ) {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi))
    (Ω : ℝ) {ψ : ℝ} (hψ : ψ = 0 ∨ ψ = Real.pi) (z : ℂ) :
    charDet σ twoNodeWeight (twoNodeDelay τ) H Ω ![0, ψ] z =
      twoNodeCharPlus (twoNodeBeta σ H Ω τ ψ) τ z *
        twoNodeCharMinus (twoNodeBeta σ H Ω τ ψ) τ z := by
  have hd_eq : deriv H (-ψ - Ω * τ) = deriv H (ψ - Ω * τ) := by
    rcases hψ with rfl | rfl
    · rw [neg_zero]
    · rw [show Real.pi - Ω * τ = (-Real.pi - Ω * τ) + 2 * Real.pi by ring, deriv_periodic hH]
  have hl01 : phaseLagMatrix (twoNodeDelay τ) Ω ![0, ψ] 0 1 = ψ - Ω * τ := by
    simp only [phaseLagMatrix_apply, twoNodeDelay_apply, zero_ne_one, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hl10 : phaseLagMatrix (twoNodeDelay τ) Ω ![0, ψ] 1 0 = -ψ - Ω * τ := by
    simp only [phaseLagMatrix_apply, twoNodeDelay_apply, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hr0 : rowSumZero σ twoNodeWeight (twoNodeDelay τ) H Ω ![0, ψ] 0 =
      twoNodeBeta σ H Ω τ ψ := by
    simp only [rowSumZero_def, Fin.sum_univ_two, twoNodeBeta_def, twoNodeWeight_apply, ite_true,
      ite_false, zero_ne_one, hl01]; ring
  have hr1 : rowSumZero σ twoNodeWeight (twoNodeDelay τ) H Ω ![0, ψ] 1 =
      twoNodeBeta σ H Ω τ ψ := by
    simp only [rowSumZero_def, Fin.sum_univ_two, twoNodeBeta_def, twoNodeWeight_apply, ite_true,
      ite_false, one_ne_zero, hl10, hd_eq]; ring
  rw [charDet_def, Matrix.det_fin_two, twoNodeCharPlus_def, twoNodeCharMinus_def]
  simp only [charMatrix_apply, hr0, hr1, delayJacobian_apply, twoNodeWeight_apply,
    twoNodeDelay_apply, hl01, hl10, hd_eq, twoNodeBeta_def, zero_ne_one, one_ne_zero, ite_true,
    ite_false, mul_zero, zero_mul, Complex.ofReal_zero, zero_sub, mul_one, sub_zero]
  ring

/-- Imaginary-axis real/imaginary balance equations for
`Papers.arxiv_2609_08619.twoNodeCharPlus`:
$\mathcal{E}_+(i\varpi) = 0$ iff $\beta(1 + \cos(\varpi\tau)) = 0$ and
$\varpi - \beta\sin(\varpi\tau) = 0$. -/
theorem twoNodeCharPlus_ofReal_mul_I_eq_zero_iff_real_imag (β τ ϖ : ℝ) :
    twoNodeCharPlus β τ ((ϖ : ℂ) * Complex.I) = 0 ↔
      β * (1 + Real.cos (ϖ * τ)) = 0 ∧ ϖ - β * Real.sin (ϖ * τ) = 0 := by
  rw [twoNodeCharPlus_def,
    show -((ϖ : ℂ) * Complex.I) * (τ : ℂ) = -((ϖ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    cexp_neg_ofReal_mul_I]
  simpa only [Complex.ofReal_one, one_mul] using twoNodeChar_imag_iff β τ ϖ 1

/-- Imaginary-axis real/imaginary balance equations for
`Papers.arxiv_2609_08619.twoNodeCharMinus`:
$\mathcal{E}_-(i\varpi) = 0$ iff $\beta(1 - \cos(\varpi\tau)) = 0$ and
$\varpi + \beta\sin(\varpi\tau) = 0$. -/
theorem twoNodeCharMinus_ofReal_mul_I_eq_zero_iff_real_imag (β τ ϖ : ℝ) :
    twoNodeCharMinus β τ ((ϖ : ℂ) * Complex.I) = 0 ↔
      β * (1 - Real.cos (ϖ * τ)) = 0 ∧ ϖ + β * Real.sin (ϖ * τ) = 0 := by
  rw [twoNodeCharMinus_def,
    show -((ϖ : ℂ) * Complex.I) * (τ : ℂ) = -((ϖ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    cexp_neg_ofReal_mul_I]
  have heq : (ϖ : ℂ) * Complex.I + (β : ℂ) *
      (1 - ((Real.cos (ϖ * τ) : ℂ) - (Real.sin (ϖ * τ) : ℂ) * Complex.I)) =
      (ϖ : ℂ) * Complex.I + (β : ℂ) *
      (1 + ((-1 : ℝ) : ℂ) * ((Real.cos (ϖ * τ) : ℂ) - (Real.sin (ϖ * τ) : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [heq, twoNodeChar_imag_iff β τ ϖ (-1)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Absence of dynamic instabilities for `Papers.arxiv_2609_08619.twoNodeCharPlus`: when
$\beta \neq 0$,
$\mathcal{E}_+(i\varpi) = 0$ has no real solutions $\varpi \in \mathbb{R}$. -/
theorem twoNodeCharPlus_ofReal_mul_I_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (τ ϖ : ℝ) :
    twoNodeCharPlus β τ ((ϖ : ℂ) * Complex.I) = 0 ↔ False := by
  rw [twoNodeCharPlus_ofReal_mul_I_eq_zero_iff_real_imag]
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, False.elim⟩
  have hcos : Real.cos (ϖ * τ) = -1 := by
    rcases mul_eq_zero.mp hre with rfl | h
    · exact absurd rfl hβ
    · linarith
  have hsin : Real.sin (ϖ * τ) = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq (ϖ * τ)])
  have hϖ : ϖ = 0 := by rw [hsin, mul_zero, sub_zero] at him; exact him
  rw [hϖ, zero_mul, Real.cos_zero] at hcos; norm_num at hcos

/-- Absence of dynamic instabilities for `Papers.arxiv_2609_08619.twoNodeCharMinus`: when
$\beta \neq 0$,
$\mathcal{E}_-(i\varpi) = 0$ holds if and only if $\varpi = 0$. -/
theorem twoNodeCharMinus_ofReal_mul_I_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (τ ϖ : ℝ) :
    twoNodeCharMinus β τ ((ϖ : ℂ) * Complex.I) = 0 ↔ ϖ = 0 := by
  rw [twoNodeCharMinus_ofReal_mul_I_eq_zero_iff_real_imag]
  constructor
  · rintro ⟨hre, him⟩
    have hcos : Real.cos (ϖ * τ) = 1 := by
      rcases mul_eq_zero.mp hre with rfl | h
      · exact absurd rfl hβ
      · linarith
    have hsin : Real.sin (ϖ * τ) = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq (ϖ * τ)])
    rw [hsin, mul_zero, add_zero] at him; exact him
  · intro hϖ; rw [hϖ, zero_mul, Real.cos_zero, Real.sin_zero]; norm_num

@[simp]
theorem twoNodeCharPlus_zero (β τ : ℝ) : twoNodeCharPlus β τ 0 = 2 * (β : ℂ) := by
  rw [twoNodeCharPlus_def]; simp only [neg_zero, zero_mul, Complex.exp_zero, zero_add]; ring

@[simp]
theorem twoNodeCharMinus_zero (β τ : ℝ) : twoNodeCharMinus β τ 0 = 0 := by
  rw [twoNodeCharMinus_def]; simp only [neg_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero,
    add_zero]

/-- Derivative of `Papers.arxiv_2609_08619.twoNodeCharPlus` at any $z \in \mathbb{C}$. -/
theorem hasDerivAt_twoNodeCharPlus (β τ : ℝ) (z : ℂ) :
    HasDerivAt (twoNodeCharPlus β τ)
      (1 - ((β * τ : ℝ) : ℂ) * Complex.exp (-z * (τ : ℂ))) z := by
  change HasDerivAt (fun w : ℂ ↦ w + (β : ℂ) * (1 + Complex.exp (-w * (τ : ℂ)))) _ z
  have hexp := (((((hasDerivAt_id' z).fun_neg).mul_const (τ : ℂ)).cexp).const_add 1).const_mul
    (β : ℂ)
  refine ((hasDerivAt_id' z).fun_add hexp).congr_deriv ?_
  push_cast; ring

/-- Derivative of `Papers.arxiv_2609_08619.twoNodeCharMinus` at any $z \in \mathbb{C}$. -/
theorem hasDerivAt_twoNodeCharMinus (β τ : ℝ) (z : ℂ) :
    HasDerivAt (twoNodeCharMinus β τ)
      (1 + ((β * τ : ℝ) : ℂ) * Complex.exp (-z * (τ : ℂ))) z := by
  change HasDerivAt (fun w : ℂ ↦ w + (β : ℂ) * (1 - Complex.exp (-w * (τ : ℂ)))) _ z
  have hexp := ((hasDerivAt_const z (1 : ℂ)).fun_sub
    (((hasDerivAt_id' z).fun_neg).mul_const (τ : ℂ)).cexp).const_mul (β : ℂ)
  refine ((hasDerivAt_id' z).fun_add hexp).congr_deriv ?_
  push_cast; ring

/-- Derivative of `Papers.arxiv_2609_08619.twoNodeCharPlus` at $z = 0$:
$\mathcal{E}_+'(0) = 1 - \beta\tau$. -/
theorem hasDerivAt_twoNodeCharPlus_zero (β τ : ℝ) :
    HasDerivAt (twoNodeCharPlus β τ) (1 - ((β * τ : ℝ) : ℂ)) 0 := by
  simpa only [neg_zero, zero_mul, Complex.exp_zero, mul_one] using
    hasDerivAt_twoNodeCharPlus β τ 0

/-- Derivative of `Papers.arxiv_2609_08619.twoNodeCharMinus` at $z = 0$:
$\mathcal{E}_-'(0) = 1 + \beta\tau$. -/
theorem hasDerivAt_twoNodeCharMinus_zero (β τ : ℝ) :
    HasDerivAt (twoNodeCharMinus β τ) (1 + ((β * τ : ℝ) : ℂ)) 0 := by
  simpa only [neg_zero, zero_mul, Complex.exp_zero, mul_one] using
    hasDerivAt_twoNodeCharMinus β τ 0

/-- Real-axis ordering $0 < \mathcal{E}_-(x) < \mathcal{E}_+(x)$ for $\beta > 0$, $\tau \ge 0$,
and $x > 0$. -/
theorem twoNodeCharMinus_re_lt_twoNodeCharPlus_re
    {β τ x : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hx : 0 < x) :
    0 < (twoNodeCharMinus β τ (x : ℂ)).re ∧
      (twoNodeCharMinus β τ (x : ℂ)).re < (twoNodeCharPlus β τ (x : ℂ)).re := by
  rw [twoNodeCharMinus_def, twoNodeCharPlus_def, cexp_neg_ofReal_mul]
  have hm : (x + (β : ℂ) * (1 - ((Real.exp (-x * τ) : ℝ) : ℂ))).re =
      x + β * (1 - Real.exp (-x * τ)) := by norm_cast
  have hp : (x + (β : ℂ) * (1 + ((Real.exp (-x * τ) : ℝ) : ℂ))).re =
      x + β * (1 + Real.exp (-x * τ)) := by norm_cast
  rw [hm, hp]
  have hexp_pos : 0 < Real.exp (-x * τ) := Real.exp_pos _
  have hexp_le : Real.exp (-x * τ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Full complex linear stability for $\beta > 0$ and $\tau \ge 0$: every root of
$\mathcal{E}_+(z) = 0$ satisfies $\mathrm{Re}(z) < 0$, every non-zero root of
$\mathcal{E}_-(z) = 0$ satisfies $\mathrm{Re}(z) < 0$, and $z = 0$ is a simple root of
$\mathcal{E}_-$. -/
theorem twoNode_linearly_stable_of_beta_pos
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) :
    (∀ z : ℂ, twoNodeCharPlus β τ z = 0 → z.re < 0) ∧
    (∀ z : ℂ, twoNodeCharMinus β τ z = 0 → z ≠ 0 → z.re < 0) ∧
    deriv (twoNodeCharMinus β τ) 0 ≠ 0 := by
  have hz0_of_norm : ∀ z : ℂ,
      ‖z + (β : ℂ)‖ = ‖(β : ℂ) * Complex.exp (-z * (τ : ℂ))‖ → 0 ≤ z.re → z = 0 := by
    intro z hnorm hre
    rw [norm_mul, Complex.norm_of_nonneg hβ.le, Complex.norm_exp,
      show (-z * (τ : ℂ)).re = -z.re * τ by
        rw [show (-z * (τ : ℂ)) = ((τ : ℝ) : ℂ) * (-z) by ring, Complex.re_ofReal_mul,
          Complex.neg_re]; ring] at hnorm
    have hexp_le : Real.exp (-z.re * τ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    exact eq_zero_of_add_ofReal_norm_le hβ hre (by rw [hnorm]; nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; by_contra hre; push Not at hre
    rw [twoNodeCharPlus_def] at hz
    have heq : z + (β : ℂ) = -((β : ℂ) * Complex.exp (-z * (τ : ℂ))) := by linear_combination hz
    have hz0 := hz0_of_norm z (by rw [heq, norm_neg]) hre
    rw [hz0, zero_add, neg_zero, zero_mul, Complex.exp_zero, mul_one] at heq
    have h2β : (2 * β : ℝ) = 0 := by
      exact_mod_cast show (2 : ℂ) * (β : ℂ) = 0 by linear_combination heq
    linarith
  · intro z hz hne; by_contra hre; push Not at hre
    rw [twoNodeCharMinus_def] at hz
    have heq : z + (β : ℂ) = (β : ℂ) * Complex.exp (-z * (τ : ℂ)) := by linear_combination hz
    exact hne (hz0_of_norm z (congrArg norm heq) hre)
  · rw [(hasDerivAt_twoNodeCharMinus_zero β τ).deriv]
    exact_mod_cast (by nlinarith : 1 + β * τ ≠ 0)

/-- Linear stability of synchronous ($\psi = 0$) and anti-synchronous ($\psi = \pi$) states in
terms of `Papers.arxiv_2609_08619.charDet` when $\beta > 0$ and $\tau \ge 0$. -/
theorem twoNode_sync_or_antisync_charDet_re_neg_of_beta_pos
    {σ τ : ℝ} {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi))
    {Ω ψ : ℝ} (hψ : ψ = 0 ∨ ψ = Real.pi)
    (hβ : 0 < twoNodeBeta σ H Ω τ ψ) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, z ≠ 0 → charDet σ twoNodeWeight (twoNodeDelay τ) H Ω ![0, ψ] z = 0 → z.re < 0 := by
  intro z hzne hdet
  rw [charDet_twoNode_sync_or_antisync σ τ hH Ω hψ z, mul_eq_zero] at hdet
  have hstab := twoNode_linearly_stable_of_beta_pos hβ hτ
  rcases hdet with hp | hm
  · exact hstab.1 z hp
  · exact hstab.2.1 z hm hzne

/-- Linear instability for $\beta < 0$ and $\tau \ge 0$: there exists a strictly positive real
root $x > 0$ of $\mathcal{E}_+(x) = 0$. -/
theorem exists_pos_root_twoNodeCharPlus_of_beta_neg
    {β τ : ℝ} (hβ : β < 0) (hτ : 0 ≤ τ) :
    ∃ x : ℝ, 0 < x ∧ twoNodeCharPlus β τ (x : ℂ) = 0 := by
  let g : ℝ → ℝ := fun x ↦ x + β * (1 + Real.exp (-x * τ))
  have hg0 : g 0 < 0 := by simp only [g, neg_zero, zero_mul, Real.exp_zero, zero_add]; linarith
  have hx1_pos : 0 < 1 - 2 * β := by linarith
  have hg1 : 0 < g (1 - 2 * β) := by
    have hexp_le : Real.exp (-(1 - 2 * β) * τ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    simp only [g]; nlinarith
  obtain ⟨x, hxpos, hxg⟩ :=
    exists_pos_root_of_continuous_neg_pos le_rfl hx1_pos.le (by fun_prop) hg0 hg1
  exact ⟨x, hxpos, by rw [twoNodeCharPlus_def, cexp_neg_ofReal_mul]; exact_mod_cast hxg⟩

/-- Linear instability in terms of `Papers.arxiv_2609_08619.charDet` for synchronous
($\psi = 0$) and anti-synchronous ($\psi = \pi$) two-oscillator states when $\beta < 0$ and
$\tau \ge 0$: there exists a strictly positive real zero $x > 0$ of $\mathcal{E}(x) = 0$. -/
theorem twoNode_sync_or_antisync_charDet_pos_root_of_beta_neg
    {σ τ : ℝ} {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi))
    {Ω ψ : ℝ} (hψ : ψ = 0 ∨ ψ = Real.pi)
    (hβ : twoNodeBeta σ H Ω τ ψ < 0) (hτ : 0 ≤ τ) :
    ∃ x : ℝ, 0 < x ∧ charDet σ twoNodeWeight (twoNodeDelay τ) H Ω ![0, ψ] (x : ℂ) = 0 := by
  obtain ⟨x, hxpos, hxroot⟩ := exists_pos_root_twoNodeCharPlus_of_beta_neg hβ hτ
  refine ⟨x, hxpos, ?_⟩
  rw [charDet_twoNode_sync_or_antisync σ τ hH Ω hψ (x : ℂ), hxroot, zero_mul]

/-- Stationary-point bifurcation formula along a two-oscillator solution branch
$\Omega(\tau) = \omega + \sigma H(\psi - \Omega(\tau)\tau)$: when
$1 + \sigma H'(\psi - \Omega(\tau)\tau)\tau \neq 0$,
$\Omega'(\tau) = -\frac{\sigma H'(\psi - \Omega(\tau)\tau)\Omega(\tau)}
{1 + \sigma H'(\psi - \Omega(\tau)\tau)\tau}$, so for $\Omega(\tau) \neq 0$ stationary points
coincide with $\sigma H'(\psi - \Omega(\tau)\tau) = 0$. -/
theorem hasDerivAt_twoNode_emergentFreq_branch
    {ω σ ψ τ Ω' H' : ℝ} {H Ωbranch : ℝ → ℝ}
    (hbranch : ∀ t : ℝ, Ωbranch t = ω + σ * H (ψ - Ωbranch t * t))
    (hΩ : HasDerivAt Ωbranch Ω' τ) (hH : HasDerivAt H H' (ψ - Ωbranch τ * τ))
    (hdenom : 1 + (σ * H') * τ ≠ 0) :
    Ω' = -((σ * H') * Ωbranch τ) / (1 + (σ * H') * τ) ∧
      (Ωbranch τ ≠ 0 → (Ω' = 0 ↔ σ * H' = 0)) := by
  have harg : HasDerivAt (fun t : ℝ ↦ ψ - Ωbranch t * t) (0 - (Ω' * τ + Ωbranch τ * 1)) τ :=
    (hasDerivAt_const τ ψ).fun_sub (hΩ.mul (hasDerivAt_id' τ))
  have hrhs : HasDerivAt (fun t : ℝ ↦ ω + σ * H (ψ - Ωbranch t * t))
      (σ * (H' * (0 - (Ω' * τ + Ωbranch τ * 1)))) τ :=
    ((hH.comp τ harg).const_mul σ).const_add ω
  rw [show (fun t : ℝ ↦ ω + σ * H (ψ - Ωbranch t * t)) = Ωbranch from
    funext (fun t ↦ (hbranch t).symm)] at hrhs
  have hEq : Ω' = σ * (H' * (0 - (Ω' * τ + Ωbranch τ * 1))) := hΩ.unique hrhs
  have hform : Ω' = -((σ * H') * Ωbranch τ) / (1 + (σ * H') * τ) := by
    field_simp [hdenom]; linarith
  refine ⟨hform, fun hΩ0 ↦ ?_⟩
  rw [hform, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · exact (mul_eq_zero.mp (by linarith : (σ * H') * Ωbranch τ = 0)).resolve_right hΩ0
    · exact absurd hden hdenom
  · intro hslope; left; rw [hslope, zero_mul, neg_zero]

private lemma fig1_root_on {a b : ℝ} (hab : a ≤ b)
    (hfa : a - (1 + (1 / 10) * biharmonic 0 1 (-20 * a)) < 0)
    (hfb : 0 < b - (1 + (1 / 10) * biharmonic 0 1 (-20 * b))) :
    ∃ Ω ∈ Set.Icc a b, IsTwoNodePhaseLocked 1 (1 / 10) 20 (biharmonic 0 1) Ω 0 := by
  let f : ℝ → ℝ := fun Ω ↦ Ω - (1 + (1 / 10) * biharmonic 0 1 (-20 * Ω))
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuous_id.sub (continuous_const.add (continuous_const.mul
      (((contDiff_biharmonic 0 1 (n := 0)).continuous).comp
        (continuous_const.mul continuous_id))))).continuousOn
  obtain ⟨Ω, hΩmem, hΩf⟩ := intermediate_value_Icc hab hcont ⟨hfa.le, hfb.le⟩
  refine ⟨Ω, hΩmem, ?_⟩
  rw [isTwoNodePhaseLocked_zero_iff, show (-Ω * 20 : ℝ) = -20 * Ω by ring]
  dsimp only [f] at hΩf; linarith

private lemma fig1_interval1 :
    ∃ Ω ∈ Set.Icc (Real.pi / 4) ((5 * Real.pi + Real.arccos (3 / 5)) / 20),
      IsTwoNodePhaseLocked 1 (1 / 10) 20 (biharmonic 0 1) Ω 0 ∧
        0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 := by
  let a : ℝ := Real.pi / 4
  let δ : ℝ := Real.arccos (3 / 5)
  let b : ℝ := (5 * Real.pi + δ) / 20
  have hδ_pos : 0 < δ := by
    rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by norm_num) (by norm_num) le_rfl
  have hfa : a - (1 + (1 / 10) * biharmonic 0 1 (-20 * a)) < 0 := by
    have hs1 : Real.sin (-20 * a) = 0 := by
      rw [show -20 * a = Real.pi - (3 : ℕ) * (2 * Real.pi) by simp only [a]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_pi]
    have hs2 : Real.sin (2 * (-20 * a)) = 0 := by
      rw [show 2 * (-20 * a) = 0 - (5 : ℕ) * (2 * Real.pi) by simp only [a]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_zero]
    rw [biharmonic_def, sub_zero, one_mul, hs1, hs2]; dsimp only [a]; linarith [Real.pi_lt_d4]
  have hfb : 0 < b - (1 + (1 / 10) * biharmonic 0 1 (-20 * b)) := by
    have hb20 : 20 * b = 5 * Real.pi + δ := by simp only [b]; ring
    have hsinδ : Real.sin δ = 4 / 5 := by
      simp only [δ, Real.sin_arccos, show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    have hcosδ : Real.cos δ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs1 : Real.sin (-20 * b) = Real.sin δ := by
      rw [show -20 * b = -(5 * Real.pi + δ) by linarith, Real.sin_neg,
        show 5 * Real.pi + δ = (Real.pi + δ) - (-2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_periodic.sub_int_mul_eq, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
    have hs2 : Real.sin (2 * (-20 * b)) = -Real.sin (2 * δ) := by
      rw [show 2 * (-20 * b) = -(2 * δ - (-5 : ℤ) * (2 * Real.pi)) by push_cast; linarith,
        Real.sin_neg, Real.sin_periodic.sub_int_mul_eq]
    have hsin2δ : Real.sin (2 * δ) = 24 / 25 := by rw [Real.sin_two_mul, hsinδ, hcosδ]; norm_num
    have hpi4_lt_δ : Real.pi / 4 < δ := by
      have hcos_lt : (3 / 5 : ℝ) < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (6 / 5 : ℝ) ^ 2 < 2)]
      have harc := Real.arccos_lt_arccos (by norm_num) hcos_lt (Real.cos_le_one _)
      rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
    rw [biharmonic_def, sub_zero, one_mul, hs1, hs2, hsin2δ, hsinδ]
    dsimp only [b]; linarith [Real.pi_gt_d4]
  obtain ⟨Ω, hΩmem, hlock⟩ := fig1_root_on (by simp only [a, b]; linarith) hfa hfb
  have hβ_pos : 0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 := by
    let θ : ℝ := 20 * Ω - 5 * Real.pi
    have hθ_lo : 0 ≤ θ := by have h := hΩmem.1; dsimp only [θ, a] at *; linarith
    have hθ_hi : θ ≤ δ := by have h := hΩmem.2; dsimp only [θ, b] at *; linarith
    have hcos_ge : 3 / 5 ≤ Real.cos θ := by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi hθ_lo (Real.arccos_le_pi _) hθ_hi
      rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hc
    have hcos1 : Real.cos (-(Ω * 20)) = -Real.cos θ := by
      rw [show -(Ω * 20) = -((Real.pi + θ) - (-2 : ℤ) * (2 * Real.pi)) by
        simp only [θ]; push_cast; ring, Real.cos_neg, Real.cos_periodic.sub_int_mul_eq,
        Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
    have hcos2 : Real.cos (2 * -(Ω * 20)) = 2 * Real.cos θ ^ 2 - 1 := by
      rw [show 2 * -(Ω * 20) = -(2 * θ - (-5 : ℤ) * (2 * Real.pi)) by
        simp only [θ]; push_cast; ring, Real.cos_neg, Real.cos_periodic.sub_int_mul_eq,
        Real.cos_two_mul]
    rw [twoNodeBeta_def, zero_sub, deriv_biharmonic, sub_zero, hcos1, hcos2]; nlinarith
  exact ⟨Ω, hΩmem, hlock, hβ_pos⟩

private lemma fig1_interval2 :
    ∃ Ω ∈ Set.Icc (7 * Real.pi / 24) (37 * Real.pi / 120),
      IsTwoNodePhaseLocked 1 (1 / 10) 20 (biharmonic 0 1) Ω 0 ∧
        0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 := by
  let a : ℝ := 7 * Real.pi / 24
  let b : ℝ := 37 * Real.pi / 120
  have hfa : a - (1 + (1 / 10) * biharmonic 0 1 (-20 * a)) < 0 := by
    have hs1 : Real.sin (-20 * a) = 1 / 2 := by
      rw [show -20 * a = Real.pi / 6 - (3 : ℕ) * (2 * Real.pi) by simp only [a]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_pi_div_six]
    have hs2 : Real.sin (2 * (-20 * a)) = Real.sqrt 3 / 2 := by
      rw [show 2 * (-20 * a) = Real.pi / 3 - (6 : ℕ) * (2 * Real.pi) by simp only [a]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_pi_div_three]
    have hsqrt_gt1 : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [biharmonic_def, sub_zero, one_mul, hs1, hs2]; dsimp only [a]; linarith [Real.pi_lt_d4]
  have hfb : 0 < b - (1 + (1 / 10) * biharmonic 0 1 (-20 * b)) := by
    have hs1 : Real.sin (-20 * b) = -(1 / 2) := by
      rw [show -20 * b = -(Real.pi / 6) - (3 : ℕ) * (2 * Real.pi) by simp only [b]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_neg, Real.sin_pi_div_six]
    have hs2 : Real.sin (2 * (-20 * b)) = -(Real.sqrt 3 / 2) := by
      rw [show 2 * (-20 * b) = -(Real.pi / 3) - (6 : ℕ) * (2 * Real.pi) by simp only [b]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_neg, Real.sin_pi_div_three]
    have hsqrt_gt : 1.73 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [biharmonic_def, sub_zero, one_mul, hs1, hs2]; dsimp only [b]; linarith [Real.pi_gt_d4]
  obtain ⟨Ω, hΩmem, hlock⟩ := fig1_root_on (by simp only [a, b]; linarith [Real.pi_pos]) hfa hfb
  have hβ_pos : 0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 := by
    let θ : ℝ := 20 * Ω - 6 * Real.pi
    have hθ_abs : |θ| ≤ Real.pi / 6 := abs_le.mpr ⟨by
      have h1 := hΩmem.1; dsimp only [θ, a] at *; linarith, by
      have h2 := hΩmem.2; dsimp only [θ, b] at *; linarith⟩
    have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos θ := by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
        (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi) hθ_abs
      rwa [Real.cos_abs, Real.cos_pi_div_six] at hc
    have hcos1 : Real.cos (-(Ω * 20)) = Real.cos θ := by
      rw [show -(Ω * 20) = -(θ - (-3 : ℤ) * (2 * Real.pi)) by simp only [θ]; push_cast; ring,
        Real.cos_neg, Real.cos_periodic.sub_int_mul_eq]
    have hcos2 : Real.cos (2 * -(Ω * 20)) = 2 * Real.cos θ ^ 2 - 1 := by
      rw [show 2 * -(Ω * 20) = -(2 * θ - (-6 : ℤ) * (2 * Real.pi)) by
        simp only [θ]; push_cast; ring, Real.cos_neg, Real.cos_periodic.sub_int_mul_eq,
        Real.cos_two_mul]
    have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_lt2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hmul : 0 ≤ (4 * Real.sqrt 3 - 1) * (Real.cos θ - Real.sqrt 3 / 2) :=
      mul_nonneg (by nlinarith [Real.sqrt_nonneg 3]) (by linarith)
    rw [twoNodeBeta_def, zero_sub, deriv_biharmonic, sub_zero, hcos1, hcos2]
    nlinarith [sq_nonneg (Real.cos θ - Real.sqrt 3 / 2)]
  exact ⟨Ω, hΩmem, hlock, hβ_pos⟩

private lemma fig1_interval3 :
    ∃ Ω ∈ Set.Icc (27 * Real.pi / 80) (7 * Real.pi / 20),
      IsTwoNodePhaseLocked 1 (1 / 10) 20 (biharmonic 0 1) Ω 0 ∧
        0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 := by
  let a : ℝ := 27 * Real.pi / 80
  let b : ℝ := 7 * Real.pi / 20
  have hfa : a - (1 + (1 / 10) * biharmonic 0 1 (-20 * a)) < 0 := by
    have hs1 : Real.sin (-20 * a) = -(Real.sqrt 2 / 2) := by
      rw [show -20 * a = (Real.pi + Real.pi / 4) - (4 : ℕ) * (2 * Real.pi) by
        simp only [a]; ring, Real.sin_periodic.sub_nat_mul_eq, Real.sin_add, Real.sin_pi,
        Real.cos_pi, Real.sin_pi_div_four]; ring
    have hs2 : Real.sin (2 * (-20 * a)) = 1 := by
      rw [show 2 * (-20 * a) = Real.pi / 2 - (7 : ℕ) * (2 * Real.pi) by simp only [a]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_pi_div_two]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [biharmonic_def, sub_zero, one_mul, hs1, hs2]; dsimp only [a]; linarith [Real.pi_lt_d4]
  have hfb : 0 < b - (1 + (1 / 10) * biharmonic 0 1 (-20 * b)) := by
    have hs1 : Real.sin (-20 * b) = 0 := by
      rw [show -20 * b = Real.pi - (4 : ℕ) * (2 * Real.pi) by simp only [b]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_pi]
    have hs2 : Real.sin (2 * (-20 * b)) = 0 := by
      rw [show 2 * (-20 * b) = 0 - (7 : ℕ) * (2 * Real.pi) by simp only [b]; ring,
        Real.sin_periodic.sub_nat_mul_eq, Real.sin_zero]
    rw [biharmonic_def, sub_zero, one_mul, hs1, hs2]; dsimp only [b]; linarith [Real.pi_gt_d4]
  obtain ⟨Ω, hΩmem, hlock⟩ := fig1_root_on (by simp only [a, b]; linarith [Real.pi_pos]) hfa hfb
  have hβ_pos : 0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 := by
    let δ : ℝ := 7 * Real.pi - 20 * Ω
    have hδ_nonneg : 0 ≤ δ := by have h2 := hΩmem.2; dsimp only [δ, b] at *; linarith
    have hδ_le : δ ≤ Real.pi / 4 := by have h1 := hΩmem.1; dsimp only [δ, a] at *; linarith
    have hcos1_ge : Real.sqrt 2 / 2 ≤ Real.cos δ := by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi hδ_nonneg
        (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi) hδ_le
      rwa [Real.cos_pi_div_four] at hc
    have hcos2_ge : 0 ≤ Real.cos (2 * δ) := by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * δ)
        (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) (by linarith : 2 * δ ≤ Real.pi / 2)
      rwa [Real.cos_pi_div_two] at hc
    have hcos1 : Real.cos (-(Ω * 20)) = -Real.cos δ := by
      rw [show -(Ω * 20) = (Real.pi + δ) - (4 : ℕ) * (2 * Real.pi) by simp only [δ]; ring,
        Real.cos_periodic.sub_nat_mul_eq, Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
    have hcos2 : Real.cos (2 * -(Ω * 20)) = Real.cos (2 * δ) := by
      rw [show 2 * -(Ω * 20) = 2 * δ - (7 : ℕ) * (2 * Real.pi) by simp only [δ]; ring,
        Real.cos_periodic.sub_nat_mul_eq]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [twoNodeBeta_def, zero_sub, deriv_biharmonic, sub_zero, hcos1, hcos2]; linarith
  exact ⟨Ω, hΩmem, hlock, hβ_pos⟩

/-- Multistability witness for the symmetric two-oscillator network: at $\omega = 1$, $a = 0$,
$r = 1$, $\sigma = 1/10$, and $\tau = 20$, there exist at least three strictly ordered synchronous
emergent frequencies $\Omega_1 < \Omega_2 < \Omega_3$ solving
`Papers.arxiv_2609_08619.IsTwoNodePhaseLocked`, each with $\beta_k > 0$ and hence linearly
stable in the
sense that all non-zero characteristic roots lie in $\mathrm{Re}(z) < 0$. -/
theorem exists_three_stable_sync_twoNode_fig1 :
    ∃ Ω₁ Ω₂ Ω₃ : ℝ, Ω₁ < Ω₂ ∧ Ω₂ < Ω₃ ∧
      (∀ Ω ∈ ({Ω₁, Ω₂, Ω₃} : Set ℝ),
        IsTwoNodePhaseLocked 1 (1 / 10) 20 (biharmonic 0 1) Ω 0 ∧
        0 < twoNodeBeta (1 / 10) (biharmonic 0 1) Ω 20 0 ∧
        (∀ z : ℂ, z ≠ 0 →
          charDet (1 / 10) twoNodeWeight (twoNodeDelay 20) (biharmonic 0 1) Ω ![0, 0] z = 0 →
            z.re < 0)) := by
  obtain ⟨Ω₁, hΩ₁mem, hΩ₁lock, hΩ₁β⟩ := fig1_interval1
  obtain ⟨Ω₂, hΩ₂mem, hΩ₂lock, hΩ₂β⟩ := fig1_interval2
  obtain ⟨Ω₃, hΩ₃mem, hΩ₃lock, hΩ₃β⟩ := fig1_interval3
  have harc_lt : Real.arccos (3 / 5) < Real.pi / 3 := by
    have h := Real.arccos_lt_arccos (by norm_num) (by norm_num : (1 / 2 : ℝ) < 3 / 5) (by norm_num)
    have hpi3 : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rwa [hpi3] at h
  have h12 : Ω₁ < Ω₂ := by
    have h1 := hΩ₁mem.2; have h2 := hΩ₂mem.1; linarith [Real.pi_pos]
  have h23 : Ω₂ < Ω₃ := by
    have h2 := hΩ₂mem.2; have h3 := hΩ₃mem.1; linarith [Real.pi_pos]
  refine ⟨Ω₁, Ω₂, Ω₃, h12, h23, fun Ω hmem ↦ ?_⟩
  rcases hmem with rfl | rfl | rfl
  · exact ⟨hΩ₁lock, hΩ₁β, twoNode_sync_or_antisync_charDet_re_neg_of_beta_pos
      (periodic_biharmonic 0 1) (Or.inl rfl) hΩ₁β (by norm_num)⟩
  · exact ⟨hΩ₂lock, hΩ₂β, twoNode_sync_or_antisync_charDet_re_neg_of_beta_pos
      (periodic_biharmonic 0 1) (Or.inl rfl) hΩ₂β (by norm_num)⟩
  · exact ⟨hΩ₃lock, hΩ₃β, twoNode_sync_or_antisync_charDet_re_neg_of_beta_pos
      (periodic_biharmonic 0 1) (Or.inl rfl) hΩ₃β (by norm_num)⟩

/-- Parametric emergent frequency $\Omega(\eta) = \omega + \sigma H(\psi - \eta)$ for the
symmetric two-oscillator network with scaled delay parameter $\eta = \Omega \tau$. -/
def twoNodeParamFreq (ω σ : ℝ) (H : ℝ → ℝ) (η ψ : ℝ) : ℝ := ω + σ * H (ψ - η)

theorem twoNodeParamFreq_def (ω σ : ℝ) (H : ℝ → ℝ) (η ψ : ℝ) :
    twoNodeParamFreq ω σ H η ψ = ω + σ * H (ψ - η) := by rfl

/-- Parametric delay $\tau(\eta) = \eta / \Omega(\eta)$ for the symmetric two-oscillator
network. -/
noncomputable def twoNodeParamDelay (ω σ : ℝ) (H : ℝ → ℝ) (η ψ : ℝ) : ℝ :=
  η / twoNodeParamFreq ω σ H η ψ

theorem twoNodeParamDelay_def (ω σ : ℝ) (H : ℝ → ℝ) (η ψ : ℝ) :
    twoNodeParamDelay ω σ H η ψ = η / twoNodeParamFreq ω σ H η ψ := by rfl

/-- Parametric plotting equivalence for the symmetric two-oscillator network: for $\sigma \neq 0$
and $\Omega \neq 0$, `Papers.arxiv_2609_08619.IsTwoNodePhaseLocked ω σ τ H Ω ψ` holds if and
only if
there exists $\eta \in \mathbb{R}$ solving $H(\psi - \eta) - H(-\psi - \eta) = 0$ with
$\Omega(\eta) = \Omega \neq 0$ and $\tau(\eta) = \tau$. -/
theorem twoNode_parametric_iff
    {ω σ τ Ω ψ : ℝ} {H : ℝ → ℝ} (hσ : σ ≠ 0) (hΩ : Ω ≠ 0) :
    IsTwoNodePhaseLocked ω σ τ H Ω ψ ↔
      ∃ η : ℝ,
        H (ψ - η) - H (-ψ - η) = 0 ∧
        twoNodeParamFreq ω σ H η ψ = Ω ∧
        twoNodeParamFreq ω σ H η ψ ≠ 0 ∧
        twoNodeParamDelay ω σ H η ψ = τ := by
  constructor
  · intro h; rw [isTwoNodePhaseLocked_iff] at h
    refine ⟨Ω * τ, ?_, ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp (by linarith [h.1, h.2] :
        σ * (H (ψ - Ω * τ) - H (-ψ - Ω * τ)) = 0)).resolve_left hσ
    · rw [twoNodeParamFreq_def]; exact h.1.symm
    · rw [twoNodeParamFreq_def, ← h.1]; exact hΩ
    · rw [twoNodeParamDelay_def, twoNodeParamFreq_def, ← h.1]; exact mul_div_cancel_left₀ τ hΩ
  · rintro ⟨η, hdiff, hfreq, hne, hdel⟩
    have hη : η = Ω * τ := by
      rw [twoNodeParamDelay_def, div_eq_iff hne, hfreq] at hdel; linarith
    rw [isTwoNodePhaseLocked_iff]; rw [twoNodeParamFreq_def, hη] at hfreq
    rw [hη, sub_eq_zero] at hdiff
    exact ⟨hfreq.symm, by rw [← hdiff]; exact hfreq.symm⟩

end TwoNode

/-! ### Constant-row-sum networks and spectral stability -/

section ConstRowSum

/-- Constant-row-sum predicate $\sum_j W_{ij} = \Gamma$ for all nodes $i \in \iota$. -/
def HasConstRowSum {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (Γ : ℝ) : Prop :=
  ∀ i : ι, ∑ j : ι, W i j = Γ

theorem hasConstRowSum_def {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (Γ : ℝ) :
    HasConstRowSum W Γ = (∀ i : ι, ∑ j : ι, W i j = Γ) := by rfl

@[simp]
theorem hasConstRowSum_iff {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (Γ : ℝ) :
    HasConstRowSum W Γ ↔ ∀ i : ι, ∑ j : ι, W i j = Γ := Iff.rfl

/-- Synchronous emergent-frequency reduction under a uniform delay $\tau$ and constant row sum
$\Gamma$: on a nonempty network, `Papers.arxiv_2609_08619.IsPhaseLockedState` for $\phi = 0$
reduces to
$\Omega = \omega + \sigma \Gamma H(-\Omega\tau)$. -/
theorem isPhaseLockedState_const_of_hasConstRowSum
    {ω σ τ Ω Γ : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → ι → ℝ} (hW : HasConstRowSum W Γ) (H : ℝ → ℝ) :
    IsPhaseLockedState ω σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) ↔
      Ω = ω + σ * Γ * H (-Ω * τ) := by
  rw [isPhaseLockedState_iff]; rw [hasConstRowSum_iff] at hW
  have hsum : ∀ i : ι,
      ω + σ * ∑ j : ι, W i j * H ((0 : ℝ) - 0 - Ω * τ) = ω + σ * Γ * H (-Ω * τ) := fun i ↦ by
    rw [← Finset.sum_mul, hW i]; ring_nf
  simp_rw [hsum]; obtain ⟨i₀⟩ := ‹Nonempty ι›; exact ⟨fun h ↦ h i₀, fun h _ ↦ h⟩

/-- The all-ones vector $(1, \ldots, 1)$ is an eigenvector of $W$ with eigenvalue $\Gamma$
whenever
`Papers.arxiv_2609_08619.HasConstRowSum W Γ` holds. -/
theorem mulVec_ones_of_hasConstRowSum
    {ι : Type*} [Fintype ι] {W : ι → ι → ℝ} {Γ : ℝ} (hW : HasConstRowSum W Γ) :
    (Matrix.of W).mulVec (fun _ ↦ (1 : ℝ)) = fun _ ↦ Γ := by
  ext i; rw [hasConstRowSum_iff] at hW
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, hW i]

/-- Synchronous coupling slope $k = \sigma \Gamma H'(-\Omega \tau)$ for a constant-row-sum
network with uniform delay $\tau$. -/
noncomputable def rowSumCouplingSlope (σ Γ : ℝ) (H : ℝ → ℝ) (Ω τ : ℝ) : ℝ :=
  σ * Γ * deriv H (-Ω * τ)

theorem rowSumCouplingSlope_def (σ Γ : ℝ) (H : ℝ → ℝ) (Ω τ : ℝ) :
    rowSumCouplingSlope σ Γ H Ω τ = σ * Γ * deriv H (-Ω * τ) := by rfl

/-- Under `Papers.arxiv_2609_08619.HasConstRowSum W Γ` and uniform delay $\tau$, the
zero-frequency row
sum `Papers.arxiv_2609_08619.rowSumZero` at $\phi = 0$ equals
`Papers.arxiv_2609_08619.rowSumCouplingSlope`. -/
theorem rowSumZero_of_hasConstRowSum
    {σ Γ : ℝ} {ι : Type*} [Fintype ι] {W : ι → ι → ℝ} (hW : HasConstRowSum W Γ)
    (τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ) (i : ι) :
    rowSumZero σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) i = rowSumCouplingSlope σ Γ H Ω τ := by
  rw [rowSumZero_def, rowSumCouplingSlope_def]; rw [hasConstRowSum_iff] at hW
  have hlag : ∀ j : ι, phaseLagMatrix (fun _ _ ↦ τ) Ω (fun _ ↦ (0 : ℝ)) i j = -Ω * τ :=
    fun _ ↦ by rw [phaseLagMatrix_apply]; ring
  simp_rw [hlag]; rw [← Finset.sum_mul, ← Finset.mul_sum, hW i]

/-- Mode characteristic function
$\lambda + k [1 - (w_\mu / \Gamma)\,\mathrm{e}^{-\lambda \tau}]$ associated with an eigenvalue
$w_\mu$ of the coupling matrix $W$ in a constant-row-sum network. -/
noncomputable def rowSumModeChar (k Γ : ℝ) (wμ : ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  z + (k : ℂ) * (1 - (wμ / (Γ : ℂ)) * Complex.exp (-z * (τ : ℂ)))

theorem rowSumModeChar_def (k Γ : ℝ) (wμ : ℂ) (τ : ℝ) (z : ℂ) :
    rowSumModeChar k Γ wμ τ z =
      z + (k : ℂ) * (1 - (wμ / (Γ : ℂ)) * Complex.exp (-z * (τ : ℂ))) := by rfl

/-- At the all-ones eigenvalue $w_\mu = \Gamma$ ($\Gamma \neq 0$), $z = 0$ is always a zero of
`Papers.arxiv_2609_08619.rowSumModeChar`. -/
@[simp]
theorem rowSumModeChar_zero_of_ne_zero (k : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (τ : ℝ) :
    rowSumModeChar k Γ (Γ : ℂ) τ 0 = 0 := by
  rw [rowSumModeChar_def, div_self (Complex.ofReal_ne_zero.mpr hΓ)]
  simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, sub_self, mul_zero, add_zero]

/-- Stationary-point bifurcation formula along a synchronous solution branch
$\Omega(\tau) = \omega + \sigma \Gamma H(-\Omega(\tau)\tau)$ of a constant-row-sum network. -/
theorem hasDerivAt_rowSum_emergentFreq_branch
    {ω σ Γ τ Ω' H' : ℝ} {H Ωbranch : ℝ → ℝ}
    (hbranch : ∀ t : ℝ, Ωbranch t = ω + σ * Γ * H (-Ωbranch t * t))
    (hΩ : HasDerivAt Ωbranch Ω' τ) (hH : HasDerivAt H H' (-Ωbranch τ * τ))
    (hdenom : 1 + (σ * Γ * H') * τ ≠ 0) :
    Ω' = -((σ * Γ * H') * Ωbranch τ) / (1 + (σ * Γ * H') * τ) ∧
      (Ωbranch τ ≠ 0 → (Ω' = 0 ↔ σ * Γ * H' = 0)) := by
  have hbranch' : ∀ t : ℝ, Ωbranch t = ω + (σ * Γ) * H (0 - Ωbranch t * t) := fun t ↦ by
    rw [zero_sub, show -(Ωbranch t * t) = -Ωbranch t * t by ring]; exact hbranch t
  have hH' : HasDerivAt H H' (0 - Ωbranch τ * τ) := by
    rw [show (0 - Ωbranch τ * τ : ℝ) = -Ωbranch τ * τ by ring]; exact hH
  simpa only [mul_assoc] using hasDerivAt_twoNode_emergentFreq_branch hbranch' hΩ hH'
    (by simpa only [mul_assoc] using hdenom)

/-- Eigenvector action on `Papers.arxiv_2609_08619.charMatrix`: if
`Papers.arxiv_2609_08619.HasConstRowSum W Γ`
with $\Gamma \neq 0$ and $v$ is an eigenvector of `W` with eigenvalue $w_\mu \in \mathbb{C}$, then
`Papers.arxiv_2609_08619.charMatrix` acts on $v$ as scalar multiplication by
`Papers.arxiv_2609_08619.rowSumModeChar (rowSumCouplingSlope σ Γ H Ω τ) Γ wμ τ z`. -/
theorem charMatrix_mulVec_eq_rowSumModeChar_smul
    {σ Γ : ℝ} (hΓ : Γ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → ι → ℝ} (hW : HasConstRowSum W Γ) (τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ)
    {wμ : ℂ} {v : ι → ℂ}
    (hv : ((Matrix.of W).map Complex.ofReal).mulVec v = wμ • v) (z : ℂ) :
    Matrix.mulVec (charMatrix σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z) v =
      rowSumModeChar (rowSumCouplingSlope σ Γ H Ω τ) Γ wμ τ z • v := by
  have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  ext i
  rw [charMatrix_mulVec_apply, rowSumZero_of_hasConstRowSum hW τ H Ω i, rowSumModeChar_def,
    rowSumCouplingSlope_def, Pi.smul_apply, smul_eq_mul]
  have hvi : (∑ j : ι, (W i j : ℂ) * v j) = wμ * v i := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun hv i
  have hJsum : (∑ j : ι, delayJacobian σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z i j * v j) =
      ((σ * deriv H (-Ω * τ) : ℝ) : ℂ) * Complex.exp (-z * (τ : ℂ)) * (wμ * v i) := by
    have hterm : ∀ j : ι,
        delayJacobian σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z i j * v j =
          ((σ * deriv H (-Ω * τ) : ℝ) : ℂ) * Complex.exp (-z * (τ : ℂ)) *
            ((W i j : ℂ) * v j) := fun j ↦ by
      rw [delayJacobian_apply, phaseLagMatrix_apply, sub_self, zero_sub,
        show -(Ω * τ) = -Ω * τ by ring]
      push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, hvi]
  rw [hJsum]; push_cast; field_simp [hΓc]; ring

/-- Any eigenvalue $w_\mu$ of `W` whose `Papers.arxiv_2609_08619.rowSumModeChar` vanishes at $z$
yields
a zero of `Papers.arxiv_2609_08619.charDet` at $z$. -/
theorem charDet_eq_zero_of_eigenvalue_rowSumModeChar
    {σ Γ : ℝ} (hΓ : Γ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → ι → ℝ} (hW : HasConstRowSum W Γ) (τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ)
    {wμ z : ℂ} {v : ι → ℂ} (hvne : v ≠ 0)
    (hv : ((Matrix.of W).map Complex.ofReal).mulVec v = wμ • v)
    (hmode : rowSumModeChar (rowSumCouplingSlope σ Γ H Ω τ) Γ wμ τ z = 0) :
    charDet σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z = 0 := by
  refine (exists_ne_zero_mulVec_charMatrix_iff_charDet_eq_zero
    σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z).mp ⟨v, hvne, ?_⟩
  rw [charMatrix_mulVec_eq_rowSumModeChar_smul hΓ hW τ H Ω hv z, hmode, zero_smul]

/-- Exact spectral characterization for constant-row-sum networks ($\Gamma \neq 0$) with uniform
delay $\tau$: `Papers.arxiv_2609_08619.charDet` vanishes at $z$ if and only if there exists a
complex
eigenvalue $w_\mu$ of $W$ for which `Papers.arxiv_2609_08619.rowSumModeChar` vanishes at $z$. -/
theorem charDet_eq_zero_iff_exists_eigenvalue_rowSumModeChar
    {σ Γ : ℝ} (hΓ : Γ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → ι → ℝ} (hW : HasConstRowSum W Γ) (τ : ℝ) (H : ℝ → ℝ) (Ω : ℝ) (z : ℂ) :
    charDet σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z = 0 ↔
      ∃ (wμ : ℂ) (v : ι → ℂ),
        v ≠ 0 ∧ ((Matrix.of W).map Complex.ofReal).mulVec v = wμ • v ∧
          rowSumModeChar (rowSumCouplingSlope σ Γ H Ω τ) Γ wμ τ z = 0 := by
  constructor
  · intro hdet
    rw [← exists_ne_zero_mulVec_charMatrix_iff_charDet_eq_zero] at hdet
    obtain ⟨u, hune, hu⟩ := hdet
    have hne : Nonempty ι := by
      by_contra hempty; rw [not_nonempty_iff] at hempty; exact hune (Subsingleton.elim u 0)
    set s : ℝ := σ * deriv H (-Ω * τ)
    have hk_eq : rowSumCouplingSlope σ Γ H Ω τ = s * Γ := by
      rw [rowSumCouplingSlope_def]; dsimp only [s]; ring
    by_cases hsl : s = 0
    · have hzu : z • u = 0 := by
        ext i; have hi := congrFun hu i
        rw [charMatrix_mulVec_apply, rowSumZero_of_hasConstRowSum hW τ H Ω i, hk_eq] at hi
        have hsum0 : (∑ j : ι, delayJacobian σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z i j * u j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [delayJacobian_apply, phaseLagMatrix_apply, sub_self, zero_sub,
              show -(Ω * τ) = -Ω * τ by ring,
              show σ * W i j * deriv H (-Ω * τ) = W i j * s by dsimp only [s]; ring,
              hsl, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
        rw [hsum0, sub_zero, hsl, zero_mul, Complex.ofReal_zero, zero_mul, add_zero] at hi
        simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hi
      have hz0 : z = 0 := (smul_eq_zero.mp hzu).resolve_right hune
      have hones_ne : (fun _ : ι ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦
        let ⟨i₀⟩ := hne; one_ne_zero (congrFun h0 i₀)
      have hones_ev : ((Matrix.of W).map Complex.ofReal).mulVec (fun _ ↦ (1 : ℂ)) =
          (Γ : ℂ) • (fun _ ↦ (1 : ℂ)) := by
        ext i; have hi := congrFun (mulVec_ones_of_hasConstRowSum hW) i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, mul_one,
          Pi.smul_apply, smul_eq_mul] at hi ⊢
        exact_mod_cast hi
      exact ⟨(Γ : ℂ), (fun _ ↦ (1 : ℂ)), hones_ne, hones_ev,
        by rw [hz0, rowSumModeChar_zero_of_ne_zero _ hΓ τ]⟩
    · let c : ℂ := (s : ℂ) * Complex.exp (-z * (τ : ℂ))
      have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hsl) (Complex.exp_ne_zero _)
      let wμ : ℂ := (z + (rowSumCouplingSlope σ Γ H Ω τ : ℂ)) / c
      have hev : ((Matrix.of W).map Complex.ofReal).mulVec u = wμ • u := by
        ext i; have hi := congrFun hu i
        rw [charMatrix_mulVec_apply, rowSumZero_of_hasConstRowSum hW τ H Ω i, Pi.zero_apply] at hi
        have hJsum : (∑ j : ι, delayJacobian σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z i j * u j) =
              c * ((Matrix.of W).map Complex.ofReal).mulVec u i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [delayJacobian_apply, phaseLagMatrix_apply, sub_self, zero_sub,
            show -(Ω * τ) = -Ω * τ by ring,
            show σ * W i j * deriv H (-Ω * τ) = s * W i j by dsimp only [s]; ring]
          dsimp only [c]; push_cast; ring
        rw [hJsum] at hi; simp only [Pi.smul_apply, smul_eq_mul, wμ]
        field_simp [hc_ne]; linear_combination -hi
      have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
      refine ⟨wμ, u, hune, hev, ?_⟩
      rw [rowSumModeChar_def, hk_eq]; dsimp only [wμ, c]; rw [hk_eq]
      push_cast; field_simp [hΓc, Complex.ofReal_ne_zero.mpr hsl, Complex.exp_ne_zero _]; ring
  · rintro ⟨wμ, v, hvne, hv, hmode⟩
    exact charDet_eq_zero_of_eigenvalue_rowSumModeChar hΓ hW τ H Ω hvne hv hmode

/-- Sharp Earl–Strogatz stability theorem: when $k > 0$, $\tau \ge 0$, $\Gamma \neq 0$, and
$\|w_\mu / \Gamma\| \le 1$:
1. if $w_\mu \neq \Gamma$, every root of `Papers.arxiv_2609_08619.rowSumModeChar k Γ wμ τ z = 0`
   satisfies $\mathrm{Re}(z) < 0$;
2. if $w_\mu = \Gamma$, then $z = 0$ is a simple root (with derivative $1 + k\tau \neq 0$) and
   every non-zero root satisfies $\mathrm{Re}(z) < 0$. -/
theorem rowSumModeChar_re_neg_of_norm_div_le_one
    {k Γ τ : ℝ} {wμ : ℂ} (hk : 0 < k) (hτ : 0 ≤ τ) (hΓ : Γ ≠ 0)
    (hnorm : ‖wμ / (Γ : ℂ)‖ ≤ 1) :
    (wμ ≠ (Γ : ℂ) → ∀ z : ℂ, rowSumModeChar k Γ wμ τ z = 0 → z.re < 0) ∧
    (wμ = (Γ : ℂ) →
      (∀ z : ℂ, rowSumModeChar k Γ wμ τ z = 0 → z ≠ 0 → z.re < 0) ∧
      deriv (rowSumModeChar k Γ wμ τ) 0 = ((1 + k * τ : ℝ) : ℂ) ∧
      deriv (rowSumModeChar k Γ wμ τ) 0 ≠ 0) := by
  have hz0_of_eq : ∀ z : ℂ, rowSumModeChar k Γ wμ τ z = 0 → 0 ≤ z.re → z = 0 := by
    intro z hz hre; rw [rowSumModeChar_def] at hz
    have heq : z + (k : ℂ) = (k : ℂ) * (wμ / (Γ : ℂ)) * Complex.exp (-z * (τ : ℂ)) := by
      linear_combination hz
    have hznorm : ‖z + (k : ℂ)‖ = k * ‖wμ / (Γ : ℂ)‖ * Real.exp (-z.re * τ) := by
      rw [heq, norm_mul, norm_mul, Complex.norm_of_nonneg hk.le, Complex.norm_exp,
        show (-z * (τ : ℂ)).re = -z.re * τ by
          rw [show (-z * (τ : ℂ)) = ((τ : ℝ) : ℂ) * (-z) by ring, Complex.re_ofReal_mul,
            Complex.neg_re]; ring]
    have hexp_le : Real.exp (-z.re * τ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hmul_le : ‖wμ / (Γ : ℂ)‖ * Real.exp (-z.re * τ) ≤ 1 := by
      nlinarith [norm_nonneg (wμ / (Γ : ℂ)), Real.exp_pos (-z.re * τ)]
    exact eq_zero_of_add_ofReal_norm_le hk hre (by rw [hznorm]; nlinarith)
  refine ⟨?_, ?_⟩
  · intro hw z hz; by_contra hre; push Not at hre; have hz0 := hz0_of_eq z hz hre
    rw [hz0, rowSumModeChar_def, zero_add, neg_zero, zero_mul, Complex.exp_zero, mul_one] at hz
    have h1 := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hk.ne')
    exact hw ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hΓ)).mp (by linear_combination -h1))
  · intro hw; subst hw
    have hfun : rowSumModeChar k Γ (Γ : ℂ) τ = twoNodeCharMinus k τ := by
      funext w
      rw [rowSumModeChar_def, twoNodeCharMinus_def, div_self (Complex.ofReal_ne_zero.mpr hΓ),
        one_mul]
    rw [hfun]
    refine ⟨fun z hz hne ↦ ?_, ?_, (twoNode_linearly_stable_of_beta_pos hk hτ).2.2⟩
    · by_contra hre; push Not at hre; exact hne (hz0_of_eq z (by rw [← hfun] at hz; exact hz) hre)
    · simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using
        (hasDerivAt_twoNodeCharMinus_zero k τ).deriv

/-- Gershgorin bound for nonnegative constant-row-sum coupling matrices: if $W_{ij} \ge 0$,
`Papers.arxiv_2609_08619.HasConstRowSum W Γ`, and $\Gamma > 0$, then every complex eigenvalue
$w_\mu$
of $W$ satisfies $\|w_\mu / \Gamma\| \le 1$. -/
theorem norm_eigenvalue_le_rowSum_of_nonneg
    {ι : Type*} [Fintype ι] {W : ι → ι → ℝ} {Γ : ℝ}
    (hWnn : ∀ i j : ι, 0 ≤ W i j) (hW : HasConstRowSum W Γ) (hΓ : 0 < Γ)
    {wμ : ℂ} (hv : ∃ v : ι → ℂ, v ≠ 0 ∧ ((Matrix.of W).map Complex.ofReal).mulVec v = wμ • v) :
    ‖wμ / (Γ : ℂ)‖ ≤ 1 := by
  classical
  obtain ⟨v, hvne, hveq⟩ := hv
  let A : Matrix ι ι ℂ := (Matrix.of W).map Complex.ofReal
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) wμ := by
    rw [Module.End.hasEigenvalue_iff, ne_eq, Submodule.eq_bot_iff]
    exact fun hbot ↦
      hvne (hbot v (by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hveq))
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hnorm_sum : ‖wμ‖ ≤ ∑ j : ι, ‖A i j‖ := calc
    ‖wμ‖ = ‖(wμ - A i i) + A i i‖ := by ring_nf
    _ ≤ ‖wμ - A i i‖ + ‖A i i‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) + ‖A i i‖ := add_le_add hi le_rfl
    _ = ∑ j : ι, ‖A i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hsum_eq : (∑ j : ι, ‖A i j‖) = Γ := by
    have hterm : ∀ j : ι, ‖A i j‖ = W i j := fun j ↦ by
      simp only [A, Matrix.map_apply, Matrix.of_apply, Complex.norm_of_nonneg (hWnn i j)]
    simp_rw [hterm]; exact (hasConstRowSum_iff W Γ).mp hW i
  rw [hsum_eq] at hnorm_sum; rw [norm_div, Complex.norm_of_nonneg hΓ.le]
  exact (div_le_one hΓ).mpr hnorm_sum

/-- Earl–Strogatz linear stability for nonnegative constant-row-sum networks: if $W_{ij} \ge 0$,
`Papers.arxiv_2609_08619.HasConstRowSum W Γ` with $\Gamma > 0$, $\tau \ge 0$, and
`Papers.arxiv_2609_08619.rowSumCouplingSlope σ Γ H Ω τ > 0`, then every non-zero zero of
`Papers.arxiv_2609_08619.charDet` lies in $\mathrm{Re}(z) < 0$. -/
theorem charDet_re_neg_of_hasConstRowSum_nonneg
    {σ Γ τ Ω : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → ι → ℝ} (hWnn : ∀ i j : ι, 0 ≤ W i j) (hW : HasConstRowSum W Γ) (hΓ : 0 < Γ)
    (H : ℝ → ℝ) (hk : 0 < rowSumCouplingSlope σ Γ H Ω τ) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, z ≠ 0 → charDet σ W (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z = 0 → z.re < 0 := by
  intro z hzne hdet
  rw [charDet_eq_zero_iff_exists_eigenvalue_rowSumModeChar hΓ.ne' hW τ H Ω z] at hdet
  obtain ⟨wμ, v, hvne, hv, hmode⟩ := hdet
  have hnorm := norm_eigenvalue_le_rowSum_of_nonneg hWnn hW hΓ ⟨v, hvne, hv⟩
  have hstab := rowSumModeChar_re_neg_of_norm_div_le_one hk hτ hΓ.ne' hnorm
  by_cases hw : wμ = (Γ : ℂ)
  · exact (hstab.2 hw).1 z hmode hzne
  · exact hstab.1 hw z hmode

/-- Globally coupled specialization of
`Papers.arxiv_2609_08619.charDet_re_neg_of_hasConstRowSum_nonneg`
with $W_{ij} = 1 / |\iota|$ ($\Gamma = 1$). -/
theorem charDet_re_neg_of_globalCoupling
    {σ τ Ω : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : ℝ → ℝ) (hk : 0 < rowSumCouplingSlope σ 1 H Ω τ) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, z ≠ 0 →
      charDet σ (fun _ _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
        (fun _ _ ↦ τ) H Ω (fun _ ↦ 0) z = 0 → z.re < 0 :=
  charDet_re_neg_of_hasConstRowSum_nonneg (fun _ _ ↦ by positivity)
    (fun _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
    one_pos H hk hτ

/-- Signed-weight counterexample for the Earl–Strogatz stability criterion: on `Fin 4` with
symmetric zero-diagonal circulant weights $W_{ij} = (0, -1/2, 2, -1/2)_{j-i}$, uniform delay
$\tau = 2\pi > 0$, $\omega = 1$, $\sigma = 1$, $H = \mathrm{biharmonic}\,0\,1$, and synchronous
state $\Omega = 1, \phi = 0$:
1. $W$ has constant row sum $\Gamma = 1$ and vanishing diagonal, $(\Omega, \phi)$ is phase-locked,
   and the coupling slope $k = \sigma \Gamma H'(-\Omega\tau) = 1 > 0$;
2. yet $v = (1, -1, 1, -1)$ is an eigenvector of $W$ with eigenvalue $w_\mu = 3 > \Gamma = 1$,
   and there exists a strictly positive real root $x > 0$ of both
   `Papers.arxiv_2609_08619.rowSumModeChar` and `Papers.arxiv_2609_08619.charDet` (synchronous
   instability
   despite $k > 0$). -/
theorem erratum2_rowSum_signed_weights_unstable :
    let W : Fin 4 → Fin 4 → ℝ := fun i j ↦ ![0, -(1 / 2), 2, -(1 / 2)] (j - i)
    let τ : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 2 * Real.pi
    let H : ℝ → ℝ := biharmonic 0 1
    let v : Fin 4 → ℂ := ![1, -1, 1, -1]
    HasConstRowSum W 1 ∧
    (∀ i : Fin 4, W i i = 0) ∧
    IsPhaseLockedState 1 1 W τ H 1 (fun _ ↦ 0) ∧
    0 < rowSumCouplingSlope 1 1 H 1 (2 * Real.pi) ∧
    v ≠ 0 ∧
    ((Matrix.of W).map Complex.ofReal).mulVec v = (3 : ℂ) • v ∧
    (∃ x : ℝ, 0 < x ∧
      rowSumModeChar 1 1 3 (2 * Real.pi) (x : ℂ) = 0 ∧
      charDet 1 W τ H 1 (fun _ ↦ 0) (x : ℂ) = 0) := by
  intro W τ H v
  obtain ⟨hH_val, hH_deriv⟩ := biharmonic_zero_one_neg_two_pi
  have hrow : HasConstRowSum W 1 := fun i ↦ by
    fin_cases i <;> simp only [W, Fin.sum_univ_four] <;> norm_num
  have hdiag : ∀ i : Fin 4, W i i = 0 := fun i ↦ by simp only [W, sub_self, Matrix.cons_val_zero]
  have hlock : IsPhaseLockedState 1 1 W τ H 1 (fun _ ↦ 0) := by
    rw [isPhaseLockedState_const_of_hasConstRowSum hrow H,
      show (-1 * (2 * Real.pi) : ℝ) = -2 * Real.pi by ring]
    dsimp only [H]; rw [hH_val]; norm_num
  have hk_eq : rowSumCouplingSlope 1 1 H 1 (2 * Real.pi) = 1 := by
    rw [rowSumCouplingSlope_def, show (-1 * (2 * Real.pi) : ℝ) = -2 * Real.pi by ring]
    dsimp only [H]; rw [hH_deriv]; norm_num
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hv_ev : ((Matrix.of W).map Complex.ofReal).mulVec v = (3 : ℂ) • v := by
    ext i; fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_four,
        W, v, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hroot : ∃ x : ℝ, 0 < x ∧
      rowSumModeChar 1 1 3 (2 * Real.pi) (x : ℂ) = 0 ∧
      charDet 1 W τ H 1 (fun _ ↦ 0) (x : ℂ) = 0 := by
    let g : ℝ → ℝ := fun x ↦ x + 1 - 3 * Real.exp (-2 * Real.pi * x)
    have hg0 : g 0 < 0 := by simp only [g, mul_zero, Real.exp_zero, mul_one, zero_add]; norm_num
    have hg1 : 0 < g 1 := by
      have hexp_ge : 7 < Real.exp (2 * Real.pi) := by
        linarith [Real.pi_gt_d4, Real.add_one_le_exp (2 * Real.pi)]
      have hexp_inv : Real.exp (-2 * Real.pi * 1) < 1 / 7 := by
        rw [mul_one, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) hexp_ge
      simp only [g]; linarith
    obtain ⟨x, hxpos, hxg⟩ :=
      exists_pos_root_of_continuous_neg_pos le_rfl zero_le_one (by fun_prop) hg0 hg1
    have hmode : rowSumModeChar 1 1 3 (2 * Real.pi) (x : ℂ) = 0 := by
      rw [rowSumModeChar_def, Complex.ofReal_one, div_one, cexp_neg_ofReal_mul]
      exact_mod_cast (by
        rw [show (-x * (2 * Real.pi) : ℝ) = -2 * Real.pi * x by ring]
        dsimp only [g] at hxg; linarith : x + 1 * (1 - 3 * Real.exp (-x * (2 * Real.pi))) = 0)
    have hdet : charDet 1 W τ H 1 (fun _ ↦ 0) (x : ℂ) = 0 :=
      charDet_eq_zero_of_eigenvalue_rowSumModeChar one_ne_zero hrow (2 * Real.pi) H 1 hv_ne hv_ev
        (by simpa only [hk_eq] using hmode)
    exact ⟨x, hxpos, hmode, hdet⟩
  exact ⟨hrow, hdiag, hlock, by rw [hk_eq]; norm_num, hv_ne, hv_ev, hroot⟩

end ConstRowSum

end Papers.arxiv_2609_08619
