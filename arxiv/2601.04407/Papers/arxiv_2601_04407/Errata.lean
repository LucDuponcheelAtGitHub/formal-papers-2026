module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04407.BlockContinuedFraction
public import Papers.arxiv_2601_04407.DistributedTransmissionLine
public import Papers.arxiv_2601_04407.JacobiResolvent
public import Papers.arxiv_2601_04407.QuantumRabi
public import Papers.arxiv_2601_04407.TransmonMathieu
public import Papers.arxiv_2601_04407.UltravioletConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexamples and Sharpness Witnesses for Passive Admittance and Circuit Quantization

Formalizes concrete genuine-carrier counterexamples and hypothesis-sharpness witnesses under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), satisfying all standing
positivity and passivity assumptions of `arXiv:2601.04407v3`.

## Main declarations

- `errata_prop_qrm_tridiagonal_sigmaX`: $\hat{\sigma}_x$-eigenstate product basis non-invariance
  under $\hat{\Pi} = \hat{\sigma}_z (-1)^{\hat{n}}$ and non-tridiagonality under the Quantum Rabi
  Hamiltonian.
- `errata_cauer_typeI_missing_L1_scale`, `errata_cauer_typeI_root_count`,
  `errata_appendixA_offdiag_formula`: Cauer Type I scale non-uniqueness without $L_1$, $N$-mode
  vs. $(N + 1)$-mode boundary-condition root count without shunt port capacitance $C_0$, and
  uniform-ladder Jacobi off-diagonal coupling comparison.
- `errata_prop_pr_singular_internal_block`, `errata_prop_pr_schur_hermitian_part_ne`: passive
  two-port admittance with singular internal block $Y_{\bar{J}\bar{J}} = 0$, and passive
  gyrator-RC two-port where $S + S^\dagger$ differs from the Schur complement of $Y + Y^\dagger$.
- `errata_bc_dimensionless_plus_sign_no_subroot`, `errata_foster_residue_linear_omega_false`:
  absence of sub-resonator roots under a reversed sign in the dimensionless Foster boundary
  condition, and exact $\omega_k^2$ scaling of lossless Foster pole residues.
- `errata_complex_pole_shift_imag_part`: purely real first-order pole shift
  $\delta s = -G_0 / (2 C_{\mathrm{eff}})$, showing $\mathrm{Im}(\delta s) = 0$ while
  $-2\,\mathrm{Re}(\delta s) = G_0 / C_{\mathrm{eff}}$.
- `errata_block_cf_offdiag_nonHermitian`, `errata_block_cf_singular_inner_block`: non-Hermitian
  and rectangular off-diagonal blocks of $H^{(N, P)}$ parity sectors, and coupled singular inner
  Schur complement witness at an exact eigenvalue of $H^{(4, 1)}$.
- `errata_mathieu_shift_and_asymptotic_denom`: unshifted $z = \varphi/2$ Mathieu sign obstruction
  and denominator-$4$ vs. denominator-$8$ anharmonicity contradiction in the asymptotic Mathieu
  expansion.
- `lacunaryFosterCap`, `lacunaryFosterFreq`, `lacunaryFosterInd`,
  `errata_lumped_uv_sharp_bound_false`, `errata_debye_waller_missing_omega_min`,
  `errata_lacunary_foster_uv_growth`, `errata_foster_gep_bc_sign`,
  `errata_distributed_tline_cot_sign`: high-frequency Foster GEP participation witness, low-plasma
  Debye-Waller witness, lacunary passive Foster family with uniformly bounded real-axis Herglotz
  remainder and unbounded top-mode $\omega_N^2 (\phi_N^J)^2 \ge 2^N / 4$, and boundary-condition
  sign witnesses.
- `errata_jc_one_exc_shift_sign`, `errata_twomode_canonical_charge_factor`: one-excitation
  Jaynes-Cummings dispersive branch shift direction and two-mode canonical conjugate charging
  prefactor.

## Source correspondence

Corresponds to `arXiv:2601.04407v3` (`main_paper_final_submission_v5__1_.tex`):
- Proposition 3.6 (`\label{prop:qrm_tridiagonal}`, lines 557–582).
- Theorem 3.5 (`\label{thm:network_spectral}`, lines 508–539) and Appendix A
  (`\label{app:lc_jacobi}`, lines 3098–3173).
- Proposition 4.1 (`\label{prop:pr_preservation}`, lines 770–785).
- Section 4.6 (`\label{eq:bc_dimensionless}`, line 988), Section 5.1
  (`\label{eq:residue_result}`, lines 1072–1080), and Section 5.5
  (`\label{eq:delta_s}`–`\label{eq:kappa_final}`, lines 1317–1321).
- Theorem 6.6 (`\label{thm:exact_block_cf}`, lines 1552–1566) and
  Section 6.7 (`\label{sec:mathieu}`, lines 1631–1650).
- Section 7 (`\label{eq:bc_final_form}`, lines 1770–1892).
- Section 8.4 (`\label{eq:one_exc_shifts}`, line 2261) and Section 11.5
  (`\label{eq:H_twomode_mode}`, line 2931).

## Formalization Notes

Documents concrete mathematical counterexamples for each discrepancy in `arXiv:2601.04407v3`
whose repaired statements are proved in the companion modules:
1. `\label{prop:qrm_tridiagonal}` (lines 576–582): product states $|\pm, n\rangle$ of
   $\hat{\sigma}_x$ are swapped rather than fixed by $\hat{\Pi} = \hat{\sigma}_z (-1)^{\hat{n}}$
   and remain coupled across $|\pm\rangle$ by $\frac{\hbar\omega_q}{2}\hat{\sigma}_z$; parity
   tridiagonalization holds in the $\hat{\sigma}_z$-Fock parity eigenbasis of Sections 8.6 and
   11.1 (`qrmHamiltonian_reindex_paritySectorEquiv`).
2. `\label{thm:network_spectral}` (lines 508–539) and `\label{app:lc_jacobi}` (lines 3098–3173):
   for a Cauer Type I ladder ($C_0 = 0$), $-Y(i\omega)/(i\omega) = L_1^{-1} G_{00}(\omega^2)$
   carries an overall $L_1^{-1}$ scale factor, $i\omega Y(i\omega) + L_J^{-1} = 0$ has $N$
   positive roots rather than $N + 1$ when $C_0 = 0$, and `\label{eq:jacobi_offdiag}` differs by
   $(1 + C_{n+1}/C_n)^{-2}(C_{n+1}/C_n)$ from `\label{eq:jacobi_offdiag_alt}`.
3. `\label{prop:pr_preservation}` (lines 770–785): Schur complement formation requires
   $Y_{\bar{J}\bar{J}}(s)$ to be invertible on the open right half-plane, and for non-Hermitian
   passive networks $Y_{\mathrm{in}} + Y_{\mathrm{in}}^\dagger$ need not equal the Schur
   complement of $Y + Y^\dagger$.
4. `\label{eq:bc_dimensionless}` (line 988) and `\label{eq:residue_result}` (line 1073): the
   modal sum in the dimensionless Foster boundary condition enters with a minus sign, and the
   residue of $Y(s)$ at $s = i\omega_k$ equals $C_k \omega_k^2 / 2$ rather than $C_k \omega_k / 2$.
5. `\label{thm:exact_block_cf}` / `\label{eq:matrix_cf}` (lines 1552–1566): parity-sector
   off-diagonal blocks $B_k$ of $H^{(N, P)}$ are non-Hermitian for $P \ge 2$ and rectangular when
   $P \nmid (M + 1)$ (requiring $B_k S_{k+1}^{-1} B_k^\dagger$), and the secular equivalence
   requires inner Schur blocks $S_1(E), \dots, S_K(E)$ to be nonsingular.
6. `\label{thm:uv_main}`, and `\label{eq:transcendental_distributed}` (lines 1770–1892):
   lumped high-frequency participation depends on $\sum_k L_k^{-1}$, the Debye-Waller sum depends
   on $\omega_{\min}$, lacunary passive Foster networks show that pointwise $O(\omega_n^{-1})$
   decay requires finite parallel inductance or pole separation whereas cumulative Herglotz
   convergence of $\sum_n \lambda_n^2 |f(\omega_n)|$ for $k < 2$ holds unconditionally, and the
   denominator/cotangent signs in lines 1770 and 1890 are reversed relative to $s Y(s) + L_J^{-1}$.
7. `\label{eq:one_exc_shifts}` (line 2261) and `\label{eq:H_twomode_mode}` (line 2931): for
   $\Delta_{01} = \omega_{01} - \omega_r > 0$, the resonator branch shifts downward by
   $-g_{01}^2 / \Delta_{01}$, and canonical conjugate charges $n_\Sigma = (n_1 + n_2)/2$,
   $n_\Delta = (n_1 - n_2)/2$ carry prefactor $8(E_C \pm E_p / 2)$.
-/

public section

namespace Papers.arxiv_2601_04407

open Filter Matrix Topology
open scoped ComplexOrder Kronecker

/-! ### Section 1: QRM $\hat{\sigma}_x$-Eigenstate Basis Non-Invariance and Coupling -/

/-- Normalized $\hat{\sigma}_x$-eigenstate product vectors $|+, 0\rangle$, $|-, 0\rangle$, and
$|-, 1\rangle$ on `Fin 2 × Fin 2` satisfy $\hat{\sigma}_x |\pm\rangle = \pm|\pm\rangle$, yet
$\hat{\Pi} |+, 0\rangle = -|-, 0\rangle$ is not proportional to $|+, 0\rangle$, the matrix element
$\langle -, 0 | \hat{H} | +, 0 \rangle = -1/2$ is nonzero, and
$\langle -, 1 | \hat{H} | +, 0 \rangle = 0$. -/
theorem errata_prop_qrm_tridiagonal_sigmaX :
    let invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let ketPlus : Fin 2 → ℂ := fun _ ↦ invSqrt2
    let ketMinus : Fin 2 → ℂ := fun q ↦ if q = 0 then -invSqrt2 else invSqrt2
    let ketPlusZero : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then ketPlus p.1 else 0
    let ketMinusZero : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then ketMinus p.1 else 0
    let ketMinusOne : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.2 = 1 then ketMinus p.1 else 0
    let par₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      pauliZ ⊗ₖ Matrix.diagonal (fun n : Fin 2 ↦ (-1 : ℂ) ^ n.1)
    let H₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.diagonal (fun n : Fin 2 ↦ (n.1 : ℂ))) +
        ((1 / 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (pauliX ⊗ₖ qrmBosonX 1)
    star ketPlusZero ⬝ᵥ ketPlusZero = 1 ∧
      pauliX *ᵥ ketPlus = ketPlus ∧
      pauliX *ᵥ ketMinus = -ketMinus ∧
      par₁ *ᵥ ketPlusZero = -ketMinusZero ∧
      (∀ c : ℂ, par₁ *ᵥ ketPlusZero ≠ c • ketPlusZero) ∧
      star ketMinusZero ⬝ᵥ (H₁ *ᵥ ketPlusZero) ≠ 0 ∧
      star ketMinusOne ⬝ᵥ (H₁ *ᵥ ketPlusZero) = 0 := by
  intro invSqrt2 ketPlus ketMinus ketPlusZero ketMinusZero ketMinusOne par₁ H₁
  have hsq : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := by
    dsimp only [invSqrt2]
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = (((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) : ℝ) : ℂ) := by push_cast; rfl
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [hr]
      _ = (1 / 2 : ℂ) := by push_cast; rfl
  have hinv_ne : invSqrt2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsq; norm_num at hsq
  have hsq' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    simpa [invSqrt2] using hsq
  have hnorm : star ketPlusZero ⬝ᵥ ketPlusZero = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      ketPlusZero, ketPlus, Complex.star_def, invSqrt2]
    norm_num
    linear_combination 2 * hsq'
  have hXp : pauliX *ᵥ ketPlus = ketPlus := by
    ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, pauliX_apply, ketPlus]
  have hXm : pauliX *ᵥ ketMinus = -ketMinus := by
    ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, pauliX_apply, ketMinus]
  have hPar : par₁ *ᵥ ketPlusZero = -ketMinusZero := by
    ext ⟨q, n⟩; fin_cases q <;> fin_cases n <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, par₁, kroneckerMap_apply,
        pauliZ_apply, ketPlusZero, ketMinusZero, ketPlus, ketMinus]
  have hnot_eig : ∀ c : ℂ, par₁ *ᵥ ketPlusZero ≠ c • ketPlusZero := by
    intro c hc
    rw [hPar] at hc
    have h00 := congrFun hc (0, 0)
    have h10 := congrFun hc (1, 0)
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ketMinusZero, ketPlusZero, ketMinus,
      ketPlus, Fin.isValue, ↓reduceIte, one_ne_zero, neg_neg] at h00 h10
    have hc1 : c = 1 := mul_right_cancel₀ hinv_ne (by linear_combination -h00)
    rw [hc1, one_mul] at h10
    exact hinv_ne (by linear_combination -h10 / 2)
  have hH_vec : ∀ q n : Fin 2, (H₁ *ᵥ ketPlusZero) (q, n) =
      if n = 0 then (if q = 0 then (1 / 2 : ℂ) * invSqrt2 else -(1 / 2 : ℂ) * invSqrt2)
      else invSqrt2 := by
    intro q n; fin_cases q <;> fin_cases n <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, H₁, kroneckerMap_apply,
        pauliZ_apply, pauliX_apply, qrmBosonX_apply, ketPlusZero, ketPlus]
  have hcoupl : star ketMinusZero ⬝ᵥ (H₁ *ᵥ ketPlusZero) = -(1 / 2 : ℂ) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      hH_vec, ketMinusZero, ketMinus, Complex.star_def, invSqrt2]
    norm_num
    linear_combination -hsq'
  have hoff : star ketMinusOne ⬝ᵥ (H₁ *ᵥ ketPlusZero) = 0 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      hH_vec, ketMinusOne, ketMinus, Complex.star_def]
    norm_num
  exact ⟨hnorm, hXp, hXm, hPar, hnot_eig, by rw [hcoupl]; norm_num, hoff⟩

/-! ### Section 2: Cauer Type I Scale Factor, Root Count, and Uniform-Ladder Coupling -/

private lemma isPositiveReal_cauerTypeI_of_pos {N : ℕ} (hN : 1 ≤ N) {L cap : Fin N → ℝ}
    (hLC : ∀ k, 0 < L k ∧ 0 < cap k) : IsPositiveReal (cauerTypeI L cap) := by
  obtain ⟨hd, hst, hre, _⟩ := cauerTypeI_positiveReal_lossless hN hLC
  have hdom : Complex.openRightHalfPlane = {s : ℂ | 0 < s.re} :=
    Set.ext fun _ ↦ Complex.mem_openRightHalfPlane_iff
  rw [isPositiveReal_iff, hdom]
  exact ⟨hd, fun s _ ↦ hst s, fun s hs ↦ (hre s hs).le⟩

/-- Two single-rung Cauer Type I ladders `(L₁ = 2, C₁ = 1/2)` and `(L₁' = 1, C₁' = 1)` with
identical resonant frequency `ω₁ = 1` and identical `1 × 1` Jacobi matrix `J = (1)` are both
positive-real yet satisfy `-Y(2i)/(2i) = 1/6 ≠ 1/3 = G_{00}(4)` and `Y(2i) ≠ Y'(2i)`, showing the
necessity of the `L₁⁻¹` scale factor in Type I resolvent identification. -/
theorem errata_cauer_typeI_missing_L1_scale :
    let L₁ : Fin 1 → ℝ := fun _ ↦ 2
    let C₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let L₁' : Fin 1 → ℝ := fun _ ↦ 1
    let C₁' : Fin 1 → ℝ := fun _ ↦ 1
    0 < L₁ 0 ∧ 0 < C₁ 0 ∧ (L₁ 0 * C₁ 0)⁻¹ = 1 ∧ (L₁' 0 * C₁' 0)⁻¹ = 1 ∧
      IsPositiveReal (cauerTypeI L₁ C₁) ∧ IsPositiveReal (cauerTypeI L₁' C₁') ∧
      -cauerTypeI L₁ C₁ (Complex.I * 2) / (Complex.I * 2) = (1 / 6 : ℂ) ∧
      jacobiResolvent (fun _ ↦ 1) (fun _ ↦ 0) 1 ((2 : ℂ) ^ 2) 0 0 = (1 / 3 : ℂ) ∧
      -cauerTypeI L₁ C₁ (Complex.I * 2) / (Complex.I * 2) ≠
        jacobiResolvent (fun _ ↦ 1) (fun _ ↦ 0) 1 ((2 : ℂ) ^ 2) 0 0 ∧
      cauerTypeI L₁ C₁ (Complex.I * 2) ≠ cauerTypeI L₁' C₁' (Complex.I * 2) := by
  intro L₁ C₁ L₁' C₁'
  have hpr1 : IsPositiveReal (cauerTypeI L₁ C₁) :=
    isPositiveReal_cauerTypeI_of_pos le_rfl fun _ ↦ ⟨by norm_num [L₁], by norm_num [C₁]⟩
  have hpr2 : IsPositiveReal (cauerTypeI L₁' C₁') :=
    isPositiveReal_cauerTypeI_of_pos le_rfl fun _ ↦ ⟨by norm_num [L₁'], by norm_num [C₁']⟩
  have hY1 : cauerTypeI L₁ C₁ (Complex.I * 2) = -(1 / 3 : ℂ) * Complex.I := by
    rw [cauerTypeI_succ, cauerTypeI_zero]
    simp only [L₁, C₁, add_zero]
    have h1 : Complex.I * 2 * ((1 / 2 : ℝ) : ℂ) = Complex.I := by push_cast; ring
    rw [h1, Complex.inv_I]
    have h2 : Complex.I * 2 * ((2 : ℝ) : ℂ) + -Complex.I = 3 * Complex.I := by push_cast; ring
    rw [h2, mul_inv, Complex.inv_I]; ring
  have hY2 : cauerTypeI L₁' C₁' (Complex.I * 2) = -(2 / 3 : ℂ) * Complex.I := by
    rw [cauerTypeI_succ, cauerTypeI_zero]
    simp only [L₁', C₁', add_zero]
    have h1 : (Complex.I * 2 * ((1 : ℝ) : ℂ))⁻¹ = -Complex.I / 2 := by
      push_cast; rw [mul_one, mul_inv, Complex.inv_I]; ring
    rw [h1]
    have h2 : Complex.I * 2 * ((1 : ℝ) : ℂ) + -Complex.I / 2 = (3 / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, mul_inv, Complex.inv_I]; ring
  have hq : -cauerTypeI L₁ C₁ (Complex.I * 2) / (Complex.I * 2) = (1 / 6 : ℂ) := by
    rw [hY1]; field_simp [Complex.I_ne_zero]; ring
  have hres : jacobiResolvent (fun _ ↦ 1) (fun _ ↦ 0) 1 ((2 : ℂ) ^ 2) 0 0 = (1 / 3 : ℂ) := by
    have hu : ∀ k < 1, IsUnit (((2 : ℂ) ^ 2) • (1 : Matrix (Fin (1 - k)) (Fin (1 - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (1 - k)).map
          Complex.ofReal) := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      change IsUnit (((2 : ℂ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (Polynomial.jacobiMatrix (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 1).map Complex.ofReal)
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Matrix.map_apply, Polynomial.jacobiMatrix_apply_diag,
        Complex.ofReal_one]
      norm_num
    rw [(jacobiResolvent_zero_zero_eq_inv_cfDenom (fun _ ↦ 1) (fun _ ↦ 0) hu).2,
      jacobiCFDenom_one]
    norm_num
  refine ⟨by norm_num [L₁], by norm_num [C₁], by norm_num [L₁, C₁], by norm_num [L₁', C₁'],
    hpr1, hpr2, hq, hres, by rw [hq, hres]; norm_num, ?_⟩
  rw [hY1, hY2]
  intro heq
  have hcancel := mul_right_cancel₀ Complex.I_ne_zero heq
  norm_num at hcancel

/-- For the single-rung Cauer Type I ladder `L₁ = C₁ = 1` terminated by `L_J = 1` (with zero shunt
port capacitance `C₀ = 0`), the imaginary-axis boundary condition `i ω Y(i ω) + 1 = 0` for
`ω > 0`, `ω ≠ 1` holds if and only if `ω = 1 / √2`, giving a unique positive mode rather than
`N + 1 = 2` modes. -/
theorem errata_cauer_typeI_root_count :
    let L₁ : Fin 1 → ℝ := fun _ ↦ 1
    let C₁ : Fin 1 → ℝ := fun _ ↦ 1
    0 < (1 / Real.sqrt 2 : ℝ) ∧ (1 / Real.sqrt 2 : ℝ) < 1 ∧
      ∀ {ω : ℝ}, 0 < ω → ω ≠ 1 →
        (Complex.I * (ω : ℂ) * cauerTypeI L₁ C₁ (Complex.I * (ω : ℂ)) + (1 : ℂ) = 0 ↔
          ω = 1 / Real.sqrt 2) := by
  intro L₁ C₁
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith, fun {ω} hω hω1 ↦ ?_⟩
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsq_ne : (1 : ℝ) - ω ^ 2 ≠ 0 := fun h ↦ by
    have h2 : ω ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp h2 with rfl | rfl
    · exact hω1 rfl
    · linarith
  have hsq_neC' : (1 : ℂ) - (ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hsq_ne
  rw [cauerTypeI_succ, cauerTypeI_zero]
  simp only [L₁, C₁, Complex.ofReal_one, mul_one, add_zero]
  have hinner : Complex.I * (ω : ℂ) + (Complex.I * (ω : ℂ))⁻¹ =
      -(((1 - ω ^ 2 : ℝ) : ℂ) * Complex.I / (ω : ℂ)) := by
    rw [mul_inv, Complex.inv_I]; push_cast; field_simp [hωc]
    ring
  have hlhs : Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) + (Complex.I * (ω : ℂ))⁻¹)⁻¹ + 1 =
      (((1 - 2 * ω ^ 2) / (1 - ω ^ 2) : ℝ) : ℂ) := by
    rw [hinner, inv_neg, inv_div]
    push_cast
    field_simp [hωc, hI, hsq_neC']
    ring
  rw [hlhs, Complex.ofReal_eq_zero, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · have h2 : ω ^ 2 = 1 / 2 := by linarith [h.resolve_right hsq_ne]
    have hrt : Real.sqrt (ω ^ 2) = Real.sqrt (1 / 2) := congrArg Real.sqrt h2
    rwa [Real.sqrt_sq hω.le, Real.sqrt_div (by norm_num), Real.sqrt_one] at hrt
  · rw [h, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- On the uniform two-rung Cauer Type I ladder `L_k = 1`, `C_k = 2` (`ω_k^2 = 1/2`), the two
candidate squared off-diagonal Jacobi coupling formulas evaluate to `1 / 16` and `1 / 4`, with
`-Y(2i)/(2i) = 12/41` matching the continued fraction denominator for `b₁^2 = 1 / 4`. -/
theorem errata_appendixA_offdiag_formula :
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let C : Fin 2 → ℝ := fun _ ↦ 2
    let ω₀_sq : ℝ := 1 / (L 0 * C 0)
    ω₀_sq * ω₀_sq / (1 + C 1 / C 0) ^ 2 * (C 1 / C 0) = 1 / 16 ∧
      (1 / (C 0 * Real.sqrt (L 0 * L 1))) ^ 2 = 1 / 4 ∧
      ω₀_sq ^ 2 = 1 / 4 ∧
      ω₀_sq * ω₀_sq / (1 + C 1 / C 0) ^ 2 * (C 1 / C 0) ≠
        (1 / (C 0 * Real.sqrt (L 0 * L 1))) ^ 2 ∧
      -cauerTypeI L C (Complex.I * 2) / (Complex.I * 2) =
        (jacobiCFDenom (fun k ↦ if k = 0 then 1 / 2 else 1) (fun _ ↦ 1 / 2) 2 4)⁻¹ := by
  intro L C ω₀_sq
  have h1 : ω₀_sq * ω₀_sq / (1 + C 1 / C 0) ^ 2 * (C 1 / C 0) = 1 / 16 := by
    norm_num [L, C, ω₀_sq]
  have h2 : (1 / (C 0 * Real.sqrt (L 0 * L 1))) ^ 2 = 1 / 4 := by norm_num [L, C]
  have h3 : ω₀_sq ^ 2 = 1 / 4 := by norm_num [L, C, ω₀_sq]
  have hcf : (jacobiCFDenom (fun k ↦ if k = 0 then 1 / 2 else 1) (fun _ ↦ 1 / 2) 2 4)⁻¹ =
      (12 / 41 : ℂ) := by
    rw [jacobiCFDenom_succ_succ, jacobiCFDenom_one]
    norm_num
  have hcauer : -cauerTypeI L C (Complex.I * 2) / (Complex.I * 2) = (12 / 41 : ℂ) := by
    rw [cauerTypeI_succ, cauerTypeI_succ, cauerTypeI_zero]
    simp only [L, C, Function.comp_apply, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one,
      add_zero]
    have hstep1 : (Complex.I * 2 * 2)⁻¹ = -Complex.I / 4 := by
      rw [show Complex.I * 2 * 2 = 4 * Complex.I by ring, mul_inv, Complex.inv_I]; ring
    rw [hstep1]
    have hstep2 : (Complex.I * 2 + -Complex.I / 4)⁻¹ = -(4 / 7 : ℂ) * Complex.I := by
      rw [show Complex.I * 2 + -Complex.I / 4 = (7 / 4 : ℂ) * Complex.I by ring, mul_inv,
        Complex.inv_I]; ring
    rw [hstep2]
    have hstep3 : (Complex.I * 2 * 2 + -(4 / 7 : ℂ) * Complex.I)⁻¹ =
        -(7 / 24 : ℂ) * Complex.I := by
      rw [show Complex.I * 2 * 2 + -(4 / 7 : ℂ) * Complex.I = (24 / 7 : ℂ) * Complex.I by ring,
        mul_inv, Complex.inv_I]; ring
    rw [hstep3]
    have hstep4 : (Complex.I * 2 + -(7 / 24 : ℂ) * Complex.I)⁻¹ = -(24 / 41 : ℂ) * Complex.I := by
      rw [show Complex.I * 2 + -(7 / 24 : ℂ) * Complex.I = (41 / 24 : ℂ) * Complex.I by ring,
        mul_inv, Complex.inv_I]; ring
    rw [hstep4]
    field_simp [Complex.I_ne_zero]
    ring
  exact ⟨h1, h2, h3, by linarith, hcauer.trans hcf.symm⟩

/-! ### Section 3: Multiport Positive-Real Schur Complement Counterexamples -/

/-- A passive two-port network consisting of a positive shunt capacitor `C_J = 1` at the external
port and an uncoupled open-circuited internal port satisfies `IsPositiveRealMatrix`, yet its
internal block `Y.toBlocks₂₂` is identically zero and non-invertible everywhere on
`Complex.openRightHalfPlane`. -/
theorem errata_prop_pr_singular_internal_block :
    let Y_open : ℂ → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
      fun s ↦ Matrix.fromBlocks (Matrix.of fun _ _ ↦ s) 0 0 0
    IsPositiveRealMatrix Y_open ∧
      ∀ s ∈ Complex.openRightHalfPlane, ¬ IsUnit (Y_open s).toBlocks₂₂ := by
  intro Y_open
  refine ⟨isPositiveRealMatrix_iff.mpr ⟨fun i j ↦ ?_, fun s _ ↦ ?_, fun s hs ↦ ?_⟩,
    fun s _ hu ↦ ?_⟩
  · rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;> simp only [Y_open, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply]
    · exact differentiableOn_id
    · exact differentiableOn_const 0
    · exact differentiableOn_const 0
    · exact differentiableOn_const 0
  · ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;> simp [Y_open]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
        simp [Y_open, conjTranspose_apply, add_comm], fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ ((Y_open s + (Y_open s)ᴴ) *ᵥ x) =
        ((2 * s.re : ℝ) : ℂ) * (star (x (Sum.inl ())) * x (Sum.inl ())) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Y_open,
        Matrix.add_apply, conjTranspose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, Pi.star_apply,
        Complex.star_def, Complex.add_conj, Complex.zero_re]
      push_cast; ring
    rw [hq]
    have hre : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
    exact mul_nonneg (Complex.zero_le_real.mpr (by linarith)) (star_mul_self_nonneg _)
  · have hdet : (Y_open s).toBlocks₂₂.det = 0 := by simp [Y_open]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu) hdet

/-- A passive gyrator-RC two-port admittance matrix `Y_gyr` satisfies `IsPositiveRealMatrix` and
has strictly positive-definite Hermitian internal part on `Complex.openRightHalfPlane`, yet at
`s = 1 ∈ Complex.openRightHalfPlane` the Hermitian part `S + S* = 6` of
`S = scalarSchurComplement (Y_gyr 1)` disagrees with
`scalarSchurComplement (Y_gyr 1 + (Y_gyr 1)ᴴ) = 4`. -/
theorem errata_prop_pr_schur_hermitian_part_ne :
    let Y_gyr : ℂ → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := fun s ↦
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ s + 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ -1) (Matrix.of fun _ _ ↦ 1)
    IsPositiveRealMatrix Y_gyr ∧
      (∀ s ∈ Complex.openRightHalfPlane, ((Y_gyr s).toBlocks₂₂ + ((Y_gyr s).toBlocks₂₂)ᴴ).PosDef ∧
        IsUnit (Y_gyr s).toBlocks₂₂) ∧
      (1 : ℂ) ∈ Complex.openRightHalfPlane ∧
      scalarSchurComplement (Y_gyr 1) + star (scalarSchurComplement (Y_gyr 1)) = 6 ∧
      scalarSchurComplement (Y_gyr 1 + (Y_gyr 1)ᴴ) = 4 ∧
      scalarSchurComplement (Y_gyr 1) + star (scalarSchurComplement (Y_gyr 1)) ≠
        scalarSchurComplement (Y_gyr 1 + (Y_gyr 1)ᴴ) := by
  intro Y_gyr
  have hpr : IsPositiveRealMatrix Y_gyr := by
    refine isPositiveRealMatrix_iff.mpr ⟨fun i j ↦ ?_, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
    · rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;> simp only [Y_gyr, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply]
      · exact differentiableOn_id.add (differentiableOn_const 1)
      · exact differentiableOn_const 1
      · exact differentiableOn_const (-1)
      · exact differentiableOn_const 1
    · ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;> simp [Y_gyr]
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
          simp [Y_gyr, conjTranspose_apply, add_comm], fun x ↦ ?_⟩
      have hq : star x ⬝ᵥ ((Y_gyr s + (Y_gyr s)ᴴ) *ᵥ x) =
          ((2 * (s.re + 1) : ℝ) : ℂ) * (star (x (Sum.inl ())) * x (Sum.inl ())) +
            ((2 : ℝ) : ℂ) * (star (x (Sum.inr ())) * x (Sum.inr ())) := by
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Y_gyr,
          Matrix.add_apply, conjTranspose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Pi.star_apply, Complex.star_def,
          map_add, map_one, map_neg]
        have hs_conj : s + (starRingEnd ℂ) s = 2 * (s.re : ℂ) := by
          simpa [two_mul] using Complex.add_conj s
        push_cast
        linear_combination ((starRingEnd ℂ) (x (Sum.inl ())) * x (Sum.inl ())) * hs_conj
      rw [hq]
      have hre : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
      exact add_nonneg
        (mul_nonneg (Complex.zero_le_real.mpr (by linarith)) (star_mul_self_nonneg _))
        (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg _))
  have h22 : ∀ s ∈ Complex.openRightHalfPlane,
      ((Y_gyr s).toBlocks₂₂ + ((Y_gyr s).toBlocks₂₂)ᴴ).PosDef ∧
      IsUnit (Y_gyr s).toBlocks₂₂ := by
    intro s _
    have hpd : ((Y_gyr s).toBlocks₂₂ + ((Y_gyr s).toBlocks₂₂)ᴴ).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext ⟨⟩ ⟨⟩; simp [Y_gyr, conjTranspose_apply], fun x hx ↦ ?_⟩
      have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun ⟨⟩ ↦ h0)
      have hq : star x ⬝ᵥ (((Y_gyr s).toBlocks₂₂ + ((Y_gyr s).toBlocks₂₂)ᴴ) *ᵥ x) =
          ((2 : ℝ) : ℂ) * (star (x ()) * x ()) := by
        simp [dotProduct, mulVec, Y_gyr, conjTranspose_apply]
        ring
      rw [hq]
      have hpos : (0 : ℂ) < star (x ()) * x () := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        exact Complex.zero_lt_real.mpr (sq_pos_of_pos (norm_pos_iff.mpr hx0))
      exact mul_pos (Complex.zero_lt_real.mpr (by norm_num)) hpos
    exact ⟨hpd, isUnit_of_posDef_add_conjTranspose _ hpd⟩
  have hS1 : scalarSchurComplement (Y_gyr 1) = 3 := by
    rw [scalarSchurComplement_def, Matrix.genSchurComplement₂₂_def]
    have hinv : ((Matrix.of fun _ _ : Unit ↦ (1 : ℂ)))⁻¹ = Matrix.of fun _ _ ↦ 1 := by
      ext ⟨⟩ ⟨⟩; simp
    simp [Y_gyr, Matrix.mul_apply, hinv]
    norm_num
  have hS2 : scalarSchurComplement (Y_gyr 1 + (Y_gyr 1)ᴴ) = 4 := by
    rw [scalarSchurComplement_def, Matrix.genSchurComplement₂₂_def]
    have hzero : (Y_gyr 1 + (Y_gyr 1)ᴴ).toBlocks₁₂ = 0 := by
      ext ⟨⟩ ⟨⟩; simp [Y_gyr, Matrix.toBlocks₁₂, conjTranspose_apply]
    rw [hzero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    simp [Y_gyr, Matrix.toBlocks₁₁, conjTranspose_apply]
    norm_num
  have h1mem : (1 : ℂ) ∈ Complex.openRightHalfPlane := by
    simp [Complex.mem_openRightHalfPlane_iff]
  refine ⟨hpr, h22, h1mem, ?_, hS2, ?_⟩
  · rw [hS1]; norm_num
  · rw [hS1, hS2]; norm_num

/-! ### Section 4: Dimensionless Foster Boundary Sign and Pole Residue Scaling -/

/-- With a plus sign before the modal fraction at `N = 1, p₁ = 1, r₁ = 1`, the expression
`1 - u^2 + u^2 * 1 * 1^2 / (1^2 - u^2)` is strictly positive throughout `(0, 1)` and has no
sub-resonator root, whereas `dimensionlessBC` has its exact root `u₀ = √((3 - √5)/2) ∈ (0, 1)`. -/
theorem errata_bc_dimensionless_plus_sign_no_subroot :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let u₀ : ℝ := Real.sqrt ((3 - Real.sqrt 5) / 2)
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 < 1 - u ^ 2 + u ^ 2 * 1 * 1 ^ 2 / (1 ^ 2 - u ^ 2) ∧
      1 - u ^ 2 + u ^ 2 * 1 * 1 ^ 2 / (1 ^ 2 - u ^ 2) ≠ 0) ∧
    u₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ dimensionlessBC p r u₀ = 0 := by
  intro p r u₀
  have h5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_lt3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
  · have hu2_lt : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu.1
    have hpos : 0 < 1 - u ^ 2 + u ^ 2 * 1 * 1 ^ 2 / (1 ^ 2 - u ^ 2) := by
      have hd : 0 < 1 ^ 2 - u ^ 2 := by linarith
      positivity
    exact ⟨hpos, hpos.ne'⟩
  · refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · have hu0_sq : u₀ ^ 2 = (3 - Real.sqrt 5) / 2 := Real.sq_sqrt (by linarith)
    have hden_ne : (1 : ℝ) ^ 2 - u₀ ^ 2 ≠ 0 := by rw [hu0_sq]; linarith
    rw [dimensionlessBC_apply, Fin.sum_univ_one]
    simp only [p, r, mul_one]
    rw [sub_eq_zero, eq_div_iff hden_ne, hu0_sq]
    linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- On the single-pole positive-real lossless Foster admittance with `C_∞ = 1`, `C₁ = 1`, and
`ω₁ = 2`, the residue limit at `s = 2i` equals `2 = C₁ * ω₁^2 / 2` and does not equal
`1 = C₁ * ω₁ / 2`. -/
theorem errata_foster_residue_linear_omega_false :
    let C_inf : ℝ := 1
    let C : Fin 1 → ℝ := fun _ ↦ 1
    let ω : Fin 1 → ℝ := fun _ ↦ 2
    IsPositiveReal (fosterLosslessAdmittance C_inf C ω) ∧
      Tendsto (fun s : ℂ ↦ (s - Complex.I * 2) * fosterLosslessAdmittance C_inf C ω s)
        (𝓝[≠] (Complex.I * 2)) (𝓝 (2 : ℂ)) ∧
      ¬ Tendsto (fun s : ℂ ↦ (s - Complex.I * 2) * fosterLosslessAdmittance C_inf C ω s)
        (𝓝[≠] (Complex.I * 2)) (𝓝 (1 : ℂ)) := by
  intro C_inf C ω
  have hpr : IsPositiveReal (fosterLosslessAdmittance C_inf C ω) :=
    isPositiveReal_fosterLosslessAdmittance (by norm_num [C_inf])
      (fun _ ↦ by norm_num [C]) (fun _ ↦ by norm_num [ω])
  have ht := tendsto_fosterLosslessAdmittance_residue C_inf C ω
    (fun _ ↦ by norm_num [ω]) (Function.injective_of_subsingleton ω) 0
  have ht2 : Tendsto (fun s : ℂ ↦ (s - Complex.I * 2) * fosterLosslessAdmittance C_inf C ω s)
      (𝓝[≠] (Complex.I * 2)) (𝓝 (2 : ℂ)) := by
    convert ht using 2; norm_num [C, ω]
  refine ⟨hpr, ht2, fun ht1 ↦ ?_⟩
  have heq : (2 : ℂ) = (1 : ℂ) := tendsto_nhds_unique ht2 ht1
  norm_num at heq

/-! ### Section 5: Parity-Sector Block Continued Fraction Counterexamples -/

/-- For the even-parity sector of `truncatedHamiltonian` with `ℏω = EJ = lam = 1`, `N = 6`,
`P = 2`, `M = 3`, the superdiagonal coupling block `B₀` is `2 × 2` and non-Hermitian
(`B₀ 0 1 = 0 ≠ star (B₀ 1 0)`), while for `M = 2, P = 2` the block sizes are `2` and `1`
(making `B₀` rectangular `2 × 1`). -/
theorem errata_block_cf_offdiag_nonHermitian :
    let B₀ := paritySectorOffDiagBlock 1 1 1 6 2 0 3 (by norm_num) (by norm_num) 0
    B₀ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ star (B₀ ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
      ¬ B₀.IsHermitian ∧
      parityBlockSize 2 2 0 = 2 ∧
      parityBlockSize 2 2 1 = 1 := by
  intro B₀
  have h01 : B₀ ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    change paritySectorMatrix 1 1 1 6 2 0 3 (by norm_num) ⟨0, by omega⟩ ⟨3, by omega⟩ = 0
    change (truncatedHamiltonian 1 1 1 6 2 ⟨0, by omega⟩ ⟨6, by omega⟩ : ℂ) = 0
    rw [truncatedHamiltonian_apply]
    norm_num
  have hlag22 : ProbabilityTheory.laguerrePoly 2 2 1 = 5 / 2 := by
    rw [ProbabilityTheory.laguerrePoly_def]
    simp [Finset.sum_range_succ, Nat.choose, Nat.factorial]
    norm_num
  have hc24 : cosineMatrixElem 1 2 4 ≠ 0 := by
    rw [cosineMatrixElem_eq_laguerre]
    have hev : Even (max 2 4 - min 2 4) := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp only [Nat.min_eq_left (by omega : 2 ≤ 4), Nat.max_eq_right (by omega : 2 ≤ 4),
      show 4 - 2 = 2 by rfl, show 2 / 2 = 1 by rfl, one_pow, hlag22]
    have hexp : 0 < Real.exp (-(1 ^ 2 / 2 : ℝ)) := Real.exp_pos _
    have hrt : 0 < Real.sqrt ((Nat.factorial 2 : ℝ) / (Nat.factorial 4 : ℝ)) :=
      Real.sqrt_pos.mpr (by norm_num [Nat.factorial])
    intro h0
    nlinarith [mul_pos hexp hrt]
  have h10 : B₀ ⟨1, by decide⟩ ⟨0, by decide⟩ = -(cosineMatrixElem 1 2 4 : ℂ) := by
    change paritySectorMatrix 1 1 1 6 2 0 3 (by norm_num) ⟨1, by omega⟩ ⟨2, by omega⟩ = _
    change (truncatedHamiltonian 1 1 1 6 2 ⟨2, by omega⟩ ⟨4, by omega⟩ : ℂ) = _
    rw [truncatedHamiltonian_apply]
    norm_num
  have hne : B₀ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ star (B₀ ⟨1, by decide⟩ ⟨0, by decide⟩) := by
    rw [h01, h10, star_neg, Complex.star_def, Complex.conj_ofReal, ne_comm, neg_ne_zero,
      Complex.ofReal_ne_zero]
    exact hc24
  refine ⟨hne, fun hH ↦ hne ?_, rfl, rfl⟩
  exact (hH.apply ⟨0, by decide⟩ ⟨1, by decide⟩).symm

/-- For the lossless pole `ω₀ = 1` with effective capacitance `C_eff = 1` and shunt conductance
`G₀ = 1`, `F₀'(i ω₀) = 2 i ω₀ C_eff = 2 i` gives a purely real first-order pole shift
`δs = -1/2`, so `δs.im = 0 ≠ modeLinewidth 1 1` and `-2 * δs.im ≠ modeLinewidth 1 1`, while
`-2 * δs.re = modeLinewidth 1 1 = 1` (Sec. 5.5, `\label{eq:delta_s}`–`\label{eq:kappa_final}`). -/
theorem errata_complex_pole_shift_imag_part :
    let F0' : ℂ := 2 * Complex.I * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)
    let δs : ℂ := complexPoleShift 1 1 F0'
    δs = (-1 / 2 : ℂ) ∧
      δs.im = 0 ∧
      δs.im ≠ modeLinewidth 1 1 ∧
      -2 * δs.im ≠ modeLinewidth 1 1 ∧
      -2 * δs.re = modeLinewidth 1 1 := by
  intro F0' δs
  obtain ⟨hδ, _, hre, _⟩ := complexPoleShift_eq_and_linewidth (ω0 := 1) (Ceff := 1) (G0 := 1)
    (φJ := 1) zero_lt_one zero_lt_one
  have hval : δs = (-1 / 2 : ℂ) := by
    have h1 : δs = -((1 / (2 * 1) : ℝ) : ℂ) := hδ
    rw [h1]; norm_num
  refine ⟨hval, ?_, ?_, ?_, ?_⟩
  · rw [hval]; norm_num
  · rw [hval, modeLinewidth_apply]; norm_num
  · rw [hval, modeLinewidth_apply]; norm_num
  · simpa [δs, F0'] using hre

/-- On the strictly coupled truncated Hamiltonian `truncatedHamiltonian 1 1 (Real.sqrt 2) 4 1`
(`ℏω = 1 > 0, EJ = 1 > 0, lam = √2 > 0, N = 4, P = 1`), the even-parity sector matrix on
`{|0⟩, |2⟩, |4⟩}` has nonzero coupling `B 0 ≠ 0` while `B 1 = 0` via `L_2^(2)(2) = 0`; at the
exact eigenvalue `E = H_even 2 2`, `(H_even - E • 1).det = 0`, yet the inner Schur block
`blockCFInvAt 2 A B E 2` vanishes and is not invertible (`¬ IsUnit`), showing that inner-block
invertibility cannot be omitted from Theorem 6.6. -/
theorem errata_block_cf_singular_inner_block :
    let H_even := paritySectorMatrix 1 1 (Real.sqrt 2) 4 1 0 2 (by norm_num)
    let A := paritySectorDiagBlock 1 1 (Real.sqrt 2) 4 1 0 2 (by norm_num) (by norm_num)
    let B := paritySectorOffDiagBlock 1 1 (Real.sqrt 2) 4 1 0 2 (by norm_num) (by norm_num)
    let E : ℂ := H_even ⟨2, by omega⟩ ⟨2, by omega⟩
    B 0 ≠ 0 ∧
      (H_even - E • 1).det = 0 ∧
      blockCFInvAt 2 A B E 2 = 0 ∧
      ¬ IsUnit (blockCFInvAt 2 A B E 2) := by
  intro H_even A B E
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlag20 : ProbabilityTheory.laguerrePoly 2 0 2 = 1 := by
    rw [ProbabilityTheory.laguerrePoly_def]
    simp [Nat.factorial]
  have hlag22 : ProbabilityTheory.laguerrePoly 2 2 2 = 0 := by
    rw [ProbabilityTheory.laguerrePoly_def]
    simp [Finset.sum_range_succ, Nat.choose, Nat.factorial]
    norm_num
  have hc02 : cosineMatrixElem (Real.sqrt 2) 0 2 ≠ 0 := by
    rw [cosineMatrixElem_eq_laguerre]
    have hev : Even (max 0 2 - min 0 2) := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp only [Nat.min_eq_left (by omega : 0 ≤ 2), Nat.max_eq_right (by omega : 0 ≤ 2),
      show 2 - 0 = 2 by rfl, show 2 / 2 = 1 by rfl, hsq2, hlag20]
    have hexp : 0 < Real.exp (-(2 / 2 : ℝ)) := Real.exp_pos _
    have hrt : 0 < Real.sqrt ((Nat.factorial 0 : ℝ) / (Nat.factorial 2 : ℝ)) :=
      Real.sqrt_pos.mpr (by norm_num [Nat.factorial])
    intro h0
    nlinarith [mul_pos hexp hrt]
  have hc24 : cosineMatrixElem (Real.sqrt 2) 2 4 = 0 := by
    rw [cosineMatrixElem_eq_laguerre]
    have hev : Even (max 2 4 - min 2 4) := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp only [Nat.min_eq_left (by omega : 2 ≤ 4), Nat.max_eq_right (by omega : 2 ≤ 4),
      show 4 - 2 = 2 by rfl, show 2 / 2 = 1 by rfl, hsq2, hlag22]
    ring
  have hB0 : B 0 ≠ 0 := by
    intro h0
    have h00 : B 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by rw [h0]; rfl
    have hval : B 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = -(cosineMatrixElem (Real.sqrt 2) 0 2 : ℂ) := by
      change paritySectorMatrix 1 1 (Real.sqrt 2) 4 1 0 2 (by norm_num)
        ⟨0, by omega⟩ ⟨1, by omega⟩ = _
      change (truncatedHamiltonian 1 1 (Real.sqrt 2) 4 1 ⟨0, by omega⟩ ⟨2, by omega⟩ : ℂ) = _
      rw [truncatedHamiltonian_apply]
      norm_num
    rw [hval, neg_eq_zero, Complex.ofReal_eq_zero] at h00
    exact hc02 h00
  have hH_det : (H_even - E • 1).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero 2 fun j ↦ ?_
    fin_cases j
    · have h20 : H_even 2 0 = 0 := by
        change (truncatedHamiltonian 1 1 (Real.sqrt 2) 4 1 ⟨4, by omega⟩ ⟨0, by omega⟩ : ℂ) = 0
        rw [truncatedHamiltonian_apply]
        norm_num
      simp [h20]
    · have h21 : H_even 2 1 = 0 := by
        change (truncatedHamiltonian 1 1 (Real.sqrt 2) 4 1 ⟨4, by omega⟩ ⟨2, by omega⟩ : ℂ) = 0
        rw [truncatedHamiltonian_apply]
        have hsym : cosineMatrixElem (Real.sqrt 2) 4 2 = 0 := by
          rw [cosineMatrixElem_symm, hc24]
        simp [hsym]
      simp [h21]
    · simp [E]
  have hS2 : blockCFInvAt 2 A B E 2 = 0 := by
    rw [blockCFInvAt_succ_succ, blockCFInvAt_succ_succ, blockCFInvAt_zero_base]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change i < 1 at hi; change j < 1 at hj
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    have hA2 : A 2 ⟨0, hi⟩ ⟨0, hj⟩ = E := rfl
    simp [hA2]
  have hnot_unit : ¬ IsUnit (blockCFInvAt 2 A B E 2) := by
    rw [hS2, Matrix.isUnit_iff_isUnit_det]
    have hd0 : (0 : Matrix (Fin (parityBlockSize 2 1 2)) (Fin (parityBlockSize 2 1 2)) ℂ).det =
        0 := by
      change (0 : Matrix (Fin 1) (Fin 1) ℂ).det = 0
      simp
    rw [hd0]
    exact not_isUnit_zero
  exact ⟨hB0, hH_det, hS2, hnot_unit⟩

/-- Disproof of the two Section 6.7 Mathieu discrepancies (`\label{sec:mathieu}`, lines 1631–1650):
(1) At `EC = 1, EJ = 2` (`q = 1`), any `C²` solution `ψ` of the phase-space transmon ODE with
`ψ 0 ≠ 0` violates the canonical `-2 q cos(2 z)` Mathieu ODE under the unshifted substitution
`y(z) = ψ(2 z)` at `z = 0`.
(2) For any `EC > 0, EJ > 0`, the printed denominator-4 formula
`a_m^(4)(q) = -2q + 2(2m+1)√q - ((2m+1)^2 + 1) / 4` yields fundamental transition
`EC * (a_1^(4) - a_0^(4)) = √(8 EJ EC) - 2 EC ≠ √(8 EJ EC) - EC` and anharmonicity
`EC * ((a_2^(4) - a_1^(4)) - (a_1^(4) - a_0^(4))) = -2 EC ≠ -EC`, whereas the exact quartic
Hermite expectation has denominator `8` (`transmonQuarticLevel_eq_mathieu_asymptotic`). -/
theorem errata_mathieu_shift_and_asymptotic_denom :
    (∀ (ψ : ℝ → ℂ) (E : ℝ), Differentiable ℝ ψ → Differentiable ℝ (deriv ψ) → ψ 0 ≠ 0 →
      (∀ φ : ℝ, -4 * ((1 : ℝ) : ℂ) * deriv (deriv ψ) φ -
          ((2 : ℝ) : ℂ) * (Real.cos φ : ℂ) * ψ φ = (E : ℂ) * ψ φ) →
      let y : ℝ → ℂ := fun z ↦ ψ (2 * z)
      let q : ℝ := 2 / (2 * 1)
      let a : ℝ := E / 1
      deriv (deriv y) 0 + ((a : ℂ) - 2 * (q : ℂ) * (Real.cos (2 * 0) : ℂ)) * y 0 ≠ 0) ∧
    (∀ (EC EJ : ℝ), 0 < EC → 0 < EJ →
      let q : ℝ := EJ / (2 * EC)
      let a4 : ℕ → ℝ := fun m ↦
        -2 * q + 2 * (2 * (m : ℝ) + 1) * Real.sqrt q - ((2 * (m : ℝ) + 1) ^ 2 + 1) / 4
      EC * (a4 1 - a4 0) = Real.sqrt (8 * EJ * EC) - 2 * EC ∧
      EC * (a4 1 - a4 0) ≠ Real.sqrt (8 * EJ * EC) - EC ∧
      EC * ((a4 2 - a4 1) - (a4 1 - a4 0)) = -2 * EC ∧
      EC * ((a4 2 - a4 1) - (a4 1 - a4 0)) ≠ -EC ∧
      transmonQuarticLevel EC EJ 0 ≠ EC * a4 0) := by
  refine ⟨?_, ?_⟩
  · intro ψ E hψ hψ' hψ0 hode y q a hbad
    have hunsh := (transmon_phaseODE_iff_mathieu_unshifted (EC := 1) (EJ := 2) (E := E)
      one_ne_zero hψ hψ').mp hode 0
    have hdiff : (4 : ℂ) * ψ 0 = 0 := by
      have h1 : deriv (deriv y) 0 + ((E : ℂ) + 2) * ψ 0 = 0 := by
        simpa [y, q, a] using hunsh
      have h2 : deriv (deriv y) 0 + ((E : ℂ) - 2) * ψ 0 = 0 := by
        simpa [y, q, a] using hbad
      linear_combination h1 - h2
    exact hψ0 ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))
  · intro EC EJ hEC hEJ q a4
    have hsqrt : 4 * EC * Real.sqrt q = Real.sqrt (8 * EJ * EC) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * EC), ← Real.sqrt_mul (by positivity)]
      congr 1
      simp only [q]
      field_simp [hEC.ne']
      ring
    have h01 : EC * (a4 1 - a4 0) = Real.sqrt (8 * EJ * EC) - 2 * EC := by
      have hexp : EC * (a4 1 - a4 0) = 4 * EC * Real.sqrt q - 2 * EC := by
        simp only [a4]; norm_num; ring
      rw [hexp, hsqrt]
    have hanh : EC * ((a4 2 - a4 1) - (a4 1 - a4 0)) = -2 * EC := by
      simp only [a4]; norm_num; ring
    have h0ne : transmonQuarticLevel EC EJ 0 ≠ EC * a4 0 := by
      rw [(transmonQuarticLevel_eq_mathieu_asymptotic hEC hEJ 0).2]
      simp only [a4]
      intro heq
      have hEC0 : EC / 4 = 0 := by linarith
      linarith
    exact ⟨h01, by rw [h01]; linarith, hanh, by rw [hanh]; linarith, h0ne⟩

/-! ### Section 6: Ultraviolet Bounds, Debye-Waller Factor, and Lacunary Foster Family -/

/-- Branch capacitance `2^{-(k + 1)}` of the `N`-pole lacunary passive Foster network. -/
noncomputable def lacunaryFosterCap (N : ℕ) (k : Fin N) : ℝ :=
  (2 : ℝ) ^ (-((k.1 : ℤ) + 1))

theorem lacunaryFosterCap_def (N : ℕ) :
    lacunaryFosterCap N = fun k ↦ (2 : ℝ) ^ (-((k.1 : ℤ) + 1)) := by rfl

@[simp]
theorem lacunaryFosterCap_apply (N : ℕ) (k : Fin N) :
    lacunaryFosterCap N k = (2 : ℝ) ^ (-((k.1 : ℤ) + 1)) := by rfl

/-- Bare resonant frequency `2^{k + 1}` of the `N`-pole lacunary passive Foster network. -/
noncomputable def lacunaryFosterFreq (N : ℕ) (k : Fin N) : ℝ :=
  (2 : ℝ) ^ (k.1 + 1)

theorem lacunaryFosterFreq_def (N : ℕ) :
    lacunaryFosterFreq N = fun k ↦ (2 : ℝ) ^ (k.1 + 1) := by rfl

@[simp]
theorem lacunaryFosterFreq_apply (N : ℕ) (k : Fin N) :
    lacunaryFosterFreq N k = (2 : ℝ) ^ (k.1 + 1) := by rfl

/-- Branch inductance `2^{-(k + 1)}` of the `N`-pole lacunary passive Foster network, satisfying
`(lacunaryFosterFreq N k)^2 = (lacunaryFosterInd N k * lacunaryFosterCap N k)⁻¹`. -/
noncomputable def lacunaryFosterInd (N : ℕ) (k : Fin N) : ℝ :=
  (2 : ℝ) ^ (-((k.1 : ℤ) + 1))

theorem lacunaryFosterInd_def (N : ℕ) :
    lacunaryFosterInd N = fun k ↦ (2 : ℝ) ^ (-((k.1 : ℤ) + 1)) := by rfl

@[simp]
theorem lacunaryFosterInd_apply (N : ℕ) (k : Fin N) :
    lacunaryFosterInd N k = (2 : ℝ) ^ (-((k.1 : ℤ) + 1)) := by rfl

/-- On the single-pole Foster circuit `C_J = 1, C₁ = 1` (`C_Σ = 2`), `L_J = 1, L₁ = 1 / 100`
(`ω₁ = 10`, `ω_p^2 = 1 / 2`), there exists an exact `fosterCapMatrix`-orthonormal GEP mode with
`ω_n > ω_p` whose junction participation `(Ψ 0 n)^2` strictly exceeds
`(1 / C_J) * (ω_p^2 / ω_n^2) * (1 + ω_p^2 / (ω_n^2 - ω_p^2))`. -/
theorem errata_lumped_uv_sharp_bound_false :
    let CJ : ℝ := 1
    let LJ : ℝ := 1
    let C : Fin 1 → ℝ := fun _ ↦ 1
    let L : Fin 1 → ℝ := fun _ ↦ 1 / 100
    let ω : Fin 1 → ℝ := fun _ ↦ 10
    let CSigma : ℝ := CJ + ∑ k, C k
    let ωp : ℝ := 1 / Real.sqrt (LJ * CSigma)
    ∃ (ω_sq : Fin 2 → ℝ) (Ψ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2),
      Ψᵀ * fosterCapMatrix CJ C * Ψ = 1 ∧
      Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq ∧
      (Ψ 0 n) ^ 2 = (fosterEffectiveCapacitance CJ C ω (Real.sqrt (ω_sq n)))⁻¹ ∧
      ωp < Real.sqrt (ω_sq n) ∧
      (100 : ℝ) < ω_sq n ∧
      (1 / CJ) * (ωp ^ 2 / ω_sq n) * (1 + ωp ^ 2 / (ω_sq n - ωp ^ 2)) < (Ψ 0 n) ^ 2 := by
  intro CJ LJ C L ω CSigma ωp
  have hCJ : 0 < CJ := by norm_num [CJ]
  have hLJ : 0 < LJ := by norm_num [LJ]
  have hC : ∀ k, 0 < C k := fun _ ↦ by norm_num [C]
  have hL : ∀ k, 0 < L k := fun _ ↦ by norm_num [L]
  have hω : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹ := fun _ ↦ by norm_num [ω, L, C]
  obtain ⟨ω_sq, Ψ, _, hgep, hCo, hLd, hsum1, hsum2⟩ :=
    foster_exists_orthonormal_modes hCJ hLJ hC hL
  have hs1 : (Ψ 0 0) ^ 2 + (Ψ 0 1) ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, CJ] using hsum1
  have hs2 : ω_sq 0 * (Ψ 0 0) ^ 2 + ω_sq 1 * (Ψ 0 1) ^ 2 = 101 := by
    have hs2' : ω_sq 0 * (Ψ 0 0) ^ 2 + ω_sq 1 * (Ψ 0 1) ^ 2 = 1 + 100 := by
      simpa [Fin.sum_univ_two, Fin.sum_univ_one, CJ, LJ, L] using hsum2
    linarith
  have hex : ∃ n : Fin 2, 100 * (Ψ 0 n) ^ 2 < ω_sq n * (Ψ 0 n) ^ 2 := by
    by_contra hall; push Not at hall; linarith [hall 0, hall 1]
  obtain ⟨n, hn_gt⟩ := hex
  have hΨ_pos : 0 < (Ψ 0 n) ^ 2 := by
    by_contra hle
    have h0 : (Ψ 0 n) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [h0, mul_zero, mul_zero] at hn_gt; exact lt_irrefl 0 hn_gt
  have hΨ_ne : Ψ 0 n ≠ 0 := fun h0 ↦ by simp [h0] at hΨ_pos
  have hw_gt100 : (100 : ℝ) < ω_sq n := by nlinarith
  set w : ℝ := Real.sqrt (ω_sq n)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw_sq : w ^ 2 = ω_sq n := Real.sq_sqrt (by linarith)
  have hne : ∀ k : Fin 1, w ^ 2 ≠ (ω k) ^ 2 := fun k ↦ by
    rw [hw_sq]; have : (ω k) ^ 2 = 100 := by norm_num [ω]
    linarith
  have hnorm_n : (fun i ↦ Ψ i n) ⬝ᵥ (fosterCapMatrix CJ C *ᵥ (fun i ↦ Ψ i n)) = 1 := by
    have h := congrFun (congrFun hCo n) n
    rw [Matrix.one_apply_eq] at h
    calc (fun i ↦ Ψ i n) ⬝ᵥ (fosterCapMatrix CJ C *ᵥ (fun i ↦ Ψ i n))
        = ∑ i : Fin 2, ∑ j : Fin 2, Ψ i n * (fosterCapMatrix CJ C i j * Ψ j n) := by
          simp only [dotProduct, Matrix.mulVec]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
      _ = ∑ j : Fin 2, ∑ i : Fin 2, Ψ i n * fosterCapMatrix CJ C i j * Ψ j n := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            (mul_assoc _ _ _).symm
      _ = (Ψᵀ * fosterCapMatrix CJ C * Ψ) n n := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = 1 := h
  have hbc := (foster_gep_boundary_eq hC hL hω (by rw [hw_sq]; exact hgep n) hne hΨ_ne).1
  rw [Fin.sum_univ_one, hw_sq] at hbc
  have hden100 : (100 : ℝ) - ω_sq n ≠ 0 := by linarith
  have hquad : (ω_sq n) ^ 2 - 201 * ω_sq n + 100 = 0 := by
    have hbc' : (1 : ℝ) = ω_sq n + ω_sq n * 100 / (100 - ω_sq n) := by
      have hbc_num : (1 : ℝ) = ω_sq n + ω_sq n * 100 / (100 - ω_sq n) := by
        norm_num [LJ, CJ, C, ω] at hbc; exact hbc
      simpa only [LJ, CJ, C, ω, inv_one, mul_one] using hbc_num
    field_simp [hden100] at hbc'
    linarith
  have hw_gt200 : (200 : ℝ) < ω_sq n := by nlinarith [hquad]
  have hceff := foster_gep_participation_sq_eq_effectiveCapacitance_inv hC hL hω
    (by rw [hw_sq]; exact hgep n) hw_pos.ne' hne hnorm_n
  have hpart := (foster_gep_participation_sq hC hL hω (by rw [hw_sq]; exact hgep n) hne hnorm_n).1
  rw [Fin.sum_univ_one, hw_sq] at hpart
  have hΨ_gt_half : (1 / 2 : ℝ) < (Ψ 0 n) ^ 2 := by
    rw [hpart]
    have h1 : CJ + C 0 * (ω 0) ^ 4 / (ω_sq n - (ω 0) ^ 2) ^ 2 < 2 := by
      simp only [CJ, C, ω]
      have hd : (10000 : ℝ) < (ω_sq n - 10 ^ 2) ^ 2 := by nlinarith
      have hdiv : 1 * (10 : ℝ) ^ 4 / (ω_sq n - 10 ^ 2) ^ 2 < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hpos_d : 0 < CJ + C 0 * (ω 0) ^ 4 / (ω_sq n - (ω 0) ^ 2) ^ 2 := by
      simp only [CJ, C, ω]; positivity
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num) hpos_d).mpr h1
  have hωp_sq : ωp ^ 2 = 1 / 2 := by
    dsimp only [ωp, CSigma, CJ, LJ, C]
    rw [Fin.sum_univ_one, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hωp_lt : ωp < w := by
    have hωp_nn : 0 ≤ ωp := by dsimp [ωp, CSigma, CJ, LJ, C]; positivity
    nlinarith [hw_sq, hωp_sq]
  have hrhs_lt : (1 / CJ) * (ωp ^ 2 / ω_sq n) * (1 + ωp ^ 2 / (ω_sq n - ωp ^ 2)) < 1 / 2 := by
    rw [hωp_sq]; simp only [CJ, div_one, one_mul]
    have ha : (1 / 2 : ℝ) / ω_sq n < 1 / 400 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hb : 1 + (1 / 2 : ℝ) / (ω_sq n - 1 / 2) < 2 := by
      have : (1 / 2 : ℝ) / (ω_sq n - 1 / 2) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have ha_nn : 0 ≤ (1 / 2 : ℝ) / ω_sq n := by positivity
    have hb_nn : 0 ≤ 1 + (1 / 2 : ℝ) / (ω_sq n - 1 / 2) := by
      have : 0 ≤ (1 / 2 : ℝ) / (ω_sq n - 1 / 2) := div_nonneg (by norm_num) (by linarith)
      linarith
    nlinarith
  exact ⟨ω_sq, Ψ, n, hCo, hLd, hceff, hωp_lt, hw_gt100, lt_trans hrhs_lt hΨ_gt_half⟩

/-- On the zero-pole circuit `N = 0` with `C_J = 1, L_J = 100, ℏ = 1, φ_0 = 1`, the exact
`fosterCapMatrix`-orthonormal mode has frequency `ω_0 = 1 / 10` and Debye-Waller exponent
`λ_0^2 / 2 = 5 / 2 > 1 / 8 = ℏ / (8 φ_0^2 C_J)`. -/
theorem errata_debye_waller_missing_omega_min :
    let CJ : ℝ := 1
    let LJ : ℝ := 100
    let ℏ : ℝ := 1
    let φ0 : ℝ := 1
    let C : Fin 0 → ℝ := Fin.elim0
    let L : Fin 0 → ℝ := Fin.elim0
    ∃ (ω_sq : Fin 1 → ℝ) (Ψ : Matrix (Fin 1) (Fin 1) ℝ),
      Ψᵀ * fosterCapMatrix CJ C * Ψ = 1 ∧
      Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq ∧
      Real.sqrt (ω_sq 0) = 1 / 10 ∧
      (Ψ 0 0 * Real.sqrt (ℏ / (2 * Real.sqrt (ω_sq 0))) / φ0) ^ 2 / 2 = 5 / 2 ∧
      ℏ / (8 * φ0 ^ 2 * CJ) <
        (Ψ 0 0 * Real.sqrt (ℏ / (2 * Real.sqrt (ω_sq 0))) / φ0) ^ 2 / 2 := by
  intro CJ LJ ℏ φ0 C L
  obtain ⟨ω_sq, Ψ, _, _, hCo, hLd, hsum1, hsum2⟩ :=
    foster_exists_orthonormal_modes (CJ := CJ) (LJ := LJ) (C := C) (L := L)
      (by norm_num [CJ]) (by norm_num [LJ]) (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k)
  have hΨ0 : (Ψ 0 0) ^ 2 = 1 := by simpa [Fin.sum_univ_one, CJ] using hsum1
  have hω0 : ω_sq 0 = 1 / 100 := by
    have h : ∑ n : Fin 1, ω_sq n * (Ψ 0 n) ^ 2 = 1 / 100 := by
      simpa [CJ, LJ] using hsum2
    rw [Fin.sum_univ_one, hΨ0, mul_one] at h
    exact h
  have hrt : Real.sqrt (ω_sq 0) = 1 / 10 := by
    rw [hω0, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdw : (Ψ 0 0 * Real.sqrt (ℏ / (2 * Real.sqrt (ω_sq 0))) / φ0) ^ 2 / 2 = 5 / 2 := by
    rw [div_pow, mul_pow, hΨ0, hrt, Real.sq_sqrt (by norm_num [ℏ])]
    norm_num [ℏ, φ0]
  exact ⟨ω_sq, Ψ, hCo, hLd, hrt, hdw, by rw [hdw]; norm_num [ℏ, φ0, CJ]⟩

private lemma lacunaryFosterCap_eq_inv_pow (N : ℕ) (k : Fin N) :
    lacunaryFosterCap N k = ((2 : ℝ) ^ (k.1 + 1))⁻¹ := by
  rw [lacunaryFosterCap_apply, show -((k.1 : ℤ) + 1) = -((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
    _root_.zpow_neg, zpow_natCast]

private lemma lacunaryFosterInd_eq_inv_pow (N : ℕ) (k : Fin N) :
    lacunaryFosterInd N k = ((2 : ℝ) ^ (k.1 + 1))⁻¹ := by
  rw [lacunaryFosterInd_apply, show -((k.1 : ℤ) + 1) = -((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
    _root_.zpow_neg, zpow_natCast]

private lemma lacunary_herglotz_rem_le (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ ∑ k : Fin N, σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
        (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2) ∧
      ∑ k : Fin N, σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
        (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2) ≤ 6 := by
  have hnn : 0 ≤ ∑ k : Fin N, σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
      (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [lacunaryFosterCap_eq_inv_pow, lacunaryFosterFreq_apply]
      positivity
  refine ⟨hnn, ?_⟩
  have hterm : ∀ k : Fin N,
      σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
          (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2) ≤
        4 * ((2 : ℝ) ^ (k.1 + 2) / (σ + (2 : ℝ) ^ (k.1 + 2)) -
          (2 : ℝ) ^ (k.1 + 1) / (σ + (2 : ℝ) ^ (k.1 + 1))) := fun k ↦ by
    set u : ℝ := (2 : ℝ) ^ (k.1 + 1)
    have hu : 0 < u := by positivity
    have hu2 : (2 : ℝ) ^ (k.1 + 2) = 2 * u := by dsimp [u]; ring
    have hnum : σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 = σ * u := by
      rw [lacunaryFosterCap_eq_inv_pow, lacunaryFosterFreq_apply]
      change σ * u⁻¹ * u ^ 2 = σ * u
      field_simp [hu.ne']
    rw [hnum, lacunaryFosterFreq_apply, show (2 : ℝ) ^ (k.1 + 1) = u from rfl, hu2]
    have hd1 : 0 < σ ^ 2 + u ^ 2 := by positivity
    have hd2 : 0 < σ + 2 * u := by positivity
    have hd3 : 0 < σ + u := by positivity
    have hdiff : 0 ≤ 4 * (2 * u / (σ + 2 * u) - u / (σ + u)) - σ * u / (σ ^ 2 + u ^ 2) := by
      have hid : 4 * (2 * u / (σ + 2 * u) - u / (σ + u)) - σ * u / (σ ^ 2 + u ^ 2) =
          σ * u * (3 * (σ - u / 2) ^ 2 + (5 / 4) * u ^ 2) /
            ((σ + 2 * u) * (σ + u) * (σ ^ 2 + u ^ 2)) := by
        field_simp [hd1.ne', hd2.ne', hd3.ne']; ring
      rw [hid]; positivity
    linarith
  calc ∑ k : Fin N, σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
          (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2)
      ≤ ∑ k : Fin N, 4 * ((2 : ℝ) ^ (k.1 + 2) / (σ + (2 : ℝ) ^ (k.1 + 2)) -
          (2 : ℝ) ^ (k.1 + 1) / (σ + (2 : ℝ) ^ (k.1 + 1))) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 4 * ∑ k : Fin N, ((2 : ℝ) ^ (k.1 + 2) / (σ + (2 : ℝ) ^ (k.1 + 2)) -
          (2 : ℝ) ^ (k.1 + 1) / (σ + (2 : ℝ) ^ (k.1 + 1))) := by rw [← Finset.mul_sum]
    _ = 4 * ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 1 + 1) / (σ + (2 : ℝ) ^ (j + 1 + 1)) -
          (2 : ℝ) ^ (j + 1) / (σ + (2 : ℝ) ^ (j + 1))) := by
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          (2 : ℝ) ^ (j + 1 + 1) / (σ + (2 : ℝ) ^ (j + 1 + 1)) -
            (2 : ℝ) ^ (j + 1) / (σ + (2 : ℝ) ^ (j + 1))) N
    _ = 4 * ((2 : ℝ) ^ (N + 1) / (σ + (2 : ℝ) ^ (N + 1)) -
          (2 : ℝ) ^ 1 / (σ + (2 : ℝ) ^ 1)) := by
        rw [Finset.sum_range_sub (fun j ↦ (2 : ℝ) ^ (j + 1) / (σ + (2 : ℝ) ^ (j + 1))) N]
    _ ≤ 6 := by
        have hle1 : (2 : ℝ) ^ (N + 1) / (σ + (2 : ℝ) ^ (N + 1)) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        have hnn2 : 0 ≤ (2 : ℝ) ^ 1 / (σ + (2 : ℝ) ^ 1) := by positivity
        linarith

/-- For every `N ≥ 2`, the `N`-pole lacunary passive Foster network (`C_J = L_J = 1`,
`C_k = L_k = 2^{-(k+1)}`, `ω_k = 2^{k+1}`) is positive-real with uniformly bounded real-axis
Herglotz remainder `≤ 6` for all `σ > 0`, yet its highest dressed GEP mode satisfies
`ω_N > 2^N` and `ω_N^2 (Ψ 0 n_max)^2 ≥ 2^N / 4`. -/
theorem errata_lacunary_foster_uv_growth {N : ℕ} (hN : 2 ≤ N) :
    IsPositiveReal (fosterLosslessAdmittance 1
        (lacunaryFosterCap N) (lacunaryFosterFreq N)) ∧
      (∀ σ : ℝ, 0 < σ →
        0 ≤ ∑ k : Fin N, σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
            (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2) ∧
        ∑ k : Fin N, σ * lacunaryFosterCap N k * (lacunaryFosterFreq N k) ^ 2 /
            (σ ^ 2 + (lacunaryFosterFreq N k) ^ 2) ≤ 6) ∧
      ∃ (ω_sq : Fin (N + 1) → ℝ) (Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
          (n_max : Fin (N + 1)),
        Ψᵀ * fosterCapMatrix 1 (lacunaryFosterCap N) * Ψ = 1 ∧
        Ψᵀ * fosterInvIndMatrix 1 (lacunaryFosterInd N) * Ψ = Matrix.diagonal ω_sq ∧
        (2 : ℝ) ^ N < Real.sqrt (ω_sq n_max) ∧
        (2 : ℝ) ^ N / 4 ≤ ω_sq n_max * (Ψ 0 n_max) ^ 2 := by
  set C := lacunaryFosterCap N
  set L := lacunaryFosterInd N
  set ω := lacunaryFosterFreq N
  have hC : ∀ k, 0 < C k := fun k ↦ by
    dsimp [C]; rw [lacunaryFosterCap_eq_inv_pow]; positivity
  have hL : ∀ k, 0 < L k := fun k ↦ by
    dsimp [L]; rw [lacunaryFosterInd_eq_inv_pow]; positivity
  have hω_pos : ∀ k, 0 < ω k := fun k ↦ by
    dsimp [ω]; rw [lacunaryFosterFreq_apply]; positivity
  have hω_rel : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹ := fun k ↦ by
    dsimp [ω, L, C]
    rw [lacunaryFosterFreq_apply, lacunaryFosterInd_eq_inv_pow, lacunaryFosterCap_eq_inv_pow]
    field_simp
  have hpr : IsPositiveReal (fosterLosslessAdmittance 1 C ω) :=
    isPositiveReal_fosterLosslessAdmittance zero_le_one (fun k ↦ (hC k).le) hω_pos
  obtain ⟨ω_sq, Ψ, hωsq_pos, hgep, hCo, hLd, _, _⟩ :=
    foster_exists_orthonormal_modes zero_lt_one zero_lt_one hC hL
  set k_top : Fin N := ⟨N - 1, by omega⟩
  have hk_top_pow : (2 : ℝ) ^ (k_top.1 + 1) = (2 : ℝ) ^ N := by
    congr 1; dsimp [k_top]; omega
  set P : ℝ := (2 : ℝ) ^ N
  have hP_ge4 : (4 : ℝ) ≤ P := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hP_pos : 0 < P := by linarith
  set t : ℝ := P⁻¹ / 2
  let v : Fin (N + 1) → ℝ := Fin.cons t (fun k : Fin N ↦ if k = k_top then 1 + t else t)
  have hv_cap : v ⬝ᵥ (fosterCapMatrix 1 C *ᵥ v) = t ^ 2 + P⁻¹ := by
    rw [fosterCapMatrix_quadForm]
    simp only [v, Fin.cons_zero, Fin.cons_succ, one_mul]
    congr 1
    rw [Finset.sum_eq_single k_top]
    · simp only [↓reduceIte, add_sub_cancel_right, one_pow, mul_one]
      dsimp [C, P]; rw [lacunaryFosterCap_eq_inv_pow, hk_top_pow]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ k_top) h
  have hv_ind : P * (1 + t) ^ 2 ≤ v ⬝ᵥ (fosterInvIndMatrix 1 L *ᵥ v) := by
    rw [dotProduct, Fin.sum_univ_succ, fosterInvIndMatrix_mulVec_zero]
    simp_rw [fosterInvIndMatrix_mulVec_succ]
    have h0 : 0 ≤ v 0 * (1⁻¹ * v 0) := by
      dsimp only [v]; simp only [Fin.cons_zero]; positivity
    have hv_nn : ∀ k : Fin N, 0 ≤ v k.succ := fun k ↦ by
      dsimp [v]; simp only [Fin.cons_succ]; split_ifs <;> positivity
    have htop : P * (1 + t) ^ 2 ≤ ∑ k : Fin N, v k.succ * ((L k)⁻¹ * v k.succ) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun k : Fin N ↦
        v k.succ * ((L k)⁻¹ * v k.succ))
        (fun k _ ↦ mul_nonneg (hv_nn k) (mul_nonneg (inv_nonneg.mpr (hL k).le) (hv_nn k)))
        (Finset.mem_univ k_top))
      simp only [v, Fin.cons_succ, ↓reduceIte]
      dsimp [L, P]
      rw [lacunaryFosterInd_eq_inv_pow, hk_top_pow, inv_inv]
      linarith
    linarith
  set c : Fin (N + 1) → ℝ := Ψᵀ *ᵥ (fosterCapMatrix 1 C *ᵥ v)
  have hΨ_inv : (Ψ * Ψᵀ) * fosterCapMatrix 1 C = 1 := by
    simpa [Matrix.mul_assoc] using mul_eq_one_comm.mp hCo
  have hΨc : Ψ *ᵥ c = v := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΨ_inv, Matrix.one_mulVec]
  have hc_sum1 : ∑ n : Fin (N + 1), (c n) ^ 2 = v ⬝ᵥ (fosterCapMatrix 1 C *ᵥ v) := by
    calc ∑ n : Fin (N + 1), (c n) ^ 2 = c ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ c) := by
          simp [dotProduct, sq]
      _ = c ⬝ᵥ ((Ψᵀ * fosterCapMatrix 1 C * Ψ) *ᵥ c) := by rw [hCo]
      _ = (Ψ *ᵥ c) ⬝ᵥ (fosterCapMatrix 1 C *ᵥ (Ψ *ᵥ c)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (fosterCapMatrix 1 C *ᵥ v) := by rw [hΨc]
  have hc_sum2 : ∑ n : Fin (N + 1), ω_sq n * (c n) ^ 2 = v ⬝ᵥ (fosterInvIndMatrix 1 L *ᵥ v) := by
    calc ∑ n : Fin (N + 1), ω_sq n * (c n) ^ 2
        = c ⬝ᵥ (Matrix.diagonal ω_sq *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦
            by ring
      _ = c ⬝ᵥ ((Ψᵀ * fosterInvIndMatrix 1 L * Ψ) *ᵥ c) := by rw [hLd]
      _ = (Ψ *ᵥ c) ⬝ᵥ (fosterInvIndMatrix 1 L *ᵥ (Ψ *ᵥ c)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (fosterInvIndMatrix 1 L *ᵥ v) := by rw [hΨc]
  have hrayleigh : P ^ 2 * ∑ n, (c n) ^ 2 < ∑ n, ω_sq n * (c n) ^ 2 := by
    rw [hc_sum1, hv_cap]
    have hPt : P * t = 1 / 2 := by dsimp [t]; field_simp [hP_pos.ne']
    have hstrict : P ^ 2 * (t ^ 2 + P⁻¹) < P * (1 + t) ^ 2 := by
      have hl : P ^ 2 * (t ^ 2 + P⁻¹) = P + 1 / 4 := by
        calc P ^ 2 * (t ^ 2 + P⁻¹) = (P * t) ^ 2 + P * (P * P⁻¹) := by ring
          _ = P + 1 / 4 := by rw [hPt, mul_inv_cancel₀ hP_pos.ne']; ring
      have hr : P * (1 + t) ^ 2 = P + 1 + P * t ^ 2 := by
        calc P * (1 + t) ^ 2 = P + 2 * (P * t) + P * t ^ 2 := by ring
          _ = P + 1 + P * t ^ 2 := by rw [hPt]; ring
      rw [hl, hr]; linarith [show 0 ≤ P * t ^ 2 by positivity]
    linarith [hv_ind]
  have hex_max : ∃ n_max : Fin (N + 1), P ^ 2 * (c n_max) ^ 2 < ω_sq n_max * (c n_max) ^ 2 := by
    by_contra hall; push Not at hall
    rw [Finset.mul_sum] at hrayleigh
    linarith [Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hall n]
  obtain ⟨n_max, hn_max⟩ := hex_max
  have hc_pos : 0 < (c n_max) ^ 2 := by
    by_contra hle
    have h0 : (c n_max) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [h0, mul_zero, mul_zero] at hn_max; exact lt_irrefl 0 hn_max
  have hx_gt : P ^ 2 < ω_sq n_max := by nlinarith
  set w : ℝ := Real.sqrt (ω_sq n_max)
  have hw_sq : w ^ 2 = ω_sq n_max := Real.sq_sqrt (hωsq_pos n_max).le
  have hw_gt : P < w := by
    rw [← Real.sqrt_sq hP_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg P) hx_gt
  have hω_le_P : ∀ k : Fin N, (ω k) ^ 2 ≤ P ^ 2 := fun k ↦ by
    have hk : ω k ≤ P := by
      dsimp [ω, P]; rw [lacunaryFosterFreq_apply]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hω_pos k]
  have hne : ∀ k : Fin N, w ^ 2 ≠ (ω k) ^ 2 := fun k ↦ by
    rw [hw_sq]; linarith [hω_le_P k]
  have hnorm_n : (fun i ↦ Ψ i n_max) ⬝ᵥ (fosterCapMatrix 1 C *ᵥ (fun i ↦ Ψ i n_max)) = 1 := by
    have h := congrFun (congrFun hCo n_max) n_max
    rw [Matrix.one_apply_eq] at h
    calc (fun i ↦ Ψ i n_max) ⬝ᵥ (fosterCapMatrix 1 C *ᵥ (fun i ↦ Ψ i n_max))
        = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            Ψ i n_max * (fosterCapMatrix 1 C i j * Ψ j n_max) := by
          simp only [dotProduct, Matrix.mulVec]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
      _ = ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
            Ψ i n_max * fosterCapMatrix 1 C i j * Ψ j n_max := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            (mul_assoc _ _ _).symm
      _ = (Ψᵀ * fosterCapMatrix 1 C * Ψ) n_max n_max := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = 1 := h
  have hΨ0_ne : Ψ 0 n_max ≠ 0 := by
    intro h0
    have hall0 : (fun i ↦ Ψ i n_max) = 0 := by
      ext i; refine Fin.cases h0 (fun k ↦ ?_) i
      have hint := foster_gep_internal_node hC hL hω_rel (by rw [hw_sq]; exact hgep n_max) hne k
      simpa [h0] using hint
    rw [hall0, Matrix.mulVec_zero, dotProduct_zero] at hnorm_n
    norm_num at hnorm_n
  have hbc := (foster_gep_boundary_eq hC hL hω_rel (by rw [hw_sq]; exact hgep n_max) hne hΨ0_ne).1
  rw [inv_one, hw_sq] at hbc
  have hgap : P < ω_sq n_max - P ^ 2 := by
    have hsum_eq : ∑ k : Fin N, ω_sq n_max * C k * (ω k) ^ 2 / (ω_sq n_max - (ω k) ^ 2) =
        ω_sq n_max - 1 := by
      have hneg : ∑ k : Fin N, ω_sq n_max * C k * (ω k) ^ 2 / ((ω k) ^ 2 - ω_sq n_max) =
          -∑ k : Fin N, ω_sq n_max * C k * (ω k) ^ 2 / (ω_sq n_max - (ω k) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hd1 : (ω k) ^ 2 - ω_sq n_max ≠ 0 := by linarith [hω_le_P k]
        have hd2 : ω_sq n_max - (ω k) ^ 2 ≠ 0 := by linarith [hω_le_P k]
        field_simp [hd1, hd2]; ring
      linarith
    have hsingle : ω_sq n_max * C k_top * (ω k_top) ^ 2 / (ω_sq n_max - (ω k_top) ^ 2) ≤
        ω_sq n_max - 1 := by
      rw [← hsum_eq]
      exact Finset.single_le_sum
        (f := fun k : Fin N ↦ ω_sq n_max * C k * (ω k) ^ 2 / (ω_sq n_max - (ω k) ^ 2))
        (fun k _ ↦ div_nonneg
          (mul_nonneg (mul_nonneg (hωsq_pos n_max).le (hC k).le) (sq_nonneg _))
          (by linarith [hω_le_P k]))
        (Finset.mem_univ k_top)
    have htop_val : C k_top * (ω k_top) ^ 2 = P ∧ (ω k_top) ^ 2 = P ^ 2 := by
      dsimp [C, ω]
      rw [lacunaryFosterCap_eq_inv_pow, lacunaryFosterFreq_apply, hk_top_pow]
      exact ⟨by field_simp [hP_pos.ne'], rfl⟩
    rw [mul_assoc, htop_val.1, htop_val.2] at hsingle
    have hd_pos : 0 < ω_sq n_max - P ^ 2 := by linarith
    have hlt_x : ω_sq n_max * P / (ω_sq n_max - P ^ 2) < ω_sq n_max := by linarith
    have h1 : ω_sq n_max * P < ω_sq n_max * (ω_sq n_max - P ^ 2) :=
      (div_lt_iff₀ hd_pos).mp hlt_x
    nlinarith [hωsq_pos n_max]
  have hpart := (foster_gep_participation_sq hC hL hω_rel
    (by rw [hw_sq]; exact hgep n_max) hne hnorm_n).1
  rw [hw_sq] at hpart
  have hden_le : 1 + ∑ k : Fin N, C k * (ω k) ^ 4 / (ω_sq n_max - (ω k) ^ 2) ^ 2 ≤ 4 * P := by
    have hterm_le : ∀ k : Fin N,
        C k * (ω k) ^ 4 / (ω_sq n_max - (ω k) ^ 2) ^ 2 ≤ (8 : ℝ) ^ (k.1 + 1) / P ^ 2 :=
      fun k ↦ by
        have hcω4 : C k * (ω k) ^ 4 = (8 : ℝ) ^ (k.1 + 1) := by
          dsimp [C, ω]
          rw [lacunaryFosterCap_eq_inv_pow, lacunaryFosterFreq_apply]
          set u : ℝ := (2 : ℝ) ^ (k.1 + 1)
          have hu : u ≠ 0 := by positivity
          calc u⁻¹ * u ^ 4 = u ^ 3 := by field_simp [hu]
            _ = (8 : ℝ) ^ (k.1 + 1) := by
                dsimp [u]; rw [← pow_mul, mul_comm _ 3, pow_mul]; norm_num
        rw [hcω4]
        have hgap_k : P ≤ ω_sq n_max - (ω k) ^ 2 := by linarith [hω_le_P k]
        have hsq_le : P ^ 2 ≤ (ω_sq n_max - (ω k) ^ 2) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hP_pos) hsq_le
    have hgeom8 : ∑ k : Fin N, (8 : ℝ) ^ (k.1 + 1) ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ N := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (8 : ℝ) ^ (j + 1)) N]
      have hfac : ∑ j ∈ Finset.range N, (8 : ℝ) ^ (j + 1) =
          8 * ∑ j ∈ Finset.range N, (8 : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfac, geom_sum_eq (by norm_num)]
      linarith [show (0 : ℝ) ≤ (8 : ℝ) ^ N by positivity]
    have h8P : (8 : ℝ) ^ N / P ^ 2 = P := by
      dsimp [P]
      have h8 : (8 : ℝ) ^ N = ((2 : ℝ) ^ N) ^ 3 := by
        rw [← pow_mul, mul_comm N 3, pow_mul]; norm_num
      rw [h8]; field_simp [hP_pos.ne']
    calc 1 + ∑ k : Fin N, C k * (ω k) ^ 4 / (ω_sq n_max - (ω k) ^ 2) ^ 2
        ≤ 1 + ∑ k : Fin N, (8 : ℝ) ^ (k.1 + 1) / P ^ 2 :=
          add_le_add_right (Finset.sum_le_sum fun k _ ↦ hterm_le k) 1
      _ = 1 + (∑ k : Fin N, (8 : ℝ) ^ (k.1 + 1)) / P ^ 2 := by rw [Finset.sum_div]
      _ ≤ 1 + ((8 / 7 : ℝ) * (8 : ℝ) ^ N) / P ^ 2 := by gcongr
      _ = 1 + (8 / 7 : ℝ) * ((8 : ℝ) ^ N / P ^ 2) := by ring
      _ = 1 + (8 / 7 : ℝ) * P := by rw [h8P]
      _ ≤ 4 * P := by linarith
  have hden_pos : 0 < 1 + ∑ k : Fin N, C k * (ω k) ^ 4 / (ω_sq n_max - (ω k) ^ 2) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ by positivity [hC k])
  have hΨ_ge : (4 * P)⁻¹ ≤ (Ψ 0 n_max) ^ 2 := by
    rw [hpart]; exact (inv_le_inv₀ (by positivity) hden_pos).mpr hden_le
  have hprod_ge : P / 4 ≤ ω_sq n_max * (Ψ 0 n_max) ^ 2 := by
    calc P / 4 = P ^ 2 * (4 * P)⁻¹ := by field_simp [hP_pos.ne']
      _ ≤ ω_sq n_max * (Ψ 0 n_max) ^ 2 :=
          mul_le_mul hx_gt.le hΨ_ge (by positivity) (hωsq_pos n_max).le
  exact ⟨hpr, fun σ hσ ↦ lacunary_herglotz_rem_le N hσ, ω_sq, Ψ, n_max, hCo, hLd, hw_gt, hprod_ge⟩

/-- For the single-pole Foster GEP `C_J = C₁ = L_J = L₁ = 1` (`ω₁ = 1`), the upper squared mode
frequency `w_+^2 = (3 + √5) / 2` satisfies `det(w_+^2 C - L⁻¹) = 0` and
`L_J⁻¹ = w_+^2 C_J + w_+^2 C₁ ω₁^2 / (ω₁^2 - w_+^2)`, whereas reversing the denominator sign to
`w_+^2 - ω₁^2` fails to equal `L_J⁻¹`. -/
theorem errata_foster_gep_bc_sign :
    let CJ : ℝ := 1
    let LJ : ℝ := 1
    let C : Fin 1 → ℝ := fun _ ↦ 1
    let L : Fin 1 → ℝ := fun _ ↦ 1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let w_sq : ℝ := (3 + Real.sqrt 5) / 2
    (w_sq • fosterCapMatrix CJ C - fosterInvIndMatrix LJ L).det = 0 ∧
      LJ⁻¹ = w_sq * CJ + w_sq * C 0 * (ω 0) ^ 2 / ((ω 0) ^ 2 - w_sq) ∧
      LJ⁻¹ ≠ w_sq * CJ + w_sq * C 0 * (ω 0) ^ 2 / (w_sq - (ω 0) ^ 2) := by
  intro CJ LJ C L ω w_sq
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : w_sq ^ 2 - 3 * w_sq + 1 = 0 := by
    dsimp only [w_sq]; linear_combination (1 / 4 : ℝ) * h5_sq
  have hdet : (w_sq • fosterCapMatrix CJ C - fosterInvIndMatrix LJ L).det = 0 := by
    rw [Matrix.det_fin_two]
    have h00 : fosterCapMatrix CJ C 0 0 = 2 := by
      rw [fosterCapMatrix_zero_zero, Fin.sum_univ_one]; norm_num [CJ, C]
    have h01 : fosterCapMatrix CJ C 0 1 = -1 := by
      simpa [C] using fosterCapMatrix_zero_succ CJ C 0
    have h10 : fosterCapMatrix CJ C 1 0 = -1 := by
      simpa [C] using fosterCapMatrix_succ_zero CJ C 0
    have h11 : fosterCapMatrix CJ C 1 1 = 1 := by
      simpa [C] using fosterCapMatrix_succ_succ CJ C 0 0
    have hi00 : fosterInvIndMatrix LJ L 0 0 = 1 := by simp [fosterInvIndMatrix_def, LJ]
    have hi01 : fosterInvIndMatrix LJ L 0 1 = 0 := by simp [fosterInvIndMatrix_def]
    have hi10 : fosterInvIndMatrix LJ L 1 0 = 0 := by simp [fosterInvIndMatrix_def]
    have hi11 : fosterInvIndMatrix LJ L 1 1 = 1 := by
      change Matrix.diagonal (Fin.cons LJ⁻¹ (fun k ↦ (L k)⁻¹)) (Fin.succ 0) (Fin.succ 0) = 1
      simp [L]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h00, h01, h10, h11, hi00, hi01,
      hi10, hi11]
    linarith [hquad]
  have hden1 : (1 : ℝ) - w_sq ≠ 0 := by dsimp [w_sq]; linarith
  have hgood : LJ⁻¹ = w_sq * CJ + w_sq * C 0 * (ω 0) ^ 2 / ((ω 0) ^ 2 - w_sq) := by
    simp only [LJ, CJ, C, ω, inv_one, mul_one, one_pow]
    field_simp [hden1]; linarith [hquad]
  have hbad : LJ⁻¹ ≠ w_sq * CJ + w_sq * C 0 * (ω 0) ^ 2 / (w_sq - (ω 0) ^ 2) := by
    simp only [LJ, CJ, C, ω, inv_one, mul_one, one_pow]
    have hw_gt1 : 1 < w_sq := by dsimp [w_sq]; linarith
    have hpos_div : 0 < w_sq / (w_sq - 1) := div_pos (by linarith) (by linarith)
    linarith
  exact ⟨hdet, hgood, hbad⟩

/-- For the unit distributed transmission line `L = l = c = C_J = L_J = 1`, the unique first
high-frequency mode `k₁ ∈ (π, 3π / 2)` satisfies `(k₁ / 1) * (cos k₁ / sin k₁) = k₁^2 - 1` and
does not satisfy `(k₁ / 1) * (cos k₁ / sin k₁) = 1 - k₁^2`. -/
theorem errata_distributed_tline_cot_sign :
    ∃! k₁ : ℝ, k₁ ∈ Set.Ioo Real.pi (3 * Real.pi / 2) ∧
      (k₁ / 1) * (Real.cos (k₁ * 1) / Real.sin (k₁ * 1)) =
        k₁ ^ 2 * (1 / Real.sqrt (1 * 1)) ^ 2 * 1 - (1 : ℝ)⁻¹ ∧
      (k₁ / 1) * (Real.cos k₁ / Real.sin k₁) ≠ 1 / 1 - k₁ ^ 2 * 1 ^ 2 * 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hfreq : (1 : ℝ)⁻¹ < ((1 : ℕ) * Real.pi / 1) ^ 2 * (1 / Real.sqrt (1 * 1)) ^ 2 * 1 := by
    simp only [Nat.cast_one, one_mul, div_one, Real.sqrt_one, one_pow, mul_one, inv_one]
    nlinarith
  obtain ⟨k₁, ⟨hk_mem, hk_eq⟩, hk_uniq⟩ :=
    existsUnique_tline_root zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (le_rfl : 1 ≤ 1) hfreq
  have hIoo : Set.Ioo (((1 : ℕ) : ℝ) * Real.pi / 1) ((((1 : ℕ) : ℝ) + 1 / 2) * Real.pi / 1) =
      Set.Ioo Real.pi (3 * Real.pi / 2) := by
    congr 1 <;> ring
  rw [hIoo] at hk_mem hk_uniq
  have hne : (k₁ / 1) * (Real.cos k₁ / Real.sin k₁) ≠ 1 / 1 - k₁ ^ 2 * 1 ^ 2 * 1 := by
    have hlhs : (k₁ / 1) * (Real.cos k₁ / Real.sin k₁) = k₁ ^ 2 - 1 := by
      simpa using hk_eq
    rw [hlhs]
    have hk_gt3 : 3 < k₁ := lt_trans hpi hk_mem.1
    intro hbad
    nlinarith
  exact ⟨k₁, ⟨hk_mem, hk_eq, hne⟩, fun y ⟨hy_mem, hy_eq, _⟩ ↦ hk_uniq y ⟨hy_mem, hy_eq⟩⟩

/-! ### Section 7: Jaynes-Cummings Dispersive Shift Sign and Two-Mode Charge Factor -/

/-- On `jcOneExcitation 1 5 1` (`ω_r = 1, ω_{01} = 5, Δ_{01} = 4 > 0, g_{01} = 1`), the adiabatic
resonator eigenvalue branch `jcResonatorBranch 1 5 1` satisfies `det(E I - H^{(1)}) = 0` and
`jcResonatorBranch 1 5 1 < 1 < 1 + 1^2 / 4` (shifting downward rather than upward), while the
qubit branch satisfies `5 - 1^2 / 4 < 5 < jcQubitBranch 1 5 1`. -/
theorem errata_jc_one_exc_shift_sign :
    (jcResonatorBranch 1 5 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jcOneExcitation 1 5 1).det = 0 ∧
      (jcResonatorBranch 1 5 1 = jcEigenvaluePlus 1 5 1 ∨
        jcResonatorBranch 1 5 1 = jcEigenvalueMinus 1 5 1) ∧
      jcResonatorBranch 1 5 1 < 1 ∧
      (1 : ℝ) < 1 + 1 ^ 2 / 4 ∧
      (5 : ℝ) - 1 ^ 2 / 4 < 5 ∧
      5 < jcQubitBranch 1 5 1 := by
  obtain ⟨hdetR, _, hBR, hBQ⟩ := jcOneExcitation_dispersive_bound 1 5 1 (by norm_num)
  have heig := (jcOneExcitation_eigenvalues_iff 1 5 1 (jcResonatorBranch 1 5 1)).mp hdetR
  have hR_lt : jcResonatorBranch 1 5 1 < 1 := by
    have h1 := (abs_le.mp hBR).2
    norm_num at h1
    linarith
  have hQ_gt : 5 < jcQubitBranch 1 5 1 := by
    have h2 := (abs_le.mp hBQ).1
    norm_num at h2
    linarith
  exact ⟨hdetR, heig, hR_lt, by norm_num, by norm_num, hQ_gt⟩

/-- For canonical conjugate sum and difference charges `n_Σ = (n₁ + n₂) / 2` and
`n_Δ = (n₁ - n₂) / 2` at `E_C = 1, E_p = 0, n₁ = 1, n₂ = 1`, the junction charging energy
`4 E_C (n₁^2 + n₂^2) + 4 E_p n₁ n₂ = 8` equals `8 (E_C + E_p / 2) n_Σ^2 + 8 (E_C - E_p / 2) n_Δ^2`
and disagrees with `4 (E_C + E_p / 2) n_Σ^2 + 4 (E_C - E_p / 2) n_Δ^2 = 4`. -/
theorem errata_twomode_canonical_charge_factor :
    let EC : ℝ := 1
    let Ep : ℝ := 0
    let n₁ : ℝ := 1
    let n₂ : ℝ := 1
    let nSum : ℝ := (n₁ + n₂) / 2
    let nDiff : ℝ := (n₁ - n₂) / 2
    4 * EC * (n₁ ^ 2 + n₂ ^ 2) + 4 * Ep * n₁ * n₂ = 8 ∧
      4 * (EC + Ep / 2) * nSum ^ 2 + 4 * (EC - Ep / 2) * nDiff ^ 2 = 4 ∧
      4 * EC * (n₁ ^ 2 + n₂ ^ 2) + 4 * Ep * n₁ * n₂ =
        8 * (EC + Ep / 2) * nSum ^ 2 + 8 * (EC - Ep / 2) * nDiff ^ 2 ∧
      4 * EC * (n₁ ^ 2 + n₂ ^ 2) + 4 * Ep * n₁ * n₂ ≠
        4 * (EC + Ep / 2) * nSum ^ 2 + 4 * (EC - Ep / 2) * nDiff ^ 2 := by
  intro EC Ep n₁ n₂ nSum nDiff
  exact ⟨by norm_num [EC, Ep, n₁, n₂], by norm_num [EC, Ep, n₁, n₂, nSum, nDiff],
    twoModeTransmon_charging_canonical EC Ep n₁ n₂,
    by norm_num [EC, Ep, n₁, n₂, nSum, nDiff]⟩

end Papers.arxiv_2601_04407
