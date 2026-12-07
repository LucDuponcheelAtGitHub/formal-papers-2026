module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15679.Inverse
public import Papers.arxiv_2605_15679.SawadaKotera
public import Papers.arxiv_2605_15679.TranscendentalExample
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compiled-Source Counterexamples for `arXiv:2605.15679v1`

This module formalizes compiling counterexamples on canonical `EuclideanSpace ℝ (Fin n)` and
`Matrix (Fin n) (Fin n) ℝ` carriers for the ten mathematical discrepancies identified in Mattia
Scomparin, *Spectral separation of variables from equivalent Lagrangian systems*
(`arXiv:2605.15679v1`), as documented in `README.md#formalization-notes`.

## Main declarations

* `erratum_fullSeparation_dimOne_counterexample`: counterexample to omitting the additive constant
  `C` in `Ũ = ∑ λ_k f_k(x_k)` and `Ẽ` when `n = 1` (`th:strong`, `eq:strong-potentials`,
  `eq:strong-energies`).
* `erratum_sawadaKotera_cubic_counterexample`: counterexample to the Sawada--Kotera `± 1/6`
  spectral cubic coefficient and `± 1/2` ODE coefficient in Section 4.1 (Eqs. (37)--(38)).
* `erratum_henonHeiles_comm_and_caseI_counterexample`: counterexample to the Section 4.2 block
  commutator `eq:commHH`, the `μ(q_n)` formula `eq:mu`, and non-scalar constant `A` in Case I
  (`a ≠ 0, b = 0`, Table `tab:separation-cases`).
* `erratum_henonHeiles_caseII_and_caseIII_counterexample`: counterexamples to Case II (`a = 0`,
  `b ≠ 0`, anharmonic `q_n` force and non-scalar commuting diagonal `A`) and Case III (`a ≠ 0`,
  `b ≠ 0`, 2D Sawada--Kotera non-scalar commuting `A` and full separation) in Section 4.2.1 and
  Table `tab:separation-cases`.
* `erratum_henonHeiles_eigenbasis_counterexample`: counterexample to the Section 4.2 eigenbasis
  expansion of `U(x)` (Eq. (55), lines 1239--1245).
* `erratum_transcendental_counterexample`: counterexamples to Section 4.3 (Eq. (60)
  `e^{q₁} sin(q₂)` non-separability, singular non-commuting `A_paper`, and incomplete `E₁ + E₂`).
* `erratum_inverse_variational_nonSymm_counterexample`: global trajectory counterexample to the
  non-symmetric variational Euler--Lagrange claim in Section 5, Proposition 5.1 (`eq:Lagasym`).
* `erratum_inverse_quadratic_without_offDiag_counterexample`: invertible non-symmetric
  counterexample to Section 5, Proposition 5.2 (`eq:potentialU`) without off-diagonal column
  coupling.
* `erratum_weakSeparation_dimZero_counterexample`: dimension `n = 0` counterexample showing that
  `1 ≤ n` is necessary in Theorem 3.3 (`th:weak`) and `full_spectral_separation_with_const`.
* `erratum_henonHeiles_eigenspace_d_nondegen_counterexample`: counterexample showing that `μ ≠ 0`
  and `q_{1:n-1} ≠ 0` are necessary in Section 4.2, Proposition 4.1 (`prop:avlavtHH`).

## Source correspondence

* `README.md#formalization-notes`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

private lemma one_sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private noncomputable def coord_two_clm (k : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj k

/-! ### Discrepancy 1: Additive constant in full separation when `n = 1` -/

/-- Counterexample showing that in dimension `n = 1`, `SameEulerLagrangeEqs A U Utilde` with
invertible symmetric `A` and one-dimensional eigenspaces does not preclude a nonzero residual
additive constant `C` between `Ũ` and `λ₁ U`. -/
theorem erratum_fullSeparation_dimOne_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let F : SpectralFramework A :=
      { Q := 1
        Q_mem_orthogonal := by rw [Matrix.mem_orthogonalGroup_iff]; simp
        numBlocks := 1
        eigval := ![2]
        eigval_injective := fun i j _ ↦ Subsingleton.elim i j
        block := fun _ ↦ 0
        diag_eq := by ext i j; fin_cases i; fin_cases j; simp [A] }
    let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let Utilde : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    A.IsSymm ∧ IsUnit A.det ∧ (∀ k, Module.finrank ℝ (F.eigenspace k) = 1) ∧
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 Utilde ∧ SameEulerLagrangeEqs A U Utilde ∧
      (¬ ∃ f : Fin 1 → ℝ → ℝ,
        (∀ x, spectralPotential F.Q U x = ∑ k, f k (x.ofLp k)) ∧
        (∀ x, spectralPotential F.Q Utilde x = ∑ k, F.eigenvalue k * f k (x.ofLp k))) ∧
      (¬ ∃ f : Fin 1 → ℝ → ℝ,
        (∀ q v, canonicalEnergy U (q, v) = ∑ k,
          ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q q).ofLp k))) ∧
        (∀ q v, quadraticEnergy A Utilde (q, v) = ∑ k, F.eigenvalue k *
          ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q q).ofLp k)))) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let F : SpectralFramework A :=
    { Q := 1
      Q_mem_orthogonal := by rw [Matrix.mem_orthogonalGroup_iff]; simp
      numBlocks := 1
      eigval := ![2]
      eigval_injective := fun i j _ ↦ Subsingleton.elim i j
      block := fun _ ↦ 0
      diag_eq := by ext i j; fin_cases i; fin_cases j; simp [A] }
  let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let Utilde : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  have hsym : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hdet : IsUnit A.det := by
    rw [Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr (by simp [A])
  have hdim : ∀ k, Module.finrank ℝ (F.eigenspace k) = 1 := fun k ↦ by
    rw [F.finrank_eigenspace k]
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨i, _⟩ ↦ Subtype.ext (Subsingleton.elim i 0)⟩
  have hgradU : ∀ q, gradient U q = 0 := fun q ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    rw [toDual_gradient, map_zero]
    exact fderiv_const_apply (0 : ℝ)
  have hgradUt : ∀ q, gradient Utilde q = 0 := fun q ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    rw [toDual_gradient, map_zero]
    exact fderiv_const_apply (1 : ℝ)
  have hEq : SameEulerLagrangeEqs A U Utilde := by
    rw [sameEulerLagrangeEqs_iff]
    intro q a
    rw [hgradU q, hgradUt q, WithLp.ofLp_zero, add_zero, add_zero]
    constructor
    · intro ha
      rw [ha, Matrix.mulVec_zero]
    · intro ha
      have ha0 := congrFun ha 0
      simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at ha0
      ext i; fin_cases i; exact ha0
  refine ⟨hsym, hdet, hdim, contDiff_const, contDiff_const, hEq, ?_, ?_⟩
  · rintro ⟨f, hU_eq, hUt_eq⟩
    have h0 := hU_eq 0
    have h1 := hUt_eq 0
    rw [spectralPotential_apply, Fin.sum_univ_one] at h0 h1
    rw [SpectralFramework.eigenvalue_apply] at h1
    change (0 : ℝ) = f 0 0 at h0
    change (1 : ℝ) = 2 * f 0 0 at h1
    linarith
  · rintro ⟨f, hE_eq, hEt_eq⟩
    have h0 := hE_eq 0 0
    have h1 := hEt_eq 0 0
    rw [canonicalEnergy_apply, Fin.sum_univ_one] at h0
    rw [quadraticEnergy_apply, Fin.sum_univ_one, SpectralFramework.eigenvalue_apply] at h1
    rw [spectralCoord_apply_ofLp] at h0 h1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, Matrix.transpose_one,
      Pi.zero_apply, Fin.isValue] at h0 h1
    change (0 : ℝ) = f 0 0 at h0
    change (1 : ℝ) = 2 * f 0 0 at h1
    linarith

/-! ### Discrepancy 2: Sawada--Kotera cubic coefficient in spectral coordinates -/

/-- Counterexample showing that in spectral coordinates `x = Qᵀ q`, the two-dimensional
Sawada--Kotera potential and its decoupled coordinate equation have cubic coefficient `± √2 / 3`
(and force coefficient `± √2`), not `± 1/6` (and `± 1/2`). -/
theorem erratum_sawadaKotera_cubic_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
    spectralPotential sawadaKoteraQ sawadaKoteraPotential x₀ ≠
        (1 / 2 : ℝ) * (x₀.ofLp 0 ^ 2 + x₀.ofLp 1 ^ 2) +
          (1 / 6 : ℝ) * x₀.ofLp 0 ^ 3 - (1 / 6 : ℝ) * x₀.ofLp 1 ^ 3 ∧
      deriv sawadaKoteraF 1 ≠ 1 + (1 / 2 : ℝ) * 1 ^ 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := one_sq_sqrt_two
  have hcub : Real.sqrt 2 * Real.sqrt 2 ^ 3 = 4 := by
    calc Real.sqrt 2 * Real.sqrt 2 ^ 3 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs]; norm_num
  have hcub2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs]
  refine ⟨?_, ?_⟩
  · intro heq
    rw [spectralPotential_sawadaKoteraPotential] at heq
    simp only [sawadaKoteraF_apply, sawadaKoteraG_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at heq
    have hsqrt : Real.sqrt 2 = 4 := by linarith [hs, hcub, hcub2]
    have hsq : (Real.sqrt 2) ^ 2 = 4 ^ 2 := congrArg (· ^ 2) hsqrt
    rw [hs] at hsq
    norm_num at hsq
  · rw [deriv_sawadaKoteraF]
    intro heq
    have hsqrt : Real.sqrt 2 = 1 / 2 := by linarith
    have hsq : (Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := congrArg (· ^ 2) hsqrt
    rw [hs] at hsq
    norm_num at hsq

/-! ### Discrepancy 3: Hénon--Heiles commutator, `μ(q_n)`, and Case I constant `A` -/

/-- Counterexamples to the Hénon--Heiles commutator derivation and Case I parameter claim:
(1) the matrix `A` formed with `μ = 2 a d / (β + 6 b q_n)` is symmetric and invertible at
`(α, β, a, b, d) = (1, 2, 1, 0, 2)` and `q = (1/2, 0)` (with nonzero denominator `2`), yet fails
to commute with `D²U(q)`;
(2) for `a = 1 ≠ 0` and `b = 0`, every constant symmetric matrix commuting with `D²U(q)` at all
`q` is necessarily a scalar multiple of the identity in both dimension `2` and dimensions `≥ 3`. -/
theorem erratum_henonHeiles_comm_and_caseI_counterexample :
    (let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
     let α : ℝ := 1
     let β : ℝ := 2
     let a : ℝ := 1
     let b : ℝ := 0
     let d : ℝ := 2
     let μ : ℝ := (2 * a * d) / (β + 6 * b * q.ofLp (Fin.last 1))
     let A : Matrix (Fin 2) (Fin 2) ℝ := henonHeilesBorderedMatrix d μ (henonHeilesInitCoord q)
     β + 6 * b * q.ofLp (Fin.last 1) ≠ 0 ∧ A.IsSymm ∧ IsUnit A.det ∧
       Optimization.hessianMatrix (henonHeilesPotential (m := 0) α β a b) q * A ≠
         A * Optimization.hessianMatrix (henonHeilesPotential (m := 0) α β a b) q) ∧
      (∀ (α β : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), A.IsSymm →
        (∀ q : EuclideanSpace ℝ (Fin 2),
          Optimization.hessianMatrix (henonHeilesPotential (m := 0) α β 1 0) q * A =
            A * Optimization.hessianMatrix (henonHeilesPotential (m := 0) α β 1 0) q) →
        ∃ d : ℝ, A = d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ (α β : ℝ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ), A.IsSymm →
        (∀ q : EuclideanSpace ℝ (Fin (m + 2)),
          Optimization.hessianMatrix (henonHeilesPotential α β 1 0) q * A =
            A * Optimization.hessianMatrix (henonHeilesPotential α β 1 0) q) →
        ∃ d : ℝ, A = d • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let μ : ℝ := (2 * 1 * 2) / (2 + 6 * 0 * q.ofLp (Fin.last 1))
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      henonHeilesBorderedMatrix (m := 0) 2 μ (henonHeilesInitCoord q)
    have hden : 2 + 6 * 0 * q.ofLp (Fin.last 1) ≠ 0 := by norm_num
    have hμ : μ = 2 := by norm_num [μ]
    have hdet : IsUnit A.det := by
      have h00 : A 0 0 = 2 := henonHeilesBorderedMatrix_castSucc_castSucc 2 μ _ 0 0
      have h01 : A 0 1 = 1 := by
        calc A 0 1 = μ * (henonHeilesInitCoord q).ofLp 0 :=
              henonHeilesBorderedMatrix_castSucc_last 2 μ _ 0
          _ = 1 := by norm_num [hμ, q]
      have h10 : A 1 0 = 1 := by
        calc A 1 0 = μ * (henonHeilesInitCoord q).ofLp 0 :=
              henonHeilesBorderedMatrix_last_castSucc 2 μ _ 0
          _ = 1 := by norm_num [hμ, q]
      have h11 : A 1 1 = 2 := henonHeilesBorderedMatrix_last_last 2 μ _
      rw [Matrix.det_fin_two, h00, h01, h10, h11]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    refine ⟨hden, henonHeilesBorderedMatrix_isSymm _ _ _, hdet, ?_⟩
    rw [ne_eq, hessianMatrix_henonHeilesPotential_comm_borderedMatrix_iff]
    intro h
    have h0 := h 0
    have hlast : (Fin.last (0 + 1) : Fin 2) = 1 := rfl
    rw [hlast] at h0
    norm_num [q] at h0
  · intro α β A hA hcomm
    rcases (henonHeiles_comm_const_symm_iff_dim2 (α := α) (β := β) (a := 1) (b := 0)
      one_ne_zero hA).mp hcomm with ⟨hdiag, hcase⟩
    have h01 : A 0 1 = 0 := by
      rcases hcase with h01 | ⟨_, hab⟩
      · exact h01
      · norm_num at hab
    refine ⟨A 0 0, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · simp
    · simp [h01]
    · simp [hA.apply 0 1, h01]
    · simp [hdiag]
  · intro m hm α β A hA hcomm
    exact henonHeiles_comm_const_symm_eq_scalar_of_three_le hm one_ne_zero hA hcomm

/-! ### Discrepancy 4: Hénon--Heiles parameter classification (Cases II and III) -/

/-- Counterexamples for the Case II (`a = 0, b ≠ 0`) and Case III (`a ≠ 0, b ≠ 0`) regimes of the
generalized Hénon--Heiles potential:
(1) for `n = 2`, `α = β = 1, a = 0, b = 1 ≠ 0`, the potential has nonlinear cubic force
`∂_{q₂} U(q) = q₂ + 3 q₂²` (not harmonic) and commutes with the non-scalar invertible diagonal
matrix `diag(1, 2)`;
(2) for `n = 2`, `α = β = 1, a = 1 ≠ 0, b = 1/3 ≠ 0`, the non-scalar invertible symmetric matrix
`sawadaKoteraMatrix 2 1` commutes with `D²U(q)` everywhere and yields an equivalent Lagrangian
system with `sawadaKoteraCompatiblePotential 2 1`. -/
theorem erratum_henonHeiles_caseII_and_caseIII_counterexample :
    (let U2 := henonHeilesPotential (m := 0) 1 1 0 1
     let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     (1 : ℝ) ≠ 0 ∧ A2.IsSymm ∧ IsUnit A2.det ∧
       (∀ d : ℝ, A2 ≠ d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
       (∀ q, Optimization.hessianMatrix U2 q * A2 = A2 * Optimization.hessianMatrix U2 q) ∧
       (∀ q : EuclideanSpace ℝ (Fin 2),
         partialDeriv U2 (Fin.last 1) q = q.ofLp 1 + 3 * (q.ofLp 1) ^ 2) ∧
       (¬ ∃ ω c : ℝ, ∀ s : ℝ,
         partialDeriv U2 (Fin.last 1) (WithLp.toLp 2 ![0, s]) = ω * s + c)) ∧
      (let U3 := henonHeilesPotential (m := 0) 1 1 1 (1 / 3)
       let A3 := sawadaKoteraMatrix 2 1
       (1 : ℝ) ≠ 0 ∧ (1 / 3 : ℝ) ≠ 0 ∧ A3.IsSymm ∧ IsUnit A3.det ∧
         (∀ d : ℝ, A3 ≠ d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
         (∀ q, Optimization.hessianMatrix U3 q * A3 = A3 * Optimization.hessianMatrix U3 q) ∧
         SameEulerLagrangeEqs A3 U3 (sawadaKoteraCompatiblePotential 2 1)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let U2 := henonHeilesPotential (m := 0) 1 1 0 1
    let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    have hsym : A2.IsSymm := Matrix.isSymm_diagonal _
    have hdet : IsUnit A2.det := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hnonscal : ∀ d : ℝ, A2 ≠ d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun d h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      have h11 := congrFun (congrFun h 1) 1
      simp only [A2, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
      linarith
    have hcomm : ∀ q,
        Optimization.hessianMatrix U2 q * A2 = A2 * Optimization.hessianMatrix U2 q :=
      fun q ↦ henonHeiles_a_eq_zero_diagonal_comm 1 1 1 ![1, 2] q
    have hpd : ∀ q : EuclideanSpace ℝ (Fin 2),
        partialDeriv U2 (Fin.last 1) q = q.ofLp 1 + 3 * (q.ofLp 1) ^ 2 := fun q ↦ by
      have h := partialDeriv_henonHeilesPotential_last (m := 0) 1 1 0 1 q
      change partialDeriv U2 (Fin.last 1) q =
        1 * q.ofLp (Fin.last 1) + 0 * ∑ i : Fin 1, (q.ofLp i.castSucc) ^ 2 +
          3 * 1 * (q.ofLp (Fin.last 1)) ^ 2 at h
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hlast] at h ⊢
      linarith
    have hnot_lin : ¬ ∃ ω c : ℝ, ∀ s : ℝ,
        partialDeriv U2 (Fin.last 1) (WithLp.toLp 2 ![0, s]) = ω * s + c := by
      rintro ⟨ω, c, hlin⟩
      have h0 := hlin 0
      have h1 := hlin 1
      have hm1 := hlin (-1)
      rw [hpd, show (WithLp.toLp 2 ![(0 : ℝ), 0]).ofLp 1 = 0 from rfl] at h0
      rw [hpd, show (WithLp.toLp 2 ![(0 : ℝ), 1]).ofLp 1 = 1 from rfl] at h1
      rw [hpd, show (WithLp.toLp 2 ![(0 : ℝ), -1]).ofLp 1 = -1 from rfl] at hm1
      linarith
    exact ⟨one_ne_zero, hsym, hdet, hnonscal, hcomm, hpd, hnot_lin⟩
  · dsimp only
    let U3 := henonHeilesPotential (m := 0) 1 1 1 (1 / 3)
    let A3 := sawadaKoteraMatrix 2 1
    have hUeq : U3 = sawadaKoteraPotential :=
      funext fun q ↦ (sawadaKoteraPotential_eq_henonHeilesPotential q).symm
    have hdet : IsUnit A3.det :=
      (isUnit_det_sawadaKoteraMatrix_iff 2 1).mpr ⟨by norm_num, by norm_num⟩
    have hnonscal : ∀ d : ℝ, A3 ≠ d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun d h ↦ by
      have h01 := congrFun (congrFun h 0) 1
      simp only [A3, sawadaKoteraMatrix_apply, Matrix.smul_apply, Matrix.one_apply_ne
        (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
      norm_num at h01
    have hcomm : ∀ q,
        Optimization.hessianMatrix U3 q * A3 = A3 * Optimization.hessianMatrix U3 q := fun q ↦ by
      rw [hUeq]; exact sawadaKotera_comm_matrix 2 1 q
    have hEq : SameEulerLagrangeEqs A3 U3 (sawadaKoteraCompatiblePotential 2 1) := by
      rw [hUeq]
      exact sameEulerLagrangeEqs_sawadaKotera (a := 2) (b := 1) (by norm_num) (by norm_num)
    exact ⟨one_ne_zero, by norm_num, sawadaKoteraMatrix_isSymm 2 1, hdet, hnonscal, hcomm, hEq⟩

/-! ### Discrepancy 5: Hénon--Heiles eigenbasis expansion of `U(x)` -/

/-- Counterexample showing that in an orthonormal eigenbasis `(e, u_+, u_-)`, the generalized
Hénon--Heiles potential `U(Q x)` at `x = (0, 1, 1)` (`n = 3`, `α = β = 1, a = 0, b = 1`) equals
`1`, rather than `(α/2) x₀² + (β/2)(x_+² + x_-²) + a(x_+ + x_-) x₀² + b(x_+ + x_-)³ = 9`. -/
theorem erratum_henonHeiles_eigenbasis_counterexample :
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ∃ e : Fin 1 → EuclideanSpace ℝ (Fin 3),
      Orthonormal ℝ e ∧
      (∀ k : Fin 1, e k ∈ henonHeilesDegenerateSubspace v₀) ∧
      henonHeilesEigenbasisMatrix e v₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
      spectralPotential (henonHeilesEigenbasisMatrix e v₀)
          (henonHeilesPotential (m := 1) 1 1 0 1) x = 1 ∧
        (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 +
            (1 / 2 : ℝ) * ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) +
            0 * (x.ofLp 1 + x.ofLp 2) * (x.ofLp 0) ^ 2 +
            1 * (x.ofLp 1 + x.ofLp 2) ^ 3 = 9 ∧
        spectralPotential (henonHeilesEigenbasisMatrix e v₀)
            (henonHeilesPotential (m := 1) 1 1 0 1) x ≠
          (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 +
            (1 / 2 : ℝ) * ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) +
            0 * (x.ofLp 1 + x.ofLp 2) * (x.ofLp 0) ^ 2 +
            1 * (x.ofLp 1 + x.ofLp 2) ^ 3 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [v₀] at h0
  rcases exists_orthonormal_henonHeilesDegenerateSubspace hv₀ with ⟨e, he, he_mem⟩
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
  have hi0 : ((0 : Fin 1).castSucc.castSucc : Fin 3) = 0 := rfl
  have hi1 : ((Fin.last 1).castSucc : Fin 3) = 1 := rfl
  have hi2 : (Fin.last (1 + 1) : Fin 3) = 2 := rfl
  have hspec : spectralPotential (henonHeilesEigenbasisMatrix e v₀)
      (henonHeilesPotential (m := 1) 1 1 0 1) x = 1 := by
    rw [spectralPotential_henonHeilesEigenbasisMatrix 1 1 0 1 hv₀ he he_mem x, Fin.sum_univ_one]
    rw [hi0, hi1, hi2]
    norm_num [x]
  have hbad : (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 +
      (1 / 2 : ℝ) * ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) +
      0 * (x.ofLp 1 + x.ofLp 2) * (x.ofLp 0) ^ 2 +
      1 * (x.ofLp 1 + x.ofLp 2) ^ 3 = 9 := by
    norm_num [x]
  exact ⟨e, he, he_mem, henonHeilesEigenbasisMatrix_mem_orthogonalGroup hv₀ he he_mem,
    hspec, hbad, by rw [hspec, hbad]; norm_num⟩

/-! ### Discrepancy 6: Four-dimensional transcendental example -/

/-- Counterexamples for the four-dimensional transcendental potential:
(1) `transcendentalPaperPotential` (with `e^{q₁} sin(q₂)`) does not split additively across
`(x₁, x₂)` and `(x₃, x₄)`;
(2) `transcendentalPaperA` is singular (`¬ IsUnit det`) and fails to commute with the Hessian at
`0` of both `transcendentalPaperPotential` and `transcendentalAdditivePotential`;
(3) dropping `(1/2)(ẋ₂² + ẋ₄²)` from `E₁ + E₂` violates `E = E₁ + E₂` at nonzero `(ẋ₂, ẋ₄)`. -/
theorem erratum_transcendental_counterexample :
    (¬ ∃ H₁ H₂ : ℝ → ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 4),
        spectralPotential transcendentalQ transcendentalPaperPotential x =
          H₁ (x.ofLp 0) (x.ofLp 1) + H₂ (x.ofLp 2) (x.ofLp 3)) ∧
      (¬ IsUnit transcendentalPaperA.det) ∧
      (Optimization.hessianMatrix transcendentalPaperPotential 0 * transcendentalPaperA ≠
        transcendentalPaperA * Optimization.hessianMatrix transcendentalPaperPotential 0) ∧
      (Optimization.hessianMatrix transcendentalAdditivePotential 0 * transcendentalPaperA ≠
        transcendentalPaperA * Optimization.hessianMatrix transcendentalAdditivePotential 0) ∧
      (let q : EuclideanSpace ℝ (Fin 4) := 0
       let v : EuclideanSpace ℝ (Fin 4) := mulVecCLM transcendentalQ (WithLp.toLp 2 ![0, 1, 0, 0])
       canonicalEnergy transcendentalAdditivePotential (q, v) ≠
         ((1 / 2 : ℝ) * (spectralCoord transcendentalQ v).ofLp 0 ^ 2 +
             transcendentalH1 ((spectralCoord transcendentalQ q).ofLp 0)
               ((spectralCoord transcendentalQ q).ofLp 1)) +
           ((1 / 2 : ℝ) * (spectralCoord transcendentalQ v).ofLp 2 ^ 2 +
             transcendentalH2 ((spectralCoord transcendentalQ q).ofLp 2)
               ((spectralCoord transcendentalQ q).ofLp 3))) := by
  refine ⟨transcendentalPaperPotential_not_block_additive, not_isUnit_det_transcendentalPaperA,
    transcendentalPaper_hessian_not_comm_paperA,
    transcendentalAdditive_hessian_not_comm_paperA, ?_⟩
  dsimp only
  let q : EuclideanSpace ℝ (Fin 4) := 0
  let v : EuclideanSpace ℝ (Fin 4) := mulVecCLM transcendentalQ (WithLp.toLp 2 ![0, 1, 0, 0])
  have hvx : spectralCoord transcendentalQ v = WithLp.toLp 2 ![0, 1, 0, 0] :=
    spectralCoord_mulVecCLM transcendentalQ_mem_orthogonalGroup _
  have hqx : spectralCoord transcendentalQ q = 0 := by simp [q, spectralCoord_def]
  rw [canonicalEnergy_transcendentalAdditive_eq_sum, transcendentalBlockEnergy1_apply,
    transcendentalBlockEnergy2_apply, hvx, hqx]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, transcendentalH1_apply, transcendentalH2_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### Discrepancy 7: Variational Euler--Lagrange equation for non-symmetric `A` -/

/-- Global trajectory counterexample to identifying the variational Euler--Lagrange equation of
`quadraticLagrangian A Utilde` with `A q̈ + ∇Ũ(q) = 0` when `A` is non-symmetric: for
`A = [[1, 1], [-1, 1]]`, `f₁(x) = x²`, `f₂(x) = -x²`, and
`Ũ(q) = inverseQuadraticPotential A ![1, -1] 0 0 q`, the trajectory
`q(t) = (cos(√2 t), 0)` satisfies `IsCanonicalEL (separatedPotential f)`, `IsQuadraticEL A Utilde`,
and `IsGeneralEL (canonicalLagrangian (separatedPotential f))` globally for all `t`, yet fails
`IsGeneralEL (quadraticLagrangian A Utilde)` (because the variational Euler--Lagrange operator
uses `(1/2) • (A + Aᵀ) = I₂`, not `A`). -/
theorem erratum_inverse_variational_nonSymm_counterexample :
    let A := nonSymmExampleMatrix
    let α : Fin 2 → ℝ := ![1, -1]
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ α i * x ^ 2
    let Utilde := inverseQuadraticPotential A α 0 0
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos (Real.sqrt 2 * t), 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t), 0]
    let a : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![-2 * Real.cos (Real.sqrt 2 * t), 0]
    ¬ A.IsSymm ∧ IsUnit A.det ∧ ContDiff ℝ 2 Utilde ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
      NonSymmCompatCond A Utilde f ∧
      IsCanonicalEL (separatedPotential f) q v a ∧
      IsQuadraticEL A Utilde q v a ∧
      IsGeneralEL (canonicalLagrangian (separatedPotential f)) q v ∧
      ¬ IsGeneralEL (quadraticLagrangian A Utilde) q v := by
  dsimp only
  let A := nonSymmExampleMatrix
  let α : Fin 2 → ℝ := ![1, -1]
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ α i * x ^ 2
  let Utilde := inverseQuadraticPotential A α 0 0
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos (Real.sqrt 2 * t), 0]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t), 0]
  let a : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![-2 * Real.cos (Real.sqrt 2 * t), 0]
  have hnsym : ¬ A.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [A, nonSymmExampleMatrix_apply, Matrix.transpose_apply] at h01
  have hdet : IsUnit A.det := by
    rw [Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num [A, nonSymmExampleMatrix_apply])
  have hα : ∀ i j, A i j * α j = A j i * α i := by
    rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> constructor <;>
      norm_num [A, α, nonSymmExampleMatrix_apply]
  have hUtC2 : ContDiff ℝ 2 Utilde := contDiff_inverseQuadraticPotential A α 0 0 2
  have hfC2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ contDiff_const.mul (contDiff_id.pow 2)
  have hfDiff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hfC2 i).differentiable (by norm_num)
  have hcompat : NonSymmCompatCond A Utilde f := by
    simpa [f, Utilde] using (inverseQuadraticPotential_satisfies_condE A α 0 0 hα).2.1
  have hrec : ∀ (g₀ g₁ : ℝ → ℝ) (d₀ d₁ t : ℝ),
      HasDerivAt g₀ d₀ t → HasDerivAt g₁ d₁ t →
      HasDerivAt (fun s ↦ WithLp.toLp 2 ![g₀ s, g₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t := by
    intro g₀ g₁ d₀ d₁ t hg₀ hg₁
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hsum : ∀ x₀ x₁ : ℝ, x₀ • e0 + x₁ • e1 = WithLp.toLp 2 ![x₀, x₁] := fun x₀ x₁ ↦ by
      ext i; fin_cases i <;> simp [e0, e1]
    have hder := (hg₀.smul_const e0).fun_add (hg₁.smul_const e1)
    simpa only [funext fun s ↦ hsum (g₀ s) (g₁ s), hsum d₀ d₁] using hder
  have hq : ∀ t, HasDerivAt q (v t) t := fun t ↦ by
    have hd0 : HasDerivAt (fun s ↦ Real.cos (Real.sqrt 2 * s))
        (-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) t := by
      have h1 := ((hasDerivAt_id t).const_mul (Real.sqrt 2)).cos
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    exact hrec _ _ _ _ t hd0 (hasDerivAt_const t 0)
  have hv : ∀ t, HasDerivAt v (a t) t := fun t ↦ by
    have hd0 : HasDerivAt (fun s ↦ -Real.sqrt 2 * Real.sin (Real.sqrt 2 * s))
        (-2 * Real.cos (Real.sqrt 2 * t)) t := by
      have h1 := (((hasDerivAt_id t).const_mul (Real.sqrt 2)).sin).const_mul (-Real.sqrt 2)
      refine h1.congr_deriv ?_
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        rw [← sq, one_sq_sqrt_two]
      calc -Real.sqrt 2 * (Real.cos (Real.sqrt 2 * t) * (Real.sqrt 2 * 1))
          = -(Real.sqrt 2 * Real.sqrt 2) * Real.cos (Real.sqrt 2 * t) := by ring
        _ = -2 * Real.cos (Real.sqrt 2 * t) := by rw [hsq]
    exact hrec _ _ _ _ t hd0 (hasDerivAt_const t 0)
  have hderiv_f : ∀ i x, deriv (f i) x = 2 * α i * x := fun i x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ α i * y ^ 2) (2 * α i * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (α i)).congr_deriv (by simp; ring)
    exact h1.deriv
  have hcan : IsCanonicalEL (separatedPotential f) q v a := by
    rw [isCanonicalEL_iff]
    refine ⟨hq, hv, fun t ↦ ?_⟩
    ext i
    rw [PiLp.add_apply, PiLp.zero_apply, ← partialDeriv_apply,
      partialDeriv_separatedPotential (fun k ↦ hfDiff k ((q t).ofLp k)) i, hderiv_f]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [q, a, α, Matrix.cons_val_zero]; ring
    · simp only [q, a, α, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hquad : IsQuadraticEL A Utilde q v a :=
    (isQuadraticEL_iff_isCanonicalEL_separated hdet hfDiff hcompat).mpr hcan
  have hgen_sep : IsGeneralEL (canonicalLagrangian (separatedPotential f)) q v :=
    (isGeneralEL_canonicalLagrangian_iff (differentiable_separatedPotential hfDiff) hq hv).mpr hcan
  have hnot_gen : ¬ IsGeneralEL (quadraticLagrangian A Utilde) q v := by
    intro hgen
    rw [isGeneralEL_quadraticLagrangian_iff A (hUtC2.differentiable (by norm_num)) hq hv,
      isQuadraticEL_iff] at hgen
    have h0 := congrFun (hgen.2.2 0) 1
    have hsym : (1 / 2 : ℝ) • (A + Aᵀ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, nonSymmExampleMatrix_apply, Matrix.transpose_apply] <;> ring
    have hgrad1 : (gradient Utilde (q 0)).ofLp 1 = -2 := by
      rw [← partialDeriv_apply, partialDeriv_inverseQuadraticPotential hα 0 (q 0) 1]
      simp [A, α, q, nonSymmExampleMatrix_apply]
    simp only [hsym, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, hgrad1] at h0
    simp only [a, mul_zero, Real.cos_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  exact ⟨hnsym, hdet, hUtC2, hfC2, hcompat, hcan, hquad, hgen_sep, hnot_gen⟩

/-! ### Discrepancy 8: Necessity of off-diagonal coupling in Proposition 5.2 -/

/-- Counterexample showing that without a column off-diagonal coupling hypothesis such as
`HasOffDiagColEntry A`, an invertible non-symmetric matrix `A = [[1, 1], [0, 1]]` and `C²`
potential `Ũ(q) = q₁³` satisfy `NonSymmCompatCond A Utilde f` with `f₁(x) = x³`, `f₂(x) = 0`,
yet neither `f₁'` is affine nor `Ũ` is quadratic. -/
theorem erratum_inverse_quadratic_without_offDiag_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 3, fun _ ↦ 0]
    let Utilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ q.ofLp 0 ^ 3
    ¬ A.IsSymm ∧ IsUnit A.det ∧ ¬ HasOffDiagColEntry A ∧
      ContDiff ℝ 2 Utilde ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧ NonSymmCompatCond A Utilde f ∧
      ¬ ∃ (α β : Fin 2 → ℝ) (C : ℝ),
        (∀ i x, deriv (f i) x = 2 * α i * x + β i) ∨
        (∀ q, Utilde q = inverseQuadraticPotential A α β C q) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 3, fun _ ↦ 0]
  let Utilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ q.ofLp 0 ^ 3
  have hnsym : ¬ A.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [A, Matrix.transpose_apply] at h01
  have hdet : IsUnit A.det := by
    rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by norm_num [A])
  have hno_col : ¬ HasOffDiagColEntry A := by
    rw [hasOffDiagColEntry_iff]
    intro h
    rcases h 0 with ⟨k, hk0, hAk0⟩
    fin_cases k
    · exact hk0 rfl
    · norm_num [A] at hAk0
  have hUtC2 : ContDiff ℝ 2 Utilde := ((coord_two_clm 0).contDiff (n := 2)).pow 3
  have hfC2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ by
    fin_cases i
    · exact contDiff_id.pow 3
    · exact contDiff_const
  have hcompat : NonSymmCompatCond A Utilde f := by
    rw [nonSymmCompatCond_iff]
    intro q i
    have hfd : HasFDerivAt Utilde ((3 * q.ofLp 0 ^ 2) • coord_two_clm 0) q := by
      refine (((coord_two_clm 0).hasFDerivAt (x := q)).pow 3).congr_fderiv ?_
      ext w; simp [coord_two_clm]
    have hpd : partialDeriv Utilde i q = if i = 0 then 3 * q.ofLp 0 ^ 2 else 0 := by
      rw [partialDeriv_eq_fderiv, hfd.fderiv]
      fin_cases i <;> simp [coord_two_clm]
    have hd0 : ∀ x : ℝ, deriv (f 0) x = 3 * x ^ 2 := fun x ↦ by
      simp [f, (hasDerivAt_pow 3 x).deriv]
    have hd1 : ∀ x : ℝ, deriv (f 1) x = 0 := fun x ↦ by
      simp [f, (hasDerivAt_const x (0 : ℝ)).deriv]
    rw [hpd, Fin.sum_univ_two, hd0, hd1]
    fin_cases i <;> simp [A]
  refine ⟨hnsym, hdet, hno_col, hUtC2, hfC2, hcompat, ?_⟩
  rintro ⟨α, β, C, hlin | hquad⟩
  · have h0 := hlin 0 0
    have h1 := hlin 0 1
    have hm1 := hlin 0 (-1)
    have hderiv0 : ∀ x : ℝ, deriv (f 0) x = 3 * x ^ 2 := fun x ↦ by
      simp [f, (hasDerivAt_pow 3 x).deriv]
    rw [hderiv0] at h0 h1 hm1
    norm_num at h0 h1 hm1
    linarith
  · have ev := fun t : ℝ ↦ hquad (WithLp.toLp 2 ![t, 0])
    have e0 := ev 0
    have e1 := ev 1
    have em1 := ev (-1)
    have e2 := ev 2
    dsimp only [Utilde, A] at e0 e1 em1 e2
    simp only [inverseQuadraticPotential_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_mul] at e0 e1 em1 e2
    norm_num at e0 e1 em1 e2
    linarith

/-! ### Discrepancy 9: Non-empty configuration space (`1 ≤ n`) in Theorems 3.3 and 3.4 -/

/-- Counterexample showing that the hypothesis `1 ≤ n` in `weak_spectral_separation`,
`weak_spectral_separation_of_sameEulerLagrangeEqs`, and `full_spectral_separation_with_const` is
necessary: when `n = 0`, `A = 1`, `F = SpectralFramework.ofIsSymm hA` has `F.numBlocks = 0`,
`U ≡ 1` and `Ũ ≡ 0` satisfy `SameEulerLagrangeEqs A U Utilde` and the spectral partial-derivative
compatibility condition vacuously, yet `U 0 = 1 ≠ 0 = ∑ k, H k (...)`. -/
theorem erratum_weakSeparation_dimZero_counterexample :
    let A : Matrix (Fin 0) (Fin 0) ℝ := 1
    let hA : A.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_one]
    let F : SpectralFramework A := SpectralFramework.ofIsSymm hA
    let U : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 1
    let Utilde : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 0
    A.IsSymm ∧ IsUnit A.det ∧ F.numBlocks = 0 ∧ Function.Injective F.eigenvalue ∧
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 Utilde ∧ SameEulerLagrangeEqs A U Utilde ∧
      (∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
        F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x) ∧
      (¬ ∃ H : (k : Fin F.numBlocks) → EuclideanSpace ℝ (F.BlockIdx k) → ℝ,
        ∀ q, U q = ∑ k, H k (F.blockCoord k (spectralCoord F.Q q))) ∧
      (¬ ∃ f : Fin 0 → ℝ → ℝ,
        ∀ q, U q = ∑ k, f k ((spectralCoord F.Q q).ofLp k)) := by
  dsimp only
  let A : Matrix (Fin 0) (Fin 0) ℝ := 1
  let hA : A.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_one]
  let F : SpectralFramework A := SpectralFramework.ofIsSymm hA
  let U : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 1
  let Utilde : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 0
  have hdet : IsUnit A.det := by simp [A]
  have hnum : F.numBlocks = 0 := SpectralFramework.ofIsSymm_numBlocks_zero hA
  have hInj : Function.Injective F.eigenvalue := fun i _ _ ↦ Fin.elim0 i
  have hEq : SameEulerLagrangeEqs A U Utilde := by
    rw [sameEulerLagrangeEqs_iff]
    intro q a
    constructor <;> intro _ <;> ext i <;> exact Fin.elim0 i
  have hcompat : ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
      F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x := fun _ i ↦ Fin.elim0 i
  refine ⟨hA, hdet, hnum, hInj, contDiff_const, contDiff_const, hEq, hcompat, ?_, ?_⟩
  · rintro ⟨H, hU⟩
    have h0 := hU 0
    have hzero : ∑ k : Fin F.numBlocks, H k (F.blockCoord k (spectralCoord F.Q 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        False.elim (Nat.not_lt_zero k.1 (Nat.lt_of_lt_of_eq k.2 hnum))
    rw [hzero] at h0
    norm_num [U] at h0
  · rintro ⟨f, hU⟩
    have h0 := hU 0
    rw [Fin.sum_univ_zero] at h0
    norm_num [U] at h0

/-! ### Discrepancy 10: Non-degeneracy hypotheses in Proposition 4.1 (`prop:avlavtHH`) -/

/-- Counterexample showing that both `μ ≠ 0` and `v ≠ 0` (`q_{1:n-1} ≠ 0`) are necessary in the
eigenspace characterization `mem_eigenspace_d_iff` (and `v ≠ 0` in
`finrank_henonHeilesDegenerateSubspace`) of Proposition 4.1 (`prop:avlavtHH`):
(1) when `μ = 0` (even with `v ≠ 0`), `w = e_{n}` is a `d`-eigenvector outside
`henonHeilesDegenerateSubspace v`;
(2) when `v = 0` (even with `μ ≠ 0`), `w = e_{n}` is a `d`-eigenvector outside
`henonHeilesDegenerateSubspace 0`, and `dim (henonHeilesDegenerateSubspace 0) = m + 1 ≠ m`. -/
theorem erratum_henonHeiles_eigenspace_d_nondegen_counterexample (m : ℕ) (d : ℝ) :
    let v₁ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin (m + 2)) := EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)
    (v₁ ≠ 0 ∧ henonHeilesBorderedMatrix d 0 v₁ *ᵥ w.ofLp = d • w.ofLp ∧
      w ∉ henonHeilesDegenerateSubspace v₁) ∧
    ((1 : ℝ) ≠ 0 ∧ henonHeilesBorderedMatrix d 1 (0 : EuclideanSpace ℝ (Fin (m + 1))) *ᵥ w.ofLp =
      d • w.ofLp ∧
      w ∉ henonHeilesDegenerateSubspace (0 : EuclideanSpace ℝ (Fin (m + 1))) ∧
      Module.finrank ℝ (henonHeilesDegenerateSubspace (0 : EuclideanSpace ℝ (Fin (m + 1)))) =
        m + 1) := by
  dsimp only
  let v₁ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin (m + 2)) := EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)
  have hv₁ : v₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z.ofLp 0) h
    simp [v₁] at h0
  have hw_not_mem : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), w ∉ henonHeilesDegenerateSubspace v :=
    fun v h ↦ by
      have hw0 := ((mem_henonHeilesDegenerateSubspace_iff v w).mp h).1
      simp [w] at hw0
  have hmul_zero_mu : henonHeilesBorderedMatrix d 0 v₁ *ᵥ w.ofLp = d • w.ofLp := by
    ext r
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ (Fin.last (m + 1)),
        Fin.succAbove_last, w]
    · simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ (Fin.last (m + 1)),
        Fin.succAbove_last, w, Fin.castSucc_ne_last]
  have hmul_zero_v :
      henonHeilesBorderedMatrix d 1 (0 : EuclideanSpace ℝ (Fin (m + 1))) *ᵥ w.ofLp =
        d • w.ofLp := by
    ext r
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ (Fin.last (m + 1)),
        Fin.succAbove_last, w]
    · simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ (Fin.last (m + 1)),
        Fin.succAbove_last, w, Fin.castSucc_ne_last]
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ]
      henonHeilesDegenerateSubspace (0 : EuclideanSpace ℝ (Fin (m + 1))) :=
    { toFun := fun y ↦ ⟨WithLp.toLp 2 (Fin.lastCases 0 fun i ↦ y.ofLp i), by
        simp [mem_henonHeilesDegenerateSubspace_iff]⟩
      invFun := fun u ↦ WithLp.toLp 2 (fun i ↦ u.1.ofLp i.castSucc)
      map_add' := fun y₁ y₂ ↦ by
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c y ↦ by
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      left_inv := fun y ↦ by ext i; simp
      right_inv := fun u ↦ by
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [((mem_henonHeilesDegenerateSubspace_iff _ _).mp u.2).1]
        · simp }
  have hfin : Module.finrank ℝ
      (henonHeilesDegenerateSubspace (0 : EuclideanSpace ℝ (Fin (m + 1)))) = m + 1 := by
    rw [← e.finrank_eq, finrank_euclideanSpace_fin]
  exact ⟨⟨hv₁, hmul_zero_mu, hw_not_mem v₁⟩,
    ⟨one_ne_zero, hmul_zero_v, hw_not_mem 0, hfin⟩⟩

end Papers.arxiv_2605_15679
