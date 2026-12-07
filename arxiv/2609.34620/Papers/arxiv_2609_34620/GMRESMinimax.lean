module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Outrata, Aman Rani, "Spectral
   analysis of a class of IRK stage preconditioners for linear wave equations",
   arXiv:2609.34620, https://arxiv.org/abs/2609.34620. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Subadditive

/-!
# Ideal GMRES Polynomial Minimax Bounds, Boundary Reduction, and Fekete Convergence Rate

For preconditioned diagonalizable linear systems $C x = b$ over $\mathbb{C}$ with
$C = S \mathrm{diag}(\lambda_1, \dots, \lambda_d) S^{-1}$, this module formalizes the ideal GMRES
residual polynomial convergence bound, proves that the discrete polynomial minimax problem attains
its minimum in $\mathcal{P}_\ell^{(1)}(\mathbb{C})$, establishes the complex maximum-modulus
boundary reduction for arbitrary nonempty compact spectral enclosures, and proves Fekete's
submultiplicative limit theorem for the asymptotic polynomial convergence factor
$\rho_{\mathrm{est}}$ under standard Lean axioms.

## Main declarations

- **Discrete minimax residual polynomial problem and attainment**:
  `Papers.arxiv_2609_34620.polyMaxOnDiscrete`,
  `Papers.arxiv_2609_34620.discreteMinimaxValue`,
  `Papers.arxiv_2609_34620.isLeast_discreteMinimaxValue`,
  `Papers.arxiv_2609_34620.gmres_residual_le_l2CondNumber_mul_discreteMinimaxValue`,
  `Papers.arxiv_2609_34620.gmres_residual_div_le_l2CondNumber_mul_discreteMinimaxValue`.
- **Non-discrete compact set minimax and complex boundary maximum modulus**:
  `Papers.arxiv_2609_34620.polySupOnSet`,
  `Papers.arxiv_2609_34620.setMinimaxValue`,
  `Papers.arxiv_2609_34620.nonempty_frontier_of_isCompact`,
  `Papers.arxiv_2609_34620.isCompact_frontier_of_isCompact`,
  `Papers.arxiv_2609_34620.polySupOnSet_eq_frontier`,
  `Papers.arxiv_2609_34620.setMinimaxValue_eq_frontier`,
  `Papers.arxiv_2609_34620.discreteMinimaxValue_le_setMinimaxValue_frontier`,
  `Papers.arxiv_2609_34620.gmres_residual_div_le_setMinimaxValue_frontier`.
- **Fekete submultiplicative limit and asymptotic convergence factor $\rho_{\mathrm{est}}$**:
  `Papers.arxiv_2609_34620.setMinimaxValue_add_le_mul`,
  `Papers.arxiv_2609_34620.asymptoticConvRate`,
  `Papers.arxiv_2609_34620.asymptoticConvRate_eq_frontier`,
  `Papers.arxiv_2609_34620.pow_asymptoticConvRate_le_setMinimaxValue`,
  `Papers.arxiv_2609_34620.tendsto_setMinimaxValue_rpow_inv_atTop`,
  `Papers.arxiv_2609_34620.setMinimaxValue_closedBall_le`,
  `Papers.arxiv_2609_34620.asymptoticConvRate_closedBall_le`.

## Source correspondence

- `IRK_HyperbTAI.tex`, Section 1.2 (lines 148–175) and Section 4 (lines 503–508):
  - Eq. (7): `polyMaxOnDiscrete`, `polyMaxOnDiscrete_def`,
    `polyMaxOnDiscrete_nonneg`, `polyMaxOnDiscrete_one`, `polyMaxOnDiscrete_mul_le`,
    `discreteMinimaxValue`, `discreteMinimaxValue_def`, `discreteMinimaxValue_zero`,
    `discreteMinimaxValue_nonneg`, `discreteMinimaxValue_le_one`, `discreteMinimaxValue_antitone`,
    `discreteMinimaxValue_eq_one_of_exists_eq_zero`, `discreteMinimaxValue_eq_zero_of_card_le`,
    `isLeast_discreteMinimaxValue`, `gmres_residual_le_l2CondNumber_mul_discreteMinimaxValue`,
    `gmres_residual_div_le_l2CondNumber_mul_discreteMinimaxValue`.
  - Eq. (8) and Footnote 2: `polySupOnSet`,
    `polySupOnSet_def`, `setMinimaxValue`, `setMinimaxValue_def`, `nonempty_frontier_of_isCompact`,
    `isCompact_frontier_of_isCompact`, `polySupOnSet_eq_frontier`, `setMinimaxValue_eq_frontier`,
    `discreteMinimaxValue_le_setMinimaxValue_frontier`,
    `gmres_residual_le_setMinimaxValue_frontier`, `gmres_residual_div_le_setMinimaxValue_frontier`.
  - Eq. (9) and line 166: `setMinimaxValue_add_le_mul`,
    `asymptoticConvRate`, `asymptoticConvRate_def`, `asymptoticConvRate_nonneg`,
    `asymptoticConvRate_le_one`, `asymptoticConvRate_eq_frontier`,
    `pow_asymptoticConvRate_le_setMinimaxValue`, `tendsto_setMinimaxValue_rpow_inv_atTop`,
    `setMinimaxValue_closedBall_le`, `asymptoticConvRate_closedBall_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34620

open Polynomial Filter Topology

/-! ### Residual polynomial multiplication and finite-root vanishing -/

private lemma residualPolySet_mul_mem {R : Type*} [CommRing R] {ℓ₁ ℓ₂ : ℕ} {p q : R[X]}
    (hp : p ∈ Polynomial.residualPolySet R ℓ₁) (hq : q ∈ Polynomial.residualPolySet R ℓ₂) :
    p * q ∈ Polynomial.residualPolySet R (ℓ₁ + ℓ₂) := by
  rw [Polynomial.mem_residualPolySet_iff] at hp hq ⊢
  refine ⟨Polynomial.mem_degreeLE.mpr ?_, by rw [eval_mul, hp.2, hq.2, mul_one]⟩
  exact (degree_mul_le p q).trans (by
    simpa [WithBot.coe_add] using
      add_le_add (Polynomial.mem_degreeLE.mp hp.1) (Polynomial.mem_degreeLE.mp hq.1))

private lemma residualPolySet_pow_mem {R : Type*} [CommRing R] {p : R[X]} {m ℓ : ℕ}
    (hp : p ∈ Polynomial.residualPolySet R m) :
    p ^ ℓ ∈ Polynomial.residualPolySet R (ℓ * m) := by
  induction ℓ with
  | zero => simpa using Polynomial.one_mem_residualPolySet (R := R) 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact residualPolySet_mul_mem ih hp

private lemma prod_one_sub_inv_mul_X_mem_residualPolySet (S : Finset ℂ) {ℓ : ℕ}
    (hcard : S.card ≤ ℓ) :
    (∏ μ ∈ S, (1 - Polynomial.C μ⁻¹ * Polynomial.X)) ∈ Polynomial.residualPolySet ℂ ℓ := by
  classical
  refine Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr ?_, ?_⟩
  · refine (Polynomial.degree_prod_le S fun μ ↦ 1 - Polynomial.C μ⁻¹ * Polynomial.X).trans ?_
    have hterm : ∀ μ ∈ S, (1 - Polynomial.C μ⁻¹ * Polynomial.X).degree ≤ (1 : WithBot ℕ) := by
      intro μ _
      refine (degree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (degree_C_mul_X_le μ⁻¹).trans le_rfl
    refine (Finset.sum_le_sum hterm).trans ?_
    simpa using (WithBot.coe_le_coe.mpr hcard)
  · rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one fun μ _ ↦ by simp

/-! ### Discrete minimax residual polynomial problem and attainment -/

section DiscreteMinimax

/-- Maximum modulus $\max_{i \in d} |p(\lambda_i)|$ of a complex polynomial $p$ on an indexed
family $\lambda : d \to \mathbb{C}$. -/
noncomputable def polyMaxOnDiscrete {d : Type*} (lam : d → ℂ) (p : ℂ[X]) : ℝ :=
  sSup (Set.range fun i : d ↦ ‖p.eval (lam i)‖)

/-- Definitional expansion of `polyMaxOnDiscrete`. -/
theorem polyMaxOnDiscrete_def {d : Type*} (lam : d → ℂ) (p : ℂ[X]) :
    polyMaxOnDiscrete lam p = sSup (Set.range fun i : d ↦ ‖p.eval (lam i)‖) := by rfl

private lemma bddAbove_range_norm_eval {d : Type*} [Finite d] (lam : d → ℂ) (p : ℂ[X]) :
    BddAbove (Set.range fun i : d ↦ ‖p.eval (lam i)‖) :=
  (Set.finite_range _).bddAbove

/-- Pointwise evaluation bound `‖p.eval (lam i)‖ ≤ polyMaxOnDiscrete lam p`. -/
theorem norm_eval_le_polyMaxOnDiscrete {d : Type*} [Finite d] (lam : d → ℂ) (p : ℂ[X]) (i : d) :
    ‖p.eval (lam i)‖ ≤ polyMaxOnDiscrete lam p :=
  le_csSup (bddAbove_range_norm_eval lam p) ⟨i, rfl⟩

/-- Upper-bound characterization of `polyMaxOnDiscrete` on a nonempty finite index type. -/
@[simp, grind =] theorem polyMaxOnDiscrete_le_iff {d : Type*} [Finite d] [Nonempty d]
    {lam : d → ℂ} {p : ℂ[X]} {M : ℝ} :
    polyMaxOnDiscrete lam p ≤ M ↔ ∀ i : d, ‖p.eval (lam i)‖ ≤ M := by
  rw [polyMaxOnDiscrete_def, csSup_le_iff (bddAbove_range_norm_eval lam p) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Nonnegativity of `polyMaxOnDiscrete` on a nonempty finite index type. -/
theorem polyMaxOnDiscrete_nonneg {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ) (p : ℂ[X]) :
    0 ≤ polyMaxOnDiscrete lam p := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  exact (norm_nonneg _).trans (norm_eval_le_polyMaxOnDiscrete lam p i₀)

/-- At the constant polynomial $1$, `polyMaxOnDiscrete` evaluates to $1$ on nonempty $d$. -/
@[simp, grind =] theorem polyMaxOnDiscrete_one {d : Type*} [Finite d] [Nonempty d]
    (lam : d → ℂ) : polyMaxOnDiscrete lam 1 = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine le_antisymm (polyMaxOnDiscrete_le_iff.mpr fun i ↦ by simp) ?_
  simpa using norm_eval_le_polyMaxOnDiscrete lam 1 i₀

/-- At the zero polynomial $0$, `polyMaxOnDiscrete` evaluates to $0$ on nonempty $d$. -/
@[simp, grind =] theorem polyMaxOnDiscrete_zero {d : Type*} [Finite d] [Nonempty d]
    (lam : d → ℂ) : polyMaxOnDiscrete lam 0 = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine le_antisymm (polyMaxOnDiscrete_le_iff.mpr fun i ↦ by simp) ?_
  simpa using norm_eval_le_polyMaxOnDiscrete lam 0 i₀

/-- Submultiplicativity of `polyMaxOnDiscrete` under polynomial multiplication. -/
theorem polyMaxOnDiscrete_mul_le {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ)
    (p q : ℂ[X]) :
    polyMaxOnDiscrete lam (p * q) ≤ polyMaxOnDiscrete lam p * polyMaxOnDiscrete lam q := by
  refine polyMaxOnDiscrete_le_iff.mpr fun i ↦ ?_
  rw [eval_mul, norm_mul]
  exact mul_le_mul (norm_eval_le_polyMaxOnDiscrete lam p i)
    (norm_eval_le_polyMaxOnDiscrete lam q i) (norm_nonneg _) (polyMaxOnDiscrete_nonneg lam p)

/-- Discrete polynomial minimax value
$\inf_{\varphi \in \mathcal{P}_\ell^{(1)}(\mathbb{C})} \max_{i \in d} |\varphi(\lambda_i)|$. -/
noncomputable def discreteMinimaxValue {d : Type*} (lam : d → ℂ) (ℓ : ℕ) : ℝ :=
  sInf (polyMaxOnDiscrete lam '' Polynomial.residualPolySet ℂ ℓ)

/-- Definitional expansion of `discreteMinimaxValue`. -/
theorem discreteMinimaxValue_def {d : Type*} (lam : d → ℂ) (ℓ : ℕ) :
    discreteMinimaxValue lam ℓ =
      sInf (polyMaxOnDiscrete lam '' Polynomial.residualPolySet ℂ ℓ) := by rfl

private lemma bddBelow_image_polyMaxOnDiscrete {d : Type*} [Finite d] [Nonempty d]
    (lam : d → ℂ) (ℓ : ℕ) :
    BddBelow (polyMaxOnDiscrete lam '' Polynomial.residualPolySet ℂ ℓ) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact polyMaxOnDiscrete_nonneg lam p⟩

/-- Every residual polynomial $p \in \mathcal{P}_\ell^{(1)}(\mathbb{C})$ bounds
`discreteMinimaxValue lam ℓ` from above. -/
theorem discreteMinimaxValue_le_of_mem {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ)
    {ℓ : ℕ} {p : ℂ[X]} (hp : p ∈ Polynomial.residualPolySet ℂ ℓ) :
    discreteMinimaxValue lam ℓ ≤ polyMaxOnDiscrete lam p :=
  csInf_le (bddBelow_image_polyMaxOnDiscrete lam ℓ) ⟨p, hp, rfl⟩

/-- Nonnegativity of `discreteMinimaxValue` on a nonempty finite index type. -/
theorem discreteMinimaxValue_nonneg {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ) (ℓ : ℕ) :
    0 ≤ discreteMinimaxValue lam ℓ :=
  le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ, rfl⟩⟩ <| by
    rintro _ ⟨p, -, rfl⟩
    exact polyMaxOnDiscrete_nonneg lam p

/-- Upper bound `discreteMinimaxValue lam ℓ ≤ 1` witnessed by the constant polynomial $1$. -/
theorem discreteMinimaxValue_le_one {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ) (ℓ : ℕ) :
    discreteMinimaxValue lam ℓ ≤ 1 :=
  (discreteMinimaxValue_le_of_mem lam (Polynomial.one_mem_residualPolySet ℓ)).trans_eq
    (polyMaxOnDiscrete_one lam)

/-- At degree $\ell = 0$, `discreteMinimaxValue` equals $1$ on nonempty $d$. -/
@[simp, grind =] theorem discreteMinimaxValue_zero {d : Type*} [Finite d] [Nonempty d]
    (lam : d → ℂ) : discreteMinimaxValue lam 0 = 1 := by
  refine le_antisymm (discreteMinimaxValue_le_one lam 0) ?_
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet 0, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp
  have hq0 : q = 0 := by
    rw [Polynomial.mem_degreeLT, Nat.cast_zero, Nat.WithBot.lt_zero_iff,
      Polynomial.degree_eq_bot] at hq
    exact hq
  simp [hq0]

/-- `discreteMinimaxValue` is antitone in the polynomial degree $\ell$. -/
theorem discreteMinimaxValue_antitone {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ) :
    Antitone (discreteMinimaxValue lam) := by
  intro ℓ₁ ℓ₂ hℓ
  have hsub : Polynomial.residualPolySet ℂ ℓ₁ ⊆ Polynomial.residualPolySet ℂ ℓ₂ := fun p hp ↦ by
    rw [Polynomial.mem_residualPolySet_iff] at hp ⊢
    exact ⟨Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr hℓ) hp.1, hp.2⟩
  exact csInf_le_csInf (bddBelow_image_polyMaxOnDiscrete lam ℓ₂)
    ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ₁, rfl⟩⟩ (Set.image_mono hsub)

/-- If $0$ lies among the eigenvalues $\lambda_i$, `discreteMinimaxValue lam ℓ = 1` for all
$\ell$. -/
theorem discreteMinimaxValue_eq_one_of_exists_eq_zero {d : Type*} [Finite d] (lam : d → ℂ)
    (h0 : ∃ i : d, lam i = 0) (ℓ : ℕ) : discreteMinimaxValue lam ℓ = 1 := by
  rcases h0 with ⟨i₀, hi₀⟩
  have hne : Nonempty d := ⟨i₀⟩
  refine le_antisymm (discreteMinimaxValue_le_one lam ℓ) ?_
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [Polynomial.mem_residualPolySet_iff] at hp
  have heval : ‖p.eval (lam i₀)‖ = 1 := by rw [hi₀, hp.2, norm_one]
  exact heval ▸ norm_eval_le_polyMaxOnDiscrete lam p i₀

/-- Exact vanishing of `discreteMinimaxValue` once $\ell$ reaches the number of distinct nonzero
eigenvalues. -/
theorem discreteMinimaxValue_eq_zero_of_card_le {d : Type*} [Fintype d] [Nonempty d]
    [DecidableEq ℂ] (lam : d → ℂ) (hne : ∀ i : d, lam i ≠ 0) {ℓ : ℕ}
    (hcard : (Finset.univ.image lam).card ≤ ℓ) : discreteMinimaxValue lam ℓ = 0 := by
  let S : Finset ℂ := Finset.univ.image lam
  let p : ℂ[X] := ∏ μ ∈ S, (1 - Polynomial.C μ⁻¹ * Polynomial.X)
  have hp_mem : p ∈ Polynomial.residualPolySet ℂ ℓ :=
    prod_one_sub_inv_mul_X_mem_residualPolySet S hcard
  have hp_zero : polyMaxOnDiscrete lam p = 0 := by
    refine le_antisymm (polyMaxOnDiscrete_le_iff.mpr fun i ↦ ?_) (polyMaxOnDiscrete_nonneg lam p)
    have hiS : lam i ∈ S := Finset.mem_image_of_mem lam (Finset.mem_univ i)
    have hroot : p.eval (lam i) = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero hiS ?_
      simp [inv_mul_cancel₀ (hne i)]
    simp [hroot]
  exact le_antisymm ((discreteMinimaxValue_le_of_mem lam hp_mem).trans_eq hp_zero)
    (discreteMinimaxValue_nonneg lam ℓ)

private lemma exists_minimizer_residualPolySet_of_lt_card {d : Type*} [Fintype d] [Nonempty d]
    [DecidableEq ℂ] (lam : d → ℂ) {ℓ : ℕ}
    (hcard : ℓ + 1 ≤ (Finset.univ.image lam).card) :
    ∃ p ∈ Polynomial.residualPolySet ℂ ℓ,
      ∀ r ∈ Polynomial.residualPolySet ℂ ℓ, polyMaxOnDiscrete lam p ≤ polyMaxOnDiscrete lam r := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let evalCoeff : (Fin ℓ → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun c μ ↦ ∑ j : Fin ℓ, c j * (μ.1 : ℂ) ^ ((j : ℕ) + 1)
      map_add' := fun c₁ c₂ ↦ by
        ext μ; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun α c ↦ by
        ext μ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker evalCoeff = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    let q : Polynomial.degreeLT ℂ ℓ := (Polynomial.degreeLTEquiv ℂ ℓ).symm c
    have hq_mem : q.1 ∈ Polynomial.degreeLT ℂ ℓ := q.2
    have hdegX : (Polynomial.X * q.1).natDegree ≤ ℓ := by
      rcases eq_or_ne q.1 0 with hq0 | hq0
      · rw [hq0, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le ℓ
      · have hlt : q.1.natDegree < ℓ :=
          (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp hq_mem)
        have hmul : (Polynomial.X * q.1).natDegree ≤ 1 + q.1.natDegree :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        omega
    have heval0 : ∀ μ ∈ S, (Polynomial.X * q.1).eval μ = 0 := by
      intro μ hμ
      have hμ0 := congr_fun hc ⟨μ, hμ⟩
      simp only [evalCoeff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hμ0
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_eq_sum_degreeLTEquiv hq_mem μ,
        LinearEquiv.apply_symm_apply, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hμ0
      rw [pow_succ]
      ring
    have hXq0 : Polynomial.X * q.1 = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Polynomial.X * q.1) S heval0
        (by omega)
    have hq0 : q.1 = 0 := (mul_eq_zero.mp hXq0).resolve_left Polynomial.X_ne_zero
    have hc0 : Polynomial.degreeLTEquiv ℂ ℓ q = 0 :=
      (Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero hq_mem).mpr hq0
    simpa [q] using hc0
  obtain ⟨_, _, hanti⟩ := evalCoeff.exists_antilipschitzWith hker
  let polyOfCoeff : (Fin ℓ → ℂ) → ℂ[X] :=
    fun c ↦ 1 - Polynomial.X * ((Polynomial.degreeLTEquiv ℂ ℓ).symm c).1
  have hpoly_mem : ∀ c : Fin ℓ → ℂ, polyOfCoeff c ∈ Polynomial.residualPolySet ℂ ℓ := fun c ↦
    Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr
      ⟨((Polynomial.degreeLTEquiv ℂ ℓ).symm c).1, ((Polynomial.degreeLTEquiv ℂ ℓ).symm c).2, rfl⟩
  have hpoly_eval : ∀ (c : Fin ℓ → ℂ) (z : ℂ),
      (polyOfCoeff c).eval z = 1 - ∑ j : Fin ℓ, c j * z ^ ((j : ℕ) + 1) := by
    intro c z
    let q : Polynomial.degreeLT ℂ ℓ := (Polynomial.degreeLTEquiv ℂ ℓ).symm c
    change (1 - Polynomial.X * q.1).eval z = _
    rw [eval_sub, eval_one, eval_mul, eval_X, Polynomial.eval_eq_sum_degreeLTEquiv q.2 z,
      LinearEquiv.apply_symm_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  let obj : (Fin ℓ → ℂ) → ℝ := fun c ↦ polyMaxOnDiscrete lam (polyOfCoeff c)
  have hobj_cont : Continuous obj := by
    have heq : obj = Finset.univ.sup' Finset.univ_nonempty
        (fun i : d ↦ fun c : Fin ℓ → ℂ ↦ ‖(polyOfCoeff c).eval (lam i)‖) := by
      ext c
      rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
      rfl
    rw [heq]
    refine Continuous.finset_sup' Finset.univ_nonempty fun i _ ↦ Continuous.norm ?_
    have hfun : (fun c : Fin ℓ → ℂ ↦ (polyOfCoeff c).eval (lam i)) =
        fun c ↦ 1 - ∑ j : Fin ℓ, c j * (lam i) ^ ((j : ℕ) + 1) := by
      ext c; exact hpoly_eval c (lam i)
    rw [hfun]
    fun_prop
  let sublvl : Set (Fin ℓ → ℂ) := {c | obj c ≤ 1}
  have h0_mem : (0 : Fin ℓ → ℂ) ∈ sublvl := by
    change polyMaxOnDiscrete lam (polyOfCoeff 0) ≤ 1
    have hp0 : polyOfCoeff 0 = 1 := by simp [polyOfCoeff]
    rw [hp0, polyMaxOnDiscrete_one]
  have hsub_closed : IsClosed sublvl := isClosed_le hobj_cont continuous_const
  have hsub_bdd : Bornology.IsBounded sublvl := by
    have himg : sublvl ⊆ evalCoeff ⁻¹' Metric.closedBall 0 2 := by
      intro c hc
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun μ ↦ ?_
      obtain ⟨i, _, hiμ⟩ := Finset.mem_image.mp (hS_sub μ.2)
      have hle1 : ‖(polyOfCoeff c).eval (lam i)‖ ≤ 1 :=
        (norm_eval_le_polyMaxOnDiscrete lam (polyOfCoeff c) i).trans hc
      rw [hiμ, hpoly_eval] at hle1
      change ‖∑ j : Fin ℓ, c j * (μ.1 : ℂ) ^ ((j : ℕ) + 1)‖ ≤ 2
      have htri : ‖∑ j : Fin ℓ, c j * (μ.1 : ℂ) ^ ((j : ℕ) + 1)‖ ≤
          1 + ‖(1 : ℂ) - ∑ j : Fin ℓ, c j * (μ.1 : ℂ) ^ ((j : ℕ) + 1)‖ := by
        simpa using norm_sub_le (1 : ℂ) (1 - ∑ j : Fin ℓ, c j * (μ.1 : ℂ) ^ ((j : ℕ) + 1))
      linarith
    exact (hanti.isBounded_preimage Metric.isBounded_closedBall).subset himg
  have hsub_comp : IsCompact sublvl := Metric.isCompact_of_isClosed_isBounded hsub_closed hsub_bdd
  obtain ⟨c_min, hc_min_mem, hc_min⟩ :=
    hsub_comp.exists_isMinOn ⟨0, h0_mem⟩ hobj_cont.continuousOn
  refine ⟨polyOfCoeff c_min, hpoly_mem c_min, fun r hr ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hr
  let c : Fin ℓ → ℂ := Polynomial.degreeLTEquiv ℂ ℓ ⟨q, hq⟩
  have hrc : polyOfCoeff c = 1 - Polynomial.X * q := by simp [polyOfCoeff, c]
  rw [← hrc]
  by_cases hc : obj c ≤ 1
  · exact hc_min hc
  · exact (hc_min_mem.trans (le_of_lt (not_le.mp hc)))

/-- **Minimum attainment theorem for the discrete GMRES polynomial minimax problem**: on a
nonempty finite index type $d$, `discreteMinimaxValue lam ℓ` is attained by an optimal residual
polynomial $\varphi \in \mathcal{P}_\ell^{(1)}(\mathbb{C})$. -/
theorem isLeast_discreteMinimaxValue {d : Type*} [Finite d] [Nonempty d] (lam : d → ℂ) (ℓ : ℕ) :
    IsLeast (polyMaxOnDiscrete lam '' Polynomial.residualPolySet ℂ ℓ)
      (discreteMinimaxValue lam ℓ) := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  suffices h : ∃ p ∈ Polynomial.residualPolySet ℂ ℓ,
      ∀ r ∈ Polynomial.residualPolySet ℂ ℓ,
        polyMaxOnDiscrete lam p ≤ polyMaxOnDiscrete lam r by
    obtain ⟨p, hp, hmin⟩ := h
    have hleast : IsLeast (polyMaxOnDiscrete lam '' Polynomial.residualPolySet ℂ ℓ)
        (polyMaxOnDiscrete lam p) := by
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact hmin r hr
    rwa [← hleast.csInf_eq] at hleast
  by_cases h0 : ∃ i : d, lam i = 0
  · refine ⟨1, Polynomial.one_mem_residualPolySet ℓ, fun r hr ↦ ?_⟩
    rcases h0 with ⟨i₀, hi₀⟩
    rw [polyMaxOnDiscrete_one]
    rw [Polynomial.mem_residualPolySet_iff] at hr
    have heval : ‖r.eval (lam i₀)‖ = 1 := by rw [hi₀, hr.2, norm_one]
    exact heval ▸ norm_eval_le_polyMaxOnDiscrete lam r i₀
  · push Not at h0
    by_cases hcard : (Finset.univ.image lam).card ≤ ℓ
    · let S : Finset ℂ := Finset.univ.image lam
      let p : ℂ[X] := ∏ μ ∈ S, (1 - Polynomial.C μ⁻¹ * Polynomial.X)
      refine ⟨p, prod_one_sub_inv_mul_X_mem_residualPolySet S hcard, fun r _ ↦ ?_⟩
      have hp0 : polyMaxOnDiscrete lam p = 0 := by
        refine le_antisymm (polyMaxOnDiscrete_le_iff.mpr fun i ↦ ?_)
          (polyMaxOnDiscrete_nonneg lam p)
        have hiS : lam i ∈ S := Finset.mem_image_of_mem lam (Finset.mem_univ i)
        have hroot : p.eval (lam i) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hiS (by simp [inv_mul_cancel₀ (h0 i)])
        simp [hroot]
      rw [hp0]
      exact polyMaxOnDiscrete_nonneg lam r
    · exact exists_minimizer_residualPolySet_of_lt_card lam (by omega)

/-- **Ideal GMRES convergence bound (multiplicative form)**: for nonsingular diagonalizable
$C = S \mathrm{diag}(\lambda) S^{-1}$, the $\ell$-th GMRES residual satisfies
$\|r_\ell\|_2 \le \kappa_2(S) \min_{\varphi \in \mathcal{P}_\ell^{(1)}(\mathbb{C})}
\max_{i \in d} |\varphi(\lambda_i)| \, \|r_0\|_2$. -/
theorem gmres_residual_le_l2CondNumber_mul_discreteMinimaxValue {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] {C S : Matrix d d ℂ} {lam : d → ℂ} (hC : IsUnit C)
    (hS : IsUnit S) (hdiag : C = S * Matrix.diagonal lam * S⁻¹)
    (b x₀ : EuclideanSpace ℂ d) (ℓ : ℕ) :
    ‖C.linearResidual b (C.gmresIterate b x₀ ℓ)‖ ≤
      S.l2CondNumber * discreteMinimaxValue lam ℓ * ‖C.linearResidual b x₀‖ := by
  obtain ⟨⟨p, hp_mem, hp_eq⟩, -⟩ := isLeast_discreteMinimaxValue lam ℓ
  have hbound := Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup hC hS hdiag b x₀ ℓ hp_mem
  dsimp only at hbound
  rw [← C.linearResidual_def b (C.gmresIterate b x₀ ℓ), ← C.linearResidual_def b x₀,
    ← polyMaxOnDiscrete_def lam p, hp_eq] at hbound
  exact hbound

/-- **Ideal GMRES convergence bound (relative residual ratio form)**: when the initial residual
$r_0 = b - C x_0$ is nonzero, $\|r_\ell\|_2 / \|r_0\|_2 \le \kappa_2(S) \,
\mathrm{discreteMinimaxValue}(\lambda, \ell)$. -/
theorem gmres_residual_div_le_l2CondNumber_mul_discreteMinimaxValue {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] {C S : Matrix d d ℂ} {lam : d → ℂ} (hC : IsUnit C)
    (hS : IsUnit S) (hdiag : C = S * Matrix.diagonal lam * S⁻¹)
    (b x₀ : EuclideanSpace ℂ d) (hr₀ : C.linearResidual b x₀ ≠ 0) (ℓ : ℕ) :
    ‖C.linearResidual b (C.gmresIterate b x₀ ℓ)‖ / ‖C.linearResidual b x₀‖ ≤
      S.l2CondNumber * discreteMinimaxValue lam ℓ :=
  (div_le_iff₀ (norm_pos_iff.mpr hr₀)).mpr
    (gmres_residual_le_l2CondNumber_mul_discreteMinimaxValue hC hS hdiag b x₀ ℓ)

end DiscreteMinimax

/-! ### Non-discrete compact set minimax and complex boundary maximum modulus -/

section NonDiscreteCompactMinimax

/-- Supremum $\sup_{z \in K} |p(z)|$ of a complex polynomial $p$ on $K \subseteq \mathbb{C}$. -/
noncomputable def polySupOnSet (K : Set ℂ) (p : ℂ[X]) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' K)

/-- Definitional expansion of `polySupOnSet`. -/
theorem polySupOnSet_def (K : Set ℂ) (p : ℂ[X]) :
    polySupOnSet K p = sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' K) := by rfl

private lemma bddAbove_image_norm_eval_of_isCompact {K : Set ℂ} (hK : IsCompact K) (p : ℂ[X]) :
    BddAbove ((fun z : ℂ ↦ ‖p.eval z‖) '' K) :=
  (hK.image p.continuous.norm).bddAbove

/-- Pointwise evaluation bound `‖p.eval z‖ ≤ polySupOnSet K p` on a compact set $K$. -/
theorem norm_eval_le_polySupOnSet {K : Set ℂ} (hK : IsCompact K) (p : ℂ[X]) {z : ℂ} (hz : z ∈ K) :
    ‖p.eval z‖ ≤ polySupOnSet K p :=
  le_csSup (bddAbove_image_norm_eval_of_isCompact hK p) ⟨z, hz, rfl⟩

/-- Upper-bound characterization of `polySupOnSet` on nonempty compact $K \subseteq \mathbb{C}$. -/
theorem polySupOnSet_le_iff {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) {p : ℂ[X]}
    {M : ℝ} : polySupOnSet K p ≤ M ↔ ∀ z ∈ K, ‖p.eval z‖ ≤ M := by
  rw [polySupOnSet_def, csSup_le_iff (bddAbove_image_norm_eval_of_isCompact hK p) (hK_ne.image _)]
  exact Set.forall_mem_image

/-- Nonnegativity of `polySupOnSet` on a nonempty compact set $K \subseteq \mathbb{C}$. -/
theorem polySupOnSet_nonneg {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) (p : ℂ[X]) :
    0 ≤ polySupOnSet K p := by
  rcases hK_ne with ⟨z₀, hz₀⟩
  exact (norm_nonneg _).trans (norm_eval_le_polySupOnSet hK p hz₀)

/-- At the constant polynomial $1$, `polySupOnSet K 1 = 1` for every nonempty compact $K$. -/
@[simp, grind =] theorem polySupOnSet_one {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    polySupOnSet K 1 = 1 := by
  rcases hK_ne with ⟨z₀, hz₀⟩
  refine le_antisymm ((polySupOnSet_le_iff ⟨z₀, hz₀⟩ hK).mpr fun z _ ↦ by simp) ?_
  simpa using norm_eval_le_polySupOnSet hK 1 hz₀

/-- Monotonicity of `polySupOnSet` with respect to set inclusion into a compact set. -/
theorem polySupOnSet_mono {K₁ K₂ : Set ℂ} (hK₁_ne : K₁.Nonempty) (hK₂ : IsCompact K₂)
    (hsub : K₁ ⊆ K₂) (p : ℂ[X]) : polySupOnSet K₁ p ≤ polySupOnSet K₂ p :=
  csSup_le_csSup (bddAbove_image_norm_eval_of_isCompact hK₂ p) (hK₁_ne.image _)
    (Set.image_mono hsub)

/-- Submultiplicativity of `polySupOnSet` on a nonempty compact set $K \subseteq \mathbb{C}$. -/
theorem polySupOnSet_mul_le {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) (p q : ℂ[X]) :
    polySupOnSet K (p * q) ≤ polySupOnSet K p * polySupOnSet K q := by
  refine (polySupOnSet_le_iff hK_ne hK).mpr fun z hz ↦ ?_
  rw [eval_mul, norm_mul]
  exact mul_le_mul (norm_eval_le_polySupOnSet hK p hz) (norm_eval_le_polySupOnSet hK q hz)
    (norm_nonneg _) (polySupOnSet_nonneg hK_ne hK p)

/-- Continuous polynomial minimax value
$\inf_{\varphi \in \mathcal{P}_\ell^{(1)}(\mathbb{C})} \sup_{z \in K} |\varphi(z)|$ over
$K \subseteq \mathbb{C}$. -/
noncomputable def setMinimaxValue (K : Set ℂ) (ℓ : ℕ) : ℝ :=
  sInf (polySupOnSet K '' Polynomial.residualPolySet ℂ ℓ)

/-- Definitional expansion of `setMinimaxValue`. -/
theorem setMinimaxValue_def (K : Set ℂ) (ℓ : ℕ) :
    setMinimaxValue K ℓ = sInf (polySupOnSet K '' Polynomial.residualPolySet ℂ ℓ) := by rfl

private lemma bddBelow_image_polySupOnSet {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K)
    (ℓ : ℕ) : BddBelow (polySupOnSet K '' Polynomial.residualPolySet ℂ ℓ) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact polySupOnSet_nonneg hK_ne hK p⟩

/-- Every residual polynomial $p \in \mathcal{P}_\ell^{(1)}(\mathbb{C})$ bounds
`setMinimaxValue K ℓ` from above on a nonempty compact set $K$. -/
theorem setMinimaxValue_le_of_mem {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K)
    {ℓ : ℕ} {p : ℂ[X]} (hp : p ∈ Polynomial.residualPolySet ℂ ℓ) :
    setMinimaxValue K ℓ ≤ polySupOnSet K p :=
  csInf_le (bddBelow_image_polySupOnSet hK_ne hK ℓ) ⟨p, hp, rfl⟩

/-- Nonnegativity of `setMinimaxValue` on a nonempty compact set $K \subseteq \mathbb{C}$. -/
theorem setMinimaxValue_nonneg {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) (ℓ : ℕ) :
    0 ≤ setMinimaxValue K ℓ :=
  le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ, rfl⟩⟩ <| by
    rintro _ ⟨p, -, rfl⟩
    exact polySupOnSet_nonneg hK_ne hK p

/-- Upper bound `setMinimaxValue K ℓ ≤ 1` on a nonempty compact set $K \subseteq \mathbb{C}$. -/
theorem setMinimaxValue_le_one {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) (ℓ : ℕ) :
    setMinimaxValue K ℓ ≤ 1 :=
  (setMinimaxValue_le_of_mem hK_ne hK (Polynomial.one_mem_residualPolySet ℓ)).trans_eq
    (polySupOnSet_one hK_ne hK)

/-- At degree $\ell = 0$, `setMinimaxValue K 0 = 1` on nonempty compact $K \subseteq \mathbb{C}$. -/
@[simp, grind =] theorem setMinimaxValue_zero {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    setMinimaxValue K 0 = 1 := by
  refine le_antisymm (setMinimaxValue_le_one hK_ne hK 0) ?_
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet 0, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp
  have hq0 : q = 0 := by
    rw [Polynomial.mem_degreeLT, Nat.cast_zero, Nat.WithBot.lt_zero_iff,
      Polynomial.degree_eq_bot] at hq
    exact hq
  simp [hq0, polySupOnSet_one hK_ne hK]

/-- Monotonicity of `setMinimaxValue` under inclusion of nonempty compact sets. -/
theorem setMinimaxValue_mono_set {K₁ K₂ : Set ℂ} (hK₁_ne : K₁.Nonempty) (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hsub : K₁ ⊆ K₂) (ℓ : ℕ) :
    setMinimaxValue K₁ ℓ ≤ setMinimaxValue K₂ ℓ := by
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (setMinimaxValue_le_of_mem hK₁_ne hK₁ hp).trans (polySupOnSet_mono hK₁_ne hK₂ hsub p)

/-- `setMinimaxValue K` is antitone in the polynomial degree $\ell$ for nonempty compact $K$. -/
theorem setMinimaxValue_antitone {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    Antitone (setMinimaxValue K) := by
  intro ℓ₁ ℓ₂ hℓ
  have hsub : Polynomial.residualPolySet ℂ ℓ₁ ⊆ Polynomial.residualPolySet ℂ ℓ₂ := fun p hp ↦ by
    rw [Polynomial.mem_residualPolySet_iff] at hp ⊢
    exact ⟨Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr hℓ) hp.1, hp.2⟩
  exact csInf_le_csInf (bddBelow_image_polySupOnSet hK_ne hK ℓ₂)
    ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ₁, rfl⟩⟩ (Set.image_mono hsub)

/-- Every nonempty bounded subset of $\mathbb{C}$ has nonempty topological boundary `frontier`. -/
theorem nonempty_frontier_of_isBounded {s : Set ℂ} (hs_ne : s.Nonempty)
    (hs_bdd : Bornology.IsBounded s) : (frontier s).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨hs_ne, fun h_univ ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp (h_univ ▸ hs_bdd)
  have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hmem
  linarith [le_max_left R 0]

/-- Every nonempty compact subset $K \subseteq \mathbb{C}$ has nonempty boundary `frontier K`. -/
theorem nonempty_frontier_of_isCompact {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    (frontier K).Nonempty :=
  nonempty_frontier_of_isBounded hK_ne hK.isBounded

/-- The boundary `frontier K` of a compact subset $K \subseteq \mathbb{C}$ is compact. -/
theorem isCompact_frontier_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (frontier K) :=
  hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset

/-- **Maximum modulus boundary theorem for polynomials on compact sets**: for every nonempty
compact set $K \subseteq \mathbb{C}$ and polynomial $p \in \mathbb{C}[X]$,
$\sup_{z \in K} |p(z)| = \sup_{z \in \partial K} |p(z)|$. -/
theorem polySupOnSet_eq_frontier {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) (p : ℂ[X]) :
    polySupOnSet K p = polySupOnSet (frontier K) p := by
  have hfr_ne : (frontier K).Nonempty := nonempty_frontier_of_isCompact hK_ne hK
  have hfr_comp : IsCompact (frontier K) := isCompact_frontier_of_isCompact hK
  refine le_antisymm ?_ (polySupOnSet_mono hfr_ne hK hK.isClosed.frontier_subset p)
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hK_ne p.continuous.norm.continuousOn
  refine (polySupOnSet_le_iff hK_ne hK).mpr fun z hz ↦ (hz₀max hz).trans ?_
  change ‖p.eval z₀‖ ≤ polySupOnSet (frontier K) p
  by_cases hz₀_int : z₀ ∈ interior K
  · let U : Set ℂ := connectedComponentIn (interior K) z₀
    have hU_sub_int : U ⊆ interior K := connectedComponentIn_subset (interior K) z₀
    have hU_sub_K : U ⊆ K := hU_sub_int.trans interior_subset
    have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀_int
    have hU_open : IsOpen U := isOpen_interior.connectedComponentIn
    have hU_pre : IsPreconnected U := isPreconnected_connectedComponentIn
    have hU_bdd : Bornology.IsBounded U := hK.isBounded.subset hU_sub_K
    have hclU_sub_K : closure U ⊆ K := hK.isClosed.closure_subset_iff.mpr hU_sub_K
    have hp_dc : DiffContOnCl ℂ (fun w : ℂ ↦ p.eval w) U := p.differentiable.diffContOnCl
    have hz₀_maxU : IsMaxOn (norm ∘ fun w : ℂ ↦ p.eval w) U z₀ := hz₀max.of_subset hU_sub_K
    have hconst := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn hU_pre hU_open hp_dc
      hz₀U hz₀_maxU
    obtain ⟨w, hw_frU⟩ := nonempty_frontier_of_isBounded ⟨z₀, hz₀U⟩ hU_bdd
    rw [frontier, hU_open.interior_eq] at hw_frU
    have hw_clU : w ∈ closure U := hw_frU.1
    have hw_not_U : w ∉ U := hw_frU.2
    have hw_not_int : w ∉ interior K := by
      intro hw_int
      have hconn_ins : IsPreconnected (insert w U) :=
        hU_pre.subset_closure (Set.subset_insert w U) (Set.insert_subset hw_clU subset_closure)
      have hsub_conn : insert w U ⊆ U :=
        hconn_ins.subset_connectedComponentIn (Set.mem_insert_of_mem w hz₀U)
          (Set.insert_subset hw_int hU_sub_int)
      exact hw_not_U (hsub_conn (Set.mem_insert w U))
    have hw_frK : w ∈ frontier K := by
      rw [frontier, hK.isClosed.closure_eq]
      exact ⟨hclU_sub_K hw_clU, hw_not_int⟩
    have hnorm_eq : ‖p.eval w‖ = ‖p.eval z₀‖ := hconst hw_clU
    rw [← hnorm_eq]
    exact norm_eval_le_polySupOnSet hfr_comp p hw_frK
  · have hz₀_frK : z₀ ∈ frontier K := by
      rw [frontier, hK.isClosed.closure_eq]
      exact ⟨hz₀K, hz₀_int⟩
    exact norm_eval_le_polySupOnSet hfr_comp p hz₀_frK

/-- **Boundary reduction of the non-discrete GMRES polynomial minimax problem**: for every nonempty
compact set $K \subseteq \mathbb{C}$ and degree $\ell \in \mathbb{N}$,
`setMinimaxValue K ℓ = setMinimaxValue (frontier K) ℓ`. -/
theorem setMinimaxValue_eq_frontier {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) (ℓ : ℕ) :
    setMinimaxValue K ℓ = setMinimaxValue (frontier K) ℓ := by
  simp only [setMinimaxValue_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by rw [polySupOnSet_eq_frontier hK_ne hK p]

/-- **Discrete-to-continuous boundary minimax comparison**: if all eigenvalues $\lambda_i$ lie in a
compact $K \subseteq \mathbb{C}$, `discreteMinimaxValue lam ℓ ≤ setMinimaxValue (frontier K) ℓ`. -/
theorem discreteMinimaxValue_le_setMinimaxValue_frontier {d : Type*} [Finite d] [Nonempty d]
    {lam : d → ℂ} {K : Set ℂ} (hsub : Set.range lam ⊆ K) (hK : IsCompact K) (ℓ : ℕ) :
    discreteMinimaxValue lam ℓ ≤ setMinimaxValue (frontier K) ℓ := by
  have hK_ne : K.Nonempty := (Set.range_nonempty lam).mono hsub
  rw [← setMinimaxValue_eq_frontier hK_ne hK ℓ]
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  refine (discreteMinimaxValue_le_of_mem lam hp).trans ?_
  exact polyMaxOnDiscrete_le_iff.mpr fun i ↦ norm_eval_le_polySupOnSet hK p (hsub ⟨i, rfl⟩)

/-- **GMRES residual bound via the boundary minimax value (multiplicative form)**: if
$C = S \mathrm{diag}(\lambda) S^{-1}$ with $\mathrm{range}(\lambda) \subseteq K$ for compact $K$,
then $\|r_\ell\|_2 \le \kappa_2(S) \, \mathrm{setMinimaxValue}(\partial K, \ell) \, \|r_0\|_2$. -/
theorem gmres_residual_le_setMinimaxValue_frontier {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {C S : Matrix d d ℂ} {lam : d → ℂ} {K : Set ℂ} (hC : IsUnit C) (hS : IsUnit S)
    (hdiag : C = S * Matrix.diagonal lam * S⁻¹) (hsub : Set.range lam ⊆ K) (hK : IsCompact K)
    (b x₀ : EuclideanSpace ℂ d) (ℓ : ℕ) :
    ‖C.linearResidual b (C.gmresIterate b x₀ ℓ)‖ ≤
      S.l2CondNumber * setMinimaxValue (frontier K) ℓ * ‖C.linearResidual b x₀‖ :=
  (gmres_residual_le_l2CondNumber_mul_discreteMinimaxValue hC hS hdiag b x₀ ℓ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (discreteMinimaxValue_le_setMinimaxValue_frontier hsub hK ℓ)
        S.l2CondNumber_nonneg)
      (norm_nonneg _))

/-- **GMRES residual bound via the boundary minimax value (relative ratio form)**: when
$r_0 = b - C x_0 \ne 0$ and $\mathrm{range}(\lambda) \subseteq K$ for compact $K$,
$\|r_\ell\|_2 / \|r_0\|_2 \le \kappa_2(S) \, \mathrm{setMinimaxValue}(\partial K, \ell)$. -/
theorem gmres_residual_div_le_setMinimaxValue_frontier {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {C S : Matrix d d ℂ} {lam : d → ℂ} {K : Set ℂ} (hC : IsUnit C) (hS : IsUnit S)
    (hdiag : C = S * Matrix.diagonal lam * S⁻¹) (hsub : Set.range lam ⊆ K) (hK : IsCompact K)
    (b x₀ : EuclideanSpace ℂ d) (hr₀ : C.linearResidual b x₀ ≠ 0) (ℓ : ℕ) :
    ‖C.linearResidual b (C.gmresIterate b x₀ ℓ)‖ / ‖C.linearResidual b x₀‖ ≤
      S.l2CondNumber * setMinimaxValue (frontier K) ℓ :=
  (div_le_iff₀ (norm_pos_iff.mpr hr₀)).mpr
    (gmres_residual_le_setMinimaxValue_frontier hC hS hdiag hsub hK b x₀ ℓ)

end NonDiscreteCompactMinimax

/-! ### Fekete submultiplicative limit and asymptotic convergence factor $\rho_{\mathrm{est}}$ -/

section FeketeAsymptoticRate

/-- **Submultiplicativity of `setMinimaxValue`**: for nonempty compact $K \subseteq \mathbb{C}$,
`setMinimaxValue K (ℓ₁ + ℓ₂) ≤ setMinimaxValue K ℓ₁ * setMinimaxValue K ℓ₂`. -/
theorem setMinimaxValue_add_le_mul {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K)
    (ℓ₁ ℓ₂ : ℕ) :
    setMinimaxValue K (ℓ₁ + ℓ₂) ≤ setMinimaxValue K ℓ₁ * setMinimaxValue K ℓ₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / 3 := by linarith
  have hδ_lt_one : min (ε / 3) 1 ≤ 1 := min_le_right _ _
  set η : ℝ := min (ε / 3) 1
  have hη_pos : 0 < η := lt_min hδ zero_lt_one
  have hne₁ : (polySupOnSet K '' Polynomial.residualPolySet ℂ ℓ₁).Nonempty :=
    ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ₁, rfl⟩⟩
  have hne₂ : (polySupOnSet K '' Polynomial.residualPolySet ℂ ℓ₂).Nonempty :=
    ⟨_, ⟨1, Polynomial.one_mem_residualPolySet ℓ₂, rfl⟩⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ :=
    exists_lt_of_csInf_lt hne₁ (lt_add_of_pos_right (setMinimaxValue K ℓ₁) hη_pos)
  obtain ⟨_, ⟨q, hq, rfl⟩, hq_lt⟩ :=
    exists_lt_of_csInf_lt hne₂ (lt_add_of_pos_right (setMinimaxValue K ℓ₂) hη_pos)
  have hm₁_le1 : setMinimaxValue K ℓ₁ ≤ 1 := setMinimaxValue_le_one hK_ne hK ℓ₁
  have hm₂_le1 : setMinimaxValue K ℓ₂ ≤ 1 := setMinimaxValue_le_one hK_ne hK ℓ₂
  have hm₁_nn : 0 ≤ setMinimaxValue K ℓ₁ := setMinimaxValue_nonneg hK_ne hK ℓ₁
  have hpq : p * q ∈ Polynomial.residualPolySet ℂ (ℓ₁ + ℓ₂) := residualPolySet_mul_mem hp hq
  calc
    setMinimaxValue K (ℓ₁ + ℓ₂)
        ≤ polySupOnSet K (p * q) := setMinimaxValue_le_of_mem hK_ne hK hpq
    _ ≤ polySupOnSet K p * polySupOnSet K q := polySupOnSet_mul_le hK_ne hK p q
    _ ≤ (setMinimaxValue K ℓ₁ + η) * (setMinimaxValue K ℓ₂ + η) :=
        mul_le_mul hp_lt.le hq_lt.le (polySupOnSet_nonneg hK_ne hK q) (by linarith)
    _ ≤ setMinimaxValue K ℓ₁ * setMinimaxValue K ℓ₂ + ε := by
        have hη_le : η ≤ ε / 3 := min_le_left _ _
        have hη_sq : η * η ≤ η := mul_le_of_le_one_right hη_pos.le hδ_lt_one
        nlinarith

/-- The asymptotic polynomial convergence factor
$\rho_{\mathrm{est}}(K) = \inf_{m \in \mathbb{N}}
\mathrm{setMinimaxValue}(K, m + 1)^{1 / (m + 1)}$. -/
noncomputable def asymptoticConvRate (K : Set ℂ) : ℝ :=
  sInf (Set.range fun m : ℕ ↦ (setMinimaxValue K (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)))

/-- Definitional expansion of `asymptoticConvRate`. -/
theorem asymptoticConvRate_def (K : Set ℂ) :
    asymptoticConvRate K =
      sInf (Set.range fun m : ℕ ↦ (setMinimaxValue K (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ))) := by rfl

private lemma submultiplicative_setMinimaxValue {K : Set ℂ} (hK_ne : K.Nonempty)
    (hK : IsCompact K) : Submultiplicative (setMinimaxValue K) :=
  setMinimaxValue_add_le_mul hK_ne hK

private lemma asymptoticConvRate_eq_submultiplicative_lim {K : Set ℂ} (hK_ne : K.Nonempty)
    (hK : IsCompact K) :
    asymptoticConvRate K = (submultiplicative_setMinimaxValue hK_ne hK).lim := by
  rw [asymptoticConvRate_def, Submultiplicative.lim]
  congr 1; ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_Ici, one_div]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega, hm⟩,
    fun ⟨n, hn, hy⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩⟩

/-- For every positive degree $\ell \ge 1$ on nonempty compact $K$,
`asymptoticConvRate K ≤ (setMinimaxValue K ℓ) ^ (1 / (ℓ : ℝ))`. -/
theorem asymptoticConvRate_le_rpow_inv {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    asymptoticConvRate K ≤ (setMinimaxValue K ℓ) ^ (1 / (ℓ : ℝ)) := by
  rw [asymptoticConvRate_eq_submultiplicative_lim hK_ne hK, one_div]
  exact (submultiplicative_setMinimaxValue hK_ne hK).lim_le_rpow
    (setMinimaxValue_nonneg hK_ne hK) hℓ

/-- Nonnegativity of `asymptoticConvRate K` on a nonempty compact set $K \subseteq \mathbb{C}$. -/
theorem asymptoticConvRate_nonneg {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    0 ≤ asymptoticConvRate K := by
  rw [asymptoticConvRate_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  exact Real.rpow_nonneg (setMinimaxValue_nonneg hK_ne hK (m + 1)) _

/-- Upper bound `asymptoticConvRate K ≤ 1` on a nonempty compact set $K \subseteq \mathbb{C}$. -/
theorem asymptoticConvRate_le_one {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    asymptoticConvRate K ≤ 1 := by
  refine (asymptoticConvRate_le_rpow_inv hK_ne hK (ℓ := 1) one_ne_zero).trans ?_
  simpa using setMinimaxValue_le_one hK_ne hK 1

/-- Boundary invariance of the asymptotic convergence factor:
`asymptoticConvRate K = asymptoticConvRate (frontier K)` for nonempty compact $K$. -/
theorem asymptoticConvRate_eq_frontier {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    asymptoticConvRate K = asymptoticConvRate (frontier K) := by
  simp only [asymptoticConvRate_def, setMinimaxValue_eq_frontier hK_ne hK]

/-- **Lower-bound power inequality**: for every nonempty compact $K \subseteq \mathbb{C}$ and every
$\ell \in \mathbb{N}$, `(asymptoticConvRate K) ^ ℓ ≤ setMinimaxValue K ℓ`. -/
theorem pow_asymptoticConvRate_le_setMinimaxValue {K : Set ℂ} (hK_ne : K.Nonempty)
    (hK : IsCompact K) (ℓ : ℕ) :
    (asymptoticConvRate K) ^ ℓ ≤ setMinimaxValue K ℓ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp [setMinimaxValue_zero hK_ne hK]
  · have hle := asymptoticConvRate_le_rpow_inv hK_ne hK hℓ
    have hpow := pow_le_pow_left₀ (asymptoticConvRate_nonneg hK_ne hK) hle ℓ
    refine hpow.trans_eq ?_
    rw [← Real.rpow_natCast _ ℓ, ← Real.rpow_mul (setMinimaxValue_nonneg hK_ne hK ℓ),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hℓ), Real.rpow_one]

/-- **Fekete's convergence theorem for the GMRES asymptotic convergence factor**: for every
nonempty compact set $K \subseteq \mathbb{C}$,
$\lim_{\ell \to \infty} \mathrm{setMinimaxValue}(K, \ell)^{1 / \ell} = \rho_{\mathrm{est}}(K)$. -/
theorem tendsto_setMinimaxValue_rpow_inv_atTop {K : Set ℂ} (hK_ne : K.Nonempty)
    (hK : IsCompact K) :
    Tendsto (fun ℓ : ℕ ↦ (setMinimaxValue K ℓ) ^ (1 / (ℓ : ℝ))) atTop
      (𝓝 (asymptoticConvRate K)) := by
  rw [asymptoticConvRate_eq_submultiplicative_lim hK_ne hK]
  simpa only [one_div] using
    (submultiplicative_setMinimaxValue hK_ne hK).tendsto_lim (setMinimaxValue_nonneg hK_ne hK)

/-- **Closed-disk polynomial minimax benchmark**: on a closed disk `Metric.closedBall c r`
excluding the origin ($0 \le r < \|c\|$), evaluating $\varphi(z) = ((c - z)/c)^\ell$ yields
`setMinimaxValue (Metric.closedBall c r) ℓ ≤ (r / ‖c‖) ^ ℓ`. -/
theorem setMinimaxValue_closedBall_le {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hrc : r < ‖c‖) (ℓ : ℕ) :
    setMinimaxValue (Metric.closedBall c r) ℓ ≤ (r / ‖c‖) ^ ℓ := by
  have hc_pos : 0 < ‖c‖ := hr.trans_lt hrc
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
  have hK_ne : (Metric.closedBall c r).Nonempty := Metric.nonempty_closedBall.mpr hr
  have hK_comp : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  let q : ℂ[X] := 1 - Polynomial.C c⁻¹ * Polynomial.X
  have hq_mem : q ∈ Polynomial.residualPolySet ℂ 1 := by
    refine Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr ?_, by simp [q]⟩
    exact (degree_sub_le _ _).trans (max_le (by simp) ((degree_C_mul_X_le c⁻¹).trans le_rfl))
  have hp_mem : q ^ ℓ ∈ Polynomial.residualPolySet ℂ ℓ := by
    simpa using residualPolySet_pow_mem hq_mem (ℓ := ℓ)
  refine (setMinimaxValue_le_of_mem hK_ne hK_comp hp_mem).trans ?_
  refine (polySupOnSet_le_iff hK_ne hK_comp).mpr fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
  rw [eval_pow, norm_pow]
  have hqz : ‖q.eval z‖ ≤ r / ‖c‖ := by
    have heq : q.eval z = (c - z) / c := by
      simp only [q, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      field_simp [hc_ne]
    rw [heq, norm_div]
    exact div_le_div_of_nonneg_right hz hc_pos.le
  exact pow_le_pow_left₀ (norm_nonneg _) hqz ℓ

/-- **Closed-disk asymptotic convergence rate bound**: on `Metric.closedBall c r` with
$0 \le r < \|c\|$, `asymptoticConvRate (Metric.closedBall c r) ≤ r / ‖c‖` and `r / ‖c‖ < 1`. -/
theorem asymptoticConvRate_closedBall_le {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hrc : r < ‖c‖) :
    asymptoticConvRate (Metric.closedBall c r) ≤ r / ‖c‖ ∧ r / ‖c‖ < 1 := by
  have hc_pos : 0 < ‖c‖ := hr.trans_lt hrc
  have hK_ne : (Metric.closedBall c r).Nonempty := Metric.nonempty_closedBall.mpr hr
  have hK_comp : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  refine ⟨?_, (div_lt_one hc_pos).mpr hrc⟩
  refine (asymptoticConvRate_le_rpow_inv hK_ne hK_comp (ℓ := 1) one_ne_zero).trans ?_
  simpa using setMinimaxValue_closedBall_le hr hrc 1

end FeketeAsymptoticRate

end Papers.arxiv_2609_34620
