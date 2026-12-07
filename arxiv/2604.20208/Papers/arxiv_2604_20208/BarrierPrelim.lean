module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Stochastic Barrier Certificates in the Presence of Dynamic Obstacles",
   arXiv:2604.20208 (v2), https://arxiv.org/abs/2604.20208. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Papers.arxiv_2604_20208.Problem

import Mathlib.Analysis.Real.Sqrt

/-!
# Stochastic Barrier Functions and Sum-of-Squares Preliminaries

This module formalizes Section 3 (`CDC26/sections/3_preliminaries.tex`) of Mazouz, Laurenti, and
Lahijanian, *"Stochastic Barrier Certificates in the Presence of Dynamic Obstacles"*
(`arXiv:2604.20208v2`):

* Time-invariant stochastic barrier functions (`\eqref{eq:time-invariance SBF}`,
  `\eqref{eq:barrier_ss}`–`\eqref{eq:barrier_expectation}`),
* Finite-horizon safety probability lower bound for static safe sets (`Theorem 1`, `th:barrier`,
  `\eqref{eq:probabilityBarrierFunctions}`),
* Sum-of-squares (SOS) multivariate polynomials (`Definition 2`, `def:sosp1`),
* The polynomial S-procedure (`Proposition 1`, `prop:sosp1`), and
* Both a counterexample to the literal converse in `Corollary 1` (`cor:sosp1`) and its sharp
  repaired vector S-procedure formulation.
-/

public section

namespace Papers.arxiv_2604_20208

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

/-! ### Time-invariant stochastic barrier functions (`\eqref{eq:time-invariance SBF}`) -/

/-- A time-invariant stochastic barrier function (SBF) `B : ℝ^n → ℝ` with parameters `α, β ≥ 0`
for `sys` with safe set `X_s` and initial set `X₀` (`\eqref{eq:time-invariance SBF}`,
`\eqref{eq:barrier_ss}`–`\eqref{eq:barrier_expectation}`). -/
structure IsTimeInvariantSBF {n w : ℕ} (sys : StochasticSystem n w)
    (X_s X₀ : Set (Fin n → ℝ)) (B : (Fin n → ℝ) → ℝ) (α β : ℝ) : Prop where
  /-- Nonnegativity of the initial sublevel parameter `α`. -/
  hα : 0 ≤ α
  /-- Nonnegativity of the expected drift parameter `β`. -/
  hβ : 0 ≤ β
  /-- Borel measurability of `B`. -/
  hB_meas : Measurable B
  /-- Global nonnegativity `B(x) ≥ 0` on `ℝ^n` (`\eqref{eq:barrier_ss}`). -/
  hnonneg : ∀ x : Fin n → ℝ, 0 ≤ B x
  /-- Unsafe-set lower bound `B(x) ≥ 1` on `X_u = ℝ^n \ X_s` (`\eqref{eq:barrier_unsafe}`). -/
  hunsafe : ∀ x : Fin n → ℝ, x ∉ X_s → 1 ≤ B x
  /-- Initial-set upper bound `B(x) ≤ α` on `X₀` (`\eqref{eq:barrier_initial}`). -/
  hinit : ∀ x ∈ X₀, B x ≤ α
  /-- One-step expected supermartingale drift `𝔼[B(f(x, w)) | x] ≤ B(x) + β` on `X_s`
  (`\eqref{eq:barrier_expectation}`). -/
  hdrift : ∀ x ∈ X_s,
    Integrable (fun u ↦ B (sys.f (x, u))) sys.p_w ∧
      ∫ u, B (sys.f (x, u)) ∂sys.p_w ≤ B x + β

/-- Finite-horizon safety probability lower bound from a time-invariant SBF (`Theorem 1`,
`th:barrier`, `\eqref{eq:probabilityBarrierFunctions}`):
`P_s(X_s, X₀, H) ≥ 1 - min(α + β * H, 1)`. -/
theorem theorem_barrier {n w : ℕ} (sys : StochasticSystem n w)
    {X_s X₀ : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    {B : (Fin n → ℝ) → ℝ} {α β : ℝ}
    (hSBF : IsTimeInvariantSBF sys X_s X₀ B α β) (H : ℕ) :
    1 - min (α + β * (H : ℝ)) 1 ≤ probabilisticSafetyStatic sys X_s X₀ H := by
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  rw [probabilisticSafetyStatic_def]
  refine le_csInf (hX₀_ne.image _) ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  have hdrift_ker : ∀ x ∈ X_s,
      Integrable B (sys.transitionKernel x) ∧
        ∫ y, B y ∂(sys.transitionKernel x) ≤ B x + β := by
    intro x hx
    obtain ⟨hint_u, hbound_u⟩ := hSBF.hdrift x hx
    have hmeas_ae : AEStronglyMeasurable B (sys.transitionKernel x) :=
      hSBF.hB_meas.aestronglyMeasurable
    refine ⟨(sys.integrable_transitionKernel_iff x hmeas_ae).mpr hint_u, ?_⟩
    rw [sys.integral_transitionKernel x hmeas_ae]
    exact hbound_u
  have hpoint := sys.transitionKernel.finiteHorizonSafetyProb_const_ge_of_barrier
    hX_s hSBF.hnonneg hSBF.hunsafe hSBF.hβ hdrift_ker H x₀
  have hinit_le : B x₀ + β * (H : ℝ) ≤ α + β * (H : ℝ) := by
    linarith [hSBF.hinit x₀ hx₀]
  have hmin_le : min (B x₀ + β * (H : ℝ)) 1 ≤ min (α + β * (H : ℝ)) 1 :=
    min_le_min_right 1 hinit_le
  linarith

/-- Unclipped finite-horizon safety probability lower bound from a time-invariant SBF:
`P_s(X_s, X₀, H) ≥ 1 - (α + β * H)`. -/
theorem theorem_barrier_sub {n w : ℕ} (sys : StochasticSystem n w)
    {X_s X₀ : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    {B : (Fin n → ℝ) → ℝ} {α β : ℝ}
    (hSBF : IsTimeInvariantSBF sys X_s X₀ B α β) (H : ℕ) :
    1 - (α + β * (H : ℝ)) ≤ probabilisticSafetyStatic sys X_s X₀ H := by
  refine le_trans ?_ (theorem_barrier sys hX_s hX₀_ne hSBF H)
  linarith [min_le_left (α + β * (H : ℝ)) 1]

/-! ### Sum-of-squares (SOS) polynomials (`Definition 2`, `def:sosp1`) -/

/-- A multivariate polynomial `p ∈ ℝ[x₁, ..., x_n]` is a sum-of-squares (SOS) polynomial
(`Definition 2`, `def:sosp1`). -/
def IsSOSPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p ∈ AddSubmonoid.sumSq (MvPolynomial (Fin n) ℝ)

/-- Definitional characterization of `IsSOSPoly` as membership in `AddSubmonoid.sumSq`. -/
theorem isSOSPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSOSPoly p ↔ p ∈ AddSubmonoid.sumSq (MvPolynomial (Fin n) ℝ) :=
  Iff.rfl

/-- Equivalence between `IsSOSPoly p` and an explicit representation `p = ∑_{i=1}^r q_i^2`
(`Definition 2`, `def:sosp1`). -/
theorem isSOSPoly_iff_exists_sum_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSOSPoly p ↔ ∃ (r : ℕ) (q : Fin r → MvPolynomial (Fin n) ℝ),
      p = ∑ i : Fin r, (q i) ^ 2 := by
  rw [isSOSPoly_def, AddSubmonoid.mem_sumSq]
  constructor
  · intro hp
    induction hp with
    | zero =>
      exact ⟨0, fun _ ↦ 0, by simp⟩
    | sq_add a hs ih =>
      rcases ih with ⟨r, q, rfl⟩
      refine ⟨r + 1, Fin.cons a q, ?_⟩
      simp [Fin.sum_univ_succ, sq]
  · rintro ⟨r, q, rfl⟩
    exact IsSumSq.sum_sq Finset.univ q

/-- Every SOS polynomial takes nonnegative values across `ℝ^n` (`Definition 2`, `def:sosp1`). -/
theorem isSOSPoly_eval_nonneg {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : IsSOSPoly p)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x p := by
  rcases (isSOSPoly_iff_exists_sum_sq p).mp hp with ⟨r, q, rfl⟩
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (MvPolynomial.eval x (q i))

/-- The zero polynomial is SOS. -/
@[simp]
theorem isSOSPoly_zero (n : ℕ) : IsSOSPoly (0 : MvPolynomial (Fin n) ℝ) :=
  (AddSubmonoid.sumSq _).zero_mem

/-- The square of any polynomial is SOS. -/
theorem isSOSPoly_sq {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : IsSOSPoly (q ^ 2) := by
  rw [isSOSPoly_def, AddSubmonoid.mem_sumSq, sq]
  exact IsSumSq.mul_self q

/-- The sum of two SOS polynomials is SOS. -/
theorem isSOSPoly_add {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : IsSOSPoly p) (hq : IsSOSPoly q) : IsSOSPoly (p + q) :=
  (AddSubmonoid.sumSq _).add_mem hp hq

/-- Every nonnegative constant polynomial `C c` (`0 ≤ c`) is SOS. -/
theorem isSOSPoly_C_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSOSPoly (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) := by
  have hsq : (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) =
      (MvPolynomial.C (Real.sqrt c)) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt hc]
  rw [hsq]
  exact isSOSPoly_sq _

/-- The product of two SOS polynomials is SOS. -/
theorem isSOSPoly_mul {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : IsSOSPoly p) (hq : IsSOSPoly q) : IsSOSPoly (p * q) := by
  rw [isSOSPoly_def, AddSubmonoid.mem_sumSq] at hp hq ⊢
  exact hp.mul hq

/-! ### Polynomial S-procedure (`Proposition 1`, `prop:sosp1`) and `Corollary 1` (`cor:sosp1`) -/

/-- Sufficient SOS certificate for polynomial nonnegativity on a basic closed semi-algebraic
set (`Proposition 1`, `prop:sosp1`). -/
theorem prop_s_procedure {n L : ℕ} (h : Fin L → MvPolynomial (Fin n) ℝ)
    (γ : MvPolynomial (Fin n) ℝ)
    (hcert : ∃ (lam0 : MvPolynomial (Fin n) ℝ) (Λ : Fin L → MvPolynomial (Fin n) ℝ),
      IsSOSPoly lam0 ∧ (∀ l : Fin L, IsSOSPoly (Λ l)) ∧ γ = lam0 + ∑ l : Fin L, Λ l * h l) :
    ∀ x ∈ {x : Fin n → ℝ | ∀ l : Fin L, 0 ≤ MvPolynomial.eval x (h l)},
      0 ≤ MvPolynomial.eval x γ := by
  rcases hcert with ⟨lam0, Λ, hlam0, hΛ, rfl⟩
  intro x hx
  simp only [map_add, map_sum, map_mul]
  have h0 : 0 ≤ MvPolynomial.eval x lam0 := isSOSPoly_eval_nonneg hlam0 x
  have hsum : 0 ≤ ∑ l : Fin L, MvPolynomial.eval x (Λ l) * MvPolynomial.eval x (h l) := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    exact mul_nonneg (isSOSPoly_eval_nonneg (hΛ l) x) (hx l)
  linarith

/-- Helper: univariate evaluation of a 1-variable polynomial splits off its constant term linearly
around `0`. -/
private theorem eval_one_factor_linear (p : MvPolynomial (Fin 1) ℝ) :
    ∃ g : ℝ → ℝ, ∀ t : ℝ,
      MvPolynomial.eval (fun _ : Fin 1 ↦ t) p =
        MvPolynomial.eval (0 : Fin 1 → ℝ) p + t * g t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨fun _ ↦ 0, fun t ↦ by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨gp, hgp⟩
    rcases ihq with ⟨gq, hgq⟩
    refine ⟨fun t ↦ gp t + gq t, fun t ↦ ?_⟩
    simp only [map_add, hgp t, hgq t]
    ring
  | mul_X p i ihp =>
    fin_cases i
    rcases ihp with ⟨gp, hgp⟩
    refine ⟨fun t ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t) p, fun t ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_add]
    ring

/-- Helper: univariate evaluation of a 1-variable polynomial is bounded on `[-1, 1]`. -/
private theorem eval_one_bounded_on_unit_ball (p : MvPolynomial (Fin 1) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
      |MvPolynomial.eval (fun _ : Fin 1 ↦ t) p| ≤ B := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨|c|, abs_nonneg c, fun t _ ↦ by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨Bp, hBp, hp⟩
    rcases ihq with ⟨Bq, hBq, hq⟩
    refine ⟨Bp + Bq, add_nonneg hBp hBq, fun t ht ↦ ?_⟩
    simp only [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hp t ht) (hq t ht))
  | mul_X p i ihp =>
    fin_cases i
    rcases ihp with ⟨Bp, hBp, hp⟩
    refine ⟨Bp, hBp, fun t ht ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, abs_mul]
    nlinarith [hp t ht, abs_nonneg t]

/-- Disproof of the literal statement of `Corollary 1` (`cor:sosp1`, `3_preliminaries.tex:59-62`):
even on the nonempty compact basic closed semi-algebraic set `X = {x ∈ ℝ^1 | -x₀^2 ≥ 0} = {0}`
and with `γ(x) = x₀ ≥ 0` on `X`, there is no SOS multiplier `Λ` for which `γ - Λ^T h` is SOS. -/
theorem counterexample_cor_sosp1_literal :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ -(MvPolynomial.X 0 ^ 2)
    let X : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h l)}
    let γ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    IsCompact X ∧ X.Nonempty ∧ (∀ x ∈ X, 0 ≤ MvPolynomial.eval x γ) ∧
      ∀ (Λ : Fin 1 → MvPolynomial (Fin 1) ℝ), (∀ l : Fin 1, IsSOSPoly (Λ l)) →
        ¬ IsSOSPoly (γ - ∑ l : Fin 1, Λ l * h l) := by
  dsimp only
  set h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ -(MvPolynomial.X 0 ^ 2)
  set X : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h l)}
  set γ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  have hX_eq : X = {0} := by
    ext x
    simp only [X, h, Set.mem_ofPred_eq, Fin.forall_fin_one, map_neg, map_pow, MvPolynomial.eval_X,
      Left.nonneg_neg_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      ext i
      fin_cases i
      exact hx0
    · rintro rfl
      simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX_eq]
    exact isCompact_singleton
  · rw [hX_eq]
    exact Set.singleton_nonempty 0
  · intro x hx
    rw [hX_eq, Set.mem_singleton_iff] at hx
    subst hx
    simp [γ]
  · intro Λ _ hsos
    have hdiff : γ - ∑ l : Fin 1, Λ l * h l =
        MvPolynomial.X 0 + Λ 0 * MvPolynomial.X 0 ^ 2 := by
      simp [γ, h, sub_neg_eq_add]
    rw [hdiff, isSOSPoly_iff_exists_sum_sq] at hsos
    rcases hsos with ⟨r, q, hdecomp⟩
    let φ : MvPolynomial (Fin 1) ℝ → ℝ → ℝ :=
      fun p t ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t) p
    have heval0 : ∑ i : Fin r, (φ (q i) 0) ^ 2 = 0 := by
      have h0 := congrArg (fun p ↦ φ p 0) hdecomp
      simpa [φ, map_add, map_mul, map_pow, map_sum] using h0.symm
    have hq0 : ∀ i : Fin r, φ (q i) 0 = 0 := by
      intro i
      have hsq0 : (φ (q i) 0) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp heval0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    choose g hg using fun i : Fin r ↦ eval_one_factor_linear (q i)
    obtain ⟨B, hB_nonneg, hB_bound⟩ := eval_one_bounded_on_unit_ball (Λ 0)
    let t : ℝ := -(1 / (B + 2))
    have ht_neg : t < 0 := by
      have : 0 < B + 2 := by linarith
      simp only [t, Left.neg_neg_iff]
      positivity
    have ht_abs : |t| ≤ 1 := by
      have hpos : 0 < B + 2 := by linarith
      rw [abs_of_neg ht_neg]
      simp only [t, neg_neg]
      rw [div_le_one hpos]
      linarith
    have hAt := congrArg (fun p ↦ φ p t) hdecomp
    have hlhs_t : φ (MvPolynomial.X 0 + Λ 0 * MvPolynomial.X 0 ^ 2) t =
        t + φ (Λ 0) t * t ^ 2 := by
      simp [φ, map_add, map_mul, map_pow]
    have hrhs_t : φ (∑ i : Fin r, (q i) ^ 2) t = t ^ 2 * ∑ i : Fin r, (g i t) ^ 2 := by
      simp only [φ, map_sum, map_pow]
      have hterm : ∀ i : Fin r,
          (MvPolynomial.eval (fun _ : Fin 1 ↦ t) (q i)) ^ 2 = t ^ 2 * (g i t) ^ 2 := by
        intro i
        have hqi : MvPolynomial.eval (fun _ : Fin 1 ↦ t) (q i) = t * g i t := by
          have := hg i t
          have h0i : MvPolynomial.eval (0 : Fin 1 → ℝ) (q i) = 0 := hq0 i
          linarith
        rw [hqi]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hlhs_t, hrhs_t] at hAt
    have hrhs_nonneg : 0 ≤ t ^ 2 * ∑ i : Fin r, (g i t) ^ 2 :=
      mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hL_le : φ (Λ 0) t ≤ B := le_trans (le_abs_self _) (hB_bound t ht_abs)
    have hquad_le : t + φ (Λ 0) t * t ^ 2 ≤ t + B * t ^ 2 := by
      nlinarith [sq_nonneg t]
    have hstrict : t + B * t ^ 2 < 0 := by
      have hpos : 0 < B + 2 := by linarith
      have hrewrite : t + B * t ^ 2 = -(2 / (B + 2) ^ 2) := by
        simp only [t]
        field_simp
        ring
      rw [hrewrite]
      have : 0 < 2 / (B + 2) ^ 2 := by positivity
      linarith
    linarith

/-- Sharp repaired form of `Corollary 1` (`cor:sosp1`): the vector S-procedure gives a sufficient
condition for polynomial nonnegativity on `X = {x ∈ ℝ^n | ∀ l, h_l(x) ≥ 0}` whenever
`γ(x) - Λ(x)^T h(x)` is an SOS polynomial and each `Λ_l(x)` is SOS. -/
theorem cor_sosp1_repaired {n L : ℕ} (h : Fin L → MvPolynomial (Fin n) ℝ)
    (γ : MvPolynomial (Fin n) ℝ) (Λ : Fin L → MvPolynomial (Fin n) ℝ)
    (hΛ : ∀ l : Fin L, IsSOSPoly (Λ l))
    (hdiff : IsSOSPoly (γ - ∑ l : Fin L, Λ l * h l)) :
    ∀ x ∈ {x : Fin n → ℝ | ∀ l : Fin L, 0 ≤ MvPolynomial.eval x (h l)},
      0 ≤ MvPolynomial.eval x γ := by
  refine prop_s_procedure h γ ⟨γ - ∑ l : Fin L, Λ l * h l, Λ, hdiff, hΛ, ?_⟩
  abel

/-! ### Unconditional non-degenerate joint-hypothesis witness for `Theorem 1` -/

/-- Contracting deterministic witness system `x_{k+1} = (1/2) x_k` on `ℝ^1`. -/
private noncomputable def witnessContractionSys : StochasticSystem 1 1 where
  f := fun xw i ↦ (1 / 2 : ℝ) * xw.1 i
  hf_lipschitz := by
    refine ⟨(1 / 2 : ℝ≥0), LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro i
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have h1 : |a.1 i - b.1 i| ≤ dist a.1 b.1 := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist a.1 b.1 i
    have h2 : dist a.1 b.1 ≤ dist a b := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
  p_w := Measure.dirac 0
  hp_w := inferInstance

/-- Unconditional non-degenerate witness certifying all hypotheses of `theorem_barrier` on `ℝ^1`
with safe set `X_s = [-1, 1]`, initial set `X₀ = [-1/2, 1/2]`, contracting dynamics
`f(x, w) = (1/2) x`, quadratic barrier `B(x) = x₀^2`, and parameters `α = 1/4, β = 0`,
yielding `P_s(X_s, X₀, H) ≥ 3/4` for every horizon `H : ℕ`. -/
theorem witness_theorem_barrier :
    let X_s : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let X₀ : Set (Fin 1 → ℝ) := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2}
    let B : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    ∃ sys : StochasticSystem 1 1,
      MeasurableSet X_s ∧ X₀.Nonempty ∧ IsTimeInvariantSBF sys X_s X₀ B (1 / 4) 0 ∧
        ∀ H : ℕ, (3 / 4 : ℝ) ≤ probabilisticSafetyStatic sys X_s X₀ H := by
  dsimp only
  set X_s : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
  set X₀ : Set (Fin 1 → ℝ) := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2}
  set B : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
  have hX_s : MeasurableSet X_s :=
    (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  have hX₀_ne : X₀.Nonempty := ⟨0, by simp [X₀]⟩
  have hSBF : IsTimeInvariantSBF witnessContractionSys X_s X₀ B (1 / 4) 0 :=
    { hα := by norm_num
      hβ := le_rfl
      hB_meas := (measurable_pi_apply 0).pow_const 2
      hnonneg := fun x ↦ sq_nonneg (x 0)
      hunsafe := by
        intro x hx
        simp only [X_s, Set.mem_ofPred_eq, not_and_or, not_le] at hx
        rcases hx with hlt | hgt <;> nlinarith
      hinit := by
        intro x hx
        simp only [X₀, Set.mem_ofPred_eq] at hx
        nlinarith
      hdrift := by
        intro x _
        refine ⟨integrable_dirac (by simp), ?_⟩
        simp only [witnessContractionSys, B, integral_dirac]
        nlinarith [sq_nonneg (x 0)] }
  refine ⟨witnessContractionSys, hX_s, hX₀_ne, hSBF, fun H ↦ ?_⟩
  have hbound := theorem_barrier witnessContractionSys hX_s hX₀_ne hSBF H
  have hmin : min ((1 / 4 : ℝ) + 0 * (H : ℝ)) 1 = 1 / 4 := by
    rw [zero_mul, add_zero, min_eq_left (by norm_num)]
  linarith

end Papers.arxiv_2604_20208
