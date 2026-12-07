module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   Two-User Wireless Systems Aided by Movable Signals", arXiv:2601.22358 (v2),
   https://arxiv.org/abs/2601.22358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_22358.SystemModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.GeomSum

/-!
# Channel Orthogonalization via Signal Frequency Reconfiguration

This module formalizes the geometric-series factorization, Dirichlet-kernel sine-ratio identity,
and exact channel-orthogonalization conditions for two-user line-of-sight ULA systems aided by
movable signals (`arXiv:2601.22358v2`, Section 3.1 and Section 5).

## Main declarations

- `Papers.arxiv_2601_22358.arrayFreq`: array reference frequency `f_A = c / d_A`.
- `Papers.arxiv_2601_22358.phaseParam`: angular-frequency phase factor
  `\beta = \pi d_A (\sin \theta_1 - \sin \theta_2) / c`.
- `Papers.arxiv_2601_22358.dirichletModulus`: modulus `|\sum_{n=0}^{N-1} e^{j 2 n x}|` of the
  `N`-term uniform exponential sum.
- `Papers.arxiv_2601_22358.dirichletModulus_eq_abs_sin_div`: Dirichlet-kernel sine-ratio identity
  `|\sin(N x)| / |\sin x|` for `\sin x \neq 0`.
- `Papers.arxiv_2601_22358.isOrthogonalizingFreq`: predicate characterizing orthogonalizing
  carrier frequencies `f^\star = L f_A / (N |\sin \theta_1 - \sin \theta_2|)` with `N \nmid L`.
- `Papers.arxiv_2601_22358.uplinkChannel_orthogonal_iff_isOrthogonalizingFreq` and
  `Papers.arxiv_2601_22358.downlinkChannel_orthogonal_iff_isOrthogonalizingFreq`: exact
  necessary and sufficient characterization of `\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1} = 0` and
  `\mathbf{h}_{dl,1} \mathbf{h}_{dl,2}^H = 0`.
- `Papers.arxiv_2601_22358.exists_infinite_orthogonalizingFreq`: existence of an unbounded
  strictly increasing sequence of positive orthogonalizing frequencies for `N \ge 2` and
  `\theta_1 \neq \theta_2`.
- `Papers.arxiv_2601_22358.norm_uplinkChannel_inner_eq_card_of_multiple`: constructive alignment
  identity `|\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}| = N` at integer multiples of
  `f_A / |\sin \theta_1 - \sin \theta_2|`.

## Source correspondence

- `main.tex`, Section `\label{sec:mac}`, Eqs. `\eqref{eq:hh1}`,
  `\eqref{eq:hh2}`, `\eqref{eq:hh3}`, `\eqref{eq:f}`, `\eqref{eq:f-neq}`, and Section 5
  (`arXiv:2601.22358v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_22358

open Complex Real Matrix Finset

/-- Array reference frequency `f_A = c / d_A` associated with propagation speed `c` and antenna
element spacing `d_A`. -/
noncomputable def arrayFreq (c dA : ℝ) : ℝ :=
  c / dA

/-- Unapplied definitional equality for `arrayFreq`. -/
theorem arrayFreq_def : arrayFreq = fun c dA ↦ c / dA := by
  unfold arrayFreq
  rfl

/-- Evaluation lemma for `arrayFreq`. -/
@[simp]
theorem arrayFreq_apply (c dA : ℝ) : arrayFreq c dA = c / dA := by
  unfold arrayFreq
  rfl

/-- Angular-frequency phase parameter `\beta = \pi d_A (\sin \theta_1 - \sin \theta_2) / c`. -/
noncomputable def phaseParam (c dA θ₁ θ₂ : ℝ) : ℝ :=
  Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c

/-- Unapplied definitional equality for `phaseParam`. -/
theorem phaseParam_def :
    phaseParam = fun c dA θ₁ θ₂ ↦ Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c := by
  unfold phaseParam
  rfl

/-- Evaluation lemma for `phaseParam`. -/
@[simp]
theorem phaseParam_apply (c dA θ₁ θ₂ : ℝ) :
    phaseParam c dA θ₁ θ₂ = Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c := by
  unfold phaseParam
  rfl

/-- Modulus of the `N`-term uniform exponential sum `|\sum_{n=0}^{N-1} \exp(j 2 n x)|`. -/
noncomputable def dirichletModulus (N : ℕ) (x : ℝ) : ℝ :=
  ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ)))‖

/-- Unapplied definitional equality for `dirichletModulus`. -/
theorem dirichletModulus_def :
    dirichletModulus = fun N (x : ℝ) ↦
      ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ)))‖ := by
  unfold dirichletModulus
  rfl

/-- Evaluation lemma for `dirichletModulus`. -/
@[simp]
theorem dirichletModulus_apply (N : ℕ) (x : ℝ) :
    dirichletModulus N x =
      ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ)))‖ := by
  unfold dirichletModulus
  rfl

/-- When `\sin x = 0`, each term `\exp(j 2 n x)` equals `1` and `dirichletModulus N x = N`. -/
theorem dirichletModulus_eq_of_sin_eq_zero {N : ℕ} {x : ℝ} (hx : Real.sin x = 0) :
    dirichletModulus N x = N := by
  simp only [dirichletModulus_apply]
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hx
  have hterm : ∀ n ∈ Finset.range N,
      Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ))) = 1 := by
    intro n _
    rw [Complex.exp_eq_one_iff]
    refine ⟨m * (n : ℤ), ?_⟩
    have hreal : 2 * (n : ℝ) * x = ((m * (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [← hm]
      push_cast
      ring
    calc
      Complex.I * (2 * (n : ℂ) * (x : ℂ)) =
          (((2 * (n : ℝ) * x : ℝ) : ℂ)) * Complex.I := by
        push_cast
        ring
      _ = ((((m * (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [hreal]
      _ = ((m * (n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Chord-length identity `|1 - \exp(j 2 x)| = 2 |\sin x|` via Euler's formula. -/
theorem norm_one_sub_exp_two_mul_I (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * (x : ℂ)))‖ = 2 * |Real.sin x| := by
  have hfactor :
      (1 : ℂ) - Complex.exp (Complex.I * (2 * (x : ℂ))) =
        Complex.exp ((x : ℂ) * Complex.I) *
          (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : (x : ℂ) * Complex.I + ((-x : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    have htwo : (x : ℂ) * Complex.I + (x : ℂ) * Complex.I = Complex.I * (2 * (x : ℂ)) := by
      ring
    rw [hzero, Complex.exp_zero, htwo]
  have hdiff :
      Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I) =
        ((-(2 * Real.sin x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfactor, hdiff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs, abs_neg, abs_mul, Nat.abs_ofNat]
  ring

/-- Dirichlet-kernel sine-ratio identity `|\sum_{n=0}^{N-1} \exp(j 2 n x)| = |\sin(N x)| / |\sin x|`
whenever `\sin x \neq 0`. -/
theorem dirichletModulus_eq_abs_sin_div {N : ℕ} {x : ℝ} (hx : Real.sin x ≠ 0) :
    dirichletModulus N x = |Real.sin ((N : ℝ) * x)| / |Real.sin x| := by
  simp only [dirichletModulus_apply]
  set r : ℂ := Complex.exp (Complex.I * (2 * (x : ℂ)))
  have hr : r ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have him : 2 * x = (m : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hm
      simpa using h
    have hxpi : (m : ℝ) * Real.pi = x := by linarith
    exact hx (Real.sin_eq_zero_iff.mpr ⟨m, hxpi⟩)
  have hpow : ∀ n : ℕ, Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ))) = r ^ n := by
    intro n
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  rw [geom_sum_eq hr N]
  have hrewrite : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hr, sub_ne_zero.mpr hr.symm]
    ring
  have hrN : r ^ N = Complex.exp (Complex.I * (2 * (((N : ℝ) * x : ℝ) : ℂ))) := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hrewrite, hrN, norm_div, norm_one_sub_exp_two_mul_I ((N : ℝ) * x),
    norm_one_sub_exp_two_mul_I x]
  exact mul_div_mul_left _ _ (by norm_num)

/-- Nonnegativity of `dirichletModulus N x`. -/
theorem dirichletModulus_nonneg (N : ℕ) (x : ℝ) : 0 ≤ dirichletModulus N x :=
  norm_nonneg _

/-- Upper bound `dirichletModulus N x \le N` by the triangle inequality on `N` unit-modulus terms.
-/
theorem dirichletModulus_le_card (N : ℕ) (x : ℝ) : dirichletModulus N x ≤ N := by
  simp only [dirichletModulus_apply]
  calc
    ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ)))‖ ≤
        ∑ n ∈ Finset.range N, ‖Complex.exp (Complex.I * (2 * (n : ℂ) * (x : ℂ)))‖ :=
      norm_sum_le _ _
    _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have harg :
          Complex.I * (2 * (n : ℂ) * (x : ℂ)) = (((2 * (n : ℝ) * x : ℝ) : ℂ)) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = N := by simp

/-- Continuity of `dirichletModulus N` in its real phase argument. -/
theorem continuous_dirichletModulus (N : ℕ) : Continuous (dirichletModulus N) := by
  rw [dirichletModulus_def]
  fun_prop

/-- Modulus identity `|\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}| = dirichletModulus N (f \beta)`
relating the uplink cross-channel inner product to the Dirichlet modulus. -/
theorem norm_uplinkChannel_inner_eq_dirichletModulus (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) :
    ‖((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0‖ =
      dirichletModulus N (f * phaseParam c dA θ₁ θ₂) := by
  obtain ⟨α, hα⟩ := uplinkChannel_inner_factorization N c f dA d₁ θ₁ d₂ θ₂
  rw [hα, norm_mul]
  have hpre : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hpre, one_mul, dirichletModulus_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  simp only [wavelength_apply, phaseParam_apply]
  have hreal :
      (2 * Real.pi / (c / f)) * (n : ℝ) * dA * (Real.sin θ₁ - Real.sin θ₂) =
        2 * (n : ℝ) * (f * (Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c)) := by
    rw [div_div_eq_mul_div]
    ring
  calc
    (((2 * Real.pi / (c / f)) * (n : ℝ) * dA * (Real.sin θ₁ - Real.sin θ₂) : ℝ) : ℂ) =
        ((2 * (n : ℝ) * (f * (Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c)) : ℝ) : ℂ) := by
      rw [hreal]
    _ = 2 * (n : ℂ) * ((f * (Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c) : ℝ) : ℂ) := by
      push_cast
      ring

/-- Modulus identity `|\mathbf{h}_{dl,1} \mathbf{h}_{dl,2}^H| = dirichletModulus N (f \beta)` for
the downlink cross-channel inner product by reciprocity. -/
theorem norm_downlinkChannel_inner_eq_dirichletModulus (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) :
    ‖(downlinkChannel N c f dA d₁ θ₁ * (downlinkChannel N c f dA d₂ θ₂)ᴴ) 0 0‖ =
      dirichletModulus N (f * phaseParam c dA θ₁ θ₂) := by
  rw [downlinkChannel_mul_conjTranspose_eq, norm_uplinkChannel_inner_eq_dirichletModulus]

/-- Predicate asserting that `f` is an orthogonalizing carrier frequency
`f^\star = L f_A / (N |\sin \theta_1 - \sin \theta_2|)` for distinct angles `\theta_1 \neq \theta_2`
and a positive integer `L` not divisible by `N` (Eqs. (11)--(12)). -/
def isOrthogonalizingFreq (N : ℕ) (c dA θ₁ θ₂ f : ℝ) : Prop :=
  θ₁ ≠ θ₂ ∧ ∃ L : ℕ, 0 < L ∧ ¬ (N ∣ L) ∧
    f = (L : ℝ) * arrayFreq c dA / ((N : ℝ) * |Real.sin θ₁ - Real.sin θ₂|)

/-- Unapplied definitional equality for `isOrthogonalizingFreq`. -/
theorem isOrthogonalizingFreq_def :
    isOrthogonalizingFreq = fun N c dA θ₁ θ₂ f ↦
      θ₁ ≠ θ₂ ∧ ∃ L : ℕ, 0 < L ∧ ¬ (N ∣ L) ∧
        f = (L : ℝ) * arrayFreq c dA / ((N : ℝ) * |Real.sin θ₁ - Real.sin θ₂|) := by
  unfold isOrthogonalizingFreq
  rfl

/-- Characterization lemma for `isOrthogonalizingFreq`. -/
@[simp]
theorem isOrthogonalizingFreq_iff (N : ℕ) (c dA θ₁ θ₂ f : ℝ) :
    isOrthogonalizingFreq N c dA θ₁ θ₂ f ↔
      θ₁ ≠ θ₂ ∧ ∃ L : ℕ, 0 < L ∧ ¬ (N ∣ L) ∧
        f = (L : ℝ) * arrayFreq c dA / ((N : ℝ) * |Real.sin θ₁ - Real.sin θ₂|) := by
  unfold isOrthogonalizingFreq
  rfl

private lemma sin_sub_sin_ne_zero_of_mem_Icc
    {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ : θ₁ ≠ θ₂) :
    Real.sin θ₁ - Real.sin θ₂ ≠ 0 := by
  intro hzero
  exact hθ (Real.strictMonoOn_sin.injOn hθ₁ hθ₂ (sub_eq_zero.mp hzero))

/-- Necessary and sufficient condition for uplink channel orthogonality
`\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1} = 0` at positive frequency `f > 0` for user angles in
`[-\pi/2, \pi/2]` (Eqs. (11)--(12)). -/
theorem uplinkChannel_orthogonal_iff_isOrthogonalizingFreq
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hdA : 0 < dA) (hf : 0 < f)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0 ↔
      isOrthogonalizingFreq N c dA θ₁ θ₂ f := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [← norm_eq_zero, norm_uplinkChannel_inner_eq_dirichletModulus, isOrthogonalizingFreq_iff]
  set x : ℝ := f * phaseParam c dA θ₁ θ₂
  constructor
  · intro hdir
    have hθ : θ₁ ≠ θ₂ := by
      intro heq
      have hx0 : x = 0 := by
        simp [x, phaseParam_apply, heq]
      have hsin0 : Real.sin x = 0 := by simp [hx0]
      rw [dirichletModulus_eq_of_sin_eq_zero hsin0] at hdir
      exact hNne hdir
    have hsin_diff_ne : Real.sin θ₁ - Real.sin θ₂ ≠ 0 :=
      sin_sub_sin_ne_zero_of_mem_Icc hθ₁ hθ₂ hθ
    set s : ℝ := |Real.sin θ₁ - Real.sin θ₂|
    have hspos : 0 < s := abs_pos.mpr hsin_diff_ne
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hsinx_ne : Real.sin x ≠ 0 := by
      intro hsinx0
      rw [dirichletModulus_eq_of_sin_eq_zero hsinx0] at hdir
      exact hNne hdir
    rw [dirichletModulus_eq_abs_sin_div hsinx_ne, div_eq_zero_iff] at hdir
    replace hdir : Real.sin ((N : ℝ) * x) = 0 :=
      abs_eq_zero.mp (hdir.resolve_right (abs_ne_zero.mpr hsinx_ne))
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hdir
    have hm_expr : (m : ℝ) = (N : ℝ) * f * dA * (Real.sin θ₁ - Real.sin θ₂) / c := by
      have hmul : (m : ℝ) * Real.pi =
          ((N : ℝ) * f * dA * (Real.sin θ₁ - Real.sin θ₂) / c) * Real.pi := by
        calc
          (m : ℝ) * Real.pi = (N : ℝ) * x := hm
          _ = (N : ℝ) * (f * (Real.pi * dA * (Real.sin θ₁ - Real.sin θ₂) / c)) := by
            simp [x, phaseParam_apply]
          _ = ((N : ℝ) * f * dA * (Real.sin θ₁ - Real.sin θ₂) / c) * Real.pi := by
            ring
      exact mul_right_cancel₀ Real.pi_ne_zero hmul
    set L : ℕ := m.natAbs
    have hLcast : (L : ℝ) = (N : ℝ) * f * dA * s / c := by
      have habs : (L : ℝ) = |(m : ℝ)| := by
        dsimp only [L]
        rw [← Int.cast_abs]
        cases m with
        | ofNat a => simp
        | negSucc a =>
          have h1 : (Int.negSucc a).natAbs = a + 1 := rfl
          rw [h1, Int.negSucc_eq, abs_of_nonpos (by omega)]
          push_cast
          ring
      rw [habs, hm_expr, abs_div, abs_mul, abs_mul, abs_mul,
        abs_of_pos hNpos, abs_of_pos hf, abs_of_pos hdA, abs_of_pos hc]
    refine ⟨hθ, L, ?_, ?_, ?_⟩
    · rw [← Nat.cast_pos (α := ℝ), hLcast]
      positivity
    · intro hdvd
      obtain ⟨M, hM⟩ := hdvd
      have hsinx0 : Real.sin x = 0 := by
        rcases Int.natAbs_eq m with hpos | hneg
        · refine Real.sin_eq_zero_iff.mpr ⟨(M : ℤ), ?_⟩
          apply mul_left_cancel₀ hNne
          have hmM : (m : ℝ) = (N : ℝ) * (M : ℝ) := by
            have h1 : (m : ℤ) = ((N * M : ℕ) : ℤ) := hpos.trans (congrArg Nat.cast hM)
            exact_mod_cast h1
          calc
            (N : ℝ) * (((M : ℤ) : ℝ) * Real.pi) = ((N : ℝ) * (M : ℝ)) * Real.pi := by
              push_cast
              ring
            _ = (m : ℝ) * Real.pi := by rw [← hmM]
            _ = (N : ℝ) * x := hm
        · refine Real.sin_eq_zero_iff.mpr ⟨-(M : ℤ), ?_⟩
          apply mul_left_cancel₀ hNne
          have hmM : (m : ℝ) = -((N : ℝ) * (M : ℝ)) := by
            have h1 : (m : ℤ) = -((N * M : ℕ) : ℤ) := by
              rw [hneg]
              change -(L : ℤ) = -((N * M : ℕ) : ℤ)
              rw [hM]
            exact_mod_cast h1
          calc
            (N : ℝ) * (((-(M : ℤ) : ℤ) : ℝ) * Real.pi) = (-((N : ℝ) * (M : ℝ))) * Real.pi := by
              push_cast
              ring
            _ = (m : ℝ) * Real.pi := by rw [← hmM]
            _ = (N : ℝ) * x := hm
      exact hsinx_ne hsinx0
    · simp only [arrayFreq_apply]
      rw [hLcast]
      field_simp [ne_of_gt hc, ne_of_gt hdA, hNne, hsne]
  · rintro ⟨hθ, L, -, hNdvdL, hf_eq⟩
    have hsin_diff_ne : Real.sin θ₁ - Real.sin θ₂ ≠ 0 :=
      sin_sub_sin_ne_zero_of_mem_Icc hθ₁ hθ₂ hθ
    set s : ℝ := |Real.sin θ₁ - Real.sin θ₂|
    have hspos : 0 < s := abs_pos.mpr hsin_diff_ne
    have hsne : s ≠ 0 := ne_of_gt hspos
    let σ : ℤ := if 0 ≤ Real.sin θ₁ - Real.sin θ₂ then 1 else -1
    have hσ_abs : σ.natAbs = 1 := by
      dsimp only [σ]
      split_ifs <;> rfl
    have hdiff_eq : Real.sin θ₁ - Real.sin θ₂ = (σ : ℝ) * s := by
      dsimp only [σ, s]
      split_ifs with hnonneg
      · rw [abs_of_nonneg hnonneg]
        push_cast
        ring
      · rw [abs_of_neg (not_le.mp hnonneg)]
        push_cast
        ring
    have hx_eq : x = (σ : ℝ) * (L : ℝ) * Real.pi / (N : ℝ) := by
      simp only [x, phaseParam_apply, hf_eq, arrayFreq_apply]
      rw [hdiff_eq]
      field_simp [ne_of_gt hc, ne_of_gt hdA, hNne, hsne]
    have hNx_eq : (N : ℝ) * x = ((σ * (L : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [hx_eq, mul_div_cancel₀ _ hNne]
      push_cast
      ring
    have hsinNx : Real.sin ((N : ℝ) * x) = 0 :=
      Real.sin_eq_zero_iff.mpr ⟨σ * (L : ℤ), hNx_eq.symm⟩
    have hsinx_ne : Real.sin x ≠ 0 := by
      intro hsinx0
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsinx0
      have hint_real : (((N : ℤ) * m : ℤ) : ℝ) * Real.pi = ((σ * (L : ℤ) : ℤ) : ℝ) * Real.pi := by
        calc
          (((N : ℤ) * m : ℤ) : ℝ) * Real.pi = (N : ℝ) * ((m : ℝ) * Real.pi) := by
            push_cast
            ring
          _ = (N : ℝ) * x := by rw [hm]
          _ = ((σ * (L : ℤ) : ℤ) : ℝ) * Real.pi := hNx_eq
      have hint : (N : ℤ) * m = σ * (L : ℤ) := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hint_real
      have hnat : N * m.natAbs = L := by
        have h := congrArg Int.natAbs hint
        simpa [Int.natAbs_mul, hσ_abs] using h
      exact hNdvdL ⟨m.natAbs, hnat.symm⟩
    rw [dirichletModulus_eq_abs_sin_div hsinx_ne, hsinNx, abs_zero, zero_div]

/-- Necessary and sufficient condition for downlink channel orthogonality
`\mathbf{h}_{dl,1} \mathbf{h}_{dl,2}^H = 0` at positive frequency `f > 0` for user angles in
`[-\pi/2, \pi/2]`. -/
theorem downlinkChannel_orthogonal_iff_isOrthogonalizingFreq
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hdA : 0 < dA) (hf : 0 < f)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    (downlinkChannel N c f dA d₁ θ₁ * (downlinkChannel N c f dA d₂ θ₂)ᴴ) 0 0 = 0 ↔
      isOrthogonalizingFreq N c dA θ₁ θ₂ f := by
  rw [downlinkChannel_mul_conjTranspose_eq]
  exact uplinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hf hθ₁ hθ₂

/-- For any array with `N \ge 2` elements and distinct user angles `\theta_1 \neq \theta_2` in
`[-\pi/2, \pi/2]`, choosing `L = k N + 1` yields a strictly increasing infinite sequence of
positive orthogonalizing carrier frequencies. -/
theorem exists_infinite_orthogonalizingFreq
    {N : ℕ} {c dA θ₁ θ₂ : ℝ}
    (hN : 2 ≤ N) (hc : 0 < c) (hdA : 0 < dA)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ : θ₁ ≠ θ₂) :
    ∃ f : ℕ → ℝ, StrictMono f ∧
      ∀ k : ℕ, 0 < f k ∧ isOrthogonalizingFreq N c dA θ₁ θ₂ (f k) := by
  have hsin_diff_ne : Real.sin θ₁ - Real.sin θ₂ ≠ 0 :=
    sin_sub_sin_ne_zero_of_mem_Icc hθ₁ hθ₂ hθ
  have hspos : 0 < |Real.sin θ₁ - Real.sin θ₂| := abs_pos.mpr hsin_diff_ne
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hN)
  have hfApos : 0 < arrayFreq c dA := by
    rw [arrayFreq_apply]
    positivity
  refine ⟨fun k ↦ ((k * N + 1 : ℕ) : ℝ) * arrayFreq c dA /
    ((N : ℝ) * |Real.sin θ₁ - Real.sin θ₂|), ?_, ?_⟩
  · intro a b hab
    apply div_lt_div_of_pos_right _ (mul_pos hNpos hspos)
    apply mul_lt_mul_of_pos_right _ hfApos
    exact_mod_cast (show a * N + 1 < b * N + 1 by nlinarith)
  · intro k
    refine ⟨by positivity, ?_⟩
    rw [isOrthogonalizingFreq_iff]
    refine ⟨hθ, k * N + 1, Nat.succ_pos _, ?_, rfl⟩
    intro hdvd
    have hdvd1 : N ∣ 1 := (Nat.dvd_add_right (dvd_mul_left N k)).mp hdvd
    have hle1 : N ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
    omega

/-- At any integer multiple `f = M f_A / |\sin \theta_1 - \sin \theta_2|`, all `N` phase terms in
`\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}` align coherently and
`|\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}| = N` (Section 3.1, line 258). -/
theorem norm_uplinkChannel_inner_eq_card_of_multiple
    {N M : ℕ} {c f dA d₁ θ₁ d₂ θ₂ : ℝ}
    (hc : 0 < c) (hdA : 0 < dA)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ : θ₁ ≠ θ₂)
    (hf : f = (M : ℝ) * arrayFreq c dA / |Real.sin θ₁ - Real.sin θ₂|) :
    ‖((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0‖ = N := by
  rw [norm_uplinkChannel_inner_eq_dirichletModulus]
  apply dirichletModulus_eq_of_sin_eq_zero
  have hsin_diff_ne : Real.sin θ₁ - Real.sin θ₂ ≠ 0 :=
    sin_sub_sin_ne_zero_of_mem_Icc hθ₁ hθ₂ hθ
  set s : ℝ := |Real.sin θ₁ - Real.sin θ₂|
  have hsne : s ≠ 0 := ne_of_gt (abs_pos.mpr hsin_diff_ne)
  let σ : ℤ := if 0 ≤ Real.sin θ₁ - Real.sin θ₂ then 1 else -1
  have hdiff_eq : Real.sin θ₁ - Real.sin θ₂ = (σ : ℝ) * s := by
    dsimp only [σ, s]
    split_ifs with hnonneg
    · rw [abs_of_nonneg hnonneg]
      push_cast
      ring
    · rw [abs_of_neg (not_le.mp hnonneg)]
      push_cast
      ring
  refine Real.sin_eq_zero_iff.mpr ⟨σ * (M : ℤ), ?_⟩
  simp only [hf, arrayFreq_apply, phaseParam_apply]
  rw [hdiff_eq]
  push_cast
  field_simp [ne_of_gt hc, ne_of_gt hdA, hsne]

end Papers.arxiv_2601_22358
