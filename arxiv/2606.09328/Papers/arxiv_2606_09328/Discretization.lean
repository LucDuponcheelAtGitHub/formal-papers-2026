module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pauliina Ilmonen, Milla Laurikkala,
Enrica Pirozzi, Luigia Caputo, and Lauri Viitasaari, "Parameter estimation in generalized
fractional neuronal models", arXiv:2606.09328 (v1), https://arxiv.org/abs/2606.09328.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Basic
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Mesh
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Euler–Maruyama and L1 Discrete Simulation Schemes (Algorithm 1)

Formalizes the discrete-time simulation recurrences in Section 3.1 (Algorithm 1,
`manuscript-final.tex:511-554`) for the generalized Ornstein–Uhlenbeck noise process and the L1
Caputo time-stepping scheme for the fractional neuronal state, and proves that the piecewise-linear
interpolant of `l1NeuronalScheme` solves the exact discrete L1 fractional difference equation at
every grid node `n * Δt` (`n ≥ 2`).

## Main declarations

* `Papers.arxiv_2606_09328.eulerMaruyamaNoise`,
  `Papers.arxiv_2606_09328.eulerMaruyamaNoise_zero`,
  `Papers.arxiv_2606_09328.eulerMaruyamaNoise_succ`,
  `Papers.arxiv_2606_09328.eulerMaruyamaNoise_const_noise`
* `Papers.arxiv_2606_09328.eulerMaruyamaNoisePaper`,
  `Papers.arxiv_2606_09328.eulerMaruyamaNoisePaper_zero`,
  `Papers.arxiv_2606_09328.eulerMaruyamaNoisePaper_succ`,
  `Papers.arxiv_2606_09328.eulerMaruyamaNoisePaper_eq_of_b_zero`
* `Papers.arxiv_2606_09328.l1NeuronalScheme`,
  `Papers.arxiv_2606_09328.l1NeuronalScheme_zero`,
  `Papers.arxiv_2606_09328.l1NeuronalScheme_one`,
  `Papers.arxiv_2606_09328.l1NeuronalScheme_succ_succ`
* `Papers.arxiv_2606_09328.caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme_one`,
  `Papers.arxiv_2606_09328.caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme`,
  `Papers.arxiv_2606_09328.marchaudCaputoDeriv_piecewiseLinearMesh_l1NeuronalScheme`

## Source correspondence

* `manuscript-final.tex` (`arXiv:2606.09328v1`):
  * Section 3.1 Algorithm 1 Step 3 (`manuscript-final.tex:521-531`): `eulerMaruyamaNoise` and
    `eulerMaruyamaNoisePaper`.
  * Section 3.1 Algorithm 1 Step 4 (`manuscript-final.tex:533-549`): `l1NeuronalScheme`,
    `caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme_one`,
    `caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme`, and
    `marchaudCaputoDeriv_piecewiseLinearMesh_l1NeuronalScheme`.

## Formalization Notes

* In Section 3.1 Algorithm 1 Step 3 (`manuscript-final.tex:528`), the Euler–Maruyama
  update for `dη(t) = Θ(b - η(t)) dt + σ dG_t` (Eq. (2.1)) is printed with drift coefficient
  `(b - Θ) * η((n - 1) * Δt) * Δt` (`eulerMaruyamaNoisePaper`) rather than
  `Θ * (b - η((n - 1) * Δt)) * Δt` (`eulerMaruyamaNoise`). Both expressions coincide when `b = 0`
  (`eulerMaruyamaNoisePaper_eq_of_b_zero`), which is the setting used throughout Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Real

namespace Papers.arxiv_2606_09328

/-! ### 1. Euler–Maruyama Discretization of the Latent OU Process -/

/-- Exact Euler–Maruyama discretization of $\mathrm{d}\eta(t) = \Theta(b - \eta(t))\,\mathrm{d}t +
\sigma\,\mathrm{d}G_t$ starting from $\eta_0 = 0$ on a uniform grid of step `Δt`. -/
@[expose, nolint defsWithUnderscore]
def eulerMaruyamaNoise (Θ b σ Δt : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => eulerMaruyamaNoise Θ b σ Δt g n +
      Θ * (b - eulerMaruyamaNoise Θ b σ Δt g n) * Δt + σ * (g (n + 1) - g n)

@[simp, grind =] theorem eulerMaruyamaNoise_zero (Θ b σ Δt : ℝ) (g : ℕ → ℝ) :
    eulerMaruyamaNoise Θ b σ Δt g 0 = 0 := rfl

@[simp, grind =] theorem eulerMaruyamaNoise_succ (Θ b σ Δt : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    eulerMaruyamaNoise Θ b σ Δt g (n + 1) =
      eulerMaruyamaNoise Θ b σ Δt g n +
        Θ * (b - eulerMaruyamaNoise Θ b σ Δt g n) * Δt + σ * (g (n + 1) - g n) := rfl

/-- Closed-form geometric mean-reversion formula for `eulerMaruyamaNoise` under constant driving
path `g`: $\eta_n = b\bigl(1 - (1 - \Theta\Delta t)^n\bigr)$. -/
theorem eulerMaruyamaNoise_const_noise (Θ b σ Δt c : ℝ) (n : ℕ) :
    eulerMaruyamaNoise Θ b σ Δt (fun _ ↦ c) n = b * (1 - (1 - Θ * Δt) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [eulerMaruyamaNoise_succ, ih, pow_succ]
      ring

/-- Literal Euler–Maruyama recurrence printed in Algorithm 1 Step 3 (line 528), using drift
`(b - Θ) * η_n * Δt`. -/
@[expose, nolint defsWithUnderscore]
def eulerMaruyamaNoisePaper (Θ b σ Δt : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => eulerMaruyamaNoisePaper Θ b σ Δt g n +
      (b - Θ) * eulerMaruyamaNoisePaper Θ b σ Δt g n * Δt + σ * (g (n + 1) - g n)

@[simp, grind =] theorem eulerMaruyamaNoisePaper_zero (Θ b σ Δt : ℝ) (g : ℕ → ℝ) :
    eulerMaruyamaNoisePaper Θ b σ Δt g 0 = 0 := rfl

@[simp, grind =] theorem eulerMaruyamaNoisePaper_succ (Θ b σ Δt : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    eulerMaruyamaNoisePaper Θ b σ Δt g (n + 1) =
      eulerMaruyamaNoisePaper Θ b σ Δt g n +
        (b - Θ) * eulerMaruyamaNoisePaper Θ b σ Δt g n * Δt + σ * (g (n + 1) - g n) := rfl

/-- When `b = 0` (the simulation regime in Section 3.2), `eulerMaruyamaNoisePaper` agrees
identically with `eulerMaruyamaNoise`. -/
theorem eulerMaruyamaNoisePaper_eq_of_b_zero (Θ σ Δt : ℝ) (g : ℕ → ℝ) :
    eulerMaruyamaNoisePaper Θ 0 σ Δt g = eulerMaruyamaNoise Θ 0 σ Δt g := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [eulerMaruyamaNoisePaper_succ, eulerMaruyamaNoise_succ, ih, zero_sub]
      ring

/-! ### 2. L1 Caputo Time-Stepping Scheme for the Fractional Neuronal State -/

/-- Iterative L1 Caputo simulation scheme for `V(n * Δt)` from Algorithm 1 Step 4 (lines 534–549),
given initial value `v₀`, step size `Δt`, and discrete noise sequence `η : ℕ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def l1NeuronalScheme (α A b v₀ Δt : ℝ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | 1 => v₀ + (Δt ^ α * Real.Gamma (2 - α) / 2) * (A * v₀ + b + η 1)
  | n + 2 =>
      l1NeuronalScheme α A b v₀ Δt η (n + 1) -
        ∑ k : Fin (n + 1),
          (l1NeuronalScheme α A b v₀ Δt η ((k : ℕ) + 1) -
            l1NeuronalScheme α A b v₀ Δt η (k : ℕ)) *
            (((n + 2 - (k : ℕ) : ℕ) : ℝ) ^ (1 - α) -
              ((n + 2 - (k : ℕ) - 1 : ℕ) : ℝ) ^ (1 - α)) +
        Δt ^ α * Real.Gamma (2 - α) * (A * l1NeuronalScheme α A b v₀ Δt η (n + 1) + b + η (n + 2))

@[simp, grind =] theorem l1NeuronalScheme_zero (α A b v₀ Δt : ℝ) (η : ℕ → ℝ) :
    l1NeuronalScheme α A b v₀ Δt η 0 = v₀ :=
  l1NeuronalScheme.eq_1 α A b v₀ Δt η

@[simp, grind =] theorem l1NeuronalScheme_one (α A b v₀ Δt : ℝ) (η : ℕ → ℝ) :
    l1NeuronalScheme α A b v₀ Δt η 1 =
      v₀ + (Δt ^ α * Real.Gamma (2 - α) / 2) * (A * v₀ + b + η 1) :=
  l1NeuronalScheme.eq_2 α A b v₀ Δt η

@[grind =] theorem l1NeuronalScheme_succ_succ (α A b v₀ Δt : ℝ) (η : ℕ → ℝ) (n : ℕ) :
    l1NeuronalScheme α A b v₀ Δt η (n + 2) =
      l1NeuronalScheme α A b v₀ Δt η (n + 1) -
        ∑ k ∈ Finset.range (n + 1),
          (l1NeuronalScheme α A b v₀ Δt η (k + 1) - l1NeuronalScheme α A b v₀ Δt η k) *
            (((n + 2 - k : ℕ) : ℝ) ^ (1 - α) - ((n + 2 - k - 1 : ℕ) : ℝ) ^ (1 - α)) +
        Δt ^ α * Real.Gamma (2 - α) *
          (A * l1NeuronalScheme α A b v₀ Δt η (n + 1) + b + η (n + 2)) := by
  rw [l1NeuronalScheme.eq_3]
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun k ↦
    (l1NeuronalScheme α A b v₀ Δt η (k + 1) - l1NeuronalScheme α A b v₀ Δt η k) *
      (((n + 2 - k : ℕ) : ℝ) ^ (1 - α) - ((n + 2 - k - 1 : ℕ) : ℝ) ^ (1 - α))) (n + 1)

/-- At the first step `t = 1 * Δt`, the L1 Caputo derivative of the piecewise-linear interpolant
of `l1NeuronalScheme` equals `(A * v₀ + b + η 1) / 2`. -/
theorem caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme_one {α Δt : ℝ} (hα : α < 1)
    (hΔt : 0 < Δt) (A b v₀ : ℝ) (η : ℕ → ℝ) :
    caputoDeriv α 0 (piecewiseLinearMesh Δt (l1NeuronalScheme α A b v₀ Δt η)) ((1 : ℕ) * Δt) =
      (A * v₀ + b + η 1) / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hγ : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΔpow : Δt ^ (-α) * Δt ^ α = 1 := by
    rw [← Real.rpow_add hΔt, neg_add_cancel, Real.rpow_zero]
  rw [caputoDeriv_piecewiseLinearMesh hα hΔt, Finset.sum_range_one, zero_add]
  simp only [Nat.sub_zero, Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
    Real.zero_rpow h1α.ne', sub_zero, mul_one, l1NeuronalScheme_one, l1NeuronalScheme_zero,
    add_sub_cancel_left]
  calc (Δt ^ (-α) / Real.Gamma (2 - α)) *
          ((Δt ^ α * Real.Gamma (2 - α) / 2) * (A * v₀ + b + η 1))
      = (Δt ^ (-α) * Δt ^ α) * (Real.Gamma (2 - α) / Real.Gamma (2 - α)) *
          ((A * v₀ + b + η 1) / 2) := by ring
    _ = (A * v₀ + b + η 1) / 2 := by rw [hΔpow, div_self hγ, one_mul, one_mul]

/-- **Exact L1 Caputo difference identity for `l1NeuronalScheme`**: for every `n : ℕ`, at
`t = (n + 2) * Δt`, the Caputo derivative of the piecewise-linear mesh interpolant equals
`A * v_{n + 1} + b + η_{n + 2}`. -/
theorem caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme {α Δt : ℝ} (hα : α < 1)
    (hΔt : 0 < Δt) (A b v₀ : ℝ) (η : ℕ → ℝ) (n : ℕ) :
    caputoDeriv α 0 (piecewiseLinearMesh Δt (l1NeuronalScheme α A b v₀ Δt η)) ((n + 2 : ℕ) * Δt) =
      A * l1NeuronalScheme α A b v₀ Δt η (n + 1) + b + η (n + 2) := by
  let v := l1NeuronalScheme α A b v₀ Δt η
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hγ : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΔpow : Δt ^ (-α) * Δt ^ α = 1 := by
    rw [← Real.rpow_add hΔt, neg_add_cancel, Real.rpow_zero]
  rw [caputoDeriv_piecewiseLinearMesh hα hΔt v (n + 2), Finset.sum_range_succ]
  have hlast_idx1 : n + 2 - (n + 1) = 1 := by omega
  rw [hlast_idx1]
  simp only [Nat.sub_self, Nat.cast_one, Real.one_rpow, Nat.cast_zero, Real.zero_rpow h1α.ne',
    sub_zero, mul_one]
  have hstep :
      (∑ k ∈ Finset.range (n + 1), (v (k + 1) - v k) *
        (((n + 2 - k : ℕ) : ℝ) ^ (1 - α) - ((n + 2 - k - 1 : ℕ) : ℝ) ^ (1 - α))) +
      (v (n + 2) - v (n + 1)) =
      Δt ^ α * Real.Gamma (2 - α) * (A * v (n + 1) + b + η (n + 2)) := by
    dsimp only [v]
    rw [l1NeuronalScheme_succ_succ]
    ring
  rw [hstep]
  calc (Δt ^ (-α) / Real.Gamma (2 - α)) *
          (Δt ^ α * Real.Gamma (2 - α) * (A * v (n + 1) + b + η (n + 2)))
      = (Δt ^ (-α) * Δt ^ α) * (Real.Gamma (2 - α) / Real.Gamma (2 - α)) *
          (A * v (n + 1) + b + η (n + 2)) := by ring
    _ = A * v (n + 1) + b + η (n + 2) := by rw [hΔpow, div_self hγ, one_mul, one_mul]

/-- **Exact L1 Marchaud–Caputo difference identity for `l1NeuronalScheme`** when `0 < α < 1`. -/
theorem marchaudCaputoDeriv_piecewiseLinearMesh_l1NeuronalScheme {α Δt : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hΔt : 0 < Δt) (A b v₀ : ℝ) (η : ℕ → ℝ) (n : ℕ) :
    marchaudCaputoDeriv α 0 (piecewiseLinearMesh Δt (l1NeuronalScheme α A b v₀ Δt η))
        ((n + 2 : ℕ) * Δt) =
      A * l1NeuronalScheme α A b v₀ Δt η (n + 1) + b + η (n + 2) := by
  rw [marchaudCaputoDeriv_piecewiseLinearMesh hα0 hα1 hΔt,
    caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme hα1 hΔt]

end Papers.arxiv_2606_09328
