module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Betteti, Giacomo Baggio, Sandro
   Zampieri, "A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks",
   arXiv:2603.03201 (v2), https://arxiv.org/abs/2603.03201v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2603_03201.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Monotone

/-!
# Memory Equilibria and Local Exponential Stability in the IDP Hopfield Model

Formalization of Appendix 5.1.1 and Appendix 5.1.2 of *A Dynamical Theory of Sequential Retrieval
in Input-Driven Hopfield Networks* (`arXiv:2603.03201v2`), characterizing memory equilibria
`x⋆_ν = z_ν^2 ξ^ν` of the input-driven plasticity (IDP) Hopfield dynamics under HardTanh
activation and proving their local exponential stability with Jacobian `-I` when `z_ν^2 > 1`.

## Main declarations

* `hardTanhVec_smul_of_bipolar`, `synapticMatrix_toEuclideanLin_hardTanhVec_smul`: action of the
  diagonal HardTanh activation and input-modulated synaptic matrix `W(α)` on scaled bipolar
  memories `γ • ξ^ν`.
* `idpField_smul_memory_eq_zero_iff`, `sq_eq_div_hardTanh_iff`: equilibrium ray equation
  `γ = α_ν ψ(γ)` and its HardTanh piecewise form `z_ν^2 = γ / ψ(γ)`.
* `equilibrium_ray_lt_one`, `equilibrium_ray_eq_one`, `equilibrium_ray_gt_one`: three-regime
  classification for `z_ν^2 < 1` (no positive equilibrium), `z_ν^2 = 1` (segment `(0, 1]`), and
  `z_ν^2 > 1` (unique positive equilibrium `γ = z_ν^2`).
* `memoryEquilibrium`, `idpField_memoryEquilibrium_eq_zero`: the memory equilibrium
  `x⋆_ν = z_ν^2 ξ^ν` for `z_ν^2 > 1`.
* `memoryEquilibrium_not_mem_unitCube`, `hardTanhVec_eq_memory_on_linfBall`,
  `idpField_eq_neg_sub_near_memory`, `hasFDerivAt_idpField_at_memoryEquilibrium`,
  `localExpStability_at_memoryEquilibrium`: exteriority to `[-1, 1]^N`, local affine reduction
  `f(x) = -(x - x⋆_ν)`, Fréchet derivative `Df(x⋆_ν) = -I`, and exponential convergence
  `‖x(t) - x⋆_ν‖ = e^{-t} ‖x(0) - x⋆_ν‖` on integral curves starting in `B(x⋆_ν, z_ν^2 - 1)`.

## Source correspondence

* Appendix 5.1.1: existence and parametrization of `x⋆_ν = z_ν^2 ξ^ν`.
* Appendix 5.1.2: local stability, Jacobian `-I`, and exponential decay.
* Proved entirely under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_03201

open scoped InnerProductSpace Topology

/-! ### 1. Action on Scaled Bipolar Memories -/

section ScaledMemories

/-- For any bipolar vector `ξ ∈ {-1, 1}^N`, the coordinatewise HardTanh activation satisfies
`Ψ(γ • ξ) = ψ(γ) • ξ`. -/
theorem hardTanhVec_smul_of_bipolar {N : ℕ} {ξ : EuclideanSpace ℝ (Fin N)}
    (hξ : ∀ i : Fin N, ξ i = 1 ∨ ξ i = -1) (γ : ℝ) :
    hardTanhVec (γ • ξ) = hardTanh γ • ξ := by
  ext i
  rw [hardTanhVec_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases hξ i with hi | hi
  · simp [hi]
  · simp [hi, hardTanh_neg]

/-- Under Assumption `ass: W`, each stored memory `ξ^ν` is an eigenvector of `W(α)` with
eigenvalue `α_ν`: `W(α) ξ^ν = α_ν • ξ^ν`. -/
theorem synapticMatrix_toEuclideanLin_memory {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (α : Fin P → ℝ) (ν : Fin P) :
    (synapticMatrix ξ α).toEuclideanLin (ξ ν) = α ν • ξ ν := by
  by_cases hN0 : N = 0
  · subst hN0
    ext i
    exact Fin.elim0 i
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    ext i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct]
    simp only [synapticMatrix_apply]
    have hswap :
        ∑ j : Fin N, ((1 / (N : ℝ)) * ∑ μ : Fin P, α μ * (ξ μ i * ξ μ j)) * ξ ν j =
          (1 / (N : ℝ)) * ∑ μ : Fin P, α μ * ξ μ i * ∑ j : Fin N, ξ μ j * ξ ν j := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      ring
    rw [hswap]
    have hinner : ∀ μ : Fin P, ∑ j : Fin N, ξ μ j * ξ ν j = if μ = ν then (N : ℝ) else 0 := by
      intro μ
      have h1 : ⟪ξ μ, ξ ν⟫_ℝ = ∑ j : Fin N, ξ μ j * ξ ν j := by
        simp [PiLp.inner_apply, mul_comm]
      rw [← h1, hξ.inner_eq μ ν]
    simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp [hN]

/-- For orthogonal bipolar memories, the synaptic image of a scaled memory `γ • ξ^ν` under
HardTanh activation is `W(α) Ψ(γ • ξ^ν) = (α_ν ψ(γ)) • ξ^ν`. -/
theorem synapticMatrix_toEuclideanLin_hardTanhVec_smul {N P : ℕ} (_hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (α : Fin P → ℝ) (ν : Fin P) (γ : ℝ) :
    (synapticMatrix ξ α).toEuclideanLin (hardTanhVec (γ • ξ ν)) =
      (α ν * hardTanh γ) • ξ ν := by
  rw [hardTanhVec_smul_of_bipolar (hξ.bipolar ν), map_smul,
    synapticMatrix_toEuclideanLin_memory hξ α ν, smul_smul, mul_comm]

end ScaledMemories

/-! ### 2. Existence and Parametrization of Memory Equilibria (`eq: constr-z`) -/

section EquilibriumExistence

private theorem memory_ne_zero_of_pos {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (ν : Fin P) : ξ ν ≠ 0 := by
  intro hzero
  have h1 : ⟪ξ ν, ξ ν⟫_ℝ = (N : ℝ) := hξ.inner_self ν
  rw [hzero, inner_zero_left] at h1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  linarith

/-- A scaled memory `γ • ξ^ν` is an equilibrium of the IDP Hopfield vector field
`f(x) = -x + W(α) Ψ(x)` if and only if `γ = α_ν ψ(γ)`. -/
theorem idpField_smul_memory_eq_zero_iff {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (α : Fin P → ℝ) (ν : Fin P) (γ : ℝ) :
    idpField (synapticMatrix ξ α) hardTanhVec (γ • ξ ν) = 0 ↔
      γ = α ν * hardTanh γ := by
  rw [idpField_apply, synapticMatrix_toEuclideanLin_hardTanhVec_smul hN hξ α ν γ,
    ← neg_smul, ← add_smul, smul_eq_zero]
  have hne : ξ ν ≠ 0 := memory_ne_zero_of_pos hN hξ ν
  simp only [hne, or_false]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Piecewise evaluation of `γ / ψ(γ)` for `γ > 0` (`eq: constr-z` right-hand side):
it equals `1` on `(0, 1)` and `γ` on `[1, ∞)`. -/
theorem div_hardTanh_eq_ite {γ : ℝ} (hγ : 0 < γ) :
    γ / hardTanh γ = if γ < 1 then 1 else γ := by
  split_ifs with hlt
  · rw [hardTanh_eq_self (by linarith) hlt.le, div_self hγ.ne']
  · push Not at hlt
    rw [hardTanh_eq_one hlt, div_one]

/-- Algebraic equivalence for `γ > 0` and `α_ν = z_ν^2` (`eq: constr-z`):
`γ = z_ν^2 ψ(γ)` if and only if `z_ν^2 = γ / ψ(γ)`, where `γ / ψ(γ)` is `1` on `(0, 1)`
and `γ` on `[1, ∞)`. -/
theorem sq_eq_div_hardTanh_iff {P : ℕ} {z : Fin P → ℝ} {ν : Fin P} {γ : ℝ} (hγ : 0 < γ) :
    (γ = (z ν) ^ 2 * hardTanh γ ↔ (z ν) ^ 2 = γ / hardTanh γ) ∧
      γ / hardTanh γ = if γ < 1 then 1 else γ := by
  refine ⟨?_, div_hardTanh_eq_ite hγ⟩
  have hpos : 0 < hardTanh γ := hardTanh_pos_of_pos hγ
  constructor
  · intro h
    exact (eq_div_iff hpos.ne').mpr h.symm
  · intro h
    exact ((eq_div_iff hpos.ne').mp h).symm

/-- Case `z_ν^2 < 1` of Appendix 5.1.1: no positive scalar multiple `γ • ξ^ν` (`γ > 0`) is an
equilibrium of the IDP Hopfield dynamics. -/
theorem equilibrium_ray_lt_one {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : (z ν) ^ 2 < 1) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ idpField (synapticMatrix ξ α) hardTanhVec (γ • ξ ν) = 0 := by
  rintro ⟨γ, hγ, heq⟩
  have hiff := sq_eq_div_hardTanh_iff (z := z) (ν := ν) hγ
  rw [idpField_smul_memory_eq_zero_iff hN hξ α ν γ, hα ν, hiff.1, hiff.2] at heq
  split_ifs at heq with hlt
  · linarith
  · push Not at hlt
    linarith

/-- Case `z_ν^2 = 1` of Appendix 5.1.1: every `γ ∈ (0, 1]` yields a degenerate equilibrium
`γ • ξ^ν`, whereas no `γ > 1` yields an equilibrium. -/
theorem equilibrium_ray_eq_one {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : (z ν) ^ 2 = 1) :
    (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
        idpField (synapticMatrix ξ α) hardTanhVec (γ • ξ ν) = 0) ∧
      (∀ γ : ℝ, 1 < γ →
        idpField (synapticMatrix ξ α) hardTanhVec (γ • ξ ν) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ
    rw [idpField_smul_memory_eq_zero_iff hN hξ α ν γ, hα ν, hz, one_mul,
      hardTanh_eq_self (by linarith [hγ.1]) hγ.2]
  · intro γ hγ heq
    rw [idpField_smul_memory_eq_zero_iff hN hξ α ν γ, hα ν, hz, one_mul,
      hardTanh_eq_one hγ.le] at heq
    linarith

/-- Case `z_ν^2 > 1` of Appendix 5.1.1: along the positive ray `{γ • ξ^ν : γ > 0}`, there is a
unique equilibrium, occurring at `γ = z_ν^2`. -/
theorem equilibrium_ray_gt_one {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : 1 < (z ν) ^ 2) :
    ∀ γ : ℝ, 0 < γ →
      (idpField (synapticMatrix ξ α) hardTanhVec (γ • ξ ν) = 0 ↔ γ = (z ν) ^ 2) := by
  intro γ hγ
  have hiff := sq_eq_div_hardTanh_iff (z := z) (ν := ν) hγ
  rw [idpField_smul_memory_eq_zero_iff hN hξ α ν γ, hα ν, hiff.1, hiff.2]
  split_ifs with hlt
  · constructor
    · intro h
      linarith
    · intro h
      linarith
  · exact eq_comm

/-- The `ν`-th memory equilibrium `x⋆_ν = z_ν^2 ξ^ν` (`eq:xstar`, Appendix 5.1.1). -/
def memoryEquilibrium {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N))
    (z : Fin P → ℝ) (ν : Fin P) : EuclideanSpace ℝ (Fin N) :=
  (z ν) ^ 2 • ξ ν

/-- Definitional equation for `memoryEquilibrium`. -/
theorem memoryEquilibrium_def {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N))
    (z : Fin P → ℝ) (ν : Fin P) :
    memoryEquilibrium ξ z ν = (z ν) ^ 2 • ξ ν := by rfl

@[simp]
theorem memoryEquilibrium_apply {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N))
    (z : Fin P → ℝ) (ν : Fin P) (i : Fin N) :
    memoryEquilibrium ξ z ν i = (z ν) ^ 2 * ξ ν i := by rfl

/-- When `z_ν^2 > 1` and `α_μ = z_μ^2`, `x⋆_ν = z_ν^2 ξ^ν` is an equilibrium of the IDP
Hopfield vector field (`f(x⋆_ν) = 0`). -/
theorem idpField_memoryEquilibrium_eq_zero {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : 1 < (z ν) ^ 2) :
    idpField (synapticMatrix ξ α) hardTanhVec (memoryEquilibrium ξ z ν) = 0 := by
  rw [memoryEquilibrium_def]
  exact (equilibrium_ray_gt_one hN hξ hα hz ((z ν) ^ 2) (by linarith)).mpr rfl

end EquilibriumExistence

/-! ### 3. Hypercube Exteriority, Jacobian `-I`, and Local Exponential Stability -/

section LocalStability

/-- Every coordinate of `x⋆_ν = z_ν^2 ξ^ν` has magnitude `z_ν^2 > 1` when `z_ν^2 > 1`. -/
theorem one_lt_abs_memoryEquilibrium_apply {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (z : Fin P → ℝ) {ν : Fin P} (hz : 1 < (z ν) ^ 2) (i : Fin N) :
    1 < |memoryEquilibrium ξ z ν i| := by
  have hzpos : 0 < (z ν) ^ 2 := by linarith
  rw [memoryEquilibrium_apply, abs_mul, abs_of_pos hzpos, hξ.abs_eq_one ν i, mul_one]
  exact hz

/-- For `N > 0` and `z_ν^2 > 1`, the memory equilibrium `x⋆_ν = z_ν^2 ξ^ν` lies strictly outside
the closed unit hypercube `[-1, 1]^N` (where HardTanh is non-smooth on `∂[-1, 1]^N`). -/
theorem memoryEquilibrium_not_mem_unitCube {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (z : Fin P → ℝ) {ν : Fin P} (hz : 1 < (z ν) ^ 2) :
    (memoryEquilibrium ξ z ν : Fin N → ℝ) ∉
      Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) := by
  intro hmem
  let i₀ : Fin N := ⟨0, hN⟩
  have hi₀ : memoryEquilibrium ξ z ν i₀ ∈ Set.Icc (-1 : ℝ) 1 := hmem i₀ (Set.mem_univ i₀)
  have habs : |memoryEquilibrium ξ z ν i₀| ≤ 1 := abs_le.mpr hi₀
  have hlt : 1 < |memoryEquilibrium ξ z ν i₀| := one_lt_abs_memoryEquilibrium_apply hξ z hz i₀
  linarith

/-- On the `ℓ^∞`-ball `{x | ∀ i, |x_i - (x⋆_ν)_i| < z_ν^2 - 1}`, every coordinate of `x` lies in
the saturated region `|x_i| > 1` with the same sign as `ξ^ν_i`, so `Ψ(x) = ξ^ν`. -/
theorem hardTanhVec_eq_memory_on_linfBall {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (z : Fin P → ℝ) {ν : Fin P} (_hz : 1 < (z ν) ^ 2)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, |x i - memoryEquilibrium ξ z ν i| < (z ν) ^ 2 - 1) :
    hardTanhVec x = ξ ν := by
  ext i
  rw [hardTanhVec_apply]
  have hdist : -(z ν ^ 2 - 1) < x i - memoryEquilibrium ξ z ν i ∧
      x i - memoryEquilibrium ξ z ν i < z ν ^ 2 - 1 := abs_lt.mp (hx i)
  rw [memoryEquilibrium_apply] at hdist
  rcases hξ.bipolar ν i with h1 | h1
  · rw [h1, mul_one] at hdist
    rw [h1]
    exact hardTanh_eq_one (by linarith)
  · rw [h1, mul_neg_one] at hdist
    rw [h1]
    exact hardTanh_eq_neg_one (by linarith)

/-- On the Euclidean open ball `B(x⋆_ν, z_ν^2 - 1)`, `Ψ(x) = ξ^ν`. -/
theorem hardTanhVec_eq_memory_of_mem_ball {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (z : Fin P → ℝ) {ν : Fin P} (hz : 1 < (z ν) ^ 2)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball (memoryEquilibrium ξ z ν) ((z ν) ^ 2 - 1)) :
    hardTanhVec x = ξ ν := by
  refine hardTanhVec_eq_memory_on_linfBall hξ z hz fun i ↦ ?_
  have hi : ‖(x - memoryEquilibrium ξ z ν) i‖ ≤ ‖x - memoryEquilibrium ξ z ν‖ :=
    PiLp.norm_apply_le (x - memoryEquilibrium ξ z ν) i
  rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hi
  exact lt_of_le_of_lt hi (Metric.mem_ball.mp hx)

/-- On the Euclidean open ball `B(x⋆_ν, z_ν^2 - 1)`, the IDP Hopfield vector field simplifies
to the linear contraction `f(x) = -(x - x⋆_ν)`. -/
theorem idpField_eq_neg_sub_near_memory {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : 1 < (z ν) ^ 2)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball (memoryEquilibrium ξ z ν) ((z ν) ^ 2 - 1)) :
    idpField (synapticMatrix ξ α) hardTanhVec x = -(x - memoryEquilibrium ξ z ν) := by
  rw [idpField_apply, hardTanhVec_eq_memory_of_mem_ball hξ z hz hx,
    synapticMatrix_toEuclideanLin_memory hξ α ν, hα ν, ← memoryEquilibrium_def]
  abel

/-- Jacobian of the IDP Hopfield vector field at `x⋆_ν` (`eq: stab`, Appendix 5.1.2):
`Df(x⋆_ν) = -I` for all `z_ν^2 > 1`. -/
theorem hasFDerivAt_idpField_at_memoryEquilibrium {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : 1 < (z ν) ^ 2) :
    HasFDerivAt (idpField (synapticMatrix ξ α) hardTanhVec)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
      (memoryEquilibrium ξ z ν) := by
  let xStar := memoryEquilibrium ξ z ν
  have hball : Metric.ball xStar ((z ν) ^ 2 - 1) ∈ 𝓝 xStar :=
    Metric.ball_mem_nhds xStar (sub_pos.mpr hz)
  have hev : idpField (synapticMatrix ξ α) hardTanhVec =ᶠ[𝓝 xStar]
      fun x ↦ -(x - xStar) := by
    filter_upwards [hball] with x hx
    exact idpField_eq_neg_sub_near_memory hξ hα hz hx
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ -(x - xStar))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) xStar :=
    ((hasFDerivAt_id (𝕜 := ℝ) xStar).sub_const xStar).neg
  exact hlin.congr_of_eventuallyEq hev

private theorem exp_smul_sub_eq_of_mem_ball_Ico {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : 1 < (z ν) ^ 2)
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsIntegralCurveOn x (fun _ y ↦ idpField (synapticMatrix ξ α) hardTanhVec y)
      (Set.Ici 0))
    {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ t ∈ Set.Ico (0 : ℝ) T,
      x t ∈ Metric.ball (memoryEquilibrium ξ z ν) ((z ν) ^ 2 - 1)) :
    x T - memoryEquilibrium ξ z ν = Real.exp (-T) • (x 0 - memoryEquilibrium ξ z ν) := by
  let xStar := memoryEquilibrium ξ z ν
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ Real.exp t • (x t - xStar)
  have hgcont : ContinuousOn g (Set.Icc 0 T) := by
    refine Real.continuous_exp.continuousOn.smul ?_
    exact (hx.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const
  have hgderiv : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt g 0 (Set.Ici t) t := by
    intro t ht
    have hxt : HasDerivWithinAt x (-(x t - xStar)) (Set.Ici t) t := by
      have h1 := (hx t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
      dsimp only at h1
      rwa [idpField_eq_neg_sub_near_memory hξ hα hz (hin t ht)] at h1
    have hsub : HasDerivWithinAt (fun u ↦ x u - xStar) (-(x t - xStar)) (Set.Ici t) t := by
      simpa using hxt.sub_const xStar
    have hexp : HasDerivWithinAt Real.exp (Real.exp t) (Set.Ici t) t :=
      (Real.hasDerivAt_exp t).hasDerivWithinAt
    have hsmul := hexp.smul hsub
    have hzero : Real.exp t • -(x t - xStar) + Real.exp t • (x t - xStar) = 0 := by
      rw [smul_neg, neg_add_cancel]
    rwa [hzero] at hsmul
  have hconst := constant_of_has_deriv_right_zero hgcont hgderiv T (Set.right_mem_Icc.mpr hT)
  have h0 : g 0 = x 0 - xStar := by simp [g]
  rw [h0] at hconst
  calc
    x T - xStar = (Real.exp (-T) * Real.exp T) • (x T - xStar) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-T) • g T := by
      simp [g, mul_smul]
    _ = Real.exp (-T) • (x 0 - xStar) := by
      rw [hconst]

/-- Local exponential stability of `x⋆_ν` (Appendix 5.1.2): any integral curve of the IDP
Hopfield dynamics starting inside `B(x⋆_ν, z_ν^2 - 1)` remains inside the ball for all `t ≥ 0`
and satisfies `x(t) - x⋆_ν = e^{-t}(x(0) - x⋆_ν)`, `‖x(t) - x⋆_ν‖ = e^{-t} ‖x(0) - x⋆_ν‖`,
and `x(t) → x⋆_ν` as `t → +∞`. -/
theorem localExpStability_at_memoryEquilibrium {N P : ℕ}
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {α z : Fin P → ℝ} (hα : ∀ μ, α μ = (z μ) ^ 2) {ν : Fin P} (hz : 1 < (z ν) ^ 2)
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsIntegralCurveOn x (fun _ y ↦ idpField (synapticMatrix ξ α) hardTanhVec y)
      (Set.Ici 0))
    (hx0 : ‖x 0 - memoryEquilibrium ξ z ν‖ < (z ν) ^ 2 - 1) :
    (∀ t : ℝ, 0 ≤ t →
        x t - memoryEquilibrium ξ z ν = Real.exp (-t) • (x 0 - memoryEquilibrium ξ z ν)) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖x t - memoryEquilibrium ξ z ν‖ = Real.exp (-t) * ‖x 0 - memoryEquilibrium ξ z ν‖) ∧
      Filter.Tendsto x Filter.atTop (nhds (memoryEquilibrium ξ z ν)) := by
  let xStar := memoryEquilibrium ξ z ν
  let r : ℝ := (z ν) ^ 2 - 1
  have hball : ∀ t : ℝ, 0 ≤ t → x t ∈ Metric.ball xStar r := by
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := {t ∈ Set.Ici (0 : ℝ) | x t ∉ Metric.ball xStar r}
    have hBne : B.Nonempty := by
      rcases hnot with ⟨t, ht0, htout⟩
      exact ⟨t, ht0, htout⟩
    have hBclosed : IsClosed B := by
      have hcont : ContinuousOn x (Set.Ici 0) := hx.continuousOn
      have hpre : IsClosed ((Set.Ici (0 : ℝ)) ∩ x ⁻¹' (Metric.ball xStar r)ᶜ) :=
        hcont.preimage_isClosed_of_isClosed isClosed_Ici Metric.isOpen_ball.isClosed_compl
      exact hpre
    have hBbdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
    let t₀ : ℝ := sInf B
    have ht₀B : t₀ ∈ B := hBclosed.csInf_mem hBne hBbdd
    have ht₀pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀B.1 (fun h0 ↦ ?_)
      have h0in : x 0 ∈ Metric.ball xStar r := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hx0
      exact ht₀B.2 (h0 ▸ h0in)
    have hprior : ∀ u ∈ Set.Ico (0 : ℝ) t₀, x u ∈ Metric.ball xStar r := by
      intro u hu
      by_contra hout
      have huB : u ∈ B := ⟨hu.1, hout⟩
      exact not_le_of_gt hu.2 (csInf_le hBbdd huB)
    have heq := exp_smul_sub_eq_of_mem_ball_Ico hξ hα hz hx ht₀B.1 hprior
    have hexp_le : Real.exp (-t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm : ‖x t₀ - xStar‖ ≤ ‖x 0 - xStar‖ := by
      rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
    have ht₀in : x t₀ ∈ Metric.ball xStar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hnorm hx0
    exact ht₀B.2 ht₀in
  have hexact : ∀ t : ℝ, 0 ≤ t →
      x t - xStar = Real.exp (-t) • (x 0 - xStar) := by
    intro t ht
    exact exp_smul_sub_eq_of_mem_ball_Ico hξ hα hz hx ht (fun u hu ↦ hball u hu.1)
  refine ⟨hexact, ?_, ?_⟩
  · intro t ht
    rw [hexact t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  · have hlim0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) • (x 0 - xStar))
        Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (x 0 - xStar)
    have hlim1 : Filter.Tendsto (fun t : ℝ ↦ x t - xStar) Filter.atTop (nhds 0) := by
      refine hlim0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hexact t ht).symm
    simpa [sub_add_cancel] using hlim1.add_const xStar

end LocalStability

end Papers.arxiv_2603_03201
