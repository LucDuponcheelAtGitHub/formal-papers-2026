module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Nam T. Nguyen, Truong X.
   Nghiem, "Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems",
   arXiv:2604.13297 (v1), https://arxiv.org/abs/2604.13297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13297.LocalStability

import Papers.arxiv_2604_13297.NeuralHamiltonian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Case Studies: Nonlinear Toda Lattice and Autonomous Double Pendulum Port-Hamiltonian Systems

Formalization of the two physical port-Hamiltonian case studies from Section V
(`5-NumericalResults.tex`) of
`arXiv:2604.13297v1`:

1. **Section V-A — The $\ell$-Particle Nonlinear Toda Lattice PHS**:
   - Block interconnection matrix $J = \begin{bmatrix} 0 & I_\ell \\ -I_\ell & 0 \end{bmatrix}$,
     damping matrix $R = \mathrm{diag}(0, \gamma_1, \dots, \gamma_\ell)$, and port vector
     $G = [0, \mathbf{e}_1^\top]^\top$ (`todaJ`, `todaR`, `todaG`), with skew-symmetry
     $J^\top = -J$ and positive semidefiniteness $R \succeq 0$ for $\gamma_i \ge 0$.
   - Nonlinear non-convex Toda lattice Hamiltonian
     $$
     H(\mathbf{q}, \mathbf{p}) = \sum_{i=0}^{\ell} \frac{1}{2} p_i^2
       + \sum_{i=0}^{\ell-1} e^{q_i - q_{i+1}} + e^{q_\ell} - q_0 - (\ell + 1)
       + \epsilon(1 - \cos q_0)
     $$
     on `EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))` (`todaHamiltonian`).
   - Exact telescoping decomposition into $\psi(u) = e^u - u - 1 \ge 0$, proving global
     nonnegativity, strict positivity away from $\mathbf{0}$, strict local minimality at
     $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$, $C^1$ regularity, the explicit gradient vector
     `todaGradientVec` (`hasGradientAt_todaHamiltonian`, `gradient_todaHamiltonian`), local
     uniqueness of critical points on $|q_0| \le \pi$ (`todaGradientVec_eq_zero_iff`,
     `gradient_todaHamiltonian_eq_zero_iff_of_abs_le_pi`), global uniqueness for
     $0 \le \epsilon \le 1 - e^{-\pi/(\ell+1)}$ (`todaGradientVec_eq_zero_iff_of_le`,
     `gradient_todaHamiltonian_eq_zero_iff_of_le`), an explicit nonzero critical point and
     equilibrium counterexample for $\epsilon \ge 1$ (`exists_ne_zero_todaGradientVec_eq_zero`,
     `exists_ne_zero_gradient_todaHamiltonian_eq_zero`, `exists_ne_zero_equilibrium_todaPHS`,
     `not_forall_unique_gradient_todaHamiltonian_eq_zero`), and Lyapunov stability of the bundled
     Toda lattice PHS (`todaPHS`, `isLyapunovStable_todaPHS_zero`).
2. **Section V-B — The Autonomous Double Pendulum PHS**:
   - Physical parameter record `DoublePendulum` and the paper's experiment parameters
     `paperDoublePendulum` ($m_1 = m_2 = 2$, $l_1 = l_2 = 1/2$, $g = 9.81$,
     $\gamma_1 = \gamma_2 = 1/2$).
   - Configuration-dependent mass matrix $M(\theta_1, \theta_2)$ (`doublePendulumMassMatrix`),
     symmetry, exact determinant
     $\det M(\theta_1, \theta_2) = m_2 l_1^2 l_2^2 (m_1 + m_2 \sin^2(\theta_1 - \theta_2)) > 0$,
     and kinetic energy $\frac{1}{2} \mathbf{p}^\top M^{-1}(\mathbf{q}) \mathbf{p}$
     (`doublePendulumKineticEnergy`).
   - Gravity potential energy $V(\theta_1, \theta_2)$ (`doublePendulumPotential`), literal
     unshifted total Hamiltonian (`doublePendulumUnshiftedHamiltonian`, which takes negative
     value $V(0, 0) < 0$ at downward equilibria), potential-shifted nonnegative Hamiltonian
     (`doublePendulumHamiltonian` with identical gradient $\nabla H$), the infinite lattice of
     downward stable equilibria $\mathbf{x}_{\mathrm{eq}}(n_z, m_z) = (2n_z\pi, 2m_z\pi, 0, 0)$
     (`doublePendulumEquilibrium`), strict local minimality on radius $\varepsilon = \pi$,
     Lyapunov stability of every equilibrium (`doublePendulumPHS`,
     `isLyapunovStable_doublePendulumPHS`), and pairwise disjointness of the active balls
     $\Omega_b(\mathbf{x}_{\mathrm{eq}}(n_z, m_z))$ for any $b < \pi$ (including $b = 1/2$).
-/

public section

namespace Papers.arxiv_2604_13297

open Matrix Filter Topology
open scoped RealInnerProductSpace Gradient

noncomputable section

/-! ### 1. Section V-A: The $\ell$-Particle Nonlinear Toda Lattice PHS -/

section TodaLattice

/-- Skew-symmetric block interconnection matrix of the $\ell$-particle Toda lattice
(`5-NumericalResults.tex`, lines 16--19):
$$
J = \begin{bmatrix} 0 & I_\ell \\ -I_\ell & 0 \end{bmatrix}.
$$ -/
@[expose]
def todaJ (ℓ : ℕ) : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Dissipative block matrix of the $\ell$-particle Toda lattice (`5-NumericalResults.tex`,
lines 20--23):
$$
R(\gamma) = \begin{bmatrix} 0 & 0 \\ 0 & \mathrm{diag}(\gamma_1, \dots, \gamma_\ell)
\end{bmatrix}.
$$ -/
@[expose]
def todaR {ℓ : ℕ} (γ : Fin ℓ → ℝ) : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.diagonal γ)

/-- Input port matrix $G = [0, \mathbf{e}_1^\top]^\top \in \mathbb{R}^{2\ell \times 1}$ of the
$\ell$-particle Toda lattice (`5-NumericalResults.tex`, lines 25--31). -/
@[expose]
def todaG (ℓ : ℕ) : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin 1) ℝ :=
  Matrix.of fun idx _ ↦
    match idx with
    | Sum.inl _ => 0
    | Sum.inr i => if i.val = 0 then 1 else 0

/-- The Toda lattice interconnection matrix $J$ is skew-symmetric: $J^\top = -J$. -/
@[simp]
theorem transpose_todaJ (ℓ : ℕ) : (todaJ ℓ)ᵀ = -todaJ ℓ := by
  simp [todaJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- The Toda lattice dissipation matrix $R(\gamma)$ is symmetric: $R(\gamma)^\top = R(\gamma)$. -/
@[simp]
theorem transpose_todaR {ℓ : ℕ} (γ : Fin ℓ → ℝ) : (todaR γ)ᵀ = todaR γ := by
  simp [todaR, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose]

/-- The quadratic form of `todaR γ` equals $\sum_{i=0}^{\ell-1} \gamma_i p_i^2$. -/
theorem dotProduct_mulVec_todaR {ℓ : ℕ} (γ : Fin ℓ → ℝ) (x : Fin ℓ ⊕ Fin ℓ → ℝ) :
    x ⬝ᵥ (todaR γ *ᵥ x) = ∑ i : Fin ℓ, γ i * x (Sum.inr i) ^ 2 := by
  dsimp [todaR, dotProduct, mulVec]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ i : Fin ℓ, x (Sum.inl i) *
      ∑ j : Fin ℓ ⊕ Fin ℓ,
        Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) 0 0 (Matrix.diagonal γ)
          (Sum.inl i) j * x j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases j <;> simp
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sum_type]
  have h1 : (∑ j : Fin ℓ,
      Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) 0 0 (Matrix.diagonal γ)
        (Sum.inr i) (Sum.inl j) * x (Sum.inl j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  have h2 : (∑ j : Fin ℓ,
      Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) 0 0 (Matrix.diagonal γ)
        (Sum.inr i) (Sum.inr j) * x (Sum.inr j)) = γ i * x (Sum.inr i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [h1, h2, zero_add]
  ring

/-- When all damping coefficients satisfy $\gamma_i \ge 0$, the Toda dissipation matrix $R(\gamma)$
is positive semidefinite. -/
theorem posSemidef_todaR {ℓ : ℕ} {γ : Fin ℓ → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    (todaR γ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (transpose_todaR γ) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_todaR]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i) (sq_nonneg _)

/-- Auxiliary convex exponential excess function $\psi(u) = e^u - u - 1$. -/
private def expExcess (u : ℝ) : ℝ :=
  Real.exp u - u - 1

private theorem expExcess_zero : expExcess 0 = 0 := by
  simp [expExcess]

private theorem expExcess_nonneg (u : ℝ) : 0 ≤ expExcess u := by
  unfold expExcess
  linarith [Real.add_one_le_exp u]

private theorem hasDerivAt_expExcess (u : ℝ) :
    HasDerivAt expExcess (Real.exp u - 1) u := by
  unfold expExcess
  simpa using ((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const 1

private theorem strictMonoOn_expExcess_Ici : StrictMonoOn expExcess (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun u hu ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_expExcess w).continuousAt).continuousOn
  · rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(hasDerivAt_expExcess u).deriv, sub_pos, Real.one_lt_exp_iff]
    exact hu

private theorem strictAntiOn_expExcess_Iic : StrictAntiOn expExcess (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) ?_ fun u hu ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_expExcess w).continuousAt).continuousOn
  · rw [interior_Iic, Set.mem_Iio] at hu
    rw [(hasDerivAt_expExcess u).deriv, sub_neg, Real.exp_lt_one_iff]
    exact hu

private theorem expExcess_pos_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 0 < expExcess u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have h := strictAntiOn_expExcess_Iic hlt.le (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hlt
    rwa [expExcess_zero] at h
  · have h := strictMonoOn_expExcess_Ici (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hgt.le hgt
    rwa [expExcess_zero] at h

private theorem expExcess_eq_zero_iff {u : ℝ} : expExcess u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact (expExcess_pos_of_ne_zero hu).ne' h
  · rintro rfl
    exact expExcess_zero

/-- Telescoping identity for finite differences along `Fin (ℓ + 1)`:
$\sum_{i=0}^{\ell-1} (q_{i} - q_{i+1}) + q_\ell = q_0$. -/
private theorem sum_sub_add_last_eq_zero_apply (ℓ : ℕ) (q : Fin (ℓ + 1) → ℝ) :
    (∑ i : Fin ℓ, (q i.castSucc - q i.succ)) + q (Fin.last ℓ) = q 0 := by
  induction ℓ with
  | zero =>
    simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i ↦ q i.castSucc)
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    have hsum : (∑ i : Fin k, (q i.castSucc.castSucc - q i.castSucc.succ)) =
        ∑ i : Fin k, (q i.castSucc.castSucc - q i.succ.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.castSucc.succ = i.succ.castSucc := by ext; rfl
      rw [hi]
    rw [h0] at hih
    rw [hsum, hlast]
    linarith

/-- Nonlinear non-convex Hamiltonian of the $(\ell + 1)$-particle Toda lattice system
(`5-NumericalResults.tex`, lines 39--43):
$$
H(\mathbf{q}, \mathbf{p}) = \sum_{i=0}^{\ell} \frac{1}{2} p_i^2
  + \sum_{i=0}^{\ell-1} e^{q_i - q_{i+1}} + e^{q_\ell} - q_0 - (\ell + 1)
  + \epsilon(1 - \cos q_0).
$$ -/
@[expose]
def todaHamiltonian (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) : ℝ :=
  (∑ i : Fin (ℓ + 1), (1 / 2 : ℝ) * x (Sum.inr i) ^ 2) +
    (∑ i : Fin ℓ, Real.exp (x (Sum.inl i.castSucc) - x (Sum.inl i.succ))) +
    Real.exp (x (Sum.inl (Fin.last ℓ))) - x (Sum.inl 0) - ((ℓ : ℝ) + 1) +
    ε * (1 - Real.cos (x (Sum.inl 0)))

/-- Decomposition of `todaHamiltonian` into a sum of squares of momenta, nonnegative exponential
excess terms $\psi(u) = e^u - u - 1$, and $\epsilon(1 - \cos q_0)$. -/
private theorem todaHamiltonian_eq_sum_expExcess (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    todaHamiltonian ℓ ε x =
      (∑ i : Fin (ℓ + 1), (1 / 2 : ℝ) * x (Sum.inr i) ^ 2) +
        (∑ i : Fin ℓ, expExcess (x (Sum.inl i.castSucc) - x (Sum.inl i.succ))) +
        expExcess (x (Sum.inl (Fin.last ℓ))) +
        ε * (1 - Real.cos (x (Sum.inl 0))) := by
  unfold todaHamiltonian expExcess
  have htel := sum_sub_add_last_eq_zero_apply ℓ (fun i ↦ x (Sum.inl i))
  rw [Finset.sum_sub_distrib] at htel
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  linarith

/-- At the origin $\mathbf{x} = \mathbf{0}$, the Toda lattice Hamiltonian vanishes:
$H_{\mathrm{Toda}}(\mathbf{0}) = 0$. -/
@[simp]
theorem todaHamiltonian_zero (ℓ : ℕ) (ε : ℝ) :
    todaHamiltonian ℓ ε 0 = 0 := by
  rw [todaHamiltonian_eq_sum_expExcess]
  simp [expExcess_zero]

/-- For $\epsilon \ge 0$, the Toda lattice Hamiltonian is globally nonnegative. -/
theorem todaHamiltonian_nonneg (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    0 ≤ todaHamiltonian ℓ ε x := by
  rw [todaHamiltonian_eq_sum_expExcess]
  have hp : 0 ≤ ∑ i : Fin (ℓ + 1), (1 / 2 : ℝ) * x (Sum.inr i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hq : 0 ≤ ∑ i : Fin ℓ, expExcess (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) :=
    Finset.sum_nonneg fun i _ ↦ expExcess_nonneg _
  have hlast : 0 ≤ expExcess (x (Sum.inl (Fin.last ℓ))) := expExcess_nonneg _
  have hcos : 0 ≤ ε * (1 - Real.cos (x (Sum.inl 0))) :=
    mul_nonneg hε (sub_nonneg.mpr (Real.cos_le_one _))
  linarith

private theorem eq_zero_of_sub_succ_eq_zero_of_last_eq_zero {ℓ : ℕ} {q : Fin (ℓ + 1) → ℝ}
    (hdiff : ∀ i : Fin ℓ, q i.castSucc - q i.succ = 0) (hlast : q (Fin.last ℓ) = 0) :
    ∀ i : Fin (ℓ + 1), q i = 0 := by
  induction ℓ with
  | zero =>
    intro i
    fin_cases i
    exact hlast
  | succ k ih =>
    have hk_last : q (Fin.last k).castSucc = 0 := by
      have h1 := hdiff (Fin.last k)
      have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [h2, hlast, sub_zero] at h1
      exact h1
    have hall_cast : ∀ i : Fin (k + 1), q i.castSucc = 0 :=
      ih (fun i ↦ hdiff i.castSucc) hk_last
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j
      exact hall_cast j

/-- The Toda lattice Hamiltonian with $\epsilon \ge 0$ vanishes if and only if
$\mathbf{x} = \mathbf{0}$. -/
theorem todaHamiltonian_eq_zero_iff (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    todaHamiltonian ℓ ε x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    rw [todaHamiltonian_eq_sum_expExcess] at h0
    have hp_nonneg : 0 ≤ ∑ i : Fin (ℓ + 1), (1 / 2 : ℝ) * x (Sum.inr i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hq_nonneg : 0 ≤ ∑ i : Fin ℓ, expExcess (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) :=
      Finset.sum_nonneg fun i _ ↦ expExcess_nonneg _
    have hlast_nonneg : 0 ≤ expExcess (x (Sum.inl (Fin.last ℓ))) := expExcess_nonneg _
    have hcos_nonneg : 0 ≤ ε * (1 - Real.cos (x (Sum.inl 0))) :=
      mul_nonneg hε (sub_nonneg.mpr (Real.cos_le_one _))
    have hp_zero : (∑ i : Fin (ℓ + 1), (1 / 2 : ℝ) * x (Sum.inr i) ^ 2) = 0 := by linarith
    have hq_zero :
        (∑ i : Fin ℓ, expExcess (x (Sum.inl i.castSucc) - x (Sum.inl i.succ))) = 0 := by linarith
    have hlast_zero : expExcess (x (Sum.inl (Fin.last ℓ))) = 0 := by linarith
    have hp_all : ∀ i : Fin (ℓ + 1), x (Sum.inr i) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).mp
        hp_zero i (Finset.mem_univ i)
      nlinarith
    have hdiff_all : ∀ i : Fin ℓ, x (Sum.inl i.castSucc) - x (Sum.inl i.succ) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ expExcess_nonneg _).mp
        hq_zero i (Finset.mem_univ i)
      exact expExcess_eq_zero_iff.mp hi
    have hlast_eq : x (Sum.inl (Fin.last ℓ)) = 0 := expExcess_eq_zero_iff.mp hlast_zero
    have hq_all : ∀ i : Fin (ℓ + 1), x (Sum.inl i) = 0 :=
      eq_zero_of_sub_succ_eq_zero_of_last_eq_zero hdiff_all hlast_eq
    ext idx
    cases idx with
    | inl i => simp [hq_all i]
    | inr i => simp [hp_all i]
  · rintro rfl
    exact todaHamiltonian_zero ℓ ε

/-- For $\epsilon \ge 0$, the Toda lattice Hamiltonian is strictly positive at every nonzero state
$\mathbf{x} \neq \mathbf{0}$. -/
theorem todaHamiltonian_pos_of_ne_zero (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))} (hx : x ≠ 0) :
    0 < todaHamiltonian ℓ ε x :=
  lt_of_le_of_ne (todaHamiltonian_nonneg ℓ hε x)
    (fun h ↦ hx ((todaHamiltonian_eq_zero_iff ℓ hε x).mp h.symm))

/-- The origin $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$ is a strict local minimum (in fact a strict
global minimum) of the Toda lattice Hamiltonian for $\epsilon \ge 0$. -/
theorem isStrictLocalMin_todaHamiltonian (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsStrictLocalMin (todaHamiltonian ℓ ε) 0 := by
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [todaHamiltonian_zero]
  exact todaHamiltonian_pos_of_ne_zero ℓ hε hx.2

/-- The Toda lattice Hamiltonian is continuously differentiable ($C^1$) on
$\mathbb{R}^{2(\ell+1)}$. -/
theorem contDiff_todaHamiltonian (ℓ : ℕ) (ε : ℝ) :
    ContDiff ℝ 1 (todaHamiltonian ℓ ε) := by
  unfold todaHamiltonian
  have hproj : ∀ idx : Fin (ℓ + 1) ⊕ Fin (ℓ + 1),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) ↦ x idx) :=
    fun idx ↦ (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff
  refine (((((ContDiff.sum fun i _ ↦ ?_).add (ContDiff.sum fun i _ ↦ ?_)).add ?_).sub
    (hproj (Sum.inl 0))).sub contDiff_const).add ?_
  · exact contDiff_const.mul ((hproj (Sum.inr i)).pow 2)
  · exact Real.contDiff_exp.comp ((hproj (Sum.inl i.castSucc)).sub (hproj (Sum.inl i.succ)))
  · exact Real.contDiff_exp.comp (hproj (Sum.inl (Fin.last ℓ)))
  · exact contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp (hproj (Sum.inl 0))))

/-- Outgoing spring tension term at particle $i \in \{0, \dots, \ell\}$:
$e^{q_i - q_{i+1}}$ for $i < \ell$ and $e^{q_\ell}$ for $i = \ell$. -/
@[expose]
def todaOutgoingSpring (ℓ : ℕ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) (i : Fin (ℓ + 1)) : ℝ :=
  if h : i.val < ℓ then
    Real.exp (x (Sum.inl i) - x (Sum.inl ⟨i.val + 1, Nat.succ_lt_succ h⟩))
  else
    Real.exp (x (Sum.inl i))

/-- Explicit gradient vector $\nabla_{\mathbf{x}} H_{\mathrm{Toda}}(\mathbf{x})$ from line 44 of
`5-NumericalResults.tex`:
- displacement components:
  - for $i = 0$: $e^{q_0 - q_1} - 1 + \epsilon \sin(q_0)$ (or $e^{q_0} - 1 + \epsilon \sin(q_0)$
    when $\ell = 0$),
  - for $0 < i < \ell$: $e^{q_i - q_{i+1}} - e^{q_{i-1} - q_i}$,
  - for $i = \ell > 0$: $e^{q_\ell} - e^{q_{\ell-1} - q_\ell}$;
- momentum components: $p_i$. -/
@[expose]
def todaGradientVec (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl i =>
      todaOutgoingSpring ℓ x i -
        if h0 : 0 < i.val then
          todaOutgoingSpring ℓ x ⟨i.val - 1, by omega⟩
        else
          1 - ε * Real.sin (x (Sum.inl 0))
    | Sum.inr i => x (Sum.inr i)

@[simp]
theorem todaGradientVec_inr (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) (i : Fin (ℓ + 1)) :
    todaGradientVec ℓ ε x (Sum.inr i) = x (Sum.inr i) :=
  rfl

@[simp]
theorem todaGradientVec_inl_zero (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    todaGradientVec ℓ ε x (Sum.inl 0) =
      (if h : 0 < ℓ then
        Real.exp (x (Sum.inl 0) - x (Sum.inl ⟨1, Nat.succ_lt_succ h⟩))
      else
        Real.exp (x (Sum.inl 0))) - 1 + ε * Real.sin (x (Sum.inl 0)) := by
  change todaOutgoingSpring ℓ x 0 - (1 - ε * Real.sin (x (Sum.inl 0))) =
    todaOutgoingSpring ℓ x 0 - 1 + ε * Real.sin (x (Sum.inl 0))
  ring

@[simp]
theorem todaGradientVec_zero (ℓ : ℕ) (ε : ℝ) :
    todaGradientVec ℓ ε 0 = 0 := by
  ext idx
  cases idx with
  | inl i =>
    dsimp [todaGradientVec, todaOutgoingSpring]
    split_ifs <;> simp
  | inr i =>
    rfl

private theorem hasGradientAt_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (idx : ι)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ y idx) (EuclideanSpace.single idx (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private theorem hasGradientAt_comp_hasDerivAt {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {g' x : EuclideanSpace ℝ ι} {h : ℝ → ℝ} {h' : ℝ}
    (hh : HasDerivAt h h' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ h (g y)) (h' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hh.comp_hasFDerivAt x hg.hasFDerivAt

private theorem hasGradientAt_fun_add {ι : Type*} [Fintype ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {f' g' x : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.fun_add hg.hasFDerivAt

private theorem hasGradientAt_fun_sub {ι : Type*} [Fintype ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {f' g' x : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.fun_sub hg.hasFDerivAt

private theorem hasGradientAt_fun_sum {ι ι' : Type*} [Fintype ι] (s : Finset ι')
    {f : ι' → EuclideanSpace ℝ ι → ℝ} {f' : ι' → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

private theorem euclideanSpace_sum_apply {ι ι' : Type} [Fintype ι']
    (f : ι' → EuclideanSpace ℝ ι) (idx : ι) :
    (∑ i : ι', f i) idx = ∑ i : ι', f i idx :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) idx) f Finset.univ

private theorem sum_mul_ite_castSucc {ℓ : ℕ} (f : Fin ℓ → ℝ) (j : Fin (ℓ + 1)) :
    (∑ i : Fin ℓ, f i * if j = i.castSucc then (1 : ℝ) else 0) =
      if h : j.val < ℓ then f ⟨j.val, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val, h⟩]
    · simp
    · intro i _ hne
      have hne' : j ≠ i.castSucc := fun eq ↦ hne (Fin.ext (by
        simpa using (congrArg Fin.val eq).symm))
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j ≠ i.castSucc := fun eq ↦ by
      have := congrArg Fin.val eq; simp at this; omega
    simp [hne]

private theorem sum_mul_ite_succ {ℓ : ℕ} (f : Fin ℓ → ℝ) (j : Fin (ℓ + 1)) :
    (∑ i : Fin ℓ, f i * if j = i.succ then (1 : ℝ) else 0) =
      if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · have hs : (⟨j.val - 1, by omega⟩ : Fin ℓ).succ = j := Fin.ext (by simp; omega)
      simp [hs]
    · intro i _ hne
      have hne' : j ≠ i.succ := fun eq ↦ hne (Fin.ext (by
        have := congrArg Fin.val eq; simp at this ⊢; omega))
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos h)
    simp [hj0, (Fin.succ_ne_zero i).symm]

private theorem todaGradientVec_inl_sum_eq (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) (j : Fin (ℓ + 1)) :
    ((∑ i : Fin ℓ,
        Real.exp (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) *
          ((if j = i.castSucc then (1 : ℝ) else 0) - (if j = i.succ then 1 else 0))) +
        Real.exp (x (Sum.inl (Fin.last ℓ))) * (if j = Fin.last ℓ then (1 : ℝ) else 0) -
        (if j = 0 then (1 : ℝ) else 0) +
        ε * Real.sin (x (Sum.inl 0)) * (if j = 0 then (1 : ℝ) else 0)) =
      todaGradientVec ℓ ε x (Sum.inl j) := by
  let s : Fin ℓ → ℝ := fun i ↦ todaOutgoingSpring ℓ x i.castSucc
  have hs_eq : ∀ i : Fin ℓ,
      Real.exp (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) = s i := fun i ↦ by
    dsimp [s, todaOutgoingSpring]
    simp only [i.isLt, ↓reduceDIte]
    rfl
  have hsplit : (∑ i : Fin ℓ,
      Real.exp (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) *
        ((if j = i.castSucc then (1 : ℝ) else 0) - (if j = i.succ then 1 else 0))) =
      (∑ i : Fin ℓ, s i * if j = i.castSucc then (1 : ℝ) else 0) -
      (∑ i : Fin ℓ, s i * if j = i.succ then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs_eq i]; ring
  rw [hsplit, sum_mul_ite_castSucc, sum_mul_ite_succ]
  have hplus : (if h : j.val < ℓ then s ⟨j.val, h⟩ else 0) +
      Real.exp (x (Sum.inl (Fin.last ℓ))) * (if j = Fin.last ℓ then (1 : ℝ) else 0) =
      todaOutgoingSpring ℓ x j := by
    by_cases hj : j.val < ℓ
    · have hne : j ≠ Fin.last ℓ := Fin.ne_of_val_ne (by simp; omega)
      simp [hj, hne, s, todaOutgoingSpring]
    · have hj_eq : j = Fin.last ℓ := Fin.ext (by simp; omega)
      simp [hj_eq, todaOutgoingSpring]
  have hminus : (if h : 0 < j.val then s ⟨j.val - 1, by omega⟩ else 0) +
      (if j = 0 then (1 : ℝ) else 0) -
      ε * Real.sin (x (Sum.inl 0)) * (if j = 0 then (1 : ℝ) else 0) =
      if h0 : 0 < j.val then todaOutgoingSpring ℓ x ⟨j.val - 1, by omega⟩
      else 1 - ε * Real.sin (x (Sum.inl 0)) := by
    by_cases hj0 : 0 < j.val
    · have hne : j ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt hj0)
      simp [hj0, hne, s]
    · have hj_eq : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj0)
      simp [hj_eq]
  change _ = todaOutgoingSpring ℓ x j -
    if h0 : 0 < j.val then todaOutgoingSpring ℓ x ⟨j.val - 1, by omega⟩
    else 1 - ε * Real.sin (x (Sum.inl 0))
  linarith

/-- The explicit vector `todaGradientVec ℓ ε x` is a `HasGradientAt` gradient of the Toda lattice
Hamiltonian `todaHamiltonian ℓ ε` at every state `x`. -/
theorem hasGradientAt_todaHamiltonian (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    HasGradientAt (todaHamiltonian ℓ ε) (todaGradientVec ℓ ε x) x := by
  let e : Fin (ℓ + 1) ⊕ Fin (ℓ + 1) → EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) :=
    fun idx ↦ EuclideanSpace.single idx (1 : ℝ)
  have hp : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) ↦
        ∑ i : Fin (ℓ + 1), (1 / 2 : ℝ) * y (Sum.inr i) ^ 2)
      (∑ i : Fin (ℓ + 1), x (Sum.inr i) • e (Sum.inr i)) x := by
    refine hasGradientAt_fun_sum Finset.univ fun i _ ↦ ?_
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
        (x (Sum.inr i)) (x (Sum.inr i)) := by
      have hmul := ((hasDerivAt_id' (x (Sum.inr i))).fun_mul
        (hasDerivAt_id' (x (Sum.inr i)))).const_mul (1 / 2 : ℝ)
      simp_rw [← sq] at hmul
      convert hmul using 1
      ring
    exact hasGradientAt_comp_hasDerivAt (h := fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
      hsq (hasGradientAt_proj (Sum.inr i) x)
  have hspring : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) ↦
        ∑ i : Fin ℓ, Real.exp (y (Sum.inl i.castSucc) - y (Sum.inl i.succ)))
      (∑ i : Fin ℓ, Real.exp (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) •
        (e (Sum.inl i.castSucc) - e (Sum.inl i.succ))) x := by
    refine hasGradientAt_fun_sum Finset.univ fun i _ ↦ ?_
    exact hasGradientAt_comp_hasDerivAt (Real.hasDerivAt_exp _)
      (hasGradientAt_fun_sub (hasGradientAt_proj (Sum.inl i.castSucc) x)
        (hasGradientAt_proj (Sum.inl i.succ) x))
  have hlast : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) ↦
        Real.exp (y (Sum.inl (Fin.last ℓ))))
      (Real.exp (x (Sum.inl (Fin.last ℓ))) • e (Sum.inl (Fin.last ℓ))) x :=
    hasGradientAt_comp_hasDerivAt (Real.hasDerivAt_exp _)
      (hasGradientAt_proj (Sum.inl (Fin.last ℓ)) x)
  have hcos : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) ↦
        ε * (1 - Real.cos (y (Sum.inl 0))))
      ((ε * Real.sin (x (Sum.inl 0))) • e (Sum.inl 0)) x := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ ε * (1 - Real.cos t))
        (ε * Real.sin (x (Sum.inl 0))) (x (Sum.inl 0)) := by
      have h1 := ((Real.hasDerivAt_cos (x (Sum.inl 0))).const_sub (1 : ℝ)).const_mul ε
      convert h1 using 1
      ring
    exact hasGradientAt_comp_hasDerivAt (h := fun t : ℝ ↦ ε * (1 - Real.cos t))
      hderiv (hasGradientAt_proj (Sum.inl 0) x)
  have htot := hasGradientAt_fun_add
    (hasGradientAt_fun_sub
      (hasGradientAt_fun_sub
        (hasGradientAt_fun_add (hasGradientAt_fun_add hp hspring) hlast)
        (hasGradientAt_proj (Sum.inl 0) x))
      (hasGradientAt_const x ((ℓ : ℝ) + 1)))
    hcos
  change HasGradientAt (todaHamiltonian ℓ ε) _ x at htot
  convert htot using 1
  ext idx
  simp only [PiLp.add_apply, PiLp.sub_apply, sub_zero]
  rw [euclideanSpace_sum_apply (ι' := Fin (ℓ + 1)), euclideanSpace_sum_apply (ι' := Fin ℓ)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.single,
    PiLp.single_apply]
  cases idx with
  | inl j =>
    have hp0 : (∑ i : Fin (ℓ + 1), x (Sum.inr i) *
        if Sum.inl j = Sum.inr i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hp0, zero_add]
    simp only [Sum.inl.injEq]
    exact (todaGradientVec_inl_sum_eq ℓ ε x j).symm
  | inr j =>
    have hpj : (∑ i : Fin (ℓ + 1), x (Sum.inr i) *
        if (Sum.inr j : Fin (ℓ + 1) ⊕ _) = Sum.inr i then (1 : ℝ) else 0) = x (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hsp0 : (∑ i : Fin ℓ, Real.exp (x (Sum.inl i.castSucc) - x (Sum.inl i.succ)) *
        ((if Sum.inr j = Sum.inl i.castSucc then (1 : ℝ) else 0) -
          (if Sum.inr j = Sum.inl i.succ then 1 else 0))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hpj, hsp0]
    simp only [Sum.inr_ne_inl, ↓reduceIte, mul_zero, add_zero, sub_zero, todaGradientVec_inr]

/-- Exact gradient formula $\nabla_{\mathbf{x}} H_{\mathrm{Toda}}(\mathbf{x}) =
\mathrm{todaGradientVec}\;\ell\;\epsilon\;\mathbf{x}$ (`5-NumericalResults.tex`, line 44). -/
theorem gradient_todaHamiltonian (ℓ : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    ∇ (todaHamiltonian ℓ ε) x = todaGradientVec ℓ ε x :=
  (hasGradientAt_todaHamiltonian ℓ ε x).gradient

private theorem todaGradientVec_eq_zero_reduction {ℓ : ℕ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))}
    (hgrad : todaGradientVec ℓ ε x = 0) :
    (∀ i : Fin (ℓ + 1), x (Sum.inr i) = 0) ∧
      (∀ i : Fin ℓ, x (Sum.inl i.castSucc) - x (Sum.inl i.succ) = x (Sum.inl (Fin.last ℓ))) ∧
      x (Sum.inl 0) = ((ℓ : ℝ) + 1) * x (Sum.inl (Fin.last ℓ)) ∧
      Real.exp (x (Sum.inl (Fin.last ℓ))) - 1 + ε * Real.sin (x (Sum.inl 0)) = 0 := by
  have hp : ∀ i : Fin (ℓ + 1), x (Sum.inr i) = 0 :=
    fun i ↦ by rw [← todaGradientVec_inr ℓ ε, hgrad]; rfl
  have hspring_step : ∀ (k : ℕ) (hk : k < ℓ + 1),
      todaOutgoingSpring ℓ x ⟨k, hk⟩ = todaOutgoingSpring ℓ x 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hcomp : todaGradientVec ℓ ε x (Sum.inl ⟨m + 1, hm⟩) = 0 := by rw [hgrad]; rfl
      change todaOutgoingSpring ℓ x ⟨m + 1, hm⟩ -
        todaOutgoingSpring ℓ x ⟨m, by omega⟩ = 0 at hcomp
      exact (sub_eq_zero.mp hcomp).trans (ih (by omega))
  let c : ℝ := x (Sum.inl (Fin.last ℓ))
  have hlast_spring : todaOutgoingSpring ℓ x (Fin.last ℓ) = Real.exp c := by
    unfold todaOutgoingSpring
    split_ifs with hlt
    · exact (Nat.lt_irrefl ℓ hlt).elim
    · rfl
  have hexp_zero : todaOutgoingSpring ℓ x 0 = Real.exp c := by
    rw [← hspring_step ℓ (Nat.lt_succ_self ℓ)]
    exact hlast_spring
  have hdiff_eq_c : ∀ i : Fin ℓ, x (Sum.inl i.castSucc) - x (Sum.inl i.succ) = c := fun i ↦ by
    have hi := (hspring_step i.val (Nat.lt_succ_of_lt i.isLt)).trans hexp_zero
    dsimp [todaOutgoingSpring] at hi
    simp only [i.isLt, ↓reduceDIte] at hi
    exact Real.exp_injective hi
  have hq₀_eq : x (Sum.inl 0) = ((ℓ : ℝ) + 1) * c := by
    have htel := sum_sub_add_last_eq_zero_apply ℓ (fun i ↦ x (Sum.inl i))
    have hsum : (∑ i : Fin ℓ, (x (Sum.inl i.castSucc) - x (Sum.inl i.succ))) = (ℓ : ℝ) * c := by
      simp [hdiff_eq_c]
    dsimp [c] at hsum ⊢; linarith
  have h0_eq : Real.exp c - 1 + ε * Real.sin (x (Sum.inl 0)) = 0 := by
    have hcomp0 : todaGradientVec ℓ ε x (Sum.inl 0) = 0 := by rw [hgrad]; rfl
    change todaOutgoingSpring ℓ x 0 - (1 - ε * Real.sin (x (Sum.inl 0))) = 0 at hcomp0
    rw [hexp_zero] at hcomp0; linarith
  exact ⟨hp, hdiff_eq_c, hq₀_eq, h0_eq⟩

private theorem eq_zero_of_exp_sub_one_add_mul_sin_eq_zero_of_abs_le_pi
    {N ε c : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hNc : |N * c| ≤ Real.pi)
    (heq : Real.exp c - 1 + ε * Real.sin (N * c) = 0) : c = 0 := by
  rcases lt_trichotomy c 0 with hlt | h0 | hgt
  · have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_neg_of_pos_of_neg hN hlt).le (abs_le.mp hNc).1
    have hexp : Real.exp c < 1 := Real.exp_lt_one_iff.mpr hlt
    have hprod := mul_nonpos_of_nonneg_of_nonpos hε hsin
    linarith
  · exact h0
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos hN hgt).le (abs_le.mp hNc).2
    have hexp : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hgt
    have hprod := mul_nonneg hε hsin
    linarith

private theorem eq_zero_of_todaGradientVec_reduction {ℓ : ℕ}
    {x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))}
    (hp : ∀ i : Fin (ℓ + 1), x (Sum.inr i) = 0)
    (hdiff : ∀ i : Fin ℓ, x (Sum.inl i.castSucc) - x (Sum.inl i.succ) = x (Sum.inl (Fin.last ℓ)))
    (hc : x (Sum.inl (Fin.last ℓ)) = 0) :
    x = 0 := by
  have hq := eq_zero_of_sub_succ_eq_zero_of_last_eq_zero (q := fun i ↦ x (Sum.inl i))
    (fun i ↦ (hdiff i).trans hc) hc
  ext idx
  cases idx with
  | inl i => simp [hq i]
  | inr i => simp [hp i]

/-- Critical point uniqueness for the Toda lattice (`5-NumericalResults.tex`, line 44): for
$\epsilon \ge 0$ and $|q_0| \le \pi$, `todaGradientVec ℓ ε x = 0` holds if and only if
$\mathbf{x} = \mathbf{0}$. -/
theorem todaGradientVec_eq_zero_iff (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))}
    (hq₀ : |x (Sum.inl 0)| ≤ Real.pi) :
    todaGradientVec ℓ ε x = 0 ↔ x = 0 := by
  constructor
  · intro hgrad
    obtain ⟨hp, hdiff, hq₀_eq, h0_eq⟩ := todaGradientVec_eq_zero_reduction hgrad
    rw [hq₀_eq] at hq₀ h0_eq
    exact eq_zero_of_todaGradientVec_reduction hp hdiff
      (eq_zero_of_exp_sub_one_add_mul_sin_eq_zero_of_abs_le_pi (by positivity) hε hq₀ h0_eq)
  · rintro rfl
    exact todaGradientVec_zero ℓ ε

/-- Local critical-point uniqueness for the Toda lattice Hamiltonian on the strip $|q_0| \le \pi$:
for $\epsilon \ge 0$ and $|q_0| \le \pi$, $\nabla H_{\mathrm{Toda}}(\mathbf{x}) = \mathbf{0}$ if
and only if $\mathbf{x} = \mathbf{0}$. -/
theorem gradient_todaHamiltonian_eq_zero_iff_of_abs_le_pi (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))}
    (hq₀ : |x (Sum.inl 0)| ≤ Real.pi) :
    ∇ (todaHamiltonian ℓ ε) x = 0 ↔ x = 0 := by
  rw [gradient_todaHamiltonian]
  exact todaGradientVec_eq_zero_iff ℓ hε hq₀

/-- Global critical-point uniqueness for the Toda lattice when
$0 \le \epsilon \le 1 - e^{-\pi / (\ell + 1)}$: `todaGradientVec ℓ ε x = 0` holds if and only
if $\mathbf{x} = \mathbf{0}$ without any restriction on $|q_0|$. -/
theorem todaGradientVec_eq_zero_iff_of_le (ℓ : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - Real.exp (-Real.pi / ((ℓ : ℝ) + 1)))
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    todaGradientVec ℓ ε x = 0 ↔ x = 0 := by
  constructor
  · intro hgrad
    obtain ⟨hp, hdiff, hq₀_eq, h0_eq⟩ := todaGradientVec_eq_zero_reduction hgrad
    set c : ℝ := x (Sum.inl (Fin.last ℓ))
    set N : ℝ := (ℓ : ℝ) + 1
    have hN : 0 < N := by positivity
    rw [hq₀_eq] at h0_eq
    have hc_zero : c = 0 := by
      by_cases habs : |N * c| ≤ Real.pi
      · exact eq_zero_of_exp_sub_one_add_mul_sin_eq_zero_of_abs_le_pi hN hε0 habs h0_eq
      · have hgt_pi : Real.pi < |N * c| := lt_of_not_ge habs
        rcases le_or_gt 0 c with hc0 | hc0
        · have hc_gt : Real.pi / N < c := by
            rw [abs_of_nonneg (mul_nonneg hN.le hc0)] at hgt_pi
            exact (div_lt_iff₀' hN).mpr hgt_pi
          have hexp_gt : Real.exp (Real.pi / N) < Real.exp c := Real.exp_lt_exp.mpr hc_gt
          have ha_gt : 1 < Real.exp (Real.pi / N) :=
            Real.one_lt_exp_iff.mpr (div_pos Real.pi_pos hN)
          have ha_pos : 0 < Real.exp (Real.pi / N) := by positivity
          have hsymm : 1 - Real.exp (-Real.pi / N) < Real.exp (Real.pi / N) - 1 := by
            rw [neg_div, Real.exp_neg, ← sub_pos]
            have hsq : (Real.exp (Real.pi / N) - 1) - (1 - (Real.exp (Real.pi / N))⁻¹) =
                (Real.exp (Real.pi / N) - 1) ^ 2 / Real.exp (Real.pi / N) := by
              field_simp [ha_pos.ne']
            rw [hsq]
            exact div_pos (sq_pos_of_pos (sub_pos.mpr ha_gt)) ha_pos
          have hsin_ge : -ε ≤ ε * Real.sin (N * c) := by
            have h1 := Real.neg_one_le_sin (N * c); nlinarith
          linarith
        · have hc_lt : c < -Real.pi / N := by
            rw [abs_of_neg (mul_neg_of_pos_of_neg hN hc0)] at hgt_pi
            rw [lt_div_iff₀' hN]; linarith
          have hexp_lt : Real.exp c < Real.exp (-Real.pi / N) := Real.exp_lt_exp.mpr hc_lt
          have hsin_le := mul_le_of_le_one_right hε0 (Real.sin_le_one (N * c))
          linarith
    exact eq_zero_of_todaGradientVec_reduction hp hdiff hc_zero
  · rintro rfl
    exact todaGradientVec_zero ℓ ε

/-- Global critical-point uniqueness for the Toda lattice Hamiltonian when
$0 \le \epsilon \le 1 - e^{-\pi / (\ell + 1)}$:
$\nabla H_{\mathrm{Toda}}(\mathbf{x}) = \mathbf{0} \iff \mathbf{x} = \mathbf{0}$. -/
theorem gradient_todaHamiltonian_eq_zero_iff_of_le (ℓ : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - Real.exp (-Real.pi / ((ℓ : ℝ) + 1)))
    (x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1))) :
    ∇ (todaHamiltonian ℓ ε) x = 0 ↔ x = 0 := by
  rw [gradient_todaHamiltonian]
  exact todaGradientVec_eq_zero_iff_of_le ℓ hε0 hε1 x

/-- Counterexample for $\epsilon \ge 1$ (including $\epsilon = 1$) to the unrestricted uniqueness
claim in `5-NumericalResults.tex` (line 44): for every $\ell \in \mathbb{N}$ and $\epsilon \ge 1$,
there exists a nonzero state $\mathbf{x} \neq \mathbf{0}$ with `todaGradientVec ℓ ε x = 0`. -/
theorem exists_ne_zero_todaGradientVec_eq_zero (ℓ : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    ∃ x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)),
      x ≠ 0 ∧ todaGradientVec ℓ ε x = 0 := by
  let N : ℝ := (ℓ : ℝ) + 1
  have hN : 0 < N := by positivity
  let c₁ : ℝ := -(3 * Real.pi) / (2 * N)
  let c₂ : ℝ := -Real.pi / (2 * N)
  have hc₁₂ : c₁ ≤ c₂ := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
  have hc₂_neg : c₂ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by positivity)
  let φ : ℝ → ℝ := fun c ↦ Real.exp c - 1 + ε * Real.sin (N * c)
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.sub continuous_const).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hsin₁ : Real.sin (N * c₁) = 1 := by
    have harg : N * c₁ = -(Real.pi / 2 + Real.pi) := by
      dsimp [c₁]; field_simp [hN.ne']; ring
    rw [harg, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hsin₂ : Real.sin (N * c₂) = -1 := by
    have harg : N * c₂ = -(Real.pi / 2) := by dsimp [c₂]; field_simp [hN.ne']
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have hφ₁_pos : 0 < φ c₁ := by dsimp [φ]; rw [hsin₁, mul_one]; linarith [Real.exp_pos c₁]
  have hφ₂_neg : φ c₂ < 0 := by
    dsimp [φ]; rw [hsin₂]; linarith [Real.exp_lt_one_iff.mpr hc₂_neg]
  rcases intermediate_value_Icc' hc₁₂ hφ_cont.continuousOn ⟨hφ₂_neg.le, hφ₁_pos.le⟩ with
    ⟨c, ⟨_, hc_hi⟩, hc_eq⟩
  have hc_neg : c < 0 := lt_of_le_of_lt hc_hi hc₂_neg
  let x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) :=
    WithLp.toLp 2 fun idx ↦
      match idx with
      | Sum.inl i => ((ℓ + 1 - i.val : ℕ) : ℝ) * c
      | Sum.inr _ => 0
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hval : x (Sum.inl (Fin.last ℓ)) = 0 := by rw [hx0]; rfl
    have hxlast : x (Sum.inl (Fin.last ℓ)) = c := by
      change ((ℓ + 1 - ℓ : ℕ) : ℝ) * c = c; simp
    exact hc_neg.ne (hxlast ▸ hval)
  have hspring_c : ∀ i : Fin (ℓ + 1), todaOutgoingSpring ℓ x i = Real.exp c := fun i ↦ by
    dsimp [todaOutgoingSpring]
    split_ifs with hlt
    · have harg : x (Sum.inl i) - x (Sum.inl ⟨i.val + 1, Nat.succ_lt_succ hlt⟩) = c := by
        change ((ℓ + 1 - i.val : ℕ) : ℝ) * c - ((ℓ + 1 - (i.val + 1) : ℕ) : ℝ) * c = c
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [harg]
    · have harg : x (Sum.inl i) = c := by
        change ((ℓ + 1 - i.val : ℕ) : ℝ) * c = c
        rw [show i.val = ℓ by omega]; simp
      rw [harg]
  refine ⟨x, hx_ne, ?_⟩
  ext idx
  cases idx with
  | inl i =>
    change todaOutgoingSpring ℓ x i -
      (if h0 : 0 < i.val then todaOutgoingSpring ℓ x ⟨i.val - 1, by omega⟩
      else 1 - ε * Real.sin (x (Sum.inl 0))) = 0
    split_ifs with h0
    · rw [hspring_c i, hspring_c ⟨i.val - 1, by omega⟩, sub_self]
    · have hx0 : x (Sum.inl 0) = N * c := by
        change ((ℓ + 1 - 0 : ℕ) : ℝ) * c = N * c; simp [N]
      rw [hspring_c i, hx0]; dsimp [φ] at hc_eq; linarith
  | inr i => rfl

/-- Counterexample for $\epsilon \ge 1$ (including $\epsilon = 1$) to the unrestricted uniqueness
claim in `5-NumericalResults.tex` (line 44): for every $\ell \in \mathbb{N}$ and $\epsilon \ge 1$,
there exists $\mathbf{x} \neq \mathbf{0}$ with $\nabla H_{\mathrm{Toda}}(\mathbf{x}) = \mathbf{0}$.
-/
theorem exists_ne_zero_gradient_todaHamiltonian_eq_zero (ℓ : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    ∃ x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)),
      x ≠ 0 ∧ ∇ (todaHamiltonian ℓ ε) x = 0 := by
  obtain ⟨x, hx_ne, hx_grad⟩ := exists_ne_zero_todaGradientVec_eq_zero ℓ hε
  exact ⟨x, hx_ne, by rwa [gradient_todaHamiltonian]⟩

/-- Refutation of the unrestricted global uniqueness claim for $\nabla H_{\mathrm{Toda}}$ across
all $\epsilon > 0$ (`5-NumericalResults.tex`, line 44). -/
theorem not_forall_unique_gradient_todaHamiltonian_eq_zero :
    ¬ (∀ (ℓ : ℕ) (ε : ℝ), 0 < ε →
        ∀ x : EuclideanSpace ℝ (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)),
          ∇ (todaHamiltonian ℓ ε) x = 0 → x = 0) := by
  intro hall
  obtain ⟨x, hx_ne, hx_grad⟩ :=
    exists_ne_zero_gradient_todaHamiltonian_eq_zero 0 (ε := 1) le_rfl
  exact hx_ne (hall 0 1 zero_lt_one x hx_grad)

/-- The bundled $(\ell + 1)$-particle nonlinear Toda lattice port-Hamiltonian system from Section
V-A (`5-NumericalResults.tex`, lines 13--46). -/
@[expose]
def todaPHS (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {γ : Fin (ℓ + 1) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    PortHamiltonianSystem (Fin (ℓ + 1) ⊕ Fin (ℓ + 1)) (Fin 1) where
  H := todaHamiltonian ℓ ε
  J _ := todaJ (ℓ + 1)
  R _ := todaR γ
  G _ := todaG (ℓ + 1)
  hamiltonian_nonneg := todaHamiltonian_nonneg ℓ hε
  skewSymmetric_J _ := transpose_todaJ (ℓ + 1)
  posSemidef_R _ := posSemidef_todaR hγ

/-- For $\epsilon \ge 1$, the Toda lattice PHS admits a nonzero equilibrium point
$\mathbf{x} \neq \mathbf{0}$, showing that uniqueness of equilibria in `5-NumericalResults.tex`
(line 44) requires either $|q_0| \le \pi$ or $\epsilon \le 1 - e^{-\pi/(\ell+1)}$. -/
theorem exists_ne_zero_equilibrium_todaPHS (ℓ : ℕ) {ε : ℝ} (hε : 1 ≤ ε)
    {γ : Fin (ℓ + 1) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    ∃ x ≠ 0, (todaPHS ℓ (zero_le_one.trans hε) hγ).IsEquilibrium x := by
  obtain ⟨x, hx_ne, hx_grad⟩ := exists_ne_zero_gradient_todaHamiltonian_eq_zero ℓ hε
  exact ⟨x, hx_ne,
    (todaPHS ℓ (zero_le_one.trans hε) hγ).isEquilibrium_of_gradient_eq_zero hx_grad⟩

/-- The origin $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$ is a Lyapunov-stable equilibrium of the
$(\ell + 1)$-particle Toda lattice port-Hamiltonian system. -/
theorem isLyapunovStable_todaPHS_zero (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : Fin (ℓ + 1) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    (todaPHS ℓ hε hγ).IsLyapunovStable 0 :=
  (todaPHS ℓ hε hγ).isLyapunovStable_of_isStrictLocalMin
    ((contDiff_todaHamiltonian ℓ ε).differentiable one_ne_zero)
    (isStrictLocalMin_todaHamiltonian ℓ hε)

/-- Specialization of the Toda lattice PHS to the paper's 5-particle numerical experiment
($\ell = 5$, $\gamma_1 = \dots = \gamma_5 = 1/2$, `5-NumericalResults.tex`, lines 67--70). -/
@[expose]
def paperTodaPHS {ε : ℝ} (hε : 0 ≤ ε) :
    PortHamiltonianSystem (Fin 5 ⊕ Fin 5) (Fin 1) :=
  todaPHS 4 hε (γ := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)

/-- The 5-particle Toda lattice PHS from the paper's experiment in Section V-A is Lyapunov-stable
at $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$. -/
theorem isLyapunovStable_paperTodaPHS_zero {ε : ℝ} (hε : 0 ≤ ε) :
    (paperTodaPHS hε).IsLyapunovStable 0 :=
  isLyapunovStable_todaPHS_zero 4 hε (fun _ ↦ by norm_num)

end TodaLattice

/-! ### 2. Section V-B: The Autonomous Double Pendulum PHS -/

section DoublePendulum

/-- Physical parameters of the double pendulum system from Section V-B
(`5-NumericalResults.tex`, lines 124--161): link masses $m_1, m_2 > 0$, link lengths
$l_1, l_2 > 0$, gravitational acceleration $g > 0$, and joint damping coefficients
$\gamma_1, \gamma_2 \ge 0$. -/
@[ext]
structure DoublePendulum where
  /-- Mass $m_1$ of the first link. -/
  m₁ : ℝ
  /-- Mass $m_2$ of the second link. -/
  m₂ : ℝ
  /-- Length $l_1$ of the first link. -/
  l₁ : ℝ
  /-- Length $l_2$ of the second link. -/
  l₂ : ℝ
  /-- Gravitational acceleration $g$. -/
  g : ℝ
  /-- Damping coefficient $\gamma_1$ at the first joint. -/
  γ₁ : ℝ
  /-- Damping coefficient $\gamma_2$ at the second joint. -/
  γ₂ : ℝ
  /-- Positivity $m_1 > 0$. -/
  m₁_pos : 0 < m₁
  /-- Positivity $m_2 > 0$. -/
  m₂_pos : 0 < m₂
  /-- Positivity $l_1 > 0$. -/
  l₁_pos : 0 < l₁
  /-- Positivity $l_2 > 0$. -/
  l₂_pos : 0 < l₂
  /-- Positivity $g > 0$. -/
  g_pos : 0 < g
  /-- Nonnegativity $\gamma_1 \ge 0$. -/
  γ₁_nonneg : 0 ≤ γ₁
  /-- Nonnegativity $\gamma_2 \ge 0$. -/
  γ₂_nonneg : 0 ≤ γ₂

/-- Exact physical parameters of the double pendulum numerical experiment from Section V-B
(`5-NumericalResults.tex`, lines 180--181): $m_1 = m_2 = 2\;\mathrm{kg}$,
$l_1 = l_2 = 0.5\;\mathrm{m}$, $g = 9.81\;\mathrm{m/s^2}$, and $\gamma_1 = \gamma_2 = 0.5$. -/
@[expose]
def paperDoublePendulum : DoublePendulum :=
  ⟨2, 2, 1 / 2, 1 / 2, 981 / 100, 1 / 2, 1 / 2, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Configuration-dependent $2 \times 2$ mass matrix $M(\mathbf{q})$ of the double pendulum
(`5-NumericalResults.tex`, lines 151--155):
$$
M(\theta_1, \theta_2) = \begin{bmatrix}
  (m_1 + m_2) l_1^2 & m_2 l_1 l_2 \cos(\theta_1 - \theta_2) \\
  m_2 l_1 l_2 \cos(\theta_1 - \theta_2) & m_2 l_2^2
\end{bmatrix}.
$$ -/
@[expose]
def doublePendulumMassMatrix (P : DoublePendulum) (θ₁ θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(P.m₁ + P.m₂) * P.l₁ ^ 2, P.m₂ * P.l₁ * P.l₂ * Real.cos (θ₁ - θ₂);
     P.m₂ * P.l₁ * P.l₂ * Real.cos (θ₁ - θ₂), P.m₂ * P.l₂ ^ 2]

/-- The double pendulum mass matrix $M(\theta_1, \theta_2)$ is symmetric. -/
@[simp]
theorem transpose_doublePendulumMassMatrix (P : DoublePendulum) (θ₁ θ₂ : ℝ) :
    (doublePendulumMassMatrix P θ₁ θ₂)ᵀ = doublePendulumMassMatrix P θ₁ θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · change doublePendulumMassMatrix P θ₁ θ₂ 1 0 = doublePendulumMassMatrix P θ₁ θ₂ 0 1
    rfl
  · change doublePendulumMassMatrix P θ₁ θ₂ 0 1 = doublePendulumMassMatrix P θ₁ θ₂ 1 0
    rfl
  · rfl

/-- Closed-form determinant of the double pendulum mass matrix:
$\det M(\theta_1, \theta_2) = m_2 l_1^2 l_2^2 (m_1 + m_2 \sin^2(\theta_1 - \theta_2))$. -/
theorem det_doublePendulumMassMatrix (P : DoublePendulum) (θ₁ θ₂ : ℝ) :
    (doublePendulumMassMatrix P θ₁ θ₂).det =
      P.m₂ * P.l₁ ^ 2 * P.l₂ ^ 2 * (P.m₁ + P.m₂ * Real.sin (θ₁ - θ₂) ^ 2) := by
  have htrig := Real.cos_sq_add_sin_sq (θ₁ - θ₂)
  rw [Matrix.det_fin_two]
  dsimp [doublePendulumMassMatrix]
  linear_combination -(P.m₂ ^ 2 * P.l₁ ^ 2 * P.l₂ ^ 2) * htrig

/-- Uniform positive lower bound on the determinant of the double pendulum mass matrix:
$m_1 m_2 l_1^2 l_2^2 \le \det M(\theta_1, \theta_2)$. -/
theorem le_det_doublePendulumMassMatrix (P : DoublePendulum) (θ₁ θ₂ : ℝ) :
    P.m₁ * P.m₂ * P.l₁ ^ 2 * P.l₂ ^ 2 ≤ (doublePendulumMassMatrix P θ₁ θ₂).det := by
  rw [det_doublePendulumMassMatrix]
  have h1 : 0 ≤ P.m₂ * P.l₁ ^ 2 * P.l₂ ^ 2 :=
    mul_nonneg (mul_nonneg P.m₂_pos.le (sq_nonneg P.l₁)) (sq_nonneg P.l₂)
  have h2 : 0 ≤ P.m₂ * Real.sin (θ₁ - θ₂) ^ 2 :=
    mul_nonneg P.m₂_pos.le (sq_nonneg _)
  nlinarith

/-- The determinant of the double pendulum mass matrix is strictly positive for all angles
$(\theta_1, \theta_2)$ and satisfies $\det M(\theta_1, \theta_2) \ge m_1 m_2 l_1^2 l_2^2 > 0$. -/
theorem det_doublePendulumMassMatrix_pos (P : DoublePendulum) (θ₁ θ₂ : ℝ) :
    0 < (doublePendulumMassMatrix P θ₁ θ₂).det := by
  have hpos : 0 < P.m₁ * P.m₂ * P.l₁ ^ 2 * P.l₂ ^ 2 :=
    mul_pos (mul_pos (mul_pos P.m₁_pos P.m₂_pos) (sq_pos_of_pos P.l₁_pos))
      (sq_pos_of_pos P.l₂_pos)
  exact lt_of_lt_of_le hpos (le_det_doublePendulumMassMatrix P θ₁ θ₂)

/-- Kinetic energy $\frac{1}{2} \mathbf{p}^\top M^{-1}(\mathbf{q}) \mathbf{p}$ of the double
pendulum (`5-NumericalResults.tex`, lines 145--155). -/
@[expose]
def doublePendulumKineticEnergy (P : DoublePendulum) (θ₁ θ₂ p₁ p₂ : ℝ) : ℝ :=
  (P.m₂ * P.l₂ ^ 2 * p₁ ^ 2 -
    2 * P.m₂ * P.l₁ * P.l₂ * Real.cos (θ₁ - θ₂) * p₁ * p₂ +
    (P.m₁ + P.m₂) * P.l₁ ^ 2 * p₂ ^ 2) /
    (2 * (doublePendulumMassMatrix P θ₁ θ₂).det)

/-- The closed-form kinetic energy `doublePendulumKineticEnergy` equals the inverse mass matrix
quadratic form $\frac{1}{2} \mathbf{p}^\top M^{-1}(\mathbf{q}) \mathbf{p}$. -/
theorem doublePendulumKineticEnergy_eq_half_dotProduct_inv (P : DoublePendulum)
    (θ₁ θ₂ p₁ p₂ : ℝ) :
    doublePendulumKineticEnergy P θ₁ θ₂ p₁ p₂ =
      (1 / 2 : ℝ) * (![p₁, p₂] ⬝ᵥ ((doublePendulumMassMatrix P θ₁ θ₂)⁻¹ *ᵥ ![p₁, p₂])) := by
  have hdet_ne : (doublePendulumMassMatrix P θ₁ θ₂).det ≠ 0 :=
    (det_doublePendulumMassMatrix_pos P θ₁ θ₂).ne'
  rw [doublePendulumKineticEnergy, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  dsimp [doublePendulumMassMatrix, dotProduct, mulVec]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, cons_val_zero, cons_val_one, Fin.sum_univ_two]
  field_simp [hdet_ne]
  ring

private theorem doublePendulumKineticEnergy_num_eq_sum_sq (P : DoublePendulum)
    (θ₁ θ₂ p₁ p₂ : ℝ) :
    P.m₂ * P.l₂ ^ 2 * p₁ ^ 2 -
      2 * P.m₂ * P.l₁ * P.l₂ * Real.cos (θ₁ - θ₂) * p₁ * p₂ +
      (P.m₁ + P.m₂) * P.l₁ ^ 2 * p₂ ^ 2 =
      P.m₂ * (P.l₂ * p₁ - P.l₁ * Real.cos (θ₁ - θ₂) * p₂) ^ 2 +
        (P.m₁ + P.m₂ * Real.sin (θ₁ - θ₂) ^ 2) * (P.l₁ * p₂) ^ 2 := by
  have htrig := Real.cos_sq_add_sin_sq (θ₁ - θ₂)
  linear_combination -(P.m₂ * P.l₁ ^ 2 * p₂ ^ 2) * htrig

/-- The double pendulum kinetic energy is nonnegative for all states
$(\theta_1, \theta_2, p_1, p_2)$. -/
theorem doublePendulumKineticEnergy_nonneg (P : DoublePendulum) (θ₁ θ₂ p₁ p₂ : ℝ) :
    0 ≤ doublePendulumKineticEnergy P θ₁ θ₂ p₁ p₂ := by
  rw [doublePendulumKineticEnergy, doublePendulumKineticEnergy_num_eq_sum_sq]
  have hdet : 0 < 2 * (doublePendulumMassMatrix P θ₁ θ₂).det :=
    mul_pos two_pos (det_doublePendulumMassMatrix_pos P θ₁ θ₂)
  have hm₁ : 0 < P.m₁ := P.m₁_pos
  have hm₂ : 0 < P.m₂ := P.m₂_pos
  positivity

/-- The double pendulum kinetic energy vanishes if and only if $p_1 = 0$ and $p_2 = 0$. -/
theorem doublePendulumKineticEnergy_eq_zero_iff (P : DoublePendulum) (θ₁ θ₂ p₁ p₂ : ℝ) :
    doublePendulumKineticEnergy P θ₁ θ₂ p₁ p₂ = 0 ↔ p₁ = 0 ∧ p₂ = 0 := by
  have hdet : 0 < 2 * (doublePendulumMassMatrix P θ₁ θ₂).det :=
    mul_pos two_pos (det_doublePendulumMassMatrix_pos P θ₁ θ₂)
  rw [doublePendulumKineticEnergy, div_eq_zero_iff, or_iff_left hdet.ne',
    doublePendulumKineticEnergy_num_eq_sum_sq]
  have hm₁ : 0 < P.m₁ := P.m₁_pos
  have hm₂ : 0 < P.m₂ := P.m₂_pos
  have hl₁ : 0 < P.l₁ := P.l₁_pos
  have hl₂ : 0 < P.l₂ := P.l₂_pos
  have hcoef2 : 0 < P.m₁ + P.m₂ * Real.sin (θ₁ - θ₂) ^ 2 := by positivity
  constructor
  · intro h
    have h1_nonneg : 0 ≤ P.m₂ * (P.l₂ * p₁ - P.l₁ * Real.cos (θ₁ - θ₂) * p₂) ^ 2 := by positivity
    have h2_nonneg : 0 ≤ (P.m₁ + P.m₂ * Real.sin (θ₁ - θ₂) ^ 2) * (P.l₁ * p₂) ^ 2 := by positivity
    have h2_zero : (P.m₁ + P.m₂ * Real.sin (θ₁ - θ₂) ^ 2) * (P.l₁ * p₂) ^ 2 = 0 := by linarith
    have h1_zero : P.m₂ * (P.l₂ * p₁ - P.l₁ * Real.cos (θ₁ - θ₂) * p₂) ^ 2 = 0 := by linarith
    have hp₂ : p₂ = 0 := by
      have hsq : (P.l₁ * p₂) ^ 2 = 0 := (mul_eq_zero.mp h2_zero).resolve_left hcoef2.ne'
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left hl₁.ne'
    have hp₁ : p₁ = 0 := by
      rw [hp₂, mul_zero, sub_zero] at h1_zero
      have hsq : (P.l₂ * p₁) ^ 2 = 0 := (mul_eq_zero.mp h1_zero).resolve_left hm₂.ne'
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left hl₂.ne'
    exact ⟨hp₁, hp₂⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Gravitational potential energy $V(\theta_1, \theta_2) = -(m_1 + m_2) g l_1 \cos\theta_1 -
m_2 g l_2 \cos\theta_2$ of the double pendulum (`5-NumericalResults.tex`, lines 157--160). -/
@[expose]
def doublePendulumPotential (P : DoublePendulum) (θ₁ θ₂ : ℝ) : ℝ :=
  -(P.m₁ + P.m₂) * P.g * P.l₁ * Real.cos θ₁ - P.m₂ * P.g * P.l₂ * Real.cos θ₂

/-- Literal unshifted total Hamiltonian $H_{\mathrm{raw}}(\mathbf{x}) = \frac{1}{2} \mathbf{p}^\top
M^{-1}(\mathbf{q}) \mathbf{p} + V(\mathbf{q})$ (`5-NumericalResults.tex`, lines 144--161). -/
@[expose]
def doublePendulumUnshiftedHamiltonian (P : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) : ℝ :=
  doublePendulumKineticEnergy P (x (Sum.inl 0)) (x (Sum.inl 1))
    (x (Sum.inr 0)) (x (Sum.inr 1)) +
    doublePendulumPotential P (x (Sum.inl 0)) (x (Sum.inl 1))

/-- Total Hamiltonian $H(\mathbf{x})$ of the double pendulum, shifted by $-V(0, 0)$ so
$H(\mathbf{x}) \ge 0$ per Equation (1) (`2-ProblemStatement.tex`, line 17) while leaving
$\nabla_{\mathbf{x}} H$ unchanged (`5-NumericalResults.tex`, lines 144--161). -/
@[expose]
def doublePendulumHamiltonian (P : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) : ℝ :=
  doublePendulumKineticEnergy P (x (Sum.inl 0)) (x (Sum.inl 1))
    (x (Sum.inr 0)) (x (Sum.inr 1)) +
    (doublePendulumPotential P (x (Sum.inl 0)) (x (Sum.inl 1)) - doublePendulumPotential P 0 0)

theorem doublePendulumHamiltonian_eq_unshifted_sub (P : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    doublePendulumHamiltonian P x =
      doublePendulumUnshiftedHamiltonian P x - doublePendulumPotential P 0 0 := by
  simp only [doublePendulumHamiltonian, doublePendulumUnshiftedHamiltonian]; ring

private theorem doublePendulumPotential_sub_zero_eq (P : DoublePendulum) (θ₁ θ₂ : ℝ) :
    doublePendulumPotential P θ₁ θ₂ - doublePendulumPotential P 0 0 =
      (P.m₁ + P.m₂) * P.g * P.l₁ * (1 - Real.cos θ₁) +
        P.m₂ * P.g * P.l₂ * (1 - Real.cos θ₂) := by
  unfold doublePendulumPotential; rw [Real.cos_zero]; ring

/-- Lattice of downward stable equilibrium points of the double pendulum
(`5-NumericalResults.tex`, lines 164--174):
$\mathbf{x}_{\mathrm{eq}}(n_z, m_z) = [2n_z\pi, 2m_z\pi, 0, 0]^\top$. -/
@[expose]
def doublePendulumEquilibrium (n_z m_z : ℤ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl 0 => 2 * (n_z : ℝ) * Real.pi
    | Sum.inl 1 => 2 * (m_z : ℝ) * Real.pi
    | Sum.inr _ => 0

@[simp] theorem doublePendulumEquilibrium_inl_zero (n_z m_z : ℤ) :
    doublePendulumEquilibrium n_z m_z (Sum.inl 0) = 2 * (n_z : ℝ) * Real.pi := rfl

@[simp] theorem doublePendulumEquilibrium_inl_one (n_z m_z : ℤ) :
    doublePendulumEquilibrium n_z m_z (Sum.inl 1) = 2 * (m_z : ℝ) * Real.pi := rfl

@[simp] theorem doublePendulumEquilibrium_inr (n_z m_z : ℤ) (i : Fin 2) :
    doublePendulumEquilibrium n_z m_z (Sum.inr i) = 0 := rfl

/-- The double pendulum Hamiltonian takes nonnegative values everywhere on $\mathbb{R}^4$. -/
theorem doublePendulumHamiltonian_nonneg (P : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    0 ≤ doublePendulumHamiltonian P x := by
  rw [doublePendulumHamiltonian, doublePendulumPotential_sub_zero_eq]
  have hkin := doublePendulumKineticEnergy_nonneg P
    (x (Sum.inl 0)) (x (Sum.inl 1)) (x (Sum.inr 0)) (x (Sum.inr 1))
  have hc1 : 0 < (P.m₁ + P.m₂) * P.g * P.l₁ :=
    mul_pos (mul_pos (add_pos P.m₁_pos P.m₂_pos) P.g_pos) P.l₁_pos
  have hc2 : 0 < P.m₂ * P.g * P.l₂ := mul_pos (mul_pos P.m₂_pos P.g_pos) P.l₂_pos
  have hcos1 : 0 ≤ 1 - Real.cos (x (Sum.inl 0)) := sub_nonneg.mpr (Real.cos_le_one _)
  have hcos2 : 0 ≤ 1 - Real.cos (x (Sum.inl 1)) := sub_nonneg.mpr (Real.cos_le_one _)
  nlinarith

/-- The double pendulum Hamiltonian vanishes at every downward equilibrium. -/
@[simp]
theorem doublePendulumHamiltonian_at_equilibrium (P : DoublePendulum) (n_z m_z : ℤ) :
    doublePendulumHamiltonian P (doublePendulumEquilibrium n_z m_z) = 0 := by
  rw [doublePendulumHamiltonian, doublePendulumPotential_sub_zero_eq]
  simp only [doublePendulumEquilibrium_inl_zero, doublePendulumEquilibrium_inl_one,
    doublePendulumEquilibrium_inr]
  have hkin : doublePendulumKineticEnergy P
      (2 * (n_z : ℝ) * Real.pi) (2 * (m_z : ℝ) * Real.pi) 0 0 = 0 :=
    (doublePendulumKineticEnergy_eq_zero_iff P _ _ 0 0).mpr ⟨rfl, rfl⟩
  have hcos1 : Real.cos (2 * (n_z : ℝ) * Real.pi) = 1 := by
    rw [show (2 * (n_z : ℝ) * Real.pi) = (n_z : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi]
  have hcos2 : Real.cos (2 * (m_z : ℝ) * Real.pi) = 1 := by
    rw [show (2 * (m_z : ℝ) * Real.pi) = (m_z : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi]
  rw [hkin, hcos1, hcos2]; ring

/-- Value of `doublePendulumUnshiftedHamiltonian` at every downward equilibrium:
$V(0, 0) = -(m_1 + m_2) g l_1 - m_2 g l_2$. -/
@[simp]
theorem doublePendulumUnshiftedHamiltonian_at_equilibrium (P : DoublePendulum) (n_z m_z : ℤ) :
    doublePendulumUnshiftedHamiltonian P (doublePendulumEquilibrium n_z m_z) =
      doublePendulumPotential P 0 0 := by
  have h := doublePendulumHamiltonian_at_equilibrium P n_z m_z
  rw [doublePendulumHamiltonian_eq_unshifted_sub] at h; linarith

/-- The unshifted Hamiltonian takes strictly negative values at downward equilibria, explaining why
the constant shift $-V(0, 0)$ is needed for $H \ge 0$ in Equation (1). -/
theorem doublePendulumUnshiftedHamiltonian_at_equilibrium_neg (P : DoublePendulum) (n_z m_z : ℤ) :
    doublePendulumUnshiftedHamiltonian P (doublePendulumEquilibrium n_z m_z) < 0 := by
  rw [doublePendulumUnshiftedHamiltonian_at_equilibrium, doublePendulumPotential, Real.cos_zero]
  have hc1 : 0 < (P.m₁ + P.m₂) * P.g * P.l₁ :=
    mul_pos (mul_pos (add_pos P.m₁_pos P.m₂_pos) P.g_pos) P.l₁_pos
  have hc2 : 0 < P.m₂ * P.g * P.l₂ := mul_pos (mul_pos P.m₂_pos P.g_pos) P.l₂_pos
  linarith

private theorem eq_zero_of_abs_le_pi_of_cos_eq_one {u : ℝ} (hu : |u| ≤ Real.pi)
    (hcos : Real.cos u = 1) : u = 0 := by
  have hcos_abs : Real.cos |u| = Real.cos 0 := by rw [Real.cos_abs, hcos, Real.cos_zero]
  exact abs_eq_zero.mp (Real.strictAntiOn_cos.injOn
    ⟨abs_nonneg u, hu⟩ ⟨le_rfl, Real.pi_pos.le⟩ hcos_abs)

/-- Every downward equilibrium is a strict local minimum of `doublePendulumHamiltonian P` (radius
$\varepsilon = \pi > 0$). -/
theorem isStrictLocalMin_doublePendulumHamiltonian (P : DoublePendulum) (n_z m_z : ℤ) :
    IsStrictLocalMin (doublePendulumHamiltonian P) (doublePendulumEquilibrium n_z m_z) := by
  refine ⟨Real.pi, Real.pi_pos, fun x hx ↦ ?_⟩
  rw [doublePendulumHamiltonian_at_equilibrium]
  refine lt_of_le_of_ne (doublePendulumHamiltonian_nonneg P x) fun h0 ↦ hx.2 ?_
  have h0' := h0.symm
  rw [doublePendulumHamiltonian, doublePendulumPotential_sub_zero_eq] at h0'
  have hkin_nonneg := doublePendulumKineticEnergy_nonneg P
    (x (Sum.inl 0)) (x (Sum.inl 1)) (x (Sum.inr 0)) (x (Sum.inr 1))
  have hc1 : 0 < (P.m₁ + P.m₂) * P.g * P.l₁ :=
    mul_pos (mul_pos (add_pos P.m₁_pos P.m₂_pos) P.g_pos) P.l₁_pos
  have hc2 : 0 < P.m₂ * P.g * P.l₂ := mul_pos (mul_pos P.m₂_pos P.g_pos) P.l₂_pos
  have hcos1_nonneg : 0 ≤ 1 - Real.cos (x (Sum.inl 0)) := sub_nonneg.mpr (Real.cos_le_one _)
  have hcos2_nonneg : 0 ≤ 1 - Real.cos (x (Sum.inl 1)) := sub_nonneg.mpr (Real.cos_le_one _)
  have hkin_zero : doublePendulumKineticEnergy P (x (Sum.inl 0)) (x (Sum.inl 1))
      (x (Sum.inr 0)) (x (Sum.inr 1)) = 0 := by nlinarith
  have hcos1_eq : Real.cos (x (Sum.inl 0)) = 1 := by nlinarith
  have hcos2_eq : Real.cos (x (Sum.inl 1)) = 1 := by nlinarith
  obtain ⟨hp₁, hp₂⟩ := (doublePendulumKineticEnergy_eq_zero_iff P _ _ _ _).mp hkin_zero
  have hnorm_le : ‖x - doublePendulumEquilibrium n_z m_z‖ ≤ Real.pi := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
  have hcoord_le : ∀ idx : Fin 2 ⊕ Fin 2,
      |x idx - doublePendulumEquilibrium n_z m_z idx| ≤ Real.pi := fun idx ↦ by
    have h1 := PiLp.norm_apply_le (x - doublePendulumEquilibrium n_z m_z) idx
    simpa [Real.norm_eq_abs] using h1.trans hnorm_le
  have hθ₁ : x (Sum.inl 0) = 2 * (n_z : ℝ) * Real.pi := by
    have hdiff_cos : Real.cos (x (Sum.inl 0) - 2 * (n_z : ℝ) * Real.pi) = 1 := by
      rw [show x (Sum.inl 0) - 2 * (n_z : ℝ) * Real.pi =
        x (Sum.inl 0) - (n_z : ℝ) * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi, hcos1_eq]
    exact sub_eq_zero.mp (eq_zero_of_abs_le_pi_of_cos_eq_one (hcoord_le (Sum.inl 0)) hdiff_cos)
  have hθ₂ : x (Sum.inl 1) = 2 * (m_z : ℝ) * Real.pi := by
    have hdiff_cos : Real.cos (x (Sum.inl 1) - 2 * (m_z : ℝ) * Real.pi) = 1 := by
      rw [show x (Sum.inl 1) - 2 * (m_z : ℝ) * Real.pi =
        x (Sum.inl 1) - (m_z : ℝ) * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi, hcos2_eq]
    exact sub_eq_zero.mp (eq_zero_of_abs_le_pi_of_cos_eq_one (hcoord_le (Sum.inl 1)) hdiff_cos)
  ext idx; rcases idx with i | i <;> fin_cases i
  · exact hθ₁
  · exact hθ₂
  · exact hp₁
  · exact hp₂

/-- Every downward equilibrium $\mathbf{x}_{\mathrm{eq}}(n_z, m_z) = [2n_z\pi, 2m_z\pi, 0, 0]^\top$
is also a strict local minimum of `doublePendulumUnshiftedHamiltonian P`. -/
theorem isStrictLocalMin_doublePendulumUnshiftedHamiltonian (P : DoublePendulum) (n_z m_z : ℤ) :
    IsStrictLocalMin (doublePendulumUnshiftedHamiltonian P)
      (doublePendulumEquilibrium n_z m_z) := by
  obtain ⟨ε, hε, hmin⟩ := isStrictLocalMin_doublePendulumHamiltonian P n_z m_z
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have hlt := hmin x hx; simp only [doublePendulumHamiltonian_eq_unshifted_sub] at hlt; linarith

/-- The literal unshifted double pendulum Hamiltonian is $C^1$ on $\mathbb{R}^4$. -/
theorem contDiff_doublePendulumUnshiftedHamiltonian (P : DoublePendulum) :
    ContDiff ℝ 1 (doublePendulumUnshiftedHamiltonian P) := by
  have hp : ∀ idx, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ x idx) :=
    fun idx ↦ (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff
  have hθ₁ := hp (Sum.inl 0); have hθ₂ := hp (Sum.inl 1)
  have hp₁ := hp (Sum.inr 0); have hp₂ := hp (Sum.inr 1)
  have hcos12 := Real.contDiff_cos.comp (hθ₁.sub hθ₂)
  have hsin12 := Real.contDiff_sin.comp (hθ₁.sub hθ₂)
  have hnum : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
      P.m₂ * P.l₂ ^ 2 * x (Sum.inr 0) ^ 2 -
        2 * P.m₂ * P.l₁ * P.l₂ * Real.cos (x (Sum.inl 0) - x (Sum.inl 1)) *
          x (Sum.inr 0) * x (Sum.inr 1) +
        (P.m₁ + P.m₂) * P.l₁ ^ 2 * x (Sum.inr 1) ^ 2) :=
    ((contDiff_const.mul (hp₁.pow 2)).sub
      (((contDiff_const.mul hcos12).mul hp₁).mul hp₂)).add (contDiff_const.mul (hp₂.pow 2))
  have hdenom : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
      2 * (doublePendulumMassMatrix P (x (Sum.inl 0)) (x (Sum.inl 1))).det) := by
    simp_rw [det_doublePendulumMassMatrix]
    exact contDiff_const.mul (contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul (hsin12.pow 2))))
  have hkin := hnum.div hdenom fun x ↦
    (mul_pos two_pos (det_doublePendulumMassMatrix_pos P (x (Sum.inl 0)) (x (Sum.inl 1)))).ne'
  have hpot : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
      doublePendulumPotential P (x (Sum.inl 0)) (x (Sum.inl 1))) :=
    (contDiff_const.mul (Real.contDiff_cos.comp hθ₁)).sub
      (contDiff_const.mul (Real.contDiff_cos.comp hθ₂))
  exact hkin.add hpot

/-- The potential-shifted double pendulum Hamiltonian is $C^1$ on $\mathbb{R}^4$. -/
theorem contDiff_doublePendulumHamiltonian (P : DoublePendulum) :
    ContDiff ℝ 1 (doublePendulumHamiltonian P) := by
  have hfun : doublePendulumHamiltonian P = fun x ↦
      doublePendulumUnshiftedHamiltonian P x - doublePendulumPotential P 0 0 :=
    funext (doublePendulumHamiltonian_eq_unshifted_sub P)
  rw [hfun]
  exact (contDiff_doublePendulumUnshiftedHamiltonian P).sub contDiff_const

/-- Shifting the double pendulum Hamiltonian by $-V(0, 0)$ preserves $\nabla_{\mathbf{x}} H$
everywhere on $\mathbb{R}^4$. -/
theorem gradient_doublePendulumHamiltonian_eq_unshifted (P : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    ∇ (doublePendulumHamiltonian P) x = ∇ (doublePendulumUnshiftedHamiltonian P) x := by
  have hdiff : DifferentiableAt ℝ (doublePendulumUnshiftedHamiltonian P) x :=
    ((contDiff_doublePendulumUnshiftedHamiltonian P).differentiable one_ne_zero) x
  have hfun : doublePendulumHamiltonian P = fun y ↦
      doublePendulumUnshiftedHamiltonian P y - doublePendulumPotential P 0 0 :=
    funext (doublePendulumHamiltonian_eq_unshifted_sub P)
  have hg : HasGradientAt (doublePendulumHamiltonian P)
      (∇ (doublePendulumUnshiftedHamiltonian P) x) x := by
    rw [hfun]
    exact hdiff.hasGradientAt.sub_const (doublePendulumPotential P 0 0)
  exact hg.gradient

/-- Bundled port-Hamiltonian system for the autonomous double pendulum from Section V-B
(`5-NumericalResults.tex`, lines 128--161), using the shifted `doublePendulumHamiltonian P` so
$H \ge 0$ per Equation (1) while preserving $\nabla_{\mathbf{x}} H$ and the autonomous PHS
dynamics. -/
@[expose]
def doublePendulumPHS (P : DoublePendulum) :
    PortHamiltonianSystem (Fin 2 ⊕ Fin 2) (Fin 1) where
  H := doublePendulumHamiltonian P
  J _ := todaJ 2
  R _ := todaR ![P.γ₁, P.γ₂]
  G _ := 0
  hamiltonian_nonneg := doublePendulumHamiltonian_nonneg P
  skewSymmetric_J _ := transpose_todaJ 2
  posSemidef_R _ :=
    posSemidef_todaR fun i ↦ by fin_cases i <;> [exact P.γ₁_nonneg; exact P.γ₂_nonneg]

/-- Every downward equilibrium $\mathbf{x}_{\mathrm{eq}}(n_z, m_z) = [2n_z\pi, 2m_z\pi, 0, 0]^\top$
is a Lyapunov-stable equilibrium of the double pendulum PHS (`doublePendulumPHS P`). -/
theorem isLyapunovStable_doublePendulumPHS (P : DoublePendulum) (n_z m_z : ℤ) :
    (doublePendulumPHS P).IsLyapunovStable (doublePendulumEquilibrium n_z m_z) :=
  (doublePendulumPHS P).isLyapunovStable_of_isStrictLocalMin
    ((contDiff_doublePendulumHamiltonian P).differentiable one_ne_zero)
    (isStrictLocalMin_doublePendulumHamiltonian P n_z m_z)

/-- Any two distinct equilibria $\mathbf{x}_{\mathrm{eq}}(n_1, m_1)$ and
$\mathbf{x}_{\mathrm{eq}}(n_2, m_2)$ in the double pendulum equilibrium lattice are separated by
Euclidean distance at least $2\pi$. -/
theorem two_pi_le_dist_doublePendulumEquilibrium {nm₁ nm₂ : ℤ × ℤ} (hne : nm₁ ≠ nm₂) :
    2 * Real.pi ≤
      dist (doublePendulumEquilibrium nm₁.1 nm₁.2) (doublePendulumEquilibrium nm₂.1 nm₂.2) := by
  have hne' : nm₁.1 ≠ nm₂.1 ∨ nm₁.2 ≠ nm₂.2 := by
    by_contra hnot
    push Not at hnot
    exact hne (Prod.ext hnot.1 hnot.2)
  rcases hne' with hn | hm
  · have hint : (1 : ℝ) ≤ |(nm₁.1 : ℝ) - (nm₂.1 : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |nm₁.1 - nm₂.1| := Int.one_le_abs (sub_ne_zero.mpr hn)
      exact_mod_cast h1
    have hcoord : 2 * Real.pi ≤
        |(doublePendulumEquilibrium nm₁.1 nm₁.2 -
          doublePendulumEquilibrium nm₂.1 nm₂.2).ofLp (Sum.inl 0)| := by
      have heq : |(doublePendulumEquilibrium nm₁.1 nm₁.2 -
          doublePendulumEquilibrium nm₂.1 nm₂.2).ofLp (Sum.inl 0)| =
          2 * Real.pi * |(nm₁.1 : ℝ) - (nm₂.1 : ℝ)| := by
        change |2 * (nm₁.1 : ℝ) * Real.pi - 2 * (nm₂.1 : ℝ) * Real.pi| = _
        have : 2 * (nm₁.1 : ℝ) * Real.pi - 2 * (nm₂.1 : ℝ) * Real.pi =
            (2 * Real.pi) * ((nm₁.1 : ℝ) - (nm₂.1 : ℝ)) := by ring
        rw [this, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      rw [heq]
      nlinarith [Real.pi_pos]
    have hle := PiLp.norm_apply_le
      (doublePendulumEquilibrium nm₁.1 nm₁.2 - doublePendulumEquilibrium nm₂.1 nm₂.2) (Sum.inl 0)
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hle
    exact hcoord.trans hle
  · have hint : (1 : ℝ) ≤ |(nm₁.2 : ℝ) - (nm₂.2 : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |nm₁.2 - nm₂.2| := Int.one_le_abs (sub_ne_zero.mpr hm)
      exact_mod_cast h1
    have hcoord : 2 * Real.pi ≤
        |(doublePendulumEquilibrium nm₁.1 nm₁.2 -
          doublePendulumEquilibrium nm₂.1 nm₂.2).ofLp (Sum.inl 1)| := by
      have heq : |(doublePendulumEquilibrium nm₁.1 nm₁.2 -
          doublePendulumEquilibrium nm₂.1 nm₂.2).ofLp (Sum.inl 1)| =
          2 * Real.pi * |(nm₁.2 : ℝ) - (nm₂.2 : ℝ)| := by
        change |2 * (nm₁.2 : ℝ) * Real.pi - 2 * (nm₂.2 : ℝ) * Real.pi| = _
        have : 2 * (nm₁.2 : ℝ) * Real.pi - 2 * (nm₂.2 : ℝ) * Real.pi =
            (2 * Real.pi) * ((nm₁.2 : ℝ) - (nm₂.2 : ℝ)) := by ring
        rw [this, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      rw [heq]
      nlinarith [Real.pi_pos]
    have hle := PiLp.norm_apply_le
      (doublePendulumEquilibrium nm₁.1 nm₁.2 - doublePendulumEquilibrium nm₂.1 nm₂.2) (Sum.inl 1)
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hle
    exact hcoord.trans hle

/-- For any active radius $b < \pi$ (in particular $b = 1/2$ as in Section V-B, line 185, covering
the 9 enforced equilibria $(n_z, m_z) \in \{-1, 0, 1\}^2$), the closed balls
$\Omega_b(\mathbf{x}_{\mathrm{eq}}(n_z, m_z))$ are pairwise disjoint across the entire equilibrium
lattice $\mathbb{Z} \times \mathbb{Z}$. -/
theorem pairwise_disjoint_closedBall_doublePendulumEquilibrium {b : ℝ} (hb : b < Real.pi) :
    Pairwise fun (nm₁ nm₂ : ℤ × ℤ) ↦
      Disjoint (Metric.closedBall (doublePendulumEquilibrium nm₁.1 nm₁.2) b)
        (Metric.closedBall (doublePendulumEquilibrium nm₂.1 nm₂.2) b) := by
  intro nm₁ nm₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Metric.mem_closedBall] at hx₁ hx₂
  have hdist := two_pi_le_dist_doublePendulumEquilibrium hne
  have htri : dist (doublePendulumEquilibrium nm₁.1 nm₁.2)
      (doublePendulumEquilibrium nm₂.1 nm₂.2) ≤
      dist (doublePendulumEquilibrium nm₁.1 nm₁.2) x +
        dist x (doublePendulumEquilibrium nm₂.1 nm₂.2) :=
    dist_triangle _ x _
  rw [dist_comm (doublePendulumEquilibrium nm₁.1 nm₁.2) x] at htri
  linarith

/-- Map from `Fin 3 × Fin 3` to the integer equilibrium lattice $\{-1, 0, 1\}^2 \subseteq
\mathbb{Z} \times \mathbb{Z}$ via $(i_1, i_2) \mapsto (i_1 - 1, i_2 - 1)$. -/
@[expose]
def nineDoublePendulumIndex (idx : Fin 3 × Fin 3) : ℤ × ℤ :=
  ((idx.1.val : ℤ) - 1, (idx.2.val : ℤ) - 1)

theorem injective_nineDoublePendulumIndex :
    Function.Injective nineDoublePendulumIndex := by
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ heq
  simp only [nineDoublePendulumIndex, Prod.mk.injEq, sub_left_inj, Nat.cast_inj,
    Fin.val_inj] at heq
  exact Prod.ext heq.1 heq.2

/-- The nine enforced double pendulum equilibria from Section V-B (`5-NumericalResults.tex`,
line 186): $\mathbf{x}_{\mathrm{eq}} = [\tilde{\theta}_1, \tilde{\theta}_2, 0, 0]^\top$ with
$\tilde{\theta}_1, \tilde{\theta}_2 \in \{-2\pi, 0, 2\pi\}$, indexed by `Fin 3 × Fin 3`. -/
@[expose]
def nineDoublePendulumEquilibria (idx : Fin 3 × Fin 3) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  doublePendulumEquilibrium (nineDoublePendulumIndex idx).1 (nineDoublePendulumIndex idx).2

/-- For the paper's active radius $b = 1/2$ (`5-NumericalResults.tex`, line 185), the nine active
balls $\Omega_{1/2}(\mathbf{x}_{\mathrm{eq}}^{(i)})$ are pairwise disjoint. -/
theorem pairwise_disjoint_nineDoublePendulumEquilibria :
    Pairwise fun (i j : Fin 3 × Fin 3) ↦
      Disjoint (Metric.closedBall (nineDoublePendulumEquilibria i) (1 / 2 : ℝ))
        (Metric.closedBall (nineDoublePendulumEquilibria j) (1 / 2 : ℝ)) := by
  have hpi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  exact (pairwise_disjoint_closedBall_doublePendulumEquilibrium hpi).comp_of_injective
    injective_nineDoublePendulumIndex

end DoublePendulum

end

end Papers.arxiv_2604_13297
