module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Mariela C. Olguin, Domingo
   A. Tarzia, "Explicit Discrete Solution for Some Optimization Problems and Estimations with
   Respect to the Exact Solution", arXiv:2603.11313 (v1), https://arxiv.org/abs/2603.11313, DOI:
   https://doi.org/10.3390/axioms15030190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2603_11313.MeshIntegrals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Continuous and Classical Discrete Elliptic State Systems and First-Order Error Estimates

This module formalizes the continuous mixed elliptic boundary value problems $(S)$ and
$(S_\alpha)$ on $\Omega = (0, x_0) \times (0, y_0)$, the classical finite-difference systems
$(S^h)$ and $(S_\alpha^h)$ with explicit inverses $A^{-1}$ and $A_\alpha^{-1}$, unique nodal
solutions, piecewise-linear interpolation, first-order $L^2(\Omega)$ error bounds, and asymptotic
$\alpha \to \infty$ limits under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_11313.closedRectDomain_eq_union`, `disjoint_gamma1_gamma2`,
  `disjoint_rectDomain_boundaries`, `gamma1_inter_gamma3`, `gamma2_inter_gamma3`: geometry of
  $\Omega$, $\overline{\Omega}$, and $\Gamma_1, \Gamma_2, \Gamma_3$.
* `Papers.arxiv_2603_11313.exactState_satisfies_pde_bc`, `exactRobinState_satisfies_pde_bc`,
  `tendsto_exactRobinState_atTop`: verification of $(S)$, $(S_\alpha)$, and $u_\alpha \to u$.
* `Papers.arxiv_2603_11313.dirichletMatrix_mul_inv`, `dirichletMatrixInv_mul`,
  `robinMatrix_mul_inv`, `robinMatrixInv_mul`, `dirichletMatrix_mulVec_eq_iff`,
  `robinMatrix_mulVec_eq_iff`: invertibility of $A, A_\alpha$ and unique nodal solutions.
* `Papers.arxiv_2603_11313.c1`, `c1Tilde`, `c1Robin`, `exactState_sub_discreteState_gridNode`,
  `hNorm_exactState_sub_discreteState_le`, `hNorm_partialX_exactState_sub_discreteState`,
  `hNorm_exactRobinState_sub_discreteRobinState_le`, `tendsto_c1Robin_atTop`: nodal comparisons,
  first-order $L^2(\Omega)$ error bounds, and $C_{1\alpha} \to C_1$ as $\alpha \to \infty$.

## Source correspondence

* `arXiv:2603.11313v1`, Section 1: Equations (1)–(3).
* `arXiv:2603.11313v1`, Section 2: Equations (13)–(27), Lemma 1, and Lemma 2.

## Formalization notes

See `README.md#formalization-notes`:
* `robinMatrixInv` encodes the true inverse satisfying $A_\alpha A_\alpha^{-1} = I$, correcting
  the row-3 last-column sign print `-(1 + 2\alpha h)` in Section 2 (`robinMatrixInvStated` is
  refuted at $n = 3$, $\alpha = 1$, $h = 1$ in `not_robinMatrix_mul_robinMatrixInvStated`).
* `dirichletMatrix_mulVec_eq_iff` explicitly assumes `2 ≤ n`, which is implicitly required by the
  tridiagonal system $(A, T^h)$ in Section 2 so that the first and last rows are distinct.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Boundary geometry and continuous PDE verification for $(S)$ and $(S_\alpha)$ -/

/-- Decomposition $\overline{\Omega} = \Omega \cup \Gamma_1 \cup \Gamma_2 \cup \Gamma_3$ of the
closed rectangle into the interior domain and the three boundary portions for $x_0, y_0 > 0$. -/
theorem closedRectDomain_eq_union {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    closedRectDomain x₀ y₀ =
      rectDomain x₀ y₀ ∪ gamma1 y₀ ∪ gamma2 x₀ y₀ ∪ gamma3 x₀ y₀ := by
  ext ⟨x, y⟩; simp only [mem_closedRectDomain_iff, mem_union, mem_rectDomain_iff, mem_gamma1_iff,
    mem_gamma2_iff, mem_gamma3_iff]; constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hy1 with rfl | hy1'
    · exact Or.inr (Or.inl ⟨⟨hx1, hx2⟩, rfl⟩)
    · rcases eq_or_lt_of_le hy2 with rfl | hy2'
      · exact Or.inr (Or.inr ⟨⟨hx1, hx2⟩, rfl⟩)
      · rcases eq_or_lt_of_le hx1 with rfl | hx1'
        · exact Or.inl (Or.inl (Or.inr ⟨rfl, hy1', hy2'.le⟩))
        · rcases eq_or_lt_of_le hx2 with rfl | hx2'
          · exact Or.inl (Or.inr ⟨rfl, hy1', hy2'.le⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨⟨hx1', hx2'⟩, ⟨hy1', hy2'⟩⟩))
  · rintro (((⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨rfl, _, _⟩) | ⟨rfl, _, _⟩) | (⟨⟨_, _⟩, rfl⟩ | ⟨⟨_, _⟩, rfl⟩)) <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The vertical boundary portions $\Gamma_1$ and $\Gamma_2$ are disjoint whenever $x_0 > 0$. -/
theorem disjoint_gamma1_gamma2 {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) :
    Disjoint (gamma1 y₀) (gamma2 x₀ y₀) :=
  Set.disjoint_left.mpr fun _ hp1 hp2 ↦ by
    rw [mem_gamma1_iff] at hp1; rw [mem_gamma2_iff] at hp2; linarith [hp1.1, hp2.1]

/-- The open rectangle $\Omega$ is disjoint from $\Gamma_1, \Gamma_2, \Gamma_3$, and the open
vertical sides $\{0\} \times (0, y_0)$ and $\{x_0\} \times (0, y_0)$ are disjoint from
$\Gamma_3$. -/
theorem disjoint_rectDomain_boundaries (x₀ y₀ : ℝ) :
    Disjoint (rectDomain x₀ y₀) (gamma1 y₀) ∧ Disjoint (rectDomain x₀ y₀) (gamma2 x₀ y₀) ∧
      Disjoint (rectDomain x₀ y₀) (gamma3 x₀ y₀) ∧
      Disjoint ({(0 : ℝ)} ×ˢ Ioo 0 y₀) (gamma3 x₀ y₀) ∧
      Disjoint ({x₀} ×ˢ Ioo 0 y₀) (gamma3 x₀ y₀) := by
  refine ⟨Set.disjoint_left.mpr fun p hΩ h1 ↦ ?_, Set.disjoint_left.mpr fun p hΩ h2 ↦ ?_,
    Set.disjoint_left.mpr fun p hΩ h3 ↦ ?_, Set.disjoint_left.mpr fun p h1 h3 ↦ ?_,
    Set.disjoint_left.mpr fun p h2 h3 ↦ ?_⟩
  · rw [mem_rectDomain_iff] at hΩ; rw [mem_gamma1_iff] at h1; linarith [hΩ.1.1, h1.1]
  · rw [mem_rectDomain_iff] at hΩ; rw [mem_gamma2_iff] at h2; linarith [hΩ.1.2, h2.1]
  · rw [mem_rectDomain_iff] at hΩ; rw [mem_gamma3_iff] at h3
    rcases h3 with ⟨_, hp2⟩ | ⟨_, hp2⟩ <;> linarith [hΩ.2.1, hΩ.2.2]
  · simp only [mem_prod, mem_singleton_iff, mem_Ioo] at h1; rw [mem_gamma3_iff] at h3
    rcases h3 with ⟨_, hp2⟩ | ⟨_, hp2⟩ <;> linarith [h1.2.1, h1.2.2]
  · simp only [mem_prod, mem_singleton_iff, mem_Ioo] at h2; rw [mem_gamma3_iff] at h3
    rcases h3 with ⟨_, hp2⟩ | ⟨_, hp2⟩ <;> linarith [h2.2.1, h2.2.2]

/-- The boundary portions $\Gamma_1$ and $\Gamma_3$ meet only at the top-left corner $(0, y_0)$. -/
theorem gamma1_inter_gamma3 {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 < y₀) :
    gamma1 y₀ ∩ gamma3 x₀ y₀ = {(0, y₀)} := by
  ext ⟨x, y⟩; simp only [mem_inter_iff, mem_gamma1_iff, mem_gamma3_iff, mem_singleton_iff,
    Prod.mk.injEq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨⟨rfl, _, _⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩; exacts [by linarith, ⟨rfl, rfl⟩]
  · rcases h with ⟨rfl, rfl⟩; exact ⟨⟨rfl, hy₀, le_rfl⟩, Or.inr ⟨⟨le_rfl, hx₀⟩, rfl⟩⟩

/-- The boundary portions $\Gamma_2$ and $\Gamma_3$ meet only at $(x_0, y_0)$. -/
theorem gamma2_inter_gamma3 {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 < y₀) :
    gamma2 x₀ y₀ ∩ gamma3 x₀ y₀ = {(x₀, y₀)} := by
  ext ⟨x, y⟩; simp only [mem_inter_iff, mem_gamma2_iff, mem_gamma3_iff, mem_singleton_iff,
    Prod.mk.injEq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨⟨rfl, _, _⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩; exacts [by linarith, ⟨rfl, rfl⟩]
  · rcases h with ⟨rfl, rfl⟩; exact ⟨⟨rfl, hy₀, le_rfl⟩, Or.inr ⟨⟨hx₀, le_rfl⟩, rfl⟩⟩

private theorem deriv_quad (a b c x : ℝ) :
    deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) x = 2 * a * x + b := by
  have hd : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (a * (2 * x ^ 1 * 1) + b * 1 + 0) x :=
    ((((hasDerivAt_id x).pow 2).const_mul a).add ((hasDerivAt_id x).const_mul b)).add
      (hasDerivAt_const x c)
  convert hd.deriv using 1; ring

/-- Exact horizontal partial derivative $\partial_x u(x, y) = -g x + (g x_0 - q)$. -/
theorem partialX_exactState (x₀ g q b : ℝ) (p : ℝ × ℝ) :
    partialX (exactState x₀ g q b) p = -g * p.1 + (g * x₀ - q) := by
  have hfun : (fun x ↦ exactState x₀ g q b (x, p.2)) =
      fun x ↦ (-(1 / 2) * g) * x ^ 2 + (g * x₀ - q) * x + b := funext fun x ↦ exactState_apply ..
  rw [partialX_def, hfun, deriv_quad]; ring

/-- Exact vertical partial derivative $\partial_y u(x, y) = 0$. -/
theorem partialY_exactState (x₀ g q b : ℝ) (p : ℝ × ℝ) : partialY (exactState x₀ g q b) p = 0 := by
  rw [partialY_def]; simp only [exactState_apply, deriv_const]

/-- Pointwise shift relation $u_\alpha(x, y) = u(x, y) + (g x_0 - q) / \alpha$. -/
theorem exactRobinState_eq_exactState_add (x₀ α g q b : ℝ) (p : ℝ × ℝ) :
    exactRobinState x₀ α g q b p = exactState x₀ g q b p + (g * x₀ - q) / α := by
  rw [exactRobinState_def, exactState_def]; ring

/-- Exact horizontal partial derivative $\partial_x u_\alpha(x, y) = -g x + (g x_0 - q)$. -/
theorem partialX_exactRobinState (x₀ α g q b : ℝ) (p : ℝ × ℝ) :
    partialX (exactRobinState x₀ α g q b) p = -g * p.1 + (g * x₀ - q) := by
  have hfun : (fun x ↦ exactRobinState x₀ α g q b (x, p.2)) =
      fun x ↦ (-(1 / 2) * g) * x ^ 2 + (g * x₀ - q) * x + ((g * x₀ - q) / α + b) := by
    ext x; rw [exactRobinState_apply]; ring
  rw [partialX_def, hfun, deriv_quad]; ring

/-- Exact vertical partial derivative $\partial_y u_\alpha(x, y) = 0$. -/
theorem partialY_exactRobinState (x₀ α g q b : ℝ) (p : ℝ × ℝ) :
    partialY (exactRobinState x₀ α g q b) p = 0 := by
  rw [partialY_def]; simp only [exactRobinState_apply, deriv_const]

/-- Verification that `exactState` solves system $(S)$: $-\Delta u = g$ in $\Omega$, $u = b$ on
$\Gamma_1$, $-\partial_x u = q$ on $\Gamma_2$, and $\partial_y u = 0$ on $\Gamma_3$. -/
theorem exactState_satisfies_pde_bc (x₀ y₀ g q b : ℝ) :
    (∀ p ∈ rectDomain x₀ y₀, -laplacian2D (exactState x₀ g q b) p = g) ∧
      (∀ p ∈ gamma1 y₀, exactState x₀ g q b p = b) ∧
      (∀ p ∈ gamma2 x₀ y₀, -partialX (exactState x₀ g q b) p = q) ∧
      (∀ p ∈ gamma3 x₀ y₀, partialY (exactState x₀ g q b) p = 0) := by
  refine ⟨fun p _ ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p _ ↦ partialY_exactState x₀ g q b p⟩
  · have hx : (fun x ↦ partialX (exactState x₀ g q b) (x, p.2)) =
        fun x ↦ 0 * x ^ 2 + (-g) * x + (g * x₀ - q) := by ext x; rw [partialX_exactState]; ring
    have hy : (fun y ↦ partialY (exactState x₀ g q b) (p.1, y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ partialY_exactState x₀ g q b (p.1, y)
    rw [laplacian2D_def, hx, hy, deriv_quad, deriv_const]; ring
  · rw [mem_gamma1_iff] at hp; rw [exactState_def, hp.1]; ring
  · rw [mem_gamma2_iff] at hp; rw [partialX_exactState, hp.1]; ring

/-- Verification that `exactRobinState` solves $(S_\alpha)$ ($\alpha \neq 0$):
$-\Delta u_\alpha = g$ in $\Omega$, $\partial_x u_\alpha = \alpha (u_\alpha - b)$ on $\Gamma_1$,
$-\partial_x u_\alpha = q$ on $\Gamma_2$, and $\partial_y u_\alpha = 0$ on $\Gamma_3$. -/
theorem exactRobinState_satisfies_pde_bc {α : ℝ} (hα : α ≠ 0) (x₀ y₀ g q b : ℝ) :
    (∀ p ∈ rectDomain x₀ y₀, -laplacian2D (exactRobinState x₀ α g q b) p = g) ∧
      (∀ p ∈ gamma1 y₀,
        partialX (exactRobinState x₀ α g q b) p = α * (exactRobinState x₀ α g q b p - b)) ∧
      (∀ p ∈ gamma2 x₀ y₀, -partialX (exactRobinState x₀ α g q b) p = q) ∧
      (∀ p ∈ gamma3 x₀ y₀, partialY (exactRobinState x₀ α g q b) p = 0) := by
  refine ⟨fun p _ ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun p _ ↦ partialY_exactRobinState x₀ α g q b p⟩
  · have hx : (fun x ↦ partialX (exactRobinState x₀ α g q b) (x, p.2)) =
        fun x ↦ 0 * x ^ 2 + (-g) * x + (g * x₀ - q) := by ext x; rw [partialX_exactRobinState]; ring
    have hy : (fun y ↦ partialY (exactRobinState x₀ α g q b) (p.1, y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ partialY_exactRobinState x₀ α g q b (p.1, y)
    rw [laplacian2D_def, hx, hy, deriv_quad, deriv_const]; ring
  · rw [mem_gamma1_iff] at hp; rw [partialX_exactRobinState, exactRobinState_def, hp.1]
    field_simp; ring
  · rw [mem_gamma2_iff] at hp; rw [partialX_exactRobinState, hp.1]; ring

/-- Pointwise convergence $u_\alpha(p) \to u(p)$ as $\alpha \to \infty$. -/
theorem tendsto_exactRobinState_atTop (x₀ g q b : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun α : ℝ ↦ exactRobinState x₀ α g q b p) atTop (nhds (exactState x₀ g q b p)) := by
  rw [funext fun α ↦ exactRobinState_eq_exactState_add x₀ α g q b p]
  simpa using
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) _ _))

/-! ### Finite-difference matrix inverses and classical systems $(S^h)$ and $(S_\alpha^h)$ -/

private theorem nat_cast_sub_one {k : ℕ} (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  rw [Nat.cast_sub hk, Nat.cast_one]

private theorem nat_cast_sub_two {k : ℕ} (hk : 2 ≤ k) : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
  rw [Nat.cast_sub hk]; norm_num

private theorem dirichletMatrix_mulVec_apply {n : ℕ} (w : Fin n → ℝ) (r : Fin n) :
    (dirichletMatrix n).mulVec w r =
      if hr : r.1 + 1 = n then if hn1 : n = 1 then w r else w r - w ⟨n - 2, by have := hn1; omega⟩
      else if hr0 : r.1 = 0 then -2 * w r + w ⟨1, by omega⟩
      else w ⟨r.1 - 1, by omega⟩ - 2 * w r + w ⟨r.1 + 1, by omega⟩ := by
  have hr_lt := r.2; rw [Matrix.mulVec, dotProduct]; split_ifs with hr hn1 hr0
  · subst hn1
    have hfin : (Finset.univ : Finset (Fin 1)) = {r} := Finset.ext fun c ↦
      iff_of_true (Finset.mem_univ c) (Finset.mem_singleton.mpr (Fin.ext (by have := c.2; omega)))
    rw [hfin, Finset.sum_singleton, dirichletMatrix_apply]; simp only [hr, ↓reduceIte, one_mul]
  · have hrow : ∀ c : Fin n, dirichletMatrix n r c * w c =
        (if c = r then w c else 0) + (if c = ⟨n - 2, by omega⟩ then -w c else 0) := fun c ↦ by
      have := c.2; rw [dirichletMatrix_apply]; simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib]; simp [sub_eq_add_neg]
  · have hrow : ∀ c : Fin n, dirichletMatrix n r c * w c =
        (if c = r then -2 * w c else 0) + (if c = ⟨1, by omega⟩ then w c else 0) := fun c ↦ by
      have := c.2; rw [dirichletMatrix_apply]; simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib]; simp
  · have hrow : ∀ c : Fin n, dirichletMatrix n r c * w c = (if c = ⟨r.1 - 1, by omega⟩ then w c
        else 0) + (if c = r then -2 * w c else 0) + (if c = ⟨r.1 + 1, by omega⟩ then w c else 0) :=
      fun c ↦ by
        have := c.2; rw [dirichletMatrix_apply]; simp only [Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

/-- Right inverse identity $A A^{-1} = I$ for `dirichletMatrix` and `dirichletMatrixInv`. -/
theorem dirichletMatrix_mul_inv (n : ℕ) : dirichletMatrix n * dirichletMatrixInv n = 1 := by
  ext r c; have hr_lt := r.2; have hc_lt := c.2
  change (dirichletMatrix n).mulVec (fun k ↦ dirichletMatrixInv n k c) r = (1 : Matrix _ _ ℝ) r c
  rw [dirichletMatrix_mulVec_apply, Matrix.one_apply]; split_ifs with hr hn1 hrc hrc hr0 hrc hrc
  · subst hn1 hrc; rw [dirichletMatrixInv_apply]
    simp only [↓reduceIte, show r.1 = 0 by omega, Nat.cast_zero, zero_add]
  · exfalso; exact hrc (Fin.ext (by omega))
  · subst hrc; simp only [dirichletMatrixInv_apply, hr, ↓reduceIte]
    rw [show r.1 = n - 1 by omega, nat_cast_sub_one (by omega), nat_cast_sub_two (by omega)]; ring
  · simp only [dirichletMatrixInv_apply, show c.1 + 1 ≠ n from fun hc ↦ hrc (Fin.ext (by omega)),
      ↓reduceIte, Nat.min_eq_right (by omega : c.1 ≤ r.1),
      Nat.min_eq_right (by omega : c.1 ≤ n - 2)]; ring
  · subst hrc; rw [dirichletMatrixInv_apply, dirichletMatrixInv_apply]
    simp only [↓reduceIte, hr0, show 0 + 1 ≠ n by omega, Nat.min_zero]; norm_num
  · have hc0 : c.1 ≠ 0 := fun hc ↦ hrc (Fin.ext (by omega))
    simp only [dirichletMatrixInv_apply]; by_cases hcn : c.1 + 1 = n
    · simp only [hcn, ↓reduceIte, hr0, Nat.cast_zero]; norm_num
    · simp only [hcn, ↓reduceIte, hr0, Nat.zero_min, Nat.min_eq_left (by omega : 1 ≤ c.1)]
      push_cast; ring
  · subst hrc; simp only [dirichletMatrixInv_apply, hr, ↓reduceIte,
      Nat.min_eq_left (by omega : r.1 - 1 ≤ r.1), Nat.min_self,
      Nat.min_eq_right (by omega : r.1 ≤ r.1 + 1)]
    push_cast; rw [nat_cast_sub_one (by omega)]; ring
  · simp only [dirichletMatrixInv_apply]; by_cases hcn : c.1 + 1 = n
    · simp only [hcn, ↓reduceIte]; push_cast; rw [nat_cast_sub_one (by omega)]; ring
    · simp only [hcn, ↓reduceIte]; rcases lt_or_gt_of_ne (fun h ↦ hrc (Fin.ext h)) with hlt | hgt
      · simp only [Nat.min_eq_left (by omega : r.1 - 1 ≤ c.1),
          Nat.min_eq_left (by omega : r.1 ≤ c.1), Nat.min_eq_left (by omega : r.1 + 1 ≤ c.1)]
        push_cast; rw [nat_cast_sub_one (by omega)]; ring
      · simp only [Nat.min_eq_right (by omega : c.1 ≤ r.1 - 1),
          Nat.min_eq_right (by omega : c.1 ≤ r.1),
          Nat.min_eq_right (by omega : c.1 ≤ r.1 + 1)]; ring

/-- Left inverse identity $A^{-1} A = I$ for `dirichletMatrixInv` and `dirichletMatrix`. -/
theorem dirichletMatrixInv_mul (n : ℕ) : dirichletMatrixInv n * dirichletMatrix n = 1 :=
  mul_eq_one_comm.mp (dirichletMatrix_mul_inv n)

private theorem robinMatrix_mulVec_apply {n : ℕ} (hn : 0 < n) (α h : ℝ)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    (robinMatrix n α h).mulVec w r =
      if hr0 : r.1 = 0 then -(1 + α * h) * w r + w ⟨1, by omega⟩
      else if hrn : r.1 = n then -w ⟨n - 1, by omega⟩ + w r
      else w ⟨r.1 - 1, by omega⟩ - 2 * w r + w ⟨r.1 + 1, by omega⟩ := by
  have hr_lt := r.2; rw [Matrix.mulVec, dotProduct]; split_ifs with hr0 hrn
  · have hrow : ∀ c : Fin (n + 1), robinMatrix n α h r c * w c =
        (if c = r then -(1 + α * h) * w c else 0) + (if c = ⟨1, by omega⟩ then w c else 0) :=
      fun c ↦ by
        have := c.2; rw [robinMatrix_apply]; simp only [Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib]; simp
  · have hrow : ∀ c : Fin (n + 1), robinMatrix n α h r c * w c =
        (if c = ⟨n - 1, by omega⟩ then -w c else 0) + (if c = r then w c else 0) := fun c ↦ by
      have := c.2; rw [robinMatrix_apply]; simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib]; simp
  · have hrow : ∀ c : Fin (n + 1), robinMatrix n α h r c * w c = (if c = ⟨r.1 - 1, by omega⟩ then
        w c else 0) + (if c = r then -2 * w c else 0) + (if c = ⟨r.1 + 1, by omega⟩ then w c else
        0) := fun c ↦ by
      have := c.2; rw [robinMatrix_apply]; simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

/-- Right inverse identity $A_\alpha A_\alpha^{-1} = I$ for $n \ge 1$, $\alpha \neq 0, h \neq 0$. -/
theorem robinMatrix_mul_inv {n : ℕ} {α h : ℝ} (hn : 0 < n) (hα : α ≠ 0) (hh : h ≠ 0) :
    robinMatrix n α h * robinMatrixInv n α h = 1 := by
  ext r c; have hr_lt := r.2; have hc_lt := c.2
  change (robinMatrix n α h).mulVec (fun k ↦ robinMatrixInv n α h k c) r = (1 : Matrix _ _ ℝ) r c
  rw [robinMatrix_mulVec_apply hn, Matrix.one_apply]; split_ifs with hr0 hrc hrn hrc hrc
  · subst hrc; rw [robinMatrixInv_apply, robinMatrixInv_apply]
    simp only [↓reduceIte, hr0, show (0 : ℕ) ≠ n by omega, Nat.min_zero]; field_simp; ring
  · have hc0 : c.1 ≠ 0 := fun hc ↦ hrc (Fin.ext (by omega))
    simp only [robinMatrixInv_apply]; by_cases hcn : c.1 = n
    · simp only [hcn, ↓reduceIte, hr0]; push_cast; field_simp; ring
    · simp only [hcn, ↓reduceIte, hr0, Nat.zero_min, Nat.min_eq_left (by omega : 1 ≤ c.1)]
      push_cast; field_simp; ring
  · subst hrc; simp only [robinMatrixInv_apply, hrn, ↓reduceIte]
    rw [nat_cast_sub_one hn]; field_simp; ring
  · simp only [robinMatrixInv_apply, show c.1 ≠ n from fun hc ↦ hrc (Fin.ext (by omega)), hrn,
      ↓reduceIte, Nat.min_eq_right (by omega : c.1 ≤ n - 1),
      Nat.min_eq_right (by omega : c.1 ≤ n)]; ring
  · subst hrc; simp only [robinMatrixInv_apply, hrn, ↓reduceIte,
      Nat.min_eq_left (by omega : r.1 - 1 ≤ r.1), Nat.min_self,
      Nat.min_eq_right (by omega : r.1 ≤ r.1 + 1)]
    rw [nat_cast_sub_one (by omega)]; field_simp; ring
  · simp only [robinMatrixInv_apply]; by_cases hcn : c.1 = n
    · simp only [hcn, ↓reduceIte]
      rw [nat_cast_sub_one (Nat.one_le_iff_ne_zero.mpr hr0)]; push_cast; field_simp; ring
    · simp only [hcn, ↓reduceIte]; rcases lt_or_gt_of_ne (fun h ↦ hrc (Fin.ext h)) with hlt | hgt
      · simp only [Nat.min_eq_left (by omega : r.1 - 1 ≤ c.1),
          Nat.min_eq_left (by omega : r.1 ≤ c.1), Nat.min_eq_left (by omega : r.1 + 1 ≤ c.1)]
        rw [nat_cast_sub_one (by omega)]; push_cast; field_simp; ring
      · simp only [Nat.min_eq_right (by omega : c.1 ≤ r.1 - 1),
          Nat.min_eq_right (by omega : c.1 ≤ r.1),
          Nat.min_eq_right (by omega : c.1 ≤ r.1 + 1)]; ring

/-- Left inverse identity $A_\alpha^{-1} A_\alpha = I$ for $n \ge 1$, $\alpha \neq 0, h \neq 0$. -/
theorem robinMatrixInv_mul {n : ℕ} {α h : ℝ} (hn : 0 < n) (hα : α ≠ 0) (hh : h ≠ 0) :
    robinMatrixInv n α h * robinMatrix n α h = 1 :=
  mul_eq_one_comm.mp (robinMatrix_mul_inv hn hα hh)

/-- Literal displayed matrix $A_\alpha^{-1,\mathrm{stated}}$ from Section 2, which prints a minus
sign `-(1 + 2\alpha h)` in row 3 (`r.1 = 2`), last column (`c.1 = n`). -/
@[nolint defsWithUnderscore]
noncomputable def robinMatrixInvStated (n : ℕ) (α h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    (1 / (α * h)) *
      if c.1 = n then
        if r.1 = 2 then -(1 + 2 * α * h) else 1 + (r.1 : ℝ) * α * h
      else -(1 + ((min r.1 c.1 : ℕ) : ℝ) * α * h)

theorem robinMatrixInvStated_apply (n : ℕ) (α h : ℝ) (r c : Fin (n + 1)) :
    robinMatrixInvStated n α h r c =
      (1 / (α * h)) *
        if c.1 = n then
          if r.1 = 2 then -(1 + 2 * α * h) else 1 + (r.1 : ℝ) * α * h
        else -(1 + ((min r.1 c.1 : ℕ) : ℝ) * α * h) := by rfl

/-- Counterexample at $n = 3$, $\alpha = 1$, $h = 1$ showing that the literal displayed matrix
`robinMatrixInvStated` with `-(1 + 2\alpha h)` in row 3, last column is not a right inverse of
`robinMatrix`. -/
theorem not_robinMatrix_mul_robinMatrixInvStated :
    robinMatrix 3 1 1 * robinMatrixInvStated 3 1 1 ≠ 1 := by
  intro h
  have h23 := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 2 3) h
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h23
  simp only [robinMatrix_apply, robinMatrixInvStated_apply] at h23
  norm_num at h23

private theorem mulVec_eq_iff_of_left_inv {m : ℕ} {A AInv : Matrix (Fin m) (Fin m) ℝ}
    (hinv : AInv * A = 1) {v vSol rhs : Fin m → ℝ} (hSol : A.mulVec vSol = rhs) :
    A.mulVec v = rhs ↔ v = vSol := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hSol⟩
  calc v = (AInv * A).mulVec v := by rw [hinv, Matrix.one_mulVec]
    _ = AInv.mulVec (A.mulVec vSol) := by rw [← Matrix.mulVec_mulVec, hv, hSol]
    _ = vSol := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Dirichlet boundary value $u^h_1 = b$, centered interior stencil, and backward Neumann stencil
for `discreteNodeVal`. -/
theorem discreteNodeVal_stencils (x₀ : ℝ) (n : ℕ) (g q b : ℝ) :
    discreteNodeVal x₀ n g q b 0 = b ∧
      (∀ k : ℕ, discreteNodeVal x₀ n g q b (k + 2) - 2 * discreteNodeVal x₀ n g q b (k + 1) +
        discreteNodeVal x₀ n g q b k = -g * meshStep x₀ n ^ 2) ∧
      (0 < n → discreteNodeVal x₀ n g q b n - discreteNodeVal x₀ n g q b (n - 1) =
        -q * meshStep x₀ n) := by
  refine ⟨by simp [discreteNodeVal_def], fun k ↦ ?_, fun hn ↦ ?_⟩
  · simp only [discreteNodeVal_def]; push_cast; ring
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [discreteNodeVal_def, discreteNodeVal_def, show n - 1 + 1 = n by omega,
      nat_cast_sub_one hn, meshStep_def]; push_cast; field_simp; ring

/-- Unique nodal solution of $(S^h)$: $A v = T^h \iff v_r = u^h_{r+2}$ for $n \ge 2$. -/
theorem dirichletMatrix_mulVec_eq_iff {x₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) (g q b : ℝ) (v : Fin n → ℝ) :
    (dirichletMatrix n).mulVec v = dirichletRHS x₀ n g q b ↔
      v = fun r ↦ discreteNodeVal x₀ n g q b (r.1 + 1) := by
  apply mulVec_eq_iff_of_left_inv (dirichletMatrixInv_mul n)
  ext r; rw [dirichletMatrix_mulVec_apply, dirichletRHS_apply]
  have ⟨hb, hint, hneu⟩ := discreteNodeVal_stencils x₀ n g q b
  by_cases hr : r.1 + 1 = n
  · simp only [hr, show n ≠ 1 by omega, show r.1 ≠ 0 by omega, ↓reduceDIte, ↓reduceIte,
      show n - 2 + 1 = n - 1 by omega]; exact hneu (by omega)
  · simp only [hr, ↓reduceDIte, ↓reduceIte]; by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceDIte, ↓reduceIte]; have h0 := hint 0; rw [hb] at h0; linarith
    · simp only [hr0, ↓reduceDIte, ↓reduceIte, show r.1 - 1 + 1 = r.1 by omega]; linarith [hint r.1]

/-- Nodal interpolation identity $u^h(x_{k+1}, y) = u^h_{k+1}$ for $0 \le k \le n$. -/
theorem discreteState_gridNode {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n) (hk : k ≤ n)
    (g q b y : ℝ) :
    discreteState x₀ n g q b (gridNode x₀ n k, y) = discreteNodeVal x₀ n g q b k := by
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  rcases lt_or_eq_of_le hk with hlt | hkeq
  · have hmem : gridNode x₀ n k ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1)) := by
      refine ⟨le_rfl, ?_⟩; rw [gridNode_def, gridNode_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le
    rw [discreteState_eq_on_Icc hx₀ hlt g q b hmem y, gridNode_def, discreteNodeVal_def]
    push_cast; ring
  · subst k; have hm : n - 1 < n := by omega
    have hsub : n - 1 + 1 = n := by omega
    have hmem : gridNode x₀ n n ∈ Icc (gridNode x₀ n (n - 1)) (gridNode x₀ n (n - 1 + 1)) := by
      rw [hsub]; refine ⟨?_, le_rfl⟩; rw [gridNode_def, gridNode_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 ≤ n)) hh.le
    rw [discreteState_eq_on_Icc hx₀ hm g q b hmem y, hsub, gridNode_def, discreteNodeVal_def]
    push_cast; ring

/-- Forward Robin, centered interior, and backward Neumann stencils for `discreteRobinNodeVal`. -/
theorem discreteRobinNodeVal_stencils (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) :
    (0 < x₀ → 0 < n → α ≠ 0 →
      (discreteRobinNodeVal x₀ n α g q b 1 - discreteRobinNodeVal x₀ n α g q b 0) /
        meshStep x₀ n = α * (discreteRobinNodeVal x₀ n α g q b 0 - b)) ∧
      (∀ k : ℕ, discreteRobinNodeVal x₀ n α g q b (k + 2) -
        2 * discreteRobinNodeVal x₀ n α g q b (k + 1) +
        discreteRobinNodeVal x₀ n α g q b k = -g * meshStep x₀ n ^ 2) ∧
      (0 < n → discreteRobinNodeVal x₀ n α g q b n -
        discreteRobinNodeVal x₀ n α g q b (n - 1) = -q * meshStep x₀ n) := by
  refine ⟨fun hx₀ hn hα ↦ ?_, fun k ↦ ?_, fun hn ↦ ?_⟩
  · have hh : meshStep x₀ n ≠ 0 := (meshStep_pos hx₀ hn).ne'
    simp only [discreteRobinNodeVal_def]; push_cast; field_simp; ring
  · simp only [discreteRobinNodeVal_def]; push_cast; ring
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [discreteRobinNodeVal_def, discreteRobinNodeVal_def, show n - 1 + 1 = n by omega,
      nat_cast_sub_one hn, meshStep_def]; push_cast; field_simp; ring

/-- Unique nodal solution of $(S_\alpha^h)$: $A_\alpha v = T_\alpha^h \iff v_r = u^h_{\alpha, r+1}$
for $n \ge 1, x_0 > 0, \alpha \neq 0$. -/
theorem robinMatrix_mulVec_eq_iff {x₀ : ℝ} {n : ℕ} {α : ℝ} (hx₀ : 0 < x₀) (hn : 0 < n)
    (hα : α ≠ 0) (g q b : ℝ) (v : Fin (n + 1) → ℝ) :
    (robinMatrix n α (meshStep x₀ n)).mulVec v = robinRHS x₀ n α g q b ↔
      v = fun r ↦ discreteRobinNodeVal x₀ n α g q b r.1 := by
  have hh : meshStep x₀ n ≠ 0 := (meshStep_pos hx₀ hn).ne'
  apply mulVec_eq_iff_of_left_inv (robinMatrixInv_mul hn hα hh)
  ext r; rw [robinMatrix_mulVec_apply hn, robinRHS_apply]
  have ⟨hrob, hint, hneu⟩ := discreteRobinNodeVal_stencils x₀ n α g q b
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceDIte, ↓reduceIte]; linarith [(div_eq_iff hh).mp (hrob hx₀ hn hα)]
  · simp only [hr0, ↓reduceDIte, ↓reduceIte]; by_cases hrn : r.1 = n
    · simp only [hrn, ↓reduceDIte, ↓reduceIte]; linarith [hneu hn]
    · simp only [hrn, ↓reduceDIte, ↓reduceIte]; have hk := hint (r.1 - 1)
      rw [show r.1 - 1 + 2 = r.1 + 1 by omega, show r.1 - 1 + 1 = r.1 by omega] at hk; linarith

/-- Nodal interpolation $u_\alpha^h(x_{k+1}, y) = u^h_{\alpha, k+1}$ for $0 \le k \le n$. -/
theorem discreteRobinState_gridNode {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n) (hk : k ≤ n)
    (α g q b y : ℝ) :
    discreteRobinState x₀ n α g q b (gridNode x₀ n k, y) = discreteRobinNodeVal x₀ n α g q b k := by
  have hrel : discreteRobinState x₀ n α g q b (gridNode x₀ n k, y) =
      discreteState x₀ n g q b (gridNode x₀ n k, y) + (g * x₀ - q) / α -
        (g * meshStep x₀ n) / α := by rw [discreteRobinState_def, discreteState_def]; ring
  rw [hrel, discreteState_gridNode hx₀ hn hk, discreteNodeVal_def, discreteRobinNodeVal_def]; ring

/-- Pointwise convergence $u_\alpha^h(p) \to u^h(p)$ as $\alpha \to \infty$. -/
theorem tendsto_discreteRobinState_atTop (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun α : ℝ ↦ discreteRobinState x₀ n α g q b p) atTop
      (nhds (discreteState x₀ n g q b p)) := by
  have heq : (fun α : ℝ ↦ discreteRobinState x₀ n α g q b p) =
      fun α : ℝ ↦ discreteState x₀ n g q b p + (g * x₀ - q - g * meshStep x₀ n) / α := by
    ext α; rw [discreteRobinState_def, discreteState_def]; ring
  rw [heq]; simpa using
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) _ _))

/-! ### First-order convergence bounds for $(S^h)$ and $(S_\alpha^h)$ -/

/-- Error constant $C_1 = x_0 |g| \sqrt{\frac{2}{15} x_0 y_0}$ for $\|u - u^h\|_H$. -/
@[nolint defsWithUnderscore]
noncomputable def c1 (x₀ y₀ g : ℝ) : ℝ := x₀ * |g| * Real.sqrt ((2 / 15) * x₀ * y₀)
/-- Unfolding equation for `c1`. -/
theorem c1_def (x₀ y₀ g : ℝ) : c1 x₀ y₀ g = x₀ * |g| * Real.sqrt ((2 / 15) * x₀ * y₀) := by rfl

/-- Derivative error constant $\widetilde{C}_1 = |g| \sqrt{\frac{1}{3} x_0 y_0}$. -/
@[nolint defsWithUnderscore]
noncomputable def c1Tilde (x₀ y₀ g : ℝ) : ℝ := |g| * Real.sqrt ((1 / 3) * x₀ * y₀)
/-- Unfolding equation for `c1Tilde`. -/
theorem c1Tilde_def (x₀ y₀ g : ℝ) : c1Tilde x₀ y₀ g = |g| * Real.sqrt ((1 / 3) * x₀ * y₀) := by rfl

/-- Error constant
$C_{1\alpha} = |g| x_0 \sqrt{x_0 y_0 \left(\frac{2}{15} + \frac{2}{3 \alpha x_0} +
\frac{1}{\alpha^2 x_0^2}\right)}$ for $\|u_\alpha - u_\alpha^h\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c1Robin (x₀ y₀ α g : ℝ) : ℝ :=
  |g| * x₀ * Real.sqrt (x₀ * y₀ * (2 / 15 + (2 / 3) * (1 / (α * x₀)) + 1 / (α ^ 2 * x₀ ^ 2)))
/-- Unfolding equation for `c1Robin`. -/
theorem c1Robin_def (x₀ y₀ α g : ℝ) : c1Robin x₀ y₀ α g = |g| * x₀ *
    Real.sqrt (x₀ * y₀ * (2 / 15 + (2 / 3) * (1 / (α * x₀)) + 1 / (α ^ 2 * x₀ ^ 2))) := by rfl

/-- Exact nodal discrepancy $u(x_{k+1}, y) - u^h(x_{k+1}, y) = \frac{1}{2} g h^2 k$ and resulting
monotonicity comparisons according to the sign of $g$. -/
theorem exactState_sub_discreteState_gridNode {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n)
    (hk : k ≤ n) (g q b y : ℝ) :
    exactState x₀ g q b (gridNode x₀ n k, y) - discreteState x₀ n g q b (gridNode x₀ n k, y) =
      g * meshStep x₀ n ^ 2 * (k : ℝ) / 2 ∧
      (0 < g → discreteState x₀ n g q b (gridNode x₀ n k, y) ≤
        exactState x₀ g q b (gridNode x₀ n k, y)) ∧
      (g < 0 → exactState x₀ g q b (gridNode x₀ n k, y) ≤
        discreteState x₀ n g q b (gridNode x₀ n k, y)) := by
  have hdiff : exactState x₀ g q b (gridNode x₀ n k, y) -
      discreteState x₀ n g q b (gridNode x₀ n k, y) = g * meshStep x₀ n ^ 2 * (k : ℝ) / 2 := by
    rw [discreteState_gridNode hx₀ hn hk, exactState_apply, gridNode_def, discreteNodeVal_def]
    push_cast; ring
  refine ⟨hdiff, fun hg ↦ ?_, fun hg ↦ ?_⟩
  · linarith [show 0 ≤ g * meshStep x₀ n ^ 2 * (k : ℝ) / 2 by positivity]
  · have hnp : g * meshStep x₀ n ^ 2 * (k : ℝ) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg _)) (Nat.cast_nonneg k)) (by norm_num)
    linarith

private theorem hNorm_le_of_sq_le {x₀ y₀ C : ℝ} {u : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hsq : hNorm x₀ y₀ u ^ 2 ≤ C ^ 2) : hNorm x₀ y₀ u ≤ C := (abs_le_of_sq_le_sq' hsq hC).2

private theorem hNorm_eq_of_sq_eq {x₀ y₀ C : ℝ} {u : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hsq : hNorm x₀ y₀ u ^ 2 = C ^ 2) : hNorm x₀ y₀ u = C :=
  (sq_eq_sq₀ (hNorm_nonneg x₀ y₀ u) hC).mp hsq

/-- Exact squared $L^2(\Omega)$ norm formula for $u - u^h$. -/
theorem hNorm_sq_exactState_sub_discreteState {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hn : 0 < n) (g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - discreteState x₀ n g q b p) ^ 2 =
      (1 / 120) * y₀ * meshStep x₀ n ^ 5 * g ^ 2 * (n : ℝ) ^ 3 *
        (1 / (n : ℝ) ^ 2 + 5 / (n : ℝ) + 10) := by
  let h := meshStep x₀ n
  let gk : ℕ → ℝ → ℝ := fun k x ↦ ((1 / 2) * g * (k : ℝ) * h ^ 2) +
    (g * h) * (x - gridNode x₀ n k) + (-(1 / 2) * g) * (x - gridNode x₀ n k) ^ 2
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ gk (fun k _ ↦ by dsimp [gk]; fun_prop)]
  · have hint : ∀ k ∈ Finset.range n,
        (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (gk k x) ^ 2) =
          g ^ 2 * h ^ 5 * ((1 / 4) * (k : ℝ) ^ 2 + (1 / 3) * (k : ℝ) + 2 / 15) := fun k _ ↦ by
      rw [show gridNode x₀ n (k + 1) = gridNode x₀ n k + h by
        rw [gridNode_def, gridNode_def]; push_cast; ring]
      dsimp [gk]; rw [integral_quadratic_sq_shift]; ring
    rw [Finset.sum_congr rfl hint, ← Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.range n, ((1 / 4) * (x : ℝ) ^ 2 + (1 / 3) * (x : ℝ) + 2 / 15)) =
        (1 / 4) * (∑ x ∈ Finset.range n, (x : ℝ) ^ 2) +
          (1 / 3) * (∑ x ∈ Finset.range n, (x : ℝ)) + (n : ℝ) * (2 / 15) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, sum_range_cast_sq, sum_range_cast_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; dsimp [h]; field_simp; ring
  · intro k hk x hx y _
    rw [exactState_apply, discreteState_eq_on_Icc hx₀ hk g q b ⟨hx.1.le, hx.2.le⟩ y]
    dsimp [gk, h]; rw [gridNode_def]; push_cast; ring

/-- First-order $L^2(\Omega)$ error estimate $\|u - u^h\|_H \le C_1 h$. -/
theorem hNorm_exactState_sub_discreteState_le {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hn : 0 < n) (g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - discreteState x₀ n g q b p) ≤
      c1 x₀ y₀ g * meshStep x₀ n := by
  have hh : 0 ≤ meshStep x₀ n := (meshStep_pos hx₀ hn).le
  apply hNorm_le_of_sq_le (by rw [c1_def]; positivity)
  rw [hNorm_sq_exactState_sub_discreteState hx₀ hy₀ hn]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hfrac : 1 / (n : ℝ) ^ 2 + 5 / (n : ℝ) + 10 ≤ 16 := by
    linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith) (sq_nonneg _),
      (div_le_iff₀ hn0).mpr (show (5 : ℝ) ≤ 5 * (n : ℝ) by linarith)]
  refine (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq ?_
  rw [c1_def, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity), meshStep_def]
  field_simp; ring

/-- Exact $L^2(\Omega)$ derivative error identity
$\|\partial_x u - \partial_x u^h\|_H = \widetilde{C}_1 h$ and resulting upper bound. -/
theorem hNorm_partialX_exactState_sub_discreteState {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
        partialX (discreteState x₀ n g q b) p) = c1Tilde x₀ y₀ g * meshStep x₀ n ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
        partialX (discreteState x₀ n g q b) p) ≤ c1Tilde x₀ y₀ g * meshStep x₀ n := by
  have hh : 0 ≤ meshStep x₀ n := (meshStep_pos hx₀ hn).le
  have heq : hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
      partialX (discreteState x₀ n g q b) p) = c1Tilde x₀ y₀ g * meshStep x₀ n := by
    apply hNorm_eq_of_sq_eq (by rw [c1Tilde_def]; positivity)
    let h := meshStep x₀ n
    let gk : ℕ → ℝ → ℝ := fun k x ↦
      (g * h) + (-g) * (x - gridNode x₀ n k) + 0 * (x - gridNode x₀ n k) ^ 2
    rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ gk (fun k _ ↦ by dsimp [gk]; fun_prop)]
    · have hint : ∀ k ∈ Finset.range n,
          (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (gk k x) ^ 2) =
            (1 / 3) * g ^ 2 * h ^ 3 := fun k _ ↦ by
        rw [show gridNode x₀ n (k + 1) = gridNode x₀ n k + h by
          rw [gridNode_def, gridNode_def]; push_cast; ring]
        dsimp [gk]; rw [integral_quadratic_sq_shift]; ring
      rw [Finset.sum_congr rfl hint, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        c1Tilde_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp [h]; rw [meshStep_def]; field_simp
    · intro k hk x hx y _
      rw [partialX_exactState, partialX_discreteState_of_mem_Ioo hx₀ hk g q b hx y]
      dsimp [gk, h]; rw [gridNode_def]; push_cast; ring
  exact ⟨heq, heq.le⟩

/-- Exact squared $L^2(\Omega)$ norm formula for $u_\alpha - u_\alpha^h$. -/
theorem hNorm_sq_exactRobinState_sub_discreteRobinState {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : α ≠ 0) (hn : 0 < n) (g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - discreteRobinState x₀ n α g q b p) ^ 2 =
      y₀ * g ^ 2 * (meshStep x₀ n ^ 5 * (n : ℝ) ^ 3 *
          (1 / 12 + 1 / (24 * (n : ℝ)) + 1 / (120 * (n : ℝ) ^ 2)) +
        (meshStep x₀ n ^ 4 * (n : ℝ) ^ 2 / α) * (1 / 2 + 1 / (6 * (n : ℝ))) +
        meshStep x₀ n ^ 3 * (n : ℝ) / α ^ 2) := by
  let h := meshStep x₀ n
  let gk : ℕ → ℝ → ℝ := fun k x ↦ ((1 / 2) * g * (k : ℝ) * h ^ 2 + g * h / α) +
    (g * h) * (x - gridNode x₀ n k) + (-(1 / 2) * g) * (x - gridNode x₀ n k) ^ 2
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ gk (fun k _ ↦ by dsimp [gk]; fun_prop)]
  · have hint : ∀ k ∈ Finset.range n,
        (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (gk k x) ^ 2) =
          g ^ 2 * ((h ^ 5 / 4) * (k : ℝ) ^ 2 + (h ^ 5 / 3 + h ^ 4 / α) * (k : ℝ) +
            (2 * h ^ 5 / 15 + 2 * h ^ 4 / (3 * α) + h ^ 3 / α ^ 2)) := fun k _ ↦ by
      rw [show gridNode x₀ n (k + 1) = gridNode x₀ n k + h by
        rw [gridNode_def, gridNode_def]; push_cast; ring]
      dsimp [gk]; rw [integral_quadratic_sq_shift]; field_simp; ring
    rw [Finset.sum_congr rfl hint, ← Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.range n,
          ((h ^ 5 / 4) * (x : ℝ) ^ 2 + (h ^ 5 / 3 + h ^ 4 / α) * (x : ℝ) +
            (2 * h ^ 5 / 15 + 2 * h ^ 4 / (3 * α) + h ^ 3 / α ^ 2))) =
        (h ^ 5 / 4) * (∑ x ∈ Finset.range n, (x : ℝ) ^ 2) +
          (h ^ 5 / 3 + h ^ 4 / α) * (∑ x ∈ Finset.range n, (x : ℝ)) +
          (n : ℝ) * (2 * h ^ 5 / 15 + 2 * h ^ 4 / (3 * α) + h ^ 3 / α ^ 2) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hsum, sum_range_cast_sq, sum_range_cast_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; dsimp [h]; field_simp; ring
  · intro k hk x hx y _
    rw [exactRobinState_apply, discreteRobinState_eq_on_Icc hx₀ hk α g q b ⟨hx.1.le, hx.2.le⟩ y]
    dsimp [gk, h]; rw [gridNode_def]; push_cast; field_simp; ring

/-- First-order $L^2(\Omega)$ state and derivative error bounds for the Robin system
$(S_\alpha^h)$. -/
theorem hNorm_exactRobinState_sub_discreteRobinState_le {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hn : 0 < n) (g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - discreteRobinState x₀ n α g q b p) ≤
        c1Robin x₀ y₀ α g * meshStep x₀ n ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
        partialX (discreteRobinState x₀ n α g q b) p) = c1Tilde x₀ y₀ g * meshStep x₀ n ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
        partialX (discreteRobinState x₀ n α g q b) p) ≤ c1Tilde x₀ y₀ g * meshStep x₀ n := by
  have hh : 0 ≤ meshStep x₀ n := (meshStep_pos hx₀ hn).le
  refine ⟨?_, ?_⟩
  · apply hNorm_le_of_sq_le (by rw [c1Robin_def]; positivity)
    rw [hNorm_sq_exactRobinState_sub_discreteRobinState hx₀ hy₀ hα.ne' hn]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hf1 : 1 / 12 + 1 / (24 * (n : ℝ)) + 1 / (120 * (n : ℝ) ^ 2) ≤ 2 / 15 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 24)
          (by linarith : 24 ≤ 24 * (n : ℝ)),
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 120)
          (by nlinarith : 120 ≤ 120 * (n : ℝ) ^ 2)]
    have hf2 : 1 / 2 + 1 / (6 * (n : ℝ)) ≤ 2 / 3 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6)
        (by linarith : 6 ≤ 6 * (n : ℝ))]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hf1 (by positivity))
      (mul_le_mul_of_nonneg_left hf2 (by positivity))) le_rfl) (by positivity)).trans_eq ?_
    rw [c1Robin_def, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity), meshStep_def]
    have hα0 : α ≠ 0 := hα.ne'; have hx0' : x₀ ≠ 0 := hx₀.ne'; field_simp
  · have hd : (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
          partialX (discreteRobinState x₀ n α g q b) p) =
        fun p ↦ partialX (exactState x₀ g q b) p - partialX (discreteState x₀ n g q b) p := by
      ext p
      have hfun : (fun x ↦ discreteRobinState x₀ n α g q b (x, p.2)) =
          fun x ↦ discreteState x₀ n g q b (x, p.2) +
            ((g * x₀ - q) / α - (g * meshStep x₀ n) / α) := by
        ext x; rw [discreteRobinState_def, discreteState_def]; ring
      rw [partialX_exactRobinState, partialX_exactState, partialX_def, partialX_def, hfun,
        deriv_add_const]
    rw [hd]; exact hNorm_partialX_exactState_sub_discreteState hx₀ hy₀ hn g q b

/-- Asymptotic convergence $C_{1\alpha} \to C_1$ as $\alpha \to \infty$ for $x_0 > 0$. -/
theorem tendsto_c1Robin_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ g : ℝ) :
    Tendsto (fun α : ℝ ↦ c1Robin x₀ y₀ α g) atTop (nhds (c1 x₀ y₀ g)) := by
  have hinv1 : Tendsto (fun α : ℝ ↦ 1 / (α * x₀)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hx₀)
  have hinv2 : Tendsto (fun α : ℝ ↦ 1 / (α ^ 2 * x₀ ^ 2)) atTop (nhds 0) := by
    rw [show (fun α : ℝ ↦ 1 / (α ^ 2 * x₀ ^ 2)) = fun α ↦ (1 / (α * x₀)) ^ 2 from
      funext fun _ ↦ by ring]
    simpa using hinv1.pow 2
  have hinner : Tendsto
      (fun α : ℝ ↦ (2 / 15 : ℝ) + (2 / 3 : ℝ) * (1 / (α * x₀)) + 1 / (α ^ 2 * x₀ ^ 2))
      atTop (nhds (2 / 15)) := by
    simpa using ((tendsto_const_nhds (x := (2 / 15 : ℝ))).add
      ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul hinv1)).add hinv2
  have hrad : Tendsto
      (fun α : ℝ ↦ x₀ * y₀ * (2 / 15 + (2 / 3) * (1 / (α * x₀)) + 1 / (α ^ 2 * x₀ ^ 2)))
      atTop (nhds ((2 / 15) * x₀ * y₀)) := by
    convert (tendsto_const_nhds (x := x₀ * y₀)).mul hinner using 2; ring
  rw [funext fun α ↦ c1Robin_def x₀ y₀ α g, c1_def, mul_comm x₀ |g|]
  exact (tendsto_const_nhds (x := |g| * x₀)).mul hrad.sqrt

end Papers.arxiv_2603_11313
