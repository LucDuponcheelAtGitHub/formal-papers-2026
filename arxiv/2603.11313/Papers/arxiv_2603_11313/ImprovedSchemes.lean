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
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Improved Three-Point Boundary Schemes and Second-Order Convergence

This module formalizes the modified discrete systems $(\widetilde{S}^h)$ and
$(\widetilde{S}_\alpha^h)$ obtained via three-point backward Neumann and three-point forward Robin
finite-difference boundary approximations on $\Omega = (0, x_0) \times (0, y_0)$, the ghost-point
elimination equivalence, nodal exactness of $\widetilde{u}^h$ and $\widetilde{u}_\alpha^h$, exact
second-order $L^2(\Omega)$ state error and first-order derivative error identities, and concrete
counterexamples for $g < 0$ against the unguarded signed constants under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_11313.threePoint_backward_neumann_iff`,
  `threePoint_forward_robin_iff`, `ghostPoint_neumann_iff`: algebraic equivalence of the
  three-point boundary discretizations, the ghost-point formulation, and the modified two-point
  boundary equations.
* `Papers.arxiv_2603_11313.dirichletMatrix_mulVec_improved_iff`,
  `robinMatrix_mulVec_improved_iff`, `improvedState_gridNode`,
  `tendsto_improvedRobinState_atTop`: unique nodal solutions of $(\widetilde{S}^h)$ and
  $(\widetilde{S}_\alpha^h)$, nodal exactness, and $\widetilde{u}_\alpha^h \to \widetilde{u}^h$
  as $\alpha \to \infty$.
* `Papers.arxiv_2603_11313.exactState_sub_improvedState_on_Icc`,
  `exactRobinState_sub_improvedRobinState`: factored cellwise error profile
  $E_i(x) = -\frac{g}{2}(x - i h)(x - (i - 1) h)$ and pointwise coincidence $E_{\alpha, i} = E_i$.
* `Papers.arxiv_2603_11313.d1Corr`, `d1TildeCorr`, `d2Corr`, `d2TildeCorr`,
  `hNorm_exactState_sub_improvedState_eq`, `hNorm_exactRobinState_sub_improvedRobinState_eq`:
  exact second-order state error and first-order derivative error formulas and bounds.
* `Papers.arxiv_2603_11313.d1Stated`, `d1TildeStated`, `d2Stated`, `d2TildeStated`,
  `hNorm_improved_le_stated_of_nonneg_g`, `not_hNorm_improved_le_stated_of_neg_g`: literal signed
  constants, validity for $g \ge 0$, and concrete counterexamples at $g = -1$.

## Source correspondence

* `arXiv:2603.11313v1`, Section 7: Equations (91)–(113), Lemma 21, and Lemma 22.

## Formalization notes

In Section 7 (Lemma 21 and Lemma 22), taking square roots of
$g^2$ yields $|g|$ rather than $g$ in $D_1, \widetilde{D}_1, D_2, \widetilde{D}_2$; both the
literal signed constants (`d1Stated`, `d1TildeStated`, `d2Stated`, `d2TildeStated`, refuted at
$g = -1$ in `not_hNorm_improved_le_stated_of_neg_g`) and the repaired non-negative constants
(`d1Corr`, `d1TildeCorr`, `d2Corr`, `d2TildeCorr`) are formalized here. Additionally,
`dirichletMatrix_mulVec_improved_iff` explicitly assumes `2 ≤ n`, which is implicitly required by
the tridiagonal system $(A, \widetilde{T}^h)$ and the three-point backward Neumann stencil. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Three-point boundary stencil eliminations and ghost-point equivalence -/

/-- Three-point backward Neumann elimination: combined with the centered interior equation at
$x_n$, the three-point backward flux condition is equivalent to
$-u_n + u_{n+1} = -q h + g h^2 / 2$. -/
theorem threePoint_backward_neumann_iff {g q h uNM1 uN uNP1 : ℝ}
    (hint : -g * h ^ 2 = uNP1 - 2 * uN + uNM1) :
    3 * uNP1 - 4 * uN + uNM1 = -2 * q * h ↔ -uN + uNP1 = -q * h + g * h ^ 2 / 2 := by
  constructor <;> intro hbc <;> linarith

/-- Three-point forward Robin elimination: combined with the centered interior equation at $x_2$,
the three-point forward Robin condition is equivalent to
$-(1 + \alpha h) u_1 + u_2 = -\alpha h b - g h^2 / 2$ whenever $h \neq 0$. -/
theorem threePoint_forward_robin_iff {α g b h u1 u2 u3 : ℝ} (hh : h ≠ 0)
    (hint : u3 - 2 * u2 + u1 = -g * h ^ 2) :
    (-3 * u1 + 4 * u2 - u3) / (2 * h) = α * (u1 - b) ↔
      -(1 + α * h) * u1 + u2 = -α * h * b - g * h ^ 2 / 2 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  rw [div_eq_iff h2h]
  constructor <;> intro hbc <;> linarith

/-- Ghost-point equivalence for the modified Neumann boundary condition: introducing a ghost value
$u_{n+2}$ satisfying the centered PDE stencil at $x_{n+1}$ and centered flux
$(u_{n+2} - u_n) / (2 h) = -q$ is equivalent to $-u_n + u_{n+1} = -q h + g h^2 / 2$. -/
theorem ghostPoint_neumann_iff {h g q uN uNP1 : ℝ} (hh : h ≠ 0) :
    (∃ uGhost : ℝ, -g * h ^ 2 = uGhost - 2 * uNP1 + uN ∧ (uGhost - uN) / (2 * h) = -q) ↔
      -uN + uNP1 = -q * h + g * h ^ 2 / 2 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  constructor
  · rintro ⟨uGhost, hpde, hflux⟩
    linarith [(div_eq_iff h2h).mp hflux]
  · intro hmod
    refine ⟨uN - 2 * q * h, by linarith, ?_⟩
    rw [div_eq_iff h2h]; ring

/-! ### Unique solutions of $(\widetilde{S}^h)$, $(\widetilde{S}_\alpha^h)$, and nodal exactness -/

private theorem nat_cast_sub_one' {k : ℕ} (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  rw [Nat.cast_sub hk, Nat.cast_one]

private theorem dirichlet_row_eval {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ) (r : Fin n) :
    (dirichletMatrix n).mulVec w r =
      if hr : r.1 + 1 = n then w r - w ⟨n - 2, by omega⟩
      else if hr0 : r.1 = 0 then -2 * w r + w ⟨1, by omega⟩
      else w ⟨r.1 - 1, by omega⟩ - 2 * w r + w ⟨r.1 + 1, by omega⟩ := by
  have hr_lt := r.2
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hr hr0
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
  · have hrow : ∀ c : Fin n, dirichletMatrix n r c * w c =
        (if c = ⟨r.1 - 1, by omega⟩ then w c else 0) + (if c = r then -2 * w c else 0) +
          (if c = ⟨r.1 + 1, by omega⟩ then w c else 0) := fun c ↦ by
      have := c.2; rw [dirichletMatrix_apply]; simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

private theorem dirichlet_mulVec_inj {n : ℕ} (hn : 2 ≤ n) {u v : Fin n → ℝ}
    (huv : (dirichletMatrix n).mulVec u = (dirichletMatrix n).mulVec v) : u = v := by
  let d : Fin n → ℝ := fun r ↦ u r - v r
  have hd : ∀ r : Fin n, (dirichletMatrix n).mulVec d r = 0 := fun r ↦ by
    have hr := congrFun huv r
    simp only [Matrix.mulVec, dotProduct] at hr ⊢
    have hsub : (∑ x : Fin n, dirichletMatrix n r x * d x) =
        (∑ x : Fin n, dirichletMatrix n r x * u x) -
          (∑ x : Fin n, dirichletMatrix n r x * v x) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp [d]; ring
    rw [hsub, hr, sub_self]
  have hdiff : ∀ m : ℕ, ∀ j : ℕ, (hj : j + 1 < n) → n - 2 - j = m →
      d ⟨j + 1, hj⟩ = d ⟨j, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro j hj hm
      have hjn : j = n - 2 := by omega
      subst hjn
      have hlast := hd ⟨n - 1, by omega⟩
      rw [dirichlet_row_eval hn] at hlast
      simp only [show (n - 1) + 1 = n by omega, ↓reduceDIte] at hlast
      have hidx : (⟨n - 2 + 1, hj⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; linarith
    | succ m ih =>
      intro j hj hm
      have hj2 : j + 2 < n := by omega
      have hnext := ih (j + 1) hj2 (by omega)
      have hmid := hd ⟨j + 1, hj⟩
      rw [dirichlet_row_eval hn] at hmid
      simp only [show j + 1 + 1 ≠ n by omega, show j + 1 ≠ 0 by omega, ↓reduceDIte] at hmid
      have h1 : (⟨j + 1 - 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext rfl
      have h2 : (⟨j + 1 + 1, by omega⟩ : Fin n) = ⟨j + 2, hj2⟩ := Fin.ext rfl
      rw [h1, h2] at hmid; linarith
  have hd0 : d ⟨0, by omega⟩ = 0 := by
    have h0 := hd ⟨0, by omega⟩
    rw [dirichlet_row_eval hn] at h0
    simp only [show 0 + 1 ≠ n by omega, ↓reduceDIte] at h0
    have h10 := hdiff (n - 2) 0 (by omega) (by omega)
    linarith
  have hall : ∀ k : ℕ, (hk : k < n) → d ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hd0
    | succ k ih =>
      intro hk
      rw [hdiff (n - 2 - k) k hk rfl, ih (by omega)]
  ext r; exact sub_eq_zero.mp (hall r.1 r.2)

private theorem robin_row_eval {n : ℕ} (hn : 0 < n) (α h : ℝ)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    (robinMatrix n α h).mulVec w r =
      if hr0 : r.1 = 0 then -(1 + α * h) * w r + w ⟨1, by omega⟩
      else if hrn : r.1 = n then -w ⟨n - 1, by omega⟩ + w r
      else w ⟨r.1 - 1, by omega⟩ - 2 * w r + w ⟨r.1 + 1, by omega⟩ := by
  have hr_lt := r.2
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hr0 hrn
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
  · have hrow : ∀ c : Fin (n + 1), robinMatrix n α h r c * w c =
        (if c = ⟨r.1 - 1, by omega⟩ then w c else 0) + (if c = r then -2 * w c else 0) +
          (if c = ⟨r.1 + 1, by omega⟩ then w c else 0) := fun c ↦ by
      have := c.2; rw [robinMatrix_apply]; simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrow]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

private theorem robin_mulVec_inj {n : ℕ} (hn : 0 < n) {α h : ℝ} (hα : α ≠ 0) (hh : h ≠ 0)
    {u v : Fin (n + 1) → ℝ}
    (huv : (robinMatrix n α h).mulVec u = (robinMatrix n α h).mulVec v) : u = v := by
  let d : Fin (n + 1) → ℝ := fun r ↦ u r - v r
  have hd : ∀ r : Fin (n + 1), (robinMatrix n α h).mulVec d r = 0 := fun r ↦ by
    have hr := congrFun huv r
    simp only [Matrix.mulVec, dotProduct] at hr ⊢
    have hsub : (∑ x : Fin (n + 1), robinMatrix n α h r x * d x) =
        (∑ x : Fin (n + 1), robinMatrix n α h r x * u x) -
          (∑ x : Fin (n + 1), robinMatrix n α h r x * v x) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp [d]; ring
    rw [hsub, hr, sub_self]
  have hdiff : ∀ m : ℕ, ∀ j : ℕ, (hj : j < n) → n - 1 - j = m →
      d ⟨j + 1, by omega⟩ = d ⟨j, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro j hj hm
      have hjn : j = n - 1 := by omega
      subst hjn
      have hlast := hd ⟨n, by omega⟩
      rw [robin_row_eval hn] at hlast
      simp only [show n ≠ 0 by omega, ↓reduceDIte] at hlast
      have hidx : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; linarith
    | succ m ih =>
      intro j hj hm
      have hj1 : j + 1 < n := by omega
      have hnext := ih (j + 1) hj1 (by omega)
      have hmid := hd ⟨j + 1, by omega⟩
      rw [robin_row_eval hn] at hmid
      simp only [show j + 1 ≠ 0 by omega, show j + 1 ≠ n by omega, ↓reduceDIte] at hmid
      have h1 : (⟨j + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext rfl
      rw [h1] at hmid; linarith
  have hd0 : d ⟨0, by omega⟩ = 0 := by
    have h0 := hd ⟨0, by omega⟩
    rw [robin_row_eval hn] at h0
    simp only [↓reduceDIte] at h0
    have h10 := hdiff (n - 1) 0 hn (by omega)
    have hprod : α * h * d ⟨0, by omega⟩ = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hα hh)
  have hall : ∀ k : ℕ, (hk : k < n + 1) → d ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hd0
    | succ k ih =>
      intro hk
      rw [hdiff (n - 1 - k) k (by omega) rfl, ih (by omega)]
  ext r; exact sub_eq_zero.mp (hall r.1 r.2)

/-- Stencil verification and unique nodal solution of the improved system $(\widetilde{S}^h)$:
$A w = \widetilde{T}^h$ if and only if $w_r = \widetilde{u}^h_{r+2}$ for $n \ge 2$. -/
theorem dirichletMatrix_mulVec_improved_iff {x₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) (g q b : ℝ)
    (w : Fin n → ℝ) :
    improvedNodeVal x₀ n g q b 0 = b ∧
      (∀ k : ℕ, improvedNodeVal x₀ n g q b (k + 2) - 2 * improvedNodeVal x₀ n g q b (k + 1) +
        improvedNodeVal x₀ n g q b k = -g * meshStep x₀ n ^ 2) ∧
      (3 * improvedNodeVal x₀ n g q b n - 4 * improvedNodeVal x₀ n g q b (n - 1) +
        improvedNodeVal x₀ n g q b (n - 2) = -2 * q * meshStep x₀ n) ∧
      ((dirichletMatrix n).mulVec w = improvedDirichletRHS x₀ n g q b ↔
        w = fun r ↦ improvedNodeVal x₀ n g q b (r.1 + 1)) := by
  have hb : improvedNodeVal x₀ n g q b 0 = b := by simp [improvedNodeVal_def]
  have hint : ∀ k : ℕ, improvedNodeVal x₀ n g q b (k + 2) -
      2 * improvedNodeVal x₀ n g q b (k + 1) + improvedNodeVal x₀ n g q b k =
        -g * meshStep x₀ n ^ 2 := fun k ↦ by simp only [improvedNodeVal_def]; push_cast; ring
  have hmod : -improvedNodeVal x₀ n g q b (n - 1) + improvedNodeVal x₀ n g q b n =
      -q * meshStep x₀ n + g * meshStep x₀ n ^ 2 / 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [improvedNodeVal_def, improvedNodeVal_def, nat_cast_sub_one' (by omega), meshStep_def]
    field_simp; ring
  have h3pt : 3 * improvedNodeVal x₀ n g q b n - 4 * improvedNodeVal x₀ n g q b (n - 1) +
      improvedNodeVal x₀ n g q b (n - 2) = -2 * q * meshStep x₀ n := by
    have hi := hint (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hi
    exact (threePoint_backward_neumann_iff hi.symm).mpr hmod
  have hsol : (dirichletMatrix n).mulVec (fun r ↦ improvedNodeVal x₀ n g q b (r.1 + 1)) =
      improvedDirichletRHS x₀ n g q b := by
    ext r; rw [dirichlet_row_eval hn, improvedDirichletRHS_apply]
    by_cases hr : r.1 + 1 = n
    · simp only [hr, show r.1 ≠ 0 by omega, ↓reduceDIte, ↓reduceIte,
        show n - 2 + 1 = n - 1 by omega]; linarith
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceDIte, ↓reduceIte]; have h0 := hint 0; rw [hb] at h0; linarith
      · simp only [hr0, ↓reduceDIte, ↓reduceIte, show r.1 - 1 + 1 = r.1 by omega]
        linarith [hint r.1]
  exact ⟨hb, hint, h3pt, ⟨fun hw ↦ dirichlet_mulVec_inj hn (hw.trans hsol.symm), fun h ↦ h ▸ hsol⟩⟩

/-- Stencil verification and unique nodal solution of the improved Robin system
$(\widetilde{S}_\alpha^h)$: $A_\alpha w = \widetilde{T}_\alpha^h$ if and only if
$w_r = \widetilde{u}^h_{\alpha, r+1}$ for $n \ge 1$, $x_0 > 0$, and $\alpha \neq 0$. -/
theorem robinMatrix_mulVec_improved_iff {x₀ : ℝ} {n : ℕ} {α : ℝ} (hx₀ : 0 < x₀) (hn : 0 < n)
    (hα : α ≠ 0) (g q b : ℝ) (w : Fin (n + 1) → ℝ) :
    (∀ k : ℕ, improvedRobinNodeVal x₀ n α g q b (k + 2) -
        2 * improvedRobinNodeVal x₀ n α g q b (k + 1) +
        improvedRobinNodeVal x₀ n α g q b k = -g * meshStep x₀ n ^ 2) ∧
      ((-3 * improvedRobinNodeVal x₀ n α g q b 0 + 4 * improvedRobinNodeVal x₀ n α g q b 1 -
        improvedRobinNodeVal x₀ n α g q b 2) / (2 * meshStep x₀ n) =
        α * (improvedRobinNodeVal x₀ n α g q b 0 - b)) ∧
      (2 ≤ n → 3 * improvedRobinNodeVal x₀ n α g q b n -
        4 * improvedRobinNodeVal x₀ n α g q b (n - 1) +
        improvedRobinNodeVal x₀ n α g q b (n - 2) = -2 * q * meshStep x₀ n) ∧
      ((robinMatrix n α (meshStep x₀ n)).mulVec w = improvedRobinRHS x₀ n α g q b ↔
        w = fun r ↦ improvedRobinNodeVal x₀ n α g q b r.1) := by
  have hh : meshStep x₀ n ≠ 0 := (meshStep_pos hx₀ hn).ne'
  have hint : ∀ k : ℕ, improvedRobinNodeVal x₀ n α g q b (k + 2) -
      2 * improvedRobinNodeVal x₀ n α g q b (k + 1) + improvedRobinNodeVal x₀ n α g q b k =
        -g * meshStep x₀ n ^ 2 := fun k ↦ by simp only [improvedRobinNodeVal_def]; push_cast; ring
  have hrob_mod : -(1 + α * meshStep x₀ n) * improvedRobinNodeVal x₀ n α g q b 0 +
      improvedRobinNodeVal x₀ n α g q b 1 =
        -α * meshStep x₀ n * b - g * meshStep x₀ n ^ 2 / 2 := by
    simp only [improvedRobinNodeVal_def]; push_cast; field_simp; ring
  have hrob_3pt : (-3 * improvedRobinNodeVal x₀ n α g q b 0 +
      4 * improvedRobinNodeVal x₀ n α g q b 1 - improvedRobinNodeVal x₀ n α g q b 2) /
        (2 * meshStep x₀ n) = α * (improvedRobinNodeVal x₀ n α g q b 0 - b) :=
    (threePoint_forward_robin_iff hh (hint 0)).mpr hrob_mod
  have hneu_mod : -improvedRobinNodeVal x₀ n α g q b (n - 1) +
      improvedRobinNodeVal x₀ n α g q b n =
        -q * meshStep x₀ n + g * meshStep x₀ n ^ 2 / 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [improvedRobinNodeVal_def, improvedRobinNodeVal_def, nat_cast_sub_one' hn, meshStep_def]
    field_simp; ring
  have hneu_3pt : 2 ≤ n → 3 * improvedRobinNodeVal x₀ n α g q b n -
      4 * improvedRobinNodeVal x₀ n α g q b (n - 1) +
      improvedRobinNodeVal x₀ n α g q b (n - 2) = -2 * q * meshStep x₀ n := fun hn2 ↦ by
    have hi := hint (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hi
    exact (threePoint_backward_neumann_iff hi.symm).mpr hneu_mod
  have hsol : (robinMatrix n α (meshStep x₀ n)).mulVec
      (fun r ↦ improvedRobinNodeVal x₀ n α g q b r.1) = improvedRobinRHS x₀ n α g q b := by
    ext r; rw [robin_row_eval hn, improvedRobinRHS_apply]
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceDIte, ↓reduceIte]; linarith
    · simp only [hr0, ↓reduceDIte, ↓reduceIte]
      by_cases hrn : r.1 = n
      · simp only [hrn, ↓reduceDIte, ↓reduceIte]; linarith
      · simp only [hrn, ↓reduceDIte, ↓reduceIte]
        have hk := hint (r.1 - 1)
        rw [show r.1 - 1 + 2 = r.1 + 1 by omega, show r.1 - 1 + 1 = r.1 by omega] at hk; linarith
  exact ⟨hint, hrob_3pt, hneu_3pt,
    ⟨fun hw ↦ robin_mulVec_inj hn hα hh (hw.trans hsol.symm), fun h ↦ h ▸ hsol⟩⟩

/-- Nodal interpolation and nodal exactness for `improvedState` and `improvedRobinState`: at every
grid node $x_{k+1}$ ($0 \le k \le n$), $\widetilde{u}^h$ and $\widetilde{u}_\alpha^h$ equal their
nodal vectors and coincide with $u$ and $u_\alpha$. -/
theorem improvedState_gridNode {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n) (hk : k ≤ n)
    (α g q b y : ℝ) :
    improvedState x₀ n g q b (gridNode x₀ n k, y) = improvedNodeVal x₀ n g q b k ∧
      improvedState x₀ n g q b (gridNode x₀ n k, y) = exactState x₀ g q b (gridNode x₀ n k, y) ∧
      improvedRobinState x₀ n α g q b (gridNode x₀ n k, y) =
        improvedRobinNodeVal x₀ n α g q b k ∧
      improvedRobinState x₀ n α g q b (gridNode x₀ n k, y) =
        exactRobinState x₀ α g q b (gridNode x₀ n k, y) := by
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have himp : improvedState x₀ n g q b (gridNode x₀ n k, y) = improvedNodeVal x₀ n g q b k := by
    rcases lt_or_eq_of_le hk with hlt | hkeq
    · have hmem : gridNode x₀ n k ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1)) :=
        ⟨le_rfl, by
          rw [gridNode_def, gridNode_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le⟩
      rw [improvedState_eq_on_Icc hx₀ hlt g q b hmem y, gridNode_def, improvedNodeVal_def]
      push_cast; ring
    · subst k
      have hm : n - 1 < n := by omega
      have hsub : n - 1 + 1 = n := by omega
      have hmem : gridNode x₀ n n ∈ Icc (gridNode x₀ n (n - 1)) (gridNode x₀ n (n - 1 + 1)) := by
        rw [hsub]
        exact ⟨by
          rw [gridNode_def, gridNode_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 ≤ n)) hh.le,
          le_rfl⟩
      rw [improvedState_eq_on_Icc hx₀ hm g q b hmem y, hsub, gridNode_def, improvedNodeVal_def]
      push_cast; ring
  have hex : improvedState x₀ n g q b (gridNode x₀ n k, y) =
      exactState x₀ g q b (gridNode x₀ n k, y) := by
    rw [himp, improvedNodeVal_def, exactState_apply, gridNode_def]; ring
  have hrel : improvedRobinState x₀ n α g q b (gridNode x₀ n k, y) =
      improvedState x₀ n g q b (gridNode x₀ n k, y) + (g * x₀ - q) / α := by
    rw [improvedRobinState_def, improvedState_def]; ring
  refine ⟨himp, hex, ?_, ?_⟩
  · rw [hrel, himp, improvedNodeVal_def, improvedRobinNodeVal_def]; ring
  · rw [hrel, hex, exactRobinState_apply, exactState_apply]; ring

/-- Pointwise convergence $\widetilde{u}_\alpha^h(p) \to \widetilde{u}^h(p)$ as
$\alpha \to \infty$. -/
theorem tendsto_improvedRobinState_atTop (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun α : ℝ ↦ improvedRobinState x₀ n α g q b p) atTop
      (nhds (improvedState x₀ n g q b p)) := by
  have heq : (fun α : ℝ ↦ improvedRobinState x₀ n α g q b p) =
      fun α : ℝ ↦ improvedState x₀ n g q b p + (g * x₀ - q) / α := by
    ext α; rw [improvedRobinState_def, improvedState_def]; ring
  have hid : Tendsto (fun α : ℝ ↦ α) atTop atTop := tendsto_id
  rw [heq]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hid)

/-! ### Second-order $L^2(\Omega)$ accuracy and sign counterexamples -/

/-- Factored cellwise interpolation error
$u(x, y) - \widetilde{u}^h(x, y) = -\frac{g}{2}(x - (k + 1) h)(x - k h)$ on $[k h, (k + 1) h]$. -/
theorem exactState_sub_improvedState_on_Icc {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (g q b : ℝ) {x : ℝ} (hx : x ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    exactState x₀ g q b (x, y) - improvedState x₀ n g q b (x, y) =
      -(g / 2) * (x - gridNode x₀ n (k + 1)) * (x - gridNode x₀ n k) := by
  rw [exactState_apply, improvedState_eq_on_Icc hx₀ hk g q b hx y, gridNode_def, gridNode_def]
  push_cast; ring

/-- Exact pointwise coincidence $u_\alpha - \widetilde{u}_\alpha^h = u - \widetilde{u}^h$. -/
theorem exactRobinState_sub_improvedRobinState (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (p : ℝ × ℝ) :
    exactRobinState x₀ α g q b p - improvedRobinState x₀ n α g q b p =
      exactState x₀ g q b p - improvedState x₀ n g q b p := by
  rw [exactRobinState_def, improvedRobinState_def, exactState_def, improvedState_def]; ring

/-- Literal signed constant $D_1 = \sqrt{x_0 y_0 / 120}\, g$. -/
@[nolint defsWithUnderscore]
noncomputable def d1Stated (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 120) * g
/-- Unfolding equation for `d1Stated`. -/
theorem d1Stated_def (x₀ y₀ g : ℝ) : d1Stated x₀ y₀ g = Real.sqrt (x₀ * y₀ / 120) * g := by rfl

/-- Literal signed derivative constant $\widetilde{D}_1 = \sqrt{x_0 y_0 / 12}\, g$. -/
@[nolint defsWithUnderscore]
noncomputable def d1TildeStated (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 12) * g
/-- Unfolding equation for `d1TildeStated`. -/
theorem d1TildeStated_def (x₀ y₀ g : ℝ) :
    d1TildeStated x₀ y₀ g = Real.sqrt (x₀ * y₀ / 12) * g := by rfl

/-- Literal signed Robin constant $D_2 = \sqrt{x_0 y_0 / 120}\, g$. -/
@[nolint defsWithUnderscore]
noncomputable def d2Stated (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 120) * g
/-- Unfolding equation for `d2Stated`. -/
theorem d2Stated_def (x₀ y₀ g : ℝ) : d2Stated x₀ y₀ g = Real.sqrt (x₀ * y₀ / 120) * g := by rfl

/-- Literal signed Robin derivative constant $\widetilde{D}_2 = \sqrt{x_0 y_0 / 12}\, g$. -/
@[nolint defsWithUnderscore]
noncomputable def d2TildeStated (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 12) * g
/-- Unfolding equation for `d2TildeStated`. -/
theorem d2TildeStated_def (x₀ y₀ g : ℝ) :
    d2TildeStated x₀ y₀ g = Real.sqrt (x₀ * y₀ / 12) * g := by rfl

/-- Non-negative second-order state error constant $D_1 = \sqrt{x_0 y_0 / 120}\, |g|$. -/
@[nolint defsWithUnderscore]
noncomputable def d1Corr (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 120) * |g|
/-- Unfolding equation for `d1Corr`. -/
theorem d1Corr_def (x₀ y₀ g : ℝ) : d1Corr x₀ y₀ g = Real.sqrt (x₀ * y₀ / 120) * |g| := by rfl

/-- Non-negative derivative error constant $\widetilde{D}_1 = \sqrt{x_0 y_0 / 12}\, |g|$. -/
@[nolint defsWithUnderscore]
noncomputable def d1TildeCorr (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 12) * |g|
/-- Unfolding equation for `d1TildeCorr`. -/
theorem d1TildeCorr_def (x₀ y₀ g : ℝ) :
    d1TildeCorr x₀ y₀ g = Real.sqrt (x₀ * y₀ / 12) * |g| := by rfl

/-- Non-negative second-order Robin state error constant $D_2 = \sqrt{x_0 y_0 / 120}\, |g|$. -/
@[nolint defsWithUnderscore]
noncomputable def d2Corr (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 120) * |g|
/-- Unfolding equation for `d2Corr`. -/
theorem d2Corr_def (x₀ y₀ g : ℝ) : d2Corr x₀ y₀ g = Real.sqrt (x₀ * y₀ / 120) * |g| := by rfl

/-- Non-negative Robin derivative error constant $\widetilde{D}_2 = \sqrt{x_0 y_0 / 12}\, |g|$. -/
@[nolint defsWithUnderscore]
noncomputable def d2TildeCorr (x₀ y₀ g : ℝ) : ℝ := Real.sqrt (x₀ * y₀ / 12) * |g|
/-- Unfolding equation for `d2TildeCorr`. -/
theorem d2TildeCorr_def (x₀ y₀ g : ℝ) :
    d2TildeCorr x₀ y₀ g = Real.sqrt (x₀ * y₀ / 12) * |g| := by rfl

private theorem partialX_exactState' (x₀ g q b : ℝ) (p : ℝ × ℝ) :
    partialX (exactState x₀ g q b) p = -g * p.1 + (g * x₀ - q) := by
  rw [partialX_def]
  have hd : HasDerivAt (fun x : ℝ ↦ exactState x₀ g q b (x, p.2))
      ((-(1 / 2) * g) * (2 * p.1 ^ 1 * 1) + (g * x₀ - q) * 1 + 0) p.1 := by
    have hf : (fun x : ℝ ↦ exactState x₀ g q b (x, p.2)) =
        fun x ↦ (-(1 / 2) * g) * x ^ 2 + (g * x₀ - q) * x + b := by ext x; rw [exactState_apply]
    rw [hf]
    exact ((((hasDerivAt_id p.1).pow 2).const_mul (-(1 / 2) * g)).add
      ((hasDerivAt_id p.1).const_mul (g * x₀ - q))).add (hasDerivAt_const p.1 b)
  convert hd.deriv using 1; ring

private theorem partialX_exactRobinState' (x₀ α g q b : ℝ) (p : ℝ × ℝ) :
    partialX (exactRobinState x₀ α g q b) p = -g * p.1 + (g * x₀ - q) := by
  rw [partialX_def]
  have hf : (fun x : ℝ ↦ exactRobinState x₀ α g q b (x, p.2)) =
      fun x ↦ exactState x₀ g q b (x, p.2) + (g * x₀ - q) / α := by
    ext x; rw [exactRobinState_apply, exactState_apply]; ring
  rw [hf, deriv_add_const, ← partialX_def, partialX_exactState']

/-- Exact second-order state error $\|u - \widetilde{u}^h\|_H = D_1 h^2$ and first-order derivative
error $\|\partial_x u - \partial_x \widetilde{u}^h\|_H = \widetilde{D}_1 h$. -/
theorem hNorm_exactState_sub_improvedState_eq {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hn : 0 < n) (g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - improvedState x₀ n g q b p) =
        d1Corr x₀ y₀ g * meshStep x₀ n ^ 2 ∧
      hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - improvedState x₀ n g q b p) ≤
        d1Corr x₀ y₀ g * meshStep x₀ n ^ 2 ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
        partialX (improvedState x₀ n g q b) p) = d1TildeCorr x₀ y₀ g * meshStep x₀ n ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
        partialX (improvedState x₀ n g q b) p) ≤ d1TildeCorr x₀ y₀ g * meshStep x₀ n := by
  have hh : 0 ≤ meshStep x₀ n := (meshStep_pos hx₀ hn).le
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let h := meshStep x₀ n
  have heq1 : hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - improvedState x₀ n g q b p) =
      d1Corr x₀ y₀ g * h ^ 2 := by
    refine (sq_eq_sq₀ (hNorm_nonneg _ _ _) (by rw [d1Corr_def]; positivity)).mp ?_
    let gk : ℕ → ℝ → ℝ := fun k x ↦
      0 + (g * h / 2) * (x - gridNode x₀ n k) + (-g / 2) * (x - gridNode x₀ n k) ^ 2
    rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ gk (fun k _ ↦ by dsimp [gk]; fun_prop)]
    · have hint : ∀ k ∈ Finset.range n,
          (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (gk k x) ^ 2) =
            (g ^ 2 / 120) * h ^ 5 := fun k _ ↦ by
        have hnode : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
          rw [gridNode_def, gridNode_def]; push_cast; ring
        rw [hnode]; dsimp [gk]; rw [integral_quadratic_sq_shift]; ring
      rw [Finset.sum_congr rfl hint, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        d1Corr_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      dsimp [h]; rw [meshStep_def]; field_simp
    · intro k hk x hx y _
      rw [exactState_sub_improvedState_on_Icc hx₀ hk g q b ⟨hx.1.le, hx.2.le⟩ y]
      dsimp [gk, h]; rw [gridNode_def, gridNode_def]; push_cast; ring
  have heq2 : hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
      partialX (improvedState x₀ n g q b) p) = d1TildeCorr x₀ y₀ g * h := by
    refine (sq_eq_sq₀ (hNorm_nonneg _ _ _) (by rw [d1TildeCorr_def]; positivity)).mp ?_
    let fk : ℕ → ℝ → ℝ := fun k x ↦
      (g * h / 2) + (-g) * (x - gridNode x₀ n k) + 0 * (x - gridNode x₀ n k) ^ 2
    rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ fk (fun k _ ↦ by dsimp [fk]; fun_prop)]
    · have hint : ∀ k ∈ Finset.range n,
          (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (fk k x) ^ 2) =
            (g ^ 2 / 12) * h ^ 3 := fun k _ ↦ by
        have hnode : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
          rw [gridNode_def, gridNode_def]; push_cast; ring
        rw [hnode]; dsimp [fk]; rw [integral_quadratic_sq_shift]; ring
      rw [Finset.sum_congr rfl hint, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        d1TildeCorr_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      dsimp [h]; rw [meshStep_def]; field_simp
    · intro k hk x hx y _
      rw [partialX_exactState', partialX_improvedState_of_mem_Ioo hx₀ hk g q b hx y]
      dsimp [fk, h]; rw [gridNode_def]; push_cast; ring
  exact ⟨heq1, heq1.le, heq2, heq2.le⟩

/-- Exact second-order Robin state error $\|u_\alpha - \widetilde{u}_\alpha^h\|_H = D_2 h^2$ and
first-order derivative error
$\|\partial_x u_\alpha - \partial_x \widetilde{u}_\alpha^h\|_H = \widetilde{D}_2 h$. -/
theorem hNorm_exactRobinState_sub_improvedRobinState_eq {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hn : 0 < n) (α g q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - improvedRobinState x₀ n α g q b p) =
        d2Corr x₀ y₀ g * meshStep x₀ n ^ 2 ∧
      hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - improvedRobinState x₀ n α g q b p) ≤
        d2Corr x₀ y₀ g * meshStep x₀ n ^ 2 ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
        partialX (improvedRobinState x₀ n α g q b) p) = d2TildeCorr x₀ y₀ g * meshStep x₀ n ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
        partialX (improvedRobinState x₀ n α g q b) p) ≤ d2TildeCorr x₀ y₀ g * meshStep x₀ n := by
  have hpt : (fun p ↦ exactRobinState x₀ α g q b p - improvedRobinState x₀ n α g q b p) =
      fun p ↦ exactState x₀ g q b p - improvedState x₀ n g q b p :=
    funext (exactRobinState_sub_improvedRobinState x₀ n α g q b)
  have hd : (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
        partialX (improvedRobinState x₀ n α g q b) p) =
      fun p ↦ partialX (exactState x₀ g q b) p - partialX (improvedState x₀ n g q b) p := by
    ext p
    have hfun : (fun x ↦ improvedRobinState x₀ n α g q b (x, p.2)) =
        fun x ↦ improvedState x₀ n g q b (x, p.2) + (g * x₀ - q) / α := by
      ext x; rw [improvedRobinState_def, improvedState_def]; ring
    rw [partialX_exactRobinState', partialX_exactState', partialX_def, partialX_def, hfun,
      deriv_add_const]
  have ⟨e1, l1, e2, l2⟩ := hNorm_exactState_sub_improvedState_eq hx₀ hy₀ hn g q b
  simp only [hpt, hd, d2Corr_def, d2TildeCorr_def, ← d1Corr_def, ← d1TildeCorr_def]
  exact ⟨e1, l1, e2, l2⟩

/-- When $g \ge 0$, the literal stated constants `d1Stated`, `d1TildeStated`, `d2Stated`, and
`d2TildeStated` coincide with `d1Corr`, `d1TildeCorr`, `d2Corr`, and `d2TildeCorr` and satisfy
the stated bounds. -/
theorem hNorm_improved_le_stated_of_nonneg_g {x₀ y₀ g : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hn : 0 < n) (hg : 0 ≤ g) (α q b : ℝ) :
    hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - improvedState x₀ n g q b p) ≤
        d1Stated x₀ y₀ g * meshStep x₀ n ^ 2 ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactState x₀ g q b) p -
        partialX (improvedState x₀ n g q b) p) ≤ d1TildeStated x₀ y₀ g * meshStep x₀ n ∧
      hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - improvedRobinState x₀ n α g q b p) ≤
        d2Stated x₀ y₀ g * meshStep x₀ n ^ 2 ∧
      hNorm x₀ y₀ (fun p ↦ partialX (exactRobinState x₀ α g q b) p -
        partialX (improvedRobinState x₀ n α g q b) p) ≤ d2TildeStated x₀ y₀ g * meshStep x₀ n := by
  have ⟨_, l1, _, l2⟩ := hNorm_exactState_sub_improvedState_eq hx₀ hy₀ hn g q b
  have ⟨_, r1, _, r2⟩ := hNorm_exactRobinState_sub_improvedRobinState_eq hx₀ hy₀ hn α g q b
  rw [d1Corr_def, abs_of_nonneg hg, ← d1Stated_def] at l1
  rw [d1TildeCorr_def, abs_of_nonneg hg, ← d1TildeStated_def] at l2
  rw [d2Corr_def, abs_of_nonneg hg, ← d2Stated_def] at r1
  rw [d2TildeCorr_def, abs_of_nonneg hg, ← d2TildeStated_def] at r2
  exact ⟨l1, l2, r1, r2⟩

/-- Concrete counterexamples at $(x_0, y_0, \alpha, n, g, q, b) = (1, 1, 1, 2, -1, 1, 1)$ showing
that the literal signed constants `d1Stated`, `d1TildeStated`, `d2Stated`, and `d2TildeStated`
fail when $g < 0$. -/
theorem not_hNorm_improved_le_stated_of_neg_g :
    ¬ (hNorm 1 1 (fun p ↦ exactState 1 (-1) 1 1 p - improvedState 1 2 (-1) 1 1 p) ≤
        d1Stated 1 1 (-1) * meshStep 1 2 ^ 2) ∧
      ¬ (hNorm 1 1 (fun p ↦ partialX (exactState 1 (-1) 1 1) p -
          partialX (improvedState 1 2 (-1) 1 1) p) ≤
        d1TildeStated 1 1 (-1) * meshStep 1 2) ∧
      ¬ (hNorm 1 1 (fun p ↦ exactRobinState 1 1 (-1) 1 1 p -
          improvedRobinState 1 2 1 (-1) 1 1 p) ≤
        d2Stated 1 1 (-1) * meshStep 1 2 ^ 2) ∧
      ¬ (hNorm 1 1 (fun p ↦ partialX (exactRobinState 1 1 (-1) 1 1) p -
          partialX (improvedRobinState 1 2 1 (-1) 1 1) p) ≤
        d2TildeStated 1 1 (-1) * meshStep 1 2) := by
  have hs120 : 0 < Real.sqrt (1 * 1 / 120) := Real.sqrt_pos.mpr (by norm_num)
  have hs12 : 0 < Real.sqrt (1 * 1 / 12) := Real.sqrt_pos.mpr (by norm_num)
  have hm : meshStep 1 2 = 1 / 2 := by rw [meshStep_def]; norm_num
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · have h0 := hNorm_nonneg 1 1 (fun p ↦ exactState 1 (-1) 1 1 p - improvedState 1 2 (-1) 1 1 p)
    rw [d1Stated_def, hm] at h1; linarith
  · have h0 := hNorm_nonneg 1 1
      (fun p ↦ partialX (exactState 1 (-1) 1 1) p - partialX (improvedState 1 2 (-1) 1 1) p)
    rw [d1TildeStated_def, hm] at h2; linarith
  · have h0 := hNorm_nonneg 1 1
      (fun p ↦ exactRobinState 1 1 (-1) 1 1 p - improvedRobinState 1 2 1 (-1) 1 1 p)
    rw [d2Stated_def, hm] at h3; linarith
  · have h0 := hNorm_nonneg 1 1 (fun p ↦ partialX (exactRobinState 1 1 (-1) 1 1) p -
      partialX (improvedRobinState 1 2 1 (-1) 1 1) p)
    rw [d2TildeStated_def, hm] at h4; linarith

end Papers.arxiv_2603_11313
