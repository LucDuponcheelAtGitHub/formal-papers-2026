module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16501.ExceptionalDeepHoles

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finset.Prod

/-!
# Exact Spectral Shells, Round Benchmark, and Measurable Splitting

This module formalizes Sections 4–5 and Appendix A (together with the validity-domain checks of
Appendix B) of Michel Planat's paper *Symmetry-Fixed Holonomies and Spectral Isolation in
Two-Cycle Photonic Geometries: A Square Parent Manifold for a Qubit and a Hexagonal Qutrit
Manifold* (`arXiv:2608.16501v1`).

## Main declarations

- `Papers.arxiv_2608_16501.squareShell1`, `Papers.arxiv_2608_16501.squareShell2`,
  `Papers.arxiv_2608_16501.squareShell3`:
  the first three momentum shells at $\tau = i$, $a_0 = (1/2, 1/2)$ of cardinalities $4, 8, 4$
  and quadratic values $1/2, 5/2, 9/2$, with gap $2\kappa^2$, susceptibility $2\pi I_2$, and
  vanishing nearest-offset sum.
- `Papers.arxiv_2608_16501.hexShell1`, `Papers.arxiv_2608_16501.hexShell2`,
  `Papers.arxiv_2608_16501.hexShell3`:
  the first three momentum shells at $\tau = \rho$, $a_0 = (1/3, 2/3)$ of cardinalities $3, 3, 6$
  and quadratic values $4/9, 16/9, 28/9$, with gap $\frac{4}{3}\kappa^2$, susceptibility
  $\frac{2\pi}{\sqrt{3}}\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, and vanishing
  nearest-offset sum.
- `Papers.arxiv_2608_16501.roundEll`, `Papers.arxiv_2608_16501.roundEigenvalue`,
  `Papers.arxiv_2608_16501.roundShellZero`, `Papers.arxiv_2608_16501.roundDegeneracy_zero`,
  `Papers.arxiv_2608_16501.minRoundEigenvalue_eq`,
  `Papers.arxiv_2608_16501.minRoundEigenvalue_zero`,
  `Papers.arxiv_2608_16501.isMaxRoundEigenvalue_iff`,
  `Papers.arxiv_2608_16501.isMaxRoundEigenvalue_zero_iff`:
  **Proposition 4.1 (`prop:round`)** for the ideal round $S^3$ benchmark (`eq:round-spectrum`),
  proving $(\ell+1)^2$ untwisted degeneracies, unique maximization at $(1/2, 1/2)$ modulo
  $\mathbb{Z}^2$ for arbitrary $\mu \in \mathbb{R}$, and for $\mu = 0$ the lowest shell $3/R^2$
  (fourfold), next shell $8/R^2$, and gap $5/R^2$.
- `Papers.arxiv_2608_16501.dualQuadForm_add_eq`,
  `Papers.arxiv_2608_16501.centroid_dualQuadForm_eq`,
  `Papers.arxiv_2608_16501.centroid_grad_zero_and_hessian`,
  `Papers.arxiv_2608_16501.dualQuadForm_branch_lt_of_sqrt_lt`,
  `Papers.arxiv_2608_16501.square_sharp_domain_iff`,
  `Papers.arxiv_2608_16501.round_sharp_domain_iff`:
  **Proposition 5.1 (`prop:splitting`)** establishing exact linear branch splitting, stationary
  centroid with Hessian $2G_\tau^{-1}$, the $Q_\tau^{1/2}$-ball isolation bound, the sharp square
  validity domain (`eq:sharp-domain`), and the sharp round-model validity domain.
- `Papers.arxiv_2608_16501.rectangular_centroid_hessian`:
  **Remark 5.2 (`rem:no-signature`)** showing that every rectangular torus $\tau = it$ ($t > 0$)
  at $(1/2, 1/2)$ has vanishing nearest-offset sum and centroid Hessian $2G_{it}^{-1}$.

## Source correspondence

- `SymmetryFixedHolonomiesarxiv.tex` (`arXiv:2608.16501v1`):
  - Section 4.1 & Appendix A: `squareShell1`,
    `squareShell2`, `squareShell3`, `hexShell1`, `hexShell2`, `hexShell3`, `square_shell_data`,
    `hex_shell_data`
  - Eq. (13) & Proposition 4.1: `roundEll`,
    `roundEigenvalue`, `roundDegeneracy_zero`, `minRoundEigenvalue_eq`,
    `minRoundEigenvalue_zero`, `isMaxRoundEigenvalue_iff`, `isMaxRoundEigenvalue_zero_iff`
  - Proposition 5.1 & Eq. (16):
    `dualQuadForm_add_eq`, `centroid_dualQuadForm_eq`, `centroid_grad_zero_and_hessian`,
    `dualQuadForm_branch_lt_of_sqrt_lt`, `square_sharp_domain_iff`, `round_sharp_domain_iff`
  - Remark 5.2: `rectangular_centroid_hessian`

## Formalization Notes

None.
-/

public section

open Complex Matrix UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Exact Shell Structure at $\tau = i$ and $\tau = \rho$ (`sec:shells`, Appendix A) -/

/-- First momentum shell at $\tau = i$, $a_0 = (1/2, 1/2)$: $\{-1, 0\}^2$. -/
def squareShell1 : Finset (Fin 2 → ℤ) :=
  {![-1, -1], ![-1, 0], ![0, -1], ![0, 0]}

lemma squareShell1_def :
    squareShell1 = {![-1, -1], ![-1, 0], ![0, -1], ![0, 0]} := by unfold squareShell1; rfl

lemma squareShell1_card : squareShell1.card = 4 := by decide

lemma mem_squareShell1_iff (k : Fin 2 → ℤ) :
    k ∈ squareShell1 ↔ (k 0 = -1 ∨ k 0 = 0) ∧ (k 1 = -1 ∨ k 1 = 0) := by
  simp only [squareShell1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h0 | h0, h1 | h1⟩ <;>
    · have hk : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
      rw [hk, h0, h1]
      simp

private lemma odd_sq_ge_nine {m : ℤ} (hm : m ≠ -1 ∧ m ≠ 0) :
    (9 : ℝ) ≤ ((2 * m + 1 : ℤ) : ℝ) ^ 2 := by
  have h1 : 3 ≤ 2 * m + 1 ∨ 2 * m + 1 ≤ -3 := by omega
  have h2 : (9 : ℤ) ≤ (2 * m + 1) ^ 2 := by rcases h1 with h | h <;> nlinarith
  exact_mod_cast h2

private lemma odd_sq_ge_one (m : ℤ) : (1 : ℝ) ≤ ((2 * m + 1 : ℤ) : ℝ) ^ 2 := by
  have h1 : 1 ≤ 2 * m + 1 ∨ 2 * m + 1 ≤ -1 := by omega
  have h2 : (1 : ℤ) ≤ (2 * m + 1) ^ 2 := by rcases h1 with h | h <;> nlinarith
  exact_mod_cast h2

private lemma odd_sq_ge_twentyfive {m : ℤ} (hm : m ≠ -2 ∧ m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1) :
    (25 : ℝ) ≤ ((2 * m + 1 : ℤ) : ℝ) ^ 2 := by
  have h1 : 5 ≤ 2 * m + 1 ∨ 2 * m + 1 ≤ -5 := by omega
  have h2 : (25 : ℤ) ≤ (2 * m + 1) ^ 2 := by rcases h1 with h | h <;> nlinarith
  exact_mod_cast h2

private lemma dualQuadForm_squareModulus_half (k : Fin 2 → ℤ) :
    dualQuadForm squareModulus (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) =
      (((2 * k 0 + 1 : ℤ) : ℝ) ^ 2 + ((2 * k 1 + 1 : ℤ) : ℝ) ^ 2) / 4 := by
  rw [dualQuadForm_squareModulus]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one]
  ring

/-- On `squareShell1`, $Q_i(k + (1/2, 1/2)) = 1/2$. -/
theorem dualQuadForm_squareShell1 {k : Fin 2 → ℤ} (hk : k ∈ squareShell1) :
    dualQuadForm squareModulus (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) = 1 / 2 := by
  rw [dualQuadForm_squareModulus_half]
  obtain ⟨h0 | h0, h1 | h1⟩ := (mem_squareShell1_iff k).mp hk <;>
    · rw [h0, h1]; norm_num

/-- Outside `squareShell1`, $Q_i(k + (1/2, 1/2)) \ge 5/2$. -/
theorem dualQuadForm_ge_five_halves_of_not_mem_squareShell1 {k : Fin 2 → ℤ}
    (hk : k ∉ squareShell1) :
    5 / 2 ≤ dualQuadForm squareModulus (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) := by
  rw [dualQuadForm_squareModulus_half]
  rw [mem_squareShell1_iff, not_and_or] at hk
  rcases hk with h0 | h1
  · push Not at h0
    have ha := odd_sq_ge_nine h0
    have hb := odd_sq_ge_one (k 1)
    linarith
  · push Not at h1
    have ha := odd_sq_ge_one (k 0)
    have hb := odd_sq_ge_nine h1
    linarith

/-- Second momentum shell at $\tau = i$, $a_0 = (1/2, 1/2)$ (cardinality $8$, value $5/2$). -/
def squareShell2 : Finset (Fin 2 → ℤ) :=
  {![-2, -1], ![-2, 0], ![1, -1], ![1, 0], ![-1, -2], ![-1, 1], ![0, -2], ![0, 1]}

lemma squareShell2_def :
    squareShell2 =
      {![-2, -1], ![-2, 0], ![1, -1], ![1, 0], ![-1, -2], ![-1, 1], ![0, -2], ![0, 1]} := by
  unfold squareShell2; rfl

lemma squareShell2_card : squareShell2.card = 8 := by decide

lemma mem_squareShell2_iff (k : Fin 2 → ℤ) :
    k ∈ squareShell2 ↔
      ((k 0 = -2 ∨ k 0 = 1) ∧ (k 1 = -1 ∨ k 1 = 0)) ∨
      ((k 0 = -1 ∨ k 0 = 0) ∧ (k 1 = -2 ∨ k 1 = 1)) := by
  simp only [squareShell2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (⟨h0 | h0, h1 | h1⟩ | ⟨h0 | h0, h1 | h1⟩) <;>
    · have hk : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
      rw [hk, h0, h1]
      simp

/-- On `squareShell2`, $Q_i(k + (1/2, 1/2)) = 5/2$. -/
theorem dualQuadForm_squareShell2 {k : Fin 2 → ℤ} (hk : k ∈ squareShell2) :
    dualQuadForm squareModulus (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) = 5 / 2 := by
  rw [dualQuadForm_squareModulus_half]
  rcases (mem_squareShell2_iff k).mp hk with ⟨h0 | h0, h1 | h1⟩ | ⟨h0 | h0, h1 | h1⟩ <;>
    · rw [h0, h1]; norm_num

/-- Outside `squareShell1 ∪ squareShell2`, $Q_i(k + (1/2, 1/2)) \ge 9/2$. -/
theorem dualQuadForm_ge_nine_halves_of_not_mem_squareShell12 {k : Fin 2 → ℤ}
    (hk : k ∉ squareShell1 ∪ squareShell2) :
    9 / 2 ≤ dualQuadForm squareModulus (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) := by
  rw [dualQuadForm_squareModulus_half]
  simp only [Finset.mem_union, mem_squareShell1_iff, mem_squareShell2_iff] at hk
  by_cases h0_in : k 0 = -1 ∨ k 0 = 0
  · have h1_out : k 1 ≠ -2 ∧ k 1 ≠ -1 ∧ k 1 ≠ 0 ∧ k 1 ≠ 1 :=
      ⟨fun h ↦ hk (Or.inr (Or.inr ⟨h0_in, Or.inl h⟩)),
       fun h ↦ hk (Or.inl ⟨h0_in, Or.inl h⟩),
       fun h ↦ hk (Or.inl ⟨h0_in, Or.inr h⟩),
       fun h ↦ hk (Or.inr (Or.inr ⟨h0_in, Or.inr h⟩))⟩
    have ha := odd_sq_ge_one (k 0)
    have hb := odd_sq_ge_twentyfive h1_out
    linarith
  · by_cases h1_in : k 1 = -1 ∨ k 1 = 0
    · have h0_out : k 0 ≠ -2 ∧ k 0 ≠ -1 ∧ k 0 ≠ 0 ∧ k 0 ≠ 1 :=
        ⟨fun h ↦ hk (Or.inr (Or.inl ⟨Or.inl h, h1_in⟩)),
         fun h ↦ hk (Or.inl ⟨Or.inl h, h1_in⟩),
         fun h ↦ hk (Or.inl ⟨Or.inr h, h1_in⟩),
         fun h ↦ hk (Or.inr (Or.inl ⟨Or.inr h, h1_in⟩))⟩
      have ha := odd_sq_ge_twentyfive h0_out
      have hb := odd_sq_ge_one (k 1)
      linarith
    · push Not at h0_in h1_in
      have ha := odd_sq_ge_nine h0_in
      have hb := odd_sq_ge_nine h1_in
      linarith

/-- Third momentum shell at $\tau = i$, $a_0 = (1/2, 1/2)$: $\{-2, 1\}^2$ (cardinality $4$). -/
def squareShell3 : Finset (Fin 2 → ℤ) :=
  {![-2, -2], ![-2, 1], ![1, -2], ![1, 1]}

lemma squareShell3_def :
    squareShell3 = {![-2, -2], ![-2, 1], ![1, -2], ![1, 1]} := by unfold squareShell3; rfl

lemma squareShell3_card : squareShell3.card = 4 := by decide

/-- On `squareShell3`, $Q_i(k + (1/2, 1/2)) = 9/2$. -/
theorem dualQuadForm_squareShell3 {k : Fin 2 → ℤ} (hk : k ∈ squareShell3) :
    dualQuadForm squareModulus (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) = 9 / 2 := by
  rw [dualQuadForm_squareModulus_half]
  simp only [squareShell3, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> norm_num

/-- Square shell gap $\Delta_i = (5/2 - 1/2)\kappa^2 = 2\kappa^2$ ($\kappa = 2\pi$), susceptibility
tensor $2\pi (\mathrm{Im}\,i) G_i^{-1} = 2\pi I_2$, and zero offset sum on `squareShell1`. -/
theorem square_shell_data :
    (torusEigenvalue squareModulus (-2) (-1) ![1 / 2, 1 / 2] -
        torusEigenvalue squareModulus 0 0 ![1 / 2, 1 / 2] = 2 * (2 * π) ^ 2) ∧
    ((2 * π * squareModulus.im) • invGramMatrix squareModulus =
        (2 * π) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∑ k ∈ squareShell1, (fun i : Fin 2 ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : torusEigenvalue squareModulus (-2) (-1) ![1 / 2, 1 / 2] = (2 * π) ^ 2 * (5 / 2) := by
      rw [torusEigenvalue_def, dualQuadForm_squareModulus]; simp; norm_num
    have h0 : torusEigenvalue squareModulus 0 0 ![1 / 2, 1 / 2] = (2 * π) ^ 2 * (1 / 2) := by
      rw [torusEigenvalue_def, dualQuadForm_squareModulus]; simp; norm_num
    rw [h1, h0]; ring
  · simp [squareModulus_im, invGramMatrix_squareModulus]
  · ext i
    simp only [squareShell1, Finset.sum_apply, Pi.zero_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases i <;> simp <;> norm_num

/-- First momentum shell at $\tau = \rho$, $a_0 = (1/3, 2/3)$: $\{(0,0), (0,-1), (-1,-1)\}$. -/
def hexShell1 : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![0, -1], ![-1, -1]}

lemma hexShell1_def : hexShell1 = {![0, 0], ![0, -1], ![-1, -1]} := by unfold hexShell1; rfl

lemma hexShell1_card : hexShell1.card = 3 := by decide

private lemma dualQuadForm_hexModulus_deep (k : Fin 2 → ℤ) :
    dualQuadForm hexModulus (fun i ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) =
      ((3 * ((2 * k 0 - k 1 : ℤ) : ℝ) ^ 2 + ((3 * k 1 + 2 : ℤ) : ℝ) ^ 2)) / 9 := by
  rw [dualQuadForm_hexModulus]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]
  ring

/-- On `hexShell1`, $Q_\rho(k + (1/3, 2/3)) = 4/9$. -/
theorem dualQuadForm_hexShell1 {k : Fin 2 → ℤ} (hk : k ∈ hexShell1) :
    dualQuadForm hexModulus (fun i ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) = 4 / 9 := by
  rw [dualQuadForm_hexModulus_deep]
  simp only [hexShell1, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> norm_num

/-- Outside `hexShell1`, $Q_\rho(k + (1/3, 2/3)) \ge 16/9$. -/
theorem dualQuadForm_ge_sixteen_ninths_of_not_mem_hexShell1 {k : Fin 2 → ℤ}
    (hk : k ∉ hexShell1) :
    16 / 9 ≤ dualQuadForm hexModulus (fun i ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) := by
  rw [dualQuadForm_hexModulus_deep]
  simp only [hexShell1, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hint : (16 : ℤ) ≤ 3 * (2 * k 0 - k 1) ^ 2 + (3 * k 1 + 2) ^ 2 := by
    by_cases hk1_0 : k 1 = 0
    · have hk0_ne : k 0 ≠ 0 := fun h ↦ hk.1 (by ext i; fin_cases i <;> simp [h, hk1_0])
      have hu : 2 ≤ 2 * k 0 - k 1 ∨ 2 * k 0 - k 1 ≤ -2 := by omega
      have hu2 : (4 : ℤ) ≤ (2 * k 0 - k 1) ^ 2 := by rcases hu with h | h <;> nlinarith
      rw [hk1_0] at *; nlinarith
    · by_cases hk1_m1 : k 1 = -1
      · have hk0_ne0 : k 0 ≠ 0 := fun h ↦ hk.2.1 (by ext i; fin_cases i <;> simp [h, hk1_m1])
        have hk0_nem1 : k 0 ≠ -1 := fun h ↦ hk.2.2 (by ext i; fin_cases i <;> simp [h, hk1_m1])
        have hu : 3 ≤ 2 * k 0 - k 1 ∨ 2 * k 0 - k 1 ≤ -3 := by omega
        have hu2 : (9 : ℤ) ≤ (2 * k 0 - k 1) ^ 2 := by rcases hu with h | h <;> nlinarith
        rw [hk1_m1] at *; nlinarith
      · have hy : 4 ≤ 3 * k 1 + 2 ∨ 3 * k 1 + 2 ≤ -4 := by omega
        have hy2 : (16 : ℤ) ≤ (3 * k 1 + 2) ^ 2 := by rcases hy with h | h <;> nlinarith
        nlinarith [sq_nonneg (2 * k 0 - k 1)]
  have hreal : (16 : ℝ) ≤ 3 * ((2 * k 0 - k 1 : ℤ) : ℝ) ^ 2 + ((3 * k 1 + 2 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hint
  linarith

/-- Second momentum shell at $\tau = \rho$, $a_0 = (1/3, 2/3)$: $\{(-1,-2), (-1,0), (1,0)\}$. -/
def hexShell2 : Finset (Fin 2 → ℤ) :=
  {![-1, -2], ![-1, 0], ![1, 0]}

lemma hexShell2_def : hexShell2 = {![-1, -2], ![-1, 0], ![1, 0]} := by unfold hexShell2; rfl

lemma hexShell2_card : hexShell2.card = 3 := by decide

/-- On `hexShell2`, $Q_\rho(k + (1/3, 2/3)) = 16/9$. -/
theorem dualQuadForm_hexShell2 {k : Fin 2 → ℤ} (hk : k ∈ hexShell2) :
    dualQuadForm hexModulus (fun i ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) = 16 / 9 := by
  rw [dualQuadForm_hexModulus_deep]
  simp only [hexShell2, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> norm_num

/-- Outside `hexShell1 ∪ hexShell2`, $Q_\rho(k + (1/3, 2/3)) \ge 28/9$. -/
theorem dualQuadForm_ge_twenty_eight_ninths_of_not_mem_hexShell12 {k : Fin 2 → ℤ}
    (hk : k ∉ hexShell1 ∪ hexShell2) :
    28 / 9 ≤ dualQuadForm hexModulus (fun i ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) := by
  rw [dualQuadForm_hexModulus_deep]
  simp only [Finset.mem_union, hexShell1, hexShell2, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hk
  obtain ⟨⟨h00, h0m1, hm1m1⟩, ⟨hm1m2, hm10, h10⟩⟩ := hk
  have hint : (28 : ℤ) ≤ 3 * (2 * k 0 - k 1) ^ 2 + (3 * k 1 + 2) ^ 2 := by
    by_cases hk1_0 : k 1 = 0
    · have hk0_ne : k 0 ≠ 0 ∧ k 0 ≠ -1 ∧ k 0 ≠ 1 :=
        ⟨fun h ↦ h00 (by ext i; fin_cases i <;> simp [h, hk1_0]),
         fun h ↦ hm10 (by ext i; fin_cases i <;> simp [h, hk1_0]),
         fun h ↦ h10 (by ext i; fin_cases i <;> simp [h, hk1_0])⟩
      have hu : 4 ≤ 2 * k 0 - k 1 ∨ 2 * k 0 - k 1 ≤ -4 := by omega
      have hu2 : (16 : ℤ) ≤ (2 * k 0 - k 1) ^ 2 := by rcases hu with h | h <;> nlinarith
      rw [hk1_0] at *; nlinarith
    · by_cases hk1_m1 : k 1 = -1
      · have hk0_ne : k 0 ≠ 0 ∧ k 0 ≠ -1 :=
          ⟨fun h ↦ h0m1 (by ext i; fin_cases i <;> simp [h, hk1_m1]),
           fun h ↦ hm1m1 (by ext i; fin_cases i <;> simp [h, hk1_m1])⟩
        have hu : 3 ≤ 2 * k 0 - k 1 ∨ 2 * k 0 - k 1 ≤ -3 := by omega
        have hu2 : (9 : ℤ) ≤ (2 * k 0 - k 1) ^ 2 := by rcases hu with h | h <;> nlinarith
        rw [hk1_m1] at *; nlinarith
      · by_cases hk1_m2 : k 1 = -2
        · have hk0_ne : k 0 ≠ -1 := fun h ↦ hm1m2 (by ext i; fin_cases i <;> simp [h, hk1_m2])
          have hu : 2 ≤ 2 * k 0 - k 1 ∨ 2 * k 0 - k 1 ≤ -2 := by omega
          have hu2 : (4 : ℤ) ≤ (2 * k 0 - k 1) ^ 2 := by rcases hu with h | h <;> nlinarith
          rw [hk1_m2] at *; nlinarith
        · by_cases hk1_1 : k 1 = 1
          · have hu : 1 ≤ 2 * k 0 - k 1 ∨ 2 * k 0 - k 1 ≤ -1 := by omega
            have hu2 : (1 : ℤ) ≤ (2 * k 0 - k 1) ^ 2 := by rcases hu with h | h <;> nlinarith
            rw [hk1_1] at *; nlinarith
          · have hy : 7 ≤ 3 * k 1 + 2 ∨ 3 * k 1 + 2 ≤ -7 := by omega
            have hy2 : (49 : ℤ) ≤ (3 * k 1 + 2) ^ 2 := by rcases hy with h | h <;> nlinarith
            nlinarith [sq_nonneg (2 * k 0 - k 1)]
  have hreal : (28 : ℝ) ≤ 3 * ((2 * k 0 - k 1 : ℤ) : ℝ) ^ 2 + ((3 * k 1 + 2 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hint
  linarith

/-- Third momentum shell at $\tau = \rho$, $a_0 = (1/3, 2/3)$ (cardinality $6$, value $28/9$). -/
def hexShell3 : Finset (Fin 2 → ℤ) :=
  {![-2, -2], ![-2, -1], ![0, -2], ![0, 1], ![1, -1], ![1, 1]}

lemma hexShell3_def :
    hexShell3 = {![-2, -2], ![-2, -1], ![0, -2], ![0, 1], ![1, -1], ![1, 1]} := by
  unfold hexShell3; rfl

lemma hexShell3_card : hexShell3.card = 6 := by decide

/-- On `hexShell3`, $Q_\rho(k + (1/3, 2/3)) = 28/9$. -/
theorem dualQuadForm_hexShell3 {k : Fin 2 → ℤ} (hk : k ∈ hexShell3) :
    dualQuadForm hexModulus (fun i ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) = 28 / 9 := by
  rw [dualQuadForm_hexModulus_deep]
  simp only [hexShell3, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Hexagonal shell gap $\Delta_\rho = (16/9 - 4/9)\kappa^2 = \frac{4}{3}\kappa^2$, susceptibility
tensor $2\pi (\mathrm{Im}\,\rho) G_\rho^{-1} = \frac{2\pi}{\sqrt{3}}\begin{pmatrix} 2 & -1 \\
-1 & 2 \end{pmatrix}$, and zero offset sum on `hexShell1`. -/
theorem hex_shell_data :
    (torusEigenvalue hexModulus (-1) (-2) ![1 / 3, 2 / 3] -
        torusEigenvalue hexModulus 0 0 ![1 / 3, 2 / 3] = (4 / 3 : ℝ) * (2 * π) ^ 2) ∧
    ((2 * π * hexModulus.im) • invGramMatrix hexModulus =
        ((2 * π) / Real.sqrt 3) • mat2 2 (-1) (-1) 2) ∧
    (∑ k ∈ hexShell1, (fun i : Fin 2 ↦ (k i : ℝ) + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : torusEigenvalue hexModulus (-1) (-2) ![1 / 3, 2 / 3] = (2 * π) ^ 2 * (16 / 9) := by
      rw [torusEigenvalue_def, dualQuadForm_hexModulus]; simp; norm_num
    have h0 : torusEigenvalue hexModulus 0 0 ![1 / 3, 2 / 3] = (2 * π) ^ 2 * (4 / 9) := by
      rw [torusEigenvalue_def, dualQuadForm_hexModulus]; simp; norm_num
    rw [h1, h0]; ring
  · have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    apply mat2_ext <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, mat2_00, mat2_01, mat2_10, mat2_11,
        invGramMatrix_def, hexModulus_re, hexModulus_im, hexModulus_normSq,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, div_pow, hsq]
      field_simp
      rw [hsq]
  · ext i
    simp only [hexShell1, Finset.sum_apply, Pi.zero_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases i <;> simp <;> norm_num

/-! ### 2. Ideal Round $S^3$ Benchmark (`eq:round-spectrum`, `prop:round`) -/

/-- Effective angular momentum quantum number $\ell = 2j + |m + u| + |n + v|$ on $S^3$
(`eq:round-spectrum`). -/
def roundEll (j : ℕ) (m n : ℤ) (a : Fin 2 → ℝ) : ℝ :=
  2 * (j : ℝ) + |(m : ℝ) + a 0| + |(n : ℝ) + a 1|

lemma roundEll_def (j : ℕ) (m n : ℤ) (a : Fin 2 → ℝ) :
    roundEll j m n a = 2 * (j : ℝ) + |(m : ℝ) + a 0| + |(n : ℝ) + a 1| := by
  unfold roundEll; rfl

/-- Zero-core Friedrichs eigenvalues $\lambda_{j,m,n}(a) = \ell(\ell+2)/R^2 + \mu^2$ on round
$S^3$ (`eq:round-spectrum`). -/
noncomputable def roundEigenvalue (R μ : ℝ) (j : ℕ) (m n : ℤ) (a : Fin 2 → ℝ) : ℝ :=
  roundEll j m n a * (roundEll j m n a + 2) / R ^ 2 + μ ^ 2

lemma roundEigenvalue_def (R μ : ℝ) (j : ℕ) (m n : ℤ) (a : Fin 2 → ℝ) :
    roundEigenvalue R μ j m n a = roundEll j m n a * (roundEll j m n a + 2) / R ^ 2 + μ ^ 2 := by
  unfold roundEigenvalue; rfl

lemma roundEll_nonneg (j : ℕ) (m n : ℤ) (a : Fin 2 → ℝ) : 0 ≤ roundEll j m n a := by
  unfold roundEll; positivity

private lemma abs_int_add_half_ge_of_odd_bound (m c : ℤ)
    (h1 : c ≤ 2 * m + 1 ∨ 2 * m + 1 ≤ -c) :
    (c : ℝ) / 2 ≤ |(m : ℝ) + 1 / 2| := by
  have h2 : (c : ℝ) ≤ |(2 * m + 1 : ℤ)| := by
    have : c ≤ |2 * m + 1| := by
      rcases abs_cases (2 * m + 1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    exact_mod_cast this
  have h3 : |(m : ℝ) + 1 / 2| = |(2 * m + 1 : ℤ)| / 2 := by
    have hdiv : ((2 * m + 1 : ℤ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    rw [← hdiv, abs_div, abs_two, Int.cast_abs]
  linarith

private lemma abs_int_add_half_ge_one_half (m : ℤ) : 1 / 2 ≤ |(m : ℝ) + 1 / 2| := by
  simpa using abs_int_add_half_ge_of_odd_bound m 1 (by omega)

private lemma abs_int_add_half_ge_three_halves {m : ℤ} (hm : m ≠ -1 ∧ m ≠ 0) :
    3 / 2 ≤ |(m : ℝ) + 1 / 2| := by
  simpa using abs_int_add_half_ge_of_odd_bound m 3 (by omega)

private lemma abs_int_add_half_ge_five_halves {m : ℤ} (hm : m ≠ -2 ∧ m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1) :
    5 / 2 ≤ |(m : ℝ) + 1 / 2| := by
  simpa using abs_int_add_half_ge_of_odd_bound m 5 (by omega)

private lemma natAbs_le_iff_mem_Icc (m : ℤ) (K : ℕ) :
    m.natAbs ≤ K ↔ m ∈ Finset.Icc (-(K : ℤ)) K := by
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
  exact Int.ofNat_le.symm

/-- Finite set of quantum numbers $(j, m, n) \in \mathbb{N} \times \mathbb{Z}^2$ with
$2j + |m| + |n| = \ell$ at $a = 0$. -/
def roundShellZero (ℓ : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  (Finset.range (ℓ + 1) ×ˢ (Finset.Icc (-(ℓ : ℤ)) ℓ ×ˢ Finset.Icc (-(ℓ : ℤ)) ℓ)).filter
    (fun x ↦ 2 * x.1 + x.2.1.natAbs + x.2.2.natAbs = ℓ)

lemma mem_roundShellZero_iff (ℓ : ℕ) (x : ℕ × ℤ × ℤ) :
    x ∈ roundShellZero ℓ ↔ 2 * x.1 + x.2.1.natAbs + x.2.2.natAbs = ℓ := by
  simp only [roundShellZero, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    ← natAbs_le_iff_mem_Icc]
  omega

private lemma card_natAbs_pair_eq (m : ℕ) :
    ((Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1) ×ˢ
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1)).filter
      (fun p : ℤ × ℤ ↦ p.1.natAbs + p.2.natAbs = m + 1)).card = 4 * (m + 1) := by
  let K := m + 1
  let S := (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K).filter
    (fun p : ℤ × ℤ ↦ p.1.natAbs + p.2.natAbs = K)
  let f : Fin 4 × Fin K → ℤ × ℤ
    | (0, i) => (((i : ℕ) : ℤ) + 1, ((m - (i : ℕ) : ℕ) : ℤ))
    | (1, i) => (-((m - (i : ℕ) : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1)
    | (2, i) => (-(((i : ℕ) : ℤ) + 1), -((m - (i : ℕ) : ℕ) : ℤ))
    | (3, i) => (((m - (i : ℕ) : ℕ) : ℤ), -(((i : ℕ) : ℤ) + 1))
  have hf_mem : ∀ t ∈ (Finset.univ : Finset (Fin 4 × Fin K)), f t ∈ S := by
    rintro ⟨q, i⟩ _
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    simp only [S, K, Finset.mem_filter, Finset.mem_product, ← natAbs_le_iff_mem_Icc]
    fin_cases q <;> dsimp only [f] <;> omega
  have hf_inj : ∀ t₁ ∈ (Finset.univ : Finset (Fin 4 × Fin K)),
      ∀ t₂ ∈ (Finset.univ : Finset (Fin 4 × Fin K)), f t₁ = f t₂ → t₁ = t₂ := by
    rintro ⟨q₁, i₁⟩ _ ⟨q₂, i₂⟩ _ heq
    have hi₁ : (i₁ : ℕ) ≤ m := Nat.lt_succ_iff.mp i₁.isLt
    have hi₂ : (i₂ : ℕ) ≤ m := Nat.lt_succ_iff.mp i₂.isLt
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    fin_cases q₁ <;> fin_cases q₂ <;> simp [f] at h1 h2 <;>
      first | omega | exact Prod.ext rfl (Fin.ext (by omega))
  have hf_surj : ∀ p ∈ S,
      ∃ t, ∃ (_ : t ∈ (Finset.univ : Finset (Fin 4 × Fin K))), f t = p := by
    intro p hp
    simp only [S, K, Finset.mem_filter, Finset.mem_product, ← natAbs_le_iff_mem_Icc] at hp
    by_cases h1 : 0 < p.1 ∧ 0 ≤ p.2
    · refine ⟨(0, ⟨p.1.natAbs - 1, by omega⟩), Finset.mem_univ _, ?_⟩
      ext <;> dsimp only [f] <;> omega
    · by_cases h2 : p.1 ≤ 0 ∧ 0 < p.2
      · refine ⟨(1, ⟨p.2.natAbs - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        ext <;> dsimp only [f] <;> omega
      · by_cases h3 : p.1 < 0 ∧ p.2 ≤ 0
        · refine ⟨(2, ⟨p.1.natAbs - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          ext <;> dsimp only [f] <;> omega
        · refine ⟨(3, ⟨p.2.natAbs - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          ext <;> dsimp only [f] <;> omega
  have hcard := Finset.card_bij (fun t _ ↦ f t) hf_mem hf_inj hf_surj
  simpa [S, K, Fintype.card_prod, Fintype.card_fin] using hcard.symm

/-- At $a = 0$, the degeneracy of $\ell = 2j + |m| + |n|$ in `eq:round-spectrum` equals
$(\ell + 1)^2$. -/
theorem roundDegeneracy_zero (ℓ : ℕ) :
    (roundShellZero ℓ).card = (ℓ + 1) ^ 2 := by
  induction ℓ using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · decide
    · decide
    · have hsplit : roundShellZero (k + 2) =
          (roundShellZero k).image (fun x ↦ (x.1 + 1, x.2)) ∪
          ((Finset.Icc (-((k + 2 : ℕ) : ℤ)) (k + 2) ×ˢ
            Finset.Icc (-((k + 2 : ℕ) : ℤ)) (k + 2)).filter
            (fun p : ℤ × ℤ ↦ p.1.natAbs + p.2.natAbs = k + 2)).image (fun p ↦ (0, p)) := by
        ext ⟨j, m, r⟩
        simp only [mem_roundShellZero_iff, Nat.cast_add, Nat.cast_ofNat, neg_add_rev,
          Int.reduceNeg, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Prod.exists,
          exists_eq_right_right, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          add_neg_le_iff_le_add]
        constructor
        · intro h
          rcases j with _ | j'
          · right; omega
          · left; exact ⟨j', by omega, rfl⟩
        · rintro (h | h) <;> omega
      have hdisj : Disjoint
          ((roundShellZero k).image (fun x ↦ (x.1 + 1, x.2)))
          (((Finset.Icc (-((k + 2 : ℕ) : ℤ)) (k + 2) ×ˢ
            Finset.Icc (-((k + 2 : ℕ) : ℤ)) (k + 2)).filter
            (fun p : ℤ × ℤ ↦ p.1.natAbs + p.2.natAbs = k + 2)).image (fun p ↦ (0, p))) := by
        rw [Finset.disjoint_left]
        rintro _ hx hy
        rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨p, _, heq⟩
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        omega
      have hshell_card :
          ((Finset.Icc (-((k + 2 : ℕ) : ℤ)) (k + 2) ×ˢ
              Finset.Icc (-((k + 2 : ℕ) : ℤ)) (k + 2)).filter
            (fun p : ℤ × ℤ ↦ p.1.natAbs + p.2.natAbs = k + 2)).card = 4 * (k + 2) :=
        card_natAbs_pair_eq (k + 1)
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h ↦ by
          injection h with h1 h2; exact Prod.ext (Nat.succ.inj h1) h2),
        Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
        ih k (by omega), hshell_card]
      ring

/-- Lowest eigenvalue $\inf_{j,m,n} \lambda_{j,m,n}(a)$ of the round $S^3$ benchmark. -/
noncomputable def minRoundEigenvalue (R μ : ℝ) (a : Fin 2 → ℝ) : ℝ :=
  ⨅ x : ℕ × ℤ × ℤ, roundEigenvalue R μ x.1 x.2.1 x.2.2 a

/-- **Proposition 4.1 (`prop:round`, Part 1)**: For any $R, \mu \in \mathbb{R}$, the lowest
eigenvalue of `eq:round-spectrum` equals
$(\mathrm{dist}(u,\mathbb{Z}) + \mathrm{dist}(v,\mathbb{Z}))
(\mathrm{dist}(u,\mathbb{Z}) + \mathrm{dist}(v,\mathbb{Z}) + 2)/R^2 + \mu^2$. -/
theorem minRoundEigenvalue_eq (R μ : ℝ) (a : Fin 2 → ℝ) :
    minRoundEigenvalue R μ a =
      (distInt (a 0) + distInt (a 1)) * (distInt (a 0) + distInt (a 1) + 2) / R ^ 2 +
        μ ^ 2 := by
  let ℓ₀ := distInt (a 0) + distInt (a 1)
  have hℓ₀_nonneg : 0 ≤ ℓ₀ := add_nonneg (distInt_nonneg _) (distInt_nonneg _)
  have hlb (x : ℕ × ℤ × ℤ) :
      ℓ₀ * (ℓ₀ + 2) / R ^ 2 + μ ^ 2 ≤ roundEigenvalue R μ x.1 x.2.1 x.2.2 a := by
    rw [roundEigenvalue]
    have hle : ℓ₀ ≤ roundEll x.1 x.2.1 x.2.2 a := by
      have h0 : distInt (a 0) ≤ |(x.2.1 : ℝ) + a 0| := distInt_le_abs_add _ _
      have h1 : distInt (a 1) ≤ |(x.2.2 : ℝ) + a 1| := distInt_le_abs_add _ _
      have hj : (0 : ℝ) ≤ 2 * (x.1 : ℝ) := by positivity
      unfold roundEll; linarith
    have hdiv : ℓ₀ * (ℓ₀ + 2) / R ^ 2 ≤
        roundEll x.1 x.2.1 x.2.2 a * (roundEll x.1 x.2.1 x.2.2 a + 2) / R ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R)
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_distInt_eq (a 0)
  obtain ⟨n₀, hm₁⟩ := exists_distInt_eq (a 1)
  refine le_antisymm ?_ (le_ciInf hlb)
  calc minRoundEigenvalue R μ a
    _ ≤ roundEigenvalue R μ 0 m₀ n₀ a :=
      ciInf_le ⟨μ ^ 2, Set.forall_mem_range.mpr fun x ↦ by
        rw [roundEigenvalue]
        have := roundEll_nonneg x.1 x.2.1 x.2.2 a
        have hq : 0 ≤ roundEll x.1 x.2.1 x.2.2 a * (roundEll x.1 x.2.1 x.2.2 a + 2) / R ^ 2 := by
          positivity
        linarith⟩ (0, m₀, n₀)
    _ = ℓ₀ * (ℓ₀ + 2) / R ^ 2 + μ ^ 2 := by
      simp only [roundEigenvalue, roundEll, ℓ₀, Nat.cast_zero, mul_zero, zero_add, hm₀, hm₁]

/-- **Proposition 4.1 (`prop:round`, Part 1, $\mu = 0$)**: For $R > 0$ and $\mu = 0$, the lowest
eigenvalue of `eq:round-spectrum` equals
$(\mathrm{dist}(u,\mathbb{Z}) + \mathrm{dist}(v,\mathbb{Z}))
(\mathrm{dist}(u,\mathbb{Z}) + \mathrm{dist}(v,\mathbb{Z}) + 2)/R^2$. -/
theorem minRoundEigenvalue_zero (R : ℝ) (a : Fin 2 → ℝ) :
    minRoundEigenvalue R 0 a =
      (distInt (a 0) + distInt (a 1)) * (distInt (a 0) + distInt (a 1) + 2) / R ^ 2 := by
  simpa using minRoundEigenvalue_eq R 0 a

/-- **Proposition 4.1 (`prop:round`, Part 2)**: For $R > 0$ and arbitrary $\mu \in \mathbb{R}$,
the lowest eigenvalue is uniquely maximized modulo $\mathbb{Z}^2$ at $a = (1/2, 1/2)$, where
the lowest shell is $3/R^2 + \mu^2$ (fourfold: $j = 0, (m,n) \in \{-1,0\}^2$), the next distinct
shell is $8/R^2 + \mu^2$, and the separation is $5/R^2$. -/
theorem isMaxRoundEigenvalue_iff {R : ℝ} (hR : 0 < R) (μ : ℝ) (a : Fin 2 → ℝ) :
    ((∀ b : Fin 2 → ℝ, minRoundEigenvalue R μ b ≤ minRoundEigenvalue R μ a) ↔
      toHolonomyTorus a = toHolonomyTorus ![1 / 2, 1 / 2]) ∧
    (∀ k ∈ squareShell1,
      roundEigenvalue R μ 0 (k 0) (k 1) ![1 / 2, 1 / 2] = 3 / R ^ 2 + μ ^ 2) ∧
    (∀ x : ℕ × ℤ × ℤ, ¬ (x.1 = 0 ∧ ![x.2.1, x.2.2] ∈ squareShell1) →
      8 / R ^ 2 + μ ^ 2 ≤ roundEigenvalue R μ x.1 x.2.1 x.2.2 ![1 / 2, 1 / 2]) ∧
    (roundEigenvalue R μ 0 1 0 ![1 / 2, 1 / 2] -
      roundEigenvalue R μ 0 0 0 ![1 / 2, 1 / 2] = 5 / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hmax : minRoundEigenvalue R μ ![1 / 2, 1 / 2] = 3 / R ^ 2 + μ ^ 2 := by
    rw [minRoundEigenvalue_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, distInt_half]
    ring
  have hle_all (b : Fin 2 → ℝ) : minRoundEigenvalue R μ b ≤ 3 / R ^ 2 + μ ^ 2 := by
    rw [minRoundEigenvalue_eq]
    have h0 := distInt_le_half (b 0); have h1 := distInt_le_half (b 1)
    have hn0 := distInt_nonneg (b 0); have hn1 := distInt_nonneg (b 1)
    have hdiv : (distInt (b 0) + distInt (b 1)) * (distInt (b 0) + distInt (b 1) + 2) / R ^ 2 ≤
        3 / R ^ 2 := div_le_div_of_nonneg_right (by nlinarith) hR2.le
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro ha
      have heq : minRoundEigenvalue R μ a = 3 / R ^ 2 + μ ^ 2 :=
        le_antisymm (hle_all a) (hmax ▸ ha ![1 / 2, 1 / 2])
      rw [minRoundEigenvalue_eq, add_right_cancel_iff, div_left_inj₀ hR2.ne'] at heq
      have h0 := distInt_le_half (a 0); have h1 := distInt_le_half (a 1)
      have hn0 := distInt_nonneg (a 0); have hn1 := distInt_nonneg (a 1)
      have hsum : distInt (a 0) + distInt (a 1) = 1 := by nlinarith
      rw [toHolonomyTorus_eq_iff]
      intro i; fin_cases i
      · exact (distInt_eq_half_iff (a 0)).mp (by linarith)
      · exact (distInt_eq_half_iff (a 1)).mp (by linarith)
    · intro htor b
      obtain ⟨m, hm⟩ : ∃ m : Fin 2 → ℤ, ∀ i, a i = (1 / 2 : ℝ) + (m i : ℝ) := by
        rw [toHolonomyTorus_eq_iff] at htor
        refine ⟨fun i ↦ (htor i).choose, fun i ↦ ?_⟩
        have hs := (htor i).choose_spec
        fin_cases i <;> simp at hs ⊢ <;> linarith
      have hda (i : Fin 2) : distInt (a i) = 1 / 2 :=
        (distInt_eq_half_iff (a i)).mpr ⟨m i, by linarith [hm i]⟩
      have ha_eq : minRoundEigenvalue R μ a = 3 / R ^ 2 + μ ^ 2 := by
        rw [minRoundEigenvalue_eq, hda 0, hda 1]
        ring
      rw [ha_eq]
      exact hle_all b
  · intro k hk
    rw [roundEigenvalue, roundEll]
    obtain ⟨h0 | h0, h1 | h1⟩ := (mem_squareShell1_iff k).mp hk <;>
      · simp [h0, h1]; norm_num
  · rintro ⟨j, m, n⟩ hnot
    rw [roundEigenvalue]
    have hℓ_ge : 2 ≤ roundEll j m n ![1 / 2, 1 / 2] := by
      have hm_ge := abs_int_add_half_ge_one_half m
      have hn_ge := abs_int_add_half_ge_one_half n
      rcases j with _ | j'
      · rw [mem_squareShell1_iff] at hnot
        simp only [true_and, Matrix.cons_val_zero, Matrix.cons_val_one, not_and_or] at hnot
        unfold roundEll
        simp only [Nat.cast_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hnot with hm | hn
        · push Not at hm
          linarith [abs_int_add_half_ge_three_halves hm]
        · push Not at hn
          linarith [abs_int_add_half_ge_three_halves hn]
      · unfold roundEll; simp only [Nat.cast_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hj' : (0 : ℝ) ≤ (j' : ℝ) := Nat.cast_nonneg j'
        linarith
    have hdiv : 8 / R ^ 2 ≤
        roundEll j m n ![1 / 2, 1 / 2] * (roundEll j m n ![1 / 2, 1 / 2] + 2) / R ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) hR2.le
    linarith
  · simp only [roundEigenvalue, roundEll, Nat.cast_zero, mul_zero, zero_add, Int.cast_one,
      Int.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring

/-- **Proposition 4.1 (`prop:round`, Part 2, $\mu = 0$)**: For $R > 0$ and $\mu = 0$, the lowest
eigenvalue is uniquely maximized modulo $\mathbb{Z}^2$ at $a = (1/2, 1/2)$, with lowest shell
$3/R^2$ (fourfold: $j = 0, (m,n) \in \{-1,0\}^2$), next distinct shell $8/R^2$, and gap $5/R^2$. -/
theorem isMaxRoundEigenvalue_zero_iff {R : ℝ} (hR : 0 < R) (a : Fin 2 → ℝ) :
    ((∀ b : Fin 2 → ℝ, minRoundEigenvalue R 0 b ≤ minRoundEigenvalue R 0 a) ↔
      toHolonomyTorus a = toHolonomyTorus ![1 / 2, 1 / 2]) ∧
    (∀ k ∈ squareShell1, roundEigenvalue R 0 0 (k 0) (k 1) ![1 / 2, 1 / 2] = 3 / R ^ 2) ∧
    (∀ x : ℕ × ℤ × ℤ, ¬ (x.1 = 0 ∧ ![x.2.1, x.2.2] ∈ squareShell1) →
      8 / R ^ 2 ≤ roundEigenvalue R 0 x.1 x.2.1 x.2.2 ![1 / 2, 1 / 2]) ∧
    (roundEigenvalue R 0 0 1 0 ![1 / 2, 1 / 2] -
      roundEigenvalue R 0 0 0 0 ![1 / 2, 1 / 2] = 5 / R ^ 2) := by
  simpa using isMaxRoundEigenvalue_iff hR 0 a

/-! ### 3. Measurable Predictions & Sharp Domains (`prop:splitting`, `rem:no-signature`) -/

/-- **Proposition 5.1 (`prop:splitting`, Part 1)**: Exact quadratic expansion
$Q_\tau(w + \varepsilon) = Q_\tau(w) + 2 w^T G_\tau^{-1} \varepsilon + Q_\tau(\varepsilon)$. -/
theorem dualQuadForm_add_eq (τ : ℍ) (w ε : Fin 2 → ℝ) :
    dualQuadForm τ (w + ε) =
      dualQuadForm τ w + 2 * (w ⬝ᵥ (invGramMatrix τ *ᵥ ε)) + dualQuadForm τ ε := by
  rw [dualQuadForm_apply, dualQuadForm_apply, dualQuadForm_apply]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply, star_trivial,
    (invGramMatrix_isSymm τ).apply 0 1]
  ring

/-- **Proposition 5.1 (`prop:splitting`, Part 2a)**: If $Q_\tau(w_i) = \delta_\tau$ for all
$i \in s$ ($s$ nonempty) and $\sum_{i \in s} w_i = 0$, the centroid
$\overline{Q}(\varepsilon) = |s|^{-1} \sum_{i \in s} Q_\tau(w_i + \varepsilon)$ equals
$\delta_\tau + Q_\tau(\varepsilon)$. -/
theorem centroid_dualQuadForm_eq {ι : Type*} (τ : ℍ) (a₀ : Fin 2 → ℝ) (s : Finset ι)
    (hs : s.Nonempty) (w : ι → Fin 2 → ℝ)
    (hw_val : ∀ i ∈ s, dualQuadForm τ (w i) = minDualQuad τ a₀)
    (hw_sum : ∑ i ∈ s, w i = 0) (ε : Fin 2 → ℝ) :
    ((s.card : ℝ)⁻¹) * ∑ i ∈ s, dualQuadForm τ (w i + ε) =
      minDualQuad τ a₀ + dualQuadForm τ ε := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hsum_lin : ∑ i ∈ s, (w i ⬝ᵥ (invGramMatrix τ *ᵥ ε)) = 0 := by
    have h0 : (∑ i ∈ s, w i) ⬝ᵥ (invGramMatrix τ *ᵥ ε) = 0 := by rw [hw_sum, zero_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Finset.sum_apply, Finset.sum_mul] at h0 ⊢
    rw [Finset.sum_add_distrib]
    exact h0
  calc ((s.card : ℝ)⁻¹) * ∑ i ∈ s, dualQuadForm τ (w i + ε)
    _ = ((s.card : ℝ)⁻¹) * ∑ i ∈ s,
          (minDualQuad τ a₀ + 2 * (w i ⬝ᵥ (invGramMatrix τ *ᵥ ε)) + dualQuadForm τ ε) := by
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [dualQuadForm_add_eq, hw_val i hi]
    _ = ((s.card : ℝ)⁻¹) *
          ((s.card : ℝ) * (minDualQuad τ a₀ + dualQuadForm τ ε) +
            2 * ∑ i ∈ s, (w i ⬝ᵥ (invGramMatrix τ *ᵥ ε))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ = minDualQuad τ a₀ + dualQuadForm τ ε := by
        rw [hsum_lin, mul_zero, add_zero, inv_mul_cancel_left₀ hcard]

private lemma hasFDerivAt_dualQuadForm (τ : ℍ) (ε : Fin 2 → ℝ) :
    HasFDerivAt (dualQuadForm τ)
      ((LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ 2 * (ε ⬝ᵥ (invGramMatrix τ *ᵥ u))
          map_add' := fun u v ↦ by
            simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply]; ring
          map_smul' := fun (r : ℝ) (u : Fin 2 → ℝ) ↦ by
            simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            ring })) ε := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff (h : Fin 2 → ℝ) :
      dualQuadForm τ (ε + h) - dualQuadForm τ ε - 2 * (ε ⬝ᵥ (invGramMatrix τ *ᵥ h)) =
        dualQuadForm τ h := by
    rw [dualQuadForm_add_eq]; ring
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M := invGramMatrix τ
  let C : ℝ := |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|
  have hC : 0 ≤ C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ)
    (div_pos hc (by linarith : 0 < C + 1))] with h hh
  rw [mem_ball_zero_iff] at hh
  have h0 : |h 0| ≤ ‖h‖ := Real.norm_eq_abs (h 0) ▸ norm_le_pi_norm h 0
  have h1 : |h 1| ≤ ‖h‖ := Real.norm_eq_abs (h 1) ▸ norm_le_pi_norm h 1
  have hbound : ‖dualQuadForm τ h‖ ≤ C * ‖h‖ ^ 2 := by
    rw [Real.norm_eq_abs, dualQuadForm_apply]
    simp only [dotProduct, Fin.sum_univ_two, mulVec, star_trivial]
    calc |h 0 * (M 0 0 * h 0 + M 0 1 * h 1) + h 1 * (M 1 0 * h 0 + M 1 1 * h 1)|
      _ ≤ |h 0 * (M 0 0 * h 0 + M 0 1 * h 1)| +
            |h 1 * (M 1 0 * h 0 + M 1 1 * h 1)| := abs_add_le _ _
      _ = |h 0| * |M 0 0 * h 0 + M 0 1 * h 1| +
            |h 1| * |M 1 0 * h 0 + M 1 1 * h 1| := by rw [abs_mul, abs_mul]
      _ ≤ |h 0| * (|M 0 0 * h 0| + |M 0 1 * h 1|) +
            |h 1| * (|M 1 0 * h 0| + |M 1 1 * h 1|) := by
          gcongr <;> exact abs_add_le _ _
      _ = |h 0| * (|M 0 0| * |h 0| + |M 0 1| * |h 1|) +
            |h 1| * (|M 1 0| * |h 0| + |M 1 1| * |h 1|) := by simp only [abs_mul]
      _ ≤ ‖h‖ * (|M 0 0| * ‖h‖ + |M 0 1| * ‖h‖) +
            ‖h‖ * (|M 1 0| * ‖h‖ + |M 1 1| * ‖h‖) := by gcongr
      _ = C * ‖h‖ ^ 2 := by dsimp [C]; ring
  have hC_lt : C * ‖h‖ ≤ c := by
    have hlt : ‖h‖ * (C + 1) < c := (lt_div_iff₀ (by linarith)).mp hh
    nlinarith [norm_nonneg h]
  calc ‖dualQuadForm τ h‖ ≤ C * ‖h‖ ^ 2 := hbound
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hC_lt (norm_nonneg h)

/-- **Proposition 5.1 (`prop:splitting`, Part 2b)**: The stationary centroid
$\overline{Q}(\varepsilon) = \delta_\tau + Q_\tau(\varepsilon)$ has gradient $0$ at
$\varepsilon = 0$ and Hessian $2 G_\tau^{-1}$. -/
theorem centroid_grad_zero_and_hessian (τ : ℍ) (δ : ℝ) (u v : Fin 2 → ℝ) :
    fderiv ℝ (fun ε ↦ δ + dualQuadForm τ ε) 0 = 0 ∧
    fderiv ℝ (fun ε ↦ fderiv ℝ (fun x ↦ δ + dualQuadForm τ x) ε u) 0 v =
      2 * (u ⬝ᵥ (invGramMatrix τ *ᵥ v)) := by
  have hfderiv (ε w : Fin 2 → ℝ) :
      fderiv ℝ (fun x ↦ δ + dualQuadForm τ x) ε w = 2 * (ε ⬝ᵥ (invGramMatrix τ *ᵥ w)) := by
    have hd : HasFDerivAt (fun x ↦ δ + dualQuadForm τ x)
        (0 + LinearMap.toContinuousLinearMap
          { toFun := fun u ↦ 2 * (ε ⬝ᵥ (invGramMatrix τ *ᵥ u))
            map_add' := fun u v ↦ by
              simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply]; ring
            map_smul' := fun (r : ℝ) (u : Fin 2 → ℝ) ↦ by
              simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply]
              ring }) ε :=
      (hasFDerivAt_const (𝕜 := ℝ) δ ε).add (hasFDerivAt_dualQuadForm τ ε)
    rw [hd.fderiv]
    simp
  refine ⟨by ext w; rw [hfderiv]; simp, ?_⟩
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ε ↦ 2 * (ε ⬝ᵥ (invGramMatrix τ *ᵥ u))
        map_add' := fun ε₁ ε₂ ↦ by
          simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply]; ring
        map_smul' := fun r ε ↦ by
          simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring }
  have hfun : (fun ε ↦ fderiv ℝ (fun x ↦ δ + dualQuadForm τ x) ε u) = L :=
    funext fun ε ↦ hfderiv ε u
  rw [hfun, L.fderiv]
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct, Fin.sum_univ_two, mulVec, (invGramMatrix_isSymm τ).apply 0 1]
  ring

private lemma sqrt_dualQuadForm_add_le (τ : ℍ) (x y : Fin 2 → ℝ) :
    Real.sqrt (dualQuadForm τ (x + y)) ≤
      Real.sqrt (dualQuadForm τ x) + Real.sqrt (dualQuadForm τ y) := by
  have hx := dualQuadForm_nonneg τ x; have hy := dualQuadForm_nonneg τ y
  have hcs : (x ⬝ᵥ (invGramMatrix τ *ᵥ y)) ^ 2 ≤ dualQuadForm τ x * dualQuadForm τ y := by
    by_cases hx0 : dualQuadForm τ x = 0
    · obtain rfl := (dualQuadForm_eq_zero_iff τ x).mp hx0; simp [hx0]
    · let t := -(x ⬝ᵥ (invGramMatrix τ *ᵥ y)) / dualQuadForm τ x
      have hquad := dualQuadForm_nonneg τ (t • x + y)
      rw [dualQuadForm_add_eq] at hquad
      have hsmul1 : dualQuadForm τ (t • x) = t ^ 2 * dualQuadForm τ x := by
        rw [dualQuadForm_apply, dualQuadForm_apply]
        simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.smul_apply, smul_eq_mul, star_trivial]
        ring
      have hsmul2 : (t • x) ⬝ᵥ (invGramMatrix τ *ᵥ y) = t * (x ⬝ᵥ (invGramMatrix τ *ᵥ y)) := by
        simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsmul1, hsmul2] at hquad
      have hclear := mul_nonneg hx hquad
      dsimp [t] at hclear; field_simp at hclear; nlinarith
  have hsub : x ⬝ᵥ (invGramMatrix τ *ᵥ y) ≤
      Real.sqrt (dualQuadForm τ x) * Real.sqrt (dualQuadForm τ y) := by
    have h1 : (x ⬝ᵥ (invGramMatrix τ *ᵥ y)) ^ 2 ≤
        (Real.sqrt (dualQuadForm τ x) * Real.sqrt (dualQuadForm τ y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]; exact hcs
    have hnn : 0 ≤ Real.sqrt (dualQuadForm τ x) * Real.sqrt (dualQuadForm τ y) := by positivity
    nlinarith
  have hsq : dualQuadForm τ (x + y) ≤
      (Real.sqrt (dualQuadForm τ x) + Real.sqrt (dualQuadForm τ y)) ^ 2 := by
    rw [dualQuadForm_add_eq, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; linarith
  calc Real.sqrt (dualQuadForm τ (x + y))
    _ ≤ Real.sqrt ((Real.sqrt (dualQuadForm τ x) + Real.sqrt (dualQuadForm τ y)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (dualQuadForm τ x) + Real.sqrt (dualQuadForm τ y) :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Proposition 5.1 (`prop:splitting`, Part 3)**: If
$\sqrt{Q_\tau(\varepsilon)} < \frac{1}{2}(\sqrt{\delta^{(2)}} - \sqrt{\delta_\tau})$, then every
lowest-shell branch $Q_\tau(w + \varepsilon)$ ($Q_\tau(w) = \delta_\tau$) lies strictly below every
higher-shell branch $Q_\tau(q + \varepsilon)$ ($Q_\tau(q) \ge \delta^{(2)}$). -/
theorem dualQuadForm_branch_lt_of_sqrt_lt (τ : ℍ) {δ₁ δ₂ : ℝ}
    {w q ε : Fin 2 → ℝ} (hw : dualQuadForm τ w = δ₁) (hq : δ₂ ≤ dualQuadForm τ q)
    (hε : Real.sqrt (dualQuadForm τ ε) < (Real.sqrt δ₂ - Real.sqrt δ₁) / 2) :
    dualQuadForm τ (w + ε) < dualQuadForm τ (q + ε) := by
  have hupper : Real.sqrt (dualQuadForm τ (w + ε)) ≤
      Real.sqrt δ₁ + Real.sqrt (dualQuadForm τ ε) := by
    have h := sqrt_dualQuadForm_add_le τ w ε; rwa [hw] at h
  have hneg : dualQuadForm τ (-ε) = dualQuadForm τ ε := by
    rw [dualQuadForm_apply, dualQuadForm_apply]
    simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.neg_apply, star_trivial]; ring
  have hlower : Real.sqrt δ₂ - Real.sqrt (dualQuadForm τ ε) ≤
      Real.sqrt (dualQuadForm τ (q + ε)) := by
    have h1 := sqrt_dualQuadForm_add_le τ (q + ε) (-ε)
    rw [add_neg_cancel_right, hneg] at h1
    linarith [Real.sqrt_le_sqrt hq]
  have hlt : Real.sqrt (dualQuadForm τ (w + ε)) < Real.sqrt (dualQuadForm τ (q + ε)) := by
    linarith
  have hnn : 0 ≤ Real.sqrt (dualQuadForm τ (w + ε)) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (dualQuadForm τ (w + ε)) ^ 2 < Real.sqrt (dualQuadForm τ (q + ε)) ^ 2 := by
    nlinarith
  rwa [Real.sq_sqrt (dualQuadForm_nonneg τ _), Real.sq_sqrt (dualQuadForm_nonneg τ _)] at hsq

private lemma abs_half_add_ite (x : ℝ) :
    |((if 0 ≤ x then (0 : ℤ) else -1 : ℤ) : ℝ) + (1 / 2 + x)| = 1 / 2 + |x| := by
  split_ifs with hx
  · rw [Int.cast_zero, zero_add, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
  · push Not at hx
    have h : ((-1 : ℤ) : ℝ) + (1 / 2 + x) = -(1 / 2 - x) := by push_cast; ring
    rw [h, abs_neg, abs_of_neg hx, abs_of_pos (by linarith)]; ring

private lemma sq_half_add_ite (x : ℝ) :
    (((if 0 ≤ x then (0 : ℤ) else -1 : ℤ) : ℝ) + (1 / 2 + x)) ^ 2 = (1 / 2 + |x|) ^ 2 := by
  rw [← sq_abs, abs_half_add_ite]

private lemma abs_neg_half_add_ite (x : ℝ) :
    |((if 0 ≤ x then (-1 : ℤ) else 0 : ℤ) : ℝ) + (1 / 2 + x)| = |1 / 2 - (|x|)| := by
  split_ifs with hx
  · have h : ((-1 : ℤ) : ℝ) + (1 / 2 + x) = -(1 / 2 - x) := by push_cast; ring
    rw [h, abs_neg, abs_of_nonneg hx]
  · push Not at hx
    rw [Int.cast_zero, zero_add, abs_of_neg hx, sub_neg_eq_add]

private lemma sq_neg_half_add_ite (x : ℝ) :
    (((if 0 ≤ x then (-1 : ℤ) else 0 : ℤ) : ℝ) + (1 / 2 + x)) ^ 2 = (1 / 2 - |x|) ^ 2 := by
  rw [← sq_abs, abs_neg_half_add_ite, sq_abs]

private lemma abs_three_halves_add_ite (x : ℝ) :
    |((if 0 ≤ x then (-2 : ℤ) else 1 : ℤ) : ℝ) + (1 / 2 + x)| = |3 / 2 - (|x|)| := by
  split_ifs with hx
  · have h : ((-2 : ℤ) : ℝ) + (1 / 2 + x) = -(3 / 2 - x) := by push_cast; ring
    rw [h, abs_neg, abs_of_nonneg hx]
  · push Not at hx
    have h : ((1 : ℤ) : ℝ) + (1 / 2 + x) = 3 / 2 - -x := by push_cast; ring
    rw [h, abs_of_neg hx]

private lemma sq_three_halves_add_ite (x : ℝ) :
    (((if 0 ≤ x then (-2 : ℤ) else 1 : ℤ) : ℝ) + (1 / 2 + x)) ^ 2 = (3 / 2 - |x|) ^ 2 := by
  rw [← sq_abs, abs_three_halves_add_ite, sq_abs]

/-- **Proposition 5.1 (`prop:splitting`, Part 4, `eq:sharp-domain`, Appendix B)**: At $\tau = i$,
$a_0 = (1/2, 1/2)$, the four lowest branches are
$\frac{1}{2} \pm \varepsilon_u \pm \varepsilon_v + \varepsilon_u^2 + \varepsilon_v^2$, and they stay
strictly below all higher branches $Q_i(k + a_0 + \varepsilon)$ ($k \notin \text{squareShell1}$)
iff $2|\varepsilon_u| + |\varepsilon_v| < 1$ and $|\varepsilon_u| + 2|\varepsilon_v| < 1$.
This holds at $(0.33, 0.33)$ and fails at $(0.34, 0.34)$. -/
theorem square_sharp_domain_iff (ε : Fin 2 → ℝ) :
    (∀ k ∈ squareShell1,
      dualQuadForm squareModulus ((fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) =
        1 / 2 + (2 * (k 0 : ℝ) + 1) * ε 0 + (2 * (k 1 : ℝ) + 1) * ε 1 +
          ε 0 ^ 2 + ε 1 ^ 2) ∧
    ((∀ k₁ ∈ squareShell1, ∀ k₂ ∉ squareShell1,
      dualQuadForm squareModulus ((fun i ↦ (k₁ i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) <
        dualQuadForm squareModulus ((fun i ↦ (k₂ i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε)) ↔
      2 * |ε 0| + |ε 1| < 1 ∧ |ε 0| + 2 * |ε 1| < 1) ∧
    (2 * |(![33 / 100, 33 / 100] : Fin 2 → ℝ) 0| + |(![33 / 100, 33 / 100] : Fin 2 → ℝ) 1| < 1 ∧
      |(![33 / 100, 33 / 100] : Fin 2 → ℝ) 0| +
        2 * |(![33 / 100, 33 / 100] : Fin 2 → ℝ) 1| < 1) ∧
    ¬ (2 * |(![34 / 100, 34 / 100] : Fin 2 → ℝ) 0| + |(![34 / 100, 34 / 100] : Fin 2 → ℝ) 1| < 1 ∧
      |(![34 / 100, 34 / 100] : Fin 2 → ℝ) 0| +
        2 * |(![34 / 100, 34 / 100] : Fin 2 → ℝ) 1| < 1) := by
  have hbranch (k : Fin 2 → ℤ) (hk : k ∈ squareShell1) :
      dualQuadForm squareModulus ((fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) =
        1 / 2 + (2 * (k 0 : ℝ) + 1) * ε 0 + (2 * (k 1 : ℝ) + 1) * ε 1 + ε 0 ^ 2 + ε 1 ^ 2 := by
    rw [dualQuadForm_squareModulus]
    obtain ⟨h0 | h0, h1 | h1⟩ := (mem_squareShell1_iff k).mp hk <;> · simp [h0, h1]; ring
  refine ⟨hbranch, ?_, by norm_num, by norm_num⟩
  let M := 1 / 2 + |ε 0| + |ε 1| + ε 0 ^ 2 + ε 1 ^ 2
  have hexists_M : ∃ k₁ ∈ squareShell1,
      dualQuadForm squareModulus
        ((fun i ↦ (k₁ i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) = M := by
    refine ⟨![if 0 ≤ ε 0 then 0 else -1, if 0 ≤ ε 1 then 0 else -1], ?_, ?_⟩
    · rw [mem_squareShell1_iff]; split_ifs <;> simp
    · rw [dualQuadForm_squareModulus]
      simp only [M, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]
      rw [sq_half_add_ite, sq_half_add_ite]
      ring_nf
      simp only [sq_abs]
      ring
  have hle_M {k₁ : Fin 2 → ℤ} (hk₁ : k₁ ∈ squareShell1) :
      dualQuadForm squareModulus
        ((fun i ↦ (k₁ i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) ≤ M := by
    rw [hbranch k₁ hk₁]
    obtain ⟨h0 | h0, h1 | h1⟩ := (mem_squareShell1_iff k₁).mp hk₁ <;>
      · simp only [M, h0, h1, Int.cast_neg, Int.cast_one, Int.cast_zero]
        nlinarith [neg_abs_le (ε 0), le_abs_self (ε 0), neg_abs_le (ε 1), le_abs_self (ε 1)]
  constructor
  · intro hall
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := hexists_M
    let ku : Fin 2 → ℤ := ![if 0 ≤ ε 0 then -2 else 1, if 0 ≤ ε 1 then -1 else 0]
    let kv : Fin 2 → ℤ := ![if 0 ≤ ε 0 then -1 else 0, if 0 ≤ ε 1 then -2 else 1]
    have hku_not : ku ∉ squareShell1 := by
      rw [mem_squareShell1_iff]; simp only [ku, Matrix.cons_val_zero]; split_ifs <;> simp
    have hkv_not : kv ∉ squareShell1 := by
      rw [mem_squareShell1_iff]; simp only [kv, Matrix.cons_val_one]; split_ifs <;> simp
    have hqu :
        dualQuadForm squareModulus ((fun i ↦ (ku i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) =
          5 / 2 - 3 * |ε 0| - |ε 1| + ε 0 ^ 2 + ε 1 ^ 2 := by
      rw [dualQuadForm_squareModulus]
      simp only [ku, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]
      rw [sq_three_halves_add_ite, sq_neg_half_add_ite]
      ring_nf
      simp only [sq_abs]
      ring
    have hqv :
        dualQuadForm squareModulus ((fun i ↦ (kv i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) =
          5 / 2 - |ε 0| - 3 * |ε 1| + ε 0 ^ 2 + ε 1 ^ 2 := by
      rw [dualQuadForm_squareModulus]
      simp only [kv, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]
      rw [sq_neg_half_add_ite, sq_three_halves_add_ite]
      ring_nf
      simp only [sq_abs]
      ring
    have h1 := hall k₁ hk₁ ku hku_not
    have h2 := hall k₁ hk₁ kv hkv_not
    rw [hk₁_eq, hqu] at h1
    rw [hk₁_eq, hqv] at h2
    dsimp [M] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hdom1, hdom2⟩ k₁ hk₁ k₂ hk₂
    refine lt_of_le_of_lt (hle_M hk₁) ?_
    have he0_lt : |ε 0| < 1 / 2 := by linarith [abs_nonneg (ε 1)]
    have he1_lt : |ε 1| < 1 / 2 := by linarith [abs_nonneg (ε 0)]
    let f : ℤ → ℝ → ℝ := fun m x ↦
      ((m : ℝ) + 1 / 2) ^ 2 + 2 * ((m : ℝ) + 1 / 2) * x - 1 / 4 - |x|
    have hf_out {m : ℤ} (hm : m ≠ -1 ∧ m ≠ 0) {x : ℝ} (hx : |x| < 1 / 2) :
        2 - 4 * |x| ≤ f m x := by
      dsimp [f]
      by_cases hm2 : m = -2 ∨ m = 1
      · rcases hm2 with rfl | rfl <;>
          · simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one]
            nlinarith [neg_abs_le x, le_abs_self x]
      · push Not at hm2
        have hmid := abs_int_add_half_ge_five_halves ⟨hm2.1, hm.1, hm.2, hm2.2⟩
        have htri : |(m : ℝ) + 1 / 2| - |x| ≤ |(m : ℝ) + 1 / 2 + x| := by
          simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub ((m : ℝ) + 1 / 2) (-x)
        have hsq4 : (4 : ℝ) < ((m : ℝ) + 1 / 2 + x) ^ 2 := by
          have : (2 : ℝ) < |(m : ℝ) + 1 / 2 + x| := by linarith
          nlinarith [sq_abs ((m : ℝ) + 1 / 2 + x)]
        have hx2 : x ^ 2 < 1 / 4 := by
          nlinarith [sq_abs x, abs_nonneg x]
        have hrel : ((m : ℝ) + 1 / 2) ^ 2 + 2 * ((m : ℝ) + 1 / 2) * x - 1 / 4 - |x| =
            ((m : ℝ) + 1 / 2 + x) ^ 2 - x ^ 2 - 1 / 4 - |x| := by ring
        rw [hrel]; linarith [abs_nonneg x]
    have hf_any (m : ℤ) {x : ℝ} (hx : |x| < 1 / 2) : -2 * |x| ≤ f m x := by
      by_cases hm : m = -1 ∨ m = 0
      · dsimp [f]; rcases hm with rfl | rfl <;>
          · simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
            nlinarith [neg_abs_le x, le_abs_self x]
      · push Not at hm
        linarith [hf_out hm hx]
    have hdiff_eq :
        dualQuadForm squareModulus
            ((fun i ↦ (k₂ i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) - M =
          f (k₂ 0) (ε 0) + f (k₂ 1) (ε 1) := by
      rw [dualQuadForm_squareModulus]
      simp only [M, f, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [mem_squareShell1_iff, not_and_or] at hk₂
    have hpos : 0 < f (k₂ 0) (ε 0) + f (k₂ 1) (ε 1) := by
      rcases hk₂ with h0 | h1
      · push Not at h0
        linarith [hf_out h0 he0_lt, hf_any (k₂ 1) he1_lt]
      · push Not at h1
        linarith [hf_any (k₂ 0) he0_lt, hf_out h1 he1_lt]
    linarith

/-- **Proposition 5.1 (`prop:splitting`, Part 5, Appendix B)**: In the round $S^3$ benchmark
(`eq:round-spectrum`) around $a_0 = (1/2, 1/2)$ with $\mu = 0$, for $|\varepsilon_u| +
|\varepsilon_v| < 1/2$ the four branches are $(1 + s)(3 + s)/R^2$ ($s = \pm\varepsilon_u
\pm \varepsilon_v$) with centroid $(3 + \varepsilon_u^2 + \varepsilon_v^2)/R^2$, and they remain
the four lowest eigenvalues if and only if $|\varepsilon_u| + |\varepsilon_v| < 1/2$. This holds
at $(0.24, 0.24)$ and fails at $(0.26, 0.26)$. -/
theorem round_sharp_domain_iff {R : ℝ} (hR : 0 < R) (ε : Fin 2 → ℝ) :
    (|ε 0| + |ε 1| < 1 / 2 →
      (∀ k ∈ squareShell1,
        let s := (2 * (k 0 : ℝ) + 1) * ε 0 + (2 * (k 1 : ℝ) + 1) * ε 1
        roundEigenvalue R 0 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) = (1 + s) * (3 + s) / R ^ 2) ∧
      ((squareShell1.card : ℝ)⁻¹ *
          ∑ k ∈ squareShell1, roundEigenvalue R 0 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) =
        (3 + ε 0 ^ 2 + ε 1 ^ 2) / R ^ 2)) ∧
    ((∀ k ∈ squareShell1, ∀ x : ℕ × ℤ × ℤ, ¬ (x.1 = 0 ∧ ![x.2.1, x.2.2] ∈ squareShell1) →
      roundEigenvalue R 0 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) <
        roundEigenvalue R 0 x.1 x.2.1 x.2.2 (![1 / 2, 1 / 2] + ε)) ↔
      |ε 0| + |ε 1| < 1 / 2) ∧
    (|(![24 / 100, 24 / 100] : Fin 2 → ℝ) 0| + |(![24 / 100, 24 / 100] : Fin 2 → ℝ) 1| < 1 / 2) ∧
    ¬ (|(![26 / 100, 26 / 100] : Fin 2 → ℝ) 0| +
        |(![26 / 100, 26 / 100] : Fin 2 → ℝ) 1| < 1 / 2) := by
  have hbranch_of_half (h0 : |ε 0| ≤ 1 / 2) (h1 : |ε 1| ≤ 1 / 2) {k : Fin 2 → ℤ}
      (hk : k ∈ squareShell1) :
      roundEll 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) =
        1 + (2 * (k 0 : ℝ) + 1) * ε 0 + (2 * (k 1 : ℝ) + 1) * ε 1 := by
    have he0 := abs_le.mp h0; have he1 := abs_le.mp h1
    rw [roundEll_def]
    simp only [Nat.cast_zero, mul_zero, zero_add, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    obtain ⟨hk0 | hk0, hk1 | hk1⟩ := (mem_squareShell1_iff k).mp hk
    · simp only [hk0, hk1, Int.cast_neg, Int.cast_one]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · simp only [hk0, hk1, Int.cast_neg, Int.cast_one, Int.cast_zero]
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    · simp only [hk0, hk1, Int.cast_neg, Int.cast_one, Int.cast_zero]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    · simp only [hk0, hk1, Int.cast_zero]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro hdom
    have h0 : |ε 0| ≤ 1 / 2 := by linarith [abs_nonneg (ε 1)]
    have h1 : |ε 1| ≤ 1 / 2 := by linarith [abs_nonneg (ε 0)]
    have hbranch_eig : ∀ k ∈ squareShell1,
        roundEigenvalue R 0 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) =
          (1 + ((2 * (k 0 : ℝ) + 1) * ε 0 + (2 * (k 1 : ℝ) + 1) * ε 1)) *
            (3 + ((2 * (k 0 : ℝ) + 1) * ε 0 + (2 * (k 1 : ℝ) + 1) * ε 1)) / R ^ 2 := by
      intro k hk
      rw [roundEigenvalue_def, hbranch_of_half h0 h1 hk, zero_pow two_ne_zero, add_zero]
      ring
    refine ⟨hbranch_eig, ?_⟩
    have hsum : ∑ k ∈ squareShell1,
        roundEigenvalue R 0 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) =
        4 * ((3 + ε 0 ^ 2 + ε 1 ^ 2) / R ^ 2) := by
      have h00 := hbranch_eig ![0, 0] (by decide)
      have h0m1 := hbranch_eig ![0, -1] (by decide)
      have hm10 := hbranch_eig ![-1, 0] (by decide)
      have hm1m1 := hbranch_eig ![-1, -1] (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_neg,
        Int.cast_one] at h00 h0m1 hm10 hm1m1
      simp only [squareShell1]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h00, h0m1, hm10, hm1m1]
      ring
    rw [hsum, squareShell1_card]; norm_num; ring
  · have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    constructor
    · intro hall
      let kmax : Fin 2 → ℤ := ![if 0 ≤ ε 0 then 0 else -1, if 0 ≤ ε 1 then 0 else -1]
      have hkmax_mem : kmax ∈ squareShell1 := by
        rw [mem_squareShell1_iff]; simp only [kmax, Matrix.cons_val_zero, Matrix.cons_val_one]
        split_ifs <;> simp
      have hℓ_max : roundEll 0 (kmax 0) (kmax 1) (![1 / 2, 1 / 2] + ε) = 1 + |ε 0| + |ε 1| := by
        rw [roundEll_def]
        simp only [kmax, Nat.cast_zero, mul_zero, zero_add, Pi.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [abs_half_add_ite, abs_half_add_ite]; ring
      let m_int : ℤ := if 0 ≤ ε 0 then -2 else 1
      let n_int : ℤ := if 0 ≤ ε 1 then -2 else 1
      have hnot1 : ¬ ((0 : ℕ) = 0 ∧ ![m_int, kmax 1] ∈ squareShell1) := by
        rw [mem_squareShell1_iff]; simp only [m_int, Matrix.cons_val_zero]; split_ifs <;> simp
      have hnot2 : ¬ ((0 : ℕ) = 0 ∧ ![kmax 0, n_int] ∈ squareShell1) := by
        rw [mem_squareShell1_iff]; simp only [n_int, Matrix.cons_val_one]; split_ifs <;> simp
      have h1 := hall kmax hkmax_mem (0, m_int, kmax 1) hnot1
      have h2 := hall kmax hkmax_mem (0, kmax 0, n_int) hnot2
      simp only [roundEigenvalue_def, zero_pow two_ne_zero, add_zero,
        div_lt_div_iff_of_pos_right hR2] at h1 h2
      have hℓ1 : roundEll 0 m_int (kmax 1) (![1 / 2, 1 / 2] + ε) =
          |3 / 2 - (|ε 0|)| + (1 / 2 + |ε 1|) := by
        rw [roundEll_def]
        simp only [m_int, kmax, Nat.cast_zero, mul_zero, zero_add, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_three_halves_add_ite, abs_half_add_ite]
      have hℓ2 : roundEll 0 (kmax 0) n_int (![1 / 2, 1 / 2] + ε) =
          (1 / 2 + |ε 0|) + |3 / 2 - (|ε 1|)| := by
        rw [roundEll_def]
        simp only [n_int, kmax, Nat.cast_zero, mul_zero, zero_add, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_half_add_ite, abs_three_halves_add_ite]
      rw [hℓ_max, hℓ1] at h1
      rw [hℓ_max, hℓ2] at h2
      have he0_half : |ε 0| < 1 / 2 := by
        have hlt : 1 + |ε 0| + |ε 1| < |3 / 2 - (|ε 0|)| + (1 / 2 + |ε 1|) := by
          by_contra! hle
          nlinarith [abs_nonneg (ε 0), abs_nonneg (ε 1), abs_nonneg (3 / 2 - (|ε 0|))]
        rcases le_or_gt (3 / 2) |ε 0| with hge | hlt3
        · rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hlt
          linarith only [hlt]
        · rw [abs_of_pos (sub_pos.mpr hlt3)] at hlt
          linarith only [hlt]
      have he1_half : |ε 1| < 1 / 2 := by
        have hlt : 1 + |ε 0| + |ε 1| < (1 / 2 + |ε 0|) + |3 / 2 - (|ε 1|)| := by
          by_contra! hle
          nlinarith [abs_nonneg (ε 0), abs_nonneg (ε 1), abs_nonneg (3 / 2 - (|ε 1|))]
        rcases le_or_gt (3 / 2) |ε 1| with hge | hlt3
        · rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hlt
          linarith only [hlt]
        · rw [abs_of_pos (sub_pos.mpr hlt3)] at hlt
          linarith only [hlt]
      let n_flip : ℤ := if 0 ≤ ε 1 then -1 else 0
      have hnot12 : ¬ ((0 : ℕ) = 0 ∧ ![m_int, n_flip] ∈ squareShell1) := by
        rw [mem_squareShell1_iff]; simp only [m_int, Matrix.cons_val_zero]; split_ifs <;> simp
      have h12 := hall kmax hkmax_mem (0, m_int, n_flip) hnot12
      simp only [roundEigenvalue_def, zero_pow two_ne_zero, add_zero,
        div_lt_div_iff_of_pos_right hR2] at h12
      have hℓ12 : roundEll 0 m_int n_flip (![1 / 2, 1 / 2] + ε) = 2 - |ε 0| - |ε 1| := by
        rw [roundEll_def]
        simp only [m_int, n_flip, Nat.cast_zero, mul_zero, zero_add, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hp0 : 0 < 3 / 2 - |ε 0| := by linarith only [he0_half]
        have hp1 : 0 < 1 / 2 - |ε 1| := by linarith only [he1_half]
        rw [abs_three_halves_add_ite, abs_neg_half_add_ite, abs_of_pos hp0, abs_of_pos hp1]
        ring
      rw [hℓ_max, hℓ12] at h12
      have h12_lt : 1 + |ε 0| + |ε 1| < 2 - |ε 0| - |ε 1| := by
        by_contra! hle
        nlinarith [abs_nonneg (ε 0), abs_nonneg (ε 1)]
      linarith only [h12_lt]
    · intro hdom k hk ⟨j, m, n⟩ hnot
      have h0 : |ε 0| ≤ 1 / 2 := by linarith [abs_nonneg (ε 1)]
      have h1 : |ε 1| ≤ 1 / 2 := by linarith [abs_nonneg (ε 0)]
      have hℓ_low : roundEll 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε) < 3 / 2 := by
        rw [hbranch_of_half h0 h1 hk]
        obtain ⟨hk0 | hk0, hk1 | hk1⟩ := (mem_squareShell1_iff k).mp hk <;>
          · simp only [hk0, hk1, Int.cast_neg, Int.cast_one, Int.cast_zero]
            linarith [neg_abs_le (ε 0), le_abs_self (ε 0), neg_abs_le (ε 1), le_abs_self (ε 1)]
      have hm_base (r : ℤ) (x : ℝ) : 1 / 2 - |x| ≤ |(r : ℝ) + 1 / 2 + x| := by
        have htri : |(r : ℝ) + 1 / 2| - |x| ≤ |(r : ℝ) + 1 / 2 + x| := by
          simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub ((r : ℝ) + 1 / 2) (-x)
        linarith [abs_int_add_half_ge_one_half r]
      have hℓ_high : 3 / 2 < roundEll j m n (![1 / 2, 1 / 2] + ε) := by
        rcases j with _ | j'
        · rw [mem_squareShell1_iff] at hnot
          simp only [true_and, Matrix.cons_val_zero, Matrix.cons_val_one, not_and_or] at hnot
          rw [roundEll_def]
          simp only [Nat.cast_zero, mul_zero, zero_add, Pi.add_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, ← add_assoc]
          rcases hnot with hm | hn
          · push Not at hm
            have htri : |(m : ℝ) + 1 / 2| - |ε 0| ≤ |(m : ℝ) + 1 / 2 + ε 0| := by
              simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub ((m : ℝ) + 1 / 2) (-ε 0)
            have hm3 := abs_int_add_half_ge_three_halves hm
            linarith [hm_base n (ε 1)]
          · push Not at hn
            have htri : |(n : ℝ) + 1 / 2| - |ε 1| ≤ |(n : ℝ) + 1 / 2 + ε 1| := by
              simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub ((n : ℝ) + 1 / 2) (-ε 1)
            have hn3 := abs_int_add_half_ge_three_halves hn
            linarith [hm_base m (ε 0)]
        · rw [roundEll_def]
          simp only [Nat.cast_succ, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            ← add_assoc]
          have hj' : (0 : ℝ) ≤ (j' : ℝ) := Nat.cast_nonneg j'
          linarith [hm_base m (ε 0), hm_base n (ε 1)]
      rw [roundEigenvalue_def, roundEigenvalue_def, zero_pow two_ne_zero, add_zero, add_zero]
      have hnn := roundEll_nonneg 0 (k 0) (k 1) (![1 / 2, 1 / 2] + ε)
      exact div_lt_div_of_pos_right (by nlinarith) hR2

/-- **Remark 5.2 (`rem:no-signature`)**: For every rectangular modulus $\tau = i t$ ($t > 0$)
at the antiperiodic deep hole $a_0 = (1/2, 1/2)$, the four nearest offsets $k + a_0$
($k \in \text{squareShell1}$) sum to zero, and the centroid has gradient $0$ at $\varepsilon = 0$
and exact Hessian $2 G_{it}^{-1}$. -/
theorem rectangular_centroid_hessian {t : ℝ} (ht : 0 < t) (u v : Fin 2 → ℝ) :
    (∑ k ∈ squareShell1, (fun i : Fin 2 ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) = 0) ∧
    (∀ ε : Fin 2 → ℝ,
      ((squareShell1.card : ℝ)⁻¹) *
        ∑ k ∈ squareShell1, dualQuadForm (imaginaryModulus ht)
          ((fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε) =
      minDualQuad (imaginaryModulus ht) ![1 / 2, 1 / 2] +
        dualQuadForm (imaginaryModulus ht) ε) ∧
    (fderiv ℝ (fun ε ↦ ((squareShell1.card : ℝ)⁻¹) *
        ∑ k ∈ squareShell1, dualQuadForm (imaginaryModulus ht)
          ((fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε)) 0 = 0) ∧
    (fderiv ℝ (fun ε ↦ fderiv ℝ (fun x ↦ ((squareShell1.card : ℝ)⁻¹) *
        ∑ k ∈ squareShell1, dualQuadForm (imaginaryModulus ht)
          ((fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + x)) ε u) 0 v =
      2 * (u ⬝ᵥ (invGramMatrix (imaginaryModulus ht) *ᵥ v))) := by
  have hw_val : ∀ k ∈ squareShell1,
      dualQuadForm (imaginaryModulus ht)
        (fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) =
      minDualQuad (imaginaryModulus ht) ![1 / 2, 1 / 2] := by
    intro k hk
    rw [minDualQuad_imaginary_axis ht, dualQuadForm_eq_eval, dualQuadEval_def]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, imaginaryModulus_re,
      imaginaryModulus_im, Matrix.cons_val_zero, Matrix.cons_val_one, distInt_half, mul_zero,
      zero_sub, neg_sq]
    have ht0 : t ≠ 0 := ht.ne'
    obtain ⟨h0 | h0, h1 | h1⟩ := (mem_squareShell1_iff k).mp hk <;>
      · simp only [h0, h1, Int.cast_neg, Int.cast_one, Int.cast_zero]; field_simp; ring
  have hcent : (fun ε : Fin 2 → ℝ ↦ ((squareShell1.card : ℝ)⁻¹) *
      ∑ k ∈ squareShell1, dualQuadForm (imaginaryModulus ht)
        ((fun i ↦ (k i : ℝ) + (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) + ε)) =
      fun ε ↦ minDualQuad (imaginaryModulus ht) ![1 / 2, 1 / 2] +
        dualQuadForm (imaginaryModulus ht) ε :=
    funext fun ε ↦ centroid_dualQuadForm_eq (imaginaryModulus ht) ![1 / 2, 1 / 2]
      squareShell1 (by decide) _ hw_val square_shell_data.2.2 ε
  obtain ⟨hgrad, hhess⟩ := centroid_grad_zero_and_hessian (imaginaryModulus ht)
    (minDualQuad (imaginaryModulus ht) ![1 / 2, 1 / 2]) u v
  refine ⟨square_shell_data.2.2, fun ε ↦ congrFun hcent ε, ?_, ?_⟩
  · rw [hcent]; exact hgrad
  · simp_rw [hcent]; exact hhess

end Papers.arxiv_2608_16501
