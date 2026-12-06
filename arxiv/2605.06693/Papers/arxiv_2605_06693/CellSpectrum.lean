module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06693.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed Neumann–Dirichlet Cell Spectrum and Extremal Lateral Spectral Scale

Formalization of Sections 8.1–8.2 (`sec:plate-compatible-cells`, `sec:extremal-lateral-scale`)
of `arXiv:2605.06693v1` (*A Quadratic-Form Representation of the Scalar Casimir Trace from
Codimension-Three Riesz Reduction*):
- Mixed Neumann–Dirichlet Laplacian eigenvalues `mixedCellEigenvalue`
  ($\lambda_{m,n,r}^{\mathrm{cell}}$) and normalized separated eigenfunctions
  `mixedCellEigenfunction` on
  $R_{\ell_1, \ell_2, a} = [0, \ell_1] \times [0, \ell_2] \times [0, a]$,
  including boundary conditions, eigenvalue equation, $L^2$-orthonormality, and Dirichlet energy.
- Extremal lateral spectral scale selection (`spectral_selection_cube` and `aspect_ratio_gap`):
  uniqueness of the cubical cell $C_a = [0, a]^3$ as the plate-scale saturated cell maximizing
  $\mu_\parallel(\ell_1, \ell_2)$ under $\ell_1 \ell_2 = a^2$.

## Main declarations

- `Papers.arxiv_2605_06693.mixedCellEigenvalue`, `neumannMode1D`, `dirichletMode1D`,
  `mixedCellEigenfunction`
- `Papers.arxiv_2605_06693.mixedCellEigenvalue_pos`,
  `mixedCellEigenfunction_dirichlet_bc`, `mixedCellEigenfunction_neumann_bc`,
  `mixedCellEigenfunction_laplacian`, `neumannMode1D_orthonormal`,
  `dirichletMode1D_orthonormal`, `mixedCellEigenfunction_orthonormal`,
  `mixedCellEigenfunction_dirichletEnergy`
- `Papers.arxiv_2605_06693.firstLateralNeumannScale_eq_div_max_sq`,
  `isPlateScaleSaturated_iff_eq_cube`, `spectral_selection_cube`, `aspect_ratio_gap`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v1`):
- Section 8.1: `lem:mixed-cell-spectrum`
  (mixed Neumann–Dirichlet cell eigenvalues and separated eigenmodes).
- Section 8.2: `def:plate-scale-saturation`,
  `prop:spectral-selection-cube` (lateral gap upper bound, maximum, and cubical equality),
  `cor:aspect-ratio-gap` (aspect-ratio spectral gap).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_06693

/-! ### 1. Mixed Neumann–Dirichlet Cell Spectrum and Separated Eigenfunctions -/

/-- Mixed Neumann–Dirichlet Laplacian eigenvalue
$\lambda_{m,n,r}^{\mathrm{cell}} = \pi^2 m^2 / \ell_1^2 + \pi^2 n^2 / \ell_2^2 +
\pi^2 (r + 1)^2 / a^2$ on $R_{\ell_1, \ell_2, a}$, indexed by $m, n \in \mathbb{N}_0$ and
$r + 1 \in \mathbb{N}_+$. -/
@[expose] noncomputable def mixedCellEigenvalue (ℓ₁ ℓ₂ a : ℝ) (m n r : ℕ) : ℝ :=
  Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ₁ ^ 2 +
    Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2 +
    Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2

theorem mixedCellEigenvalue_def (ℓ₁ ℓ₂ a : ℝ) (m n r : ℕ) :
    mixedCellEigenvalue ℓ₁ ℓ₂ a m n r =
      Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ₁ ^ 2 +
        Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2 +
        Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 :=
  rfl

/-- $L^2(0, \ell)$-normalized one-dimensional Neumann Laplacian eigenfunction:
$\ell^{-1/2}$ for $m = 0$ and $\sqrt{2/\ell}\cos(\pi m x / \ell)$ for $m \ge 1$. -/
@[expose] noncomputable def neumannMode1D (ℓ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then (Real.sqrt ℓ)⁻¹
  else Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (m : ℝ) * x / ℓ)

theorem neumannMode1D_def (ℓ : ℝ) (m : ℕ) (x : ℝ) :
    neumannMode1D ℓ m x =
      if m = 0 then (Real.sqrt ℓ)⁻¹
      else Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (m : ℝ) * x / ℓ) :=
  rfl

/-- $L^2(0, a)$-normalized one-dimensional Dirichlet Laplacian eigenfunction:
$\sqrt{2/a}\sin(\pi (r + 1) z / a)$ for $r \in \mathbb{N}$. -/
@[expose] noncomputable def dirichletMode1D (a : ℝ) (r : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (2 / a) * Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a)

theorem dirichletMode1D_def (a : ℝ) (r : ℕ) (z : ℝ) :
    dirichletMode1D a r z =
      Real.sqrt (2 / a) * Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) :=
  rfl

/-- $L^2$-normalized separated eigenfunction
$\phi_{m,n,r}(x, y, z) = \psi_{N,\ell_1,m}(x)\,\psi_{N,\ell_2,n}(y)\,\psi_{D,a,r}(z)$
of the mixed Neumann–Dirichlet Laplacian $L_{\ell_1,\ell_2,a}^{\mathrm{cell}}$. -/
@[expose] noncomputable def mixedCellEigenfunction (ℓ₁ ℓ₂ a : ℝ) (m n r : ℕ) (x y z : ℝ) : ℝ :=
  neumannMode1D ℓ₁ m x * neumannMode1D ℓ₂ n y * dirichletMode1D a r z

theorem mixedCellEigenfunction_def (ℓ₁ ℓ₂ a : ℝ) (m n r : ℕ) (x y z : ℝ) :
    mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z =
      neumannMode1D ℓ₁ m x * neumannMode1D ℓ₂ n y * dirichletMode1D a r z :=
  rfl

/-- Every mixed-cell eigenvalue is bounded below by the lowest transverse Dirichlet scale
$\lambda_\perp(a) = \pi^2 / a^2$. -/
theorem firstTransverseDirichletScale_le_mixedCellEigenvalue
    {ℓ₁ ℓ₂ a : ℝ} (ha : 0 < a) (m n r : ℕ) :
    firstTransverseDirichletScale a ≤ mixedCellEigenvalue ℓ₁ ℓ₂ a m n r := by
  rw [firstTransverseDirichletScale_def, mixedCellEigenvalue_def]
  have h1 : 0 ≤ Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ₁ ^ 2 := by positivity
  have h2 : 0 ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2 := by positivity
  have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    nlinarith
  have h3 : Real.pi ^ 2 / a ^ 2 ≤ Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 := by
    gcongr
    nlinarith [sq_nonneg Real.pi]
  linarith

/-- Strict positivity of every mixed-cell eigenvalue for $a > 0$. -/
theorem mixedCellEigenvalue_pos {ℓ₁ ℓ₂ a : ℝ} (ha : 0 < a) (m n r : ℕ) :
    0 < mixedCellEigenvalue ℓ₁ ℓ₂ a m n r := by
  have hpos : 0 < firstTransverseDirichletScale a := by
    rw [firstTransverseDirichletScale_def]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  exact lt_of_lt_of_le hpos (firstTransverseDirichletScale_le_mixedCellEigenvalue ha m n r)

/-- The lowest mixed-cell eigenvalue $(m, n, r) = (0, 0, 0)$ equals $\lambda_\perp(a)$. -/
theorem mixedCellEigenvalue_zero_zero_zero (ℓ₁ ℓ₂ a : ℝ) :
    mixedCellEigenvalue ℓ₁ ℓ₂ a 0 0 0 = firstTransverseDirichletScale a := by
  rw [mixedCellEigenvalue_def, firstTransverseDirichletScale_def]
  simp

/-- Any mode with nontrivial lateral index $(m, n) \ne (0, 0)$ has eigenvalue at least
$\lambda_\perp(a) + \mu_\parallel(\ell_1, \ell_2)$. -/
theorem firstLateralNeumannScale_add_le_mixedCellEigenvalue
    {ℓ₁ ℓ₂ a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m ≠ 0 ∨ n ≠ 0) (r : ℕ) :
    firstTransverseDirichletScale a + firstLateralNeumannScale ℓ₁ ℓ₂ ≤
      mixedCellEigenvalue ℓ₁ ℓ₂ a m n r := by
  rw [firstTransverseDirichletScale_def, firstLateralNeumannScale_def, mixedCellEigenvalue_def]
  have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    nlinarith
  have h3 : Real.pi ^ 2 / a ^ 2 ≤ Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 := by
    gcongr
    nlinarith [sq_nonneg Real.pi]
  rcases hmn with hm | hn
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      nlinarith
    have h1 : min (Real.pi ^ 2 / ℓ₁ ^ 2) (Real.pi ^ 2 / ℓ₂ ^ 2) ≤
        Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ₁ ^ 2 := by
      refine le_trans (min_le_left _ _) ?_
      gcongr
      nlinarith [sq_nonneg Real.pi]
    have h2 : 0 ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2 := by positivity
    linarith
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
    have h2 : min (Real.pi ^ 2 / ℓ₁ ^ 2) (Real.pi ^ 2 / ℓ₂ ^ 2) ≤
        Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2 := by
      refine le_trans (min_le_right _ _) ?_
      gcongr
      nlinarith [sq_nonneg Real.pi]
    have h1 : 0 ≤ Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ₁ ^ 2 := by positivity
    linarith

/-- One-dimensional Dirichlet eigenfunctions vanish at $z = 0$ and $z = a$. -/
theorem dirichletMode1D_zero (a : ℝ) (r : ℕ) : dirichletMode1D a r 0 = 0 := by
  simp [dirichletMode1D_def]

theorem dirichletMode1D_right {a : ℝ} (ha : a ≠ 0) (r : ℕ) : dirichletMode1D a r a = 0 := by
  rw [dirichletMode1D_def]
  have harg : Real.pi * ((r + 1 : ℕ) : ℝ) * a / a = ((r + 1 : ℕ) : ℝ) * Real.pi := by
    field_simp
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Dirichlet boundary conditions on the physical plate faces $z = 0$ and $z = a$
(`lem:mixed-cell-spectrum`). -/
theorem mixedCellEigenfunction_dirichlet_bc
    {ℓ₁ ℓ₂ a : ℝ} (ha : a ≠ 0) (m n r : ℕ) (x y : ℝ) :
    mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y 0 = 0 ∧
      mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y a = 0 := by
  simp [mixedCellEigenfunction_def, dirichletMode1D_zero, dirichletMode1D_right ha]

private theorem hasDerivAt_neumannMode1D (ℓ : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (neumannMode1D ℓ m)
      (if m = 0 then 0
       else -Real.sqrt (2 / ℓ) * (Real.pi * (m : ℝ) / ℓ) *
         Real.sin (Real.pi * (m : ℝ) * x / ℓ)) x := by
  by_cases hm : m = 0
  · subst hm
    have hfn : neumannMode1D ℓ 0 = fun _ ↦ (Real.sqrt ℓ)⁻¹ := by
      ext y
      simp [neumannMode1D_def]
    rw [hfn]
    simpa using hasDerivAt_const x (Real.sqrt ℓ)⁻¹
  · have hfn : neumannMode1D ℓ m = fun y ↦
        Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (m : ℝ) * y / ℓ) := by
      ext y
      simp [neumannMode1D_def, hm]
    rw [hfn, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))]
    have hlin0 : HasDerivAt (fun y : ℝ ↦ (Real.pi * (m : ℝ) / ℓ) * y)
        (Real.pi * (m : ℝ) / ℓ) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi * (m : ℝ) / ℓ)
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * (m : ℝ) * y / ℓ)
        (Real.pi * (m : ℝ) / ℓ) x :=
      hlin0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * (m : ℝ) * y / ℓ))
        (-Real.sin (Real.pi * (m : ℝ) * x / ℓ) * (Real.pi * (m : ℝ) / ℓ)) x :=
      (Real.hasDerivAt_cos _).comp x hlin
    convert hcos.const_mul (Real.sqrt (2 / ℓ)) using 1
    ring

private lemma hasDerivAt_dirichlet_angle (a : ℝ) (r : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * ((r + 1 : ℕ) : ℝ) * t / a)
      (Real.pi * ((r + 1 : ℕ) : ℝ) / a) z := by
  have hlin0 : HasDerivAt (fun t : ℝ ↦ (Real.pi * ((r + 1 : ℕ) : ℝ) / a) * t)
      (Real.pi * ((r + 1 : ℕ) : ℝ) / a) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi * ((r + 1 : ℕ) : ℝ) / a)
  exact hlin0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)

private theorem hasDerivAt_dirichletMode1D (a : ℝ) (r : ℕ) (z : ℝ) :
    HasDerivAt (dirichletMode1D a r)
      (Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a) *
        Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a)) z := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * t / a))
      (Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) *
        (Real.pi * ((r + 1 : ℕ) : ℝ) / a)) z :=
    (Real.hasDerivAt_sin _).comp z (hasDerivAt_dirichlet_angle a r z)
  have hfn : dirichletMode1D a r = fun t ↦
      Real.sqrt (2 / a) * Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * t / a) := by
    ext t
    exact dirichletMode1D_def a r t
  rw [hfn]
  convert hsin.const_mul (Real.sqrt (2 / a)) using 1
  ring

/-- One-dimensional Neumann eigenfunctions have vanishing derivative at $x = 0$ and $x = \ell$. -/
theorem deriv_neumannMode1D_zero (ℓ : ℝ) (m : ℕ) : deriv (neumannMode1D ℓ m) 0 = 0 := by
  rw [(hasDerivAt_neumannMode1D ℓ m 0).deriv]
  split_ifs <;> simp

theorem deriv_neumannMode1D_right {ℓ : ℝ} (hℓ : ℓ ≠ 0) (m : ℕ) :
    deriv (neumannMode1D ℓ m) ℓ = 0 := by
  rw [(hasDerivAt_neumannMode1D ℓ m ℓ).deriv]
  split_ifs with hm
  · rfl
  · have harg : Real.pi * (m : ℝ) * ℓ / ℓ = (m : ℝ) * Real.pi := by field_simp
    rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Neumann boundary conditions on the artificial lateral faces $x = 0, \ell_1$ and
$y = 0, \ell_2$ (`lem:mixed-cell-spectrum`). -/
theorem mixedCellEigenfunction_neumann_bc
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (m n r : ℕ) (x y z : ℝ) :
    deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) 0 = 0 ∧
      deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) ℓ₁ = 0 ∧
      deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) 0 = 0 ∧
      deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) ℓ₂ = 0 := by
  have hx : ∀ x₀, deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) x₀ =
      deriv (neumannMode1D ℓ₁ m) x₀ * (neumannMode1D ℓ₂ n y * dirichletMode1D a r z) := by
    intro x₀
    have hfn : (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) =
        fun x' ↦ neumannMode1D ℓ₁ m x' * (neumannMode1D ℓ₂ n y * dirichletMode1D a r z) := by
      ext x'
      simp only [mixedCellEigenfunction_def, mul_assoc]
    rw [hfn]
    exact ((hasDerivAt_neumannMode1D ℓ₁ m x₀).differentiableAt.hasDerivAt.mul_const _).deriv
  have hy : ∀ y₀, deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) y₀ =
      neumannMode1D ℓ₁ m x * (deriv (neumannMode1D ℓ₂ n) y₀ * dirichletMode1D a r z) := by
    intro y₀
    have hfn : (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) =
        fun y' ↦ neumannMode1D ℓ₁ m x * (neumannMode1D ℓ₂ n y' * dirichletMode1D a r z) := by
      ext y'
      simp only [mixedCellEigenfunction_def, mul_assoc]
    rw [hfn]
    exact (((hasDerivAt_neumannMode1D ℓ₂ n y₀).differentiableAt.hasDerivAt.mul_const
      _).const_mul _).deriv
  simp [hx, hy, deriv_neumannMode1D_zero, deriv_neumannMode1D_right hℓ₁,
    deriv_neumannMode1D_right hℓ₂]

/-- Second derivative of the one-dimensional Neumann mode. -/
theorem deriv_deriv_neumannMode1D (ℓ : ℝ) (m : ℕ) (x : ℝ) :
    deriv (deriv (neumannMode1D ℓ m)) x =
      -(Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ ^ 2) * neumannMode1D ℓ m x := by
  have hd1 : deriv (neumannMode1D ℓ m) = fun y ↦
      if m = 0 then 0
      else -Real.sqrt (2 / ℓ) * (Real.pi * (m : ℝ) / ℓ) *
        Real.sin (Real.pi * (m : ℝ) * y / ℓ) := by
    ext y
    exact (hasDerivAt_neumannMode1D ℓ m y).deriv
  rw [hd1]
  by_cases hm : m = 0
  · subst hm
    simp [neumannMode1D_def]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), neumannMode1D_def]
    have hlin0 : HasDerivAt (fun y : ℝ ↦ (Real.pi * (m : ℝ) / ℓ) * y)
        (Real.pi * (m : ℝ) / ℓ) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi * (m : ℝ) / ℓ)
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * (m : ℝ) * y / ℓ)
        (Real.pi * (m : ℝ) / ℓ) x :=
      hlin0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * (m : ℝ) * y / ℓ))
        (Real.cos (Real.pi * (m : ℝ) * x / ℓ) * (Real.pi * (m : ℝ) / ℓ)) x :=
      (Real.hasDerivAt_sin _).comp x hlin
    rw [(hsin.const_mul (-Real.sqrt (2 / ℓ) * (Real.pi * (m : ℝ) / ℓ))).deriv]
    ring

/-- Second derivative of the one-dimensional Dirichlet mode. -/
theorem deriv_deriv_dirichletMode1D (a : ℝ) (r : ℕ) (z : ℝ) :
    deriv (deriv (dirichletMode1D a r)) z =
      -(Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2) * dirichletMode1D a r z := by
  have hd1 : deriv (dirichletMode1D a r) = fun y ↦
      Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a) *
        Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * y / a) := by
    ext y
    exact (hasDerivAt_dirichletMode1D a r y).deriv
  rw [hd1, dirichletMode1D_def]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * t / a))
      (-Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) *
        (Real.pi * ((r + 1 : ℕ) : ℝ) / a)) z :=
    (Real.hasDerivAt_cos _).comp z (hasDerivAt_dirichlet_angle a r z)
  rw [(hcos.const_mul (Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a))).deriv]
  ring

/-- Eigenvalue equation $-\Delta \phi_{m,n,r} = \lambda_{m,n,r}^{\mathrm{cell}} \phi_{m,n,r}$
for the separated mixed-cell modes (`lem:mixed-cell-spectrum`). -/
theorem mixedCellEigenfunction_laplacian (ℓ₁ ℓ₂ a : ℝ) (m n r : ℕ) (x y z : ℝ) :
    -(deriv (deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z)) x +
      deriv (deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z)) y +
      deriv (deriv (fun z' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z')) z) =
      mixedCellEigenvalue ℓ₁ ℓ₂ a m n r * mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z := by
  have hx1 : deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) =
      fun x' ↦ deriv (neumannMode1D ℓ₁ m) x' * (neumannMode1D ℓ₂ n y * dirichletMode1D a r z) := by
    ext x'
    have hfn : (fun t ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r t y z) =
        fun t ↦ neumannMode1D ℓ₁ m t * (neumannMode1D ℓ₂ n y * dirichletMode1D a r z) := by
      ext t
      simp only [mixedCellEigenfunction_def, mul_assoc]
    rw [hfn]
    exact ((hasDerivAt_neumannMode1D ℓ₁ m x').differentiableAt.hasDerivAt.mul_const _).deriv
  have hx2 : deriv (deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z)) x =
      deriv (deriv (neumannMode1D ℓ₁ m)) x * (neumannMode1D ℓ₂ n y * dirichletMode1D a r z) := by
    rw [hx1]
    have hd : HasDerivAt (deriv (neumannMode1D ℓ₁ m))
        (deriv (deriv (neumannMode1D ℓ₁ m)) x) x := by
      by_cases hm : m = 0
      · subst hm
        have : deriv (neumannMode1D ℓ₁ 0) = fun _ ↦ 0 := by
          ext t
          exact (hasDerivAt_neumannMode1D ℓ₁ 0 t).deriv
        rw [this]
        simpa using hasDerivAt_const x (0 : ℝ)
      · have : deriv (neumannMode1D ℓ₁ m) = fun t ↦
            -Real.sqrt (2 / ℓ₁) * (Real.pi * (m : ℝ) / ℓ₁) *
              Real.sin (Real.pi * (m : ℝ) * t / ℓ₁) := by
          ext t
          rw [(hasDerivAt_neumannMode1D ℓ₁ m t).deriv,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))]
        rw [this]
        have hlin0 : HasDerivAt (fun t : ℝ ↦ (Real.pi * (m : ℝ) / ℓ₁) * t)
            (Real.pi * (m : ℝ) / ℓ₁) x := by
          simpa using (hasDerivAt_id x).const_mul (Real.pi * (m : ℝ) / ℓ₁)
        have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (m : ℝ) * t / ℓ₁)
            (Real.pi * (m : ℝ) / ℓ₁) x :=
          hlin0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
        have hsin : HasDerivAt (fun t : ℝ ↦
              -Real.sqrt (2 / ℓ₁) * (Real.pi * (m : ℝ) / ℓ₁) *
                Real.sin (Real.pi * (m : ℝ) * t / ℓ₁))
            (-Real.sqrt (2 / ℓ₁) * (Real.pi * (m : ℝ) / ℓ₁) *
              (Real.cos (Real.pi * (m : ℝ) * x / ℓ₁) * (Real.pi * (m : ℝ) / ℓ₁))) x :=
          ((Real.hasDerivAt_sin _).comp x hlin).const_mul
            (-Real.sqrt (2 / ℓ₁) * (Real.pi * (m : ℝ) / ℓ₁))
        rw [hsin.deriv]
        exact hsin
    exact (hd.mul_const _).deriv
  have hy1 : deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) =
      fun y' ↦ neumannMode1D ℓ₁ m x * (deriv (neumannMode1D ℓ₂ n) y' * dirichletMode1D a r z) := by
    ext y'
    have hfn : (fun t ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x t z) =
        fun t ↦ neumannMode1D ℓ₁ m x * (neumannMode1D ℓ₂ n t * dirichletMode1D a r z) := by
      ext t
      simp only [mixedCellEigenfunction_def, mul_assoc]
    rw [hfn]
    exact (((hasDerivAt_neumannMode1D ℓ₂ n y').differentiableAt.hasDerivAt.mul_const
      _).const_mul _).deriv
  have hy2 : deriv (deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z)) y =
      neumannMode1D ℓ₁ m x * (deriv (deriv (neumannMode1D ℓ₂ n)) y * dirichletMode1D a r z) := by
    rw [hy1]
    have hd : HasDerivAt (deriv (neumannMode1D ℓ₂ n))
        (deriv (deriv (neumannMode1D ℓ₂ n)) y) y := by
      by_cases hn : n = 0
      · subst hn
        have : deriv (neumannMode1D ℓ₂ 0) = fun _ ↦ 0 := by
          ext t
          exact (hasDerivAt_neumannMode1D ℓ₂ 0 t).deriv
        rw [this]
        simpa using hasDerivAt_const y (0 : ℝ)
      · have : deriv (neumannMode1D ℓ₂ n) = fun t ↦
            -Real.sqrt (2 / ℓ₂) * (Real.pi * (n : ℝ) / ℓ₂) *
              Real.sin (Real.pi * (n : ℝ) * t / ℓ₂) := by
          ext t
          rw [(hasDerivAt_neumannMode1D ℓ₂ n t).deriv,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h))]
        rw [this]
        have hlin0 : HasDerivAt (fun t : ℝ ↦ (Real.pi * (n : ℝ) / ℓ₂) * t)
            (Real.pi * (n : ℝ) / ℓ₂) y := by
          simpa using (hasDerivAt_id y).const_mul (Real.pi * (n : ℝ) / ℓ₂)
        have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (n : ℝ) * t / ℓ₂)
            (Real.pi * (n : ℝ) / ℓ₂) y :=
          hlin0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
        have hsin : HasDerivAt (fun t : ℝ ↦
              -Real.sqrt (2 / ℓ₂) * (Real.pi * (n : ℝ) / ℓ₂) *
                Real.sin (Real.pi * (n : ℝ) * t / ℓ₂))
            (-Real.sqrt (2 / ℓ₂) * (Real.pi * (n : ℝ) / ℓ₂) *
              (Real.cos (Real.pi * (n : ℝ) * y / ℓ₂) * (Real.pi * (n : ℝ) / ℓ₂))) y :=
          ((Real.hasDerivAt_sin _).comp y hlin).const_mul
            (-Real.sqrt (2 / ℓ₂) * (Real.pi * (n : ℝ) / ℓ₂))
        rw [hsin.deriv]
        exact hsin
    exact ((hd.mul_const _).const_mul _).deriv
  have hz1 : deriv (fun z' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z') =
      fun z' ↦ (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₂ n y) * deriv (dirichletMode1D a r) z' := by
    ext z'
    have hfn : (fun t ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y t) =
        fun t ↦ (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₂ n y) * dirichletMode1D a r t := by
      ext t
      exact mixedCellEigenfunction_def ℓ₁ ℓ₂ a m n r x y t
    rw [hfn]
    exact ((hasDerivAt_dirichletMode1D a r z').differentiableAt.hasDerivAt.const_mul _).deriv
  have hz2 : deriv (deriv (fun z' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z')) z =
      (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₂ n y) * deriv (deriv (dirichletMode1D a r)) z := by
    rw [hz1]
    have hd : HasDerivAt (deriv (dirichletMode1D a r))
        (deriv (deriv (dirichletMode1D a r)) z) z := by
      have : deriv (dirichletMode1D a r) = fun t ↦
          Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a) *
            Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * t / a) := by
        ext t
        exact (hasDerivAt_dirichletMode1D a r t).deriv
      rw [this]
      have hlin0 : HasDerivAt (fun t : ℝ ↦ (Real.pi * ((r + 1 : ℕ) : ℝ) / a) * t)
          (Real.pi * ((r + 1 : ℕ) : ℝ) / a) z := by
        simpa using (hasDerivAt_id z).const_mul (Real.pi * ((r + 1 : ℕ) : ℝ) / a)
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * ((r + 1 : ℕ) : ℝ) * t / a)
          (Real.pi * ((r + 1 : ℕ) : ℝ) / a) z :=
        hlin0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
      have hcos : HasDerivAt (fun t : ℝ ↦
            Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a) *
              Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * t / a))
          (Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a) *
            (-Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) *
              (Real.pi * ((r + 1 : ℕ) : ℝ) / a))) z :=
        ((Real.hasDerivAt_cos _).comp z hlin).const_mul
          (Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a))
      rw [hcos.deriv]
      exact hcos
    exact (hd.const_mul _).deriv
  rw [hx2, hy2, hz2, deriv_deriv_neumannMode1D, deriv_deriv_neumannMode1D,
    deriv_deriv_dirichletMode1D, mixedCellEigenvalue_def, mixedCellEigenfunction_def]
  ring

private theorem integral_cos_int_mul_pi_div_eq_zero {ℓ : ℝ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..ℓ, Real.cos (Real.pi * (k : ℝ) * x / ℓ) = 0 := by
  set c : ℝ := Real.pi * (k : ℝ) / ℓ
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)) hℓ
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) ℓ,
      HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (Real.pi * (k : ℝ) * x / ℓ)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsin : HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (c * x) * c / c) x :=
      ((Real.hasDerivAt_sin (c * x)).comp x hlin).div_const c
    have hval : Real.cos (c * x) * c / c = Real.cos (Real.pi * (k : ℝ) * x / ℓ) := by
      rw [mul_div_cancel_right₀ _ hc]
      simp only [c]
      ring_nf
    exact hval ▸ hsin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have harg : c * ℓ = (k : ℝ) * Real.pi := by
    simp only [c]
    field_simp
  simp [harg, Real.sin_int_mul_pi]

private theorem integral_cos_mul_cos_eq
    {ℓ : ℝ} (hℓ : 0 < ℓ) {m₁ m₂ : ℕ} (hm₂ : m₂ ≠ 0) :
    ∫ x in (0 : ℝ)..ℓ,
        Real.cos (Real.pi * (m₁ : ℝ) * x / ℓ) * Real.cos (Real.pi * (m₂ : ℝ) * x / ℓ) =
      if m₁ = m₂ then ℓ / 2 else 0 := by
  have hprod : (fun x : ℝ ↦
      Real.cos (Real.pi * (m₁ : ℝ) * x / ℓ) * Real.cos (Real.pi * (m₂ : ℝ) * x / ℓ)) =
      fun x ↦ (1 / 2 : ℝ) *
        (Real.cos (Real.pi * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * x / ℓ) +
         Real.cos (Real.pi * (((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * x / ℓ)) := by
    ext x
    have hsub : Real.pi * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * x / ℓ =
        Real.pi * (m₁ : ℝ) * x / ℓ - Real.pi * (m₂ : ℝ) * x / ℓ := by
      push_cast
      ring
    have hadd : Real.pi * (((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * x / ℓ =
        Real.pi * (m₁ : ℝ) * x / ℓ + Real.pi * (m₂ : ℝ) * x / ℓ := by
      push_cast
      ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hplus_ne : ((m₁ : ℤ) + (m₂ : ℤ)) ≠ 0 := by omega
  rw [integral_cos_int_mul_pi_div_eq_zero hℓ.ne' hplus_ne, add_zero]
  by_cases h : m₁ = m₂
  · subst h
    simp
    ring
  · have hminus_ne : ((m₁ : ℤ) - (m₂ : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq)),
      integral_cos_int_mul_pi_div_eq_zero hℓ.ne' hminus_ne, mul_zero]

private theorem integral_sin_mul_sin_eq {a : ℝ} (ha : 0 < a) (r₁ r₂ : ℕ) :
    ∫ z in (0 : ℝ)..a,
        Real.sin (Real.pi * ((r₁ + 1 : ℕ) : ℝ) * z / a) *
          Real.sin (Real.pi * ((r₂ + 1 : ℕ) : ℝ) * z / a) =
      if r₁ = r₂ then a / 2 else 0 := by
  have hprod : (fun z : ℝ ↦
      Real.sin (Real.pi * ((r₁ + 1 : ℕ) : ℝ) * z / a) *
        Real.sin (Real.pi * ((r₂ + 1 : ℕ) : ℝ) * z / a)) =
      fun z ↦ (1 / 2 : ℝ) *
        (Real.cos (Real.pi * ((((r₁ + 1 : ℕ) : ℤ) - ((r₂ + 1 : ℕ) : ℤ) : ℤ) : ℝ) * z / a) -
         Real.cos (Real.pi * ((((r₁ + 1 : ℕ) : ℤ) + ((r₂ + 1 : ℕ) : ℤ) : ℤ) : ℝ) * z / a)) := by
    ext z
    have hsub : Real.pi * ((((r₁ + 1 : ℕ) : ℤ) - ((r₂ + 1 : ℕ) : ℤ) : ℤ) : ℝ) * z / a =
        Real.pi * ((r₁ + 1 : ℕ) : ℝ) * z / a - Real.pi * ((r₂ + 1 : ℕ) : ℝ) * z / a := by
      push_cast
      ring
    have hadd : Real.pi * ((((r₁ + 1 : ℕ) : ℤ) + ((r₂ + 1 : ℕ) : ℤ) : ℤ) : ℝ) * z / a =
        Real.pi * ((r₁ + 1 : ℕ) : ℝ) * z / a + Real.pi * ((r₂ + 1 : ℕ) : ℝ) * z / a := by
      push_cast
      ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hplus_ne : (((r₁ + 1 : ℕ) : ℤ) + ((r₂ + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  rw [integral_cos_int_mul_pi_div_eq_zero ha.ne' hplus_ne, sub_zero]
  by_cases h : r₁ = r₂
  · subst h
    simp
    ring
  · have hminus_ne : (((r₁ + 1 : ℕ) : ℤ) - ((r₂ + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq)),
      integral_cos_int_mul_pi_div_eq_zero ha.ne' hminus_ne, mul_zero]

/-- $L^2(0, \ell)$-orthonormality of the one-dimensional Neumann modes
(`lem:mixed-cell-spectrum`). -/
theorem neumannMode1D_orthonormal {ℓ : ℝ} (hℓ : 0 < ℓ) (m₁ m₂ : ℕ) :
    ∫ x in (0 : ℝ)..ℓ, neumannMode1D ℓ m₁ x * neumannMode1D ℓ m₂ x =
      if m₁ = m₂ then 1 else 0 := by
  by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0
  · subst hm₁ hm₂
    simp only [neumannMode1D_def, ↓reduceIte, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    rw [← sq, inv_pow, Real.sq_sqrt hℓ.le]
    exact mul_inv_cancel₀ hℓ.ne'
  · subst hm₁
    have hfn : (fun x ↦ neumannMode1D ℓ 0 x * neumannMode1D ℓ m₂ x) =
        fun x ↦ ((Real.sqrt ℓ)⁻¹ * Real.sqrt (2 / ℓ)) *
          Real.cos (Real.pi * ((m₂ : ℤ) : ℝ) * x / ℓ) := by
      ext x
      simp [neumannMode1D_def, hm₂, mul_assoc]
    rw [hfn, intervalIntegral.integral_const_mul,
      integral_cos_int_mul_pi_div_eq_zero hℓ.ne' (Int.ofNat_ne_zero.mpr hm₂), mul_zero,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm₂ h.symm))]
  · subst hm₂
    have hfn : (fun x ↦ neumannMode1D ℓ m₁ x * neumannMode1D ℓ 0 x) =
        fun x ↦ (Real.sqrt (2 / ℓ) * (Real.sqrt ℓ)⁻¹) *
          Real.cos (Real.pi * ((m₁ : ℤ) : ℝ) * x / ℓ) := by
      ext x
      simp [neumannMode1D_def, hm₁]
      ring
    rw [hfn, intervalIntegral.integral_const_mul,
      integral_cos_int_mul_pi_div_eq_zero hℓ.ne' (Int.ofNat_ne_zero.mpr hm₁), mul_zero,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm₁ h))]
  · have hfn : (fun x ↦ neumannMode1D ℓ m₁ x * neumannMode1D ℓ m₂ x) =
        fun x ↦ (Real.sqrt (2 / ℓ) * Real.sqrt (2 / ℓ)) *
          (Real.cos (Real.pi * (m₁ : ℝ) * x / ℓ) * Real.cos (Real.pi * (m₂ : ℝ) * x / ℓ)) := by
      ext x
      simp only [neumannMode1D_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm₁ h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hm₂ h))]
      ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_cos_mul_cos_eq hℓ hm₂]
    split_ifs with h
    · rw [← sq, Real.sq_sqrt (by positivity)]
      field_simp
    · simp

/-- $L^2(0, a)$-orthonormality of the one-dimensional Dirichlet modes
(`lem:mixed-cell-spectrum`). -/
theorem dirichletMode1D_orthonormal {a : ℝ} (ha : 0 < a) (r₁ r₂ : ℕ) :
    ∫ z in (0 : ℝ)..a, dirichletMode1D a r₁ z * dirichletMode1D a r₂ z =
      if r₁ = r₂ then 1 else 0 := by
  have hfn : (fun z ↦ dirichletMode1D a r₁ z * dirichletMode1D a r₂ z) =
      fun z ↦ (Real.sqrt (2 / a) * Real.sqrt (2 / a)) *
        (Real.sin (Real.pi * ((r₁ + 1 : ℕ) : ℝ) * z / a) *
          Real.sin (Real.pi * ((r₂ + 1 : ℕ) : ℝ) * z / a)) := by
    ext z
    simp only [dirichletMode1D_def]
    ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_sin_mul_sin_eq ha r₁ r₂]
  split_ifs with h
  · rw [← sq, Real.sq_sqrt (by positivity)]
    field_simp
  · simp

/-- Three-dimensional $L^2(R_{\ell_1,\ell_2,a})$-orthonormality of the separated mixed-cell
eigenfunctions (`lem:mixed-cell-spectrum`). -/
theorem mixedCellEigenfunction_orthonormal
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a)
    (m₁ n₁ r₁ m₂ n₂ r₂ : ℕ) :
    ∫ x in (0 : ℝ)..ℓ₁, ∫ y in (0 : ℝ)..ℓ₂, ∫ z in (0 : ℝ)..a,
        mixedCellEigenfunction ℓ₁ ℓ₂ a m₁ n₁ r₁ x y z *
          mixedCellEigenfunction ℓ₁ ℓ₂ a m₂ n₂ r₂ x y z =
      if m₁ = m₂ ∧ n₁ = n₂ ∧ r₁ = r₂ then 1 else 0 := by
  have hsplit : ∀ x y : ℝ,
      (∫ z in (0 : ℝ)..a,
        mixedCellEigenfunction ℓ₁ ℓ₂ a m₁ n₁ r₁ x y z *
          mixedCellEigenfunction ℓ₁ ℓ₂ a m₂ n₂ r₂ x y z) =
      (neumannMode1D ℓ₁ m₁ x * neumannMode1D ℓ₁ m₂ x) *
        (neumannMode1D ℓ₂ n₁ y * neumannMode1D ℓ₂ n₂ y) *
        (if r₁ = r₂ then 1 else 0) := by
    intro x y
    have hfn : (fun z ↦
        mixedCellEigenfunction ℓ₁ ℓ₂ a m₁ n₁ r₁ x y z *
          mixedCellEigenfunction ℓ₁ ℓ₂ a m₂ n₂ r₂ x y z) =
        fun z ↦ ((neumannMode1D ℓ₁ m₁ x * neumannMode1D ℓ₁ m₂ x) *
          (neumannMode1D ℓ₂ n₁ y * neumannMode1D ℓ₂ n₂ y)) *
          (dirichletMode1D a r₁ z * dirichletMode1D a r₂ z) := by
      ext z
      simp only [mixedCellEigenfunction_def]
      ring
    rw [hfn, intervalIntegral.integral_const_mul, dirichletMode1D_orthonormal ha r₁ r₂]
  simp_rw [hsplit, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const, neumannMode1D_orthonormal hℓ₁ m₁ m₂,
    neumannMode1D_orthonormal hℓ₂ n₁ n₂]
  split_ifs <;> simp_all

/-- One-dimensional Dirichlet energy of the Neumann and Dirichlet modes. -/
theorem neumannMode1D_dirichletEnergy {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    ∫ x in (0 : ℝ)..ℓ, (deriv (neumannMode1D ℓ m) x) ^ 2 =
      Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    have hd : ∀ x, deriv (neumannMode1D ℓ 0) x = 0 := fun x ↦ by
      rw [(hasDerivAt_neumannMode1D ℓ 0 x).deriv]
      simp
    simp [hd]
  · have hfn : (fun x ↦ (deriv (neumannMode1D ℓ m) x) ^ 2) =
        fun x ↦ ((Real.sqrt (2 / ℓ) * Real.sqrt (2 / ℓ)) *
          (Real.pi ^ 2 * (m : ℝ) ^ 2 / ℓ ^ 2)) *
          (Real.sin (Real.pi * (m : ℝ) * x / ℓ) * Real.sin (Real.pi * (m : ℝ) * x / ℓ)) := by
      ext x
      rw [(hasDerivAt_neumannMode1D ℓ m x).deriv,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))]
      ring
    have hm_pos : ∃ r : ℕ, m = r + 1 := Nat.exists_eq_succ_of_ne_zero hm
    rcases hm_pos with ⟨r, rfl⟩
    rw [hfn, intervalIntegral.integral_const_mul, integral_sin_mul_sin_eq hℓ r r,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    rw [← sq, Real.sq_sqrt (by positivity)]
    field_simp

theorem dirichletMode1D_dirichletEnergy {a : ℝ} (ha : 0 < a) (r : ℕ) :
    ∫ z in (0 : ℝ)..a, (deriv (dirichletMode1D a r) z) ^ 2 =
      Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 := by
  have hr_ne : r + 1 ≠ 0 := Nat.succ_ne_zero r
  have hfn : (fun z ↦ (deriv (dirichletMode1D a r) z) ^ 2) =
      fun z ↦ ((Real.sqrt (2 / a) * Real.sqrt (2 / a)) *
        (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2)) *
        (Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) *
          Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a)) := by
    ext z
    rw [(hasDerivAt_dirichletMode1D a r z).deriv]
    ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_cos_mul_cos_eq ha hr_ne,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  rw [← sq, Real.sq_sqrt (by positivity)]
  field_simp

/-- Mixed quadratic form $\mathfrak{q}_{\ell_1,\ell_2,a}[\phi_{m,n,r}] =
\int_0^{\ell_1} \int_0^{\ell_2} \int_0^a |\nabla \phi_{m,n,r}|^2\,dz\,dy\,dx =
\lambda_{m,n,r}^{\mathrm{cell}}$ (`eq:mixed-cell-form`, `lem:mixed-cell-spectrum`). -/
theorem mixedCellEigenfunction_dirichletEnergy
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (m n r : ℕ) :
    ∫ x in (0 : ℝ)..ℓ₁, ∫ y in (0 : ℝ)..ℓ₂, ∫ z in (0 : ℝ)..a,
        ((deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) x) ^ 2 +
          (deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) y) ^ 2 +
          (deriv (fun z' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z') z) ^ 2) =
      mixedCellEigenvalue ℓ₁ ℓ₂ a m n r := by
  have hcont_m : Continuous (neumannMode1D ℓ₁ m) := by
    by_cases hm : m = 0
    · subst hm
      have hfn : neumannMode1D ℓ₁ 0 = fun _ ↦ (Real.sqrt ℓ₁)⁻¹ := by
        ext x
        simp [neumannMode1D_def]
      rw [hfn]
      fun_prop
    · have hfn : neumannMode1D ℓ₁ m = fun x ↦
          Real.sqrt (2 / ℓ₁) * Real.cos (Real.pi * (m : ℝ) * x / ℓ₁) := by
        ext x
        simp [neumannMode1D_def, hm]
      rw [hfn]
      fun_prop
  have hcont_n : Continuous (neumannMode1D ℓ₂ n) := by
    by_cases hn : n = 0
    · subst hn
      have hfn : neumannMode1D ℓ₂ 0 = fun _ ↦ (Real.sqrt ℓ₂)⁻¹ := by
        ext y
        simp [neumannMode1D_def]
      rw [hfn]
      fun_prop
    · have hfn : neumannMode1D ℓ₂ n = fun y ↦
          Real.sqrt (2 / ℓ₂) * Real.cos (Real.pi * (n : ℝ) * y / ℓ₂) := by
        ext y
        simp [neumannMode1D_def, hn]
      rw [hfn]
      fun_prop
  have hx : ∀ x y z : ℝ,
      (deriv (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) x) ^ 2 =
        (deriv (neumannMode1D ℓ₁ m) x) ^ 2 *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (dirichletMode1D a r z * dirichletMode1D a r z) := by
    intro x y z
    have hfn : (fun x' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x' y z) =
        fun x' ↦ neumannMode1D ℓ₁ m x' * (neumannMode1D ℓ₂ n y * dirichletMode1D a r z) := by
      ext x'
      simp only [mixedCellEigenfunction_def, mul_assoc]
    rw [hfn, ((hasDerivAt_neumannMode1D ℓ₁ m x).differentiableAt.hasDerivAt.mul_const _).deriv]
    ring
  have hy : ∀ x y z : ℝ,
      (deriv (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) y) ^ 2 =
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (deriv (neumannMode1D ℓ₂ n) y) ^ 2 *
          (dirichletMode1D a r z * dirichletMode1D a r z) := by
    intro x y z
    have hfn : (fun y' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y' z) =
        fun y' ↦ neumannMode1D ℓ₁ m x * (neumannMode1D ℓ₂ n y' * dirichletMode1D a r z) := by
      ext y'
      simp only [mixedCellEigenfunction_def, mul_assoc]
    rw [hfn, (((hasDerivAt_neumannMode1D ℓ₂ n y).differentiableAt.hasDerivAt.mul_const
      _).const_mul _).deriv]
    ring
  have hz : ∀ x y z : ℝ,
      (deriv (fun z' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z') z) ^ 2 =
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (deriv (dirichletMode1D a r) z) ^ 2 := by
    intro x y z
    have hfn : (fun z' ↦ mixedCellEigenfunction ℓ₁ ℓ₂ a m n r x y z') =
        fun z' ↦ (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₂ n y) * dirichletMode1D a r z' := by
      ext z'
      exact mixedCellEigenfunction_def ℓ₁ ℓ₂ a m n r x y z'
    rw [hfn, ((hasDerivAt_dirichletMode1D a r z).differentiableAt.hasDerivAt.const_mul _).deriv]
    ring
  simp_rw [hx, hy, hz]
  have hcont_d : Continuous (dirichletMode1D a r) := by
    have hfn : dirichletMode1D a r = fun z ↦
        Real.sqrt (2 / a) * Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) := rfl
    rw [hfn]
    fun_prop
  have hcont_dd : Continuous (deriv (dirichletMode1D a r)) := by
    have hd : deriv (dirichletMode1D a r) = fun z ↦
        Real.sqrt (2 / a) * (Real.pi * ((r + 1 : ℕ) : ℝ) / a) *
          Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * z / a) := by
      ext z
      exact (hasDerivAt_dirichletMode1D a r z).deriv
    rw [hd]
    fun_prop
  have hz_int : ∀ x y : ℝ,
      (∫ z in (0 : ℝ)..a,
        (deriv (neumannMode1D ℓ₁ m) x) ^ 2 *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (dirichletMode1D a r z * dirichletMode1D a r z) +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (deriv (neumannMode1D ℓ₂ n) y) ^ 2 *
          (dirichletMode1D a r z * dirichletMode1D a r z) +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (deriv (dirichletMode1D a r) z) ^ 2) =
      (deriv (neumannMode1D ℓ₁ m) x) ^ 2 *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) * 1 +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (deriv (neumannMode1D ℓ₂ n) y) ^ 2 * 1 +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2) := by
    intro x y
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, dirichletMode1D_orthonormal ha r r,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), dirichletMode1D_dirichletEnergy ha r]
  simp_rw [hz_int, mul_one]
  have hy_int : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..ℓ₂,
        (deriv (neumannMode1D ℓ₁ m) x) ^ 2 *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (deriv (neumannMode1D ℓ₂ n) y) ^ 2 +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2)) =
      (deriv (neumannMode1D ℓ₁ m) x) ^ 2 +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2) +
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2) := by
    intro x
    have hcont1 : Continuous (fun y ↦
        (deriv (neumannMode1D ℓ₁ m) x) ^ 2 * (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y)) := by
      fun_prop
    have hcont2 : Continuous (fun y ↦
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) * (deriv (neumannMode1D ℓ₂ n) y) ^ 2) := by
      have hd : deriv (neumannMode1D ℓ₂ n) = fun y ↦
          if n = 0 then 0
          else -Real.sqrt (2 / ℓ₂) * (Real.pi * (n : ℝ) / ℓ₂) *
            Real.sin (Real.pi * (n : ℝ) * y / ℓ₂) := by
        ext y
        exact (hasDerivAt_neumannMode1D ℓ₂ n y).deriv
      rw [hd]
      split_ifs <;> fun_prop
    have hcont3 : Continuous (fun y ↦
        (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
          (neumannMode1D ℓ₂ n y * neumannMode1D ℓ₂ n y) *
          (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2)) := by
      fun_prop
    rw [intervalIntegral.integral_add ((hcont1.intervalIntegrable (0 : ℝ) ℓ₂).add
          (hcont2.intervalIntegrable (0 : ℝ) ℓ₂))
          (hcont3.intervalIntegrable (0 : ℝ) ℓ₂),
      intervalIntegral.integral_add (hcont1.intervalIntegrable (0 : ℝ) ℓ₂)
        (hcont2.intervalIntegrable (0 : ℝ) ℓ₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      neumannMode1D_orthonormal hℓ₂ n n, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      neumannMode1D_dirichletEnergy hℓ₂ n]
    ring
  simp_rw [hy_int]
  have hx_cont1 : Continuous (fun x ↦ (deriv (neumannMode1D ℓ₁ m) x) ^ 2) := by
    have hd : deriv (neumannMode1D ℓ₁ m) = fun x ↦
        if m = 0 then 0
        else -Real.sqrt (2 / ℓ₁) * (Real.pi * (m : ℝ) / ℓ₁) *
          Real.sin (Real.pi * (m : ℝ) * x / ℓ₁) := by
      ext x
      exact (hasDerivAt_neumannMode1D ℓ₁ m x).deriv
    rw [hd]
    split_ifs <;> fun_prop
  have hx_cont2 : Continuous (fun x ↦
      (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
        (Real.pi ^ 2 * (n : ℝ) ^ 2 / ℓ₂ ^ 2)) := by
    fun_prop
  have hx_cont3 : Continuous (fun x ↦
      (neumannMode1D ℓ₁ m x * neumannMode1D ℓ₁ m x) *
        (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / a ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_add ((hx_cont1.intervalIntegrable (0 : ℝ) ℓ₁).add
        (hx_cont2.intervalIntegrable (0 : ℝ) ℓ₁))
        (hx_cont3.intervalIntegrable (0 : ℝ) ℓ₁),
    intervalIntegral.integral_add (hx_cont1.intervalIntegrable (0 : ℝ) ℓ₁)
      (hx_cont2.intervalIntegrable (0 : ℝ) ℓ₁),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    neumannMode1D_dirichletEnergy hℓ₁ m, neumannMode1D_orthonormal hℓ₁ m m,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mixedCellEigenvalue_def]
  ring

/-! ### 2. Extremal Lateral Spectral Scale -/

/-- Closed-form expression $\mu_\parallel(\ell_1, \ell_2) = \pi^2 / \max\{\ell_1, \ell_2\}^2$
(`eq:first-lateral-neumann-scale`). -/
theorem firstLateralNeumannScale_eq_div_max_sq {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    firstLateralNeumannScale ℓ₁ ℓ₂ = Real.pi ^ 2 / (max ℓ₁ ℓ₂) ^ 2 := by
  rw [firstLateralNeumannScale_def]
  rcases le_total ℓ₁ ℓ₂ with h | h
  · rw [max_eq_right h, min_eq_right]
    exact div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos hℓ₁)
      (pow_le_pow_left₀ hℓ₁.le h 2)
  · rw [max_eq_left h, min_eq_left]
    exact div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos hℓ₂)
      (pow_le_pow_left₀ hℓ₂.le h 2)

/-- Under the plate-area constraint $\ell_1 \ell_2 = a^2$, the lateral Neumann scale satisfies
$\mu_\parallel(\ell_1, \ell_2) \le \lambda_\perp(a)$ (`eq:lateral-gap-upper-bound`). -/
theorem lateral_scale_le_transverse_scale
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    firstLateralNeumannScale ℓ₁ ℓ₂ ≤ firstTransverseDirichletScale a := by
  rw [firstLateralNeumannScale_eq_div_max_sq hℓ₁ hℓ₂, firstTransverseDirichletScale_def]
  have hmax : a ≤ max ℓ₁ ℓ₂ := by
    by_contra hlt
    push Not at hlt
    have h1 : ℓ₁ < a := lt_of_le_of_lt (le_max_left ℓ₁ ℓ₂) hlt
    have h2 : ℓ₂ < a := lt_of_le_of_lt (le_max_right ℓ₁ ℓ₂) hlt
    nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le hmax 2)

/-- On the cubical cell $\ell_1 = \ell_2 = a$, the lateral Neumann scale saturates the
transverse Dirichlet scale (`eq:max-lateral-gap`). -/
theorem firstLateralNeumannScale_diag (a : ℝ) :
    firstLateralNeumannScale a a = firstTransverseDirichletScale a := by
  rw [firstLateralNeumannScale_def, firstTransverseDirichletScale_def, min_self]

/-- Characterization of plate-scale saturation (`eq:cube-equality-condition`):
$R_{\ell_1, \ell_2, a}$ is plate-scale saturated if and only if $\ell_1 = a$ and $\ell_2 = a$. -/
theorem isPlateScaleSaturated_iff_eq_cube (ℓ₁ ℓ₂ a : ℝ) :
    IsPlateScaleSaturated ℓ₁ ℓ₂ a ↔ 0 < a ∧ ℓ₁ = a ∧ ℓ₂ = a := by
  rw [isPlateScaleSaturated_iff]
  constructor
  · rintro ⟨hℓ₁, hℓ₂, ha, harea, hsat⟩
    rw [firstLateralNeumannScale_eq_div_max_sq hℓ₁ hℓ₂,
      firstTransverseDirichletScale_def] at hsat
    have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hmax_pos : 0 < max ℓ₁ ℓ₂ := lt_of_lt_of_le hℓ₁ (le_max_left ℓ₁ ℓ₂)
    have hsq_eq : (max ℓ₁ ℓ₂) ^ 2 = a ^ 2 := by
      have h1 : Real.pi ^ 2 / (max ℓ₁ ℓ₂) ^ 2 * ((max ℓ₁ ℓ₂) ^ 2 * a ^ 2) =
          Real.pi ^ 2 / a ^ 2 * ((max ℓ₁ ℓ₂) ^ 2 * a ^ 2) := by
        rw [hsat]
      have hne1 : (max ℓ₁ ℓ₂) ^ 2 ≠ 0 := pow_ne_zero 2 hmax_pos.ne'
      have hne2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
      field_simp at h1
      linarith
    have hmax_eq : max ℓ₁ ℓ₂ = a := by nlinarith
    have hle1 : ℓ₁ ≤ a := hmax_eq ▸ le_max_left ℓ₁ ℓ₂
    have hle2 : ℓ₂ ≤ a := hmax_eq ▸ le_max_right ℓ₁ ℓ₂
    have heq1 : ℓ₁ = a := by nlinarith
    have heq2 : ℓ₂ = a := by nlinarith
    exact ⟨ha, heq1, heq2⟩
  · rintro ⟨ha, h1, h2⟩
    subst h1 h2
    exact ⟨ha, ha, ha, by ring, firstLateralNeumannScale_diag _⟩

/-- Proposition `prop:spectral-selection-cube` (Extremal lateral spectral scale):
among all plate-compatible rectangular cells with $\ell_1 \ell_2 = a^2$,
$\mu_\parallel(\ell_1, \ell_2) \le \lambda_\perp(a)$, with attainment at $\ell_1 = \ell_2 = a$
and saturation if and only if $\ell_1 = a$ and $\ell_2 = a$. -/
theorem spectral_selection_cube
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    firstLateralNeumannScale ℓ₁ ℓ₂ ≤ firstTransverseDirichletScale a ∧
      firstLateralNeumannScale a a = firstTransverseDirichletScale a ∧
      (IsPlateScaleSaturated ℓ₁ ℓ₂ a ↔ ℓ₁ = a ∧ ℓ₂ = a) := by
  refine ⟨lateral_scale_le_transverse_scale hℓ₁ hℓ₂ ha harea,
    firstLateralNeumannScale_diag a, ?_⟩
  rw [isPlateScaleSaturated_iff_eq_cube]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ha, h1, h2⟩⟩

/-- Dimensionless lateral-to-transverse spectral ratio along the aspect-ratio family
$(\ell_1, \ell_2) = (\alpha a, \alpha^{-1} a)$ (`eq:aspect-ratio-gap-ratio`). -/
theorem aspect_ratio_gap_ratio {α a : ℝ} (hα : α ≠ 0) (ha : a ≠ 0) :
    firstLateralNeumannScale (α * a) (α⁻¹ * a) / firstTransverseDirichletScale a =
      min (α ^ 2) (α⁻¹ ^ 2) := by
  rw [firstLateralNeumannScale_def, firstTransverseDirichletScale_def]
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h1 : (Real.pi ^ 2 / (α * a) ^ 2) / (Real.pi ^ 2 / a ^ 2) = α⁻¹ ^ 2 := by
    field_simp
  have h2 : (Real.pi ^ 2 / (α⁻¹ * a) ^ 2) / (Real.pi ^ 2 / a ^ 2) = α ^ 2 := by
    field_simp
  rw [← min_div_div_right (div_nonneg hpi_pos.le ha_pos.le), h1, h2, min_comm]

/-- Corollary `cor:aspect-ratio-gap` (Aspect-ratio form):
for $\alpha > 0$ and $a > 0$,
$\mu_\parallel(\alpha a, \alpha^{-1} a) / \lambda_\perp(a) = \min\{\alpha^2, \alpha^{-2}\} \le 1$,
with equality if and only if $\alpha = 1$. -/
theorem aspect_ratio_gap {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    firstLateralNeumannScale (α * a) (α⁻¹ * a) / firstTransverseDirichletScale a =
        min (α ^ 2) (α⁻¹ ^ 2) ∧
      min (α ^ 2) (α⁻¹ ^ 2) ≤ 1 ∧
      (min (α ^ 2) (α⁻¹ ^ 2) = 1 ↔ α = 1) := by
  refine ⟨aspect_ratio_gap_ratio hα.ne' ha.ne', ?_, ?_⟩
  · rcases le_total α 1 with h | h
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · have hinv : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
      exact le_trans (min_le_right _ _) (by nlinarith [inv_nonneg.mpr hα.le])
  · constructor
    · intro hmin
      have h1 : 1 ≤ α ^ 2 := hmin ▸ min_le_left _ _
      have h2 : 1 ≤ α⁻¹ ^ 2 := hmin ▸ min_le_right _ _
      have hα_ge : 1 ≤ α := by nlinarith
      have hinv_ge : 1 ≤ α⁻¹ := by nlinarith [inv_nonneg.mpr hα.le]
      have hα_le : α ≤ 1 := (one_le_inv₀ hα).mp hinv_ge
      linarith
    · rintro rfl
      simp

end Papers.arxiv_2605_06693
