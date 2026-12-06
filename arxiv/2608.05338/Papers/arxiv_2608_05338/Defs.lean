module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.SpecialFunctions.Bessel

/-!
# Definitions for Transparent Boundary Conditions on 1D Discrete Schrödinger Lattices

Core mathematical definitions and basic API for the formalization of `arXiv:2608.05338v1`
(*"Transparent boundary conditions for the spatially discrete Schrödinger equation: Reflectionless
quantum transport in 1D lattices"*):

- Discrete spatial coordinates, forward/backward difference operators $D_x^\pm$, discrete
  Laplacian $\frac{1}{2 h^2}(\Psi_{j-1} - 2\Psi_j + \Psi_{j+1})$, whole-lattice and exterior
  initial-boundary value problems on canonical $\ell^2$ spaces (`Memℓp ... 2`).
- Characteristic polynomial $\xi^2 - 2(1 - \mathrm{i} h^2 s)\xi + 1 = 0$, fundamental roots
  $\xi_\pm(h, s)$, and exterior Dirichlet-to-Neumann symbol $(\xi_+(h, s) - 1) / h$.
- Time-domain Bessel kernel $K_h(t) = \mathrm{e}^{-\mathrm{i} t / h^2} J_1(t / h^2) / t$
  (via `Real.besselJOneDiv`), causal convolution TBCs, continuous fractional-derivative TBCs
  (via `MeasureTheory.riemannLiouvilleDeriv`), trapezoidal time discretization, Crank–Nicolson
  step, Gaussian wave packet initial data, and discrete norms $M(t)$ and $M_{\mathbb{Z}}(t)$.

## Main declarations

- `Papers.arxiv_2608_05338.latticeCoord`, `forwardDiff`, `backwardDiff`, `discreteLaplacian`
- `Papers.arxiv_2608_05338.IsDiscreteSchrodingerAt`, `IsWholeLatticeSchrodingerSol`,
  `IsInteriorSchrodingerSol`, `IsRightExteriorSol`, `IsLeftExteriorSol`
- `Papers.arxiv_2608_05338.exteriorCharPoly`, `xiPlus`, `xiMinus`, `exteriorDtNSymbol`
- `Papers.arxiv_2608_05338.tbcKernel`, `tbcConv`, `exteriorForwardDtN`, `repairedRightTBC`,
  `repairedLeftTBC`, `continuousRightTBC`, `continuousLeftTBC`
- `Papers.arxiv_2608_05338.discreteConvTrap`, `explicitDiscreteTBC`, `IsCrankNicolsonStep`,
  `gaussianWavePacket`, `discreteNorm`, `wholeLatticeNorm`

## Source correspondence

- Eq. `\eqref{tbcconR}` (`paper.tex:150-153`): `continuousRightTBC`
- Eq. `\eqref{tbcconL}` (`paper.tex:155-158`): `continuousLeftTBC`
- Eq. `\eqref{sdse}` (`paper.tex:169-176`): `IsDiscreteSchrodingerAt`,
  `IsWholeLatticeSchrodingerSol`
- Eq. `\eqref{interior}` (`paper.tex:189-196`): `latticeCoord`, `forwardDiff`, `backwardDiff`,
  `IsInteriorSchrodingerSol`
- Eq. `\eqref{exterior}` (`paper.tex:200-209`): `IsRightExteriorSol`, `IsLeftExteriorSol`
- Eq. `\eqref{exterior_char}`–`\eqref{eq1}` (`paper.tex:235-254`): `exteriorCharPoly`,
  `xiPlus`, `xiMinus`, `exteriorDtNSymbol`
- Eq. `\eqref{tbc1}` (`paper.tex:286-290`): `tbcKernel`, `tbcConv`, `exteriorForwardDtN`,
  `repairedRightTBC`, `repairedLeftTBC`
- Eq. `\eqref{tbc_discrete}` (`paper.tex:498-543`): `discreteConvTrap`, `explicitDiscreteTBC`
- Section 3 (`paper.tex:560-591`): `IsCrankNicolsonStep`, `gaussianWavePacket`, `discreteNorm`,
  `wholeLatticeNorm`

## Formalization Notes

See `README.md#formalization-notes`. Discrepancy disproofs appear in
`BesselGreenErrata.lean`, `ContinuumErrata.lean`, and `Discretization.lean`, and repaired
statements appear in `ExteriorCharRoots.lean`, `ExteriorTBC.lean`, `ContinuumTail.lean`,
`ContinuumSubtracted.lean`, `ContinuumLimit.lean`, and `Discretization.lean`.
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Topology

/-! ### Lattice coordinates, finite differences, and discrete Schrödinger problems -/

/-- Uniform 1D spatial lattice node coordinate $x_j = j h$ (`paper.tex:187`). -/
noncomputable def latticeCoord (h : ℝ) (j : ℤ) : ℝ := (j : ℝ) * h

/-- Unfolding formula for `latticeCoord`. -/
lemma latticeCoord_def (h : ℝ) (j : ℤ) : latticeCoord h j = (j : ℝ) * h := by
  unfold latticeCoord; rfl

@[simp, grind =] lemma latticeCoord_zero (h : ℝ) : latticeCoord h 0 = 0 := by
  simp [latticeCoord_def]

/-- Forward spatial finite difference $D_x^+ f_j = (f_{j+1} - f_j) / h$
(`paper.tex:193, 205`). -/
noncomputable def forwardDiff (h : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  (f (j + 1) - f j) / (h : ℂ)

/-- Unfolding formula for `forwardDiff`. -/
lemma forwardDiff_def (h : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    forwardDiff h f j = (f (j + 1) - f j) / (h : ℂ) := by
  unfold forwardDiff; rfl

/-- Backward spatial finite difference $D_x^- f_j = (f_j - f_{j-1}) / h$
(`paper.tex:194, 478`). -/
noncomputable def backwardDiff (h : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  (f j - f (j - 1)) / (h : ℂ)

/-- Unfolding formula for `backwardDiff`. -/
lemma backwardDiff_def (h : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    backwardDiff h f j = (f j - f (j - 1)) / (h : ℂ) := by
  unfold backwardDiff; rfl

/-- Symmetry between backward difference at `j` and forward difference at `j - 1`. -/
lemma backwardDiff_eq_forwardDiff_sub_one (h : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    backwardDiff h f j = forwardDiff h f (j - 1) := by
  simp [backwardDiff_def, forwardDiff_def]

/-- Scaled discrete 1D Laplacian $\frac{1}{2 h^2} (f_{j-1} - 2 f_j + f_{j+1})$
(`paper.tex:169`). -/
noncomputable def discreteLaplacian (h : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  (f (j - 1) - 2 * f j + f (j + 1)) / ((2 : ℂ) * (h : ℂ) ^ 2)

/-- Unfolding formula for `discreteLaplacian`. -/
lemma discreteLaplacian_def (h : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    discreteLaplacian h f j =
      (f (j - 1) - 2 * f j + f (j + 1)) / ((2 : ℂ) * (h : ℂ) ^ 2) := by
  unfold discreteLaplacian; rfl

/-- Identity relating the discrete Laplacian to `forwardDiff` and `backwardDiff` for $h \ne 0$:
$\frac{1}{2h^2}(f_{j-1} - 2 f_j + f_{j+1}) = \frac{1}{2h}(D_x^+ f_j - D_x^- f_j)$. -/
lemma discreteLaplacian_eq_forward_sub_backward {h : ℝ} (hh : h ≠ 0) (f : ℤ → ℂ) (j : ℤ) :
    discreteLaplacian h f j =
      (forwardDiff h f j - backwardDiff h f j) / ((2 : ℂ) * (h : ℂ)) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [discreteLaplacian_def, forwardDiff_def, backwardDiff_def]
  field_simp [hc]
  ring

/-- Local spatially discrete Schrödinger equation `\eqref{sdse}` (`paper.tex:169`) at lattice
site $j \in \mathbb{Z}$ and time $t \in \mathbb{R}$:
$\mathrm{i} \frac{d\Psi_j}{dt}(t) + \frac{1}{2 h^2}(\Psi_{j-1}(t) - 2\Psi_j(t) + \Psi_{j+1}(t))
= 0$. -/
def IsDiscreteSchrodingerAt (h : ℝ) (Ψ : ℤ → ℝ → ℂ) (j : ℤ) (t : ℝ) : Prop :=
  HasDerivAt (Ψ j) (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j) t

/-- Characterization of `IsDiscreteSchrodingerAt`. -/
lemma isDiscreteSchrodingerAt_iff {h : ℝ} {Ψ : ℤ → ℝ → ℂ} {j : ℤ} {t : ℝ} :
    IsDiscreteSchrodingerAt h Ψ j t ↔
      HasDerivAt (Ψ j) (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j) t := by
  unfold IsDiscreteSchrodingerAt; rfl

/-- Equivalent formulation of `IsDiscreteSchrodingerAt` via `DifferentiableAt` and `deriv`. -/
lemma isDiscreteSchrodingerAt_iff_deriv {h : ℝ} {Ψ : ℤ → ℝ → ℂ} {j : ℤ} {t : ℝ} :
    IsDiscreteSchrodingerAt h Ψ j t ↔
      DifferentiableAt ℝ (Ψ j) t ∧
        Complex.I * deriv (Ψ j) t + discreteLaplacian h (fun k ↦ Ψ k t) j = 0 := by
  rw [isDiscreteSchrodingerAt_iff]
  constructor
  · intro hsol
    refine ⟨hsol.differentiableAt, ?_⟩
    rw [hsol.deriv]
    linear_combination discreteLaplacian h (fun k ↦ Ψ k t) j * Complex.I_sq
  · rintro ⟨hd, heq⟩
    have hval : deriv (Ψ j) t = Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j := by
      have hmul := congrArg (fun z : ℂ ↦ -Complex.I * z) heq
      linear_combination hmul + Complex.I_sq * deriv (Ψ j) t
    rw [← hval]
    exact hd.hasDerivAt

/-- Whole-lattice $\ell^2(\mathbb{Z})$ solution of `\eqref{sdse}` (`paper.tex:169-176`) for
$t \ge 0$ with step $h > 0$. -/
def IsWholeLatticeSchrodingerSol (h : ℝ) (Ψ : ℤ → ℝ → ℂ) : Prop :=
  0 < h ∧
    (∀ t : ℝ, 0 ≤ t → Memℓp (fun j : ℤ ↦ Ψ j t) 2) ∧
    (∀ j : ℤ, ContinuousOn (Ψ j) (Ici 0)) ∧
    (∀ j : ℤ, ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Ψ j t)

/-- Characterization of `IsWholeLatticeSchrodingerSol`. -/
lemma isWholeLatticeSchrodingerSol_iff {h : ℝ} {Ψ : ℤ → ℝ → ℂ} :
    IsWholeLatticeSchrodingerSol h Ψ ↔
      0 < h ∧
        (∀ t : ℝ, 0 ≤ t → Memℓp (fun j : ℤ ↦ Ψ j t) 2) ∧
        (∀ j : ℤ, ContinuousOn (Ψ j) (Ici 0)) ∧
        (∀ j : ℤ, ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Ψ j t) := by
  unfold IsWholeLatticeSchrodingerSol; rfl

/-- Interior discrete Schrödinger equation `\eqref{interior}` (`paper.tex:189-196`) on nodes
$0 < j < J$. -/
def IsInteriorSchrodingerSol (h : ℝ) (J : ℤ) (Ψ : ℤ → ℝ → ℂ) : Prop :=
  0 < h ∧ 0 < J ∧
    (∀ j : ℤ, ContinuousOn (Ψ j) (Ici 0)) ∧
    (∀ j : ℤ, 0 < j → j < J → ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Ψ j t)

/-- Characterization of `IsInteriorSchrodingerSol`. -/
lemma isInteriorSchrodingerSol_iff {h : ℝ} {J : ℤ} {Ψ : ℤ → ℝ → ℂ} :
    IsInteriorSchrodingerSol h J Ψ ↔
      0 < h ∧ 0 < J ∧
        (∀ j : ℤ, ContinuousOn (Ψ j) (Ici 0)) ∧
        (∀ j : ℤ, 0 < j → j < J → ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Ψ j t) := by
  unfold IsInteriorSchrodingerSol; rfl

/-- Right exterior problem `\eqref{exterior}` (`paper.tex:200-209`) on $j \ge J$ with zero
initial exterior data $\Phi_j(0) = 0$ ($j \ge J$), boundary matching $\Phi_J(t) = \Psi_J(t)$, and
$\ell^2$ spatial decay for $t \ge 0$. -/
def IsRightExteriorSol (h : ℝ) (J : ℤ) (Ψ_J : ℝ → ℂ) (Φ : ℤ → ℝ → ℂ) : Prop :=
  0 < h ∧
    (∀ j : ℤ, J ≤ j → ContinuousOn (Φ j) (Ici 0)) ∧
    (∀ j : ℤ, J < j → ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Φ j t) ∧
    (∀ j : ℤ, J ≤ j → Φ j 0 = 0) ∧
    (∀ t : ℝ, 0 ≤ t → Φ J t = Ψ_J t) ∧
    (∀ t : ℝ, 0 ≤ t → Memℓp (fun k : ℕ ↦ Φ (J + (k : ℤ)) t) 2)

/-- Characterization of `IsRightExteriorSol`. -/
lemma isRightExteriorSol_iff {h : ℝ} {J : ℤ} {Ψ_J : ℝ → ℂ} {Φ : ℤ → ℝ → ℂ} :
    IsRightExteriorSol h J Ψ_J Φ ↔
      0 < h ∧
        (∀ j : ℤ, J ≤ j → ContinuousOn (Φ j) (Ici 0)) ∧
        (∀ j : ℤ, J < j → ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Φ j t) ∧
        (∀ j : ℤ, J ≤ j → Φ j 0 = 0) ∧
        (∀ t : ℝ, 0 ≤ t → Φ J t = Ψ_J t) ∧
        (∀ t : ℝ, 0 ≤ t → Memℓp (fun k : ℕ ↦ Φ (J + (k : ℤ)) t) 2) := by
  unfold IsRightExteriorSol; rfl

/-- Left exterior problem (`paper.tex:187, 213`) on $j \le 0$ with zero initial exterior data
$\Phi_j(0) = 0$ ($j \le 0$), boundary matching $\Phi_0(t) = \Psi_0(t)$, and $\ell^2$ spatial
decay as $j \to -\infty$. -/
def IsLeftExteriorSol (h : ℝ) (Ψ_0 : ℝ → ℂ) (Φ : ℤ → ℝ → ℂ) : Prop :=
  0 < h ∧
    (∀ j : ℤ, j ≤ 0 → ContinuousOn (Φ j) (Ici 0)) ∧
    (∀ j : ℤ, j < 0 → ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Φ j t) ∧
    (∀ j : ℤ, j ≤ 0 → Φ j 0 = 0) ∧
    (∀ t : ℝ, 0 ≤ t → Φ 0 t = Ψ_0 t) ∧
    (∀ t : ℝ, 0 ≤ t → Memℓp (fun k : ℕ ↦ Φ (-(k : ℤ)) t) 2)

/-- Characterization of `IsLeftExteriorSol`. -/
lemma isLeftExteriorSol_iff {h : ℝ} {Ψ_0 : ℝ → ℂ} {Φ : ℤ → ℝ → ℂ} :
    IsLeftExteriorSol h Ψ_0 Φ ↔
      0 < h ∧
        (∀ j : ℤ, j ≤ 0 → ContinuousOn (Φ j) (Ici 0)) ∧
        (∀ j : ℤ, j < 0 → ∀ t ∈ Ioi (0 : ℝ), IsDiscreteSchrodingerAt h Φ j t) ∧
        (∀ j : ℤ, j ≤ 0 → Φ j 0 = 0) ∧
        (∀ t : ℝ, 0 ≤ t → Φ 0 t = Ψ_0 t) ∧
        (∀ t : ℝ, 0 ≤ t → Memℓp (fun k : ℕ ↦ Φ (-(k : ℤ)) t) 2) := by
  unfold IsLeftExteriorSol; rfl

/-! ### Exterior characteristic roots and Dirichlet-to-Neumann symbol -/

/-- Characteristic quadratic polynomial $\xi^2 - 2(1 - \mathrm{i} h^2 s)\xi + 1$ of the
Laplace-transformed exterior difference equation `\eqref{exterior_char}` (`paper.tex:236`). -/
noncomputable def exteriorCharPoly (h : ℝ) (s ξ : ℂ) : ℂ :=
  ξ ^ 2 - 2 * (1 - Complex.I * (h : ℂ) ^ 2 * s) * ξ + 1

/-- Unfolding formula for `exteriorCharPoly`. -/
lemma exteriorCharPoly_def (h : ℝ) (s ξ : ℂ) :
    exteriorCharPoly h s ξ = ξ ^ 2 - 2 * (1 - Complex.I * (h : ℂ) ^ 2 * s) * ξ + 1 := by
  unfold exteriorCharPoly; rfl

/-- Admissible decaying characteristic root $\xi_+(s) = 1 - \mathrm{i} h^2 s + \mathrm{i} h
\sqrt{2\mathrm{i} s + h^2 s^2}$ (`\eqref{exterior_char_sol}`, `paper.tex:240`). -/
noncomputable def xiPlus (h : ℝ) (s : ℂ) : ℂ :=
  1 - Complex.I * (h : ℂ) ^ 2 * s +
    Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)

/-- Unfolding formula for `xiPlus`. -/
lemma xiPlus_def (h : ℝ) (s : ℂ) :
    xiPlus h s = 1 - Complex.I * (h : ℂ) ^ 2 * s +
      Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) := by
  unfold xiPlus; rfl

/-- Growing characteristic root $\xi_-(s) = 1 - \mathrm{i} h^2 s - \mathrm{i} h
\sqrt{2\mathrm{i} s + h^2 s^2}$ (`\eqref{exterior_char_sol}`, `paper.tex:240`). -/
noncomputable def xiMinus (h : ℝ) (s : ℂ) : ℂ :=
  1 - Complex.I * (h : ℂ) ^ 2 * s -
    Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)

/-- Unfolding formula for `xiMinus`. -/
lemma xiMinus_def (h : ℝ) (s : ℂ) :
    xiMinus h s = 1 - Complex.I * (h : ℂ) ^ 2 * s -
      Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) := by
  unfold xiMinus; rfl

/-- Laplace-space exterior Dirichlet-to-Neumann symbol $(\xi_+(s) - 1) / h$
(`\eqref{eq1}`, `paper.tex:251`). -/
noncomputable def exteriorDtNSymbol (h : ℝ) (s : ℂ) : ℂ :=
  (xiPlus h s - 1) / (h : ℂ)

/-- Unfolding formula for `exteriorDtNSymbol`. -/
lemma exteriorDtNSymbol_def (h : ℝ) (s : ℂ) :
    exteriorDtNSymbol h s = (xiPlus h s - 1) / (h : ℂ) := by
  unfold exteriorDtNSymbol; rfl

/-- Closed-form expression for `exteriorDtNSymbol` (`\eqref{eq1}`, `paper.tex:252`):
$-\mathrm{i} h s + \mathrm{i} \sqrt{2\mathrm{i} s + h^2 s^2}$ for $h \ne 0$. -/
lemma exteriorDtNSymbol_eq {h : ℝ} (hh : h ≠ 0) (s : ℂ) :
    exteriorDtNSymbol h s =
      -Complex.I * (h : ℂ) * s +
        Complex.I * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [exteriorDtNSymbol_def, xiPlus_def]
  field_simp [hc]
  ring

/-! ### Bessel convolution kernel, time-domain discrete TBCs, and continuous TBCs -/

/-- Regularized time-domain Bessel TBC kernel
$K_h(t) = \mathrm{e}^{-\mathrm{i} t / h^2} J_1(t / h^2) / t$ extended continuously at $t = 0$
to $1 / (2 h^2)$ (`paper.tex:289, 489, 542`). -/
noncomputable def tbcKernel (h t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) * (Real.besselJOneDiv (h ^ 2)⁻¹ t : ℂ)

/-- Unfolding formula for `tbcKernel`. -/
lemma tbcKernel_def (h t : ℝ) :
    tbcKernel h t =
      Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) *
        (Real.besselJOneDiv (h ^ 2)⁻¹ t : ℂ) := by
  unfold tbcKernel; rfl

/-- Value of `tbcKernel` at $t = 0$: $K_h(0) = 1 / (2 h^2)$ (`paper.tex:542`). -/
@[simp, grind =] lemma tbcKernel_zero (h : ℝ) :
    tbcKernel h 0 = (1 / (2 * h ^ 2) : ℝ) := by
  simp only [tbcKernel_def, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Real.besselJOneDiv_zero]
  push_cast
  ring

/-- Expression for `tbcKernel` at $t \ne 0$:
$K_h(t) = \mathrm{e}^{-\mathrm{i} t / h^2} J_1(t / h^2) / t$. -/
lemma tbcKernel_of_ne_zero (h : ℝ) {t : ℝ} (ht : t ≠ 0) :
    tbcKernel h t =
      Complex.exp (-Complex.I * (t : ℂ) / (h : ℂ) ^ 2) *
        ((Real.besselJ 1 (t / h ^ 2) / t : ℝ) : ℂ) := by
  rw [tbcKernel_def, Real.besselJOneDiv_of_ne_zero _ ht, inv_mul_eq_div]
  congr 1
  congr 1
  push_cast
  ring

/-- Global continuity of $t \mapsto K_h(t)$ on $\mathbb{R}$. -/
@[fun_prop]
lemma continuous_tbcKernel (h : ℝ) : Continuous (tbcKernel h) := by
  have heq : tbcKernel h = fun t : ℝ ↦
      Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) * (Real.besselJOneDiv (h ^ 2)⁻¹ t : ℂ) :=
    funext (tbcKernel_def h)
  rw [heq]
  refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (Real.continuous_besselJOneDiv _))
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _)))

/-- Causal convolution term $\int_0^t K_h(t - \tau) \psi(\tau)\,\mathrm{d}\tau$ appearing in
`\eqref{tbc1}` (`paper.tex:289, 487`). -/
noncomputable def tbcConv (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ in Ioo (0 : ℝ) t, tbcKernel h (t - τ) * ψ τ

/-- Unfolding formula for `tbcConv`. -/
lemma tbcConv_def (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    tbcConv h ψ t = ∫ τ in Ioo (0 : ℝ) t, tbcKernel h (t - τ) * ψ τ := by
  unfold tbcConv; rfl

/-- Right exterior forward difference operator expressed in the time domain (exact RHS of
`\eqref{tbc1}`, `paper.tex:287-289`):
$-\frac{1}{h} \psi(t) + \frac{\mathrm{i}}{h} \int_0^t K_h(t - \tau) \psi(\tau)\,\mathrm{d}\tau$. -/
noncomputable def exteriorForwardDtN (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  -(1 / (h : ℂ)) * ψ t + (Complex.I / (h : ℂ)) * tbcConv h ψ t

/-- Unfolding formula for `exteriorForwardDtN`. -/
lemma exteriorForwardDtN_def (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    exteriorForwardDtN h ψ t = -(1 / (h : ℂ)) * ψ t + (Complex.I / (h : ℂ)) * tbcConv h ψ t := by
  unfold exteriorForwardDtN; rfl

/-- Repaired exact right transparent boundary condition at site $j = J$ (`paper.tex:212, 286`):
$D_x^- \Psi_J(t) = 2 \mathrm{i} h \frac{d\Psi_J}{dt}(t) + D_x^+ \Phi_J(t)$. -/
noncomputable def repairedRightTBC (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  2 * Complex.I * (h : ℂ) * deriv ψ t + exteriorForwardDtN h ψ t

/-- Unfolding formula for `repairedRightTBC`. -/
lemma repairedRightTBC_def (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    repairedRightTBC h ψ t = 2 * Complex.I * (h : ℂ) * deriv ψ t + exteriorForwardDtN h ψ t := by
  unfold repairedRightTBC; rfl

/-- Repaired exact left transparent boundary condition at site $j = 0$ (`paper.tex:213`):
$D_x^+ \Psi_0(t) = -2 \mathrm{i} h \frac{d\Psi_0}{dt}(t) - D_x^+ \Phi_{\mathrm{ref}}(t)$. -/
noncomputable def repairedLeftTBC (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  -2 * Complex.I * (h : ℂ) * deriv ψ t - exteriorForwardDtN h ψ t

/-- Unfolding formula for `repairedLeftTBC`. -/
lemma repairedLeftTBC_def (h : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    repairedLeftTBC h ψ t = -2 * Complex.I * (h : ℂ) * deriv ψ t - exteriorForwardDtN h ψ t := by
  unfold repairedLeftTBC; rfl

/-- Continuous right TBC `\eqref{tbcconR}` (`paper.tex:150-153`) with exterior potential $V_L$:
$-\sqrt{\frac{2}{\pi}} \mathrm{e}^{-\mathrm{i}\pi/4} \mathrm{e}^{-\mathrm{i} V_L t}
\frac{d}{dt}\int_0^t \frac{\psi(\tau)\mathrm{e}^{\mathrm{i} V_L \tau}}{\sqrt{t - \tau}}\,
\mathrm{d}\tau
= -\sqrt{2}\mathrm{e}^{-\mathrm{i}\pi/4}\mathrm{e}^{-\mathrm{i} V_L t}
D_{0^+}^{1/2}\bigl(\tau \mapsto \psi(\tau)\mathrm{e}^{\mathrm{i} V_L \tau}\bigr)(t)$. -/
noncomputable def continuousRightTBC (V_L : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
    Complex.exp (-Complex.I * (V_L : ℂ) * (t : ℂ)) *
    MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0
      (fun τ ↦ ψ τ * Complex.exp (Complex.I * (V_L : ℂ) * (τ : ℂ))) t

/-- Unfolding formula for `continuousRightTBC`. -/
lemma continuousRightTBC_def (V_L : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    continuousRightTBC V_L ψ t =
      -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        Complex.exp (-Complex.I * (V_L : ℂ) * (t : ℂ)) *
        MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0
          (fun τ ↦ ψ τ * Complex.exp (Complex.I * (V_L : ℂ) * (τ : ℂ))) t := by
  unfold continuousRightTBC; rfl

/-- Exact equivalence between `continuousRightTBC` and the explicit derivative-of-integral formula
in `\eqref{tbcconR}` (`paper.tex:150-153`). -/
lemma continuousRightTBC_eq_deriv_integral (V_L : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    continuousRightTBC V_L ψ t =
      -((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        Complex.exp (-Complex.I * (V_L : ℂ) * (t : ℂ)) *
        deriv (fun u : ℝ ↦ ∫ τ in Ioo (0 : ℝ) u,
          (ψ τ * Complex.exp (Complex.I * (V_L : ℂ) * (τ : ℂ))) /
            ((Real.sqrt (u - τ) : ℝ) : ℂ)) t := by
  rw [continuousRightTBC_def, MeasureTheory.riemannLiouvilleDeriv_def]
  have hGamma : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hint_eq :
      MeasureTheory.riemannLiouvilleIntegral (1 - 1 / 2 : ℝ) 0
        (fun τ ↦ ψ τ * Complex.exp (Complex.I * (V_L : ℂ) * (τ : ℂ))) =
      fun u : ℝ ↦ (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ in Ioo (0 : ℝ) u,
        (ψ τ * Complex.exp (Complex.I * (V_L : ℂ) * (τ : ℂ))) /
          ((Real.sqrt (u - τ) : ℝ) : ℂ) := by
    ext u
    rw [MeasureTheory.riemannLiouvilleIntegral_def,
      show (1 - 1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by ring, hGamma, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hut : 0 < u - τ := sub_pos.mpr hτ.2
    rw [Real.rpow_neg hut.le, ← Real.sqrt_eq_rpow (u - τ), div_eq_mul_inv,
      Complex.real_smul]
    push_cast
    ring
  rw [hint_eq, deriv_const_mul_field, Real.sqrt_div zero_le_two]
  push_cast
  ring

/-- Continuous left TBC `\eqref{tbcconL}` (`paper.tex:155-158`):
$\sqrt{\frac{2}{\pi}}\mathrm{e}^{-\mathrm{i}\pi/4}\frac{d}{dt}
\int_0^t \frac{\psi(\tau)}{\sqrt{t-\tau}}\,\mathrm{d}\tau =
\sqrt{2}\mathrm{e}^{-\mathrm{i}\pi/4} D_{0^+}^{1/2}\psi(t)$. -/
noncomputable def continuousLeftTBC (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
    MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ t

/-- Unfolding formula for `continuousLeftTBC`. -/
lemma continuousLeftTBC_def (ψ : ℝ → ℂ) (t : ℝ) :
    continuousLeftTBC ψ t =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ t := by
  unfold continuousLeftTBC; rfl

/-- Exact sign relation `continuousLeftTBC ψ t = - continuousRightTBC 0 ψ t`. -/
lemma continuousLeftTBC_eq_neg_continuousRightTBC (ψ : ℝ → ℂ) (t : ℝ) :
    continuousLeftTBC ψ t = -continuousRightTBC 0 ψ t := by
  simp [continuousLeftTBC_def, continuousRightTBC_def]

/-! ### Time discretization, Crank–Nicolson step, Gaussian packet, and discrete norms -/

/-- Trapezoidal time discretization of the causal convolution term in `\eqref{tbc_discrete}`
at time level $t_n = n \Delta t$ (`paper.tex:505, 511-513`):
$\frac{\Delta t}{2}[K_h(t_n) \psi_0 + K_h(0) \psi_n] +
\Delta t \sum_{p=1}^{n-1} K_h((n-p)\Delta t)\psi_p$. -/
noncomputable def discreteConvTrap (h dt : ℝ) (ψ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (dt : ℂ) / 2 * (tbcKernel h ((n : ℝ) * dt) * ψ 0 + tbcKernel h 0 * ψ n) +
    (dt : ℂ) * ∑ p ∈ Finset.Ioo 0 n, tbcKernel h (((n - p : ℕ) : ℝ) * dt) * ψ p

/-- Unfolding formula for `discreteConvTrap`. -/
lemma discreteConvTrap_def (h dt : ℝ) (ψ : ℕ → ℂ) (n : ℕ) :
    discreteConvTrap h dt ψ n =
      (dt : ℂ) / 2 * (tbcKernel h ((n : ℝ) * dt) * ψ 0 + tbcKernel h 0 * ψ n) +
        (dt : ℂ) * ∑ p ∈ Finset.Ioo 0 n, tbcKernel h (((n - p : ℕ) : ℝ) * dt) * ψ p := by
  unfold discreteConvTrap; rfl

/-- Explicit time-discretized boundary update `\eqref{tbc_discrete}` (`paper.tex:535-537`) for
$\Psi_{n, J}$ given $\Psi_{n, J-1}$ and boundary history $\Psi_{p, J}$ ($0 \le p < n$). -/
noncomputable def explicitDiscreteTBC (h dt : ℝ) (ψ_prev : ℂ) (ψ_J : ℕ → ℂ) (n : ℕ) : ℂ :=
  (1 / (2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ))) *
    (ψ_prev + Complex.I * ((dt / 2 : ℝ) : ℂ) * tbcKernel h ((n : ℝ) * dt) * ψ_J 0 +
      Complex.I * (dt : ℂ) *
        ∑ p ∈ Finset.Ioo 0 n, tbcKernel h (((n - p : ℕ) : ℝ) * dt) * ψ_J p)

/-- Unfolding formula for `explicitDiscreteTBC`. -/
lemma explicitDiscreteTBC_def (h dt : ℝ) (ψ_prev : ℂ) (ψ_J : ℕ → ℂ) (n : ℕ) :
    explicitDiscreteTBC h dt ψ_prev ψ_J n =
      (1 / (2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ))) *
        (ψ_prev + Complex.I * ((dt / 2 : ℝ) : ℂ) * tbcKernel h ((n : ℝ) * dt) * ψ_J 0 +
          Complex.I * (dt : ℂ) *
            ∑ p ∈ Finset.Ioo 0 n, tbcKernel h (((n - p : ℕ) : ℝ) * dt) * ψ_J p) := by
  unfold explicitDiscreteTBC; rfl

/-- Interior Crank–Nicolson time-stepping relation (`paper.tex:561-563`) at lattice site $j$:
$\frac{u^{n+1}_j - u^n_j}{\Delta t} = \frac{\mathrm{i}}{4 h^2}\bigl(u^{n+1}_{j-1} - 2 u^{n+1}_j +
u^{n+1}_{j+1} + u^n_{j-1} - 2 u^n_j + u^n_{j+1}\bigr)$. -/
def IsCrankNicolsonStep (h dt : ℝ) (u uNext : ℤ → ℂ) (j : ℤ) : Prop :=
  (uNext j - u j) / (dt : ℂ) =
    (Complex.I / ((4 : ℂ) * (h : ℂ) ^ 2)) *
      (uNext (j - 1) - 2 * uNext j + uNext (j + 1) + (u (j - 1) - 2 * u j + u (j + 1)))

/-- Characterization of `IsCrankNicolsonStep`. -/
lemma isCrankNicolsonStep_iff {h dt : ℝ} {u uNext : ℤ → ℂ} {j : ℤ} :
    IsCrankNicolsonStep h dt u uNext j ↔
      (uNext j - u j) / (dt : ℂ) =
        (Complex.I / ((4 : ℂ) * (h : ℂ) ^ 2)) *
          (uNext (j - 1) - 2 * uNext j + uNext (j + 1) +
            (u (j - 1) - 2 * u j + u (j + 1))) := by
  unfold IsCrankNicolsonStep; rfl

/-- Gaussian wave packet initial data (`paper.tex:583`):
$\Psi_j^0 = A \exp\bigl(-(x_j - x_0)^2 / (2 \sigma^2)\bigr) \mathrm{e}^{\mathrm{i} k_0 x_j}$. -/
noncomputable def gaussianWavePacket (A h x₀ σ k₀ : ℝ) (j : ℤ) : ℂ :=
  (A : ℂ) * ((Real.exp (-((latticeCoord h j - x₀) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (k₀ : ℂ) * (latticeCoord h j : ℂ))

/-- Unfolding formula for `gaussianWavePacket`. -/
lemma gaussianWavePacket_def (A h x₀ σ k₀ : ℝ) (j : ℤ) :
    gaussianWavePacket A h x₀ σ k₀ j =
      (A : ℂ) * ((Real.exp (-((latticeCoord h j - x₀) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k₀ : ℂ) * (latticeCoord h j : ℂ)) := by
  unfold gaussianWavePacket; rfl

/-- Squared modulus of `gaussianWavePacket` (`paper.tex:583`). -/
@[simp, grind =] lemma norm_gaussianWavePacket_sq (A h x₀ σ k₀ : ℝ) (j : ℤ) :
    ‖gaussianWavePacket A h x₀ σ k₀ j‖ ^ 2 =
      A ^ 2 * Real.exp (-((latticeCoord h j - x₀) ^ 2) / σ ^ 2) := by
  rw [gaussianWavePacket_def, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp,
    show (Complex.I * (k₀ : ℂ) * (latticeCoord h j : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one, mul_pow, sq_abs, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Truncated-domain discrete norm $M(t) = h \sum_{j=0}^J |\psi_j|^2$
(`\eqref{norm}`, `paper.tex:590`). -/
noncomputable def discreteNorm (h : ℝ) (J : ℕ) (ψ : ℤ → ℂ) : ℝ :=
  h * ∑ j ∈ Finset.range (J + 1), ‖ψ (j : ℤ)‖ ^ 2

/-- Unfolding formula for `discreteNorm`. -/
lemma discreteNorm_def (h : ℝ) (J : ℕ) (ψ : ℤ → ℂ) :
    discreteNorm h J ψ = h * ∑ j ∈ Finset.range (J + 1), ‖ψ (j : ℤ)‖ ^ 2 := by
  unfold discreteNorm; rfl

/-- Whole-lattice discrete norm $M_{\mathbb{Z}}(t) = h \sum_{j \in \mathbb{Z}} |\psi_j|^2$
(`paper.tex:592`). -/
noncomputable def wholeLatticeNorm (h : ℝ) (ψ : ℤ → ℂ) : ℝ :=
  h * ∑' j : ℤ, ‖ψ j‖ ^ 2

/-- Unfolding formula for `wholeLatticeNorm`. -/
lemma wholeLatticeNorm_def (h : ℝ) (ψ : ℤ → ℂ) :
    wholeLatticeNorm h ψ = h * ∑' j : ℤ, ‖ψ j‖ ^ 2 := by
  unfold wholeLatticeNorm; rfl

/-- Nonnegativity of `discreteNorm` when $h \ge 0$. -/
lemma discreteNorm_nonneg {h : ℝ} (hh : 0 ≤ h) (J : ℕ) (ψ : ℤ → ℂ) : 0 ≤ discreteNorm h J ψ :=
  mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `wholeLatticeNorm` when $h \ge 0$. -/
lemma wholeLatticeNorm_nonneg {h : ℝ} (hh : 0 ≤ h) (ψ : ℤ → ℂ) : 0 ≤ wholeLatticeNorm h ψ :=
  mul_nonneg hh (tsum_nonneg fun _ ↦ sq_nonneg _)

end Papers.arxiv_2608_05338

end
