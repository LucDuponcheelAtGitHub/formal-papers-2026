module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Ring

/-!
# Split-Form Semidiscretizations and Discrete Functionals for 2D Hyperbolic SGN

Core discrete energy functionals and split-form semidiscretization operators for Sections 3.2
and 4 of `arXiv:2601.02540v2`:

1. **Thermodynamic/hydrodynamic potentials and energies**
   (`Hyp_SGN_2D__arXiv.tex:567-584, 658-671`, Section 3.2 and Theorem 4.1):
   non-hydrostatic pressure $p(h, \eta)$, specific internal energy $e$, flux pressure $P$,
   nodal energy density $\boldsymbol{E}$ and its state partial derivatives
   $\partial_{\boldsymbol{h}} \boldsymbol{E}, \partial_{\boldsymbol{u}} \boldsymbol{E},
   \partial_{\boldsymbol{v}} \boldsymbol{E}, \partial_{\boldsymbol{w}} \boldsymbol{E},
   \partial_{\boldsymbol{\eta}} \boldsymbol{E}$, and discrete total water mass
   $\mathbf{1}^T M \boldsymbol{h}$ and total energy $\mathbf{1}^T M \boldsymbol{E}$.
2. **Periodic, shallow-water ($\lambda = 0$), and reflecting (SAT) split forms**
   (`Hyp_SGN_2D__arXiv.tex:606-623, 734-775`, Eq. (4.1), Remark 4.2, Eq. (4.4), Eq. (4.5)):
   directional shallow-water and non-hydrostatic momentum split operators, vertical velocity and
   $\eta$-transport operators, simultaneous approximation terms (SATs) for reflecting walls, and
   the semidiscrete residual relations.

## Main declarations

- `Papers.arxiv_2601_02540.sgnPressure`, `Papers.arxiv_2601_02540.sgnInternalEnergy`,
  `Papers.arxiv_2601_02540.sgnFluxPressure`, `Papers.arxiv_2601_02540.sgnPointEnergy`,
  `Papers.arxiv_2601_02540.nodalEnergy`, `Papers.arxiv_2601_02540.discreteMass`,
  `Papers.arxiv_2601_02540.discreteEnergy`
- `Papers.arxiv_2601_02540.dEdh`, `Papers.arxiv_2601_02540.dEdu`,
  `Papers.arxiv_2601_02540.dEdv`, `Papers.arxiv_2601_02540.dEdw`,
  `Papers.arxiv_2601_02540.dEdeta`
- `Papers.arxiv_2601_02540.periodicContSplit`,
  `Papers.arxiv_2601_02540.shallowWaterMomSplit`,
  `Papers.arxiv_2601_02540.nonHydrostaticMomSplit`,
  `Papers.arxiv_2601_02540.momentumSplitX`, `Papers.arxiv_2601_02540.momentumSplitY`,
  `Papers.arxiv_2601_02540.verticalMomSplit`, `Papers.arxiv_2601_02540.etaTransportSplit`
- `Papers.arxiv_2601_02540.SatisfiesPeriodicSGNAt`,
  `Papers.arxiv_2601_02540.nodalShallowWaterEnergy`,
  `Papers.arxiv_2601_02540.discreteShallowWaterEnergy`,
  `Papers.arxiv_2601_02540.SatisfiesPeriodicShallowWaterAt`
- `Papers.arxiv_2601_02540.reflectingSAT`, `Papers.arxiv_2601_02540.reflectingContSplit`,
  `Papers.arxiv_2601_02540.SatisfiesReflectingSGNAt`

## Source correspondence

- `Hyp_SGN_2D__arXiv.tex:567-584, 658-671`: `sgnPressure`, `sgnInternalEnergy`, `sgnFluxPressure`,
  `sgnPointEnergy`, `nodalEnergy`, `dEdh`, `dEdu`, `dEdv`, `dEdw`, `dEdeta`, `discreteMass`,
  `discreteEnergy`.
- `Hyp_SGN_2D__arXiv.tex:606-623` (Eq. (4.1)): `periodicContSplit`,
  `shallowWaterMomSplit`, `nonHydrostaticMomSplit`, `momentumSplitX`, `momentumSplitY`,
  `verticalMomSplit`, `etaTransportSplit`, `SatisfiesPeriodicSGNAt`.
- `Hyp_SGN_2D__arXiv.tex:734-747` (Remark 4.2, Eq. (4.4)):
  `nodalShallowWaterEnergy`, `discreteShallowWaterEnergy`, `SatisfiesPeriodicShallowWaterAt`.
- `Hyp_SGN_2D__arXiv.tex:758-775` (Eq. (4.5)): `reflectingSAT`, `reflectingContSplit`,
  `SatisfiesReflectingSGNAt`.

See `README.md#formalization-notes` regarding diagonal lifted boundary operators for
multidimensional reflecting SATs in Theorem 4.3 (`Hyp_SGN_2D__arXiv.tex:782-879`).
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix

/-- Non-hydrostatic pressure $p(h, \eta) = \frac{\lambda}{3} \frac{\eta}{h} (1 - \frac{\eta}{h})$
of the two-dimensional hyperbolic Serre--Green--Naghdi approximation. -/
noncomputable def sgnPressure (lam h η : ℝ) : ℝ :=
  (lam / 3) * (η / h) * (1 - η / h)

theorem sgnPressure_def (lam h η : ℝ) :
    sgnPressure lam h η = (lam / 3) * (η / h) * (1 - η / h) := by rfl

@[simp, grind =]
theorem sgnPressure_zero_lam (h η : ℝ) : sgnPressure 0 h η = 0 := by
  simp [sgnPressure]

/-- Specific internal/potential energy
$e = \frac{1}{6} w^2 + \frac{g}{2}(h + 2b) + \frac{\lambda}{6}(\frac{\eta}{h} - 1)^2$
of the 2D hyperbolic SGN system. -/
noncomputable def sgnInternalEnergy (g lam b h w η : ℝ) : ℝ :=
  (1 / 6 : ℝ) * w ^ 2 + (g / 2) * (h + 2 * b) + (lam / 6) * (η / h - 1) ^ 2

theorem sgnInternalEnergy_def (g lam b h w η : ℝ) :
    sgnInternalEnergy g lam b h w η =
      (1 / 6 : ℝ) * w ^ 2 + (g / 2) * (h + 2 * b) + (lam / 6) * (η / h - 1) ^ 2 := by rfl

/-- Total flux pressure $P = \frac{g h^2}{2} + \frac{\lambda}{3} \eta (1 - \frac{\eta}{h})$
entering the energy flux $F_k = (E + P) v_k$ of the 2D hyperbolic SGN system. -/
noncomputable def sgnFluxPressure (g lam h η : ℝ) : ℝ :=
  g * h ^ 2 / 2 + (lam / 3) * η * (1 - η / h)

theorem sgnFluxPressure_def (g lam h η : ℝ) :
    sgnFluxPressure g lam h η = g * h ^ 2 / 2 + (lam / 3) * η * (1 - η / h) := by rfl

/-- Pointwise total energy density
$E = h \left(\frac{u^2 + v^2}{2} + \frac{1}{6} w^2 + \frac{g}{2}(h + 2b) +
\frac{\lambda}{6}\left(\frac{\eta}{h} - 1\right)^2\right)$. -/
noncomputable def sgnPointEnergy (g lam b h u v w η : ℝ) : ℝ :=
  h * ((u ^ 2 + v ^ 2) / 2 + sgnInternalEnergy g lam b h w η)

theorem sgnPointEnergy_def (g lam b h u v w η : ℝ) :
    sgnPointEnergy g lam b h u v w η =
      h * ((u ^ 2 + v ^ 2) / 2 +
        ((1 / 6 : ℝ) * w ^ 2 + (g / 2) * (h + 2 * b) + (lam / 6) * (η / h - 1) ^ 2)) := by rfl

/-- Nodal energy vector $\boldsymbol{E}$ evaluated componentwise across the grid $\iota$. -/
noncomputable def nodalEnergy {ι : Type*} (g lam : ℝ) (b h u v w η : ι → ℝ) : ι → ℝ :=
  fun i ↦ sgnPointEnergy g lam (b i) (h i) (u i) (v i) (w i) (η i)

theorem nodalEnergy_def {ι : Type*} (g lam : ℝ) (b h u v w η : ι → ℝ) :
    nodalEnergy g lam b h u v w η =
      fun i ↦ sgnPointEnergy g lam (b i) (h i) (u i) (v i) (w i) (η i) := by rfl

@[simp, grind =]
theorem nodalEnergy_apply {ι : Type*} (g lam : ℝ) (b h u v w η : ι → ℝ) (i : ι) :
    nodalEnergy g lam b h u v w η i =
      sgnPointEnergy g lam (b i) (h i) (u i) (v i) (w i) (η i) := by rfl

/-- Partial derivative $\partial_{\boldsymbol{h}} \boldsymbol{E} =
\frac{1}{2}\boldsymbol{u}^2 + \frac{1}{2}\boldsymbol{v}^2 + \frac{1}{6}\boldsymbol{w}^2 +
g\boldsymbol{h} + g\boldsymbol{b} +
\frac{\lambda}{6}(1 - \boldsymbol{\eta}^2 / \boldsymbol{h}^2)$. -/
noncomputable def dEdh {ι : Type*} (g lam : ℝ) (b h u v w η : ι → ℝ) : ι → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + (1 / 6 : ℝ) * (w i) ^ 2 +
    g * h i + g * b i + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)

@[simp, grind =]
theorem dEdh_apply {ι : Type*} (g lam : ℝ) (b h u v w η : ι → ℝ) (i : ι) :
    dEdh g lam b h u v w η i =
      (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + (1 / 6 : ℝ) * (w i) ^ 2 +
        g * h i + g * b i + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2) := by rfl

/-- Partial derivative $\partial_{\boldsymbol{u}} \boldsymbol{E} = \boldsymbol{h}\boldsymbol{u}$. -/
def dEdu {ι : Type*} (h u : ι → ℝ) : ι → ℝ := h * u

@[simp, grind =]
theorem dEdu_apply {ι : Type*} (h u : ι → ℝ) (i : ι) : dEdu h u i = h i * u i := by rfl

/-- Partial derivative $\partial_{\boldsymbol{v}} \boldsymbol{E} = \boldsymbol{h}\boldsymbol{v}$. -/
def dEdv {ι : Type*} (h v : ι → ℝ) : ι → ℝ := h * v

@[simp, grind =]
theorem dEdv_apply {ι : Type*} (h v : ι → ℝ) (i : ι) : dEdv h v i = h i * v i := by rfl

/-- Partial derivative
$\partial_{\boldsymbol{w}} \boldsymbol{E} = \frac{1}{3}\boldsymbol{h}\boldsymbol{w}$. -/
noncomputable def dEdw {ι : Type*} (h w : ι → ℝ) : ι → ℝ :=
  fun i ↦ (1 / 3 : ℝ) * h i * w i

@[simp, grind =]
theorem dEdw_apply {ι : Type*} (h w : ι → ℝ) (i : ι) :
    dEdw h w i = (1 / 3 : ℝ) * h i * w i := by rfl

/-- Partial derivative
$\partial_{\boldsymbol{\eta}} \boldsymbol{E} =
-\frac{\lambda}{3}(1 - \boldsymbol{\eta}/\boldsymbol{h})$. -/
noncomputable def dEdeta {ι : Type*} (lam : ℝ) (h η : ι → ℝ) : ι → ℝ :=
  fun i ↦ -(lam / 3) * (1 - η i / h i)

@[simp, grind =]
theorem dEdeta_apply {ι : Type*} (lam : ℝ) (h η : ι → ℝ) (i : ι) :
    dEdeta lam h η i = -(lam / 3) * (1 - η i / h i) := by rfl

/-- Total discrete water mass $\mathbf{1}^T M \boldsymbol{h}$. -/
def discreteMass {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (h : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ h)

theorem discreteMass_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (h : ι → ℝ) :
    discreteMass M h = (1 : ι → ℝ) ⬝ᵥ (M *ᵥ h) := by rfl

/-- Total discrete energy $\mathbf{1}^T M \boldsymbol{E}$ of the 2D hyperbolic SGN system. -/
noncomputable def discreteEnergy {ι : Type*} [Fintype ι]
    (g lam : ℝ) (M : Matrix ι ι ℝ) (b h u v w η : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ nodalEnergy g lam b h u v w η)

theorem discreteEnergy_def {ι : Type*} [Fintype ι]
    (g lam : ℝ) (M : Matrix ι ι ℝ) (b h u v w η : ι → ℝ) :
    discreteEnergy g lam M b h u v w η =
      (1 : ι → ℝ) ⬝ᵥ (M *ᵥ nodalEnergy g lam b h u v w η) := by rfl

/-- Split-form spatial operator
$\boldsymbol{u} D_x \boldsymbol{h} + \boldsymbol{h} D_x \boldsymbol{u} +
\boldsymbol{v} D_y \boldsymbol{h} + \boldsymbol{h} D_y \boldsymbol{v}$
for the periodic continuity equation. -/
def periodicContSplit {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (h u v : ι → ℝ) : ι → ℝ :=
  u * (Dx *ᵥ h) + h * (Dx *ᵥ u) + v * (Dy *ᵥ h) + h * (Dy *ᵥ v)

@[simp, grind =]
theorem periodicContSplit_apply {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (h u v : ι → ℝ) (i : ι) :
    periodicContSplit Dx Dy h u v i =
      u i * (Dx *ᵥ h) i + h i * (Dx *ᵥ u) i + v i * (Dy *ᵥ h) i + h i * (Dy *ᵥ v) i := by rfl

/-- Split-form spatial operator for the shallow-water velocity equation in direction $D_1$ with
transverse operator $D_2$:
$g D_1(h(h+b)) - g(h+b) D_1 h + \frac{1}{2} h D_1(u_1^2) - \frac{1}{2} u_1^2 D_1 h +
\frac{1}{2} u_1 D_1(h u_1) - \frac{1}{2} h u_1 D_1 u_1 +
\frac{1}{2} D_2(h u_1 u_2) - \frac{1}{2} u_1 u_2 D_2 h +
\frac{1}{2} h u_2 D_2 u_1 - \frac{1}{2} h u_1 D_2 u_2$. -/
noncomputable def shallowWaterMomSplit {ι : Type*} [Fintype ι]
    (g : ℝ) (D1 D2 : Matrix ι ι ℝ) (b h u1 u2 : ι → ℝ) : ι → ℝ :=
  g • (D1 *ᵥ (h * (h + b))) - g • ((h + b) * (D1 *ᵥ h)) +
    (1 / 2 : ℝ) • (h * (D1 *ᵥ (u1 ^ 2))) - (1 / 2 : ℝ) • ((u1 ^ 2) * (D1 *ᵥ h)) +
    (1 / 2 : ℝ) • (u1 * (D1 *ᵥ (h * u1))) - (1 / 2 : ℝ) • (h * u1 * (D1 *ᵥ u1)) +
    (1 / 2 : ℝ) • (D2 *ᵥ (h * u1 * u2)) - (1 / 2 : ℝ) • (u1 * u2 * (D2 *ᵥ h)) +
    (1 / 2 : ℝ) • (h * u2 * (D2 *ᵥ u1)) - (1 / 2 : ℝ) • (h * u1 * (D2 *ᵥ u2))

@[simp, grind =]
theorem shallowWaterMomSplit_apply {ι : Type*} [Fintype ι]
    (g : ℝ) (D1 D2 : Matrix ι ι ℝ) (b h u1 u2 : ι → ℝ) (i : ι) :
    shallowWaterMomSplit g D1 D2 b h u1 u2 i =
      g * (D1 *ᵥ (h * (h + b))) i - g * (h i + b i) * (D1 *ᵥ h) i +
        (1 / 2 : ℝ) * h i * (D1 *ᵥ (u1 ^ 2)) i - (1 / 2 : ℝ) * (u1 i) ^ 2 * (D1 *ᵥ h) i +
        (1 / 2 : ℝ) * u1 i * (D1 *ᵥ (h * u1)) i - (1 / 2 : ℝ) * h i * u1 i * (D1 *ᵥ u1) i +
        (1 / 2 : ℝ) * (D2 *ᵥ (h * u1 * u2)) i - (1 / 2 : ℝ) * u1 i * u2 i * (D2 *ᵥ h) i +
        (1 / 2 : ℝ) * h i * u2 i * (D2 *ᵥ u1) i -
        (1 / 2 : ℝ) * h i * u1 i * (D2 *ᵥ u2) i := by
  simp [shallowWaterMomSplit]
  ring

/-- Non-hydrostatic ($\lambda$) split-form spatial operator in direction $D$:
$\frac{\lambda}{6} \frac{\eta^2}{h^2} D h + \frac{\lambda}{3} D \eta -
\frac{\lambda}{3} \frac{\eta}{h} D \eta - \frac{\lambda}{6} D(\frac{\eta^2}{h}) +
\frac{\lambda}{2} (1 - \frac{\eta}{h}) D b$. -/
noncomputable def nonHydrostaticMomSplit {ι : Type*} [Fintype ι]
    (lam : ℝ) (D : Matrix ι ι ℝ) (b h η : ι → ℝ) : ι → ℝ :=
  (lam / 6 : ℝ) • ((η ^ 2 / h ^ 2) * (D *ᵥ h)) +
    (lam / 3 : ℝ) • (D *ᵥ η) -
    (lam / 3 : ℝ) • ((η / h) * (D *ᵥ η)) -
    (lam / 6 : ℝ) • (D *ᵥ (η ^ 2 / h)) +
    (lam / 2 : ℝ) • ((1 - η / h) * (D *ᵥ b))

@[simp, grind =]
theorem nonHydrostaticMomSplit_apply {ι : Type*} [Fintype ι]
    (lam : ℝ) (D : Matrix ι ι ℝ) (b h η : ι → ℝ) (i : ι) :
    nonHydrostaticMomSplit lam D b h η i =
      (lam / 6 : ℝ) * ((η i) ^ 2 / (h i) ^ 2) * (D *ᵥ h) i +
        (lam / 3 : ℝ) * (D *ᵥ η) i -
        (lam / 3 : ℝ) * (η i / h i) * (D *ᵥ η) i -
        (lam / 6 : ℝ) * (D *ᵥ (η ^ 2 / h)) i +
        (lam / 2 : ℝ) * (1 - η i / h i) * (D *ᵥ b) i := by
  simp [nonHydrostaticMomSplit]
  ring

@[simp, grind =]
theorem nonHydrostaticMomSplit_zero_lam {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (b h η : ι → ℝ) :
    nonHydrostaticMomSplit 0 D b h η = 0 := by
  ext i
  simp [nonHydrostaticMomSplit]

/-- Full $x$-momentum split-form spatial operator of the 2D hyperbolic SGN semidiscretization. -/
noncomputable def momentumSplitX {ι : Type*} [Fintype ι]
    (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v η : ι → ℝ) : ι → ℝ :=
  shallowWaterMomSplit g Dx Dy b h u v + nonHydrostaticMomSplit lam Dx b h η

theorem momentumSplitX_def {ι : Type*} [Fintype ι]
    (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v η : ι → ℝ) :
    momentumSplitX g lam Dx Dy b h u v η =
      shallowWaterMomSplit g Dx Dy b h u v + nonHydrostaticMomSplit lam Dx b h η := by rfl

/-- Full $y$-momentum split-form spatial operator of the 2D hyperbolic SGN semidiscretization. -/
noncomputable def momentumSplitY {ι : Type*} [Fintype ι]
    (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v η : ι → ℝ) : ι → ℝ :=
  shallowWaterMomSplit g Dy Dx b h v u + nonHydrostaticMomSplit lam Dy b h η

theorem momentumSplitY_def {ι : Type*} [Fintype ι]
    (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v η : ι → ℝ) :
    momentumSplitY g lam Dx Dy b h u v η =
      shallowWaterMomSplit g Dy Dx b h v u + nonHydrostaticMomSplit lam Dy b h η := by rfl

/-- Split-form advection operator for the auxiliary vertical velocity $w$:
$\frac{1}{2} D_x(h u w) + \frac{1}{2} h u D_x w - \frac{1}{2} u w D_x h - \frac{1}{2} h w D_x u +
\frac{1}{2} D_y(h v w) + \frac{1}{2} h v D_y w - \frac{1}{2} v w D_y h - \frac{1}{2} h w D_y v$. -/
noncomputable def verticalMomSplit {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (h u v w : ι → ℝ) : ι → ℝ :=
  (1 / 2 : ℝ) • (Dx *ᵥ (h * u * w)) + (1 / 2 : ℝ) • (h * u * (Dx *ᵥ w)) -
    (1 / 2 : ℝ) • (u * w * (Dx *ᵥ h)) - (1 / 2 : ℝ) • (h * w * (Dx *ᵥ u)) +
    (1 / 2 : ℝ) • (Dy *ᵥ (h * v * w)) + (1 / 2 : ℝ) • (h * v * (Dy *ᵥ w)) -
    (1 / 2 : ℝ) • (v * w * (Dy *ᵥ h)) - (1 / 2 : ℝ) • (h * w * (Dy *ᵥ v))

@[simp, grind =]
theorem verticalMomSplit_apply {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (h u v w : ι → ℝ) (i : ι) :
    verticalMomSplit Dx Dy h u v w i =
      (1 / 2 : ℝ) * (Dx *ᵥ (h * u * w)) i + (1 / 2 : ℝ) * h i * u i * (Dx *ᵥ w) i -
        (1 / 2 : ℝ) * u i * w i * (Dx *ᵥ h) i - (1 / 2 : ℝ) * h i * w i * (Dx *ᵥ u) i +
        (1 / 2 : ℝ) * (Dy *ᵥ (h * v * w)) i + (1 / 2 : ℝ) * h i * v i * (Dy *ᵥ w) i -
        (1 / 2 : ℝ) * v i * w i * (Dy *ᵥ h) i - (1 / 2 : ℝ) * h i * w i * (Dy *ᵥ v) i := by
  simp [verticalMomSplit]
  ring

/-- Transport spatial operator for $\boldsymbol{\eta}$:
$\boldsymbol{u} D_x \boldsymbol{\eta} + \boldsymbol{v} D_y \boldsymbol{\eta} +
\frac{3}{2}\boldsymbol{u} D_x \boldsymbol{b} + \frac{3}{2}\boldsymbol{v} D_y \boldsymbol{b}$. -/
noncomputable def etaTransportSplit {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (b u v η : ι → ℝ) : ι → ℝ :=
  u * (Dx *ᵥ η) + v * (Dy *ᵥ η) +
    (3 / 2 : ℝ) • (u * (Dx *ᵥ b)) + (3 / 2 : ℝ) • (v * (Dy *ᵥ b))

@[simp, grind =]
theorem etaTransportSplit_apply {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (b u v η : ι → ℝ) (i : ι) :
    etaTransportSplit Dx Dy b u v η i =
      u i * (Dx *ᵥ η) i + v i * (Dy *ᵥ η) i +
        (3 / 2 : ℝ) * u i * (Dx *ᵥ b) i + (3 / 2 : ℝ) * v i * (Dy *ᵥ b) i := by
  simp [etaTransportSplit]
  ring

/-- The periodic split-form semidiscretization of the 2D hyperbolic SGN equations with variable
bathymetry:
1. $\boldsymbol{h}_t + \mathrm{periodicContSplit} = 0$,
2. $\boldsymbol{h}\boldsymbol{u}_t + \mathrm{momentumSplitX} = 0$,
3. $\boldsymbol{h}\boldsymbol{v}_t + \mathrm{momentumSplitY} = 0$,
4. $\boldsymbol{h}\boldsymbol{w}_t + \mathrm{verticalMomSplit} =
   \lambda(1 - \boldsymbol{\eta}/\boldsymbol{h})$,
5. $\boldsymbol{\eta}_t + \mathrm{etaTransportSplit} = \boldsymbol{w}$. -/
def SatisfiesPeriodicSGNAt {ι : Type*} [Fintype ι]
    (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v w η ht ut vt wt ηt : ι → ℝ) : Prop :=
  ht + periodicContSplit Dx Dy h u v = 0 ∧
  h * ut + momentumSplitX g lam Dx Dy b h u v η = 0 ∧
  h * vt + momentumSplitY g lam Dx Dy b h u v η = 0 ∧
  h * wt + verticalMomSplit Dx Dy h u v w = (fun i ↦ lam * (1 - η i / h i)) ∧
  ηt + etaTransportSplit Dx Dy b u v η = w

@[simp, grind =]
theorem satisfiesPeriodicSGNAt_iff {ι : Type*} [Fintype ι]
    (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v w η ht ut vt wt ηt : ι → ℝ) :
    SatisfiesPeriodicSGNAt g lam Dx Dy b h u v w η ht ut vt wt ηt ↔
      ht + periodicContSplit Dx Dy h u v = 0 ∧
      h * ut + momentumSplitX g lam Dx Dy b h u v η = 0 ∧
      h * vt + momentumSplitY g lam Dx Dy b h u v η = 0 ∧
      h * wt + verticalMomSplit Dx Dy h u v w = (fun i ↦ lam * (1 - η i / h i)) ∧
      ηt + etaTransportSplit Dx Dy b u v η = w := by rfl

/-- Nodal shallow-water energy density
$E_{\mathrm{SW}} = h \left(\frac{u^2 + v^2}{2} + \frac{g}{2}(h + 2b)\right)$ obtained at
$\lambda = 0$ and $w = 0$. -/
noncomputable def nodalShallowWaterEnergy {ι : Type*} (g : ℝ) (b h u v : ι → ℝ) : ι → ℝ :=
  fun i ↦ h i * (((u i) ^ 2 + (v i) ^ 2) / 2 + (g / 2) * (h i + 2 * b i))

@[simp, grind =]
theorem nodalShallowWaterEnergy_apply {ι : Type*} (g : ℝ) (b h u v : ι → ℝ) (i : ι) :
    nodalShallowWaterEnergy g b h u v i =
      h i * (((u i) ^ 2 + (v i) ^ 2) / 2 + (g / 2) * (h i + 2 * b i)) := by rfl

/-- Total discrete shallow-water energy $\mathbf{1}^T M \boldsymbol{E}_{\mathrm{SW}}$. -/
noncomputable def discreteShallowWaterEnergy {ι : Type*} [Fintype ι]
    (g : ℝ) (M : Matrix ι ι ℝ) (b h u v : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ nodalShallowWaterEnergy g b h u v)

theorem discreteShallowWaterEnergy_def {ι : Type*} [Fintype ι]
    (g : ℝ) (M : Matrix ι ι ℝ) (b h u v : ι → ℝ) :
    discreteShallowWaterEnergy g M b h u v =
      (1 : ι → ℝ) ⬝ᵥ (M *ᵥ nodalShallowWaterEnergy g b h u v) := by rfl

/-- The periodic split-form semidiscretization of the 2D shallow-water equations with variable
bathymetry obtained in the $\lambda = 0$ limit:
1. $\boldsymbol{h}_t + \mathrm{periodicContSplit} = 0$,
2. $\boldsymbol{h}\boldsymbol{u}_t + \mathrm{shallowWaterMomSplit}(x, y) = 0$,
3. $\boldsymbol{h}\boldsymbol{v}_t + \mathrm{shallowWaterMomSplit}(y, x) = 0$. -/
def SatisfiesPeriodicShallowWaterAt {ι : Type*} [Fintype ι]
    (g : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v ht ut vt : ι → ℝ) : Prop :=
  ht + periodicContSplit Dx Dy h u v = 0 ∧
  h * ut + shallowWaterMomSplit g Dx Dy b h u v = 0 ∧
  h * vt + shallowWaterMomSplit g Dy Dx b h v u = 0

@[simp, grind =]
theorem satisfiesPeriodicShallowWaterAt_iff {ι : Type*} [Fintype ι]
    (g : ℝ) (Dx Dy : Matrix ι ι ℝ) (b h u v ht ut vt : ι → ℝ) :
    SatisfiesPeriodicShallowWaterAt g Dx Dy b h u v ht ut vt ↔
      ht + periodicContSplit Dx Dy h u v = 0 ∧
      h * ut + shallowWaterMomSplit g Dx Dy b h u v = 0 ∧
      h * vt + shallowWaterMomSplit g Dy Dx b h v u = 0 := by rfl

/-- Reflecting-wall simultaneous approximation term (SAT) penalty
$M^{-1} R^T B N_j R (\boldsymbol{h} \boldsymbol{u}_j)$ in coordinate direction $j$. -/
noncomputable def reflectingSAT {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B NJ : Matrix ιB ιB ℝ) (flux : ι → ℝ) : ι → ℝ :=
  (M⁻¹ * (Rᵀ * B * NJ * R)) *ᵥ flux

theorem reflectingSAT_def {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B NJ : Matrix ιB ιB ℝ) (flux : ι → ℝ) :
    reflectingSAT M R B NJ flux = (M⁻¹ * (Rᵀ * B * NJ * R)) *ᵥ flux := by rfl

/-- Spatial operator of the weakly enforced reflecting-boundary continuity equation:
$\boldsymbol{u} D_x \boldsymbol{h} + \boldsymbol{h} D_x \boldsymbol{u} +
\boldsymbol{v} D_y \boldsymbol{h} + \boldsymbol{h} D_y \boldsymbol{v} -
M^{-1} R^T B N_x R(\boldsymbol{h}\boldsymbol{u}) -
M^{-1} R^T B N_y R(\boldsymbol{h}\boldsymbol{v})$. -/
noncomputable def reflectingContSplit {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (h u v : ι → ℝ) : ι → ℝ :=
  periodicContSplit Dx Dy h u v -
    reflectingSAT M R B Nx (h * u) - reflectingSAT M R B Ny (h * v)

theorem reflectingContSplit_def {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (h u v : ι → ℝ) :
    reflectingContSplit Dx Dy M R B Nx Ny h u v =
      periodicContSplit Dx Dy h u v -
        reflectingSAT M R B Nx (h * u) - reflectingSAT M R B Ny (h * v) := by rfl

/-- Weakly enforced reflecting-boundary (SAT) split-form semidiscretization of the 2D hyperbolic
SGN equations with variable bathymetry:
1. $\boldsymbol{h}_t + \mathrm{reflectingContSplit} = 0$,
2. $\boldsymbol{h}\boldsymbol{u}_t + \mathrm{momentumSplitX} = 0$,
3. $\boldsymbol{h}\boldsymbol{v}_t + \mathrm{momentumSplitY} = 0$,
4. $\boldsymbol{h}\boldsymbol{w}_t + \mathrm{verticalMomSplit} =
   \lambda(1 - \boldsymbol{\eta}/\boldsymbol{h})$,
5. $\boldsymbol{\eta}_t + \mathrm{etaTransportSplit} = \boldsymbol{w}$. -/
def SatisfiesReflectingSGNAt {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (g lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (b h u v w η ht ut vt wt ηt : ι → ℝ) : Prop :=
  ht + reflectingContSplit Dx Dy M R B Nx Ny h u v = 0 ∧
  h * ut + momentumSplitX g lam Dx Dy b h u v η = 0 ∧
  h * vt + momentumSplitY g lam Dx Dy b h u v η = 0 ∧
  h * wt + verticalMomSplit Dx Dy h u v w = (fun i ↦ lam * (1 - η i / h i)) ∧
  ηt + etaTransportSplit Dx Dy b u v η = w

@[simp, grind =]
theorem satisfiesReflectingSGNAt_iff {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (g lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (b h u v w η ht ut vt wt ηt : ι → ℝ) :
    SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b h u v w η ht ut vt wt ηt ↔
      ht + reflectingContSplit Dx Dy M R B Nx Ny h u v = 0 ∧
      h * ut + momentumSplitX g lam Dx Dy b h u v η = 0 ∧
      h * vt + momentumSplitY g lam Dx Dy b h u v η = 0 ∧
      h * wt + verticalMomSplit Dx Dy h u v w = (fun i ↦ lam * (1 - η i / h i)) ∧
      ηt + etaTransportSplit Dx Dy b u v η = w := by rfl

end Papers.arxiv_2601_02540
