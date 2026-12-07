module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.KatoHyperbolicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Numerical Benchmarks, Cleaning Speed, CFL, and Divergence Norms

Formalization of Section 6 (`cas-sc-main.tex:762-1253`) of Singh, Kumar, Bhoriya, and Balsara
(`arXiv:2602.20757v2`) under standard Lean axioms: cleaning speeds, CFL time steps, discrete
`∇·B` norms, and all 8 numerical benchmarks / 10 initial states (`Tests 6.1--6.10`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Topology

section CleaningCflAndDivergence

/-- Default CFL number `CFL = 0.4` (`cas-sc-main.tex:775`). -/
def cflDefault : ℝ := 0.4
theorem cflDefault_def : cflDefault = 0.4 := by rfl
/-- Default GLM cleaning parameter `\alpha = 1.0` (`cas-sc-main.tex:769`). -/
def alphaGlmDefault : ℝ := 1
theorem alphaGlmDefault_def : alphaGlmDefault = 1 := by rfl
/-- Default isotropic relaxation parameter `\tau = 10^{-5}` (`cas-sc-main.tex:775`). -/
def tauIsoDefault : ℝ := 1e-5
theorem tauIsoDefault_def : tauIsoDefault = 1e-5 := by rfl

/-- Max non-GLM `x`-wave speed (`\Lambda_x \setminus \{v_x \pm c_h\}`, `cas-sc-main.tex:764`). -/
noncomputable def nonGlmMaxSpeedX (U : Fin 10 → ℝ) : ℝ :=
  ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)).sup' (by decide) fun k ↦
    |glmCglEig (vx U) 0 (U 0) (magSq U) (U 4) (pPerp U) (unitBX U ^ 2) k|
@[simp] theorem nonGlmMaxSpeedX_apply (U : Fin 10 → ℝ) : nonGlmMaxSpeedX U =
    ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)).sup' (by decide) fun k ↦
      |glmCglEig (vx U) 0 (U 0) (magSq U) (U 4) (pPerp U) (unitBX U ^ 2) k| := by rfl

/-- Max non-GLM `y`-wave speed (`\Lambda_y \setminus \{v_y \pm c_h\}`, `cas-sc-main.tex:767`). -/
noncomputable def nonGlmMaxSpeedY (U : Fin 10 → ℝ) : ℝ :=
  ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)).sup' (by decide) fun k ↦
    |glmCglEig (vy U) 0 (U 0) (magSq U) (U 4) (pPerp U) (unitBY U ^ 2) k|
@[simp] theorem nonGlmMaxSpeedY_apply (U : Fin 10 → ℝ) : nonGlmMaxSpeedY U =
    ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)).sup' (by decide) fun k ↦
      |glmCglEig (vy U) 0 (U 0) (magSq U) (U 4) (pPerp U) (unitBY U ^ 2) k| := by rfl

/-- 1D hyperbolic cleaning speed `c_h` (`cas-sc-main.tex:764`). -/
noncomputable def cleaningSpeed1D (α : ℝ) (U : Fin 10 → ℝ) : ℝ := α * nonGlmMaxSpeedX U
@[simp] theorem cleaningSpeed1D_apply (α : ℝ) (U : Fin 10 → ℝ) :
    cleaningSpeed1D α U = α * nonGlmMaxSpeedX U := by rfl

/-- 2D hyperbolic cleaning speed `c_h` (`cas-sc-main.tex:767`). -/
noncomputable def cleaningSpeed2D (α : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  α * max (nonGlmMaxSpeedX U) (nonGlmMaxSpeedY U)
@[simp] theorem cleaningSpeed2D_apply (α : ℝ) (U : Fin 10 → ℝ) :
    cleaningSpeed2D α U = α * max (nonGlmMaxSpeedX U) (nonGlmMaxSpeedY U) := by rfl

/-- Maximum eigenvalue magnitude `\lambda_x = \max_{\Lambda_x} |\lambda|` (`L773`). -/
noncomputable def cellMaxWaveSpeedX (ch : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
    |glmCglEig (vx U) ch (U 0) (magSq U) (U 4) (pPerp U) (unitBX U ^ 2) k|
@[simp] theorem cellMaxWaveSpeedX_apply (ch : ℝ) (U : Fin 10 → ℝ) : cellMaxWaveSpeedX ch U =
    Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
      |glmCglEig (vx U) ch (U 0) (magSq U) (U 4) (pPerp U) (unitBX U ^ 2) k| := by rfl

/-- Maximum eigenvalue magnitude `\lambda_y = \max_{\Lambda_y} |\lambda|` (`L773`). -/
noncomputable def cellMaxWaveSpeedY (ch : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
    |glmCglEig (vy U) ch (U 0) (magSq U) (U 4) (pPerp U) (unitBY U ^ 2) k|
@[simp] theorem cellMaxWaveSpeedY_apply (ch : ℝ) (U : Fin 10 → ℝ) : cellMaxWaveSpeedY ch U =
    Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
      |glmCglEig (vy U) ch (U 0) (magSq U) (U 4) (pPerp U) (unitBY U ^ 2) k| := by rfl

/-- Pointwise CFL time step (`cas-sc-main.tex:771`). -/
noncomputable def cflTimeStep (cfl ch Δx Δy : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  cfl / (cellMaxWaveSpeedX ch U / Δx + cellMaxWaveSpeedY ch U / Δy)
@[simp] theorem cflTimeStep_apply (cfl ch Δx Δy : ℝ) (U : Fin 10 → ℝ) :
    cflTimeStep cfl ch Δx Δy U =
      cfl / (cellMaxWaveSpeedX ch U / Δx + cellMaxWaveSpeedY ch U / Δy) := by rfl

/-- Grid-wide CFL time step `\Delta t` over `1 \le i \le N_x`, `1 \le j \le N_y` (`L771`). -/
noncomputable def cflTimeStepGrid (Nx Ny : ℕ) (cfl ch Δx Δy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) : ℝ :=
  if h : 0 < Nx ∧ 0 < Ny then
    cfl / (Finset.Icc (1 : ℤ) Nx ×ˢ Finset.Icc (1 : ℤ) Ny).sup' ⟨(1, 1), by simp; omega⟩
      fun p ↦ cellMaxWaveSpeedX ch (U p.1 p.2) / Δx + cellMaxWaveSpeedY ch (U p.1 p.2) / Δy
  else 0
theorem cflTimeStepGrid_def (Nx Ny : ℕ) (cfl ch Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    cflTimeStepGrid Nx Ny cfl ch Δx Δy U = if h : 0 < Nx ∧ 0 < Ny then
      cfl / (Finset.Icc (1 : ℤ) Nx ×ˢ Finset.Icc (1 : ℤ) Ny).sup' ⟨(1, 1), by simp; omega⟩
        fun p ↦ cellMaxWaveSpeedX ch (U p.1 p.2) / Δx + cellMaxWaveSpeedY ch (U p.1 p.2) / Δy
    else 0 := by rfl

private lemma sup'_abs_nonneg {ι : Type*} (s : Finset ι) {a : ι} (ha : a ∈ s) (f : ι → ℝ) :
    0 ≤ s.sup' ⟨a, ha⟩ fun k ↦ |f k| := (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |f k|) ha)

private lemma katoSpeeds_le_fast {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) ∧
      Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  by_cases h1 : U 4 ≤ pMax U / 4
  · have h := katoRegime1_order (isKatoRegime1_iff.mpr ⟨hadm, h1⟩) hu; exact ⟨h.2, h.1.trans h.2⟩
  · push Not at h1; by_cases h2 : U 4 ≤ pMax U / 4 + 3 * pMin U / 4
    · have h := katoRegime2_order (isKatoRegime2_iff.mpr ⟨hadm, h1.le, h2⟩) hu
      exact ⟨h.2, h.1.trans h.2⟩
    · push Not at h2
      have h := katoRegime3_order (isKatoRegime3_iff.mpr ⟨hadm, h2.le⟩) hu
      exact ⟨h.1.trans h.2, h.2⟩

private lemma nonGlmMaxSpeed_eq {U : Fin 10 → ℝ} {vd u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)).sup' (by decide) fun k ↦
      |glmCglEig vd 0 (U 0) (magSq U) (U 4) (pPerp U) u k|) =
      |vd| + Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  obtain ⟨hca_cf, hcs_cf⟩ := katoSpeeds_le_fast hadm hu
  set ca := Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u)
  set cs := Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u)
  set cf := Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u)
  have hcf0 : 0 ≤ cf := Real.sqrt_nonneg _; have hca0 : 0 ≤ ca := Real.sqrt_nonneg _
  have hcs0 : 0 ≤ cs := Real.sqrt_nonneg _
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro k hk; fin_cases k <;> simp only [glmCglEig_apply] <;> first
      | (simp at hk; done) | linarith [abs_nonneg vd]
      | exact (abs_sub _ _).trans (by
          linarith [abs_of_nonneg hcf0, abs_of_nonneg hca0, abs_of_nonneg hcs0])
      | exact (abs_add_le _ _).trans (by
          linarith [abs_of_nonneg hcf0, abs_of_nonneg hca0, abs_of_nonneg hcs0])
  · by_cases hvd : 0 ≤ vd
    · have hle := Finset.le_sup' (fun k ↦ |glmCglEig vd 0 (U 0) (magSq U) (U 4) (pPerp U) u k|)
        (by decide : (9 : Fin 10) ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)))
      have heig : glmCglEig vd 0 (U 0) (magSq U) (U 4) (pPerp U) u 9 = vd + cf := by
        rw [glmCglEig_apply]; rfl
      rw [heig, abs_of_nonneg (add_nonneg hvd hcf0)] at hle; rwa [abs_of_nonneg hvd]
    · push Not at hvd
      have hle := Finset.le_sup' (fun k ↦ |glmCglEig vd 0 (U 0) (magSq U) (U 4) (pPerp U) u k|)
        (by decide : (0 : Fin 10) ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)))
      have heig : glmCglEig vd 0 (U 0) (magSq U) (U 4) (pPerp U) u 0 = vd - cf := by
        rw [glmCglEig_apply]; rfl
      rw [heig, abs_of_nonpos (by linarith), neg_sub] at hle; rw [abs_of_neg hvd]; linarith

theorem nonGlmMaxSpeedX_nonneg (U : Fin 10 → ℝ) : 0 ≤ nonGlmMaxSpeedX U :=
  sup'_abs_nonneg _ (by decide : (0 : Fin 10) ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10))) _
theorem nonGlmMaxSpeedY_nonneg (U : Fin 10 → ℝ) : 0 ≤ nonGlmMaxSpeedY U :=
  sup'_abs_nonneg _ (by decide : (0 : Fin 10) ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset (Fin 10))) _
theorem nonGlmMaxSpeedX_eq {U : Fin 10 → ℝ} (hadm : IsAdmissibleDomain U) : nonGlmMaxSpeedX U =
    |vx U| + Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) (unitBX U ^ 2)) :=
  nonGlmMaxSpeed_eq hadm (unitBX_sq_mem_Icc U)
theorem nonGlmMaxSpeedY_eq {U : Fin 10 → ℝ} (hadm : IsAdmissibleDomain U) : nonGlmMaxSpeedY U =
    |vy U| + Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) (unitBY U ^ 2)) :=
  nonGlmMaxSpeed_eq hadm (unitBY_sq_mem_Icc U)
theorem cleaningSpeed1D_nonneg {α : ℝ} (hα : 0 ≤ α) (U : Fin 10 → ℝ) :
    0 ≤ cleaningSpeed1D α U := mul_nonneg hα (nonGlmMaxSpeedX_nonneg U)
theorem cleaningSpeed2D_nonneg {α : ℝ} (hα : 0 ≤ α) (U : Fin 10 → ℝ) :
    0 ≤ cleaningSpeed2D α U := mul_nonneg hα (le_max_of_le_left (nonGlmMaxSpeedX_nonneg U))
theorem cellMaxWaveSpeedX_nonneg (ch : ℝ) (U : Fin 10 → ℝ) : 0 ≤ cellMaxWaveSpeedX ch U :=
  sup'_abs_nonneg _ (Finset.mem_univ (0 : Fin 10)) _
theorem cellMaxWaveSpeedY_nonneg (ch : ℝ) (U : Fin 10 → ℝ) : 0 ≤ cellMaxWaveSpeedY ch U :=
  sup'_abs_nonneg _ (Finset.mem_univ (0 : Fin 10)) _
theorem cflTimeStep_nonneg {cfl ch Δx Δy : ℝ} (hcfl : 0 ≤ cfl) (hdx : 0 ≤ Δx)
    (hdy : 0 ≤ Δy) (U : Fin 10 → ℝ) : 0 ≤ cflTimeStep cfl ch Δx Δy U := by
  rw [cflTimeStep_apply]; have := cellMaxWaveSpeedX_nonneg ch U
  have := cellMaxWaveSpeedY_nonneg ch U; positivity
theorem cflTimeStepGrid_nonneg {Nx Ny : ℕ} {cfl ch Δx Δy : ℝ}
    (hcfl : 0 ≤ cfl) (hdx : 0 ≤ Δx) (hdy : 0 ≤ Δy) (U : ℤ → ℤ → Fin 10 → ℝ) :
    0 ≤ cflTimeStepGrid Nx Ny cfl ch Δx Δy U := by
  rw [cflTimeStepGrid_def]; split_ifs with h
  · let f : ℤ × ℤ → ℝ := fun p ↦
      cellMaxWaveSpeedX ch (U p.1 p.2) / Δx + cellMaxWaveSpeedY ch (U p.1 p.2) / Δy
    have h11 : 0 ≤ f (1, 1) := add_nonneg
      (div_nonneg (cellMaxWaveSpeedX_nonneg ch _) hdx)
      (div_nonneg (cellMaxWaveSpeedY_nonneg ch _) hdy)
    exact div_nonneg hcfl (h11.trans (Finset.le_sup' f (by simp; omega)))
  · exact le_rfl

/-- Centered 2D discrete magnetic divergence `(\nabla \cdot \mathbf{B})_{i,j}` (`L782`). -/
noncomputable def discreteDivB (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  (U (i + 1) j 6 - U (i - 1) j 6) / (2 * Δx) + (U i (j + 1) 7 - U i (j - 1) 7) / (2 * Δy)
@[simp] theorem discreteDivB_apply (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    discreteDivB Δx Δy U i j = (U (i + 1) j 6 - U (i - 1) j 6) / (2 * Δx) +
      (U i (j + 1) 7 - U i (j - 1) 7) / (2 * Δy) := by rfl

/-- Grid `L_1` discrete divergence norm `\|\nabla \cdot \mathbf{B}\|_1` (`L778`). -/
noncomputable def divBL1Norm (Nx Ny : ℕ) (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc (1 : ℤ) Nx, ∑ j ∈ Finset.Icc (1 : ℤ) Ny,
    |discreteDivB Δx Δy U i j|) / ((Nx : ℝ) * (Ny : ℝ))
theorem divBL1Norm_def (Nx Ny : ℕ) (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    divBL1Norm Nx Ny Δx Δy U = (∑ i ∈ Finset.Icc (1 : ℤ) Nx, ∑ j ∈ Finset.Icc (1 : ℤ) Ny,
      |discreteDivB Δx Δy U i j|) / ((Nx : ℝ) * (Ny : ℝ)) := by rfl

/-- Grid `L_2` discrete divergence norm `\|\nabla \cdot \mathbf{B}\|_2` (`L780`). -/
noncomputable def divBL2Norm (Nx Ny : ℕ) (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ Finset.Icc (1 : ℤ) Nx, ∑ j ∈ Finset.Icc (1 : ℤ) Ny,
    discreteDivB Δx Δy U i j ^ 2) / ((Nx : ℝ) * (Ny : ℝ)))
theorem divBL2Norm_def (Nx Ny : ℕ) (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    divBL2Norm Nx Ny Δx Δy U = Real.sqrt ((∑ i ∈ Finset.Icc (1 : ℤ) Nx,
      ∑ j ∈ Finset.Icc (1 : ℤ) Ny, discreteDivB Δx Δy U i j ^ 2) / ((Nx : ℝ) * (Ny : ℝ))) := by
  rfl

theorem divBL1Norm_nonneg (Nx Ny : ℕ) (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    0 ≤ divBL1Norm Nx Ny Δx Δy U := by
  rw [divBL1Norm_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (by positivity)
theorem divBL2Norm_nonneg (Nx Ny : ℕ) (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    0 ≤ divBL2Norm Nx Ny Δx Δy U := Real.sqrt_nonneg _

/-- Cauchy--Schwarz: `\|\nabla \cdot \mathbf{B}\|_1 \le \|\nabla \cdot \mathbf{B}\|_2`. -/
theorem divBL1Norm_le_divBL2Norm {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Δx Δy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    divBL1Norm Nx Ny Δx Δy U ≤ divBL2Norm Nx Ny Δx Δy U := by
  rw [divBL1Norm_def, divBL2Norm_def]
  set sx := Finset.Icc (1 : ℤ) Nx; set sy := Finset.Icc (1 : ℤ) Ny; set grid := sx ×ˢ sy
  have hcard : ((grid.card : ℕ) : ℝ) = (Nx : ℝ) * (Ny : ℝ) := by
    rw [Finset.card_product, show sx.card = Nx by simp only [sx, Int.card_Icc]; omega,
      show sy.card = Ny by simp only [sy, Int.card_Icc]; omega, Nat.cast_mul]
  have hsum1 : (∑ i ∈ sx, ∑ j ∈ sy, |discreteDivB Δx Δy U i j|) =
      ∑ p ∈ grid, |discreteDivB Δx Δy U p.1 p.2| := by rw [Finset.sum_product]
  have hsum2 : (∑ i ∈ sx, ∑ j ∈ sy, discreteDivB Δx Δy U i j ^ 2) =
      ∑ p ∈ grid, |discreteDivB Δx Δy U p.1 p.2| ^ 2 := by
    have h : (∑ i ∈ sx, ∑ j ∈ sy, discreteDivB Δx Δy U i j ^ 2) =
        ∑ i ∈ sx, ∑ j ∈ sy, |discreteDivB Δx Δy U i j| ^ 2 := by simp_rw [sq_abs]
    rw [h, Finset.sum_product]
  have hcs := sq_sum_le_card_mul_sum_sq (s := grid) (f := fun p ↦ |discreteDivB Δx Δy U p.1 p.2|)
  rw [hcard, ← hsum1, ← hsum2] at hcs
  have hNpos : (0 : ℝ) < (Nx : ℝ) * (Ny : ℝ) := by positivity
  refine Real.le_sqrt_of_sq_le ?_; rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
  nlinarith

end CleaningCflAndDivergence

section BenchmarkHelpers

/-- Construct a 10-component state `(ρ, vx, vy, vz, p_∥, p_⊥, Bx, By, Bz, Ψ)`. -/
def cglVec (ρ vx vy vz pPar pPerp bx by_ bz ψ : ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => ρ | 1 => vx | 2 => vy | 3 => vz | 4 => pPar | 5 => pPerp
  | 6 => bx | 7 => by_ | 8 => bz | _ => ψ
theorem cglVec_def (ρ vx vy vz pPar pPerp bx by_ bz ψ : ℝ) :
    cglVec ρ vx vy vz pPar pPerp bx by_ bz ψ = fun i ↦
      match i.1 with
      | 0 => ρ | 1 => vx | 2 => vy | 3 => vz | 4 => pPar | 5 => pPerp
      | 6 => bx | 7 => by_ | 8 => bz | _ => ψ := by rfl
@[simp] theorem cglVec_zero (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 0 = a := by rfl
@[simp] theorem cglVec_one (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 1 = b := by rfl
@[simp] theorem cglVec_two (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 2 = c := by rfl
@[simp] theorem cglVec_three (a b c d e f g h j k : ℝ) :
    cglVec a b c d e f g h j k 3 = d := by rfl
@[simp] theorem cglVec_four (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 4 = e := by rfl
@[simp] theorem cglVec_five (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 5 = f := by rfl
@[simp] theorem cglVec_six (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 6 = g := by rfl
@[simp] theorem cglVec_seven (a b c d e f g h j k : ℝ) :
    cglVec a b c d e f g h j k 7 = h := by rfl
@[simp] theorem cglVec_eight (a b c d e f g h j k : ℝ) :
    cglVec a b c d e f g h j k 8 = j := by rfl
@[simp] theorem cglVec_nine (a b c d e f g h j k : ℝ) : cglVec a b c d e f g h j k 9 = k := by rfl

private lemma pPerp_primToCons {W : Fin 10 → ℝ} (hρ : W 0 ≠ 0) : pPerp (primToCons W) = W 5 := by
  have h := congrFun (consToPrim_primToCons hρ) 5; simpa [consToPrim_five] using h

/-- Strict positivity of `primToCons W` from positive primitive density and pressures. -/
theorem isPositiveState_primToCons {W : Fin 10 → ℝ}
    (hρ : 0 < W 0) (hp4 : 0 < W 4) (hp5 : 0 < W 5) : IsPositiveState (primToCons W) := by
  rw [isPositiveState_iff, primToCons_zero, primToCons_four, pPerp_primToCons hρ.ne']
  exact ⟨hρ, hp4, hp5⟩

private lemma pMin_lt_pPar_le_pMax_of_iso {U : Fin 10 → ℝ}
    (hp : 0 < pPerp U) (hiso : U 4 = pPerp U) : pMin U < U 4 ∧ U 4 ≤ pMax U := by
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hden : 0 < 6 * pPerp U + 3 * magSq U := by linarith
  exact ⟨by rw [pMin_apply, div_lt_iff₀ hden, hiso]; nlinarith,
    by rw [pMax_apply, hiso]; linarith⟩

/-- Any isotropic conservative state (`p_∥ = p_⊥ > 0`, `ρ > 0`) lies in `IsAdmissibleDomain`. -/
theorem isAdmissibleDomain_of_iso {U : Fin 10 → ℝ}
    (hρ : 0 < U 0) (hp : 0 < pPerp U) (hiso : U 4 = pPerp U) : IsAdmissibleDomain U :=
  have ⟨hmin, hmax⟩ := pMin_lt_pPar_le_pMax_of_iso hp hiso
  isAdmissibleDomain_iff.mpr ⟨isPositiveState_iff.mpr ⟨hρ, by linarith, hp⟩, hmin.le, hmax⟩

/-- Isotropic primitive states (`0 < W 0`, `0 < W 5`, `W 4 = W 5`) map to admissible states. -/
theorem isAdmissibleDomain_primToCons_of_iso {W : Fin 10 → ℝ}
    (hρ : 0 < W 0) (hp : 0 < W 5) (hiso : W 4 = W 5) : IsAdmissibleDomain (primToCons W) := by
  refine isAdmissibleDomain_of_iso (by simpa using hρ) ?_ ?_
  · rwa [pPerp_primToCons hρ.ne']
  · rw [primToCons_four, pPerp_primToCons hρ.ne', hiso]

private lemma sin_density_pos (θ : ℝ) : 0 < 1 + 0.2 * Real.sin θ := by
  linarith [Real.neg_one_le_sin θ]

private lemma hasDerivAt_wave_t (a t : ℝ) :
    HasDerivAt (fun τ ↦ 1 + 0.2 * Real.sin (a - τ)) (-0.2 * Real.cos (a - t)) t := by
  have hsub : HasDerivAt (fun τ ↦ a - τ) (-1) t := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id t).const_mul (-1 : ℝ)).const_add a
  simpa [mul_assoc] using (hsub.sin.const_mul 0.2).const_add 1

private lemma hasDerivAt_wave_x (x b : ℝ) :
    HasDerivAt (fun ξ ↦ 1 + 0.2 * Real.sin (ξ + b)) (0.2 * Real.cos (x + b)) x := by
  simpa using (((hasDerivAt_id x).add_const b).sin.const_mul 0.2).const_add 1

private lemma primToCons_cglVec {ρ vx vy vz p bx by_ bz : ℝ} :
    primToCons (cglVec ρ vx vy vz p p bx by_ bz 0) =
      cglVec ρ (ρ * vx) (ρ * vy) (ρ * vz) p
        (ρ * ((1 / 2 : ℝ) * (vx ^ 2 + vy ^ 2 + vz ^ 2)) +
          ((1 / 2 : ℝ) * (bx ^ 2 + by_ ^ 2 + bz ^ 2) + (1 / 2 : ℝ) * p + p))
        bx by_ bz 0 := by
  ext i; fin_cases i <;> simp; ring

private lemma fluxX_cglVec {ch ρ vx vy vz p bx by_ bz : ℝ} (hρ : ρ ≠ 0) :
    fluxX ch (primToCons (cglVec ρ vx vy vz p p bx by_ bz 0)) =
      cglVec (ρ * vx) (ρ * vx ^ 2 + (p - (bx ^ 2 - (bx ^ 2 + by_ ^ 2 + bz ^ 2) / 2)))
        (ρ * (vx * vy) - bx * by_) (ρ * (vx * vz) - bx * bz) (p * vx)
        (ρ * ((1 / 2 : ℝ) * vx * (vx ^ 2 + vy ^ 2 + vz ^ 2)) +
          (vx * ((bx ^ 2 + by_ ^ 2 + bz ^ 2) + 5 / 2 * p) - bx * (vx * bx + vy * by_ + vz * bz)))
        0 (vx * by_ - vy * bx) (vx * bz - vz * bx) (ch * bx) := by
  ext i; fin_cases i <;> simp [hρ] <;> field_simp [hρ] <;> ring

private lemma fluxY_cglVec {ch ρ vx vy vz p bx by_ bz : ℝ} (hρ : ρ ≠ 0) :
    fluxY ch (primToCons (cglVec ρ vx vy vz p p bx by_ bz 0)) =
      cglVec (ρ * vy) (ρ * (vx * vy) - bx * by_)
        (ρ * vy ^ 2 + (p - (by_ ^ 2 - (bx ^ 2 + by_ ^ 2 + bz ^ 2) / 2)))
        (ρ * (vy * vz) - by_ * bz) (p * vy)
        (ρ * ((1 / 2 : ℝ) * vy * (vx ^ 2 + vy ^ 2 + vz ^ 2)) +
          (vy * ((bx ^ 2 + by_ ^ 2 + bz ^ 2) + 5 / 2 * p) - by_ * (vx * bx + vy * by_ + vz * bz)))
        (vy * bx - vx * by_) 0 (vy * bz - vz * by_) (ch * by_) := by
  ext i; fin_cases i <;> simp [hρ] <;> field_simp [hρ] <;> ring

private lemma hasDerivAt_advect_cons {vx vy vz p bx by_ bz : ℝ} {ρ : ℝ → ℝ} {dρ t : ℝ}
    (hρ : HasDerivAt ρ dρ t) :
    HasDerivAt (fun τ ↦ primToCons (cglVec (ρ τ) vx vy vz p p bx by_ bz 0))
      (cglVec dρ (dρ * vx) (dρ * vy) (dρ * vz) 0
        (dρ * ((1 / 2 : ℝ) * (vx ^ 2 + vy ^ 2 + vz ^ 2))) 0 0 0 0) t := by
  rw [hasDerivAt_pi]; intro i; simp_rw [primToCons_cglVec]
  fin_cases i <;> simp only [Fin.reduceFinMk, cglVec_zero, cglVec_one, cglVec_two, cglVec_three,
      cglVec_four, cglVec_five, cglVec_six, cglVec_seven, cglVec_eight, cglVec_nine] <;> first
    | exact hasDerivAt_const _ _ | exact hρ | exact hρ.mul_const _
    | exact (hρ.mul_const _).add_const _

private lemma hasDerivAt_advect_fluxX {ch vx vy vz p bx by_ bz : ℝ} {ρ : ℝ → ℝ} {dρ x : ℝ}
    (hρne : ∀ ξ, ρ ξ ≠ 0) (hρ : HasDerivAt ρ dρ x) :
    HasDerivAt (fun ξ ↦ fluxX ch (primToCons (cglVec (ρ ξ) vx vy vz p p bx by_ bz 0)))
      (cglVec (dρ * vx) (dρ * vx ^ 2) (dρ * (vx * vy)) (dρ * (vx * vz)) 0
        (dρ * ((1 / 2 : ℝ) * vx * (vx ^ 2 + vy ^ 2 + vz ^ 2))) 0 0 0 0) x := by
  rw [hasDerivAt_pi]; intro i
  have hfn : (fun ξ ↦ fluxX ch (primToCons (cglVec (ρ ξ) vx vy vz p p bx by_ bz 0)) i) =
      fun ξ ↦ cglVec (ρ ξ * vx) (ρ ξ * vx ^ 2 + (p - (bx ^ 2 - (bx ^ 2 + by_ ^ 2 + bz ^ 2) / 2)))
        (ρ ξ * (vx * vy) - bx * by_) (ρ ξ * (vx * vz) - bx * bz) (p * vx)
        (ρ ξ * ((1 / 2 : ℝ) * vx * (vx ^ 2 + vy ^ 2 + vz ^ 2)) +
          (vx * ((bx ^ 2 + by_ ^ 2 + bz ^ 2) + 5 / 2 * p) - bx * (vx * bx + vy * by_ + vz * bz)))
        0 (vx * by_ - vy * bx) (vx * bz - vz * bx) (ch * bx) i :=
    funext fun ξ ↦ congrFun (fluxX_cglVec (hρne ξ)) i
  rw [hfn]
  fin_cases i <;> simp only [Fin.reduceFinMk, cglVec_zero, cglVec_one, cglVec_two, cglVec_three,
      cglVec_four, cglVec_five, cglVec_six, cglVec_seven, cglVec_eight, cglVec_nine] <;> first
    | exact hasDerivAt_const _ _ | exact hρ.mul_const _
    | exact (hρ.mul_const _).add_const _

private lemma hasDerivAt_advect_fluxY {ch vx vy vz p bx by_ bz : ℝ} {ρ : ℝ → ℝ} {dρ y : ℝ}
    (hρne : ∀ η, ρ η ≠ 0) (hρ : HasDerivAt ρ dρ y) :
    HasDerivAt (fun η ↦ fluxY ch (primToCons (cglVec (ρ η) vx vy vz p p bx by_ bz 0)))
      (cglVec (dρ * vy) (dρ * (vx * vy)) (dρ * vy ^ 2) (dρ * (vy * vz)) 0
        (dρ * ((1 / 2 : ℝ) * vy * (vx ^ 2 + vy ^ 2 + vz ^ 2))) 0 0 0 0) y := by
  rw [hasDerivAt_pi]; intro i
  have hfn : (fun η ↦ fluxY ch (primToCons (cglVec (ρ η) vx vy vz p p bx by_ bz 0)) i) =
      fun η ↦ cglVec (ρ η * vy) (ρ η * (vx * vy) - bx * by_)
        (ρ η * vy ^ 2 + (p - (by_ ^ 2 - (bx ^ 2 + by_ ^ 2 + bz ^ 2) / 2)))
        (ρ η * (vy * vz) - by_ * bz) (p * vy)
        (ρ η * ((1 / 2 : ℝ) * vy * (vx ^ 2 + vy ^ 2 + vz ^ 2)) +
          (vy * ((bx ^ 2 + by_ ^ 2 + bz ^ 2) + 5 / 2 * p) - by_ * (vx * bx + vy * by_ + vz * bz)))
        (vy * bx - vx * by_) 0 (vy * bz - vz * by_) (ch * by_) i :=
    funext fun η ↦ congrFun (fluxY_cglVec (hρne η)) i
  rw [hfn]
  fin_cases i <;> simp only [Fin.reduceFinMk, cglVec_zero, cglVec_one, cglVec_two, cglVec_three,
      cglVec_four, cglVec_five, cglVec_six, cglVec_seven, cglVec_eight, cglVec_nine] <;> first
    | exact hasDerivAt_const _ _ | exact hρ.mul_const _
    | exact (hρ.mul_const _).add_const _

private lemma divB_zero_of_const {f : ℝ → ℝ → Fin 10 → ℝ} {x y : ℝ}
    (h1 : ∀ ξ, f ξ y 6 = f 0 y 6) (h2 : ∀ η, f x η 7 = f x 0 7) :
    deriv (fun ξ ↦ f ξ y 6) x + deriv (fun η ↦ f x η 7) y = 0 := by
  simp [funext h1, funext h2]

private lemma sum_sq_pos_of_sqrt_ne_zero {x y : ℝ} (h : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0) :
    0 < x ^ 2 + y ^ 2 := by
  by_contra! hle; exact h (by simp [le_antisymm hle (by positivity)])

private lemma hasDerivAt_sqrt_sum_sq_x {x y : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun ξ ↦ Real.sqrt (ξ ^ 2 + y ^ 2)) (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  have hsq : HasDerivAt (fun ξ ↦ ξ ^ 2 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (y ^ 2)
  have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
  convert hsq.sqrt hxy.ne' using 1; field_simp [hr.ne']

private lemma hasDerivAt_inv_sqrt_sum_sq_x {x y : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun ξ ↦ 1 / Real.sqrt (ξ ^ 2 + y ^ 2))
      (-(x / Real.sqrt (x ^ 2 + y ^ 2) ^ 3)) x := by
  have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
  convert (hasDerivAt_sqrt_sum_sq_x hxy).inv hr.ne' using 1
  · ext ξ; simp [one_div]
  · field_simp [hr.ne']

end BenchmarkHelpers

section OneDimBenchmarks

/-- Test 6.1 exact primitive solution at `(x, t)` (`cas-sc-main.tex:809-812`). -/
noncomputable def liu2025ExactPrim1D (x t : ℝ) : Fin 10 → ℝ :=
  cglVec (1 + 0.2 * Real.sin (x - t)) 1 0 0 2 2 0.5 1 1.5 0
@[simp] theorem liu2025ExactPrim1D_apply (x t : ℝ) :
    liu2025ExactPrim1D x t = cglVec (1 + 0.2 * Real.sin (x - t)) 1 0 0 2 2 0.5 1 1.5 0 := by rfl

/-- Test 6.1 initial primitive state (`cas-sc-main.tex:809-810`). -/
noncomputable def liu2025Prim1D (x : ℝ) : Fin 10 → ℝ := liu2025ExactPrim1D x 0
@[simp] theorem liu2025Prim1D_apply (x : ℝ) : liu2025Prim1D x = liu2025ExactPrim1D x 0 := by rfl

/-- Test 6.1 initial conservative state. -/
noncomputable def liu2025Cons1D (x : ℝ) : Fin 10 → ℝ := primToCons (liu2025Prim1D x)
@[simp] theorem liu2025Cons1D_apply (x : ℝ) :
    liu2025Cons1D x = primToCons (liu2025Prim1D x) := by rfl

/-- Test 6.1 exact conservative solution `U(x, t)` (`cas-sc-main.tex:809-812`). -/
noncomputable def liu2025ExactCons1D (x t : ℝ) : Fin 10 → ℝ :=
  primToCons (liu2025ExactPrim1D x t)
@[simp] theorem liu2025ExactCons1D_apply (x t : ℝ) :
    liu2025ExactCons1D x t = primToCons (liu2025ExactPrim1D x t) := by rfl

theorem liu2025ExactCons1D_zero (x : ℝ) : liu2025ExactCons1D x 0 = liu2025Cons1D x := by rfl
theorem liu2025ExactCons1D_isAdmissible (x t : ℝ) : IsAdmissibleDomain (liu2025ExactCons1D x t) :=
  isAdmissibleDomain_primToCons_of_iso (sin_density_pos (x - t)) (by norm_num) (by norm_num)
theorem liu2025ExactCons1D_isPositive (x t : ℝ) : IsPositiveState (liu2025ExactCons1D x t) :=
  (liu2025ExactCons1D_isAdmissible x t).isPositiveState
theorem liu2025Cons1D_isAdmissible (x : ℝ) : IsAdmissibleDomain (liu2025Cons1D x) :=
  liu2025ExactCons1D_isAdmissible x 0
theorem liu2025Cons1D_isPositive (x : ℝ) : IsPositiveState (liu2025Cons1D x) :=
  (liu2025Cons1D_isAdmissible x).isPositiveState

/-- Test 6.1 exact solution satisfies the 1D GLM-CGL PDE `∂_t U + ∂_x f_x = 0` for all `ch`. -/
theorem liu2025ExactCons1D_pde (ch x t : ℝ) :
    deriv (fun τ ↦ liu2025ExactCons1D x τ) t +
      deriv (fun ξ ↦ fluxX ch (liu2025ExactCons1D ξ t)) x = 0 := by
  have hdt := hasDerivAt_advect_cons (vx := 1) (vy := 0) (vz := 0) (p := 2)
    (bx := 0.5) (by_ := 1) (bz := 1.5) (hasDerivAt_wave_t x t)
  have hx : HasDerivAt (fun ξ ↦ 1 + 0.2 * Real.sin (ξ - t)) (0.2 * Real.cos (x - t)) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_wave_x x (-t)
  have hdx := hasDerivAt_advect_fluxX (ch := ch) (vx := 1) (vy := 0) (vz := 0) (p := 2)
    (bx := 0.5) (by_ := 1) (bz := 1.5) (fun ξ ↦ (sin_density_pos (ξ - t)).ne') hx
  change deriv (fun τ ↦ primToCons (cglVec (1 + 0.2 * Real.sin (x - τ)) 1 0 0 2 2 0.5 1 1.5 0)) t +
    deriv (fun ξ ↦ fluxX ch (primToCons
      (cglVec (1 + 0.2 * Real.sin (ξ - t)) 1 0 0 2 2 0.5 1 1.5 0))) x = 0
  rw [hdt.deriv, hdx.deriv]; ext i; fin_cases i <;> simp

/-- Test 6.2 initial primitive state (`cas-sc-main.tex:831-840`). -/
noncomputable def artificialDivBPrim1D (x : ℝ) : Fin 10 → ℝ :=
  let bx := if x ≤ -0.8 then 0 else if x ≤ -0.6 then -2 * (x + 0.8)
    else if x ≤ 0.6 then Real.exp (-((x / 0.11) ^ 2 / 2)) else 0.5
  cglVec 1 0 0 0 1 1 bx 0 0 0
@[simp] theorem artificialDivBPrim1D_apply (x : ℝ) :
    artificialDivBPrim1D x = cglVec 1 0 0 0 1 1
      (if x ≤ -0.8 then 0 else if x ≤ -0.6 then -2 * (x + 0.8)
        else if x ≤ 0.6 then Real.exp (-((x / 0.11) ^ 2 / 2)) else 0.5) 0 0 0 := by rfl

/-- Test 6.2 initial conservative state. -/
noncomputable def artificialDivBCons1D (x : ℝ) : Fin 10 → ℝ :=
  primToCons (artificialDivBPrim1D x)
@[simp] theorem artificialDivBCons1D_apply (x : ℝ) :
    artificialDivBCons1D x = primToCons (artificialDivBPrim1D x) := by rfl

theorem artificialDivBCons1D_isAdmissible (x : ℝ) : IsAdmissibleDomain (artificialDivBCons1D x) :=
  isAdmissibleDomain_primToCons_of_iso (by norm_num) (by norm_num) (by norm_num)
theorem artificialDivBCons1D_isPositive (x : ℝ) : IsPositiveState (artificialDivBCons1D x) :=
  (artificialDivBCons1D_isAdmissible x).isPositiveState

theorem artificialDivBCons1D_deriv_bx {x : ℝ} (hx1 : -0.8 < x) (hx2 : x < -0.6) :
    deriv (fun ξ ↦ artificialDivBCons1D ξ 6) x = -2 := by
  have hev : (fun ξ ↦ artificialDivBCons1D ξ 6) =ᶠ[𝓝 x] fun ξ ↦ -2 * (ξ + 0.8) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩] with ξ hξ
    have h1 : ¬(ξ ≤ -0.8) := not_le.mpr hξ.1; have h2 : ξ ≤ -0.6 := hξ.2.le; simp [h1, h2]
  have hd : HasDerivAt (fun ξ : ℝ ↦ -2 * (ξ + 0.8)) (-2) x := by
    simpa using ((hasDerivAt_id x).add_const (0.8 : ℝ)).const_mul (-2 : ℝ)
  exact (hd.congr_of_eventuallyEq hev).deriv

theorem artificialDivBCons1D_divB_ne_zero {x : ℝ} (hx1 : -0.8 < x) (hx2 : x < -0.6) :
    deriv (fun ξ ↦ artificialDivBCons1D ξ 6) x ≠ 0 := by
  rw [artificialDivBCons1D_deriv_bx hx1 hx2]; norm_num

/-- Test 6.3 Brio--Wu left primitive state (`cas-sc-main.tex:866`). -/
def brioWuLeftPrim : Fin 10 → ℝ := cglVec 1 0 0 0 1 1 0.75 1 0 0
@[simp] theorem brioWuLeftPrim_apply :
    brioWuLeftPrim = cglVec 1 0 0 0 1 1 0.75 1 0 0 := by rfl

/-- Test 6.3 Brio--Wu right primitive state (`cas-sc-main.tex:867`). -/
def brioWuRightPrim : Fin 10 → ℝ := cglVec 0.125 0 0 0 0.1 0.1 0.75 (-1) 0 0
@[simp] theorem brioWuRightPrim_apply :
    brioWuRightPrim = cglVec 0.125 0 0 0 0.1 0.1 0.75 (-1) 0 0 := by rfl

/-- Test 6.3 Brio--Wu 1D primitive state (`cas-sc-main.tex:865-868`). -/
noncomputable def brioWuPrim1D (x : ℝ) : Fin 10 → ℝ :=
  if x ≤ 0 then brioWuLeftPrim else brioWuRightPrim
@[simp] theorem brioWuPrim1D_apply (x : ℝ) :
    brioWuPrim1D x = if x ≤ 0 then brioWuLeftPrim else brioWuRightPrim := by rfl

/-- Test 6.3 Brio--Wu 1D conservative state. -/
noncomputable def brioWuCons1D (x : ℝ) : Fin 10 → ℝ := primToCons (brioWuPrim1D x)
@[simp] theorem brioWuCons1D_apply (x : ℝ) :
    brioWuCons1D x = primToCons (brioWuPrim1D x) := by rfl

theorem brioWuCons1D_isAdmissible (x : ℝ) : IsAdmissibleDomain (brioWuCons1D x) := by
  rw [brioWuCons1D_apply, brioWuPrim1D_apply]
  split_ifs <;> exact isAdmissibleDomain_primToCons_of_iso (by norm_num) (by norm_num) (by norm_num)
theorem brioWuCons1D_isPositive (x : ℝ) : IsPositiveState (brioWuCons1D x) :=
  (brioWuCons1D_isAdmissible x).isPositiveState

end OneDimBenchmarks

section TwoDimAccuracyAndAlfven

/-- Test 6.4 exact 2D primitive solution at `(x, y, t)` (`cas-sc-main.tex:905-908`). -/
noncomputable def liu2025ExactPrim2D (x y t : ℝ) : Fin 10 → ℝ :=
  cglVec (1 + 0.2 * Real.sin (x + y - t)) 0.5 0.5 0 2 2 0.5 1 1.5 0
@[simp] theorem liu2025ExactPrim2D_apply (x y t : ℝ) : liu2025ExactPrim2D x y t =
    cglVec (1 + 0.2 * Real.sin (x + y - t)) 0.5 0.5 0 2 2 0.5 1 1.5 0 := by rfl

/-- Test 6.4 initial 2D primitive state (`cas-sc-main.tex:905-906`). -/
noncomputable def liu2025Prim2D (x y : ℝ) : Fin 10 → ℝ := liu2025ExactPrim2D x y 0
@[simp] theorem liu2025Prim2D_apply (x y : ℝ) :
    liu2025Prim2D x y = liu2025ExactPrim2D x y 0 := by rfl

/-- Test 6.4 initial 2D conservative state. -/
noncomputable def liu2025Cons2D (x y : ℝ) : Fin 10 → ℝ := primToCons (liu2025Prim2D x y)
@[simp] theorem liu2025Cons2D_apply (x y : ℝ) :
    liu2025Cons2D x y = primToCons (liu2025Prim2D x y) := by rfl

/-- Test 6.4 exact 2D conservative solution `U(x, y, t)`. -/
noncomputable def liu2025ExactCons2D (x y t : ℝ) : Fin 10 → ℝ :=
  primToCons (liu2025ExactPrim2D x y t)
@[simp] theorem liu2025ExactCons2D_apply (x y t : ℝ) :
    liu2025ExactCons2D x y t = primToCons (liu2025ExactPrim2D x y t) := by rfl

theorem liu2025ExactCons2D_zero (x y : ℝ) : liu2025ExactCons2D x y 0 = liu2025Cons2D x y := by rfl
theorem liu2025ExactCons2D_isAdmissible (x y t : ℝ) :
    IsAdmissibleDomain (liu2025ExactCons2D x y t) :=
  isAdmissibleDomain_primToCons_of_iso (sin_density_pos (x + y - t)) (by norm_num) (by norm_num)
theorem liu2025ExactCons2D_isPositive (x y t : ℝ) : IsPositiveState (liu2025ExactCons2D x y t) :=
  (liu2025ExactCons2D_isAdmissible x y t).isPositiveState
theorem liu2025Cons2D_isAdmissible (x y : ℝ) : IsAdmissibleDomain (liu2025Cons2D x y) :=
  liu2025ExactCons2D_isAdmissible x y 0
theorem liu2025Cons2D_isPositive (x y : ℝ) : IsPositiveState (liu2025Cons2D x y) :=
  (liu2025Cons2D_isAdmissible x y).isPositiveState

/-- Test 6.4 exact solution satisfies `∂_t U + ∂_x f_x + ∂_y f_y = 0` for all `ch`. -/
theorem liu2025ExactCons2D_pde (ch x y t : ℝ) :
    deriv (fun τ ↦ liu2025ExactCons2D x y τ) t +
      deriv (fun ξ ↦ fluxX ch (liu2025ExactCons2D ξ y t)) x +
      deriv (fun η ↦ fluxY ch (liu2025ExactCons2D x η t)) y = 0 := by
  have hdt := hasDerivAt_advect_cons (vx := 0.5) (vy := 0.5) (vz := 0) (p := 2)
    (bx := 0.5) (by_ := 1) (bz := 1.5) (hasDerivAt_wave_t (x + y) t)
  have hx : HasDerivAt (fun ξ ↦ 1 + 0.2 * Real.sin (ξ + y - t))
      (0.2 * Real.cos (x + y - t)) x := by
    simpa [add_sub_assoc] using hasDerivAt_wave_x x (y - t)
  have hy : HasDerivAt (fun η ↦ 1 + 0.2 * Real.sin (x + η - t))
      (0.2 * Real.cos (x + y - t)) y := by
    simpa [add_comm x, add_sub_assoc] using hasDerivAt_wave_x y (x - t)
  have hdx := hasDerivAt_advect_fluxX (ch := ch) (vx := 0.5) (vy := 0.5) (vz := 0) (p := 2)
    (bx := 0.5) (by_ := 1) (bz := 1.5) (fun ξ ↦ (sin_density_pos (ξ + y - t)).ne') hx
  have hdy := hasDerivAt_advect_fluxY (ch := ch) (vx := 0.5) (vy := 0.5) (vz := 0) (p := 2)
    (bx := 0.5) (by_ := 1) (bz := 1.5) (fun η ↦ (sin_density_pos (x + η - t)).ne') hy
  change deriv (fun τ ↦ primToCons
      (cglVec (1 + 0.2 * Real.sin (x + y - τ)) 0.5 0.5 0 2 2 0.5 1 1.5 0)) t +
    deriv (fun ξ ↦ fluxX ch (primToCons
      (cglVec (1 + 0.2 * Real.sin (ξ + y - t)) 0.5 0.5 0 2 2 0.5 1 1.5 0))) x +
    deriv (fun η ↦ fluxY ch (primToCons
      (cglVec (1 + 0.2 * Real.sin (x + η - t)) 0.5 0.5 0 2 2 0.5 1 1.5 0))) y = 0
  rw [hdt.deriv, hdx.deriv, hdy.deriv]; ext i; fin_cases i <;> simp <;> ring

/-- Propagation angle `\alpha = 30^\circ = \pi / 6` for Test 6.5 (`cas-sc-main.tex:917`). -/
noncomputable def circularAlfvenAngle : ℝ := Real.pi / 6
theorem circularAlfvenAngle_def : circularAlfvenAngle = Real.pi / 6 := by rfl

/-- Test 6.5 circularly polarized Alfvén wave primitive state (`cas-sc-main.tex:913-916`). -/
noncomputable def circularAlfvenPrim2D (x y : ℝ) : Fin 10 → ℝ :=
  let α := circularAlfvenAngle; let xpar := x * Real.cos α + y * Real.sin α
  let bp := 0.1 * Real.sin (2 * Real.pi * xpar); let vz := 0.1 * Real.cos (2 * Real.pi * xpar)
  cglVec 1 (-bp * Real.sin α) (bp * Real.cos α) vz 0.1 0.1
    (Real.cos α - bp * Real.sin α) (Real.sin α + bp * Real.cos α) vz 0
@[simp] theorem circularAlfvenPrim2D_apply (x y : ℝ) :
    circularAlfvenPrim2D x y =
      let α := circularAlfvenAngle; let xpar := x * Real.cos α + y * Real.sin α
      let bp := 0.1 * Real.sin (2 * Real.pi * xpar); let vz := 0.1 * Real.cos (2 * Real.pi * xpar)
      cglVec 1 (-bp * Real.sin α) (bp * Real.cos α) vz 0.1 0.1
        (Real.cos α - bp * Real.sin α) (Real.sin α + bp * Real.cos α) vz 0 := by rfl

/-- Test 6.5 circularly polarized Alfvén wave conservative state. -/
noncomputable def circularAlfvenCons2D (x y : ℝ) : Fin 10 → ℝ :=
  primToCons (circularAlfvenPrim2D x y)
@[simp] theorem circularAlfvenCons2D_apply (x y : ℝ) :
    circularAlfvenCons2D x y = primToCons (circularAlfvenPrim2D x y) := by rfl

theorem circularAlfvenCons2D_isAdmissible (x y : ℝ) :
    IsAdmissibleDomain (circularAlfvenCons2D x y) :=
  isAdmissibleDomain_primToCons_of_iso (by norm_num) (by norm_num) (by norm_num)
theorem circularAlfvenCons2D_isPositive (x y : ℝ) : IsPositiveState (circularAlfvenCons2D x y) :=
  (circularAlfvenCons2D_isAdmissible x y).isPositiveState

theorem circularAlfvenCons2D_divB_zero (x y : ℝ) :
    deriv (fun ξ ↦ circularAlfvenCons2D ξ y 6) x +
      deriv (fun η ↦ circularAlfvenCons2D x η 7) y = 0 := by
  set α := circularAlfvenAngle; set arg := 2 * Real.pi * (x * Real.cos α + y * Real.sin α)
  have hax : HasDerivAt (fun ξ ↦ 2 * Real.pi * (ξ * Real.cos α + y * Real.sin α))
      (2 * Real.pi * Real.cos α) x := by
    simpa [mul_assoc] using
      (((hasDerivAt_id x).mul_const (Real.cos α)).add_const (y * Real.sin α)).const_mul
        (2 * Real.pi)
  have hay : HasDerivAt (fun η ↦ 2 * Real.pi * (x * Real.cos α + η * Real.sin α))
      (2 * Real.pi * Real.sin α) y := by
    simpa [mul_assoc] using
      (((hasDerivAt_id y).mul_const (Real.sin α)).const_add (x * Real.cos α)).const_mul
        (2 * Real.pi)
  have hbx : HasDerivAt (fun ξ ↦ circularAlfvenCons2D ξ y 6)
      (-(0.1 * (Real.cos arg * (2 * Real.pi * Real.cos α)) * Real.sin α)) x := by
    convert (hasDerivAt_const x (Real.cos α)).sub
      ((hax.sin.const_mul 0.1).mul_const (Real.sin α)) using 1
    · ext ξ; simp only [circularAlfvenCons2D_apply, circularAlfvenPrim2D_apply,
        primToCons_six, cglVec_six, α]; rfl
    · simp only [α]; ring
  have hby : HasDerivAt (fun η ↦ circularAlfvenCons2D x η 7)
      (0.1 * (Real.cos arg * (2 * Real.pi * Real.sin α)) * Real.cos α) y := by
    convert (hasDerivAt_const y (Real.sin α)).add
      ((hay.sin.const_mul 0.1).mul_const (Real.cos α)) using 1
    · ext η; simp only [circularAlfvenCons2D_apply, circularAlfvenPrim2D_apply,
        primToCons_seven, cglVec_seven, α]; rfl
    · simp only [α]; ring
  rw [hbx.deriv, hby.deriv]; ring

end TwoDimAccuracyAndAlfven

section TwoDimMhdBenchmarks

/-- Test 6.6 Orszag--Tang initial primitive state (`cas-sc-main.tex:975-978`). -/
noncomputable def orszagTangPrim2D (x y : ℝ) : Fin 10 → ℝ :=
  let s := 1 / Real.sqrt (4 * Real.pi)
  cglVec (25 / (36 * Real.pi)) (-Real.sin (2 * Real.pi * y)) (Real.sin (2 * Real.pi * x)) 0
    (5 / (12 * Real.pi)) (5 / (12 * Real.pi))
    (-Real.sin (2 * Real.pi * y) * s) (Real.sin (4 * Real.pi * x) * s) 0 0
@[simp] theorem orszagTangPrim2D_apply (x y : ℝ) :
    orszagTangPrim2D x y =
      let s := 1 / Real.sqrt (4 * Real.pi)
      cglVec (25 / (36 * Real.pi)) (-Real.sin (2 * Real.pi * y)) (Real.sin (2 * Real.pi * x)) 0
        (5 / (12 * Real.pi)) (5 / (12 * Real.pi))
        (-Real.sin (2 * Real.pi * y) * s) (Real.sin (4 * Real.pi * x) * s) 0 0 := by rfl

/-- Test 6.6 Orszag--Tang conservative state. -/
noncomputable def orszagTangCons2D (x y : ℝ) : Fin 10 → ℝ := primToCons (orszagTangPrim2D x y)
@[simp] theorem orszagTangCons2D_apply (x y : ℝ) :
    orszagTangCons2D x y = primToCons (orszagTangPrim2D x y) := by rfl

theorem orszagTangCons2D_isAdmissible (x y : ℝ) : IsAdmissibleDomain (orszagTangCons2D x y) :=
  isAdmissibleDomain_primToCons_of_iso
    (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))
    (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)) rfl
theorem orszagTangCons2D_isPositive (x y : ℝ) : IsPositiveState (orszagTangCons2D x y) :=
  (orszagTangCons2D_isAdmissible x y).isPositiveState
theorem orszagTangCons2D_divB_zero (x y : ℝ) :
    deriv (fun ξ ↦ orszagTangCons2D ξ y 6) x + deriv (fun η ↦ orszagTangCons2D x η 7) y = 0 :=
  divB_zero_of_const (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Rotor distance `r(x, y) = |(x, y) - (0.5, 0.5)|` (`cas-sc-main.tex:1054`). -/
noncomputable def rotorRadius (x y : ℝ) : ℝ := Real.sqrt ((x - 0.5) ^ 2 + (y - 0.5) ^ 2)
@[simp] theorem rotorRadius_apply (x y : ℝ) :
    rotorRadius x y = Real.sqrt ((x - 0.5) ^ 2 + (y - 0.5) ^ 2) := by rfl

/-- Rotor linear taper `f(r) = (23 - 200 r) / 3` (`cas-sc-main.tex:1054`). -/
noncomputable def rotorTaper (r : ℝ) : ℝ := (23 - 200 * r) / 3
@[simp] theorem rotorTaper_apply (r : ℝ) : rotorTaper r = (23 - 200 * r) / 3 := by rfl

/-- Test 6.7 Rotor initial primitive state (`cas-sc-main.tex:1049-1062`). -/
noncomputable def rotorPrim2D (x y : ℝ) : Fin 10 → ℝ :=
  let r := rotorRadius x y; let f := rotorTaper r
  cglVec (if r < 0.1 then 10 else if r < 0.115 then 1 + 9 * f else 1)
    (if r < 0.1 then -(10 * y - 5) else if r < 0.115 then -(10 * y - 5) * f else 0)
    (if r < 0.1 then 10 * x - 5 else if r < 0.115 then (10 * x - 5) * f else 0)
    0 0.5 0.5 (2.5 / Real.sqrt (4 * Real.pi)) 0 0 0
@[simp] theorem rotorPrim2D_apply (x y : ℝ) : rotorPrim2D x y =
    let r := rotorRadius x y; let f := rotorTaper r
    cglVec (if r < 0.1 then 10 else if r < 0.115 then 1 + 9 * f else 1)
      (if r < 0.1 then -(10 * y - 5) else if r < 0.115 then -(10 * y - 5) * f else 0)
      (if r < 0.1 then 10 * x - 5 else if r < 0.115 then (10 * x - 5) * f else 0)
      0 0.5 0.5 (2.5 / Real.sqrt (4 * Real.pi)) 0 0 0 := by rfl

/-- Test 6.7 Rotor conservative state. -/
noncomputable def rotorCons2D (x y : ℝ) : Fin 10 → ℝ := primToCons (rotorPrim2D x y)
@[simp] theorem rotorCons2D_apply (x y : ℝ) :
    rotorCons2D x y = primToCons (rotorPrim2D x y) := by rfl

theorem rotorCons2D_isAdmissible (x y : ℝ) : IsAdmissibleDomain (rotorCons2D x y) := by
  refine isAdmissibleDomain_primToCons_of_iso ?_ (by norm_num) (by norm_num)
  simp only [rotorPrim2D_apply, rotorTaper_apply, cglVec_zero]; split_ifs with h1 h2
  · norm_num
  · rw [show (0.115 : ℝ) = 23 / 200 by norm_num] at h2
    have hr : 0 < 23 - 200 * rotorRadius x y := by linarith
    positivity
  · norm_num
theorem rotorCons2D_isPositive (x y : ℝ) : IsPositiveState (rotorCons2D x y) :=
  (rotorCons2D_isAdmissible x y).isPositiveState
theorem rotorCons2D_divB_zero (x y : ℝ) :
    deriv (fun ξ ↦ rotorCons2D ξ y 6) x + deriv (fun η ↦ rotorCons2D x η 7) y = 0 :=
  divB_zero_of_const (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Test 6.8 field-loop vector potential `A_z(x, y) = \max(0.3 - r, 0)` (`L1075-1078`). -/
noncomputable def fieldLoopAz (x y : ℝ) : ℝ := max (0.3 - Real.sqrt (x ^ 2 + y ^ 2)) 0
@[simp] theorem fieldLoopAz_apply (x y : ℝ) :
    fieldLoopAz x y = max (0.3 - Real.sqrt (x ^ 2 + y ^ 2)) 0 := by rfl

/-- Test 6.8 field-loop primitive state (`cas-sc-main.tex:1072-1078`). -/
noncomputable def fieldLoopPrim2D (x y : ℝ) : Fin 10 → ℝ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  cglVec 2000000 1 2 0 2000000 2000000
    (if 0 < r ∧ r ≤ 0.3 then -y / r else 0) (if 0 < r ∧ r ≤ 0.3 then x / r else 0) 0 0
@[simp] theorem fieldLoopPrim2D_apply (x y : ℝ) :
    fieldLoopPrim2D x y =
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      cglVec 2000000 1 2 0 2000000 2000000
        (if 0 < r ∧ r ≤ 0.3 then -y / r else 0) (if 0 < r ∧ r ≤ 0.3 then x / r else 0) 0 0 := by
  rfl

/-- Test 6.8 field-loop conservative state. -/
noncomputable def fieldLoopCons2D (x y : ℝ) : Fin 10 → ℝ := primToCons (fieldLoopPrim2D x y)
@[simp] theorem fieldLoopCons2D_apply (x y : ℝ) :
    fieldLoopCons2D x y = primToCons (fieldLoopPrim2D x y) := by rfl

theorem fieldLoopCons2D_isAdmissible (x y : ℝ) : IsAdmissibleDomain (fieldLoopCons2D x y) :=
  isAdmissibleDomain_primToCons_of_iso (by norm_num) (by norm_num) (by norm_num)
theorem fieldLoopCons2D_isPositive (x y : ℝ) : IsPositiveState (fieldLoopCons2D x y) :=
  (fieldLoopCons2D_isAdmissible x y).isPositiveState
theorem fieldLoopCons2D_pMin_lt_pPar_le_pMax (x y : ℝ) :
    pMin (fieldLoopCons2D x y) < fieldLoopCons2D x y 4 ∧
      fieldLoopCons2D x y 4 ≤ pMax (fieldLoopCons2D x y) :=
  pMin_lt_pPar_le_pMax_of_iso (by rw [fieldLoopCons2D_apply, pPerp_primToCons (by norm_num)]; simp)
    (by rw [fieldLoopCons2D_apply, pPerp_primToCons (by norm_num)]; simp)

/-- Away from `r = 0` and `r = 0.3`, `(B_x, B_y) = (\partial_y A_z, -\partial_x A_z)`. -/
theorem fieldLoopAz_curl {x y : ℝ}
    (hr0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0) (hr3 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0.3) :
    deriv (fun η ↦ fieldLoopAz x η) y = fieldLoopCons2D x y 6 ∧
      -deriv (fun ξ ↦ fieldLoopAz ξ y) x = fieldLoopCons2D x y 7 := by
  have hcx : ContinuousAt (fun ξ ↦ Real.sqrt (ξ ^ 2 + y ^ 2)) x := by fun_prop
  have hcy : ContinuousAt (fun η ↦ Real.sqrt (x ^ 2 + η ^ 2)) y := by fun_prop
  rcases lt_or_gt_of_ne hr3 with hlt | hgt
  · have hxy := sum_sq_pos_of_sqrt_ne_zero hr0
    have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
    have hax : (fun ξ ↦ fieldLoopAz ξ y) =ᶠ[𝓝 x] fun ξ ↦ 0.3 - Real.sqrt (ξ ^ 2 + y ^ 2) := by
      filter_upwards [hcx.eventually (gt_mem_nhds hlt)] with ξ hξ
      simp [max_eq_left (sub_nonneg.mpr hξ.le)]
    have hay : (fun η ↦ fieldLoopAz x η) =ᶠ[𝓝 y] fun η ↦ 0.3 - Real.sqrt (x ^ 2 + η ^ 2) := by
      filter_upwards [hcy.eventually (gt_mem_nhds hlt)] with η hη
      simp [max_eq_left (sub_nonneg.mpr hη.le)]
    have hdx : HasDerivAt (fun ξ ↦ fieldLoopAz ξ y) (-(x / Real.sqrt (x ^ 2 + y ^ 2))) x := by
      convert ((hasDerivAt_const x 0.3).sub (hasDerivAt_sqrt_sum_sq_x hxy)).congr_of_eventuallyEq
        hax using 1
      ring
    have hxy' : 0 < y ^ 2 + x ^ 2 := by linarith
    have hdy0 := (hasDerivAt_const y 0.3).sub (hasDerivAt_sqrt_sum_sq_x hxy')
    have hdy : HasDerivAt (fun η ↦ fieldLoopAz x η) (-(y / Real.sqrt (x ^ 2 + y ^ 2))) y := by
      convert hdy0.congr_of_eventuallyEq ?_ using 1
      · simp [add_comm]
      · filter_upwards [hay] with η hη; rw [hη]; simp [add_comm]
    rw [hdy.deriv, hdx.deriv]; simp [hrpos, hlt.le, neg_div]
  · have hax : (fun ξ ↦ fieldLoopAz ξ y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hcx.eventually (lt_mem_nhds hgt)] with ξ hξ; simp [sub_nonpos.mpr hξ.le]
    have hay : (fun η ↦ fieldLoopAz x η) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hcy.eventually (lt_mem_nhds hgt)] with η hη; simp [sub_nonpos.mpr hη.le]
    rw [(hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hay |>.deriv,
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hax |>.deriv]
    simp [not_le.mpr hgt]

theorem fieldLoopCons2D_divB_zero {x y : ℝ}
    (hr0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0) (hr3 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0.3) :
    deriv (fun ξ ↦ fieldLoopCons2D ξ y 6) x + deriv (fun η ↦ fieldLoopCons2D x η 7) y = 0 := by
  have hcx : ContinuousAt (fun ξ ↦ Real.sqrt (ξ ^ 2 + y ^ 2)) x := by fun_prop
  have hcy : ContinuousAt (fun η ↦ Real.sqrt (x ^ 2 + η ^ 2)) y := by fun_prop
  rcases lt_or_gt_of_ne hr3 with hlt | hgt
  · have hxy := sum_sq_pos_of_sqrt_ne_zero hr0
    have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
    have hfx : (fun ξ ↦ fieldLoopCons2D ξ y 6) =ᶠ[𝓝 x]
        fun ξ ↦ -y * (1 / Real.sqrt (ξ ^ 2 + y ^ 2)) := by
      filter_upwards [(hcx.eventually (lt_mem_nhds hrpos)).and (hcx.eventually (gt_mem_nhds hlt))]
        with ξ hξ; simp [hξ.1, hξ.2.le, div_eq_mul_inv]
    have hfy : (fun η ↦ fieldLoopCons2D x η 7) =ᶠ[𝓝 y]
        fun η ↦ x * (1 / Real.sqrt (x ^ 2 + η ^ 2)) := by
      filter_upwards [(hcy.eventually (lt_mem_nhds hrpos)).and (hcy.eventually (gt_mem_nhds hlt))]
        with η hη; simp [hη.1, hη.2.le, div_eq_mul_inv]
    have hdx := ((hasDerivAt_inv_sqrt_sum_sq_x hxy).const_mul (-y)).congr_of_eventuallyEq hfx
    have hxy' : 0 < y ^ 2 + x ^ 2 := by linarith
    have hdy : HasDerivAt (fun η ↦ fieldLoopCons2D x η 7)
        (x * -(y / Real.sqrt (x ^ 2 + y ^ 2) ^ 3)) y := by
      convert ((hasDerivAt_inv_sqrt_sum_sq_x hxy').const_mul x).congr_of_eventuallyEq ?_ using 1
      · ring_nf
      · filter_upwards [hfy] with η hη; rw [hη, add_comm (η ^ 2) (x ^ 2)]
    rw [hdx.deriv, hdy.deriv]; ring
  · have hfx : (fun ξ ↦ fieldLoopCons2D ξ y 6) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hcx.eventually (lt_mem_nhds hgt)] with ξ hξ; simp [not_le.mpr hξ]
    have hfy : (fun η ↦ fieldLoopCons2D x η 7) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hcy.eventually (lt_mem_nhds hgt)] with η hη; simp [not_le.mpr hη]
    rw [(hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfx |>.deriv,
      (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hfy |>.deriv, add_zero]

/-- Test 6.9 CGL Riemann problem initial primitive state (`cas-sc-main.tex:1132-1137`). -/
noncomputable def cglRiemannPrim2D (x y : ℝ) : Fin 10 → ℝ :=
  let s := 1 / Real.sqrt 2; let q := x < 0 ∧ y < 0
  cglVec (if q then 10 else 1) 0 0 0 (if q then 15 else 0.5) (if q then 15 else 0.5) s s 0 0
@[simp] theorem cglRiemannPrim2D_apply (x y : ℝ) :
    cglRiemannPrim2D x y = let s := 1 / Real.sqrt 2; let q := x < 0 ∧ y < 0
      cglVec (if q then 10 else 1) 0 0 0 (if q then 15 else 0.5) (if q then 15 else 0.5)
        s s 0 0 := by rfl

/-- Test 6.9 CGL Riemann problem conservative state. -/
noncomputable def cglRiemannCons2D (x y : ℝ) : Fin 10 → ℝ := primToCons (cglRiemannPrim2D x y)
@[simp] theorem cglRiemannCons2D_apply (x y : ℝ) :
    cglRiemannCons2D x y = primToCons (cglRiemannPrim2D x y) := by rfl

theorem cglRiemannCons2D_isAdmissible (x y : ℝ) : IsAdmissibleDomain (cglRiemannCons2D x y) := by
  rw [cglRiemannCons2D_apply]; refine isAdmissibleDomain_primToCons_of_iso ?_ ?_ (by simp) <;>
    · simp only [cglRiemannPrim2D_apply, cglVec_zero, cglVec_five]; split_ifs <;> norm_num
theorem cglRiemannCons2D_isPositive (x y : ℝ) : IsPositiveState (cglRiemannCons2D x y) :=
  (cglRiemannCons2D_isAdmissible x y).isPositiveState
theorem cglRiemannCons2D_divB_zero (x y : ℝ) :
    deriv (fun ξ ↦ cglRiemannCons2D ξ y 6) x + deriv (fun η ↦ cglRiemannCons2D x η 7) y = 0 :=
  divB_zero_of_const (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Test 6.10 four-state 2D Riemann problem primitive state (`cas-sc-main.tex:1195-1202`). -/
noncomputable def fourStateRiemannPrim2D (x y : ℝ) : Fin 10 → ℝ :=
  let s := 1 / Real.sqrt (4 * Real.pi)
  cglVec (if 0 < x then (if 0 < y then 1 else 3) else (if 0 < y then 2 else 1))
    (if 0 < y then 0.75 else -0.75) (if 0 < x then -0.5 else 0.5) 0 1 1 (2 * s) 0 s 0
@[simp] theorem fourStateRiemannPrim2D_apply (x y : ℝ) :
    fourStateRiemannPrim2D x y = let s := 1 / Real.sqrt (4 * Real.pi)
      cglVec (if 0 < x then (if 0 < y then 1 else 3) else (if 0 < y then 2 else 1))
        (if 0 < y then 0.75 else -0.75) (if 0 < x then -0.5 else 0.5) 0 1 1 (2 * s) 0 s 0 := by
  rfl

/-- Test 6.10 four-state 2D Riemann problem conservative state. -/
noncomputable def fourStateRiemannCons2D (x y : ℝ) : Fin 10 → ℝ :=
  primToCons (fourStateRiemannPrim2D x y)
@[simp] theorem fourStateRiemannCons2D_apply (x y : ℝ) :
    fourStateRiemannCons2D x y = primToCons (fourStateRiemannPrim2D x y) := by rfl

theorem fourStateRiemannCons2D_isAdmissible (x y : ℝ) :
    IsAdmissibleDomain (fourStateRiemannCons2D x y) := by
  rw [fourStateRiemannCons2D_apply]
  refine isAdmissibleDomain_primToCons_of_iso ?_ (by norm_num) (by norm_num)
  simp only [fourStateRiemannPrim2D_apply, cglVec_zero]; split_ifs <;> norm_num
theorem fourStateRiemannCons2D_isPositive (x y : ℝ) :
    IsPositiveState (fourStateRiemannCons2D x y) :=
  (fourStateRiemannCons2D_isAdmissible x y).isPositiveState
theorem fourStateRiemannCons2D_divB_zero (x y : ℝ) :
    deriv (fun ξ ↦ fourStateRiemannCons2D ξ y 6) x +
      deriv (fun η ↦ fourStateRiemannCons2D x η 7) y = 0 :=
  divB_zero_of_const (fun _ ↦ by simp) (fun _ ↦ by simp)

end TwoDimMhdBenchmarks

end Papers.arxiv_2602_20757
