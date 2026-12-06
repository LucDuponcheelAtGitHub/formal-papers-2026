module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Xu, Jie Ren, Xingye Yue, "A
   Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation",
   arXiv:2601.10977 (v1), https://arxiv.org/abs/2601.10977. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2601_10977.DirichletNonUniform
public import Papers.arxiv_2601_10977.SpaceTimeCalculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis of the Non-Uniform Stopping-Time Dirichlet Scheme

This module proves the local consistency and global $L^\infty$ convergence estimates for the
non-uniform stopping-time Dirichlet scheme (`Papers.arxiv_2601_10977.DirichletNonUniform`):

1. **Local quadrature error (`nonUniformPointwiseQuadrature_sub_le`)**: $O(\Delta t^{3/2})$
   pointwise quadrature error for $C^3$ solutions of the backward parabolic PDE using space-time
   Taylor expansions and exact moment-matching identities.
2. **General-mesh and matched-grid recurrences (`nonUniformStep_error_general_le`,
   `nonUniformStep_error_le`)**: single-step $L^\infty$ error bounds separating local quadrature
   error, spatial bilinear interpolation error, and propagated error.
3. **Global convergence (`nonUniformScheme_error_le`, `theorem1_nonUniform_convergence`)**:
   explicit $O(\Delta t^{1/2})$ global error estimate under $\Delta t = h_1 = h_2$ and
   mesh-independent $C \sqrt{\Delta t}$ convergence on fixed rectangular space-time domains.

## Main declarations

- `Papers.arxiv_2601_10977.nonUniformPointwiseQuadrature`,
  `Papers.arxiv_2601_10977.nonUniformQuadConst`,
  `Papers.arxiv_2601_10977.nonUniformPointwiseQuadrature_sub_le`.
- `Papers.arxiv_2601_10977.nonUniformStepConst`,
  `Papers.arxiv_2601_10977.nonUniformStep_error_general_le`,
  `Papers.arxiv_2601_10977.nonUniformStep_error_le`,
  `Papers.arxiv_2601_10977.nonUniformScheme_error_le`,
  `Papers.arxiv_2601_10977.theorem1_nonUniform_convergence`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1,
  local consistency and global $L^\infty$ convergence analysis of the adaptive Dirichlet scheme).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

/-! ### 4. Local Quadrature Operator and Error Estimate -/

/-- Pointwise weighted quadrature approximation `f̂_{h}` at `(x, y, t)` evaluated directly on
a space-time function `f`. -/
noncomputable def nonUniformPointwiseQuadrature (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  let τHat : Fin 4 → ℝ := fun k ↦ dirichletStopInc g L x y t k
  let ω : Fin 4 → ℝ := fun k ↦ nonUniformWeight τHat k
  let rNode := L.r x y t
  ∑ k : Fin 4,
    (ω k / (1 + rNode * τHat k)) *
      f (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (τHat k) x k)
        (branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (τHat k) y k)
        (t + τHat k)

/-- Definitional expansion of `nonUniformPointwiseQuadrature`. -/
theorem nonUniformPointwiseQuadrature_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nonUniformPointwiseQuadrature g L f x y t =
      ∑ k : Fin 4,
        (nonUniformWeight (fun j ↦ dirichletStopInc g L x y t j) k /
          (1 + L.r x y t * dirichletStopInc g L x y t k)) *
          f (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k)
            (branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k)
            (t + dirichletStopInc g L x y t k) :=
  rfl

/-- Explicit local quadrature error constant depending only on derivative bounds
`M₀, M₁, M₂, M₃`, operator coefficient bounds `S₁, S₂, B₁, B₂, R`, and time horizon `T`. -/
noncomputable def nonUniformQuadConst (M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T : ℝ) : ℝ :=
  let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
  let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
  let Cmax := max (max Cx Cy) (Real.sqrt T)
  let Cdiff := M₂ *
    ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt T / 2) +
     (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt T) +
     (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt T / 2))
  let Ctaylor := M₂ * (Real.sqrt T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3
  let Cdisc := R * (M₁ * Cmax + R * M₀ * Real.sqrt T)
  Cdiff + Ctaylor + Cdisc

/-- Definitional expansion of `nonUniformQuadConst`. -/
theorem nonUniformQuadConst_def (M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T : ℝ) :
    nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T =
      let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
      let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
      let Cmax := max (max Cx Cy) (Real.sqrt T)
      let Cdiff := M₂ *
        ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt T / 2) +
         (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt T) +
         (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt T / 2))
      let Ctaylor := M₂ * (Real.sqrt T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3
      let Cdisc := R * (M₁ * Cmax + R * M₀ * Real.sqrt T)
      Cdiff + Ctaylor + Cdisc :=
  rfl

/-- Nonnegativity of `nonUniformQuadConst` when all bound parameters are nonnegative. -/
theorem nonUniformQuadConst_nonneg {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hR : 0 ≤ R) :
    0 ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T := by
  simp only [nonUniformQuadConst]
  positivity

private lemma base_point_mem_spaceTimeBox (g : SpaceTimeGrid) :
    (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox :=
  ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩

private lemma quadConst_nonneg_of_grid (g : SpaceTimeGrid) {L : ParabolicOperator}
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃) :
    0 ≤ M₂ ∧ 0 ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T := by
  have hp := base_point_mem_spaceTimeBox g
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp)
  refine ⟨hM₂, nonUniformQuadConst_nonneg ((abs_nonneg _).trans (hb₀ _ hp))
    ((norm_nonneg _).trans (hb₁ _ hp)) hM₂ ((norm_nonneg _).trans (hb₃ _ hp))
    ((hL_adm _ hp).1.trans (hL_bnd _ hp).1) ((hL_adm _ hp).2.1.trans (hL_bnd _ hp).2.1)
    ((abs_nonneg _).trans (hL_bnd _ hp).2.2.1) ((abs_nonneg _).trans (hL_bnd _ hp).2.2.2.1)
    ((hL_adm _ hp).2.2.2.trans (hL_bnd _ hp).2.2.2.2)⟩

/-- Local quadrature error estimate: at any interior spatial point `(x, y) ∈ g.rectOmega` and time
`t` with `0 ≤ t` and `t + g.dt ≤ g.T`, the weighted non-uniform stopping-time quadrature
satisfies `|f̂_{h} - f(x, y, t)| ≤ C_quad * Δt^{3/2}`. -/
theorem nonUniformPointwiseQuadrature_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {x y t : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T) :
    |nonUniformPointwiseQuadrature g L f x y t - f x y t| ≤
      nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) := by
  have hp0 : (x, y, t) ∈ g.spaceTimeBox :=
    ⟨Ioo_subset_Icc_self hxy.1, Ioo_subset_Icc_self hxy.2, ⟨ht0, by linarith [g.dt_pos]⟩⟩
  obtain ⟨hσ₁0, hσ₂0, hρ, hr0⟩ := hL_adm _ hp0
  obtain ⟨hσ₁S, hσ₂S, hb₁B, hb₂B, hrR⟩ := hL_bnd _ hp0
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hb₀ _ hp0)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hb₁ _ hp0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp0)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hb₃ _ hp0)
  have hS₁ : 0 ≤ S₁ := hσ₁0.trans hσ₁S
  have hS₂ : 0 ≤ S₂ := hσ₂0.trans hσ₂S
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁B
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans hb₂B
  have hR : 0 ≤ R := hr0.trans hrR
  have hpde : parabolicDifferentialOp L f x y t = 0 :=
    hf_pde x y t hxy ⟨ht0, by linarith [g.dt_pos]⟩
  have hdt_pos : 0 < g.dt := g.dt_pos
  have hdt_sqrt : g.dt ≤ Real.sqrt g.T * Real.sqrt g.dt := by
    calc
      g.dt = Real.sqrt g.dt * Real.sqrt g.dt := (Real.mul_self_sqrt hdt_pos.le).symm
      _ ≤ Real.sqrt g.T * Real.sqrt g.dt :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt g.dt_le_T) (Real.sqrt_nonneg _)
  have hdt2_32 : g.dt ^ 2 ≤ Real.sqrt g.T * (g.dt * Real.sqrt g.dt) := by
    calc
      g.dt ^ 2 = g.dt * g.dt := by ring
      _ ≤ g.dt * (Real.sqrt g.T * Real.sqrt g.dt) := mul_le_mul_of_nonneg_left hdt_sqrt hdt_pos.le
      _ = Real.sqrt g.T * (g.dt * Real.sqrt g.dt) := by ring
  set τHat : Fin 4 → ℝ := fun k ↦ dirichletStopInc g L x y t k
  set ω : Fin 4 → ℝ := fun k ↦ nonUniformWeight τHat k
  have hτ_pos : ∀ k, 0 < τHat k := fun k ↦ dirichletStopInc_pos g L hxy t k
  have hτ_le : ∀ k, τHat k ≤ g.dt := fun k ↦ dirichletStopInc_le_dt g L x y t k
  have hω_nn : ∀ k, 0 ≤ ω k := fun k ↦ nonUniformWeight_nonneg τHat k
  have hω_sum : ∑ k : Fin 4, ω k = 1 := sum_nonUniformWeight hτ_pos
  set b₁ := L.b₁ x y t; set b₂ := L.b₂ x y t
  set σ₁ := L.σ₁ x y t; set σ₂ := L.σ₂ x y t
  set ρ := L.ρ x y t; set r := L.r x y t
  set dX : Fin 4 → ℝ := fun k ↦ branchDispX σ₁ ρ (τHat k) k
  set dY : Fin 4 → ℝ := fun k ↦ branchDispY σ₂ ρ (τHat k) k
  set dx : Fin 4 → ℝ := fun k ↦ b₁ * τHat k + dX k
  set dy : Fin 4 → ℝ := fun k ↦ b₂ * τHat k + dY k
  set Cx := B₁ * Real.sqrt g.T + Real.sqrt 2 * S₁
  set Cy := B₂ * Real.sqrt g.T + Real.sqrt 2 * S₂
  set Cmax := max (max Cx Cy) (Real.sqrt g.T)
  have hdX_bnd : ∀ k, |dX k| ≤ Real.sqrt 2 * S₁ * Real.sqrt g.dt := fun k ↦ by
    have h1 := abs_branchDispX_le σ₁ ρ (τHat k) k
    have h2 : |σ₁| ≤ S₁ := by rwa [abs_of_nonneg hσ₁0]
    have h3 : Real.sqrt (τHat k) ≤ Real.sqrt g.dt := Real.sqrt_le_sqrt (hτ_le k)
    exact h1.trans (by gcongr)
  have hdY_bnd : ∀ k, |dY k| ≤ Real.sqrt 2 * S₂ * Real.sqrt g.dt := fun k ↦ by
    have h1 := abs_branchDispY_le σ₂ ρ (τHat k) k
    have h2 : |σ₂| ≤ S₂ := by rwa [abs_of_nonneg hσ₂0]
    have h3 : Real.sqrt (τHat k) ≤ Real.sqrt g.dt := Real.sqrt_le_sqrt (hτ_le k)
    exact h1.trans (by gcongr)
  have hdx_bnd : ∀ k, |dx k| ≤ Cx * Real.sqrt g.dt := fun k ↦ by
    have h1 : |b₁ * τHat k| ≤ B₁ * Real.sqrt g.T * Real.sqrt g.dt := by
      rw [abs_mul, abs_of_nonneg (hτ_pos k).le]
      calc
        |b₁| * τHat k ≤ B₁ * g.dt := mul_le_mul hb₁B (hτ_le k) (hτ_pos k).le hB₁
        _ ≤ B₁ * (Real.sqrt g.T * Real.sqrt g.dt) := mul_le_mul_of_nonneg_left hdt_sqrt hB₁
        _ = B₁ * Real.sqrt g.T * Real.sqrt g.dt := by ring
    calc
      |dx k| ≤ |b₁ * τHat k| + |dX k| := abs_add_le _ _
      _ ≤ B₁ * Real.sqrt g.T * Real.sqrt g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt :=
        add_le_add h1 (hdX_bnd k)
      _ = Cx * Real.sqrt g.dt := by ring
  have hdy_bnd : ∀ k, |dy k| ≤ Cy * Real.sqrt g.dt := fun k ↦ by
    have h1 : |b₂ * τHat k| ≤ B₂ * Real.sqrt g.T * Real.sqrt g.dt := by
      rw [abs_mul, abs_of_nonneg (hτ_pos k).le]
      calc
        |b₂| * τHat k ≤ B₂ * g.dt := mul_le_mul hb₂B (hτ_le k) (hτ_pos k).le hB₂
        _ ≤ B₂ * (Real.sqrt g.T * Real.sqrt g.dt) := mul_le_mul_of_nonneg_left hdt_sqrt hB₂
        _ = B₂ * Real.sqrt g.T * Real.sqrt g.dt := by ring
    calc
      |dy k| ≤ |b₂ * τHat k| + |dY k| := abs_add_le _ _
      _ ≤ B₂ * Real.sqrt g.T * Real.sqrt g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt :=
        add_le_add h1 (hdY_bnd k)
      _ = Cy * Real.sqrt g.dt := by ring
  have hmax_bnd : ∀ k, max (max |dx k| |dy k|) |τHat k| ≤ Cmax * Real.sqrt g.dt := fun k ↦ by
    have hτ_abs : |τHat k| ≤ Real.sqrt g.T * Real.sqrt g.dt := by
      rw [abs_of_nonneg (hτ_pos k).le]; exact (hτ_le k).trans hdt_sqrt
    refine max_le (max_le ?_ ?_) ?_
    · exact (hdx_bnd k).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
    · exact (hdy_bnd k).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
    · exact hτ_abs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hseg_box : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      (x + s * dx k, y + s * dy k, t + s * τHat k) ∈ g.spaceTimeBox := fun k s hs ↦ by
    have hseg := branch_segment_mem_spaceTimeBox g L hxy ht0 ht1 k hs
    have hx_eq : x + s * (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (τHat k) x k - x) =
        x + s * dx k := by rw [branchX_def]; dsimp only [b₁, σ₁, ρ, dX, dx]; ring
    have hy_eq : y + s * (branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (τHat k) y k - y) =
        y + s * dy k := by rw [branchY_def]; dsimp only [b₂, σ₂, ρ, dY, dy]; ring
    dsimp only at hseg; rwa [hx_eq, hy_eq] at hseg
  have hf_k_mem : ∀ k, (x + dx k, y + dy k, t + τHat k) ∈ g.spaceTimeBox := fun k ↦ by
    simpa only [one_mul] using hseg_box k 1 ⟨zero_le_one, le_rfl⟩
  have hf_diff_bnd : ∀ k,
      |f (x + dx k) (y + dy k) (t + τHat k) - f x y t| ≤ M₁ * Cmax * Real.sqrt g.dt := fun k ↦ by
    have hf1 : ∀ p ∈ g.spaceTimeBox,
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p :=
      fun p hp ↦ (hf_smooth p hp).of_le (by norm_num)
    have hmvt := abs_sub_le_of_spaceTimeBox_grad g hf1 hb₁ hp0 (hf_k_mem k)
    have hnorm : ‖(x + dx k, y + dy k, t + τHat k) - (x, y, t)‖ =
        max (max |dx k| |dy k|) |τHat k| := by
      have hsub : (x + dx k, y + dy k, t + τHat k) - (x, y, t) = (dx k, dy k, τHat k) := by
        ext <;> simp
      rw [hsub]; simp only [Prod.norm_def, Real.norm_eq_abs, ← max_assoc]
    change |f (x + dx k) (y + dy k) (t + τHat k) - f x y t| ≤ _ at hmvt
    rw [hnorm] at hmvt
    calc
      |f (x + dx k) (y + dy k) (t + τHat k) - f x y t|
          ≤ M₁ * max (max |dx k| |dy k|) |τHat k| := hmvt
      _ ≤ M₁ * (Cmax * Real.sqrt g.dt) := mul_le_mul_of_nonneg_left (hmax_bnd k) hM₁
      _ = M₁ * Cmax * Real.sqrt g.dt := by ring
  have hsmooth_0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) :=
    (hf_smooth _ hp0).of_le (by norm_num)
  have hfxx : |partialXX f x y t| ≤ M₂ := abs_partialXX_le hsmooth_0 (hb₂ _ hp0)
  have hfxy : |partialXY f x y t| ≤ M₂ := abs_partialXY_le hsmooth_0 (hb₂ _ hp0)
  have hfyy : |partialYY f x y t| ≤ M₂ := abs_partialYY_le hsmooth_0 (hb₂ _ hp0)
  let fk : Fin 4 → ℝ := fun k ↦ f (x + dx k) (y + dy k) (t + τHat k)
  let mainTerm : Fin 4 → ℝ := fun k ↦
    τHat k * partialT f x y t + dx k * partialX f x y t + dy k * partialY f x y t +
      dX k ^ 2 / 2 * partialXX f x y t + dX k * dY k * partialXY f x y t +
      dY k ^ 2 / 2 * partialYY f x y t - r * τHat k * f x y t
  let extraTerm : Fin 4 → ℝ := fun k ↦
    (dx k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t +
      (dx k * dy k - dX k * dY k) * partialXY f x y t +
      (dy k ^ 2 - dY k ^ 2) / 2 * partialYY f x y t
  let remTaylor : Fin 4 → ℝ := fun k ↦
    fk k - (f x y t + τHat k * partialT f x y t + dx k * partialX f x y t +
      dy k * partialY f x y t + dx k ^ 2 / 2 * partialXX f x y t +
      dx k * dy k * partialXY f x y t + dy k ^ 2 / 2 * partialYY f x y t)
  let discTerm : Fin 4 → ℝ := fun k ↦
    -(r * τHat k / (1 + r * τHat k)) * ((fk k - f x y t) - r * τHat k * f x y t)
  have hsplit_k : ∀ k, fk k / (1 + r * τHat k) - f x y t =
      mainTerm k + extraTerm k + remTaylor k + discTerm k := by
    intro k
    have hden : 0 < 1 + r * τHat k := by linarith [mul_nonneg hr0 (hτ_pos k).le]
    have hmain_eq : mainTerm k + extraTerm k + remTaylor k =
        (fk k - f x y t) - r * τHat k * f x y t := by
      simp only [mainTerm, extraTerm, remTaylor]; ring
    rw [hmain_eq]; simp only [discTerm]; field_simp [hden.ne']; ring
  have hsum_main : ∑ k : Fin 4, ω k * mainTerm k = 0 := by
    have ht_sum : ∑ k : Fin 4, ω k * (τHat k * partialT f x y t) =
        nonUniformMeanTime τHat * partialT f x y t := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, nonUniformMeanTime_def]; rfl
    have hdx_sum : ∑ k : Fin 4, ω k * (dx k * partialX f x y t) =
        nonUniformMeanTime τHat * (b₁ * partialX f x y t) := by
      have h1 : ∑ k : Fin 4, ω k * dx k = nonUniformMeanTime τHat * b₁ := by
        simp_rw [dx, mul_add, Finset.sum_add_distrib]
        rw [sum_nonUniformWeight_branchDispX_sqrt σ₁ ρ hτ_pos, add_zero]
        simp_rw [show ∀ k, ω k * (b₁ * τHat k) = (ω k * τHat k) * b₁ by intro k; ring,
          ← Finset.sum_mul, nonUniformMeanTime_def]; rfl
      calc
        ∑ k : Fin 4, ω k * (dx k * partialX f x y t)
            = (∑ k : Fin 4, ω k * dx k) * partialX f x y t := by
              simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ = nonUniformMeanTime τHat * (b₁ * partialX f x y t) := by rw [h1]; ring
    have hdy_sum : ∑ k : Fin 4, ω k * (dy k * partialY f x y t) =
        nonUniformMeanTime τHat * (b₂ * partialY f x y t) := by
      have h1 : ∑ k : Fin 4, ω k * dy k = nonUniformMeanTime τHat * b₂ := by
        simp_rw [dy, mul_add, Finset.sum_add_distrib]
        rw [sum_nonUniformWeight_branchDispY_sqrt σ₂ ρ hτ_pos, add_zero]
        simp_rw [show ∀ k, ω k * (b₂ * τHat k) = (ω k * τHat k) * b₂ by intro k; ring,
          ← Finset.sum_mul, nonUniformMeanTime_def]; rfl
      calc
        ∑ k : Fin 4, ω k * (dy k * partialY f x y t)
            = (∑ k : Fin 4, ω k * dy k) * partialY f x y t := by
              simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ = nonUniformMeanTime τHat * (b₂ * partialY f x y t) := by rw [h1]; ring
    have hxx_sum : ∑ k : Fin 4, ω k * (dX k ^ 2 / 2 * partialXX f x y t) =
        nonUniformMeanTime τHat * (σ₁ ^ 2 / 2 * partialXX f x y t) := by
      calc
        ∑ k : Fin 4, ω k * (dX k ^ 2 / 2 * partialXX f x y t)
            = (∑ k : Fin 4, ω k * dX k ^ 2) * (partialXX f x y t / 2) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (nonUniformMeanTime τHat * σ₁ ^ 2) * (partialXX f x y t / 2) := by
              rw [sum_nonUniformWeight_branchDispX_sq σ₁ ρ hτ_pos]
        _ = nonUniformMeanTime τHat * (σ₁ ^ 2 / 2 * partialXX f x y t) := by ring
    have hxy_sum : ∑ k : Fin 4, ω k * (dX k * dY k * partialXY f x y t) =
        nonUniformMeanTime τHat * (ρ * σ₁ * σ₂ * partialXY f x y t) := by
      calc
        ∑ k : Fin 4, ω k * (dX k * dY k * partialXY f x y t)
            = (∑ k : Fin 4, ω k * (dX k * dY k)) * partialXY f x y t := by
              simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ = (nonUniformMeanTime τHat * (ρ * σ₁ * σ₂)) * partialXY f x y t := by
              rw [sum_nonUniformWeight_branchDispX_mul_branchDispY σ₁ σ₂ hρ hτ_pos]
        _ = nonUniformMeanTime τHat * (ρ * σ₁ * σ₂ * partialXY f x y t) := by ring
    have hyy_sum : ∑ k : Fin 4, ω k * (dY k ^ 2 / 2 * partialYY f x y t) =
        nonUniformMeanTime τHat * (σ₂ ^ 2 / 2 * partialYY f x y t) := by
      calc
        ∑ k : Fin 4, ω k * (dY k ^ 2 / 2 * partialYY f x y t)
            = (∑ k : Fin 4, ω k * dY k ^ 2) * (partialYY f x y t / 2) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (nonUniformMeanTime τHat * σ₂ ^ 2) * (partialYY f x y t / 2) := by
              rw [sum_nonUniformWeight_branchDispY_sq σ₂ ρ hτ_pos]
        _ = nonUniformMeanTime τHat * (σ₂ ^ 2 / 2 * partialYY f x y t) := by ring
    have hr_sum : ∑ k : Fin 4, ω k * (r * τHat k * f x y t) =
        nonUniformMeanTime τHat * (r * f x y t) := by
      calc
        ∑ k : Fin 4, ω k * (r * τHat k * f x y t)
            = (∑ k : Fin 4, ω k * τHat k) * (r * f x y t) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = nonUniformMeanTime τHat * (r * f x y t) := by rw [nonUniformMeanTime_def]
    calc
      ∑ k : Fin 4, ω k * mainTerm k
          = ∑ k : Fin 4, ω k * (τHat k * partialT f x y t) +
            ∑ k : Fin 4, ω k * (dx k * partialX f x y t) +
            ∑ k : Fin 4, ω k * (dy k * partialY f x y t) +
            ∑ k : Fin 4, ω k * (dX k ^ 2 / 2 * partialXX f x y t) +
            ∑ k : Fin 4, ω k * (dX k * dY k * partialXY f x y t) +
            ∑ k : Fin 4, ω k * (dY k ^ 2 / 2 * partialYY f x y t) -
            ∑ k : Fin 4, ω k * (r * τHat k * f x y t) := by
              simp only [mainTerm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = nonUniformMeanTime τHat * parabolicDifferentialOp L f x y t := by
            rw [ht_sum, hdx_sum, hdy_sum, hxx_sum, hxy_sum, hyy_sum, hr_sum,
              parabolicDifferentialOp_def]
            change _ = nonUniformMeanTime τHat *
              (partialT f x y t + σ₁ ^ 2 / 2 * partialXX f x y t +
               ρ * σ₁ * σ₂ * partialXY f x y t + σ₂ ^ 2 / 2 * partialYY f x y t +
               b₁ * partialX f x y t + b₂ * partialY f x y t - r * f x y t)
            ring
      _ = 0 := by rw [hpde, mul_zero]
  have hextra_bnd : ∀ k, |extraTerm k| ≤
      M₂ * ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) +
            (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) +
            (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2)) * (g.dt * Real.sqrt g.dt) := by
    intro k
    have hτk0 : 0 ≤ τHat k := (hτ_pos k).le
    have hτdt : τHat k ≤ g.dt := hτ_le k
    have hτ2 : τHat k ^ 2 ≤ Real.sqrt g.T * (g.dt * Real.sqrt g.dt) :=
      (show τHat k ^ 2 ≤ g.dt ^ 2 by nlinarith).trans hdt2_32
    have hτdX : τHat k * |dX k| ≤ Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt) := by
      calc
        τHat k * |dX k| ≤ g.dt * (Real.sqrt 2 * S₁ * Real.sqrt g.dt) :=
          mul_le_mul hτdt (hdX_bnd k) (abs_nonneg _) hdt_pos.le
        _ = Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt) := by ring
    have hτdY : τHat k * |dY k| ≤ Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt) := by
      calc
        τHat k * |dY k| ≤ g.dt * (Real.sqrt 2 * S₂ * Real.sqrt g.dt) :=
          mul_le_mul hτdt (hdY_bnd k) (abs_nonneg _) hdt_pos.le
        _ = Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt) := by ring
    have h1 : |(dx k ^ 2 - dX k ^ 2) / 2| ≤
        (B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) := by
      rw [show (dx k ^ 2 - dX k ^ 2) / 2 = b₁ * τHat k * dX k + b₁ ^ 2 * τHat k ^ 2 / 2 by
        simp only [dx]; ring]
      calc
        |b₁ * τHat k * dX k + b₁ ^ 2 * τHat k ^ 2 / 2|
            ≤ |b₁ * τHat k * dX k| + |b₁ ^ 2 * τHat k ^ 2 / 2| := abs_add_le _ _
        _ = |b₁| * (τHat k * |dX k|) + |b₁| ^ 2 * (τHat k ^ 2) / 2 := by
              simp only [abs_div, abs_two, abs_mul, abs_pow, abs_of_nonneg hτk0, sq_abs]; ring
        _ ≤ B₁ * (Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt)) +
              B₁ ^ 2 * (Real.sqrt g.T * (g.dt * Real.sqrt g.dt)) / 2 := by gcongr
        _ = (B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) := by
              ring
    have h2 : |dx k * dy k - dX k * dY k| ≤
        (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) *
          (g.dt * Real.sqrt g.dt) := by
      rw [show dx k * dy k - dX k * dY k =
          b₁ * τHat k * dY k + b₂ * τHat k * dX k + b₁ * b₂ * τHat k ^ 2 by
        simp only [dx, dy]; ring]
      calc
        |b₁ * τHat k * dY k + b₂ * τHat k * dX k + b₁ * b₂ * τHat k ^ 2|
            ≤ |b₁ * τHat k * dY k| + |b₂ * τHat k * dX k| + |b₁ * b₂ * τHat k ^ 2| := by
              linarith [abs_add_le (b₁ * τHat k * dY k + b₂ * τHat k * dX k)
                (b₁ * b₂ * τHat k ^ 2),
                abs_add_le (b₁ * τHat k * dY k) (b₂ * τHat k * dX k)]
        _ = |b₁| * (τHat k * |dY k|) + |b₂| * (τHat k * |dX k|) + |b₁| * |b₂| * (τHat k ^ 2) := by
              simp only [abs_mul, abs_pow, abs_of_nonneg hτk0]; ring
        _ ≤ B₁ * (Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt)) +
              B₂ * (Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt)) +
              B₁ * B₂ * (Real.sqrt g.T * (g.dt * Real.sqrt g.dt)) := by gcongr
        _ = (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) *
              (g.dt * Real.sqrt g.dt) := by ring
    have h3 : |(dy k ^ 2 - dY k ^ 2) / 2| ≤
        (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) := by
      rw [show (dy k ^ 2 - dY k ^ 2) / 2 = b₂ * τHat k * dY k + b₂ ^ 2 * τHat k ^ 2 / 2 by
        simp only [dy]; ring]
      calc
        |b₂ * τHat k * dY k + b₂ ^ 2 * τHat k ^ 2 / 2|
            ≤ |b₂ * τHat k * dY k| + |b₂ ^ 2 * τHat k ^ 2 / 2| := abs_add_le _ _
        _ = |b₂| * (τHat k * |dY k|) + |b₂| ^ 2 * (τHat k ^ 2) / 2 := by
              simp only [abs_div, abs_two, abs_mul, abs_pow, abs_of_nonneg hτk0, sq_abs]; ring
        _ ≤ B₂ * (Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt)) +
              B₂ ^ 2 * (Real.sqrt g.T * (g.dt * Real.sqrt g.dt)) / 2 := by gcongr
        _ = (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) := by
              ring
    calc
      |extraTerm k|
          ≤ |(dx k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t| +
            |(dx k * dy k - dX k * dY k) * partialXY f x y t| +
            |(dy k ^ 2 - dY k ^ 2) / 2 * partialYY f x y t| := by
              simp only [extraTerm]
              linarith [abs_add_le ((dx k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t +
                  (dx k * dy k - dX k * dY k) * partialXY f x y t)
                  ((dy k ^ 2 - dY k ^ 2) / 2 * partialYY f x y t),
                abs_add_le ((dx k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t)
                  ((dx k * dy k - dX k * dY k) * partialXY f x y t)]
      _ = |(dx k ^ 2 - dX k ^ 2) / 2| * |partialXX f x y t| +
            |dx k * dy k - dX k * dY k| * |partialXY f x y t| +
            |(dy k ^ 2 - dY k ^ 2) / 2| * |partialYY f x y t| := by simp only [abs_mul]
      _ ≤ (B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) * M₂ +
            (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) *
              (g.dt * Real.sqrt g.dt) * M₂ +
            (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2) *
              (g.dt * Real.sqrt g.dt) * M₂ := by gcongr
      _ = M₂ * ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) +
            (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) +
            (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2)) * (g.dt * Real.sqrt g.dt) := by
              ring
  have hrem_bnd : ∀ k, |remTaylor k| ≤
      (M₂ * (Real.sqrt g.T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3) * (g.dt * Real.sqrt g.dt) := by
    intro k
    have hT := spacetime_taylor_order2_bound (f := f) (x := x) (y := y) (t := t)
      (dx := dx k) (dy := dy k) (dt := τHat k) (M₂ := M₂) (M₃ := M₃)
      (fun s hs ↦ hf_smooth _ (hseg_box k s hs)) (hb₂ _ hp0)
      (fun s hs ↦ hb₃ _ (hseg_box k s hs))
    have hτ_abs : |τHat k| = τHat k := abs_of_nonneg (hτ_pos k).le
    have h1 : τHat k ^ 2 / 2 ≤ Real.sqrt g.T / 2 * (g.dt * Real.sqrt g.dt) := by
      have hsq : τHat k ^ 2 ≤ g.dt ^ 2 := by nlinarith [(hτ_pos k).le, hτ_le k]
      linarith [hsq.trans hdt2_32]
    have h2 : |dx k| * |τHat k| ≤ Cx * (g.dt * Real.sqrt g.dt) := by
      rw [hτ_abs]
      calc
        |dx k| * τHat k ≤ (Cx * Real.sqrt g.dt) * g.dt :=
          mul_le_mul (hdx_bnd k) (hτ_le k) (hτ_pos k).le (by positivity)
        _ = Cx * (g.dt * Real.sqrt g.dt) := by ring
    have h3 : |dy k| * |τHat k| ≤ Cy * (g.dt * Real.sqrt g.dt) := by
      rw [hτ_abs]
      calc
        |dy k| * τHat k ≤ (Cy * Real.sqrt g.dt) * g.dt :=
          mul_le_mul (hdy_bnd k) (hτ_le k) (hτ_pos k).le (by positivity)
        _ = Cy * (g.dt * Real.sqrt g.dt) := by ring
    have h4 : (max (max |dx k| |dy k|) |τHat k|) ^ 3 ≤ Cmax ^ 3 * (g.dt * Real.sqrt g.dt) := by
      have hcub : (max (max |dx k| |dy k|) |τHat k|) ^ 3 ≤ (Cmax * Real.sqrt g.dt) ^ 3 :=
        pow_le_pow_left₀ (le_max_of_le_right (abs_nonneg _)) (hmax_bnd k) 3
      have hsq3 : (Real.sqrt g.dt) ^ 3 = g.dt * Real.sqrt g.dt := by
        rw [pow_succ, pow_two, Real.mul_self_sqrt hdt_pos.le]
      calc
        (max (max |dx k| |dy k|) |τHat k|) ^ 3 ≤ Cmax ^ 3 * (Real.sqrt g.dt) ^ 3 := by
          simpa [mul_pow] using hcub
        _ = Cmax ^ 3 * (g.dt * Real.sqrt g.dt) := by rw [hsq3]
    refine hT.trans ?_
    calc
      M₂ * (τHat k ^ 2 / 2 + |dx k| * |τHat k| + |dy k| * |τHat k|) +
          M₃ / 6 * (max (max |dx k| |dy k|) |τHat k|) ^ 3
          ≤ M₂ * (Real.sqrt g.T / 2 * (g.dt * Real.sqrt g.dt) +
              Cx * (g.dt * Real.sqrt g.dt) + Cy * (g.dt * Real.sqrt g.dt)) +
            M₃ / 6 * (Cmax ^ 3 * (g.dt * Real.sqrt g.dt)) := by gcongr
      _ = (M₂ * (Real.sqrt g.T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3) * (g.dt * Real.sqrt g.dt) := by
            ring
  have hdisc_bnd : ∀ k, |discTerm k| ≤
      R * (M₁ * Cmax + R * M₀ * Real.sqrt g.T) * (g.dt * Real.sqrt g.dt) := fun k ↦ by
    have hden : 1 ≤ 1 + r * τHat k := by linarith [mul_nonneg hr0 (hτ_pos k).le]
    have hfrac : |r * τHat k / (1 + r * τHat k)| ≤ R * g.dt := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hr0 (hτ_pos k).le) (by linarith))]
      exact (div_le_self (mul_nonneg hr0 (hτ_pos k).le) hden).trans
        (mul_le_mul hrR (hτ_le k) (hτ_pos k).le hR)
    have hlin : |(fk k - f x y t) - r * τHat k * f x y t| ≤
        (M₁ * Cmax + R * M₀ * Real.sqrt g.T) * Real.sqrt g.dt := by
      have hrt : |r * τHat k * f x y t| ≤ R * M₀ * Real.sqrt g.T * Real.sqrt g.dt := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (hτ_pos k).le]
        calc
          r * τHat k * |f x y t| ≤ R * g.dt * M₀ :=
            mul_le_mul (mul_le_mul hrR (hτ_le k) (hτ_pos k).le hR) (hb₀ _ hp0)
              (abs_nonneg _) (mul_nonneg hR hdt_pos.le)
          _ ≤ R * (Real.sqrt g.T * Real.sqrt g.dt) * M₀ := by gcongr
          _ = R * M₀ * Real.sqrt g.T * Real.sqrt g.dt := by ring
      calc
        |(fk k - f x y t) - r * τHat k * f x y t|
            ≤ |fk k - f x y t| + |r * τHat k * f x y t| := abs_sub _ _
        _ ≤ M₁ * Cmax * Real.sqrt g.dt + R * M₀ * Real.sqrt g.T * Real.sqrt g.dt :=
          add_le_add (hf_diff_bnd k) hrt
        _ = (M₁ * Cmax + R * M₀ * Real.sqrt g.T) * Real.sqrt g.dt := by ring
    calc
      |discTerm k|
          = |r * τHat k / (1 + r * τHat k)| * |(fk k - f x y t) - r * τHat k * f x y t| := by
        simp only [discTerm, abs_mul, abs_neg]
      _ ≤ (R * g.dt) * ((M₁ * Cmax + R * M₀ * Real.sqrt g.T) * Real.sqrt g.dt) :=
        mul_le_mul hfrac hlin (abs_nonneg _) (mul_nonneg hR hdt_pos.le)
      _ = R * (M₁ * Cmax + R * M₀ * Real.sqrt g.T) * (g.dt * Real.sqrt g.dt) := by ring
  have hsum_eq : nonUniformPointwiseQuadrature g L f x y t - f x y t =
      ∑ k : Fin 4, ω k * (extraTerm k + remTaylor k + discTerm k) := by
    have h0 : ∑ k : Fin 4, ω k * f x y t = f x y t := by rw [← Finset.sum_mul, hω_sum, one_mul]
    have hq : nonUniformPointwiseQuadrature g L f x y t =
        ∑ k : Fin 4, ω k * (fk k / (1 + r * τHat k)) := by
      rw [nonUniformPointwiseQuadrature_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [branchX_def, branchY_def]; dsimp only [fk, dx, dy, b₁, b₂, σ₁, σ₂, ρ, dX, dY, r, τHat, ω]
      ring
    have hdiff_sum : (∑ k : Fin 4, ω k * (fk k / (1 + r * τHat k))) - ∑ k : Fin 4, ω k * f x y t =
        ∑ k : Fin 4, ω k * (fk k / (1 + r * τHat k) - f x y t) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    calc
      nonUniformPointwiseQuadrature g L f x y t - f x y t
          = ∑ k : Fin 4, ω k * (fk k / (1 + r * τHat k) - f x y t) := by rw [hq, ← hdiff_sum, h0]
      _ = ∑ k : Fin 4, ω k * (mainTerm k + (extraTerm k + remTaylor k + discTerm k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hsplit_k k]; ring
      _ = ∑ k : Fin 4, ω k * mainTerm k +
            ∑ k : Fin 4, ω k * (extraTerm k + remTaylor k + discTerm k) := by
            simp only [mul_add, Finset.sum_add_distrib]
      _ = ∑ k : Fin 4, ω k * (extraTerm k + remTaylor k + discTerm k) := by rw [hsum_main, zero_add]
  have hterm_bnd : ∀ k, |extraTerm k + remTaylor k + discTerm k| ≤
      nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * (g.dt * Real.sqrt g.dt) := fun k ↦ by
    calc
      |extraTerm k + remTaylor k + discTerm k|
          ≤ |extraTerm k| + |remTaylor k| + |discTerm k| := by
            linarith [abs_add_le (extraTerm k + remTaylor k) (discTerm k),
              abs_add_le (extraTerm k) (remTaylor k)]
      _ ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * (g.dt * Real.sqrt g.dt) := by
            simp only [nonUniformQuadConst]; linarith [hextra_bnd k, hrem_bnd k, hdisc_bnd k]
  calc
    |nonUniformPointwiseQuadrature g L f x y t - f x y t|
        = |∑ k : Fin 4, ω k * (extraTerm k + remTaylor k + discTerm k)| := by rw [hsum_eq]
    _ ≤ ∑ k : Fin 4, |ω k * (extraTerm k + remTaylor k + discTerm k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 4, ω k * |extraTerm k + remTaylor k + discTerm k| := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hω_nn k)]
    _ ≤ ∑ k : Fin 4,
          ω k * (nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * (g.dt * Real.sqrt g.dt)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm_bnd k) (hω_nn k)
    _ = (∑ k : Fin 4, ω k) *
          (nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * (g.dt * Real.sqrt g.dt)) := by
          rw [← Finset.sum_mul]
    _ = nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) := by
          rw [hω_sum, one_mul, rpow_three_halves_eq hdt_pos]

/-- Grid-node specialization of the local quadrature error estimate at an interior node `(i, j)`
and time level `n < g.N`. -/
theorem nonUniformPointwiseQuadrature_grid_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {n : ℕ} (hn : n < g.N) {i : Fin (g.M₁ + 1)} {j : Fin (g.M₂ + 1)}
    (hint : 1 ≤ (i : ℕ) ∧ (i : ℕ) < g.M₁ ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) < g.M₂) :
    |nonUniformPointwiseQuadrature g L f (g.xNode i) (g.yNode j) (g.tNode n) -
        f (g.xNode i) (g.yNode j) (g.tNode n)| ≤
      nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) :=
  nonUniformPointwiseQuadrature_sub_le g L hL_adm hL_bnd hf_smooth hf_pde hb₀ hb₁ hb₂ hb₃
    (interior_node_mem_rectOmega g hint) (g.tNode_mem_Icc hn.le).1 (g.tNode_add_dt_le hn)

/-! ### 5. Global `L^∞` Convergence Analysis -/

/-- One-step error constant combining local quadrature error and spatial bilinear interpolation
error under `Δt = h₁ = h₂`. -/
noncomputable def nonUniformStepConst (M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T : ℝ) : ℝ :=
  nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T + M₂ / 4 * Real.sqrt T

/-- Definitional expansion of `nonUniformStepConst`. -/
theorem nonUniformStepConst_def (M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T : ℝ) :
    nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T =
      nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T + M₂ / 4 * Real.sqrt T :=
  rfl

/-- General-mesh single-step error recurrence for `nonUniformStep` without assuming
`Δt = h₁ = h₂`: combines the `O(Δt^{3/2})` local quadrature error with the `O(h₁² + h₂²)`
spatial bilinear interpolation error and the propagated error `‖e^{n+1}‖_∞`. -/
theorem nonUniformStep_error_general_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      phiBdy x y t = f x y t)
    {n : ℕ} (hn : n < g.N) :
    let eNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ uNext i j - f (g.xNode i) (g.yNode j) (g.tNode (n + 1))
    gridSupNorm g (fun i j ↦ nonUniformStep g L phiBdy uNext n i j -
        f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
      nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
        M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) + gridSupNorm g eNext := by
  intro eNext
  obtain ⟨hM₂, hCquad_nn⟩ :=
    quadConst_nonneg_of_grid g hL_adm hL_bnd hb₀ hb₁ hb₂ hb₃
  refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
  rw [nonUniformStep_def, nonUniformNodeEval_def]
  split_ifs with hint
  · have hxy := interior_node_mem_rectOmega g hint
    have ht_icc : g.tNode n ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn.le
    have ht1_icc : g.tNode (n + 1) ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn
    have ht_add : g.tNode n + g.dt ≤ g.T := g.tNode_add_dt_le hn
    set x := g.xNode i; set y := g.yNode j; set t := g.tNode n
    set τHat : Fin 4 → ℝ := fun k ↦ dirichletStopInc g L x y t k
    set ω : Fin 4 → ℝ := fun k ↦ nonUniformWeight τHat k
    set rNode := L.r x y t
    have hτ_pos : ∀ k, 0 < τHat k := fun k ↦ dirichletStopInc_pos g L hxy t k
    have hω_nn : ∀ k, 0 ≤ ω k := fun k ↦ nonUniformWeight_nonneg τHat k
    have hω_sum : ∑ k : Fin 4, ω k = 1 := sum_nonUniformWeight hτ_pos
    have hr : 0 ≤ rNode := (hL_adm (x, y, t) ⟨Ioo_subset_Icc_self hxy.1,
      Ioo_subset_Icc_self hxy.2, ht_icc⟩).2.2.2
    let xk : Fin 4 → ℝ := fun k ↦ branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (τHat k) x k
    let yk : Fin 4 → ℝ := fun k ↦ branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (τHat k) y k
    let fNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i' j' ↦ f (g.xNode i') (g.yNode j') (g.tNode (n + 1))
    let I1 : ℝ := nonUniformPointwiseQuadrature g L f x y t - f x y t
    let term2 : Fin 4 → ℝ := fun k ↦ by
      classical
      exact if τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega then
        (ω k / (1 + rNode * g.dt)) * bilinearInterp g eNext (xk k) (yk k)
      else 0
    let term3 : Fin 4 → ℝ := fun k ↦ by
      classical
      exact if τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega then
        (ω k / (1 + rNode * g.dt)) *
          (bilinearInterp g fNext (xk k) (yk k) - f (xk k) (yk k) (g.tNode (n + 1)))
      else 0
    let I2 : ℝ := ∑ k : Fin 4, term2 k
    let I3 : ℝ := ∑ k : Fin 4, term3 k
    have ht2_pos : ∀ {k}, (τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega) →
        term2 k = (ω k / (1 + rNode * g.dt)) * bilinearInterp g eNext (xk k) (yk k) := by
      intro k hcase
      classical
      dsimp only [term2]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hcase h
    have ht2_neg : ∀ {k}, ¬(τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega) → term2 k = 0 := by
      intro k hcase
      classical
      dsimp only [term2]; exact ite_eq_right fun h ↦ absurd h hcase
    have ht3_pos : ∀ {k}, (τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega) →
        term3 k = (ω k / (1 + rNode * g.dt)) *
          (bilinearInterp g fNext (xk k) (yk k) - f (xk k) (yk k) (g.tNode (n + 1))) := by
      intro k hcase
      classical
      dsimp only [term3]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hcase h
    have ht3_neg : ∀ {k}, ¬(τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega) → term3 k = 0 := by
      intro k hcase
      classical
      dsimp only [term3]; exact ite_eq_right fun h ↦ absurd h hcase
    have hdecomp :
        (∑ k : Fin 4,
            (ω k / (1 + rNode * τHat k)) * nonUniformBranchPayoff g L phiBdy uNext x y t k) -
          f x y t = I1 + I2 + I3 := by
      have hsub_term : ∀ k : Fin 4,
          (ω k / (1 + rNode * τHat k)) *
            (nonUniformBranchPayoff g L phiBdy uNext x y t k - f (xk k) (yk k) (t + τHat k)) =
            term2 k + term3 k := by
        intro k
        by_cases hcase : τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega
        · have heq_t : t + τHat k = g.tNode (n + 1) := by
            rw [hcase.1]; exact (g.tNode_succ n).symm
          have heq_u : bilinearInterp g uNext (xk k) (yk k) -
              bilinearInterp g fNext (xk k) (yk k) =
              bilinearInterp g eNext (xk k) (yk k) :=
            (bilinearInterp_sub g uNext fNext (xk k) (yk k)).symm
          rw [ht2_pos hcase, ht3_pos hcase,
            nonUniformBranchPayoff_of_interior g L phiBdy uNext x y t k hcase, heq_t, hcase.1]
          change (ω k / (1 + rNode * g.dt)) *
              (bilinearInterp g uNext (xk k) (yk k) - f (xk k) (yk k) (g.tNode (n + 1))) = _
          rw [← heq_u]; ring
        · rw [ht2_neg hcase, ht3_neg hcase, add_zero,
            nonUniformBranchPayoff_of_not_interior g L phiBdy uNext x y t k hcase]
          have hmem := branch_bdy_mem g L hxy ht_icc.1 ht_add k hcase
          have hb_eq : phiBdy (xk k) (yk k) (t + τHat k) = f (xk k) (yk k) (t + τHat k) :=
            hbdy _ _ _ hmem.1 hmem.2
          change (ω k / (1 + rNode * τHat k)) *
              (phiBdy (xk k) (yk k) (t + τHat k) - f (xk k) (yk k) (t + τHat k)) = 0
          rw [hb_eq, sub_self, mul_zero]
      have hsub_sum :
          (∑ k : Fin 4,
              (ω k / (1 + rNode * τHat k)) * nonUniformBranchPayoff g L phiBdy uNext x y t k) -
            f x y t =
            (∑ k : Fin 4, (ω k / (1 + rNode * τHat k)) * f (xk k) (yk k) (t + τHat k) -
              f x y t) +
            ∑ k : Fin 4, (ω k / (1 + rNode * τHat k)) *
              (nonUniformBranchPayoff g L phiBdy uNext x y t k -
                f (xk k) (yk k) (t + τHat k)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      calc
        (∑ k : Fin 4,
            (ω k / (1 + rNode * τHat k)) * nonUniformBranchPayoff g L phiBdy uNext x y t k) -
          f x y t
            = I1 + ∑ k : Fin 4, (ω k / (1 + rNode * τHat k)) *
                (nonUniformBranchPayoff g L phiBdy uNext x y t k -
                  f (xk k) (yk k) (t + τHat k)) := hsub_sum
        _ = I1 + (I2 + I3) := by congr 1; simp_rw [hsub_term, Finset.sum_add_distrib]; rfl
        _ = I1 + I2 + I3 := by ring
    have hI1 : |I1| ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) :=
      nonUniformPointwiseQuadrature_grid_sub_le g L hL_adm hL_bnd hf_smooth hf_pde hb₀ hb₁ hb₂ hb₃
        hn hint
    have hwt_dt : ∀ k : Fin 4,
        0 ≤ ω k / (1 + rNode * g.dt) ∧ ω k / (1 + rNode * g.dt) ≤ ω k := fun k ↦ by
      have hden : 1 ≤ 1 + rNode * g.dt := by linarith [mul_nonneg hr g.dt_pos.le]
      exact ⟨div_nonneg (hω_nn k) (by linarith), div_le_self (hω_nn k) hden⟩
    have hI2 : |I2| ≤ gridSupNorm g eNext := by
      have hterm : ∀ k : Fin 4, |term2 k| ≤ ω k * gridSupNorm g eNext := fun k ↦ by
        by_cases hcase : τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega
        · rw [ht2_pos hcase, abs_mul, abs_of_nonneg (hwt_dt k).1]
          exact mul_le_mul (hwt_dt k).2 (abs_bilinearInterp_le g eNext _ _)
            (abs_nonneg _) (hω_nn k)
        · rw [ht2_neg hcase, abs_zero]
          exact mul_nonneg (hω_nn k) (gridSupNorm_nonneg g eNext)
      calc
        |I2| ≤ ∑ k : Fin 4, |term2 k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 4, ω k * gridSupNorm g eNext := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin 4, ω k) * gridSupNorm g eNext := by rw [← Finset.sum_mul]
        _ = gridSupNorm g eNext := by rw [hω_sum, one_mul]
    have hI3 : |I3| ≤ M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) := by
      have hf_x : ∀ y' ∈ Icc g.y₀ g.yₘ₂, ∀ x' ∈ Icc g.x₀ g.xₘ₁,
          ContDiffAt ℝ 2 (fun u ↦ f u y' (g.tNode (n + 1))) x' := fun y' hy' x' hx' ↦
        ((hf_smooth (x', y', g.tNode (n + 1)) ⟨hx', hy', ht1_icc⟩).of_le (by norm_num)).comp x'
          (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
      have hf_y : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Icc g.y₀ g.yₘ₂,
          ContDiffAt ℝ 2 (fun v ↦ f x' v (g.tNode (n + 1))) y' := fun x' hx' y' hy' ↦
        ((hf_smooth (x', y', g.tNode (n + 1)) ⟨hx', hy', ht1_icc⟩).of_le (by norm_num)).comp y'
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
      have hb_xx : ∀ y' ∈ Icc g.y₀ g.yₘ₂, ∀ x' ∈ Ioo g.x₀ g.xₘ₁,
          |iteratedDeriv 2 (fun u ↦ f u y' (g.tNode (n + 1))) x'| ≤ M₂ := fun y' hy' x' hx' ↦ by
        rw [iteratedDeriv_two_sliceX]
        have hp' : (x', y', g.tNode (n + 1)) ∈ g.spaceTimeBox :=
          ⟨Ioo_subset_Icc_self hx', hy', ht1_icc⟩
        exact abs_partialXX_le ((hf_smooth _ hp').of_le (by norm_num)) (hb₂ _ hp')
      have hb_yy : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Ioo g.y₀ g.yₘ₂,
          |iteratedDeriv 2 (fun v ↦ f x' v (g.tNode (n + 1))) y'| ≤ M₂ := fun x' hx' y' hy' ↦ by
        rw [iteratedDeriv_two_sliceY]
        have hp' : (x', y', g.tNode (n + 1)) ∈ g.spaceTimeBox :=
          ⟨hx', Ioo_subset_Icc_self hy', ht1_icc⟩
        exact abs_partialYY_le ((hf_smooth _ hp').of_le (by norm_num)) (hb₂ _ hp')
      have hterm : ∀ k : Fin 4, |term3 k| ≤ ω k * (M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2)) := fun k ↦ by
        by_cases hcase : τHat k = g.dt ∧ (xk k, yk k) ∈ g.rectOmega
        · rw [ht3_pos hcase, abs_mul, abs_of_nonneg (hwt_dt k).1]
          have herr := abs_bilinearInterp_sub_le_of_bounds g hM₂ hM₂ hf_x hf_y hb_xx hb_yy
            (Ioo_subset_Icc_self hcase.2.1) (Ioo_subset_Icc_self hcase.2.2)
          have herr' : |bilinearInterp g fNext (xk k) (yk k) - f (xk k) (yk k) (g.tNode (n + 1))| ≤
              M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) := by linarith [herr]
          exact mul_le_mul (hwt_dt k).2 herr' (abs_nonneg _) (hω_nn k)
        · rw [ht3_neg hcase, abs_zero]; exact mul_nonneg (hω_nn k) (by positivity)
      calc
        |I3| ≤ ∑ k : Fin 4, |term3 k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 4, ω k * (M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2)) :=
              Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin 4, ω k) * (M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2)) := by rw [← Finset.sum_mul]
        _ = M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) := by rw [hω_sum, one_mul]
    rw [hdecomp]
    calc
      |I1 + I2 + I3| ≤ |I1| + |I2| + |I3| := by
        linarith [abs_add_le (I1 + I2) I3, abs_add_le I1 I2]
      _ ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
            gridSupNorm g eNext + M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) := by gcongr
      _ = nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
            M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) + gridSupNorm g eNext := by ring
  · have hb_eq : phiBdy (g.xNode i) (g.yNode j) (g.tNode n) =
        f (g.xNode i) (g.yNode j) (g.tNode n) :=
      hbdy _ _ _ (boundary_node_mem_closed_diff_rect g hint) (g.tNode_mem_Icc hn.le)
    rw [hb_eq, sub_self, abs_zero]
    have h32_nn : 0 ≤ g.dt ^ ((3 : ℝ) / 2) := Real.rpow_nonneg g.dt_pos.le _
    exact add_nonneg (add_nonneg (mul_nonneg hCquad_nn h32_nn) (by positivity))
      (gridSupNorm_nonneg g eNext)

/-- Single-step error recurrence for `nonUniformStep` under `g.dt = g.h₁` and `g.dt = g.h₂`. -/
theorem nonUniformStep_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      phiBdy x y t = f x y t)
    {n : ℕ} (hn : n < g.N) :
    let eNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ uNext i j - f (g.xNode i) (g.yNode j) (g.tNode (n + 1))
    gridSupNorm g (fun i j ↦ nonUniformStep g L phiBdy uNext n i j -
        f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
      nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
        gridSupNorm g eNext := by
  intro eNext
  have hgen := nonUniformStep_error_general_le g L phiBdy uNext hL_adm hL_bnd hf_smooth hf_pde
    hb₀ hb₁ hb₂ hb₃ hbdy hn
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ (base_point_mem_spaceTimeBox g))
  have hdt_sqrt : g.dt ≤ Real.sqrt g.T * Real.sqrt g.dt := by
    calc
      g.dt = Real.sqrt g.dt * Real.sqrt g.dt := (Real.mul_self_sqrt g.dt_pos.le).symm
      _ ≤ Real.sqrt g.T * Real.sqrt g.dt :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt g.dt_le_T) (Real.sqrt_nonneg _)
  have hmesh : M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) ≤
      (M₂ / 4 * Real.sqrt g.T) * g.dt ^ ((3 : ℝ) / 2) := by
    rw [← hgrid₁, ← hgrid₂, rpow_three_halves_eq g.dt_pos]
    calc
      M₂ / 8 * (g.dt ^ 2 + g.dt ^ 2) = M₂ / 4 * (g.dt * g.dt) := by ring
      _ ≤ M₂ / 4 * (g.dt * (Real.sqrt g.T * Real.sqrt g.dt)) := by gcongr; exact g.dt_pos.le
      _ = (M₂ / 4 * Real.sqrt g.T) * (g.dt * Real.sqrt g.dt) := by ring
  calc
    gridSupNorm g (fun i j ↦ nonUniformStep g L phiBdy uNext n i j -
        f (g.xNode i) (g.yNode j) (g.tNode n))
        ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
          M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2) + gridSupNorm g eNext := hgen
    _ ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
          (M₂ / 4 * Real.sqrt g.T) * g.dt ^ ((3 : ℝ) / 2) + gridSupNorm g eNext := by gcongr
    _ = nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
          gridSupNorm g eNext := by rw [nonUniformStepConst_def]; ring

/-- Global `L^∞` convergence estimate with explicit constant: under `g.dt = g.h₁ = g.h₂`,
the scheme error at every time level satisfies `‖e^n‖_∞ ≤ T * C_step * √Δt`. -/
theorem nonUniformScheme_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hterm : ∀ x y, (x, y) ∈ g.closedOmega → phiTerm x y = f x y g.T)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      phiBdy x y t = f x y t) :
    ∀ n : Fin (g.N + 1),
      gridSupNorm g (fun i j ↦ nonUniformScheme g L phiTerm phiBdy n i j -
          f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
        (g.T * nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T) * Real.sqrt g.dt := by
  have hstep_ind : ∀ m : ℕ, m ≤ g.N →
      gridSupNorm g (fun i j ↦
          nonUniformSchemeAux g L phiTerm phiBdy m i j -
            f (g.xNode i) (g.yNode j) (g.tNode (g.N - m))) ≤
        (m : ℝ) * (nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, g.tNode_N]
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      rw [nonUniformSchemeAux_zero]
      have hx := g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt)
      have hy := g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)
      rw [hterm (g.xNode i) (g.yNode j) ⟨hx, hy⟩, sub_self, abs_zero]
    | succ m ih =>
      intro hm
      have hm0 : m ≤ g.N := Nat.le_of_succ_le hm
      have hn : g.N - (m + 1) < g.N := by omega
      have hsucc_idx : g.N - (m + 1) + 1 = g.N - m := by omega
      have hrec := nonUniformStep_error_le g L phiBdy
        (nonUniformSchemeAux g L phiTerm phiBdy m) hgrid₁ hgrid₂ hL_adm hL_bnd hf_smooth hf_pde
        hb₀ hb₁ hb₂ hb₃ hbdy hn
      simp only [hsucc_idx] at hrec
      rw [nonUniformSchemeAux_succ]
      have hih := ih hm0
      calc
        gridSupNorm g (fun i j ↦
            nonUniformStep g L phiBdy (nonUniformSchemeAux g L phiTerm phiBdy m)
              (g.N - (m + 1)) i j -
              f (g.xNode i) (g.yNode j) (g.tNode (g.N - (m + 1))))
            ≤ nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
              (m : ℝ) *
                (nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2)) := by
              linarith
        _ = ((m + 1 : ℕ) : ℝ) *
              (nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2)) := by
              push_cast; ring
  intro n
  have hle : g.N - (n : ℕ) ≤ g.N := Nat.sub_le _ _
  have hsub : g.N - (g.N - (n : ℕ)) = (n : ℕ) := by omega
  have hn_bound := hstep_ind (g.N - n) hle
  rw [hsub] at hn_bound
  obtain ⟨hM₂, hCq⟩ := quadConst_nonneg_of_grid g hL_adm hL_bnd hb₀ hb₁ hb₂ hb₃
  have hCstep_nn : 0 ≤ nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T := by
    rw [nonUniformStepConst_def]; positivity
  have hm_dt : ((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt ≤ g.T := by
    calc
      ((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt ≤ (g.N : ℝ) * g.dt :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) g.dt_pos.le
      _ = g.T := g.tNode_N
  rw [nonUniformScheme_def]
  refine hn_bound.trans ?_
  rw [rpow_three_halves_eq g.dt_pos]
  calc
    ((g.N - (n : ℕ) : ℕ) : ℝ) *
        (nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * (g.dt * Real.sqrt g.dt))
        = (((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt) *
            nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt := by ring
    _ ≤ g.T * nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt := by gcongr

/-- Mesh-independent global `O(Δt^{1/2})` convergence on a fixed rectangular space-time domain
`(x₀, xₘ₁) × (y₀, yₘ₂) × [0, T]`: for a `C³` backward PDE solution `f` and continuous admissible
coefficients, there exists `C > 0` independent of the grid refinement `g` (satisfying
`Δt = h₁ = h₂`) such that `‖e^n‖_∞ ≤ C √Δt` at every time level `n`. -/
theorem theorem1_nonUniform_convergence {x₀ xₘ₁ y₀ yₘ₂ T : ℝ}
    (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂) (hT : 0 < T)
    (L : ParabolicOperator) (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hL_adm : L.AdmissibleOn (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hL_cont :
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.σ₁ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.σ₂ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.b₁ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.b₂ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.r p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hf_smooth : ∀ p ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) T f)
    (hterm : ∀ x y, (x, y) ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) → phiTerm x y = f x y T)
    (hbdy : ∀ x y t, (x, y) ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) \ (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) →
      t ∈ Icc (0 : ℝ) T → phiBdy x y t = f x y t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SpaceTimeGrid),
      g.x₀ = x₀ → g.xₘ₁ = xₘ₁ → g.y₀ = y₀ → g.yₘ₂ = yₘ₂ → g.T = T →
      g.dt = g.h₁ → g.dt = g.h₂ →
      ∀ n : Fin (g.N + 1),
        gridSupNorm g (fun i j ↦ nonUniformScheme g L phiTerm phiBdy n i j -
            f (g.xNode i) (g.yNode j) (g.tNode n)) ≤ C * Real.sqrt g.dt := by
  set box : Set (ℝ × ℝ × ℝ) := Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T
  have hbox_cmp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have hcont_f0 : ContinuousOn F box := fun p hp ↦ (hf_smooth p hp).continuousAt.continuousWithinAt
  have hcont_f1 : ContinuousOn (iteratedFDeriv ℝ 1 F) box :=
    fun p hp ↦ ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have hcont_f2 : ContinuousOn (iteratedFDeriv ℝ 2 F) box :=
    fun p hp ↦ ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have hcont_f3 : ContinuousOn (iteratedFDeriv ℝ 3 F) box :=
    fun p hp ↦ ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f0
  obtain ⟨M₁, hM₁⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f1
  obtain ⟨M₂, hM₂⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f2
  obtain ⟨M₃, hM₃⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f3
  obtain ⟨S₁, hS₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.1
  obtain ⟨S₂, hS₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.1
  obtain ⟨B₁, hB₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.1
  obtain ⟨B₂, hB₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.2.1
  obtain ⟨R, hR⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.2.2
  have hp_base : (x₀, y₀, (0 : ℝ)) ∈ box := ⟨⟨le_rfl, hx.le⟩, ⟨le_rfl, hy.le⟩, ⟨le_rfl, hT.le⟩⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ hp_base)
  set C := T * nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T + 1
  have hCstep_nn : 0 ≤ nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T := by
    rw [nonUniformStepConst_def]
    have hCq := nonUniformQuadConst_nonneg (T := T)
      ((norm_nonneg _).trans (hM₀ _ hp_base)) ((norm_nonneg _).trans (hM₁ _ hp_base))
      hM₂_nn ((norm_nonneg _).trans (hM₃ _ hp_base))
      ((norm_nonneg _).trans (hS₁ _ hp_base)) ((norm_nonneg _).trans (hS₂ _ hp_base))
      ((norm_nonneg _).trans (hB₁ _ hp_base)) ((norm_nonneg _).trans (hB₂ _ hp_base))
      ((norm_nonneg _).trans (hR _ hp_base))
    positivity
  refine ⟨C, by positivity, ?_⟩
  intro g hg_x₀ hg_xₘ₁ hg_y₀ hg_yₘ₂ hg_T hgrid₁ hgrid₂ n
  have hbox_eq : g.spaceTimeBox = box := by
    rw [SpaceTimeGrid.spaceTimeBox_def, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂, hg_T]
  have hrect_eq : g.rectOmega = (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) := by
    rw [SpaceTimeGrid.rectOmega_def, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  have hclosed_eq : g.closedOmega = (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) := by
    rw [SpaceTimeGrid.closedOmega_def, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  have hL_bnd_g : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R := by
    intro p hp; rw [hbox_eq] at hp
    exact ⟨(le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₁ p hp),
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₂ p hp),
      by simpa [Real.norm_eq_abs] using hB₁ p hp,
      by simpa [Real.norm_eq_abs] using hB₂ p hp,
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hR p hp)⟩
  have hmain := nonUniformScheme_error_le g L phiTerm phiBdy hgrid₁ hgrid₂
    (by rwa [hbox_eq]) hL_bnd_g (by simpa [hbox_eq] using hf_smooth)
    (by simpa [hrect_eq, hg_T] using hf_pde)
    (fun p hp ↦ by simpa [Real.norm_eq_abs] using hM₀ p (hbox_eq ▸ hp))
    (fun p hp ↦ hM₁ p (hbox_eq ▸ hp))
    (fun p hp ↦ hM₂ p (hbox_eq ▸ hp))
    (fun p hp ↦ hM₃ p (hbox_eq ▸ hp))
    (by simpa [hclosed_eq, hg_T] using hterm)
    (by simpa [hclosed_eq, hrect_eq, hg_T] using hbdy) n
  rw [hg_T] at hmain
  refine hmain.trans ?_
  have hle_C : T * nonUniformStepConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R T ≤ C := by
    simp only [C]; linarith
  exact mul_le_mul_of_nonneg_right hle_C (Real.sqrt_nonneg _)

end Papers.arxiv_2601_10977
