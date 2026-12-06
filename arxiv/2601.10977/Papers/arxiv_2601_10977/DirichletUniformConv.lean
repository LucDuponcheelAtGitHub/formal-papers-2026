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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2601_10977.DirichletUniform
public import Papers.arxiv_2601_10977.SpaceTimeCalculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Global Convergence of the Uniform Stopping-Time Dirichlet Scheme

This module proves the first-order `O(Δt)` global `L^∞` convergence theorem for the uniform
stopping-time scheme (`arXiv:2601.10977v1`, Section 2.1, Theorem 2):

1. **Uniform quadrature and `O(Δt^2)` local consistency**: `uniformPointwiseQuadrature`,
   `uniformQuadConst`, and `uniformPointwiseQuadrature_sub_le`. Using the shared stopping time
   `τ̂ = min_k τ̂_k`, pulling `(1 + r τ̂)⁻¹` out of the four-branch sum cancels the `O(√Δt)`
   and `O(Δt^{3/2})` spatial-drift/cubic terms simultaneously, leaving `O(Δt^2)` consistency for
   `C⁴` backward PDE solutions.
2. **One-step `L^∞` error contraction**: `uniformStepConst` and `uniformStopStep_error_le`,
   decomposing `e_h^n = I₁ + I₂ + I₃` and combining the `O(Δt^2)` quadrature bound `|I₁|`, the
   `O(h₁^2 + h₂^2 + Δt^2)` space-time trilinear interpolation bound `|I₃|`, and the at-most-3
   interior-branch contraction `‖e^n‖_∞ ≤ ‖e^{n+1}‖_∞ + 4 C_step Δt^2`.
3. **Global `O(Δt)` convergence**: `uniformStopScheme_error_le` and
   `theorem2_uniform_convergence`, yielding `‖e^n‖_∞ ≤ C Δt` uniformly across all time levels
   `n ≤ g.N` under the non-compact mesh scaling `Δt = h₁ = h₂`.

## Main declarations

- `Papers.arxiv_2601_10977.uniformPointwiseQuadrature`,
  `Papers.arxiv_2601_10977.uniformQuadConst`,
  `Papers.arxiv_2601_10977.uniformPointwiseQuadrature_sub_le`.
- `Papers.arxiv_2601_10977.uniformStepConst`,
  `Papers.arxiv_2601_10977.uniformStopStep_error_le`.
- `Papers.arxiv_2601_10977.uniformStopScheme_error_le`,
  `Papers.arxiv_2601_10977.theorem2_uniform_convergence`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1,
  Theorem 2, lines 662–800).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

/-! ### 1. Pointwise Uniform Quadrature and Local `O(Δt^2)` Consistency -/

/-- Pointwise equal-weight quadrature operator of the uniform stopping-time scheme evaluated
directly on a space-time function `f` at `(x, y, t)`. -/
noncomputable def uniformPointwiseQuadrature (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  let tauHat := uniformStopInc g L x y t
  (4 * (1 + L.r x y t * tauHat))⁻¹ *
    ∑ k : Fin 4,
      f (uniformBranchX L x y t tauHat k) (uniformBranchY L x y t tauHat k) (t + tauHat)

/-- Definitional expansion of `uniformPointwiseQuadrature`. -/
theorem uniformPointwiseQuadrature_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    uniformPointwiseQuadrature g L f x y t =
      (4 * (1 + L.r x y t * uniformStopInc g L x y t))⁻¹ *
        ∑ k : Fin 4,
          f (uniformBranchX L x y t (uniformStopInc g L x y t) k)
            (uniformBranchY L x y t (uniformStopInc g L x y t) k)
            (t + uniformStopInc g L x y t) :=
  rfl

/-- Explicit `O(Δt^2)` local quadrature consistency constant depending only on derivative
bounds `M₂, M₃, M₄`, operator bounds `S₁, S₂, B₁, B₂`, and time horizon `T`. -/
noncomputable def uniformQuadConst (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) : ℝ :=
  let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
  let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
  let Cxy := max Cx Cy
  let Cbd := max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂
  M₂ * max B₁ B₂ + M₂ * ((B₁ + B₂) ^ 2 / 2) + M₃ / 2 * max B₁ B₂ * Cbd ^ 2 +
    (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4)

/-- Definitional expansion of `uniformQuadConst`. -/
theorem uniformQuadConst_def (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) :
    uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T =
      let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
      let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
      let Cxy := max Cx Cy
      let Cbd := max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂
      M₂ * max B₁ B₂ + M₂ * ((B₁ + B₂) ^ 2 / 2) + M₃ / 2 * max B₁ B₂ * Cbd ^ 2 +
        (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) :=
  rfl

/-- Nonnegativity of `uniformQuadConst` when derivative and drift bounds are nonnegative. -/
theorem uniformQuadConst_nonneg {M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hB₁ : 0 ≤ B₁) :
    0 ≤ uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T := by
  rw [uniformQuadConst_def]
  positivity

private lemma uniformBranch_segment_mem_spaceTimeBox (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y t : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T)
    (k : Fin 4) {sx st : ℝ} (hsx : sx ∈ Icc (0 : ℝ) 1) (hst : st ∈ Icc (0 : ℝ) 1) :
    let tauHat := uniformStopInc g L x y t
    let dx := uniformBranchX L x y t tauHat k - x
    let dy := uniformBranchY L x y t tauHat k - y
    (x + sx * dx, y + sx * dy, t + st * tauHat) ∈ g.spaceTimeBox := by
  have hx0 : x ∈ Icc g.x₀ g.xₘ₁ := Ioo_subset_Icc_self hxy.1
  have hy0 : y ∈ Icc g.y₀ g.yₘ₂ := Ioo_subset_Icc_self hxy.2
  have hcl := branch_mem_closedOmega_at_uniformStopInc g L hxy t k
  have hx1 : uniformBranchX L x y t (uniformStopInc g L x y t) k ∈ Icc g.x₀ g.xₘ₁ := hcl.1
  have hy1 : uniformBranchY L x y t (uniformStopInc g L x y t) k ∈ Icc g.y₀ g.yₘ₂ := hcl.2
  have hτ0 : 0 ≤ uniformStopInc g L x y t := uniformStopInc_nonneg g L x y t
  have hτ1 : uniformStopInc g L x y t ≤ g.dt := uniformStopInc_le_dt g L x y t
  have h1s : 0 ≤ 1 - sx := sub_nonneg.mpr hsx.2
  rw [SpaceTimeGrid.mem_spaceTimeBox_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [hsx.1, h1s, hx0.1, hx1.1]
  · nlinarith [hsx.1, h1s, hx0.2, hx1.2]
  · nlinarith [hsx.1, h1s, hy0.1, hy1.1]
  · nlinarith [hsx.1, h1s, hy0.2, hy1.2]
  · nlinarith [hst.1, hτ0, ht0]
  · nlinarith [hst.1, hst.2, hτ0, hτ1, ht1]

private lemma inv_four_one_add_nonneg_le {r tauHat : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ tauHat) :
    0 ≤ (4 * (1 + r * tauHat))⁻¹ ∧ (4 * (1 + r * tauHat))⁻¹ ≤ 1 / 4 := by
  have h1 : 1 ≤ 1 + r * tauHat := by nlinarith
  have h4 : (4 : ℝ) ≤ 4 * (1 + r * tauHat) := by linarith
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h4

private lemma uniformStopInc_alpha_mem_Icc (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) : (g.dt - uniformStopInc g L x y t) / g.dt ∈ Icc (0 : ℝ) 1 := by
  have h0 := uniformStopInc_nonneg g L x y t
  have hdt := uniformStopInc_le_dt g L x y t
  refine ⟨div_nonneg (sub_nonneg.mpr hdt) g.dt_pos.le, ?_⟩
  rw [div_le_one g.dt_pos]
  linarith

private lemma uniformQuad_mainTerm_sum_eq_zero (L : ParabolicOperator) (f : ℝ → ℝ → ℝ → ℝ)
    {x y t tauHat : ℝ} (htau0 : 0 ≤ tauHat)
    (hρ : L.ρ x y t ∈ Icc (-1 : ℝ) 1) (hpde : parabolicDifferentialOp L f x y t = 0) :
    ∑ k : Fin 4,
      (tauHat * partialT f x y t +
        (L.b₁ x y t * tauHat + branchDispX (L.σ₁ x y t) (L.ρ x y t) tauHat k) *
          partialX f x y t +
        (L.b₂ x y t * tauHat + branchDispY (L.σ₂ x y t) (L.ρ x y t) tauHat k) *
          partialY f x y t +
        branchDispX (L.σ₁ x y t) (L.ρ x y t) tauHat k ^ 2 / 2 * partialXX f x y t +
        branchDispX (L.σ₁ x y t) (L.ρ x y t) tauHat k *
          branchDispY (L.σ₂ x y t) (L.ρ x y t) tauHat k * partialXY f x y t +
        branchDispY (L.σ₂ x y t) (L.ρ x y t) tauHat k ^ 2 / 2 * partialYY f x y t -
        L.r x y t * tauHat * f x y t) = 0 := by
  set b₁ := L.b₁ x y t
  set b₂ := L.b₂ x y t
  set σ₁ := L.σ₁ x y t
  set σ₂ := L.σ₂ x y t
  set ρ := L.ρ x y t
  set r := L.r x y t
  set dX : Fin 4 → ℝ := fun k ↦ branchDispX σ₁ ρ tauHat k
  set dY : Fin 4 → ℝ := fun k ↦ branchDispY σ₂ ρ tauHat k
  have hdx_sum : ∑ k : Fin 4, (b₁ * tauHat + dX k) * partialX f x y t =
      4 * tauHat * (b₁ * partialX f x y t) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_branchDispX, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdy_sum : ∑ k : Fin 4, (b₂ * tauHat + dY k) * partialY f x y t =
      4 * tauHat * (b₂ * partialY f x y t) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_branchDispY, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hxx_sum : ∑ k : Fin 4, dX k ^ 2 / 2 * partialXX f x y t =
      4 * tauHat * (σ₁ ^ 2 / 2 * partialXX f x y t) := by
    rw [show (∑ k : Fin 4, dX k ^ 2 / 2 * partialXX f x y t) =
        (∑ k : Fin 4, dX k ^ 2) * (partialXX f x y t / 2) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [sum_branchDispX_sq σ₁ ρ htau0]; ring
  have hxy_sum : ∑ k : Fin 4, dX k * dY k * partialXY f x y t =
      4 * tauHat * (ρ * σ₁ * σ₂ * partialXY f x y t) := by
    rw [← Finset.sum_mul, sum_branchDispX_mul_branchDispY σ₁ σ₂ hρ htau0]; ring
  have hyy_sum : ∑ k : Fin 4, dY k ^ 2 / 2 * partialYY f x y t =
      4 * tauHat * (σ₂ ^ 2 / 2 * partialYY f x y t) := by
    rw [show (∑ k : Fin 4, dY k ^ 2 / 2 * partialYY f x y t) =
        (∑ k : Fin 4, dY k ^ 2) * (partialYY f x y t / 2) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [sum_branchDispY_sq σ₂ ρ htau0]; ring
  have ht_sum : ∑ _k : Fin 4, tauHat * partialT f x y t = 4 * tauHat * partialT f x y t := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hr_sum : ∑ _k : Fin 4, r * tauHat * f x y t = 4 * tauHat * (r * f x y t) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht_sum, hdx_sum, hdy_sum, hxx_sum, hxy_sum, hyy_sum, hr_sum]
  have hcomb : 4 * tauHat * partialT f x y t + 4 * tauHat * (b₁ * partialX f x y t) +
      4 * tauHat * (b₂ * partialY f x y t) + 4 * tauHat * (σ₁ ^ 2 / 2 * partialXX f x y t) +
      4 * tauHat * (ρ * σ₁ * σ₂ * partialXY f x y t) +
      4 * tauHat * (σ₂ ^ 2 / 2 * partialYY f x y t) - 4 * tauHat * (r * f x y t) =
      4 * tauHat * parabolicDifferentialOp L f x y t := by
    rw [parabolicDifferentialOp_def]
    change _ = 4 * tauHat *
      (partialT f x y t + σ₁ ^ 2 / 2 * partialXX f x y t + ρ * σ₁ * σ₂ * partialXY f x y t +
       σ₂ ^ 2 / 2 * partialYY f x y t + b₁ * partialX f x y t + b₂ * partialY f x y t -
       r * f x y t)
    ring
  rw [hcomb, hpde, mul_zero]

private lemma uniformQuad_driftTime_sum_le (LT : ℝ × ℝ →L[ℝ] ℝ)
    {b₁ b₂ σ₁ σ₂ ρ tauHat dt M₂ B₁ B₂ : ℝ} (htau0 : 0 ≤ tauHat) (htau_le : tauHat ≤ dt)
    (hLT : ‖LT‖ ≤ M₂) (hb₁ : |b₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂) :
    |∑ k : Fin 4, tauHat * LT (b₁ * tauHat + branchDispX σ₁ ρ tauHat k,
        b₂ * tauHat + branchDispY σ₂ ρ tauHat k)| ≤ 4 * (M₂ * max B₁ B₂) * dt ^ 2 := by
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans hLT
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁
  have hvec : (∑ k : Fin 4, (b₁ * tauHat + branchDispX σ₁ ρ tauHat k,
        b₂ * tauHat + branchDispY σ₂ ρ tauHat k)) = (4 * (b₁ * tauHat), 4 * (b₂ * tauHat)) := by
    ext
    · rw [Prod.fst_sum, Finset.sum_add_distrib, sum_branchDispX, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [Prod.snd_sum, Finset.sum_add_distrib, sum_branchDispY, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_eq : ∑ k : Fin 4, tauHat * LT (b₁ * tauHat + branchDispX σ₁ ρ tauHat k,
      b₂ * tauHat + branchDispY σ₂ ρ tauHat k) =
      tauHat * LT (4 * (b₁ * tauHat), 4 * (b₂ * tauHat)) := by
    rw [← Finset.mul_sum, ← map_sum, hvec]
  have hv_norm : ‖(4 * (b₁ * tauHat), 4 * (b₂ * tauHat))‖ ≤ 4 * max B₁ B₂ * tauHat := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg htau0]
      nlinarith [hb₁.trans (le_max_left _ B₂)]
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg htau0]
      nlinarith [hb₂.trans (le_max_right B₁ _)]
  rw [hsum_eq, abs_mul, abs_of_nonneg htau0]
  have hop : |LT (4 * (b₁ * tauHat), 4 * (b₂ * tauHat))| ≤ M₂ * (4 * max B₁ B₂ * tauHat) :=
    (LT.le_opNorm _).trans (mul_le_mul hLT hv_norm (norm_nonneg _) hM₂)
  calc
    tauHat * |LT (4 * (b₁ * tauHat), 4 * (b₂ * tauHat))|
        ≤ tauHat * (M₂ * (4 * max B₁ B₂ * tauHat)) := mul_le_mul_of_nonneg_left hop htau0
    _ = 4 * (M₂ * max B₁ B₂) * tauHat ^ 2 := by ring
    _ ≤ 4 * (M₂ * max B₁ B₂) * dt ^ 2 := by gcongr

private lemma uniformQuad_driftQuad_sum_le
    {b₁ b₂ σ₁ σ₂ ρ tauHat dt fxx fxy fyy M₂ B₁ B₂ : ℝ}
    (htau0 : 0 ≤ tauHat) (htau_le : tauHat ≤ dt)
    (hfxx : |fxx| ≤ M₂) (hfxy : |fxy| ≤ M₂) (hfyy : |fyy| ≤ M₂)
    (hb₁ : |b₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂) :
    |∑ k : Fin 4,
      (((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) ^ 2 - branchDispX σ₁ ρ tauHat k ^ 2) / 2 *
          fxx +
        ((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) *
            (b₂ * tauHat + branchDispY σ₂ ρ tauHat k) -
          branchDispX σ₁ ρ tauHat k * branchDispY σ₂ ρ tauHat k) * fxy +
        ((b₂ * tauHat + branchDispY σ₂ ρ tauHat k) ^ 2 - branchDispY σ₂ ρ tauHat k ^ 2) / 2 *
          fyy)| ≤ 4 * (M₂ * ((B₁ + B₂) ^ 2 / 2)) * dt ^ 2 := by
  have hsxx : ∑ k : Fin 4, ((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) ^ 2 -
      branchDispX σ₁ ρ tauHat k ^ 2) / 2 = 2 * b₁ ^ 2 * tauHat ^ 2 := by
    have hid : ∀ k, ((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) ^ 2 -
        branchDispX σ₁ ρ tauHat k ^ 2) / 2 =
        b₁ * tauHat * branchDispX σ₁ ρ tauHat k + b₁ ^ 2 * tauHat ^ 2 / 2 := fun k ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, sum_branchDispX, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsxy : ∑ k : Fin 4, ((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) *
      (b₂ * tauHat + branchDispY σ₂ ρ tauHat k) -
      branchDispX σ₁ ρ tauHat k * branchDispY σ₂ ρ tauHat k) = 4 * b₁ * b₂ * tauHat ^ 2 := by
    have hid : ∀ k, (b₁ * tauHat + branchDispX σ₁ ρ tauHat k) *
        (b₂ * tauHat + branchDispY σ₂ ρ tauHat k) -
        branchDispX σ₁ ρ tauHat k * branchDispY σ₂ ρ tauHat k =
        b₁ * tauHat * branchDispY σ₂ ρ tauHat k + b₂ * tauHat * branchDispX σ₁ ρ tauHat k +
          b₁ * b₂ * tauHat ^ 2 := fun k ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, sum_branchDispX, sum_branchDispY,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsyy : ∑ k : Fin 4, ((b₂ * tauHat + branchDispY σ₂ ρ tauHat k) ^ 2 -
      branchDispY σ₂ ρ tauHat k ^ 2) / 2 = 2 * b₂ ^ 2 * tauHat ^ 2 := by
    have hid : ∀ k, ((b₂ * tauHat + branchDispY σ₂ ρ tauHat k) ^ 2 -
        branchDispY σ₂ ρ tauHat k ^ 2) / 2 =
        b₂ * tauHat * branchDispY σ₂ ρ tauHat k + b₂ ^ 2 * tauHat ^ 2 / 2 := fun k ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, sum_branchDispY, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_eq : ∑ k : Fin 4,
        (((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) ^ 2 - branchDispX σ₁ ρ tauHat k ^ 2) / 2 *
            fxx +
          ((b₁ * tauHat + branchDispX σ₁ ρ tauHat k) *
              (b₂ * tauHat + branchDispY σ₂ ρ tauHat k) -
            branchDispX σ₁ ρ tauHat k * branchDispY σ₂ ρ tauHat k) * fxy +
          ((b₂ * tauHat + branchDispY σ₂ ρ tauHat k) ^ 2 - branchDispY σ₂ ρ tauHat k ^ 2) / 2 *
            fyy) = 4 * tauHat ^ 2 * (b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsxx, hsxy, hsyy]; ring
  rw [hsum_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg tauHat)]
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans hb₂
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans hfxx
  have htri : |b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy| ≤
      B₁ ^ 2 / 2 * M₂ + B₁ * B₂ * M₂ + B₂ ^ 2 / 2 * M₂ := by
    have h0 : |b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy| ≤
        |b₁| ^ 2 / 2 * |fxx| + |b₁| * |b₂| * |fxy| + |b₂| ^ 2 / 2 * |fyy| := by
      calc _ ≤ |b₁ ^ 2 / 2 * fxx| + |b₁ * b₂ * fxy| + |b₂ ^ 2 / 2 * fyy| := by
              linarith [abs_add_le (b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy) (b₂ ^ 2 / 2 * fyy),
                abs_add_le (b₁ ^ 2 / 2 * fxx) (b₁ * b₂ * fxy)]
        _ = _ := by simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |b₁| ^ 2 / 2 * |fxx| ≤ B₁ ^ 2 / 2 * M₂ := by gcongr
    have h2 : |b₁| * |b₂| * |fxy| ≤ B₁ * B₂ * M₂ :=
      mul_le_mul (mul_le_mul hb₁ hb₂ (abs_nonneg _) hB₁) hfxy (abs_nonneg _) (mul_nonneg hB₁ hB₂)
    have h3 : |b₂| ^ 2 / 2 * |fyy| ≤ B₂ ^ 2 / 2 * M₂ := by gcongr
    linarith
  have htau_sq : tauHat ^ 2 ≤ dt ^ 2 := by nlinarith
  calc
    4 * tauHat ^ 2 * |b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy|
        ≤ 4 * dt ^ 2 * (B₁ ^ 2 / 2 * M₂ + B₁ * B₂ * M₂ + B₂ ^ 2 / 2 * M₂) := by gcongr
    _ = 4 * (M₂ * ((B₁ + B₂) ^ 2 / 2)) * dt ^ 2 := by ring

private lemma uniformQuad_cubic_sum_le
    (T3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ)
    {b₁ b₂ σ₁ σ₂ ρ tauHat dt T M₃ S₁ S₂ B₁ B₂ : ℝ}
    (htau0 : 0 ≤ tauHat) (htau_le : tauHat ≤ dt) (hdt_pos : 0 < dt)
    (hdt_sqrt : dt ≤ Real.sqrt T * Real.sqrt dt)
    (hT3 : ‖T3‖ ≤ M₃) (hσ₁0 : 0 ≤ σ₁) (hσ₁S : σ₁ ≤ S₁) (hσ₂0 : 0 ≤ σ₂) (hσ₂S : σ₂ ≤ S₂)
    (hb₁ : |b₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂) :
    |∑ k : Fin 4, (1 / 6 : ℝ) * T3 (fun _ ↦
        (b₁ * tauHat + branchDispX σ₁ ρ tauHat k, b₂ * tauHat + branchDispY σ₂ ρ tauHat k))| ≤
      4 * (M₃ / 2 * max B₁ B₂ *
        (max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂) ^ 2) * dt ^ 2 := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁
  have hS₁ : 0 ≤ S₁ := hσ₁0.trans hσ₁S
  have hS₂ : 0 ≤ S₂ := hσ₂0.trans hσ₂S
  set Cbd := max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂
  let b : ℝ × ℝ := (b₁ * tauHat, b₂ * tauHat)
  let d : Fin 4 → ℝ × ℝ := fun k ↦ (branchDispX σ₁ ρ tauHat k, branchDispY σ₂ ρ tauHat k)
  have hkd : ∀ k, (b₁ * tauHat + branchDispX σ₁ ρ tauHat k,
      b₂ * tauHat + branchDispY σ₂ ρ tauHat k) = b + d k := fun k ↦ by ext <;> rfl
  have hd02 : d 2 = -d 0 := by
    ext
    · exact branchDispX_antipodal_zero_two σ₁ ρ tauHat
    · exact branchDispY_antipodal_zero_two σ₂ ρ tauHat
  have hd13 : d 3 = -d 1 := by
    ext
    · exact branchDispX_antipodal_one_three σ₁ ρ tauHat
    · exact branchDispY_antipodal_one_three σ₂ ρ tauHat
  have hT3_sum0 : ∑ k : Fin 4, T3 (fun _ ↦ d k) = 0 := by
    rw [Fin.sum_univ_four, hd02, hd13, trilinear_map_neg T3 (d 0), trilinear_map_neg T3 (d 1)]
    ring
  have hsum_diff : (∑ k : Fin 4, (1 / 6 : ℝ) * T3 (fun _ ↦
      (b₁ * tauHat + branchDispX σ₁ ρ tauHat k, b₂ * tauHat + branchDispY σ₂ ρ tauHat k))) =
      (1 / 6 : ℝ) * ∑ k : Fin 4, (T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)) := by
    simp only [← Finset.mul_sum, hkd, Finset.sum_sub_distrib, hT3_sum0, sub_zero]
  have hb_norm_dt : ‖b‖ ≤ max B₁ B₂ * dt := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [abs_mul, abs_of_nonneg htau0]
      exact mul_le_mul (hb₁.trans (le_max_left _ _)) htau_le htau0 (le_max_of_le_left hB₁)
    · rw [abs_mul, abs_of_nonneg htau0]
      exact mul_le_mul (hb₂.trans (le_max_right _ _)) htau_le htau0 (le_max_of_le_left hB₁)
  have hb_norm_sqrt : ‖b‖ ≤ max B₁ B₂ * Real.sqrt T * Real.sqrt dt := by
    calc ‖b‖ ≤ max B₁ B₂ * dt := hb_norm_dt
      _ ≤ max B₁ B₂ * (Real.sqrt T * Real.sqrt dt) :=
          mul_le_mul_of_nonneg_left hdt_sqrt (le_max_of_le_left hB₁)
      _ = max B₁ B₂ * Real.sqrt T * Real.sqrt dt := by ring
  have hd_norm_sqrt : ∀ k, ‖d k‖ ≤ Real.sqrt 2 * max S₁ S₂ * Real.sqrt dt := fun k ↦ by
    have hdx : |branchDispX σ₁ ρ tauHat k| ≤ Real.sqrt 2 * S₁ * Real.sqrt dt := by
      have h1 := abs_branchDispX_le σ₁ ρ tauHat k
      have h2 : |σ₁| ≤ S₁ := by rwa [abs_of_nonneg hσ₁0]
      have h3 : Real.sqrt tauHat ≤ Real.sqrt dt := Real.sqrt_le_sqrt htau_le
      exact h1.trans (by gcongr)
    have hdy : |branchDispY σ₂ ρ tauHat k| ≤ Real.sqrt 2 * S₂ * Real.sqrt dt := by
      have h1 := abs_branchDispY_le σ₂ ρ tauHat k
      have h2 : |σ₂| ≤ S₂ := by rwa [abs_of_nonneg hσ₂0]
      have h3 : Real.sqrt tauHat ≤ Real.sqrt dt := Real.sqrt_le_sqrt htau_le
      exact h1.trans (by gcongr)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hdx.trans (by gcongr; exact le_max_left _ _))
      (hdy.trans (by gcongr; exact le_max_right _ _))
  have hbd_sq : ∀ k, (‖b‖ + ‖d k‖) ^ 2 ≤ Cbd ^ 2 * dt := fun k ↦ by
    have h1 : ‖b‖ + ‖d k‖ ≤ Cbd * Real.sqrt dt := by
      linarith [hb_norm_sqrt, hd_norm_sqrt k, show Cbd * Real.sqrt dt =
        max B₁ B₂ * Real.sqrt T * Real.sqrt dt + Real.sqrt 2 * max S₁ S₂ * Real.sqrt dt by ring]
    have h0 : 0 ≤ ‖b‖ + ‖d k‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc (‖b‖ + ‖d k‖) ^ 2 ≤ (Cbd * Real.sqrt dt) ^ 2 := by nlinarith
      _ = Cbd ^ 2 * (Real.sqrt dt ^ 2) := by ring
      _ = Cbd ^ 2 * dt := by rw [Real.sq_sqrt hdt_pos.le]
  have hterm_diff : ∀ k : Fin 4, |T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)| ≤
      3 * M₃ * max B₁ B₂ * Cbd ^ 2 * dt ^ 2 := fun k ↦ by
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
    have hsq0 : 0 ≤ (‖b‖ + ‖d k‖) ^ 2 := sq_nonneg _
    have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans hT3
    have h3Tb : 3 * ‖T3‖ * ‖b‖ ≤ 3 * M₃ * (max B₁ B₂ * dt) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hT3 (by norm_num)) hb_norm_dt hb0 (by positivity)
    calc |T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)|
        ≤ 3 * ‖T3‖ * ‖b‖ * (‖b‖ + ‖d k‖) ^ 2 := norm_trilinear_add_sub_le T3 b (d k)
      _ ≤ (3 * M₃ * (max B₁ B₂ * dt)) * (Cbd ^ 2 * dt) :=
          mul_le_mul h3Tb (hbd_sq k) hsq0 (by positivity)
      _ = 3 * M₃ * max B₁ B₂ * Cbd ^ 2 * dt ^ 2 := by ring
  rw [hsum_diff, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 6 : ℝ) * |∑ k : Fin 4, (T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k))|
      ≤ (1 / 6 : ℝ) * ∑ k : Fin 4, |T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 6 : ℝ) * ∑ _k : Fin 4, (3 * M₃ * max B₁ B₂ * Cbd ^ 2 * dt ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_diff k) (by norm_num)
    _ = 4 * (M₃ / 2 * max B₁ B₂ * Cbd ^ 2) * dt ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Local `O(Δt^2)` quadrature consistency for a `C⁴` backward PDE solution `f` at any
interior point `(x, y) ∈ g.rectOmega` and time `t` with `0 ≤ t` and `t + g.dt ≤ g.T`. -/
theorem uniformPointwiseQuadrature_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ M₄ S₁ S₂ B₁ B₂ : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hb₄ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₄)
    {x y t : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T) :
    |uniformPointwiseQuadrature g L f x y t - f x y t| ≤
      uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
  have hp0 : (x, y, t) ∈ g.spaceTimeBox := by
    rw [SpaceTimeGrid.mem_spaceTimeBox_iff]
    exact ⟨Ioo_subset_Icc_self hxy.1, Ioo_subset_Icc_self hxy.2,
      ⟨ht0, by linarith [g.dt_pos]⟩⟩
  obtain ⟨hσ₁0, hσ₂0, hρ, hr0⟩ := hL_adm _ hp0
  obtain ⟨hσ₁S, hσ₂S, hb₁B, hb₂B⟩ := hL_bnd _ hp0
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp0)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hb₃ _ hp0)
  have hM₄ : 0 ≤ M₄ := (norm_nonneg _).trans (hb₄ _ hp0)
  have hS₁ : 0 ≤ S₁ := hσ₁0.trans hσ₁S
  have hS₂ : 0 ≤ S₂ := hσ₂0.trans hσ₂S
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁B
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans hb₂B
  have hdt_pos : 0 < g.dt := g.dt_pos
  have hdt_T : g.dt ≤ g.T := g.dt_le_T
  have hdt_sqrt : g.dt ≤ Real.sqrt g.T * Real.sqrt g.dt := by
    calc
      g.dt = Real.sqrt g.dt * Real.sqrt g.dt := (Real.mul_self_sqrt hdt_pos.le).symm
      _ ≤ Real.sqrt g.T * Real.sqrt g.dt :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdt_T) (Real.sqrt_nonneg _)
  set tauHat := uniformStopInc g L x y t
  have htau0 : 0 ≤ tauHat := uniformStopInc_nonneg g L x y t
  have htau_le : tauHat ≤ g.dt := uniformStopInc_le_dt g L x y t
  have hc := inv_four_one_add_nonneg_le hr0 htau0
  have hpde : parabolicDifferentialOp L f x y t = 0 :=
    hf_pde x y t hxy ⟨ht0, by linarith⟩
  set b₁ := L.b₁ x y t
  set b₂ := L.b₂ x y t
  set σ₁ := L.σ₁ x y t
  set σ₂ := L.σ₂ x y t
  set ρ := L.ρ x y t
  set r := L.r x y t
  set dX : Fin 4 → ℝ := fun k ↦ branchDispX σ₁ ρ tauHat k
  set dY : Fin 4 → ℝ := fun k ↦ branchDispY σ₂ ρ tauHat k
  set dx : Fin 4 → ℝ := fun k ↦ b₁ * tauHat + dX k
  set dy : Fin 4 → ℝ := fun k ↦ b₂ * tauHat + dY k
  set Cx := B₁ * Real.sqrt g.T + Real.sqrt 2 * S₁
  set Cy := B₂ * Real.sqrt g.T + Real.sqrt 2 * S₂
  set Cxy := max Cx Cy
  have hdx_bnd : ∀ k, |dx k| ≤ Cx * Real.sqrt g.dt := fun k ↦ by
    have h1 : |b₁ * tauHat| ≤ B₁ * Real.sqrt g.T * Real.sqrt g.dt := by
      rw [abs_mul, abs_of_nonneg htau0]
      exact (mul_le_mul hb₁B htau_le htau0 hB₁).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdt_sqrt hB₁)
    have hdX : |dX k| ≤ Real.sqrt 2 * S₁ * Real.sqrt g.dt := by
      have ha := abs_branchDispX_le σ₁ ρ tauHat k
      have h2 : |σ₁| ≤ S₁ := by rwa [abs_of_nonneg hσ₁0]
      have h3 : Real.sqrt tauHat ≤ Real.sqrt g.dt := Real.sqrt_le_sqrt htau_le
      exact ha.trans (by gcongr)
    have hCx : Cx * Real.sqrt g.dt =
        B₁ * Real.sqrt g.T * Real.sqrt g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt := by ring
    linarith [abs_add_le (b₁ * tauHat) (dX k)]
  have hdy_bnd : ∀ k, |dy k| ≤ Cy * Real.sqrt g.dt := fun k ↦ by
    have h1 : |b₂ * tauHat| ≤ B₂ * Real.sqrt g.T * Real.sqrt g.dt := by
      rw [abs_mul, abs_of_nonneg htau0]
      exact (mul_le_mul hb₂B htau_le htau0 hB₂).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdt_sqrt hB₂)
    have hdY : |dY k| ≤ Real.sqrt 2 * S₂ * Real.sqrt g.dt := by
      have ha := abs_branchDispY_le σ₂ ρ tauHat k
      have h2 : |σ₂| ≤ S₂ := by rwa [abs_of_nonneg hσ₂0]
      have h3 : Real.sqrt tauHat ≤ Real.sqrt g.dt := Real.sqrt_le_sqrt htau_le
      exact ha.trans (by gcongr)
    have hCy : Cy * Real.sqrt g.dt =
        B₂ * Real.sqrt g.T * Real.sqrt g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt := by ring
    linarith [abs_add_le (b₂ * tauHat) (dY k)]
  have hmax_xy : ∀ k, max |dx k| |dy k| ≤ Cxy * Real.sqrt g.dt := fun k ↦
    max_le ((hdx_bnd k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
      ((hdy_bnd k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  have hCxy_nn : 0 ≤ Cxy := by positivity
  have hxy_2 : ∀ k, (max |dx k| |dy k|) ^ 2 ≤ Cxy ^ 2 * g.dt := fun k ↦ by
    have h0 : 0 ≤ max |dx k| |dy k| := le_trans (abs_nonneg _) (le_max_left _ _)
    have hsq : (max |dx k| |dy k|) ^ 2 ≤ (Cxy * Real.sqrt g.dt) ^ 2 := by nlinarith [hmax_xy k]
    calc
      (max |dx k| |dy k|) ^ 2 ≤ Cxy ^ 2 * (Real.sqrt g.dt ^ 2) := by linarith
      _ = Cxy ^ 2 * g.dt := by rw [Real.sq_sqrt hdt_pos.le]
  have hxy_4 : ∀ k, (max |dx k| |dy k|) ^ 4 ≤ Cxy ^ 4 * g.dt ^ 2 := fun k ↦ by
    have h2 := hxy_2 k
    have h0 : 0 ≤ (max |dx k| |dy k|) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ Cxy ^ 2 * g.dt := by positivity
    calc
      (max |dx k| |dy k|) ^ 4 = ((max |dx k| |dy k|) ^ 2) ^ 2 := by ring
      _ ≤ (Cxy ^ 2 * g.dt) ^ 2 := by nlinarith
      _ = Cxy ^ 4 * g.dt ^ 2 := by ring
  have hbranchX_eq : ∀ k, uniformBranchX L x y t tauHat k = x + dx k := fun k ↦ by
    rw [uniformBranchX_def, branchX_def]; ring
  have hbranchY_eq : ∀ k, uniformBranchY L x y t tauHat k = y + dy k := fun k ↦ by
    rw [uniformBranchY_def, branchY_def]; ring
  have hseg_box : ∀ k, ∀ sx ∈ Icc (0 : ℝ) 1, ∀ st ∈ Icc (0 : ℝ) 1,
      (x + sx * dx k, y + sx * dy k, t + st * tauHat) ∈ g.spaceTimeBox := fun k sx hsx st hst ↦ by
    have hs := uniformBranch_segment_mem_spaceTimeBox g L hxy ht0 ht1 k hsx hst
    have hbx : uniformBranchX L x y t (uniformStopInc g L x y t) k - x = dx k := by
      change uniformBranchX L x y t tauHat k - x = dx k; rw [hbranchX_eq k]; ring
    have hby : uniformBranchY L x y t (uniformStopInc g L x y t) k - y = dy k := by
      change uniformBranchY L x y t tauHat k - y = dy k; rw [hbranchY_eq k]; ring
    simpa only [hbx, hby] using hs
  let g2 : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 t
  let gT : ℝ × ℝ → ℝ := fun q ↦ partialT f q.1 q.2 t
  let LT := fderiv ℝ gT (x, y)
  let T3 := iteratedFDeriv ℝ 3 g2 (x, y)
  let fk : Fin 4 → ℝ := fun k ↦ f (x + dx k) (y + dy k) (t + tauHat)
  let mainTerm : Fin 4 → ℝ := fun k ↦
    tauHat * partialT f x y t + dx k * partialX f x y t + dy k * partialY f x y t +
      dX k ^ 2 / 2 * partialXX f x y t + dX k * dY k * partialXY f x y t +
      dY k ^ 2 / 2 * partialYY f x y t - r * tauHat * f x y t
  let driftTimeTerm : Fin 4 → ℝ := fun k ↦ tauHat * LT (dx k, dy k)
  let driftQuadTerm : Fin 4 → ℝ := fun k ↦
    (dx k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t +
      (dx k * dy k - dX k * dY k) * partialXY f x y t +
      (dy k ^ 2 - dY k ^ 2) / 2 * partialYY f x y t
  let cubicTerm : Fin 4 → ℝ := fun k ↦ (1 / 6 : ℝ) * T3 (fun _ ↦ (dx k, dy k))
  let remTaylor : Fin 4 → ℝ := fun k ↦
    fk k - (f x y t + tauHat * partialT f x y t + tauHat * LT (dx k, dy k) +
      dx k * partialX f x y t + dy k * partialY f x y t +
      dx k ^ 2 / 2 * partialXX f x y t + dx k * dy k * partialXY f x y t +
      dy k ^ 2 / 2 * partialYY f x y t + (1 / 6 : ℝ) * T3 (fun _ ↦ (dx k, dy k)))
  have hsum_main : ∑ k : Fin 4, mainTerm k = 0 :=
    uniformQuad_mainTerm_sum_eq_zero L f htau0 hρ hpde
  have hLT_norm : ‖LT‖ ≤ M₂ := by
    change ‖fderiv ℝ gT (x, y)‖ ≤ M₂
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact norm_iteratedFDeriv_partialT_sliceXY_le (k := 1)
      ((hf_smooth _ hp0).of_le (by norm_num)) (hb₂ _ hp0)
  have hsum_driftTime : |∑ k : Fin 4, driftTimeTerm k| ≤ 4 * (M₂ * max B₁ B₂) * g.dt ^ 2 :=
    uniformQuad_driftTime_sum_le LT htau0 htau_le hLT_norm hb₁B hb₂B
  have hsmooth_0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) :=
    (hf_smooth _ hp0).of_le (by norm_num)
  have hsum_driftQuad :
      |∑ k : Fin 4, driftQuadTerm k| ≤ 4 * (M₂ * ((B₁ + B₂) ^ 2 / 2)) * g.dt ^ 2 :=
    uniformQuad_driftQuad_sum_le htau0 htau_le (abs_partialXX_le hsmooth_0 (hb₂ _ hp0))
      (abs_partialXY_le hsmooth_0 (hb₂ _ hp0)) (abs_partialYY_le hsmooth_0 (hb₂ _ hp0)) hb₁B hb₂B
  have hT3_norm : ‖T3‖ ≤ M₃ :=
    norm_iteratedFDeriv_sliceXY_le ((hf_smooth _ hp0).of_le (by norm_num)) (hb₃ _ hp0)
  have hsum_cubic : |∑ k : Fin 4, cubicTerm k| ≤ 4 * (M₃ / 2 * max B₁ B₂ *
        (max B₁ B₂ * Real.sqrt g.T + Real.sqrt 2 * max S₁ S₂) ^ 2) * g.dt ^ 2 :=
    uniformQuad_cubic_sum_le T3 htau0 htau_le hdt_pos hdt_sqrt hT3_norm
      hσ₁0 hσ₁S hσ₂0 hσ₂S hb₁B hb₂B
  have hrem_bnd : ∀ k : Fin 4, |remTaylor k| ≤
      (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2 := fun k ↦ by
    have hseg_1 : ∀ s ∈ Icc (0 : ℝ) 1, (x + dx k, y + dy k, t + s * tauHat) ∈ g.spaceTimeBox :=
      fun s hs ↦ by simpa using hseg_box k 1 ⟨zero_le_one, le_rfl⟩ s hs
    have hseg_0 : ∀ s ∈ Icc (0 : ℝ) 1, (x + s * dx k, y + s * dy k, t) ∈ g.spaceTimeBox :=
      fun s hs ↦ by simpa using hseg_box k s hs 0 ⟨le_rfl, zero_le_one⟩
    have hT := spacetime_taylor_order3_bound (f := f) (x := x) (y := y) (t := t)
      (dx := dx k) (dy := dy k) (dt := tauHat) (M₂ := M₂) (M₃ := M₃) (M₄ := M₄)
      (fun sx hsx st hst ↦ hf_smooth _ (hseg_box k sx hsx st hst)) (fun s hs ↦ hb₂ _ (hseg_1 s hs))
      (fun s hs ↦ norm_iteratedFDeriv_partialT_sliceXY_le (k := 2)
        ((hf_smooth _ (hseg_0 s hs)).of_le (by norm_num)) (hb₃ _ (hseg_0 s hs)))
      (fun s hs ↦ norm_iteratedFDeriv_sliceXY_le (hf_smooth _ (hseg_0 s hs)) (hb₄ _ (hseg_0 s hs)))
    change |remTaylor k| ≤ _ at hT
    have h2 : M₃ / 2 * |tauHat| * (max |dx k| |dy k|) ^ 2 ≤ M₃ / 2 * Cxy ^ 2 * g.dt ^ 2 := by
      rw [abs_of_nonneg htau0]
      calc
        M₃ / 2 * tauHat * (max |dx k| |dy k|) ^ 2 ≤ M₃ / 2 * g.dt * (Cxy ^ 2 * g.dt) := by
          gcongr; exact hxy_2 k
        _ = M₃ / 2 * Cxy ^ 2 * g.dt ^ 2 := by ring
    have htau_sq : tauHat ^ 2 ≤ g.dt ^ 2 := by nlinarith
    calc
      |remTaylor k| ≤ M₂ / 2 * tauHat ^ 2 + M₃ / 2 * |tauHat| * (max |dx k| |dy k|) ^ 2 +
          M₄ / 24 * (max |dx k| |dy k|) ^ 4 := hT
      _ ≤ M₂ / 2 * g.dt ^ 2 + M₃ / 2 * Cxy ^ 2 * g.dt ^ 2 + M₄ / 24 * (Cxy ^ 4 * g.dt ^ 2) := by
          gcongr; exact hxy_4 k
      _ = (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2 := by ring
  have hsum_rem : |∑ k : Fin 4, remTaylor k| ≤
      4 * (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2 := by
    calc
      |∑ k : Fin 4, remTaylor k| ≤ ∑ k : Fin 4, |remTaylor k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 4, ((M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hrem_bnd k
      _ = 4 * (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsplit_eq : uniformPointwiseQuadrature g L f x y t - f x y t =
      (4 * (1 + r * tauHat))⁻¹ *
        (∑ k : Fin 4, mainTerm k + ∑ k : Fin 4, driftTimeTerm k +
          ∑ k : Fin 4, driftQuadTerm k + ∑ k : Fin 4, cubicTerm k +
          ∑ k : Fin 4, remTaylor k) := by
    have hfk_split : ∀ k : Fin 4, fk k - f x y t - r * tauHat * f x y t =
        mainTerm k + driftTimeTerm k + driftQuadTerm k + cubicTerm k + remTaylor k := fun k ↦ by
      simp only [mainTerm, driftTimeTerm, driftQuadTerm, cubicTerm, remTaylor]; ring
    have hden : 0 < 1 + r * tauHat := by linarith [mul_nonneg hr0 htau0]
    have hquad_eq : uniformPointwiseQuadrature g L f x y t - f x y t =
        (4 * (1 + r * tauHat))⁻¹ * ∑ k : Fin 4, (fk k - f x y t - r * tauHat * f x y t) := by
      rw [uniformPointwiseQuadrature_def]
      have hsum_f : (∑ k : Fin 4, f (uniformBranchX L x y t tauHat k)
          (uniformBranchY L x y t tauHat k) (t + tauHat)) = ∑ k : Fin 4, fk k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hbranchX_eq k, hbranchY_eq k]
      change (4 * (1 + r * tauHat))⁻¹ * _ - f x y t = _
      rw [hsum_f, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hden.ne']; ring
    rw [hquad_eq]; simp_rw [hfk_split, Finset.sum_add_distrib]
  rw [hsplit_eq, hsum_main, zero_add, abs_mul, abs_of_nonneg hc.1]
  have hsum_abs :
      |∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k +
          ∑ k : Fin 4, cubicTerm k + ∑ k : Fin 4, remTaylor k| ≤
        4 * uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
    have htri4 : |∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k +
        ∑ k : Fin 4, cubicTerm k + ∑ k : Fin 4, remTaylor k| ≤
        |∑ k : Fin 4, driftTimeTerm k| + |∑ k : Fin 4, driftQuadTerm k| +
        |∑ k : Fin 4, cubicTerm k| + |∑ k : Fin 4, remTaylor k| := by
      linarith [abs_add_le (∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k +
            ∑ k : Fin 4, cubicTerm k) (∑ k : Fin 4, remTaylor k),
        abs_add_le (∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k)
          (∑ k : Fin 4, cubicTerm k),
        abs_add_le (∑ k : Fin 4, driftTimeTerm k) (∑ k : Fin 4, driftQuadTerm k)]
    refine htri4.trans ?_; rw [uniformQuadConst_def]
    linarith [hsum_driftTime, hsum_driftQuad, hsum_cubic, hsum_rem]
  exact (mul_le_mul hc.2 hsum_abs (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-! ### 2. One-Step Error Recurrence and Global `O(Δt)` Convergence -/

/-- One-step error constant combining `O(Δt^2)` quadrature consistency and space-time trilinear
interpolation error under `Δt = h₁ = h₂`. -/
noncomputable def uniformStepConst (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) : ℝ :=
  uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T + 3 / 8 * M₂

/-- Definitional expansion of `uniformStepConst`. -/
theorem uniformStepConst_def (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) :
    uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T =
      uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T + 3 / 8 * M₂ :=
  rfl

/-- Nonnegativity of `uniformStepConst` when derivative and drift bounds are nonnegative. -/
theorem uniformStepConst_nonneg {M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hB₁ : 0 ≤ B₁) :
    0 ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T := by
  rw [uniformStepConst_def]
  have hq := uniformQuadConst_nonneg (S₁ := S₁) (S₂ := S₂) (B₂ := B₂) (T := T)
    hM₂ hM₃ hM₄ hB₁
  positivity

/-- Single-step `L^∞` error recurrence for `uniformStopStep` under `g.dt = g.h₁ = g.h₂`:
`‖e^n‖_∞ ≤ ‖e^{n+1}‖_∞ + 4 * C_step * Δt^2`. -/
theorem uniformStopStep_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ M₄ S₁ S₂ B₁ B₂ : ℝ}
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hb₄ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₄)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      phiBdy x y t = f x y t)
    {n : ℕ} (hn : n < g.N) :
    let uCurr := uniformStopStep g L phiBdy uNext n
    let eCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ uCurr i j - f (g.xNode i) (g.yNode j) (g.tNode n)
    let eNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ uNext i j - f (g.xNode i) (g.yNode j) (g.tNode (n + 1))
    gridSupNorm g eCurr ≤
      gridSupNorm g eNext + 4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
  classical
  intro uCurr eCurr eNext
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox := by
    rw [SpaceTimeGrid.mem_spaceTimeBox_iff]
    exact ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp_base)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hb₃ _ hp_base)
  have hM₄ : 0 ≤ M₄ := (norm_nonneg _).trans (hb₄ _ hp_base)
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hL_bnd _ hp_base).2.2.1
  have hCstep_nn : 0 ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T :=
    uniformStepConst_nonneg hM₂ hM₃ hM₄ hB₁
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1) ↦ |eCurr p.1 p.2|)
  rw [← gridSupNorm_def] at hp₀
  obtain ⟨hint, hbdy_eq⟩ := uniformStopStep_eq_symmetric g L hL_adm phiBdy uNext hn.le
  by_cases hInt : uniformIsInteriorIdx g p₀
  · have hrect : (g.xNode p₀.1, g.yNode p₀.2) ∈ g.rectOmega :=
      (uniformIsInteriorIdx_iff_mem_rectOmega g p₀).mp hInt
    have htn0 : 0 ≤ g.tNode n := (g.tNode_mem_Icc hn.le).1
    have htn_add : g.tNode n + g.dt ≤ g.T := g.tNode_add_dt_le hn
    have hbox : (g.xNode p₀.1, g.yNode p₀.2, g.tNode n) ∈ g.spaceTimeBox := by
      rw [SpaceTimeGrid.mem_spaceTimeBox_iff]
      exact ⟨Ioo_subset_Icc_self hrect.1, Ioo_subset_Icc_self hrect.2,
        g.tNode_mem_Icc hn.le⟩
    have hr : 0 ≤ L.r (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) := (hL_adm _ hbox).2.2.2
    set xp := g.xNode p₀.1
    set yp := g.yNode p₀.2
    set tn := g.tNode n
    set tauHat := uniformStopInc g L xp yp tn
    set alpha := (g.dt - tauHat) / g.dt
    set c := (4 * (1 + L.r xp yp tn * tauHat))⁻¹
    have htau0 : 0 ≤ tauHat := uniformStopInc_nonneg g L xp yp tn
    have htaudt : tauHat ≤ g.dt := uniformStopInc_le_dt g L xp yp tn
    have halpha : alpha ∈ Icc (0 : ℝ) 1 := uniformStopInc_alpha_mem_Icc g L xp yp tn
    have hc := inv_four_one_add_nonneg_le hr htau0
    have htau_icc : tn + tauHat ∈ Icc (0 : ℝ) g.T := ⟨by linarith, by linarith⟩
    have htau_step : tn + tauHat ∈ Icc (g.tNode n) (g.tNode (n + 1)) :=
      ⟨by simp [tn, htau0], by simp only [tn]; rw [g.tNode_succ]; linarith⟩
    let xk : Fin 4 → ℝ := fun k ↦ uniformBranchX L xp yp tn tauHat k
    let yk : Fin 4 → ℝ := fun k ↦ uniformBranchY L xp yp tn tauHat k
    let fCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode n)
    let fNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode (n + 1))
    let I1 : ℝ := uniformPointwiseQuadrature g L f xp yp tn - f xp yp tn
    let I2 : ℝ := c * ∑ k : Fin 4,
      if (xk k, yk k) ∈ g.rectOmega then
        trilinearInterp g eCurr eNext alpha (xk k) (yk k)
      else 0
    let I3 : ℝ := c * ∑ k : Fin 4,
      if (xk k, yk k) ∈ g.rectOmega then
        trilinearInterp g fCurr fNext alpha (xk k) (yk k) - f (xk k) (yk k) (tn + tauHat)
      else 0
    have hdecomp : eCurr p₀.1 p₀.2 = I1 + I2 + I3 := by
      have heq := hint p₀.1 p₀.2 hInt
      change uCurr p₀.1 p₀.2 = c * ∑ k : Fin 4,
        uniformEvalU g phiBdy uCurr uNext tn tauHat (xk k) (yk k) at heq
      have hterm_eq : ∀ k : Fin 4,
          uniformEvalU g phiBdy uCurr uNext tn tauHat (xk k) (yk k) -
            f (xk k) (yk k) (tn + tauHat) =
          (if (xk k, yk k) ∈ g.rectOmega then
            trilinearInterp g eCurr eNext alpha (xk k) (yk k)
          else 0) +
          (if (xk k, yk k) ∈ g.rectOmega then
            trilinearInterp g fCurr fNext alpha (xk k) (yk k) - f (xk k) (yk k) (tn + tauHat)
          else 0) := by
        intro k
        rw [uniformEvalU_def]
        by_cases hk : (xk k, yk k) ∈ g.rectOmega
        · simp only [hk, ite_true]
          have hsub : trilinearInterp g uCurr uNext alpha (xk k) (yk k) -
              trilinearInterp g fCurr fNext alpha (xk k) (yk k) =
              trilinearInterp g eCurr eNext alpha (xk k) (yk k) :=
            (trilinearInterp_sub g uCurr uNext fCurr fNext alpha (xk k) (yk k)).symm
          change trilinearInterp g uCurr uNext alpha (xk k) (yk k) -
            f (xk k) (yk k) (tn + tauHat) = _
          linarith
        · simp only [hk, ite_false, add_zero]
          have hcl := branch_mem_closedOmega_at_uniformStopInc g L hrect tn k
          have hbe : phiBdy (xk k) (yk k) (tn + tauHat) = f (xk k) (yk k) (tn + tauHat) :=
            hbdy _ _ _ ⟨hcl, hk⟩ htau_icc
          rw [hbe, sub_self]
      have hquad_eq : I1 = c * (∑ k : Fin 4, f (xk k) (yk k) (tn + tauHat)) - f xp yp tn := by
        rw [show I1 = uniformPointwiseQuadrature g L f xp yp tn - f xp yp tn from rfl,
          uniformPointwiseQuadrature_def]
      calc
        eCurr p₀.1 p₀.2 = uCurr p₀.1 p₀.2 - f xp yp tn := rfl
        _ = (c * ∑ k : Fin 4, f (xk k) (yk k) (tn + tauHat) - f xp yp tn) +
              c * ∑ k : Fin 4,
                (uniformEvalU g phiBdy uCurr uNext tn tauHat (xk k) (yk k) -
                  f (xk k) (yk k) (tn + tauHat)) := by
            rw [heq, Finset.sum_sub_distrib]; ring
        _ = I1 + (I2 + I3) := by
            rw [← hquad_eq]
            congr 1
            simp_rw [hterm_eq, Finset.sum_add_distrib, mul_add]
            rfl
        _ = I1 + I2 + I3 := by ring
    have hI1 : |I1| ≤ uniformQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 :=
      uniformPointwiseQuadrature_sub_le g L hL_adm hL_bnd hf_smooth hf_pde hb₂ hb₃ hb₄
        hrect htn0 htn_add
    have hI3 : |I3| ≤ 3 / 8 * M₂ * g.dt ^ 2 := by
      have ht_icc : ∀ t' ∈ Icc (g.tNode n) (g.tNode (n + 1)), t' ∈ Icc (0 : ℝ) g.T := fun t' ht' ↦
        ⟨(g.tNode_mem_Icc hn.le).1.trans ht'.1, ht'.2.trans (g.tNode_mem_Icc hn).2⟩
      have hbox_mem : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Icc g.y₀ g.yₘ₂,
          ∀ t' ∈ Icc (g.tNode n) (g.tNode (n + 1)), (x', y', t') ∈ g.spaceTimeBox :=
        fun x' hx' y' hy' t' ht' ↦
          (SpaceTimeGrid.mem_spaceTimeBox_iff g _).mpr ⟨hx', hy', ht_icc t' ht'⟩
      have hf_x : ∀ t' ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ y' ∈ Icc g.y₀ g.yₘ₂,
          ∀ x' ∈ Icc g.x₀ g.xₘ₁, ContDiffAt ℝ 2 (fun u ↦ f u y' t') x' := fun t' ht' y' hy' x' hx' ↦
        ((hf_smooth _ (hbox_mem x' hx' y' hy' t' ht')).of_le (by norm_num)).comp x'
          (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
      have hf_y : ∀ t' ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ x' ∈ Icc g.x₀ g.xₘ₁,
          ∀ y' ∈ Icc g.y₀ g.yₘ₂, ContDiffAt ℝ 2 (fun v ↦ f x' v t') y' := fun t' ht' x' hx' y' hy' ↦
        ((hf_smooth _ (hbox_mem x' hx' y' hy' t' ht')).of_le (by norm_num)).comp y'
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
      have hf_t : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Icc g.y₀ g.yₘ₂,
          ∀ s' ∈ Icc (g.tNode n) (g.tNode (n + 1)), ContDiffAt ℝ 2 (fun s'' ↦ f x' y' s'') s' :=
        fun x' hx' y' hy' s' hs' ↦ ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) s'
          ((hf_smooth _ (hbox_mem x' hx' y' hy' s' hs')).of_le (by norm_num))
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      have hb_xx : ∀ t' ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ y' ∈ Icc g.y₀ g.yₘ₂,
          ∀ x' ∈ Ioo g.x₀ g.xₘ₁, |iteratedDeriv 2 (fun u ↦ f u y' t') x'| ≤ M₂ :=
        fun t' ht' y' hy' x' hx' ↦ by
          rw [iteratedDeriv_two_sliceX]
          have hb := hbox_mem x' (Ioo_subset_Icc_self hx') y' hy' t' ht'
          exact abs_partialXX_le ((hf_smooth _ hb).of_le (by norm_num)) (hb₂ _ hb)
      have hb_yy : ∀ t' ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ x' ∈ Icc g.x₀ g.xₘ₁,
          ∀ y' ∈ Ioo g.y₀ g.yₘ₂, |iteratedDeriv 2 (fun v ↦ f x' v t') y'| ≤ M₂ :=
        fun t' ht' x' hx' y' hy' ↦ by
          rw [iteratedDeriv_two_sliceY]
          have hb := hbox_mem x' hx' y' (Ioo_subset_Icc_self hy') t' ht'
          exact abs_partialYY_le ((hf_smooth _ hb).of_le (by norm_num)) (hb₂ _ hb)
      have hb_tt : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Icc g.y₀ g.yₘ₂,
          ∀ s' ∈ Ioo (g.tNode n) (g.tNode (n + 1)),
            |iteratedDeriv 2 (fun s'' ↦ f x' y' s'') s'| ≤ M₂ := fun x' hx' y' hy' s' hs' ↦
        let hb := hbox_mem x' hx' y' hy' s' (Ioo_subset_Icc_self hs')
        abs_iteratedDeriv_two_sliceT_le ((hf_smooth _ hb).of_le (by norm_num)) (hb₂ _ hb)
      have hterm3 : ∀ k : Fin 4,
          |if (xk k, yk k) ∈ g.rectOmega then
            trilinearInterp g fCurr fNext alpha (xk k) (yk k) - f (xk k) (yk k) (tn + tauHat)
          else 0| ≤ 3 / 8 * M₂ * g.dt ^ 2 := fun k ↦ by
        by_cases hk : (xk k, yk k) ∈ g.rectOmega
        · simp only [hk, ite_true]
          have herr := abs_trilinearInterp_sub_le_of_bounds g htau_step hM₂ hM₂ hM₂
            hf_x hf_y hf_t hb_xx hb_yy hb_tt (Ioo_subset_Icc_self hk.1) (Ioo_subset_Icc_self hk.2)
          have hα_eq : (g.tNode (n + 1) - (tn + tauHat)) / g.dt = alpha := by
            simp only [alpha, tn]; rw [g.tNode_succ]; ring
          rw [hα_eq] at herr
          refine herr.trans ?_; rw [← hgrid₁, ← hgrid₂]; linarith
        · simp only [hk, ite_false, abs_zero]; positivity
      rw [show I3 = c * _ from rfl, abs_mul, abs_of_nonneg hc.1]
      calc
        c * |∑ k : Fin 4, _|
            ≤ (1 / 4 : ℝ) * ∑ k : Fin 4, |_| :=
              mul_le_mul hc.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * ∑ _k : Fin 4, (3 / 8 * M₂ * g.dt ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm3 k) (by norm_num)
        _ = 3 / 8 * M₂ * g.dt ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hI13 : |I1| + |I3| ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
      rw [uniformStepConst_def]; linarith
    have he_bnd : gridSupNorm g eCurr ≤ |I1| + |I2| + |I3| := by
      rw [hp₀, hdecomp]; linarith [abs_add_le (I1 + I2) I3, abs_add_le I1 I2]
    by_cases hlt : tauHat < g.dt
    · obtain ⟨k₀, hk₀⟩ := exists_branch_not_mem_rectOmega_of_uniformStopInc_lt g L hlt
      let s : Finset (Fin 4) := Finset.univ.filter fun k : Fin 4 ↦ (xk k, yk k) ∈ g.rectOmega
      have hcard_le : s.card ≤ 3 := by
        have hss : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hu ↦
          hk₀ (Finset.mem_filter.mp (by rw [hu]; exact Finset.mem_univ k₀ : k₀ ∈ s)).2
        have hlt_card := Finset.card_lt_card hss
        simp only [Finset.card_univ, Fintype.card_fin] at hlt_card; omega
      have hsum2_eq :
          (∑ k : Fin 4, if (xk k, yk k) ∈ g.rectOmega then
              trilinearInterp g eCurr eNext alpha (xk k) (yk k) else 0) =
            ∑ k ∈ s, trilinearInterp g eCurr eNext alpha (xk k) (yk k) := by
        rw [← Finset.sum_filter]
      have hI2 : |I2| ≤ (3 / 4 : ℝ) * alpha * gridSupNorm g eCurr +
          (3 / 4 : ℝ) * (1 - alpha) * gridSupNorm g eNext := by
        have htri2_nn : 0 ≤ alpha * gridSupNorm g eCurr + (1 - alpha) * gridSupNorm g eNext :=
          add_nonneg (mul_nonneg halpha.1 (gridSupNorm_nonneg g eCurr))
            (mul_nonneg (sub_nonneg.mpr halpha.2) (gridSupNorm_nonneg g eNext))
        rw [show I2 = c * _ from rfl, hsum2_eq, abs_mul, abs_of_nonneg hc.1]
        have hsc : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard_le
        have hsum_s : ∑ k ∈ s, |trilinearInterp g eCurr eNext alpha (xk k) (yk k)| ≤
            3 * (alpha * gridSupNorm g eCurr + (1 - alpha) * gridSupNorm g eNext) :=
          (Finset.sum_le_sum fun k _ ↦ abs_trilinearInterp_le g eCurr eNext halpha _ _).trans
            (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hsc htri2_nn)
        calc
          c * |∑ k ∈ s, trilinearInterp g eCurr eNext alpha (xk k) (yk k)|
              ≤ (1 / 4 : ℝ) * ∑ k ∈ s, |trilinearInterp g eCurr eNext alpha (xk k) (yk k)| :=
                mul_le_mul hc.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
          _ ≤ (1 / 4 : ℝ) *
                (3 * (alpha * gridSupNorm g eCurr + (1 - alpha) * gridSupNorm g eNext)) :=
                mul_le_mul_of_nonneg_left hsum_s (by norm_num)
          _ = (3 / 4 : ℝ) * alpha * gridSupNorm g eCurr +
                (3 / 4 : ℝ) * (1 - alpha) * gridSupNorm g eNext := by ring
      have hcoef_pos : (0 : ℝ) < 1 - (3 / 4 : ℝ) * alpha := by nlinarith [halpha.1, halpha.2]
      have hnext_le : (3 / 4 : ℝ) * (1 - alpha) * gridSupNorm g eNext ≤
          (1 - (3 / 4 : ℝ) * alpha) * gridSupNorm g eNext :=
        mul_le_mul_of_nonneg_right (by linarith) (gridSupNorm_nonneg g eNext)
      have hrem_le : uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 ≤
          (1 - (3 / 4 : ℝ) * alpha) *
            (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2) := by
        have h1 : 1 ≤ (1 - (3 / 4 : ℝ) * alpha) * 4 := by nlinarith [halpha.1, halpha.2]
        nlinarith [show 0 ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 by positivity]
      exact le_of_mul_le_mul_left (by linarith : (1 - (3 / 4 : ℝ) * alpha) * gridSupNorm g eCurr ≤
        (1 - (3 / 4 : ℝ) * alpha) *
          (gridSupNorm g eNext + 4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2))
        hcoef_pos
    · have ha0 : alpha = 0 := by simp [alpha, le_antisymm htaudt (le_of_not_gt hlt)]
      have hterm2 : ∀ k : Fin 4,
          |if (xk k, yk k) ∈ g.rectOmega then
            trilinearInterp g eCurr eNext alpha (xk k) (yk k)
          else 0| ≤ gridSupNorm g eNext := fun k ↦ by
        by_cases hk : (xk k, yk k) ∈ g.rectOmega
        · simp only [hk, ite_true]
          simpa [ha0] using abs_trilinearInterp_le g eCurr eNext halpha (xk k) (yk k)
        · simp only [hk, ite_false, abs_zero]; exact gridSupNorm_nonneg g eNext
      have hI2 : |I2| ≤ gridSupNorm g eNext := by
        rw [show I2 = c * _ from rfl, abs_mul, abs_of_nonneg hc.1]
        have hs4 : ∑ k : Fin 4, |if (xk k, yk k) ∈ g.rectOmega then
            trilinearInterp g eCurr eNext alpha (xk k) (yk k) else 0| ≤ 4 * gridSupNorm g eNext :=
          (Finset.sum_le_sum fun k _ ↦ hterm2 k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
        exact (mul_le_mul hc.2 ((Finset.abs_sum_le_sum_abs _ _).trans hs4)
          (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have h0 : 0 ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by positivity
      linarith
  · have hcl := gridNode_mem_closedOmega g p₀
    have hout : (g.xNode p₀.1, g.yNode p₀.2) ∉ g.rectOmega := fun h ↦
      hInt ((uniformIsInteriorIdx_iff_mem_rectOmega g p₀).mpr h)
    have h0 := hbdy_eq p₀.1 p₀.2 hInt
    change uCurr p₀.1 p₀.2 = phiBdy (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) at h0
    have hbe : phiBdy (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) =
        f (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) :=
      hbdy _ _ _ ⟨hcl, hout⟩ (g.tNode_mem_Icc hn.le)
    have he0 : eCurr p₀.1 p₀.2 = 0 := by
      change uCurr p₀.1 p₀.2 - f (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) = 0
      rw [h0, hbe, sub_self]
    rw [hp₀, he0, abs_zero]
    have hnn1 : 0 ≤ gridSupNorm g eNext := gridSupNorm_nonneg g eNext
    have hnn2 : 0 ≤ 4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by positivity
    linarith

/-- Explicit global `O(Δt)` error bound for `uniformStopScheme` across all time levels
`n ≤ g.N` under `g.dt = g.h₁ = g.h₂`: `‖e^n‖_∞ ≤ 4 * g.T * C_step * g.dt`. -/
theorem uniformStopScheme_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ M₄ S₁ S₂ B₁ B₂ : ℝ}
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hb₄ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₄)
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → phiInit x y = f x y g.T)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      phiBdy x y t = f x y t) :
    ∀ n ≤ g.N,
      gridSupNorm g (fun i j ↦ uniformStopScheme g L phiInit phiBdy n i j -
          f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
        4 * g.T * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt := by
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox := by
    rw [SpaceTimeGrid.mem_spaceTimeBox_iff]
    exact ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hCstep_nn : 0 ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T :=
    uniformStepConst_nonneg ((norm_nonneg _).trans (hb₂ _ hp_base))
      ((norm_nonneg _).trans (hb₃ _ hp_base)) ((norm_nonneg _).trans (hb₄ _ hp_base))
      ((abs_nonneg _).trans (hL_bnd _ hp_base).2.2.1)
  have hrev : ∀ k ≤ g.N,
      gridSupNorm g (fun i j ↦ uniformStopSchemeRev g L phiInit phiBdy k i j -
          f (g.xNode i) (g.yNode j) (g.tNode (g.N - k))) ≤
        (k : ℝ) * (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, g.tNode_N]
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      change |phiInit (g.xNode i) (g.yNode j) - f (g.xNode i) (g.yNode j) g.T| ≤ 0
      rw [hinit _ _ (gridNode_mem_closedOmega g (i, j)), sub_self, abs_zero]
    | succ k ih =>
      intro hk
      have hlt : g.N - (k + 1) < g.N := by omega
      have hsucc : g.N - (k + 1) + 1 = g.N - k := by omega
      have hrec := uniformStopStep_error_le g L phiBdy
        (uniformStopSchemeRev g L phiInit phiBdy k) hgrid₁ hgrid₂ hL_adm hL_bnd hf_smooth hf_pde
        hb₂ hb₃ hb₄ hbdy hlt
      simp only [hsucc] at hrec
      have hprev := ih (Nat.le_of_succ_le hk)
      change gridSupNorm g (fun i j ↦
          uniformStopStep g L phiBdy (uniformStopSchemeRev g L phiInit phiBdy k)
            (g.N - (k + 1)) i j -
            f (g.xNode i) (g.yNode j) (g.tNode (g.N - (k + 1)))) ≤ _
      calc
        _ ≤ (k : ℝ) * (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2) +
              4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2) := by
              push_cast; ring
  intro n hn
  have hle : g.N - n ≤ g.N := Nat.sub_le _ _
  have hsub : g.N - (g.N - n) = n := by omega
  have hbnd := hrev (g.N - n) hle
  rw [hsub] at hbnd
  have hm_dt : ((g.N - n : ℕ) : ℝ) * g.dt ≤ g.T := by
    have hcast : ((g.N - n : ℕ) : ℝ) ≤ g.N := Nat.cast_le.mpr hle
    calc
      ((g.N - n : ℕ) : ℝ) * g.dt ≤ (g.N : ℝ) * g.dt :=
        mul_le_mul_of_nonneg_right hcast g.dt_pos.le
      _ = g.T := g.tNode_N
  have hnn : 0 ≤ 4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt :=
    mul_nonneg (mul_nonneg (by norm_num) hCstep_nn) g.dt_pos.le
  refine hbnd.trans ?_
  calc
    ((g.N - n : ℕ) : ℝ) * (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2)
        = (((g.N - n : ℕ) : ℝ) * g.dt) *
            (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt) := by ring
    _ ≤ g.T * (4 * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt) :=
          mul_le_mul_of_nonneg_right hm_dt hnn
    _ = 4 * g.T * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt := by ring

/-- Mesh-independent global `O(Δt)` convergence of the uniform stopping-time scheme on
`(x₀, xₘ₁) × (y₀, yₘ₂) × [0, T]` for a `C⁴` backward PDE solution `f` and continuous admissible
coefficients under `Δt = h₁ = h₂`. -/
theorem theorem2_uniform_convergence {x₀ xₘ₁ y₀ yₘ₂ T : ℝ}
    (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂) (hT : 0 < T)
    (L : ParabolicOperator) (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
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
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hf_smooth : ∀ p ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T),
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) T f)
    (hinit : ∀ x y, (x, y) ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) → phiInit x y = f x y T)
    (hbdy : ∀ x y t, (x, y) ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) \ (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) →
      t ∈ Icc (0 : ℝ) T → phiBdy x y t = f x y t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SpaceTimeGrid),
      g.x₀ = x₀ → g.xₘ₁ = xₘ₁ → g.y₀ = y₀ → g.yₘ₂ = yₘ₂ → g.T = T →
      g.dt = g.h₁ → g.dt = g.h₂ →
      ∀ n ≤ g.N,
        gridSupNorm g (fun i j ↦ uniformStopScheme g L phiInit phiBdy n i j -
            f (g.xNode i) (g.yNode j) (g.tNode n)) ≤ C * g.dt := by
  set box : Set (ℝ × ℝ × ℝ) := Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T
  have hbox_cmp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let u3 : ℝ × ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have hcont_f : ∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ContinuousOn (iteratedFDeriv ℝ k u3) box := fun k hk p hp ↦
    ((hf_smooth p hp).continuousAt_iteratedFDeriv (by fin_cases hk <;> norm_num)).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hbox_cmp.exists_bound_of_continuousOn (hcont_f 2 (by simp))
  obtain ⟨M₃, hM₃⟩ := hbox_cmp.exists_bound_of_continuousOn (hcont_f 3 (by simp))
  obtain ⟨M₄, hM₄⟩ := hbox_cmp.exists_bound_of_continuousOn (hcont_f 4 (by simp))
  obtain ⟨S₁, hS₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.1
  obtain ⟨S₂, hS₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.1
  obtain ⟨B₁, hB₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.1
  obtain ⟨B₂, hB₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.2
  have hp_base : (x₀, y₀, (0 : ℝ)) ∈ box := ⟨⟨le_rfl, hx.le⟩, ⟨le_rfl, hy.le⟩, ⟨le_rfl, hT.le⟩⟩
  have hCstep_nn : 0 ≤ uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T :=
    uniformStepConst_nonneg ((norm_nonneg _).trans (hM₂ _ hp_base))
      ((norm_nonneg _).trans (hM₃ _ hp_base)) ((norm_nonneg _).trans (hM₄ _ hp_base))
      ((norm_nonneg _).trans (hB₁ _ hp_base))
  set C := 4 * T * uniformStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T + 1
  refine ⟨C, by positivity, ?_⟩
  intro g hg_x₀ hg_xₘ₁ hg_y₀ hg_yₘ₂ hg_T hgrid₁ hgrid₂ n hn
  have hbox_eq : g.spaceTimeBox = box := by
    rw [SpaceTimeGrid.spaceTimeBox_def]; simp only [box, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂, hg_T]
  have hrect_eq : g.rectOmega = (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) := by
    rw [SpaceTimeGrid.rectOmega_def]; simp only [hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  have hclosed_eq : g.closedOmega = (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) := by
    rw [SpaceTimeGrid.closedOmega_def]; simp only [hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  have hL_bnd_g : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ := fun p hp ↦ by
    rw [hbox_eq] at hp
    exact ⟨(le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₁ p hp),
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₂ p hp),
      by simpa [Real.norm_eq_abs] using hB₁ p hp,
      by simpa [Real.norm_eq_abs] using hB₂ p hp⟩
  have hmain := uniformStopScheme_error_le g L phiInit phiBdy hgrid₁ hgrid₂
    (by rwa [hbox_eq]) hL_bnd_g (by simpa [hbox_eq] using hf_smooth)
    (by simpa [hrect_eq, hg_T] using hf_pde)
    (fun p hp ↦ hM₂ p (hbox_eq ▸ hp)) (fun p hp ↦ hM₃ p (hbox_eq ▸ hp))
    (fun p hp ↦ hM₄ p (hbox_eq ▸ hp)) (by simpa [hclosed_eq, hg_T] using hinit)
    (by simpa [hclosed_eq, hrect_eq, hg_T] using hbdy) n hn
  rw [hg_T] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) g.dt_pos.le)

end Papers.arxiv_2601_10977
