module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.EulerIdentities
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Radial Shooting Initial-Value Problem for the Brezis–Nirenberg Equation

This module constructs and analyzes the one-parameter shooting family $v_a \in C^2(\mathbb{R})$
($a > 0$) solving the singular radial initial-value problem
$v_a''(s) + \frac{2}{s} v_a'(s) + v_a(s) + v_a(s)^5 = 0$ on $(0, 7/2)$ with $v_a(0) = a$ and
$v_a'(0) = 0$, used in Korman's shoot-and-scale framework (`p-Pohozhaev5.tex:180-198`) to
prove Theorem 2.1 (`BrezisNirenberg.lean`) under standard Lean axioms alone.

## Main declarations

* `Papers.arxiv_2601_08098.shootSol`: global $C^2(\mathbb{R})$ radial shooting solution $v_a$
  for initial amplitude $a > 0$.
* `Papers.arxiv_2601_08098.contDiff_shootSol`: $v_a \in C^2(\mathbb{R})$.
* `Papers.arxiv_2601_08098.shootSol_ode`: $v_a''(s) + \frac{2}{s} v_a'(s) + v_a(s) +
  v_a(s)^5 = 0$ for $s \in (0, 7/2)$.
* `Papers.arxiv_2601_08098.shootSol_volterra`: Volterra representation
  $v_a(s) = a - s^2 \int_0^1 (1 - \tau) \tau (v_a(s \tau) + v_a(s \tau)^5)\,d\tau$ on
  $[0, 7/2]$.
* `Papers.arxiv_2601_08098.shootSol_lipschitz_on_Icc`: local Lipschitz continuous dependence
  of $v_a(s)$ on $a \in (0, A]$ uniformly for $s \in [0, 7/2]$.

## Source correspondence

* `p-Pohozhaev5.tex:180-198`: shoot-and-scale radial initial-value problem
  underlying Theorem 2.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral MeasureTheory

/-! ### Truncated Quintic Nonlinearity and Potential -/

private def clampVal (M x : ℝ) : ℝ :=
  max (-M) (min M x)

private theorem continuous_clampVal (M : ℝ) : Continuous (clampVal M) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clampVal_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    clampVal M (-x) = -clampVal M x := by
  dsimp only [clampVal]
  rcases le_total M x with hMx | hxM
  · have h1 : min M x = M := min_eq_left hMx
    have h2 : min M (-x) = -x := min_eq_right (by linarith)
    have h3 : max (-M) (-x) = -M := max_eq_left (by linarith)
    have h4 : max (-M) M = M := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]
  · rcases le_total (-M) x with hnx | hxn
    · have h1 : min M x = x := min_eq_right hxM
      have h2 : min M (-x) = -x := min_eq_right (by linarith)
      have h3 : max (-M) (-x) = -x := max_eq_right (by linarith)
      have h4 : max (-M) x = x := max_eq_right hnx
      rw [h1, h2, h3, h4]
    · have h1 : min M x = x := min_eq_right hxM
      have h2 : min M (-x) = M := min_eq_left (by linarith)
      have h3 : max (-M) M = M := max_eq_right (by linarith)
      have h4 : max (-M) x = -M := max_eq_left hxn
      rw [h1, h2, h3, h4, neg_neg]

private theorem abs_clampVal_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |clampVal M x| ≤ M := by
  rw [clampVal, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampVal_eq_of_abs_le {M x : ℝ} (hx : |x| ≤ M) :
    clampVal M x = x := by
  rcases abs_le.mp hx with ⟨h1, h2⟩
  rw [clampVal, min_eq_right h2, max_eq_right h1]

private theorem clampVal_sub_le_abs (M x y : ℝ) :
    clampVal M x - clampVal M y ≤ |x - y| := by
  have hmin : min M x - min M y ≤ max 0 (x - y) := by
    rcases le_total M y with hy | hy
    · rw [min_eq_left hy]
      linarith [min_le_left M x, le_max_left 0 (x - y)]
    · rw [min_eq_right hy]
      linarith [min_le_right M x, le_max_right 0 (x - y)]
  dsimp only [clampVal]
  rcases le_total (-M) (min M y) with hy2 | hy2
  · rw [max_eq_right hy2]
    rcases le_total (-M) (min M x) with hx2 | hx2
    · rw [max_eq_right hx2]
      exact le_trans hmin (max_le (abs_nonneg _) (le_abs_self _))
    · rw [max_eq_left hx2]
      linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hy2]
    rcases le_total (-M) (min M x) with hx2 | hx2
    · rw [max_eq_right hx2]
      have h1 : min M x - (-M) ≤ min M x - min M y := by linarith
      exact le_trans h1 (le_trans hmin (max_le (abs_nonneg _) (le_abs_self _)))
    · rw [max_eq_left hx2]
      linarith [abs_nonneg (x - y)]

private theorem abs_clampVal_sub_le (M x y : ℝ) :
    |clampVal M x - clampVal M y| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  exact ⟨clampVal_sub_le_abs M x y, by simpa only [abs_sub_comm] using clampVal_sub_le_abs M y x⟩

private def clampNL (M x : ℝ) : ℝ :=
  clampVal M x + (clampVal M x) ^ 5

private theorem continuous_clampNL (M : ℝ) : Continuous (clampNL M) :=
  (continuous_clampVal M).add ((continuous_clampVal M).pow 5)

private theorem clampNL_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    clampNL M (-x) = -clampNL M x := by
  dsimp only [clampNL]
  rw [clampVal_neg hM]
  ring

private theorem clampNL_nonneg_of_nonneg {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) :
    0 ≤ clampNL M x := by
  have hc : 0 ≤ clampVal M x := by
    rw [clampVal]
    exact le_trans (le_min hM hx) (le_max_right _ _)
  dsimp only [clampNL]
  positivity

private theorem clampNL_eq_of_abs_le {M x : ℝ} (hx : |x| ≤ M) :
    clampNL M x = x + x ^ 5 := by
  rw [clampNL, clampVal_eq_of_abs_le hx]

private theorem abs_clampNL_sub_le {M : ℝ} (hM : 0 ≤ M) (x y : ℝ) :
    |clampNL M x - clampNL M y| ≤ (1 + 5 * M ^ 4) * |x - y| := by
  set cx := clampVal M x
  set cy := clampVal M y
  have hcx : |cx| ≤ M := abs_clampVal_le hM x
  have hcy : |cy| ≤ M := abs_clampVal_le hM y
  have hsub : |cx - cy| ≤ |x - y| := abs_clampVal_sub_le M x y
  have hdiff : clampNL M x - clampNL M y =
      (cx - cy) * (1 + cx ^ 4 + cx ^ 3 * cy + cx ^ 2 * cy ^ 2 + cx * cy ^ 3 + cy ^ 4) := by
    dsimp only [clampNL, cx, cy]
    ring
  have hmon : ∀ k : ℕ, |cx| ^ k * |cy| ^ (4 - k) ≤ M ^ k * M ^ (4 - k) := fun k ↦
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcx k)
      (pow_le_pow_left₀ (abs_nonneg _) hcy (4 - k)) (by positivity) (pow_nonneg hM k)
  have hp1 : |cx ^ 4| ≤ M ^ 4 := by simpa [abs_pow] using hmon 4
  have hp2 : |cx ^ 3 * cy| ≤ M ^ 4 := by
    simpa [abs_mul, abs_pow, show M ^ 3 * M = M ^ 4 by ring] using hmon 3
  have hp3 : |cx ^ 2 * cy ^ 2| ≤ M ^ 4 := by
    simpa [abs_mul, abs_pow, show M ^ 2 * M ^ 2 = M ^ 4 by ring] using hmon 2
  have hp4 : |cx * cy ^ 3| ≤ M ^ 4 := by
    simpa [abs_mul, abs_pow, show M * M ^ 3 = M ^ 4 by ring] using hmon 1
  have hp5 : |cy ^ 4| ≤ M ^ 4 := by simpa [abs_pow] using hmon 0
  have hsum_le : |1 + cx ^ 4 + cx ^ 3 * cy + cx ^ 2 * cy ^ 2 + cx * cy ^ 3 + cy ^ 4| ≤
      1 + 5 * M ^ 4 := by
    have h1 := abs_add_le (1 + cx ^ 4 + cx ^ 3 * cy + cx ^ 2 * cy ^ 2 + cx * cy ^ 3) (cy ^ 4)
    have h2 := abs_add_le (1 + cx ^ 4 + cx ^ 3 * cy + cx ^ 2 * cy ^ 2) (cx * cy ^ 3)
    have h3 := abs_add_le (1 + cx ^ 4 + cx ^ 3 * cy) (cx ^ 2 * cy ^ 2)
    have h4 := abs_add_le (1 + cx ^ 4) (cx ^ 3 * cy)
    have h5 := abs_add_le (1 : ℝ) (cx ^ 4)
    linarith [abs_one (α := ℝ)]
  rw [hdiff, abs_mul, mul_comm]
  exact mul_le_mul hsum_le hsub (abs_nonneg _) (by positivity)

private theorem primitiveF_clampNL_eq_of_abs_le {M x : ℝ} (hx : |x| ≤ M) :
    primitiveF (clampNL M) x = (1 / 2 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x ^ 6 := by
  set G : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 6 : ℝ) * t ^ 6
  have hd_G : ∀ t ∈ uIcc 0 x, HasDerivAt G (clampNL M t) t := by
    intro t ht
    have ht_abs : |t| ≤ M := by
      rcases le_total 0 x with hx0 | hx0
      · rw [uIcc_of_le hx0] at ht
        rw [abs_of_nonneg ht.1]
        exact le_trans ht.2 (abs_of_nonneg hx0 ▸ hx)
      · rw [uIcc_of_ge hx0] at ht
        rw [abs_of_nonpos ht.2]
        have hnx : -x ≤ M := (abs_of_nonpos hx0) ▸ hx
        linarith [ht.1]
    have hd := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_pow 6 t).const_mul (1 / 6 : ℝ))
    change HasDerivAt G _ t at hd
    refine hd.congr_deriv ?_
    rw [clampNL_eq_of_abs_le ht_abs]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt hd_G ((continuous_clampNL M).intervalIntegrable 0 x)
  rw [primitiveF_def, hftc]
  dsimp only [G]
  ring

private theorem primitiveF_clampNL_even {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    primitiveF (clampNL M) (-x) = primitiveF (clampNL M) x := by
  set D : ℝ → ℝ := fun t ↦ primitiveF (clampNL M) (-t) - primitiveF (clampNL M) t
  have hd_D : ∀ t : ℝ, HasDerivAt D 0 t := by
    intro t
    have hd1 := (hasDerivAt_primitiveF (continuous_clampNL M) (-t)).comp t (hasDerivAt_neg t)
    have hd2 := hasDerivAt_primitiveF (continuous_clampNL M) t
    have hd := hd1.sub hd2
    change HasDerivAt D _ t at hd
    refine hd.congr_deriv ?_
    rw [clampNL_neg hM]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x) (fun t _ ↦ hd_D t)
    intervalIntegrable_const
  have h0 : D 0 = 0 := by simp [D]
  rw [intervalIntegral.integral_zero, h0, sub_zero] at hftc
  dsimp only [D] at hftc
  linarith

private theorem primitiveF_clampNL_ge_of_le_abs {M x : ℝ} (hM : 0 ≤ M) (hx : M ≤ |x|) :
    (1 / 2 : ℝ) * M ^ 2 + (1 / 6 : ℝ) * M ^ 6 ≤ primitiveF (clampNL M) x := by
  have heq_abs : primitiveF (clampNL M) |x| = primitiveF (clampNL M) x := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_nonpos hx0, primitiveF_clampNL_even hM]
  rw [← heq_abs]
  have hsplit := (integral_add_adjacent_intervals (μ := volume)
    ((continuous_clampNL M).intervalIntegrable 0 M)
    ((continuous_clampNL M).intervalIntegrable M |x|)).symm
  rw [primitiveF_def, hsplit, ← primitiveF_def]
  rw [primitiveF_clampNL_eq_of_abs_le (by rw [abs_of_nonneg hM])]
  have hrem_nn : 0 ≤ ∫ t in M..|x|, clampNL M t :=
    integral_nonneg hx fun t ht ↦ clampNL_nonneg_of_nonneg hM (le_trans hM ht.1)
  linarith

/-! ### Bielecki Volterra Contraction on $C([-4, 4], \mathbb{R})$ -/

private abbrev SymDom : Set ℝ := Icc (-4 : ℝ) 4

private theorem neg_four_le_four : (-4 : ℝ) ≤ 4 := by norm_num

private noncomputable def bieleckiMu (M : ℝ) : ℝ :=
  8 * (1 + 5 * M ^ 4) + 1

private theorem bieleckiMu_pos (M : ℝ) : 0 < bieleckiMu M := by
  rw [bieleckiMu]
  positivity

private noncomputable def volterraMap (M a : ℝ) (u : C(SymDom, ℝ)) : C(SymDom, ℝ) where
  toFun s :=
    Real.exp (-bieleckiMu M * |s.1|) *
      (a - s.1 ^ 2 * ∫ τ in (0 : ℝ)..1,
        (1 - τ) * τ * clampNL M (Real.exp (bieleckiMu M * |s.1 * τ|) *
          u (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))
  continuous_toFun := by
    have hcont_inner : Continuous (Function.uncurry fun (s : SymDom) (τ : ℝ) ↦
        (1 - τ) * τ * clampNL M (Real.exp (bieleckiMu M * |s.1 * τ|) *
          u (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))) := by
      have hs1 : Continuous fun p : SymDom × ℝ ↦ p.1.1 :=
        continuous_subtype_val.comp continuous_fst
      have hτ : Continuous fun p : SymDom × ℝ ↦ p.2 := continuous_snd
      have hprod : Continuous fun p : SymDom × ℝ ↦ p.1.1 * p.2 := hs1.mul hτ
      have hexp : Continuous fun p : SymDom × ℝ ↦ Real.exp (bieleckiMu M * |p.1.1 * p.2|) :=
        Real.continuous_exp.comp (continuous_const.mul hprod.abs)
      have hu_comp : Continuous fun p : SymDom × ℝ ↦
          u (projIcc (-4) 4 neg_four_le_four (p.1.1 * p.2)) :=
        u.continuous.comp (continuous_projIcc.comp hprod)
      exact (((continuous_const.sub hτ).mul hτ).mul
        ((continuous_clampNL M).comp (hexp.mul hu_comp)))
    have hint_cont : Continuous fun s : SymDom ↦
        ∫ τ in (0 : ℝ)..1, (1 - τ) * τ * clampNL M (Real.exp (bieleckiMu M * |s.1 * τ|) *
          u (projIcc (-4) 4 neg_four_le_four (s.1 * τ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_inner 0 1
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val.abs)).mul
      (continuous_const.sub ((continuous_subtype_val.pow 2).mul hint_cont))

private theorem contractingWith_volterraMap {M : ℝ} (hM : 0 ≤ M) (a : ℝ) :
    ContractingWith (1 / 2 : NNReal) (volterraMap M a) := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u₁ u₂
  have hdist_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * dist u₁ u₂ := by positivity
  change dist (volterraMap M a u₁) (volterraMap M a u₂) ≤ (1 / 2 : ℝ) * dist u₁ u₂
  rw [ContinuousMap.dist_le hdist_nn]
  intro s
  rw [Real.dist_eq]
  dsimp only [volterraMap, ContinuousMap.coe_mk]
  by_cases hs0 : s.1 = 0
  · simp [hs0]
  · set L := 1 + 5 * M ^ 4
    have hL_nn : 0 ≤ L := by
      dsimp only [L]
      positivity
    set μ := bieleckiMu M
    have hμ_pos : 0 < μ := bieleckiMu_pos M
    have habs_pos : 0 < |s.1| := abs_pos.mpr hs0
    have habs_le : |s.1| ≤ 4 := abs_le.mpr s.2
    have hdiff_eq :
        Real.exp (-μ * |s.1|) *
            (a - s.1 ^ 2 * ∫ τ in (0 : ℝ)..1,
              (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))) -
          Real.exp (-μ * |s.1|) *
            (a - s.1 ^ 2 * ∫ τ in (0 : ℝ)..1,
              (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))) =
        -(Real.exp (-μ * |s.1|) * s.1 ^ 2 *
          ((∫ τ in (0 : ℝ)..1,
              (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))) -
            ∫ τ in (0 : ℝ)..1,
              (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))) := by
      ring
    change |Real.exp (-μ * |s.1|) *
        (a - s.1 ^ 2 * ∫ τ in (0 : ℝ)..1,
          (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
            u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))) -
      Real.exp (-μ * |s.1|) *
        (a - s.1 ^ 2 * ∫ τ in (0 : ℝ)..1,
          (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
            u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))| ≤ _
    rw [hdiff_eq, abs_neg]
    have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (μ * |s.1 * τ|) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id).abs)
    have hint1 : IntervalIntegrable (fun τ ↦ (1 - τ) * τ * clampNL M
        (Real.exp (μ * |s.1 * τ|) * u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))
        volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact ((continuous_const.sub continuous_id).mul continuous_id).mul
        ((continuous_clampNL M).comp
          (hexp_cont.mul
            (u₁.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))))
    have hint2 : IntervalIntegrable (fun τ ↦ (1 - τ) * τ * clampNL M
        (Real.exp (μ * |s.1 * τ|) * u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))
        volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact ((continuous_const.sub continuous_id).mul continuous_id).mul
        ((continuous_clampNL M).comp
          (hexp_cont.mul
            (u₂.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))))
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hexp_pos : 0 < Real.exp (-μ * |s.1|) * s.1 ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hs0)
    rw [abs_mul, abs_of_pos hexp_pos]
    have hint_le :
        |∫ τ in (0 : ℝ)..1,
            ((1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))) -
              (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))| ≤
          ∫ τ in (0 : ℝ)..1, L * dist u₁ u₂ * Real.exp (μ * |s.1| * τ) := by
      have hint_rhs : IntervalIntegrable
          (fun τ ↦ L * dist u₁ u₂ * Real.exp (μ * |s.1| * τ)) volume 0 1 :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun τ hτ ↦ ?_) hint_rhs
      rw [Real.norm_eq_abs]
      have hτ0 : 0 ≤ τ := le_of_lt hτ.1
      have hτ1 : τ ≤ 1 := hτ.2
      have hker : |(1 - τ) * τ| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) hτ0)]
        nlinarith
      have hsub_nl := abs_clampNL_sub_le hM
        (Real.exp (μ * |s.1 * τ|) * u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))
        (Real.exp (μ * |s.1 * τ|) * u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))
      have hpt_dist : |u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)) -
          u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))| ≤ dist u₁ u₂ := by
        rw [← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist _
      have habs_mul : |s.1 * τ| = |s.1| * τ := by
        rw [abs_mul, abs_of_nonneg hτ0]
      calc
        |(1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
              u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))) -
            (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
              u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))| =
            |(1 - τ) * τ| * |clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))) -
              clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)))| := by
          rw [← mul_sub, abs_mul]
        _ ≤ 1 * (L * |Real.exp (μ * |s.1 * τ|) *
              u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)) -
            Real.exp (μ * |s.1 * τ|) *
              u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))|) :=
          mul_le_mul hker hsub_nl (abs_nonneg _) zero_le_one
        _ = L * (Real.exp (μ * |s.1| * τ) *
            |u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ)) -
              u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))|) := by
          rw [one_mul, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), habs_mul, mul_assoc]
        _ ≤ L * (Real.exp (μ * |s.1| * τ) * dist u₁ u₂) := by
          refine mul_le_mul_of_nonneg_left ?_ hL_nn
          exact mul_le_mul_of_nonneg_left hpt_dist (le_of_lt (Real.exp_pos _))
        _ = L * dist u₁ u₂ * Real.exp (μ * |s.1| * τ) := by ring
    have hexp_int :
        (∫ τ in (0 : ℝ)..1, Real.exp (μ * |s.1| * τ)) =
          (Real.exp (μ * |s.1|) - 1) / (μ * |s.1|) := by
      have hc_ne : μ * |s.1| ≠ 0 := mul_ne_zero (ne_of_gt hμ_pos) (ne_of_gt habs_pos)
      set Fexp : ℝ → ℝ := fun τ ↦ Real.exp (μ * |s.1| * τ) / (μ * |s.1|)
      have hd_F : ∀ τ : ℝ, HasDerivAt Fexp (Real.exp (μ * |s.1| * τ)) τ := by
        intro τ
        have hlin : HasDerivAt (fun t ↦ μ * |s.1| * t) (μ * |s.1|) τ := by
          have h := (hasDerivAt_id τ).const_mul (μ * |s.1|)
          change HasDerivAt (fun t ↦ μ * |s.1| * t) _ τ at h
          exact h.congr_deriv (mul_one _)
        have h := ((Real.hasDerivAt_exp _).comp τ hlin).div_const (μ * |s.1|)
        change HasDerivAt Fexp _ τ at h
        refine h.congr_deriv ?_
        field_simp [hc_ne]
      have hftc := integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_F τ)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
      rw [hftc]
      dsimp only [Fexp]
      simp only [mul_one, mul_zero, Real.exp_zero]
      ring
    calc
      Real.exp (-μ * |s.1|) * s.1 ^ 2 *
          |∫ τ in (0 : ℝ)..1,
            ((1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₁ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))) -
              (1 - τ) * τ * clampNL M (Real.exp (μ * |s.1 * τ|) *
                u₂ (projIcc (-4) 4 neg_four_le_four (s.1 * τ))))| ≤
          Real.exp (-μ * |s.1|) * s.1 ^ 2 *
            (∫ τ in (0 : ℝ)..1, L * dist u₁ u₂ * Real.exp (μ * |s.1| * τ)) :=
        mul_le_mul_of_nonneg_left hint_le (le_of_lt hexp_pos)
      _ = Real.exp (-μ * |s.1|) * |s.1| ^ 2 *
            (L * dist u₁ u₂ * ((Real.exp (μ * |s.1|) - 1) / (μ * |s.1|))) := by
        rw [sq_abs, intervalIntegral.integral_const_mul, hexp_int]
      _ = (|s.1| * L / μ) * (1 - Real.exp (-μ * |s.1|)) * dist u₁ u₂ := by
        have hexp_prod : Real.exp (-μ * |s.1|) * (Real.exp (μ * |s.1|) - 1) =
            1 - Real.exp (-μ * |s.1|) := by
          have hexp_mul : Real.exp (-μ * |s.1|) * Real.exp (μ * |s.1|) = 1 := by
            rw [← Real.exp_add]
            simp
          linarith
        calc
          Real.exp (-μ * |s.1|) * |s.1| ^ 2 *
              (L * dist u₁ u₂ * ((Real.exp (μ * |s.1|) - 1) / (μ * |s.1|))) =
              (Real.exp (-μ * |s.1|) * (Real.exp (μ * |s.1|) - 1)) *
                (|s.1| ^ 2 * L / (μ * |s.1|)) * dist u₁ u₂ := by ring
          _ = (1 - Real.exp (-μ * |s.1|)) * (|s.1| * L / μ) * dist u₁ u₂ := by
            rw [hexp_prod]
            congr 2
            field_simp [ne_of_gt hμ_pos, ne_of_gt habs_pos]
          _ = (|s.1| * L / μ) * (1 - Real.exp (-μ * |s.1|)) * dist u₁ u₂ := by ring
      _ ≤ (4 * L / μ) * 1 * dist u₁ u₂ := by
        have h1_sub : 1 - Real.exp (-μ * |s.1|) ≤ 1 := by linarith [Real.exp_pos (-μ * |s.1|)]
        have h1_nn : 0 ≤ 1 - Real.exp (-μ * |s.1|) := by
          have hneg : -μ * |s.1| ≤ 0 := by nlinarith
          linarith [Real.exp_le_one_iff.mpr hneg]
        have h4L_nn : 0 ≤ 4 * L / μ := div_nonneg (mul_nonneg (by norm_num) hL_nn) (le_of_lt hμ_pos)
        have hsL : |s.1| * L / μ ≤ 4 * L / μ := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hμ_pos)
          exact mul_le_mul_of_nonneg_right habs_le hL_nn
        refine mul_le_mul ?_ le_rfl dist_nonneg (mul_nonneg h4L_nn zero_le_one)
        exact mul_le_mul hsL h1_sub h1_nn h4L_nn
      _ ≤ (1 / 2 : ℝ) * dist u₁ u₂ := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        rw [mul_one, div_le_iff₀ hμ_pos]
        dsimp only [μ, bieleckiMu, L]
        linarith [pow_nonneg hM 4]

private noncomputable def rawCore (M a : ℝ) (s : ℝ) : ℝ :=
  if h : 0 ≤ M then
    Real.exp (bieleckiMu M * |s|) *
      (ContractingWith.fixedPoint (volterraMap M a) (contractingWith_volterraMap h a))
        (projIcc (-4) 4 neg_four_le_four s)
  else a

private theorem continuous_rawCore (M a : ℝ) : Continuous (rawCore M a) := by
  by_cases hM : 0 ≤ M
  · have hfn : rawCore M a = fun s ↦ Real.exp (bieleckiMu M * |s|) *
        (ContractingWith.fixedPoint (volterraMap M a) (contractingWith_volterraMap hM a))
          (projIcc (-4) 4 neg_four_le_four s) := by
      ext s
      simp [rawCore, hM]
    rw [hfn]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      ((ContractingWith.fixedPoint (volterraMap M a)
        (contractingWith_volterraMap hM a)).continuous.comp continuous_projIcc)
  · have hfn : rawCore M a = fun _ ↦ a := by
      ext s
      simp [rawCore, hM]
    rw [hfn]
    exact continuous_const

private theorem rawCore_volterra {M : ℝ} (hM : 0 ≤ M) (a : ℝ) {s : ℝ} (hs : s ∈ SymDom) :
    rawCore M a s = a - s ^ 2 * ∫ τ in (0 : ℝ)..1,
      (1 - τ) * τ * clampNL M (rawCore M a (s * τ)) := by
  set u := ContractingWith.fixedPoint (volterraMap M a) (contractingWith_volterraMap hM a)
  have hfp : volterraMap M a u = u :=
    ContractingWith.fixedPoint_isFixedPt (contractingWith_volterraMap hM a)
  have heval := congr_arg (fun f : C(SymDom, ℝ) ↦ f ⟨s, hs⟩) hfp
  dsimp only [volterraMap, ContinuousMap.coe_mk] at heval
  have hproj_s : projIcc (-4) 4 neg_four_le_four s = ⟨s, hs⟩ := projIcc_of_mem _ hs
  have hraw_s : rawCore M a s = Real.exp (bieleckiMu M * |s|) * u ⟨s, hs⟩ := by
    simp [rawCore, hM, u, hproj_s]
  rw [hraw_s, ← heval, ← mul_assoc, ← Real.exp_add]
  have hzero : bieleckiMu M * |s| + -bieleckiMu M * |s| = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]
  congr 2
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ ?_)
  simp [rawCore, hM, u]

private theorem rawCore_lipschitz_a {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) {s : ℝ} (hs : s ∈ SymDom) :
    |rawCore M a s - rawCore M b s| ≤ 2 * Real.exp (4 * bieleckiMu M) * |a - b| := by
  have hca := contractingWith_volterraMap hM a
  have hcb := contractingWith_volterraMap hM b
  have hmap_dist : ∀ z : C(SymDom, ℝ), dist (volterraMap M a z) (volterraMap M b z) ≤ |a - b| := by
    intro z
    rw [ContinuousMap.dist_le (abs_nonneg _)]
    intro x
    rw [Real.dist_eq]
    dsimp only [volterraMap, ContinuousMap.coe_mk]
    set Iz := ∫ τ in (0 : ℝ)..1, (1 - τ) * τ * clampNL M (Real.exp (bieleckiMu M * |x.1 * τ|) *
      z (projIcc (-4) 4 neg_four_le_four (x.1 * τ)))
    rw [show Real.exp (-bieleckiMu M * |x.1|) * (a - x.1 ^ 2 * Iz) -
        Real.exp (-bieleckiMu M * |x.1|) * (b - x.1 ^ 2 * Iz) =
        Real.exp (-bieleckiMu M * |x.1|) * (a - b) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-bieleckiMu M * |x.1|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [bieleckiMu_pos M, abs_nonneg x.1])
    linarith [mul_le_mul_of_nonneg_right hexp_le (abs_nonneg (a - b))]
  have hpt := le_trans (ContinuousMap.dist_apply_le_dist ⟨s, hs⟩)
    (ContractingWith.fixedPoint_lipschitz_in_map hca hcb hmap_dist)
  rw [Real.dist_eq, show |a - b| / (1 - ((1 / 2 : NNReal) : ℝ)) = 2 * |a - b| by
    norm_num
    ring] at hpt
  have hsub_raw : rawCore M a s - rawCore M b s = Real.exp (bieleckiMu M * |s|) *
      (ContractingWith.fixedPoint (volterraMap M a) hca ⟨s, hs⟩ -
        ContractingWith.fixedPoint (volterraMap M b) hcb ⟨s, hs⟩) := by
    simp [rawCore, hM, projIcc_of_mem _ hs]
    ring
  rw [hsub_raw, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (bieleckiMu M * |s|) ≤ Real.exp (4 * bieleckiMu M) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_le.mpr hs, bieleckiMu_pos M])
  linarith [mul_le_mul hexp_le hpt (abs_nonneg _) (le_of_lt (Real.exp_pos _))]

/-! ### $C^2$ Regularity and Radial ODE for `rawCore` on $(-4, 4)$ -/

private theorem rawCore_integral_split {M : ℝ} (hM : 0 ≤ M) (a : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (-4 : ℝ) 4) (hs0 : s ≠ 0) :
    rawCore M a s = a - (∫ t in (0 : ℝ)..s, t * clampNL M (rawCore M a t)) +
      s⁻¹ * ∫ t in (0 : ℝ)..s, t ^ 2 * clampNL M (rawCore M a t) := by
  have hc_nl : Continuous fun t : ℝ ↦ clampNL M (rawCore M a t) :=
    (continuous_clampNL M).comp (continuous_rawCore M a)
  have hfn : (fun τ : ℝ ↦ (1 - τ) * τ * clampNL M (rawCore M a (s * τ))) =
      fun τ ↦ s⁻¹ ^ 2 * ((s - s * τ) * (s * τ) * clampNL M (rawCore M a (s * τ))) :=
    funext fun τ ↦ by field_simp [hs0]
  have hmul_c := intervalIntegral.smul_integral_comp_mul_left s
    (f := fun t ↦ (s - t) * t * clampNL M (rawCore M a t)) (a := (0 : ℝ)) (b := 1)
  simp only [smul_eq_mul, mul_zero, mul_one] at hmul_c
  have hsub_fn : (fun t ↦ (s - t) * t * clampNL M (rawCore M a t)) =
      fun t ↦ s * (t * clampNL M (rawCore M a t)) - t ^ 2 * clampNL M (rawCore M a t) :=
    funext fun t ↦ by ring
  have hchg : s ^ 2 * (∫ τ in (0 : ℝ)..1, (1 - τ) * τ * clampNL M (rawCore M a (s * τ))) =
      (∫ t in (0 : ℝ)..s, t * clampNL M (rawCore M a t)) -
        s⁻¹ * ∫ t in (0 : ℝ)..s, t ^ 2 * clampNL M (rawCore M a t) := by
    set I1 := ∫ τ in (0 : ℝ)..1, (s - s * τ) * (s * τ) * clampNL M (rawCore M a (s * τ))
    have hsI : s ^ 2 * (s⁻¹ ^ 2 * I1) = s⁻¹ * (s * I1) := by field_simp [hs0]
    have hint1 : IntervalIntegrable (fun t ↦ s * (t * clampNL M (rawCore M a t))) volume 0 s :=
      (continuous_const.mul (continuous_id.mul hc_nl)).intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun t ↦ t ^ 2 * clampNL M (rawCore M a t)) volume 0 s :=
      ((continuous_pow 2).mul hc_nl).intervalIntegrable 0 s
    rw [hfn, intervalIntegral.integral_const_mul, hsI, hmul_c, hsub_fn,
      intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    field_simp [hs0]
  rw [rawCore_volterra hM a (Ioo_subset_Icc_self hs), hchg]
  ring

private noncomputable def rawDeriv1 (M a s : ℝ) : ℝ :=
  -s * ∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (s * τ))

private theorem continuous_rawDeriv1 (M a : ℝ) : Continuous (rawDeriv1 M a) :=
  continuous_id.neg.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_snd.pow 2).mul ((continuous_clampNL M).comp
      ((continuous_rawCore M a).comp (continuous_fst.mul continuous_snd)))) 0 1)

private theorem rawDeriv1_eq_of_ne_zero (M a : ℝ) {s : ℝ} (hs0 : s ≠ 0) :
    rawDeriv1 M a s = -(s ^ 2)⁻¹ * ∫ t in (0 : ℝ)..s, t ^ 2 * clampNL M (rawCore M a t) := by
  have hmul_c := intervalIntegral.smul_integral_comp_mul_left s
    (f := fun t ↦ t ^ 2 * clampNL M (rawCore M a t)) (a := (0 : ℝ)) (b := 1)
  simp only [smul_eq_mul, mul_zero, mul_one] at hmul_c
  dsimp only [rawDeriv1]
  rw [show (fun τ : ℝ ↦ τ ^ 2 * clampNL M (rawCore M a (s * τ))) =
      fun τ ↦ (s ^ 2)⁻¹ * ((s * τ) ^ 2 * clampNL M (rawCore M a (s * τ))) from
        funext fun τ ↦ by field_simp [hs0],
    intervalIntegral.integral_const_mul, ← hmul_c]
  field_simp [hs0]

private theorem hasDerivAt_rawCore {M : ℝ} (hM : 0 ≤ M) (a : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (-4 : ℝ) 4) :
    HasDerivAt (rawCore M a) (rawDeriv1 M a s) s := by
  have hc_nl : Continuous fun t : ℝ ↦ clampNL M (rawCore M a t) :=
    (continuous_clampNL M).comp (continuous_rawCore M a)
  by_cases hs0 : s = 0
  · subst hs0
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : rawDeriv1 M a 0 = 0 := by simp [rawDeriv1]
    have hv0 : rawCore M a 0 = a := by
      have hv := rawCore_volterra hM a (show (0 : ℝ) ∈ SymDom by norm_num)
      simpa using hv
    rw [h0, hv0]
    have hcont_g : Continuous fun t : ℝ ↦
        -t * ∫ τ in (0 : ℝ)..1, (1 - τ) * τ * clampNL M (rawCore M a (t * τ)) := by
      have hinner : Continuous (Function.uncurry fun (t τ : ℝ) ↦
          (1 - τ) * τ * clampNL M (rawCore M a (t * τ))) :=
        ((continuous_const.sub continuous_snd).mul continuous_snd).mul
          (hc_nl.comp (continuous_fst.mul continuous_snd))
      exact continuous_id.neg.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 1)
    have hlim0 : Tendsto (fun t : ℝ ↦
        -t * ∫ τ in (0 : ℝ)..1, (1 - τ) * τ * clampNL M (rawCore M a (t * τ)))
        (𝓝[≠] 0) (𝓝 0) := by
      have ht := (hcont_g.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using ht
    refine hlim0.congr' ?_
    have hmem : Ioo (-4 : ℝ) 4 ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hmem] with t ht_ne ht_ioo
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
    simp only [zero_add, smul_eq_mul]
    rw [rawCore_volterra hM a (Ioo_subset_Icc_self ht_ioo)]
    field_simp [ht0]
    ring
  · have hev : rawCore M a =ᶠ[𝓝 s] fun u ↦
        a - (∫ t in (0 : ℝ)..u, t * clampNL M (rawCore M a t)) +
          u⁻¹ * ∫ t in (0 : ℝ)..u, t ^ 2 * clampNL M (rawCore M a t) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2, continuousAt_id.eventually_ne hs0] with u hu1 hu2
      exact rawCore_integral_split hM a hu1 hu2
    have hc1 : Continuous fun t : ℝ ↦ t * clampNL M (rawCore M a t) := continuous_id.mul hc_nl
    have hc2 : Continuous fun t : ℝ ↦ t ^ 2 * clampNL M (rawCore M a t) :=
      (continuous_pow 2).mul hc_nl
    have hd_int1 : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, t * clampNL M (rawCore M a t))
        (s * clampNL M (rawCore M a s)) s :=
      integral_hasDerivAt_right (hc1.intervalIntegrable 0 s)
        (hc1.stronglyMeasurableAtFilter volume (𝓝 s)) hc1.continuousAt
    have hd_int2 : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, t ^ 2 * clampNL M (rawCore M a t))
        (s ^ 2 * clampNL M (rawCore M a s)) s :=
      integral_hasDerivAt_right (hc2.intervalIntegrable 0 s)
        (hc2.stronglyMeasurableAtFilter volume (𝓝 s)) hc2.continuousAt
    have hd_rhs := ((hasDerivAt_const s a).sub hd_int1).add ((hasDerivAt_inv hs0).mul hd_int2)
    refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [rawDeriv1_eq_of_ne_zero M a hs0]
    field_simp [hs0]
    ring

private noncomputable def rawDeriv2 (M a s : ℝ) : ℝ :=
  2 * (∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (s * τ))) - clampNL M (rawCore M a s)

private theorem continuous_rawDeriv2 (M a : ℝ) : Continuous (rawDeriv2 M a) := by
  have hc_nl : Continuous fun t : ℝ ↦ clampNL M (rawCore M a t) :=
    (continuous_clampNL M).comp (continuous_rawCore M a)
  have hcont_inner : Continuous (Function.uncurry fun (s τ : ℝ) ↦
      τ ^ 2 * clampNL M (rawCore M a (s * τ))) :=
    (continuous_snd.pow 2).mul (hc_nl.comp (continuous_fst.mul continuous_snd))
  exact (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_inner 0 1)).sub
    hc_nl

private theorem hasDerivAt_rawDeriv1 (M a : ℝ) {s : ℝ} (hs : s ∈ Ioo (-4 : ℝ) 4) :
    HasDerivAt (rawDeriv1 M a) (rawDeriv2 M a s) s := by
  have hc_nl : Continuous fun t : ℝ ↦ clampNL M (rawCore M a t) :=
    (continuous_clampNL M).comp (continuous_rawCore M a)
  by_cases hs0 : s = 0
  · subst hs0
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : rawDeriv1 M a 0 = 0 := by simp [rawDeriv1]
    have hint_0 : (∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (0 * τ))) =
        (1 / 3 : ℝ) * clampNL M (rawCore M a 0) := by
      have hsq : (∫ τ in (0 : ℝ)..1, τ ^ 2) = 1 / 3 := by
        have hd : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (τ ^ 2) τ := by
          intro τ
          have h := (hasDerivAt_pow 3 τ).div_const 3
          change HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) _ τ at h
          refine h.congr_deriv ?_
          ring
        rw [integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
          ((continuous_pow 2).intervalIntegrable 0 1)]
        norm_num
      simp only [zero_mul, intervalIntegral.integral_mul_const, hsq, one_div]
    have hd2_0 : rawDeriv2 M a 0 = -((1 / 3 : ℝ) * clampNL M (rawCore M a 0)) := by
      dsimp only [rawDeriv2]
      rw [hint_0]
      ring
    rw [h0, hd2_0]
    have hcont_int : Continuous fun t : ℝ ↦
        -(∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (t * τ))) := by
      have hinner : Continuous (Function.uncurry fun (t τ : ℝ) ↦
          τ ^ 2 * clampNL M (rawCore M a (t * τ))) :=
        (continuous_snd.pow 2).mul (hc_nl.comp (continuous_fst.mul continuous_snd))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hinner 0 1).neg
    have hlim0 : Tendsto (fun t : ℝ ↦
        -(∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (t * τ))))
        (𝓝[≠] 0) (𝓝 (-((1 / 3 : ℝ) * clampNL M (rawCore M a 0)))) := by
      have ht := (hcont_int.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [hint_0] at ht
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
    simp only [zero_add, sub_zero, smul_eq_mul, rawDeriv1, neg_mul]
    rw [mul_neg, inv_mul_cancel_left₀ ht0]
  · have hev : rawDeriv1 M a =ᶠ[𝓝 s] fun u ↦
        -(u ^ 2)⁻¹ * ∫ t in (0 : ℝ)..u, t ^ 2 * clampNL M (rawCore M a t) := by
      filter_upwards [continuousAt_id.eventually_ne hs0] with u hu
      exact rawDeriv1_eq_of_ne_zero M a hu
    have hc2 : Continuous fun t : ℝ ↦ t ^ 2 * clampNL M (rawCore M a t) :=
      (continuous_pow 2).mul hc_nl
    have hd_int2 : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, t ^ 2 * clampNL M (rawCore M a t))
        (s ^ 2 * clampNL M (rawCore M a s)) s :=
      integral_hasDerivAt_right (hc2.intervalIntegrable 0 s)
        (hc2.stronglyMeasurableAtFilter volume (𝓝 s)) hc2.continuousAt
    have hd_inv2 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)⁻¹) (2 * s / (s ^ 2) ^ 2) s := by
      have h := (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).neg)
      change HasDerivAt (fun u : ℝ ↦ -(u ^ 2)⁻¹) _ s at h
      refine h.congr_deriv ?_
      ring
    have hd_rhs := hd_inv2.mul hd_int2
    refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
    have hrel := rawDeriv1_eq_of_ne_zero M a hs0
    dsimp only [rawDeriv1] at hrel
    have hint_rel : (∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (s * τ))) =
        s⁻¹ * (s ^ 2)⁻¹ * ∫ t in (0 : ℝ)..s, t ^ 2 * clampNL M (rawCore M a t) := by
      field_simp [hs0] at hrel ⊢
      linarith
    dsimp only [rawDeriv2]
    rw [hint_rel]
    field_simp [hs0]
    ring

private theorem rawCore_ode_clamp (M a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 4) :
    rawDeriv2 M a s + 2 / s * rawDeriv1 M a s + clampNL M (rawCore M a s) = 0 := by
  dsimp only [rawDeriv2, rawDeriv1]
  set I := ∫ τ in (0 : ℝ)..1, τ ^ 2 * clampNL M (rawCore M a (s * τ))
  field_simp [ne_of_gt hs.1]
  ring

/-! ### Energy Escape Bound and Uniqueness Across Truncation Thresholds -/

private theorem rawCore_abs_lt_M {a M : ℝ} (ha : 0 < a) (hM_bound : a + a ^ 3 + 2 ≤ M) :
    ∀ s ∈ SymDom, |rawCore M a s| < M := by
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hM_pos : 0 < M := by linarith
  have hM_nn : 0 ≤ M := le_of_lt hM_pos
  have ha_lt_M : a < M := by linarith
  have hE0_lt : (1 / 2 : ℝ) * a ^ 2 + (1 / 6 : ℝ) * a ^ 6 <
      (1 / 2 : ℝ) * M ^ 2 + (1 / 6 : ℝ) * M ^ 6 := by
    have h1 : a ^ 2 < M ^ 2 := by
      rw [sq_lt_sq, abs_of_pos ha, abs_of_pos hM_pos]
      exact ha_lt_M
    have h2 : a ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ (le_of_lt ha) (le_of_lt ha_lt_M) 6
    linarith
  have heven : ∀ s ∈ SymDom, rawCore M a (-s) = rawCore M a s := by
    intro s hs
    set u := ContractingWith.fixedPoint (volterraMap M a) (contractingWith_volterraMap hM_nn a)
    set u_rev : C(SymDom, ℝ) :=
      ⟨fun x ↦ u ⟨-x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩,
        u.continuous.comp (Continuous.subtype_mk continuous_subtype_val.neg _)⟩
    have hfp_rev : volterraMap M a u_rev = u_rev := by
      ext x
      have hfp := ContractingWith.fixedPoint_isFixedPt (contractingWith_volterraMap hM_nn a)
      have heval := congr_arg (fun f : C(SymDom, ℝ) ↦
        f ⟨-x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩) hfp
      dsimp only [volterraMap, ContinuousMap.coe_mk, u_rev] at heval ⊢
      rw [← heval]
      simp only [abs_neg, neg_sq]
      congr 3
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      have hmem1 : x.1 * τ ∈ SymDom :=
        ⟨by nlinarith [x.2.1, x.2.2, hτ_icc.1, hτ_icc.2],
         by nlinarith [x.2.1, x.2.2, hτ_icc.1, hτ_icc.2]⟩
      have hmem2 : -x.1 * τ ∈ SymDom :=
        ⟨by nlinarith [x.2.1, x.2.2, hτ_icc.1, hτ_icc.2],
         by nlinarith [x.2.1, x.2.2, hτ_icc.1, hτ_icc.2]⟩
      have habs_eq : |-x.1 * τ| = |x.1 * τ| := by rw [neg_mul, abs_neg]
      rw [projIcc_of_mem _ hmem1, projIcc_of_mem _ hmem2, habs_eq]
      congr 3
      exact congr_arg u (Subtype.ext (by ring))
    have heq_u : u_rev = u :=
      ContractingWith.fixedPoint_unique (contractingWith_volterraMap hM_nn a) hfp_rev
    have hs_neg : -s ∈ SymDom := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpt := congr_arg (fun f : C(SymDom, ℝ) ↦ f ⟨s, hs⟩) heq_u
    dsimp only [u_rev, ContinuousMap.coe_mk] at hpt
    simp only [rawCore, hM_nn, ↓reduceDIte, projIcc_of_mem _ hs, projIcc_of_mem _ hs_neg, abs_neg]
    rw [← hpt]
  suffices hpos_dom : ∀ s ∈ Icc (0 : ℝ) 4, |rawCore M a s| < M by
    intro s hs
    rcases le_total 0 s with hs0 | hs0
    · exact hpos_dom s ⟨hs0, hs.2⟩
    · rw [← heven s hs]
      exact hpos_dom (-s) ⟨by linarith, by linarith [hs.1]⟩
  set E : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (rawDeriv1 M a s) ^ 2 + primitiveF (clampNL M) (rawCore M a s)
  have hE_cont : Continuous E :=
    (continuous_const.mul ((continuous_rawDeriv1 M a).pow 2)).add
      ((continuous_primitiveF (continuous_clampNL M)).comp (continuous_rawCore M a))
  have hE_deriv : ∀ s ∈ Ioo (0 : ℝ) 4,
      HasDerivAt E (-(2 / s * (rawDeriv1 M a s) ^ 2)) s := by
    intro s hs
    have hs_sym : s ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hs.1], hs.2⟩
    have hd_v := hasDerivAt_rawCore hM_nn a hs_sym
    have hd_v1 := hasDerivAt_rawDeriv1 M a hs_sym
    have hd_kin := ((hd_v1.pow 2).const_mul (1 / 2 : ℝ))
    have hd_pot := (hasDerivAt_primitiveF (continuous_clampNL M) (rawCore M a s)).comp s hd_v
    have hd_E := hd_kin.add hd_pot
    change HasDerivAt E _ s at hd_E
    refine hd_E.congr_deriv ?_
    have hode := rawCore_ode_clamp M a hs
    have hd2_sub : rawDeriv2 M a s = -(2 / s * rawDeriv1 M a s) - clampNL M (rawCore M a s) := by
      linarith
    rw [hd2_sub]
    ring
  have hE_ioo : ∀ t ∈ Ioo (0 : ℝ) 4, E t ≤ E 0 := by
    intro t ht
    have hint : IntervalIntegrable (fun u ↦ -(2 / u * (rawDeriv1 M a u) ^ 2)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt ht.1)]
      have hcont_ioo : ContinuousOn (fun u ↦ -(2 / u * (rawDeriv1 M a u) ^ 2)) (Ioo 0 t) :=
        ((continuousOn_const.div continuousOn_id fun u (hu : u ∈ Ioo 0 t) ↦ ne_of_gt hu.1).mul
          ((continuous_rawDeriv1 M a).continuousOn.pow 2)).neg
      obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).bddAbove_image
        ((continuous_clampNL M).comp (continuous_rawCore M a)).continuousOn.abs
      set Bm := max 0 B1
      refine Integrable.of_bound (hcont_ioo.aestronglyMeasurable measurableSet_Ioo)
        (2 * t * Bm ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (div_pos zero_lt_two hu.1), abs_pow]
      have hd1_le : |rawDeriv1 M a u| ≤ u * Bm := by
        dsimp only [rawDeriv1]
        rw [abs_mul, abs_neg, abs_of_pos hu.1]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hu.1)
        have hb_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun τ ↦ τ ^ 2 * clampNL M (rawCore M a (u * τ)))
          (a := (0 : ℝ)) (b := 1) (C := Bm) fun τ hτ ↦ by
            rw [uIoc_of_le zero_le_one] at hτ
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
            have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hτ.1) hτ.2
            have hut_mem : u * τ ∈ Icc (0 : ℝ) 4 :=
              ⟨mul_nonneg (le_of_lt hu.1) (le_of_lt hτ.1),
               by nlinarith [hu.1, hu.2, ht.2, hτ.1, hτ.2]⟩
            have hnl_le : |clampNL M (rawCore M a (u * τ))| ≤ Bm :=
              le_trans (hB1 ⟨u * τ, hut_mem, rfl⟩) (le_max_right 0 B1)
            calc
              τ ^ 2 * |clampNL M (rawCore M a (u * τ))| ≤ 1 * Bm :=
                mul_le_mul hτ2 hnl_le (abs_nonneg _) zero_le_one
              _ = Bm := one_mul Bm
        simpa [Real.norm_eq_abs] using hb_int
      have hd1_sq : |rawDeriv1 M a u| ^ 2 ≤ u ^ 2 * Bm ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
        rwa [mul_pow] at h
      calc
        2 / u * |rawDeriv1 M a u| ^ 2 ≤ 2 / u * (u ^ 2 * Bm ^ 2) :=
          mul_le_mul_of_nonneg_left hd1_sq (le_of_lt (div_pos zero_lt_two hu.1))
        _ = 2 * u * Bm ^ 2 := by
          field_simp [ne_of_gt hu.1]
        _ ≤ 2 * t * Bm ^ 2 := by
          have hBm2 : 0 ≤ Bm ^ 2 := sq_nonneg Bm
          nlinarith [hu.2]
    have hftc := integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht.1) hE_cont.continuousOn
      (fun u hu ↦ hE_deriv u ⟨hu.1, lt_trans hu.2 ht.2⟩) hint
    have hint_le0 : (∫ u in (0 : ℝ)..t, -(2 / u * (rawDeriv1 M a u) ^ 2)) ≤ 0 := by
      rw [intervalIntegral.integral_neg, neg_nonpos]
      exact intervalIntegral.integral_nonneg (le_of_lt ht.1) fun u hu ↦
        mul_nonneg (div_nonneg zero_le_two hu.1) (sq_nonneg _)
    linarith
  have hE_le : ∀ s ∈ Icc (0 : ℝ) 4, E s ≤ E 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact le_rfl
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt4
      · have hlim : Tendsto E (𝓝[<] 4) (𝓝 (E 4)) :=
          (hE_cont.continuousAt (x := 4)).tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 4)] with t ht
        exact hE_ioo t ht
      · exact hE_ioo s ⟨hs_pos, hs_lt4⟩
  have hE0_eq : E 0 = (1 / 2 : ℝ) * a ^ 2 + (1 / 6 : ℝ) * a ^ 6 := by
    have hv0 : rawCore M a 0 = a := by
      have hv := rawCore_volterra hM_nn a (show (0 : ℝ) ∈ SymDom by norm_num)
      simpa using hv
    have hd0 : rawDeriv1 M a 0 = 0 := by simp [rawDeriv1]
    have ha_abs_le : |a| ≤ M := by
      rw [abs_of_pos ha]
      exact le_of_lt ha_lt_M
    dsimp only [E]
    rw [hd0, hv0, primitiveF_clampNL_eq_of_abs_le ha_abs_le]
    ring
  intro s hs
  by_contra hge
  push Not at hge
  have hpot_ge := primitiveF_clampNL_ge_of_le_abs hM_nn hge
  have hEs_ge : (1 / 2 : ℝ) * M ^ 2 + (1 / 6 : ℝ) * M ^ 6 ≤ E s := by
    dsimp only [E]
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * (rawDeriv1 M a s) ^ 2 := by positivity
    linarith
  have hEs_le := hE_le s hs
  linarith

private theorem rawCore_eq_of_ge_threshold {a M₁ M₂ : ℝ} (ha : 0 < a)
    (hM₁ : a + a ^ 3 + 2 ≤ M₁) (hM₂ : a + a ^ 3 + 2 ≤ M₂) :
    ∀ s ∈ SymDom, rawCore M₁ a s = rawCore M₂ a s := by
  suffices hle_step : ∀ {Ma Mb : ℝ}, a + a ^ 3 + 2 ≤ Ma → Ma ≤ Mb →
      ∀ s ∈ SymDom, rawCore Ma a s = rawCore Mb a s by
    intro s hs
    have h1 := hle_step hM₁ (le_max_left M₁ M₂) s hs
    have h2 := hle_step hM₂ (le_max_right M₁ M₂) s hs
    exact h1.trans h2.symm
  intro Ma Mb hMa hMaMb s hs
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hMa_nn : 0 ≤ Ma := by linarith
  have hMb_nn : 0 ≤ Mb := le_trans hMa_nn hMaMb
  set u_cand : C(SymDom, ℝ) :=
    ⟨fun x ↦ Real.exp (-bieleckiMu Mb * |x.1|) * rawCore Ma a x.1,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val.abs)).mul
        ((continuous_rawCore Ma a).comp continuous_subtype_val)⟩
  have hfp_cand : volterraMap Mb a u_cand = u_cand := by
    ext x
    dsimp only [volterraMap, u_cand, ContinuousMap.coe_mk]
    rw [rawCore_volterra hMa_nn a x.2]
    congr 3
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
    have hmem : x.1 * τ ∈ SymDom :=
      ⟨by nlinarith [x.2.1, x.2.2, hτ_icc.1, hτ_icc.2],
       by nlinarith [x.2.1, x.2.2, hτ_icc.1, hτ_icc.2]⟩
    rw [projIcc_of_mem _ hmem, ← mul_assoc, ← Real.exp_add]
    have hzero : bieleckiMu Mb * |x.1 * τ| + -bieleckiMu Mb * |x.1 * τ| = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
    have habs_a : |rawCore Ma a (x.1 * τ)| ≤ Ma :=
      le_of_lt (rawCore_abs_lt_M ha hMa (x.1 * τ) hmem)
    have habs_b : |rawCore Ma a (x.1 * τ)| ≤ Mb := le_trans habs_a hMaMb
    rw [clampNL_eq_of_abs_le habs_b, clampNL_eq_of_abs_le habs_a]
  have heq_fp := ContractingWith.fixedPoint_unique (contractingWith_volterraMap hMb_nn a) hfp_cand
  have hpt := congr_arg (fun f : C(SymDom, ℝ) ↦ f ⟨s, hs⟩) heq_fp
  dsimp only [u_cand, ContinuousMap.coe_mk] at hpt
  have hproj_s : projIcc (-4) 4 neg_four_le_four s = ⟨s, hs⟩ := projIcc_of_mem _ hs
  simp only [rawCore, hMb_nn, ↓reduceDIte, hproj_s, ← hpt, ← mul_assoc, ← Real.exp_add]
  have hzero : bieleckiMu Mb * |s| + -bieleckiMu Mb * |s| = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-! ### Global $C^2(\mathbb{R})$ Extension `shootSol` -/

private noncomputable def shootThreshold (a : ℝ) : ℝ :=
  |a| + |a| ^ 3 + 2

private theorem shootThreshold_nonneg (a : ℝ) : 0 ≤ shootThreshold a := by
  rw [shootThreshold]
  positivity

private noncomputable def shootSolAux (a s : ℝ) : ℝ :=
  if s ≤ -(7 / 2 : ℝ) then
    rawCore (shootThreshold a) a (-(7 / 2)) +
      rawDeriv1 (shootThreshold a) a (-(7 / 2)) * (s + 7 / 2) +
      (1 / 2 : ℝ) * rawDeriv2 (shootThreshold a) a (-(7 / 2)) * (s + 7 / 2) ^ 2
  else if (7 / 2 : ℝ) ≤ s then
    rawCore (shootThreshold a) a (7 / 2) +
      rawDeriv1 (shootThreshold a) a (7 / 2) * (s - 7 / 2) +
      (1 / 2 : ℝ) * rawDeriv2 (shootThreshold a) a (7 / 2) * (s - 7 / 2) ^ 2
  else
    rawCore (shootThreshold a) a s

private noncomputable def shootSolDeriv1 (a s : ℝ) : ℝ :=
  if s ≤ -(7 / 2 : ℝ) then
    rawDeriv1 (shootThreshold a) a (-(7 / 2)) +
      rawDeriv2 (shootThreshold a) a (-(7 / 2)) * (s + 7 / 2)
  else if (7 / 2 : ℝ) ≤ s then
    rawDeriv1 (shootThreshold a) a (7 / 2) +
      rawDeriv2 (shootThreshold a) a (7 / 2) * (s - 7 / 2)
  else
    rawDeriv1 (shootThreshold a) a s

private noncomputable def shootSolDeriv2 (a s : ℝ) : ℝ :=
  if s ≤ -(7 / 2 : ℝ) then
    rawDeriv2 (shootThreshold a) a (-(7 / 2))
  else if (7 / 2 : ℝ) ≤ s then
    rawDeriv2 (shootThreshold a) a (7 / 2)
  else
    rawDeriv2 (shootThreshold a) a s

private theorem shootSolAux_eq_rawCore {a s : ℝ} (hs : s ∈ Icc (-(7 / 2 : ℝ)) (7 / 2)) :
    shootSolAux a s = rawCore (shootThreshold a) a s := by
  dsimp only [shootSolAux]
  split_ifs with h1 h2
  · have hEq : s = -(7 / 2 : ℝ) := le_antisymm h1 hs.1
    subst hEq
    ring
  · have hEq : s = (7 / 2 : ℝ) := le_antisymm hs.2 h2
    subst hEq
    ring
  · rfl

private theorem hasDerivAt_piecewise_three {fL fM fR dfL dfM dfR : ℝ → ℝ}
    (hfL : ∀ s ≤ -(7 / 2 : ℝ), HasDerivAt fL (dfL s) s)
    (hfM : ∀ s ∈ Icc (-(7 / 2 : ℝ)) (7 / 2), HasDerivAt fM (dfM s) s)
    (hfR : ∀ s ≥ (7 / 2 : ℝ), HasDerivAt fR (dfR s) s)
    (hvalL : fL (-(7 / 2)) = fM (-(7 / 2))) (hdL : dfL (-(7 / 2)) = dfM (-(7 / 2)))
    (hvalR : fR (7 / 2) = fM (7 / 2)) (hdR : dfR (7 / 2) = dfM (7 / 2)) (s : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ -(7 / 2 : ℝ) then fL t else if (7 / 2 : ℝ) ≤ t then fR t else fM t)
      (if s ≤ -(7 / 2 : ℝ) then dfL s else if (7 / 2 : ℝ) ≤ s then dfR s else dfM s) s := by
  set F : ℝ → ℝ := fun t ↦
    if t ≤ -(7 / 2 : ℝ) then fL t else if (7 / 2 : ℝ) ≤ t then fR t else fM t
  set dF : ℝ → ℝ := fun t ↦
    if t ≤ -(7 / 2 : ℝ) then dfL t else if (7 / 2 : ℝ) ≤ t then dfR t else dfM t
  change HasDerivAt F (dF s) s
  rcases lt_trichotomy s (-(7 / 2 : ℝ)) with hlt_l | rfl | hgt_l
  · have hev : F =ᶠ[𝓝 s] fL := by
      filter_upwards [Iio_mem_nhds hlt_l] with t ht
      have hle : t ≤ -(7 / 2 : ℝ) := le_of_lt ht
      simp [F, hle]
    refine ((hfL s (le_of_lt hlt_l)).congr_of_eventuallyEq hev).congr_deriv ?_
    have hle : s ≤ -(7 / 2 : ℝ) := le_of_lt hlt_l
    simp [dF, hle]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd_l := hasDerivAt_iff_tendsto_slope_zero.mp (hfL (-(7 / 2)) le_rfl)
    have hd_m := hasDerivAt_iff_tendsto_slope_zero.mp (hfM (-(7 / 2)) ⟨le_rfl, by norm_num⟩)
    have hF_base : F (-(7 / 2)) = fM (-(7 / 2)) := by simp [F, hvalL]
    have hdF_base : dF (-(7 / 2)) = dfM (-(7 / 2)) := by simp [dF, hdL]
    rw [hF_base, hdF_base]
    rw [hvalL, hdL] at hd_l
    rw [Metric.tendsto_nhds] at hd_l hd_m ⊢
    intro ε hε
    filter_upwards [hd_l ε hε, hd_m ε hε,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 7))] with t ht_l ht_m ht_bd
    rcases le_or_gt t 0 with ht_le | ht_gt
    · have hle : -(7 / 2 : ℝ) + t ≤ -(7 / 2 : ℝ) := by linarith
      have heval : F (-(7 / 2) + t) = fL (-(7 / 2) + t) := by simp [F, hle]
      rw [heval]
      exact ht_l
    · have hn1 : ¬-(7 / 2 : ℝ) + t ≤ -(7 / 2 : ℝ) := by linarith
      have hn2 : ¬(7 / 2 : ℝ) ≤ -(7 / 2 : ℝ) + t := by linarith [ht_bd.2]
      have heval : F (-(7 / 2) + t) = fM (-(7 / 2) + t) := by simp [F, hn1, hn2]
      rw [heval]
      exact ht_m
  · rcases lt_trichotomy s (7 / 2 : ℝ) with hlt_r | rfl | hgt_r
    · have hev : F =ᶠ[𝓝 s] fM := by
        filter_upwards [Ioo_mem_nhds hgt_l hlt_r] with t ht
        have hn1 : ¬t ≤ -(7 / 2 : ℝ) := not_le_of_gt ht.1
        have hn2 : ¬(7 / 2 : ℝ) ≤ t := not_le_of_gt ht.2
        simp [F, hn1, hn2]
      refine ((hfM s ⟨le_of_lt hgt_l, le_of_lt hlt_r⟩).congr_of_eventuallyEq hev).congr_deriv ?_
      have hn1 : ¬s ≤ -(7 / 2 : ℝ) := not_le_of_gt hgt_l
      have hn2 : ¬(7 / 2 : ℝ) ≤ s := not_le_of_gt hlt_r
      simp [dF, hn1, hn2]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hd_r := hasDerivAt_iff_tendsto_slope_zero.mp (hfR (7 / 2) le_rfl)
      have hd_m := hasDerivAt_iff_tendsto_slope_zero.mp (hfM (7 / 2) ⟨by norm_num, le_rfl⟩)
      have hn0 : ¬(7 / 2 : ℝ) ≤ -(7 / 2 : ℝ) := by norm_num
      have hF_base : F (7 / 2) = fM (7 / 2) := by simp [F, hn0, hvalR]
      have hdF_base : dF (7 / 2) = dfM (7 / 2) := by simp [dF, hn0, hdR]
      rw [hF_base, hdF_base]
      rw [hvalR, hdR] at hd_r
      rw [Metric.tendsto_nhds] at hd_r hd_m ⊢
      intro ε hε
      filter_upwards [hd_r ε hε, hd_m ε hε,
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-7 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1))] with t ht_r ht_m ht_bd
      rcases lt_or_ge t 0 with ht_lt | ht_ge
      · have hn1 : ¬(7 / 2 : ℝ) + t ≤ -(7 / 2 : ℝ) := by linarith [ht_bd.1]
        have hn2 : ¬(7 / 2 : ℝ) ≤ (7 / 2 : ℝ) + t := by linarith
        have heval : F (7 / 2 + t) = fM (7 / 2 + t) := by simp [F, hn1, hn2]
        rw [heval]
        exact ht_m
      · have hn1 : ¬(7 / 2 : ℝ) + t ≤ -(7 / 2 : ℝ) := by linarith
        have hge : (7 / 2 : ℝ) ≤ (7 / 2 : ℝ) + t := by linarith
        have heval : F (7 / 2 + t) = fR (7 / 2 + t) := by simp [F, hn1, hge]
        rw [heval]
        exact ht_r
    · have hev : F =ᶠ[𝓝 s] fR := by
        filter_upwards [Ioi_mem_nhds hgt_r] with t ht
        have ht_gt : (7 / 2 : ℝ) < t := ht
        have hn1 : ¬t ≤ -(7 / 2 : ℝ) := by linarith
        have hge : (7 / 2 : ℝ) ≤ t := le_of_lt ht_gt
        simp [F, hn1, hge]
      refine ((hfR s (le_of_lt hgt_r)).congr_of_eventuallyEq hev).congr_deriv ?_
      have hn1 : ¬s ≤ -(7 / 2 : ℝ) := by linarith
      have hge : (7 / 2 : ℝ) ≤ s := le_of_lt hgt_r
      simp [dF, hn1, hge]

private theorem hasDerivAt_shootSolAux (a s : ℝ) :
    HasDerivAt (shootSolAux a) (shootSolDeriv1 a s) s := by
  set M := shootThreshold a
  have hM : 0 ≤ M := shootThreshold_nonneg a
  have hfL_d : ∀ t ≤ -(7 / 2 : ℝ),
      HasDerivAt (fun u ↦ rawCore M a (-(7 / 2)) + rawDeriv1 M a (-(7 / 2)) * (u + 7 / 2) +
        (1 / 2 : ℝ) * rawDeriv2 M a (-(7 / 2)) * (u + 7 / 2) ^ 2)
        (rawDeriv1 M a (-(7 / 2)) + rawDeriv2 M a (-(7 / 2)) * (t + 7 / 2)) t := by
    intro t _
    have hsh : HasDerivAt (fun u : ℝ ↦ u + 7 / 2) 1 t := (hasDerivAt_id t).add_const (7 / 2 : ℝ)
    have hd := ((hasDerivAt_const t (rawCore M a (-(7 / 2)))).add
      (hsh.const_mul (rawDeriv1 M a (-(7 / 2))))).add
      ((hsh.pow 2).const_mul ((1 / 2 : ℝ) * rawDeriv2 M a (-(7 / 2))))
    change HasDerivAt (fun u ↦ rawCore M a (-(7 / 2)) + rawDeriv1 M a (-(7 / 2)) * (u + 7 / 2) +
      (1 / 2 : ℝ) * rawDeriv2 M a (-(7 / 2)) * (u + 7 / 2) ^ 2) _ t at hd
    exact hd.congr_deriv (by ring)
  have hfR_d : ∀ t ≥ (7 / 2 : ℝ),
      HasDerivAt (fun u ↦ rawCore M a (7 / 2) + rawDeriv1 M a (7 / 2) * (u - 7 / 2) +
        (1 / 2 : ℝ) * rawDeriv2 M a (7 / 2) * (u - 7 / 2) ^ 2)
        (rawDeriv1 M a (7 / 2) + rawDeriv2 M a (7 / 2) * (t - 7 / 2)) t := by
    intro t _
    have hsh : HasDerivAt (fun u : ℝ ↦ u - 7 / 2) 1 t := (hasDerivAt_id t).sub_const (7 / 2 : ℝ)
    have hd := ((hasDerivAt_const t (rawCore M a (7 / 2))).add
      (hsh.const_mul (rawDeriv1 M a (7 / 2)))).add
      ((hsh.pow 2).const_mul ((1 / 2 : ℝ) * rawDeriv2 M a (7 / 2)))
    change HasDerivAt (fun u ↦ rawCore M a (7 / 2) + rawDeriv1 M a (7 / 2) * (u - 7 / 2) +
      (1 / 2 : ℝ) * rawDeriv2 M a (7 / 2) * (u - 7 / 2) ^ 2) _ t at hd
    exact hd.congr_deriv (by ring)
  exact hasDerivAt_piecewise_three hfL_d
    (fun t ht ↦ hasDerivAt_rawCore hM a ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hfR_d (by ring) (by ring) (by ring) (by ring) s

private theorem hasDerivAt_shootSolDeriv1 (a s : ℝ) :
    HasDerivAt (shootSolDeriv1 a) (shootSolDeriv2 a s) s := by
  set M := shootThreshold a
  have hfL_d : ∀ t ≤ -(7 / 2 : ℝ),
      HasDerivAt (fun u ↦ rawDeriv1 M a (-(7 / 2)) + rawDeriv2 M a (-(7 / 2)) * (u + 7 / 2))
        (rawDeriv2 M a (-(7 / 2))) t := by
    intro t _
    have hd := (hasDerivAt_const t (rawDeriv1 M a (-(7 / 2)))).add
      (((hasDerivAt_id t).add_const (7 / 2 : ℝ)).const_mul (rawDeriv2 M a (-(7 / 2))))
    change HasDerivAt
      (fun u ↦ rawDeriv1 M a (-(7 / 2)) + rawDeriv2 M a (-(7 / 2)) * (u + 7 / 2)) _ t at hd
    exact hd.congr_deriv (by ring)
  have hfR_d : ∀ t ≥ (7 / 2 : ℝ),
      HasDerivAt (fun u ↦ rawDeriv1 M a (7 / 2) + rawDeriv2 M a (7 / 2) * (u - 7 / 2))
        (rawDeriv2 M a (7 / 2)) t := by
    intro t _
    have hd := (hasDerivAt_const t (rawDeriv1 M a (7 / 2))).add
      (((hasDerivAt_id t).sub_const (7 / 2 : ℝ)).const_mul (rawDeriv2 M a (7 / 2)))
    change HasDerivAt
      (fun u ↦ rawDeriv1 M a (7 / 2) + rawDeriv2 M a (7 / 2) * (u - 7 / 2)) _ t at hd
    exact hd.congr_deriv (by ring)
  exact hasDerivAt_piecewise_three hfL_d
    (fun t ht ↦ hasDerivAt_rawDeriv1 M a ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hfR_d (by ring) rfl (by ring) rfl s

private theorem continuous_shootSolDeriv2 (a : ℝ) : Continuous (shootSolDeriv2 a) := by
  set M := shootThreshold a
  have hc_mid : Continuous (rawDeriv2 M a) := continuous_rawDeriv2 M a
  have h1 : Continuous fun s : ℝ ↦
      if (7 / 2 : ℝ) ≤ s then rawDeriv2 M a (7 / 2) else rawDeriv2 M a s := by
    refine Continuous.if_le continuous_const hc_mid continuous_const continuous_id ?_
    intro s hs
    rw [hs]
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const fun s hs ↦ by
    subst hs
    have hn : ¬(7 / 2 : ℝ) ≤ -(7 / 2 : ℝ) := by norm_num
    simp [hn]

/-- Existence of the global $C^2(\mathbb{R})$ radial shooting family $v_a$ solving the
singular radial Brezis–Nirenberg initial-value problem on $(0, 7/2)$ with $v_a(0) = a$,
$v_a'(0) = 0$, Volterra and integrated flux representations on $[0, 7/2]$, and local
Lipschitz continuous dependence on $a \in (0, A]$. -/
theorem exists_shootSol_family :
    ∃ v : ℝ → ℝ → ℝ,
      (∀ a, ContDiff ℝ 2 (v a)) ∧
      (∀ a, v a 0 = a) ∧
      (∀ a, deriv (v a) 0 = 0) ∧
      (∀ a, 0 < a → ∀ s ∈ Ioo (0 : ℝ) (7 / 2),
        deriv (deriv (v a)) s + 2 / s * deriv (v a) s + v a s + (v a s) ^ 5 = 0) ∧
      (∀ a, 0 < a → ∀ s ∈ Icc (0 : ℝ) (7 / 2),
        v a s = a - s ^ 2 * ∫ τ in (0 : ℝ)..1,
          (1 - τ) * τ * (v a (s * τ) + (v a (s * τ)) ^ 5)) ∧
      (∀ a, 0 < a → ∀ s ∈ Icc (0 : ℝ) (7 / 2),
        s ^ 2 * deriv (v a) s = -∫ t in (0 : ℝ)..s, t ^ 2 * (v a t + (v a t) ^ 5)) ∧
      (∀ A, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Ioc 0 A, ∀ b ∈ Ioc 0 A,
        ∀ s ∈ Icc (0 : ℝ) (7 / 2), |v a s - v b s| ≤ K * |a - b|) := by
  refine ⟨shootSolAux, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have hd1_eq : deriv (shootSolAux a) = shootSolDeriv1 a :=
      funext fun s ↦ (hasDerivAt_shootSolAux a s).deriv
    have hd2_eq : deriv (deriv (shootSolAux a)) = shootSolDeriv2 a := by
      rw [hd1_eq]
      exact funext fun s ↦ (hasDerivAt_shootSolDeriv1 a s).deriv
    have hc1 : ContDiff ℝ 1 (deriv (shootSolAux a)) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨?_, fun h ↦ absurd h (by decide), ?_⟩
      · rw [hd1_eq]
        exact fun s ↦ (hasDerivAt_shootSolDeriv1 a s).differentiableAt
      · rw [contDiff_zero, hd2_eq]
        exact continuous_shootSolDeriv2 a
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun s ↦ (hasDerivAt_shootSolAux a s).differentiableAt,
      fun h ↦ absurd h (by decide), hc1⟩
  · intro a
    rw [shootSolAux_eq_rawCore (by norm_num)]
    simpa using rawCore_volterra (shootThreshold_nonneg a) a (show (0 : ℝ) ∈ SymDom by norm_num)
  · intro a
    rw [(hasDerivAt_shootSolAux a 0).deriv]
    simp [shootSolDeriv1, show ¬(0 : ℝ) ≤ -(7 / 2 : ℝ) by norm_num,
      show ¬(7 / 2 : ℝ) ≤ (0 : ℝ) by norm_num, rawDeriv1]
  · intro a ha s hs
    set M := shootThreshold a
    have hM_ge : a + a ^ 3 + 2 ≤ M := by
      dsimp only [M, shootThreshold]
      rw [abs_of_pos ha]
    have hd1_eq : deriv (shootSolAux a) = shootSolDeriv1 a :=
      funext fun t ↦ (hasDerivAt_shootSolAux a t).deriv
    have hn1 : ¬s ≤ -(7 / 2 : ℝ) := by linarith [hs.1]
    have hn2 : ¬(7 / 2 : ℝ) ≤ s := not_le_of_gt hs.2
    have hd2_s : deriv (deriv (shootSolAux a)) s = rawDeriv2 M a s := by
      rw [hd1_eq, (hasDerivAt_shootSolDeriv1 a s).deriv]
      simp [shootSolDeriv2, M, hn1, hn2]
    have hd1_s : deriv (shootSolAux a) s = rawDeriv1 M a s := by
      rw [(hasDerivAt_shootSolAux a s).deriv]
      simp [shootSolDeriv1, M, hn1, hn2]
    have habs : |rawCore M a s| ≤ M :=
      le_of_lt (rawCore_abs_lt_M ha hM_ge s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hode := rawCore_ode_clamp M a ⟨hs.1, by linarith [hs.2]⟩
    rw [clampNL_eq_of_abs_le habs] at hode
    rw [hd2_s, hd1_s, shootSolAux_eq_rawCore ⟨by linarith [hs.1], le_of_lt hs.2⟩]
    linarith
  · intro a ha s hs
    set M := shootThreshold a
    have hM_ge : a + a ^ 3 + 2 ≤ M := by
      dsimp only [M, shootThreshold]
      rw [abs_of_pos ha]
    rw [shootSolAux_eq_rawCore ⟨by linarith [hs.1], hs.2⟩,
      rawCore_volterra (shootThreshold_nonneg a) a ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 2
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hτ
    have hst : s * τ ∈ Icc (0 : ℝ) (7 / 2) :=
      ⟨mul_nonneg hs.1 (le_of_lt hτ.1), by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩
    have habs : |rawCore M a (s * τ)| ≤ M :=
      le_of_lt (rawCore_abs_lt_M ha hM_ge (s * τ) ⟨by linarith [hst.1], by linarith [hst.2]⟩)
    rw [clampNL_eq_of_abs_le habs, shootSolAux_eq_rawCore ⟨by linarith [hst.1], hst.2⟩]
  · intro a ha s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · set M := shootThreshold a
      have hM_ge : a + a ^ 3 + 2 ≤ M := by
        dsimp only [M, shootThreshold]
        rw [abs_of_pos ha]
      have hd1_clean : deriv (shootSolAux a) s = rawDeriv1 M a s := by
        rw [(hasDerivAt_shootSolAux a s).deriv]
        by_cases h2 : (7 / 2 : ℝ) ≤ s
        · obtain rfl : s = 7 / 2 := le_antisymm hs.2 h2
          simp [shootSolDeriv1, M, show ¬(7 / 2 : ℝ) ≤ -(7 / 2 : ℝ) by norm_num]
        · simp [shootSolDeriv1, M, show ¬s ≤ -(7 / 2 : ℝ) by linarith, h2]
      rw [hd1_clean, rawDeriv1_eq_of_ne_zero M a (ne_of_gt hs_pos),
        show s ^ 2 * (-(s ^ 2)⁻¹ * ∫ t in (0 : ℝ)..s, t ^ 2 * clampNL M (rawCore M a t)) =
          -∫ t in (0 : ℝ)..s, t ^ 2 * clampNL M (rawCore M a t) by field_simp [ne_of_gt hs_pos]]
      congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (le_of_lt hs_pos)] at ht
      have ht_icc : t ∈ Icc (0 : ℝ) (7 / 2) := ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
      have habs : |rawCore M a t| ≤ M :=
        le_of_lt (rawCore_abs_lt_M ha hM_ge t ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩)
      rw [clampNL_eq_of_abs_le habs, shootSolAux_eq_rawCore ⟨by linarith [ht_icc.1], ht_icc.2⟩]
  · intro A hA
    set MA := A + A ^ 3 + 2
    refine ⟨2 * Real.exp (4 * bieleckiMu MA), by positivity, fun a ha b hb s hs ↦ ?_⟩
    have hs_sym : s ∈ SymDom := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hle_MA : ∀ {c : ℝ}, c ∈ Ioc 0 A → c + c ^ 3 + 2 ≤ MA := fun hc ↦ by
      dsimp only [MA]
      linarith [hc.2, pow_le_pow_left₀ (le_of_lt hc.1) hc.2 3]
    have heq_MA : ∀ {c : ℝ}, c ∈ Ioc 0 A → shootSolAux c s = rawCore MA c s := fun hc ↦ by
      rw [shootSolAux_eq_rawCore ⟨by linarith [hs.1], hs.2⟩]
      refine rawCore_eq_of_ge_threshold hc.1 ?_ (hle_MA hc) s hs_sym
      dsimp only [shootThreshold]
      rw [abs_of_pos hc.1]
    rw [heq_MA ha, heq_MA hb]
    exact rawCore_lipschitz_a (by positivity) a b hs_sym

/-- Global $C^2(\mathbb{R})$ radial shooting solution $v_a$ solving
$v_a''(s) + \frac{2}{s} v_a'(s) + v_a(s) + v_a(s)^5 = 0$ on $(0, 7/2)$ with $v_a(0) = a$ and
$v_a'(0) = 0$. -/
noncomputable def shootSol : ℝ → ℝ → ℝ :=
  Classical.choose exists_shootSol_family

/-- Global $C^2(\mathbb{R})$ smoothness of `shootSol a` for every $a \in \mathbb{R}$. -/
theorem contDiff_shootSol (a : ℝ) : ContDiff ℝ 2 (shootSol a) :=
  (Classical.choose_spec exists_shootSol_family).1 a

/-- Initial value $v_a(0) = a$. -/
@[simp]
theorem shootSol_zero (a : ℝ) : shootSol a 0 = a :=
  (Classical.choose_spec exists_shootSol_family).2.1 a

/-- Initial slope $v_a'(0) = 0$. -/
@[simp]
theorem deriv_shootSol_zero (a : ℝ) : deriv (shootSol a) 0 = 0 :=
  (Classical.choose_spec exists_shootSol_family).2.2.1 a

/-- For $a > 0$, `shootSol a` satisfies the untruncated radial Brezis–Nirenberg ODE
$v_a''(s) + \frac{2}{s} v_a'(s) + v_a(s) + v_a(s)^5 = 0$ on $(0, 7/2)$. -/
theorem shootSol_ode {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (7 / 2)) :
    deriv (deriv (shootSol a)) s + 2 / s * deriv (shootSol a) s +
      shootSol a s + (shootSol a s) ^ 5 = 0 :=
  (Classical.choose_spec exists_shootSol_family).2.2.2.1 a ha s hs

/-- Volterra integral representation of `shootSol a` ($a > 0$) on $[0, 7/2]$. -/
theorem shootSol_volterra {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (7 / 2)) :
    shootSol a s = a - s ^ 2 * ∫ τ in (0 : ℝ)..1,
      (1 - τ) * τ * (shootSol a (s * τ) + (shootSol a (s * τ)) ^ 5) :=
  (Classical.choose_spec exists_shootSol_family).2.2.2.2.1 a ha s hs

/-- Integrated flux formula $s^2 v_a'(s) = -\int_0^s t^2 (v_a(t) + v_a(t)^5)\,dt$ on $[0, 7/2]$
for $a > 0$. -/
theorem sq_mul_deriv_shootSol {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (7 / 2)) :
    s ^ 2 * deriv (shootSol a) s =
      -∫ t in (0 : ℝ)..s, t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) :=
  (Classical.choose_spec exists_shootSol_family).2.2.2.2.2.1 a ha s hs

/-- Local Lipschitz continuous dependence of `shootSol a s` on $a \in (0, A]$ uniformly for
$s \in [0, 7/2]$. -/
theorem shootSol_lipschitz_on_Icc {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Ioc 0 A, ∀ b ∈ Ioc 0 A, ∀ s ∈ Icc (0 : ℝ) (7 / 2),
      |shootSol a s - shootSol b s| ≤ K * |a - b| :=
  (Classical.choose_spec exists_shootSol_family).2.2.2.2.2.2 A hA

end Papers.arxiv_2601_08098

end
