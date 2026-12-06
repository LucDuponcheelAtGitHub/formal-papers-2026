module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_16100.Parameters
public import Papers.arxiv_2609_16100.RegCurvatureBlocks
public import Papers.arxiv_2609_16100.SmoothApproximation
public import Papers.arxiv_2609_16100.SmoothRegularization

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2609_16100.AnalyticCutoff
import Papers.arxiv_2609_16100.Barrier
import Papers.arxiv_2609_16100.Curvature
import Papers.arxiv_2609_16100.TiltedDensity
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global Bakry--Émery Curvature Lower Bound of the Regularized Barrier Weight

This module establishes the global Bakry--Émery curvature lower bound
`(1 / 2 - ε) • matrixBlockMetric M g ≤ matrixCurvature M g` on all of `EuclideanSpace ℝ (Fin n)`
for the global real-analytic regularized matrix weight
`M = regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n) (partialRadius L d n) A s`.

## Main declarations

- `Papers.«arxiv-2609.16100».regMatrixWeight_matrixCurvature_ge`: global Bakry--Émery curvature
  lower bound `(1 / 2 - ε) • matrixBlockMetric M g ≤ matrixCurvature M g` for suitable `γ ≥ γ_min`
  and all `K ≥ K₀`, `β > 0`, `g : EuclideanSpace ℝ (Fin n)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Nat

namespace Papers.arxiv_2609_16100

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev eVec {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i 1
private abbrev qFn (N : ℕ) (b α r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) : Euc n → ℝ :=
  fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)
private abbrev hessAt {n : ℕ} (f : Euc n → ℝ) (g : Euc n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) g (eVec i) (eVec j)

/-! ### Section 4: Region 1 (`q(g) < a'`) Curvature Estimate -/

private def reg1Const (b α r qstar : ℝ) (N d : ℕ) : ℝ :=
  let M_R := (1 - qstar)⁻¹
  let M_g := (d : ℝ) * (2 * b * qstar + α * ∑ j ∈ Finset.Icc 2 N, 2 * qstar ^ (2 * j - 1)) * (1 / r)
  let M_h := 2 * b * (d : ℝ) * (1 / r) ^ 2 +
    α * ∑ k ∈ Finset.Icc 2 N, 2 * (2 * k - 1 : ℝ) * (d : ℝ) * (1 / r) ^ 2
  let C_Rs := qstar * M_R ^ 2
  let C_B := 1 / r + M_g * qstar
  let C_E := C_Rs * C_B * M_R + M_R * C_B * M_R + M_R * (1 / r) * C_Rs
  C_E * (M_R ^ 2 * C_B + M_R ^ 2 * (1 / r)) + M_R ^ 2 * ((M_g ^ 2 + M_h) * qstar +
    2 * M_g * (1 / r))

private lemma reg1Const_nonneg {b α r qstar : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α) (hr : 0 < r)
    (hq0 : 0 < qstar) (hq1 : qstar < 1) (N d : ℕ) : 0 ≤ reg1Const b α r qstar N d := by
  dsimp only [reg1Const]
  have hM_R : 0 ≤ (1 - qstar)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  have hM_g : 0 ≤ (d : ℝ) * (2 * b * qstar +
      α * ∑ j ∈ Finset.Icc 2 N, 2 * qstar ^ (2 * j - 1)) * (1 / r) := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (add_nonneg (by positivity)
      (mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ by positivity)))) (by positivity)
  have hM_h : 0 ≤ 2 * b * (d : ℝ) * (1 / r) ^ 2 +
      α * ∑ k ∈ Finset.Icc 2 N, 2 * (2 * k - 1 : ℝ) * (d : ℝ) * (1 / r) ^ 2 := by
    refine add_nonneg (by positivity) (mul_nonneg hα (Finset.sum_nonneg fun k hk ↦ ?_))
    have : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast this
      linarith
    positivity
  positivity

private lemma barrier_quad_le {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {s : ℝ} (hs : |s| ≤ 1) {g : Euc n} (hg : g ∈ barrierDomain (partialRadius L d n) A s)
    (z : Fin n → Fin d → ℝ) :
    let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
    let D k := (s / r) • A k; let Rs_ex := CFC.sqrt (barrierResolvent r A s g)
    let E_ex k := Rs_ex * D k * Rs_ex
    ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((E_ex j * E_ex i) *ᵥ z j) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n, z i ⬝ᵥ z i) +
      ∑ i : Fin n, ∑ j : Fin n,
        hessAt (fun y ↦ barrierPotential b α (s • rescaledMatrix r A y)) g i j * (z i ⬝ᵥ z j) := by
  intro r b α D Rs_ex E_ex
  have hle := Matrix.le_iff.mp (barrier_normalized_block_le hn hnd hL hA_herm hA_norm hs hg)
  let Vg := fun y ↦ barrierPotential b α (s • rescaledMatrix r A y)
  have hmat : ((Matrix.of fun i j ↦ hessAt Vg g i j) ⊗ₖ (1 : Mat d) +
      (1 / 2 : ℝ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) -
      matrixOfBlocks (fun i j ↦ E_ex j * E_ex i) =
      matrixOfBlocks fun i j ↦ (hessAt Vg g i j + if i = j then (1 / 2 : ℝ) else 0) • 1 -
        E_ex j * E_ex i := by
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, matrixOfBlocks_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff, smul_eq_mul]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> ring
  have hnn := hle.dotProduct_mulVec_nonneg (Function.uncurry z)
  rw [star_trivial, hmat, dotProduct_matrixOfBlocks_mulVec] at hnn
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_ite_dot] at hnn
  linarith

private lemma reg1_perturbation_norm_le {a' b₁ b₂ γ : ℝ} (hb₁0 : 0 ≤ b₁) (hb₁ : b₁ = a' + 1)
    (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (hr : 0 < r)
    {n d : ℕ} {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {s qstar : ℝ} (hs : |s| ≤ 1) (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    {g : Euc n} (hg_lt : qFn N b α r A s g < a') (i j : Fin n) :
    let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
    let R := regResolvent b₁ γ N b α r A s g; let Rs := CFC.sqrt R; let χ := analyticCutoff b₁ γ
    let B k := χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y
    let H_Y := (deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j) +
      deriv χ (q g) * hessAt q g i j) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
      (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j
    let E k := Rs * B k * Rs
    let Rs_ex := CFC.sqrt (barrierResolvent r A s g); let E_ex k := Rs_ex * D k * Rs_ex
    ‖(E j * E i + Rs * H_Y * Rs) - E_ex j * E_ex i‖ ≤
      reg1Const b α r qstar N d * (γ ^ 2 * Real.exp (-γ)) := by
  intro q Y D R Rs χ B H_Y E Rs_ex E_ex
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hYq : ‖Y‖ ≤ qstar := hcontain hY (by linarith)
  have hY1 : ‖Y‖ ≤ 1 := hYq.trans hq1.le
  let M_R := (1 - qstar)⁻¹
  let M_g := (d : ℝ) * (2 * b * qstar + α * ∑ k ∈ Finset.Icc 2 N, 2 * qstar ^ (2 * k - 1)) * (1 / r)
  let M_h := 2 * b * (d : ℝ) * (1 / r) ^ 2 +
    α * ∑ k ∈ Finset.Icc 2 N, 2 * (2 * k - 1 : ℝ) * (d : ℝ) * (1 / r) ^ 2
  let τ := γ ^ 2 * Real.exp (-γ)
  have hMR1 : 1 ≤ M_R := one_le_inv₀ (sub_pos.mpr hq1) |>.mpr (by linarith)
  have hMR0 : 0 ≤ M_R := by linarith
  have hMg0 : 0 ≤ M_g := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (add_nonneg (by positivity)
      (mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ by positivity)))) (by positivity)
  have hMh0 : 0 ≤ M_h := by
    refine add_nonneg (by positivity) (mul_nonneg hα (Finset.sum_nonneg fun k hk ↦ ?_))
    have : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hRs_bd : ‖Rs‖ ≤ M_R := norm_sqrt_posDef_le
    (posDef_regResolvent hb₁0 hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g) hMR1
    (norm_regResolvent_le hb₁0 hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g)
  have hRex_pd : (barrierResolvent r A s g).PosDef := by
    rw [barrierResolvent_apply]; exact (posDef_one_sub_of_norm_lt_one hY (hYq.trans_lt hq1)).1.inv
  have hRsex_bd : ‖Rs_ex‖ ≤ M_R := norm_sqrt_posDef_le hRex_pd hMR1 (by
    rw [barrierResolvent_apply]; exact norm_inv_one_sub_le hY hq1 hYq)
  have hD_bd k : ‖D k‖ ≤ 1 / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact (mul_le_of_le_one_right (by positivity) (hA_norm k)).trans
      (div_le_div_of_nonneg_right hs hr.le)
  have h1sub : 1 - χ (q g) ≤ Real.exp (-γ) := (one_sub_analyticCutoff_le_exp b₁ γ (q g)).trans
    (Real.exp_le_exp.mpr (by nlinarith))
  have h1sub_τ : 1 - χ (q g) ≤ τ :=
    h1sub.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith))
  have hχ'_bd : |deriv χ (q g)| ≤ γ * Real.exp (-γ) :=
    (abs_deriv_analyticCutoff_le_one_sub (by linarith) b₁ (q g)).trans
      (mul_le_mul_of_nonneg_left h1sub (by linarith))
  have hχ'_τ : |deriv χ (q g)| ≤ τ := hχ'_bd.trans
    (mul_le_mul_of_nonneg_right (by nlinarith : γ ≤ γ ^ 2) (Real.exp_pos _).le)
  have hχ'_1 : |deriv χ (q g)| ≤ 1 := hχ'_bd.trans (by
    have hγe : γ ≤ Real.exp γ := by linarith [Real.add_one_le_exp γ]
    calc γ * Real.exp (-γ) ≤ Real.exp γ * Real.exp (-γ) :=
          mul_le_mul_of_nonneg_right hγe (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hχ''_τ : |deriv (deriv χ) (q g)| ≤ τ :=
    (abs_deriv_deriv_analyticCutoff_le_one_sub (by linarith) b₁ (q g)).trans
      (mul_le_mul_of_nonneg_left h1sub (by positivity))
  have hgrad k : |fderiv ℝ q g (eVec k)| ≤ M_g :=
    abs_fderiv_taylor_le hb.le hα hr hs hA_norm g hYq k
  have hhess : |hessAt q g i j| ≤ M_h := abs_hess_taylor_le N hb.le hα hr hs hA_norm g hY1 i j
  have hRs_diff : ‖Rs - Rs_ex‖ ≤ (qstar * M_R ^ 2) * τ := by
    have h1 : Rs = CFC.sqrt (1 - χ (q g) • Y)⁻¹ := by
      dsimp only [Rs, R, χ, q, Y]; rw [regResolvent_def, cutoffRescaledMatrix_def]
    have h2 : Rs_ex = CFC.sqrt (1 - Y)⁻¹ := by
      dsimp only [Rs_ex, Y]; rw [barrierResolvent_apply]
    rw [h1, h2]
    exact (norm_sqrt_inv_sub_le hY hq0 hq1 hYq (analyticCutoff_nonneg b₁ γ (q g))
      (analyticCutoff_le_one b₁ γ (q g))).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1sub_τ hq0.le) (sq_nonneg M_R)).trans_eq (by ring))
  let C_B := 1 / r + M_g * qstar
  have hCB0 : 0 ≤ C_B := by positivity
  have hB_bd k : ‖B k‖ ≤ C_B := (norm_add_le _ _).trans (add_le_add
    ((norm_smul _ _).trans_le (by
      rw [Real.norm_of_nonneg (analyticCutoff_nonneg b₁ γ (q g))]
      exact (mul_le_mul (analyticCutoff_le_one b₁ γ (q g)) (hD_bd k) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)))
    ((norm_smul _ _).trans_le (by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hχ'_1 (hgrad k) (abs_nonneg _) zero_le_one) hYq
        (norm_nonneg _) (by positivity)).trans_eq (by ring))))
  have hB_diff k : ‖B k - D k‖ ≤ C_B * τ := by
    have heq : B k - D k = (χ (q g) - 1) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y := by
      dsimp only [B]; rw [sub_smul, one_smul]; abel
    have h1 : ‖(χ (q g) - 1) • D k‖ ≤ τ * (1 / r) := by
      rw [norm_smul, Real.norm_eq_abs, show |χ (q g) - 1| = 1 - χ (q g) by
        rw [abs_of_nonpos (sub_nonpos.mpr (analyticCutoff_le_one b₁ γ (q g)))]; ring]
      exact mul_le_mul h1sub_τ (hD_bd k) (norm_nonneg _) hτ0
    have h2 : ‖(deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y‖ ≤ τ * M_g * qstar := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul hχ'_τ (hgrad k) (abs_nonneg _) hτ0) hYq (norm_nonneg _)
        (by positivity)
    rw [heq]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_B]; ring)
  have hE_bd k : ‖E k‖ ≤ M_R ^ 2 * C_B :=
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hRs_bd
      (norm_nonneg _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul hRs_bd (hB_bd k) (norm_nonneg _) hMR0) hMR0).trans_eq
        (by ring))
  have hEex_bd k : ‖E_ex k‖ ≤ M_R ^ 2 * (1 / r) :=
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hRsex_bd
      (norm_nonneg _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul hRsex_bd (hD_bd k) (norm_nonneg _) hMR0) hMR0).trans_eq
        (by ring))
  let C_Rs := qstar * M_R ^ 2
  let C_E := C_Rs * C_B * M_R + M_R * C_B * M_R + M_R * (1 / r) * C_Rs
  have hE_diff k : ‖E k - E_ex k‖ ≤ C_E * τ := by
    have heq : E k - E_ex k =
        (Rs - Rs_ex) * B k * Rs + Rs_ex * (B k - D k) * Rs + Rs_ex * D k * (Rs - Rs_ex) := by
      dsimp only [E, E_ex]; noncomm_ring
    rw [heq]
    have h1 : ‖(Rs - Rs_ex) * B k * Rs‖ ≤ (C_Rs * C_B * M_R) * τ :=
      ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hRs_bd
        (norm_nonneg _) (by positivity))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul hRs_diff (hB_bd k) (norm_nonneg _) (by positivity))
          hMR0).trans_eq (by dsimp only [C_Rs]; ring))
    have h2 : ‖Rs_ex * (B k - D k) * Rs‖ ≤ (M_R * C_B * M_R) * τ :=
      ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hRs_bd
        (norm_nonneg _) (by positivity))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul hRsex_bd (hB_diff k) (norm_nonneg _) hMR0)
          hMR0).trans_eq (by ring))
    have h3 : ‖Rs_ex * D k * (Rs - Rs_ex)‖ ≤ (M_R * (1 / r) * C_Rs) * τ :=
      ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hRs_diff
        (norm_nonneg _) (by positivity))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul hRsex_bd (hD_bd k) (norm_nonneg _) hMR0)
          (by positivity)).trans_eq (by dsimp only [C_Rs]; ring))
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
      h3)).trans_eq (by dsimp only [C_E]; ring)
  have hEE_diff : ‖E j * E i - E_ex j * E_ex i‖ ≤
      C_E * (M_R ^ 2 * C_B + M_R ^ 2 * (1 / r)) * τ := by
    have heq : E j * E i - E_ex j * E_ex i = (E j - E_ex j) * E i + E_ex j * (E i - E_ex i) := by
      noncomm_ring
    have h1 : ‖(E j - E_ex j) * E i‖ ≤ (C_E * τ) * (M_R ^ 2 * C_B) :=
      (norm_mul_le _ _).trans
        (mul_le_mul (hE_diff j) (hE_bd i) (norm_nonneg _) (by positivity))
    have h2 : ‖E_ex j * (E i - E_ex i)‖ ≤ (M_R ^ 2 * (1 / r)) * (C_E * τ) :=
      (norm_mul_le _ _).trans
        (mul_le_mul (hEex_bd j) (hE_diff i) (norm_nonneg _) (by positivity))
    rw [heq]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hHY_bd : ‖Rs * H_Y * Rs‖ ≤
      M_R ^ 2 * ((M_g ^ 2 + M_h) * qstar + 2 * M_g * (1 / r)) * τ := by
    have hH : ‖H_Y‖ ≤ ((M_g ^ 2 + M_h) * qstar + 2 * M_g * (1 / r)) * τ := by
      dsimp only [H_Y]
      have h1a : |deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j)| ≤
          τ * M_g * M_g := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hχ''_τ (hgrad i) (abs_nonneg _) hτ0) (hgrad j)
          (abs_nonneg _) (by positivity)
      have h1b : |deriv χ (q g) * hessAt q g i j| ≤ τ * M_h := by
        rw [abs_mul]; exact mul_le_mul hχ'_τ hhess (abs_nonneg _) hτ0
      have h1 : ‖(deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j) +
          deriv χ (q g) * hessAt q g i j) • Y‖ ≤ (τ * M_g * M_g + τ * M_h) * qstar := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h1a h1b)) hYq (norm_nonneg _)
          (by positivity)
      have h2 : ‖(deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i‖ ≤ τ * M_g * (1 / r) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul hχ'_τ (hgrad j) (abs_nonneg _) hτ0) (hD_bd i)
          (norm_nonneg _) (by positivity)
      have h3 : ‖(deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j‖ ≤ τ * M_g * (1 / r) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul hχ'_τ (hgrad i) (abs_nonneg _) hτ0) (hD_bd j)
          (norm_nonneg _) (by positivity)
      exact ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)
    exact ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hRs_bd (norm_nonneg _)
      (by positivity))).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul hRs_bd hH (norm_nonneg _) hMR0) hMR0).trans_eq (by ring))
  rw [show (E j * E i + Rs * H_Y * Rs) - E_ex j * E_ex i =
      (E j * E i - E_ex j * E_ex i) + Rs * H_Y * Rs by abel]
  exact ((norm_add_le _ _).trans (add_le_add hEE_diff hHY_bd)).trans_eq
    (by dsimp only [reg1Const, M_R, M_g, M_h, C_Rs, C_B, C_E, τ]; ring)

private lemma reg1_block_quad_nonneg {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {s : ℝ} (hs : |s| ≤ 1) {qstar a a' b₁ b₂ γ K β ε : ℝ} {N : ℕ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1) (hb₁0 : 0 ≤ b₁) (hb₁ : b₁ = a' + 1) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) (hK : 0 ≤ K) (hβ : 0 < β) (hN : 1 ≤ N)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian →
      taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / bParam L d n) ≤ qstar)
    (hhess_err : alphaParam L d n * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
      (d : ℝ) * ((n : ℝ) * s ^ 2 / (partialRadius L d n) ^ 2) ≤ ε / 2)
    (hγ_err : (n : ℝ) * reg1Const (bParam L d n) (alphaParam L d n) (partialRadius L d n)
      qstar N d * (γ ^ 2 * Real.exp (-γ)) ≤ ε / 2)
    {g : Euc n} (hg_lt : qFn N (bParam L d n) (alphaParam L d n) (partialRadius L d n) A s g < a')
    (z : Fin n → Fin d → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ (regNormBlock a β b₁ γ K N (bParam L d n)
      (alphaParam L d n) (partialRadius L d n) A s ε g i j *ᵥ z j) := by
  let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
  have hr : 0 < r := partialRadius_pos hn hnd hL
  have hb : 0 < b := bParam_pos hn hnd hL
  have hα : 0 < α := alphaParam_pos hn hnd hL
  have hY : (s • rescaledMatrix r A g).IsHermitian :=
    herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hYq : ‖s • rescaledMatrix r A g‖ ≤ qstar := hcontain hY (by linarith)
  have hg_dom : g ∈ barrierDomain r A s := mem_barrierDomain_iff.mpr (hYq.trans_lt hq1)
  have hz_nn : 0 ≤ ∑ i : Fin n, z i ⬝ᵥ z i :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [regNormBlock_quad_eq]
  have hbar := barrier_quad_le hn hnd hL hA_herm hA_norm hs hg_dom z
  have hdiff_hess : (∑ i : Fin n, ∑ j : Fin n,
      hessAt (fun y ↦ barrierPotential b α (s • rescaledMatrix r A y)) g i j * (z i ⬝ᵥ z j)) -
      (∑ i : Fin n, ∑ j : Fin n, hessAt (qFn N b α r A s) g i j * (z i ⬝ᵥ z j)) ≤
      (ε / 2) * ∑ i : Fin n, z i ⬝ᵥ z i := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        hessAt (fun y ↦ barrierPotential b α (s • rescaledMatrix r A y)) g i j * (z i ⬝ᵥ z j)) -
        (∑ i : Fin n, ∑ j : Fin n, hessAt (qFn N b α r A s) g i j * (z i ⬝ᵥ z j)) =
        ∑ c : Fin d, ∑ i : Fin n, ∑ j : Fin n, z i c * z j c *
          (hessAt (fun y ↦ barrierPotential b α (s • rescaledMatrix r A y)) g i j -
            hessAt (qFn N b α r A s) g i j) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
      exact sum_quad_eq_sum_c _ z
    rw [h1]
    calc ∑ c : Fin d, ∑ i : Fin n, ∑ j : Fin n, z i c * z j c *
            (hessAt (fun y ↦ barrierPotential b α (s • rescaledMatrix r A y)) g i j -
              hessAt (qFn N b α r A s) g i j)
        ≤ ∑ c : Fin d, α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
            (∑ i : Fin n, ∑ j : Fin n,
              z i c * z j c * (((s / r) • A i) * ((s / r) • A j)).trace) :=
          Finset.sum_le_sum fun c _ ↦ barrierPotential_sub_taylorBarrierPotential_hessian_le
            hN hα.le hq0.le hq1 hA_herm hYq (fun i ↦ z i c)
      _ = α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
            ∑ i : Fin n, ∑ j : Fin n, (((s / r) • A i) * ((s / r) • A j)).trace * (z i ⬝ᵥ z j) := by
          rw [← Finset.mul_sum, ← sum_quad_eq_sum_c]
      _ ≤ α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
            ((d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i ⬝ᵥ z i) :=
          mul_le_mul_of_nonneg_left (sum_QD_le hr hA_herm hA_norm z) (by positivity)
      _ ≤ (ε / 2) * ∑ i : Fin n, z i ⬝ᵥ z i := by
          have h' : α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
              ((d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2)) ≤ ε / 2 := by
            linarith [show α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
              ((d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2)) =
              α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
              (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) by ring]
          calc _ = (α * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
                    ((d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2))) * ∑ i : Fin n, z i ⬝ᵥ z i := by ring
            _ ≤ (ε / 2) * ∑ i : Fin n, z i ⬝ᵥ z i := mul_le_mul_of_nonneg_right h' hz_nn
  have hramp_nn : 0 ≤ K * ∑ i : Fin n, ∑ j : Fin n,
      hessAt (fun y ↦ analyticConvexRamp a β (qFn N b α r A s y)) g i j * (z i ⬝ᵥ z j) := by
    have hD k : (((s / r) • A k) : Mat d).IsHermitian := herm_smul (hA_herm k) _
    have hq_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, hessAt (qFn N b α r A s) g i j * (z i ⬝ᵥ z j) :=
      (mul_nonneg (by positivity : 0 ≤ 2 * b) (QD_nonneg hD z)).trans
        (quad_hess_taylor_ge (N := N) (b := b) hα.le hA_herm s g z)
    exact mul_nonneg hK ((mul_nonneg (analyticRamp_nonneg a β _) hq_nn).trans
      (quad_hess_ramp_ge hβ A s g z))
  have hpert := block_quad_opNorm_le
    (fun i j ↦ _ - (CFC.sqrt (barrierResolvent r A s g) * ((s / r) • A j) *
      CFC.sqrt (barrierResolvent r A s g)) * (CFC.sqrt (barrierResolvent r A s g) *
      ((s / r) • A i) * CFC.sqrt (barrierResolvent r A s g)))
    (fun i j ↦ reg1_perturbation_norm_le hb₁0 hb₁ hb₂ hγ hb hα.le hr hA_herm hA_norm hs hq0 hq1
      hcontain hγ_conf hg_lt i j) z
  simp only [Matrix.sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib] at hpert
  have hγ' : (n : ℝ) * (reg1Const b α r qstar N d * (γ ^ 2 * Real.exp (-γ))) ≤ ε / 2 := by
    linarith [mul_assoc (n : ℝ) (reg1Const b α r qstar N d) (γ ^ 2 * Real.exp (-γ))]
  have hpert_ε : _ ≤ (ε / 2) * ∑ i : Fin n, z i ⬝ᵥ z i :=
    hpert.trans (mul_le_mul_of_nonneg_right hγ' hz_nn)
  dsimp only at hbar hpert_ε ⊢
  linarith

/-! ### Section 5: Region 2 (`a' ≤ q(g)`) Curvature Estimate -/

private lemma reg2_E_term_le {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} (hN : 1 ≤ N) {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Euc n) (z : Fin n → Fin d → ℝ),
      let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
      let Rs := CFC.sqrt (regResolvent b₁ γ N b α r A s g); let χ := analyticCutoff b₁ γ
      let E k := Rs * (χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y) * Rs
      ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((E j * E i) *ᵥ z j) ≤
        C * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
  let M_R := (1 - qstar)⁻¹; let C_Y := 1 + b₁ / b + 1 / b; let C_P := 2 * b + 2 * α * (N : ℝ)
  let C_2 := 4 * γ ^ 2 * M_R ^ 2 * (d : ℝ) ^ 2 * C_P ^ 2 *
    (C_Y ^ 2 * ((2 : ℕ) ! : ℝ) + C_Y ^ (4 * N + 2) * ((4 * N + 2)! : ℝ))
  have hMR0 : 0 ≤ M_R := inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  have hCY0 : 0 ≤ C_Y := by dsimp only [C_Y]; positivity
  have hCP0 : 0 ≤ C_P := by dsimp only [C_P]; positivity
  have hC20 : 0 ≤ C_2 := by dsimp only [C_2]; positivity
  refine ⟨2 * M_R ^ 2 + C_2, by positivity, fun g z ↦ ?_⟩
  intro q Y D Rs χ E; let R := regResolvent b₁ γ N b α r A s g; let P := taylorGradMatrix N b α Y
  have hχ0 : 0 ≤ χ (q g) := analyticCutoff_nonneg b₁ γ (q g)
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hD k : (D k).IsHermitian := herm_smul (hA_herm k) _
  have hP : P.IsHermitian := isHermitian_taylorGradMatrix N b α hY
  have hR_pd : R.PosDef := posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hR_bd : ‖R‖ ≤ M_R := norm_regResolvent_le hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hE_herm k : (E k).IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt R
    ((herm_smul (hD k) _).add (herm_smul hY _))
  have hE_le := (block_sq_le_trace hE_herm z).trans_eq (sum_trace_prod_eq_sum_c E z)
  have hE2_pref : 2 * deriv χ (q g) ^ 2 * (P * P).trace *
      ((Rs * Y * Rs) * (Rs * Y * Rs)).trace ≤ C_2 := by
    have hχ'2 : deriv χ (q g) ^ 2 ≤ γ ^ 2 * χ (q g) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_deriv_analyticCutoff_le_mul (γ := γ) (by linarith) b₁ (q g)) 2
      rw [sq_abs, mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by
        have h0 := analyticCutoff_nonneg b₁ γ (q g); have hle := analyticCutoff_le_one b₁ γ (q g)
        nlinarith) (sq_nonneg γ))
    have hRsY : ((Rs * Y * Rs) * (Rs * Y * Rs)).trace ≤ M_R ^ 2 * (d : ℝ) * ‖Y‖ ^ 2 :=
      (trace_sqrt_mul_sq_le hR_pd.posSemidef hY hR_bd).trans
        ((mul_le_mul_of_nonneg_left (trace_sq_le_mul_opNorm_sq hY)
          (sq_nonneg M_R)).trans_eq (by ring))
    have hP_tr := trace_sq_taylorGradMatrix_le hN hb.le hα hY
    have hcut2 := cutoff_mul_norm_pow_le (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq1 hcontain 2 g
    have hcut4 :=
      cutoff_mul_norm_pow_le (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq1 hcontain (4 * N + 2) g
    have hcomb : χ (q g) * ((1 + ‖Y‖ ^ (4 * N)) * ‖Y‖ ^ 2) ≤
        C_Y ^ 2 * ((2 : ℕ) ! : ℝ) + C_Y ^ (4 * N + 2) * ((4 * N + 2)! : ℝ) := by
      have hid : χ (q g) * ((1 + ‖Y‖ ^ (4 * N)) * ‖Y‖ ^ 2) =
          χ (q g) * ‖Y‖ ^ 2 + χ (q g) * ‖Y‖ ^ (4 * N + 2) := by rw [pow_add]; ring
      rw [hid]; exact add_le_add hcut2 hcut4
    calc 2 * deriv χ (q g) ^ 2 * (P * P).trace * ((Rs * Y * Rs) * (Rs * Y * Rs)).trace
        ≤ 2 * (γ ^ 2 * χ (q g)) * (2 * (d : ℝ) * C_P ^ 2 * (1 + ‖Y‖ ^ (4 * N))) *
            (M_R ^ 2 * (d : ℝ) * ‖Y‖ ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hχ'2 zero_le_two) hP_tr
            (trace_sq_nonneg hP) (by positivity)) hRsY
            (trace_sq_nonneg (Matrix.isHermitian_sqrt_mul_mul_sqrt R hY)) (by positivity)
      _ = 4 * γ ^ 2 * M_R ^ 2 * (d : ℝ) ^ 2 * C_P ^ 2 *
            (χ (q g) * ((1 + ‖Y‖ ^ (4 * N)) * ‖Y‖ ^ 2)) := by ring
      _ ≤ C_2 := mul_le_mul_of_nonneg_left hcomb (by positivity)
  refine hE_le.trans ?_
  rw [sum_trace_prod_eq_sum_c D z, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let WD := ∑ i : Fin n, z i c • D i
  have hWD : WD.IsHermitian := by
    simp only [WD, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      star_trivial, (hD _).eq]
  let W1 := χ (q g) • (Rs * WD * Rs)
  let W2 := (deriv χ (q g) * (P * WD).trace) • (Rs * Y * Rs)
  have hsplit : (∑ i : Fin n, z i c • E i) = W1 + W2 := by
    have hE_eq i : E i = χ (q g) • (Rs * D i * Rs) +
        (deriv χ (q g) * (P * D i).trace) • (Rs * Y * Rs) := by
      dsimp only [E, P, q, Y, D]; rw [fderiv_taylorBarrierPotential_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hE_eq, smul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [W1, WD, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
        Matrix.smul_mul, smul_comm (z _ c)]
    · simp only [W2, WD, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Finset.mul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  have hW1 : (W1 * W1).trace ≤ M_R ^ 2 * (WD * WD).trace := by
    dsimp only [W1]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul]
    have hχ2 : χ (q g) * χ (q g) ≤ 1 := by
      have := analyticCutoff_nonneg b₁ γ (q g); have := analyticCutoff_le_one b₁ γ (q g); nlinarith
    exact (mul_le_of_le_one_left (trace_sq_nonneg (Matrix.isHermitian_sqrt_mul_mul_sqrt R hWD))
      hχ2).trans (trace_sqrt_mul_sq_le hR_pd.posSemidef hWD hR_bd)
  have hW2 : 2 * (W2 * W2).trace ≤ C_2 * (WD * WD).trace := by
    dsimp only [W2]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul]
    have htr := trace_mul_sq_le hP hWD
    calc 2 * ((deriv χ (q g) * (P * WD).trace) * (deriv χ (q g) * (P * WD).trace) *
            ((Rs * Y * Rs) * (Rs * Y * Rs)).trace)
        = (2 * deriv χ (q g) ^ 2 * ((Rs * Y * Rs) * (Rs * Y * Rs)).trace) * (P * WD).trace ^ 2 := by
          ring
      _ ≤ (2 * deriv χ (q g) ^ 2 * ((Rs * Y * Rs) * (Rs * Y * Rs)).trace) *
            ((P * P).trace * (WD * WD).trace) :=
          mul_le_mul_of_nonneg_left htr (mul_nonneg (by positivity)
            (trace_sq_nonneg (Matrix.isHermitian_sqrt_mul_mul_sqrt R hY)))
      _ = (2 * deriv χ (q g) ^ 2 * (P * P).trace * ((Rs * Y * Rs) * (Rs * Y * Rs)).trace) *
            (WD * WD).trace := by ring
      _ ≤ C_2 * (WD * WD).trace := mul_le_mul_of_nonneg_right hE2_pref (trace_sq_nonneg hWD)
  rw [hsplit]
  have hW1h : W1.IsHermitian := herm_smul (Matrix.isHermitian_sqrt_mul_mul_sqrt R hWD) _
  have hW2h : W2.IsHermitian := herm_smul (Matrix.isHermitian_sqrt_mul_mul_sqrt R hY) _
  have hadd := trace_add_sq_le_two hW1h hW2h
  linarith [mul_le_mul_of_nonneg_left hW1 zero_le_two]

private lemma reg2_H1_H3_term_le {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} (hN : 1 ≤ N) {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Euc n) (z : Fin n → Fin d → ℝ),
      let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
      let Rs := CFC.sqrt (regResolvent b₁ γ N b α r A s g); let χ := analyticCutoff b₁ γ
      let H13 i j := (deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j)) • Y +
        (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
        (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j
      ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((Rs * H13 i j * Rs) *ᵥ z j) ≤
        C * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
  let M_R := (1 - qstar)⁻¹; let C_Y := 1 + b₁ / b + 1 / b; let C_P := 2 * b + 2 * α * (N : ℝ)
  let C_1 := γ ^ 2 * M_R * (2 * (d : ℝ) * C_P ^ 2) *
    (C_Y ^ 1 * ((1 : ℕ) ! : ℝ) + C_Y ^ (4 * N + 1) * ((4 * N + 1)! : ℝ))
  let C_3 := γ * (d : ℝ) * M_R + γ * M_R * (2 * (d : ℝ) * C_P ^ 2) *
    (1 + C_Y ^ (4 * N) * ((4 * N)! : ℝ))
  have hMR0 : 0 ≤ M_R := inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  have hCY0 : 0 ≤ C_Y := by dsimp only [C_Y]; positivity
  have hCP0 : 0 ≤ C_P := by dsimp only [C_P]; positivity
  have hC10 : 0 ≤ C_1 := by dsimp only [C_1]; positivity
  have hC30 : 0 ≤ C_3 := by dsimp only [C_3]; positivity
  refine ⟨C_1 + C_3, by positivity, fun g z ↦ ?_⟩
  intro q Y D Rs χ H13; let R := regResolvent b₁ γ N b α r A s g
  let P := taylorGradMatrix N b α Y; let w i := Rs *ᵥ z i
  let vg := ∑ i : Fin n, fderiv ℝ q g (eVec i) • w i; let vD := ∑ i : Fin n, D i *ᵥ w i
  have hχ0 : 0 ≤ χ (q g) := analyticCutoff_nonneg b₁ γ (q g)
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hD k : (D k).IsHermitian := herm_smul (hA_herm k) _
  have hR_pd : R.PosDef := posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hR_bd : ‖R‖ ≤ M_R := norm_regResolvent_le hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hRs_h : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hQD_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := QD_nonneg hD z
  have hvg := v_grad_dot_self_le (N := N) (b := b) (α := α) (r := r) (s :=
    s) hA_herm hR_pd hR_bd g z
  have hP_tr := trace_sq_taylorGradMatrix_le hN hb.le hα hY
  have hsum_split : (∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((Rs * H13 i j * Rs) *ᵥ z j)) =
      deriv (deriv χ) (q g) * (vg ⬝ᵥ (Y *ᵥ vg)) + 2 * deriv χ (q g) * (vD ⬝ᵥ vg) := by
    have hterm i j : z i ⬝ᵥ ((Rs * H13 i j * Rs) *ᵥ z j) =
        deriv (deriv χ) (q g) * ((fderiv ℝ q g (eVec i) • w i) ⬝ᵥ
          (Y *ᵥ (fderiv ℝ q g (eVec j) • w j))) +
        deriv χ (q g) * ((D i *ᵥ w i) ⬝ᵥ (fderiv ℝ q g (eVec j) • w j)) +
        deriv χ (q g) * ((fderiv ℝ q g (eVec i) • w i) ⬝ᵥ (D j *ᵥ w j)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_herm_mulVec hRs_h]
      simp only [H13, w, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, dot_herm_mulVec (hD i)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ i, ∑ j, (fderiv ℝ q g (eVec i) • w i) ⬝ᵥ (Y *ᵥ (fderiv ℝ q g (eVec j) • w j))) =
        vg ⬝ᵥ (Y *ᵥ vg) := by
      simp only [vg, Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum]; exact Finset.sum_comm
    have h2 : (∑ i, ∑ j, (D i *ᵥ w i) ⬝ᵥ (fderiv ℝ q g (eVec j) • w j)) = vD ⬝ᵥ vg := by
      simp only [vD, vg, sum_dotProduct, dotProduct_sum]; exact Finset.sum_comm
    have h3 : (∑ i, ∑ j, (fderiv ℝ q g (eVec i) • w i) ⬝ᵥ (D j *ᵥ w j)) = vD ⬝ᵥ vg := by
      rw [dotProduct_comm]; simp only [vD, vg, sum_dotProduct, dotProduct_sum]
      exact Finset.sum_comm
    rw [h1, h2, h3]; ring
  rw [hsum_split, add_mul]
  refine add_le_add ?_ ?_
  · have hY_vg : |vg ⬝ᵥ (Y *ᵥ vg)| ≤ ‖Y‖ * (vg ⬝ᵥ vg) := by
      have := abs_dotProduct_mulVec_le Y vg vg; linarith
    have hpref : |deriv (deriv χ) (q g)| * ‖Y‖ * (P * P).trace * M_R ≤ C_1 := by
      have hcut1 := cutoff_mul_norm_pow_le (r := r) (s :=
        s) hb₁ hb₂ hγ hb hα hA_herm hq1 hcontain 1 g
      have hcut4 :=
        cutoff_mul_norm_pow_le (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq1 hcontain (4 * N + 1) g
      have hcomb : χ (q g) * (‖Y‖ * (1 + ‖Y‖ ^ (4 * N))) ≤
          C_Y ^ 1 * ((1 : ℕ) ! : ℝ) + C_Y ^ (4 * N + 1) * ((4 * N + 1)! : ℝ) := by
        rw [show χ (q g) * (‖Y‖ * (1 + ‖Y‖ ^ (4 * N))) =
            χ (q g) * ‖Y‖ ^ 1 + χ (q g) * ‖Y‖ ^ (4 * N + 1) by rw [pow_add, pow_one]; ring]
        exact add_le_add hcut1 hcut4
      calc |deriv (deriv χ) (q g)| * ‖Y‖ * (P * P).trace * M_R
          ≤ (γ ^ 2 * χ (q g)) * ‖Y‖ * (2 * (d : ℝ) * C_P ^ 2 * (1 + ‖Y‖ ^ (4 * N))) * M_R :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
              (abs_deriv_deriv_analyticCutoff_le_mul (by linarith) b₁ (q g)) (norm_nonneg Y))
              hP_tr (trace_sq_nonneg (isHermitian_taylorGradMatrix N b α hY)) (by positivity))
              (by positivity)
        _ = γ ^ 2 * M_R * (2 * (d : ℝ) * C_P ^ 2) * (χ (q g) * (‖Y‖ * (1 + ‖Y‖ ^ (4 * N)))) := by
            ring
        _ ≤ C_1 := mul_le_mul_of_nonneg_left hcomb (by positivity)
    calc deriv (deriv χ) (q g) * (vg ⬝ᵥ (Y *ᵥ vg))
        ≤ |deriv (deriv χ) (q g) * (vg ⬝ᵥ (Y *ᵥ vg))| := le_abs_self _
      _ = |deriv (deriv χ) (q g)| * |vg ⬝ᵥ (Y *ᵥ vg)| := abs_mul _ _
      _ ≤ |deriv (deriv χ) (q g)| * (‖Y‖ * (vg ⬝ᵥ vg)) :=
          mul_le_mul_of_nonneg_left hY_vg (abs_nonneg _)
      _ ≤ |deriv (deriv χ) (q g)| * (‖Y‖ * ((P * P).trace * M_R *
            ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvg (norm_nonneg Y)) (abs_nonneg _)
      _ = (|deriv (deriv χ) (q g)| * ‖Y‖ * (P * P).trace * M_R) *
            ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by ring
      _ ≤ C_1 * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) :=
          mul_le_mul_of_nonneg_right hpref hQD_nn
  · have hvD_le : vD ⬝ᵥ vD ≤ (d : ℝ) * M_R * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by
      calc vD ⬝ᵥ vD ≤ (d : ℝ) * ∑ c : Fin d, ((∑ i, w i c • D i) * (∑ i, w i c • D i)).trace :=
            sum_M_mulVec_dot_self_le hD w
        _ = (d : ℝ) * ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := by
            rw [← sum_trace_prod_eq_sum_c]
        _ ≤ (d : ℝ) * (M_R * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) :=
            mul_le_mul_of_nonneg_left (QD_w_le hD hR_pd hR_bd z) (Nat.cast_nonneg d)
        _ = (d : ℝ) * M_R * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by ring
    have hχ'_vg : |deriv χ (q g)| * (P * P).trace * M_R ≤
        γ * M_R * (2 * (d : ℝ) * C_P ^ 2) * (1 + C_Y ^ (4 * N) * ((4 * N)! : ℝ)) := by
      have hcut4 :=
        cutoff_mul_norm_pow_le (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq1 hcontain (4 * N) g
      have hcomb : χ (q g) * (1 + ‖Y‖ ^ (4 * N)) ≤ 1 + C_Y ^ (4 * N) * ((4 * N)! : ℝ) := by
        rw [mul_add, mul_one]; exact add_le_add (analyticCutoff_le_one b₁ γ (q g)) hcut4
      calc |deriv χ (q g)| * (P * P).trace * M_R
          ≤ (γ * χ (q g)) * (2 * (d : ℝ) * C_P ^ 2 * (1 + ‖Y‖ ^ (4 * N))) * M_R :=
            mul_le_mul_of_nonneg_right (mul_le_mul (abs_deriv_analyticCutoff_le_mul (by linarith) b₁
              (q g)) hP_tr (trace_sq_nonneg (isHermitian_taylorGradMatrix N b α hY))
              (by positivity)) (by positivity)
        _ = γ * M_R * (2 * (d : ℝ) * C_P ^ 2) * (χ (q g) * (1 + ‖Y‖ ^ (4 * N))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
    calc 2 * deriv χ (q g) * (vD ⬝ᵥ vg)
        ≤ |2 * deriv χ (q g) * (vD ⬝ᵥ vg)| := le_abs_self _
      _ = |deriv χ (q g)| * (2 * |vD ⬝ᵥ vg|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]; ring
      _ ≤ |deriv χ (q g)| * (vD ⬝ᵥ vD + vg ⬝ᵥ vg) :=
          mul_le_mul_of_nonneg_left (two_abs_dotProduct_le vD vg) (abs_nonneg _)
      _ = |deriv χ (q g)| * (vD ⬝ᵥ vD) + |deriv χ (q g)| * (vg ⬝ᵥ vg) := mul_add _ _ _
      _ ≤ γ * ((d : ℝ) * M_R * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) +
            |deriv χ (q g)| * ((P * P).trace * M_R *
              ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) :=
          add_le_add (mul_le_mul (abs_deriv_analyticCutoff_le (by linarith) b₁ (q g)) hvD_le
            (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_left hvg (abs_nonneg _))
      _ = (γ * (d : ℝ) * M_R + |deriv χ (q g)| * (P * P).trace * M_R) *
            ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by ring
      _ ≤ C_3 * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hχ'_vg) hQD_nn

private lemma reg2_H2_term_le {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} (hN : 1 ≤ N) {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Euc n) (z : Fin n → Fin d → ℝ),
      let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
      let Rs := CFC.sqrt (regResolvent b₁ γ N b α r A s g); let χ := analyticCutoff b₁ γ
      ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((Rs * ((deriv χ (q g) * hessAt q g i j) • Y) * Rs) *ᵥ z j) ≤
        C * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
  let M_R := (1 - qstar)⁻¹; let C_Y := 1 + b₁ / b + 1 / b
  let C_H := 2 * b + 4 * α * (N : ℝ) ^ 2
  have hMR0 : 0 ≤ M_R := inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  have hCY0 : 0 ≤ C_Y := by dsimp only [C_Y]; positivity
  have hCH0 : 0 ≤ C_H := by dsimp only [C_H]; positivity
  refine ⟨γ * M_R * C_H * (1 + C_Y ^ (2 * N) * ((2 * N)! : ℝ)), by positivity, fun g z ↦ ?_⟩
  intro q Y D Rs χ; let R := regResolvent b₁ γ N b α r A s g; let w i := Rs *ᵥ z i
  have hχ0 : 0 ≤ χ (q g) := analyticCutoff_nonneg b₁ γ (q g)
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hD k : (D k).IsHermitian := herm_smul (hA_herm k) _
  have hR_pd : R.PosDef := posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hR_bd : ‖R‖ ≤ M_R := norm_regResolvent_le hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hRs_h : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hQw_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j) := QD_nonneg hD w
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      z i ⬝ᵥ ((Rs * ((deriv χ (q g) * hessAt q g i j) • Y) * Rs) *ᵥ z j)) =
      deriv χ (q g) * ∑ i : Fin n, ∑ j : Fin n, hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_herm_mulVec hRs_h,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  have hhess_sum : |∑ i : Fin n, ∑ j : Fin n, hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j))| ≤
      C_H * (1 + ‖Y‖ ^ (2 * N)) * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j) := by
    have hexp : (∑ i : Fin n, ∑ j : Fin n, hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j))) =
        2 * b * (∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ (Y *ᵥ w j))) +
        α * ∑ k ∈ Finset.Icc 2 N, 2 * ∑ p ∈ Finset.range (2 * k - 1),
          ∑ i, ∑ j, (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j)) := by
      have hterm i j : hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j)) =
          2 * b * ((D i * D j).trace * (w i ⬝ᵥ (Y *ᵥ w j))) +
          α * ∑ k ∈ Finset.Icc 2 N, 2 * ∑ p ∈ Finset.range (2 * k - 1),
            (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j)) := by
        dsimp only [hessAt, q, qFn, eVec]
        rw [hessAt_taylor_eq]; dsimp only [Y, D]
        rw [add_mul, mul_assoc (2 * b), mul_assoc α]
        congr 2; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc 2, Finset.sum_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 3
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      exact Finset.sum_comm
    rw [hexp]; refine (abs_add_le _ _).trans ?_
    have h1 : |2 * b * ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ (Y *ᵥ w j))| ≤
        2 * b * (1 + ‖Y‖ ^ (2 * N)) * ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * b)]
      have h00 := abs_sum_trace_pow_dot_mulVec_le hY hD 0 0 w
      simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, add_zero, pow_one] at h00
      have hcomm : (∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ (Y *ᵥ w j))) =
          ∑ i, ∑ j, (D j * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.trace_mul_comm]
      rw [hcomm]
      have hY1 : ‖Y‖ ≤ 1 + ‖Y‖ ^ (2 * N) := by
        simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg Y) (by omega : 1 ≤ 2 * N)
      calc 2 * b * |∑ i, ∑ j, (D j * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))|
          ≤ 2 * b * (‖Y‖ * ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) :=
            mul_le_mul_of_nonneg_left h00 (by positivity)
        _ ≤ 2 * b * ((1 + ‖Y‖ ^ (2 * N)) * ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY1 hQw_nn) (by positivity)
        _ = 2 * b * (1 + ‖Y‖ ^ (2 * N)) * ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := by ring
    have h2 : |α * ∑ k ∈ Finset.Icc 2 N, 2 * ∑ p ∈ Finset.range (2 * k - 1),
        ∑ i, ∑ j, (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))| ≤
        (4 * α * (N : ℝ) ^ 2) * (1 + ‖Y‖ ^ (2 * N)) *
          ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := by
      rw [abs_mul, abs_of_nonneg hα]
      have hsum_k : |∑ k ∈ Finset.Icc 2 N, 2 * ∑ p ∈ Finset.range (2 * k - 1),
          ∑ i, ∑ j, (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))| ≤
          4 * (N : ℝ) ^ 2 * (1 + ‖Y‖ ^ (2 * N)) *
            ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := by
        calc _ ≤ ∑ k ∈ Finset.Icc 2 N, |2 * ∑ p ∈ Finset.range (2 * k - 1),
              ∑ i, ∑ j, (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 2 N, (4 * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N)) *
                ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := Finset.sum_le_sum fun k hk ↦ by
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
            rw [abs_mul, abs_of_nonneg zero_le_two]
            have hp_sum : |∑ p ∈ Finset.range (2 * k - 1),
                ∑ i, ∑ j, (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace *
                  (w i ⬝ᵥ (Y *ᵥ w j))| ≤ (2 * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N)) *
                  ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) := by
              calc _ ≤ ∑ p ∈ Finset.range (2 * k - 1), |∑ i, ∑ j,
                    (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))| :=
                  Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _p ∈ Finset.range (2 * k - 1), (1 + ‖Y‖ ^ (2 * N)) *
                      ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j) :=
                  Finset.sum_le_sum fun p hp ↦ (abs_sum_trace_pow_dot_mulVec_le hY hD p _ w).trans
                    (mul_le_mul_of_nonneg_right (pow_le_one_add_pow (norm_nonneg Y) (by
                      have := Finset.mem_range.mp hp; omega)) hQw_nn)
                _ = ((2 * k - 1 : ℕ) : ℝ) * ((1 + ‖Y‖ ^ (2 * N)) *
                      ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * (N : ℝ)) * ((1 + ‖Y‖ ^ (2 * N)) *
                      ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact_mod_cast (by omega : 2 * k - 1 ≤ 2 * N)
                _ = _ := by ring
            linarith
          _ = ((Finset.Icc 2 N).card : ℝ) * ((4 * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N)) *
                ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((4 * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N)) *
                ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by rw [Nat.card_Icc]; omega)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left hsum_k hα).trans_eq (by ring)
    exact (add_le_add h1 h2).trans_eq (by dsimp only [C_H]; ring)
  have hcut2 :=
    cutoff_mul_norm_pow_le (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq1 hcontain (2 * N) g
  have hcomb : χ (q g) * (1 + ‖Y‖ ^ (2 * N)) ≤ 1 + C_Y ^ (2 * N) * ((2 * N)! : ℝ) := by
    rw [mul_add, mul_one]; exact add_le_add (analyticCutoff_le_one b₁ γ (q g)) hcut2
  rw [hsum_eq]
  calc deriv χ (q g) * ∑ i, ∑ j, hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j))
      ≤ |deriv χ (q g) * ∑ i, ∑ j, hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j))| := le_abs_self _
    _ = |deriv χ (q g)| * |∑ i, ∑ j, hessAt q g i j * (w i ⬝ᵥ (Y *ᵥ w j))| := abs_mul _ _
    _ ≤ (γ * χ (q g)) * (C_H * (1 + ‖Y‖ ^ (2 * N)) *
          ∑ i, ∑ j, (D i * D j).trace * (w i ⬝ᵥ w j)) :=
        mul_le_mul (abs_deriv_analyticCutoff_le_mul (by linarith) b₁ (q g)) hhess_sum
          (abs_nonneg _) (by positivity)
    _ ≤ (γ * χ (q g)) * (C_H * (1 + ‖Y‖ ^ (2 * N)) *
          (M_R * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (QD_w_le hD hR_pd hR_bd z)
          (by positivity)) (by positivity)
    _ = γ * M_R * C_H * (χ (q g) * (1 + ‖Y‖ ^ (2 * N))) *
          ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by ring
    _ ≤ γ * M_R * C_H * (1 + C_Y ^ (2 * N) * ((2 * N)! : ℝ)) *
          ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity))
          (QD_nonneg hD z)

/-! ### Section 6: Global Bakry--Émery Curvature Lower Bound -/

/-- Global Bakry--Émery curvature lower bound for the regularized matrix weight
`regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n) (partialRadius L d n) A s`
on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem regMatrixWeight_matrixCurvature_ge
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) {s : ℝ} (hs : |s| ≤ 1)
    {qstar a a' b₁ b₂ ε : ℝ} {N : ℕ}
    (hqstar0 : 0 < qstar) (hqstar1 : qstar < 1)
    (ha0 : 0 < a) (haa' : a < a') (hb₁ : b₁ = a' + 1) (hb₂ : b₂ = b₁ + 1) (hN : 1 ≤ N)
    (hε : 0 < ε)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hhess_err : alphaParam L d n * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
      (d : ℝ) * ((n : ℝ) * s ^ 2 / (partialRadius L d n) ^ 2) ≤ ε / 2) :
    ∃ γ₀ : ℝ, 2 ≤ γ₀ ∧
      Real.exp (-(γ₀ / 2)) * √((b₁ + 1) / bParam L d n) ≤ qstar ∧
      ∀ {γ : ℝ}, γ₀ ≤ γ →
        ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {K : ℝ}, K₀ ≤ K → ∀ {β : ℝ}, 0 < β →
          ∀ g : EuclideanSpace ℝ (Fin n),
            (1 / 2 - ε) • ProbabilityTheory.matrixBlockMetric
              (regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n)
                (partialRadius L d n) A s) g ≤
              ProbabilityTheory.matrixCurvature
                (regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n)
                  (partialRadius L d n) A s) g := by
  let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
  have hr : 0 < r := partialRadius_pos hn hnd hL
  have hb : 0 < b := bParam_pos hn hnd hL
  have hα : 0 < α := alphaParam_pos hn hnd hL
  have hb₁0 : 0 ≤ b₁ := by linarith
  let C₁ := reg1Const b α r qstar N d
  have hC₁ : 0 ≤ C₁ := reg1Const_nonneg hb.le hα.le hr hqstar0 hqstar1 N d
  have hdenom_pos : 0 < (n : ℝ) * C₁ + 1 := by positivity
  obtain ⟨γ_err, hγ_err⟩ := Metric.tendsto_atTop.mp tendsto_sq_mul_exp_neg
    ((ε / 2) / ((n : ℝ) * C₁ + 1)) (by positivity)
  let t_conf := √((b₁ + 1) / b) / qstar + 1
  have ht_pos : 0 < t_conf := by positivity
  let γ₀ := max (max 2 (2 * Real.log t_conf)) γ_err
  have hγ₀_2 : 2 ≤ γ₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hγ₀_conf : Real.exp (-(γ₀ / 2)) * √((b₁ + 1) / b) ≤ qstar := by
    have hlog : Real.log t_conf ≤ γ₀ / 2 := by
      have : 2 * Real.log t_conf ≤ γ₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hexp : Real.exp (-(γ₀ / 2)) ≤ t_conf⁻¹ := by
      calc Real.exp (-(γ₀ / 2)) ≤ Real.exp (-Real.log t_conf) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = t_conf⁻¹ := by rw [Real.exp_neg, Real.exp_log ht_pos]
    calc Real.exp (-(γ₀ / 2)) * √((b₁ + 1) / b)
        ≤ t_conf⁻¹ * √((b₁ + 1) / b) := mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
      _ ≤ qstar := by
          rw [inv_mul_le_iff₀ ht_pos]
          dsimp only [t_conf]
          have : qstar * (√((b₁ + 1) / b) / qstar + 1) = √((b₁ + 1) / b) + qstar := by
            field_simp [hqstar0.ne']
          linarith
  refine ⟨γ₀, hγ₀_2, hγ₀_conf, fun {γ} hγ ↦ ?_⟩
  have hγ2 : 2 ≤ γ := hγ₀_2.trans hγ
  have hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)).trans
      hγ₀_conf
  have hγ_small : (n : ℝ) * C₁ * (γ ^ 2 * Real.exp (-γ)) ≤ ε / 2 := by
    have hdist := hγ_err γ ((le_max_right _ _).trans hγ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    calc (n : ℝ) * C₁ * (γ ^ 2 * Real.exp (-γ))
        ≤ ((n : ℝ) * C₁ + 1) * ((ε / 2) / ((n : ℝ) * C₁ + 1)) :=
          mul_le_mul (by linarith) hdist.le (by positivity) hdenom_pos.le
      _ = ε / 2 := mul_div_cancel₀ _ hdenom_pos.ne'
  obtain ⟨CE, hCE, hreg2_E⟩ := reg2_E_term_le (r := r) (s := s) hb₁0 hb₂ hγ2 hN hb hα.le
    hA_herm hqstar0 hqstar1 hcontain hγ_conf
  obtain ⟨C13, hC13, hreg2_13⟩ := reg2_H1_H3_term_le (r := r) (s := s) hb₁0 hb₂ hγ2 hN hb
    hα.le hA_herm hqstar0 hqstar1 hcontain hγ_conf
  obtain ⟨C2, hC2, hreg2_2⟩ := reg2_H2_term_le (r := r) (s := s) hb₁0 hb₂ hγ2 hN hb hα.le
    hA_herm hqstar0 hqstar1 hcontain hγ_conf
  refine ⟨(CE + C13 + C2) / b, by positivity, fun {K} hK {β} hβ g ↦ ?_⟩
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  refine regMatrixWeight_le_of_regNormBlock hb₁0 hb₂ hγ2 hb hα.le hA_herm hqstar0 hqstar1 hcontain
    hγ_conf g fun z ↦ ?_
  rcases lt_or_ge (qFn N b α r A s g) a' with hlt | hge
  · exact reg1_block_quad_nonneg hn hnd hL hA_herm hA_norm hs hqstar0 hqstar1 hb₁0 hb₁ hb₂ hγ2 hK0
      hβ hN hcontain hγ_conf hhess_err hγ_small hlt z
  · rw [regNormBlock_quad_eq]
    have hz_nn : 0 ≤ ∑ i : Fin n, z i ⬝ᵥ z i :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hD k : (((s / r) • A k) : Mat d).IsHermitian := herm_smul (hA_herm k) _
    have hQD_nn := QD_nonneg hD z
    have hq_ge := quad_hess_taylor_ge (N := N) (b := b) (α := α) (r := r) hα.le hA_herm s g z
    have hramp_ge : (1 / 2 : ℝ) * (2 * b * ∑ i, ∑ j,
        (((s / r) • A i) * ((s / r) • A j)).trace * (z i ⬝ᵥ z j)) ≤
        ∑ i, ∑ j, hessAt (fun y ↦ analyticConvexRamp a β (qFn N b α r A s y)) g i j *
          (z i ⬝ᵥ z j) :=
      (mul_le_mul (half_le_analyticRamp hβ.le (by linarith)) hq_ge (by positivity)
        (analyticRamp_nonneg a β _)).trans (quad_hess_ramp_ge hβ A s g z)
    have hE_up := hreg2_E g z; have h13_up := hreg2_13 g z; have h2_up := hreg2_2 g z
    dsimp only at hE_up h13_up h2_up
    let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
    let Rs := CFC.sqrt (regResolvent b₁ γ N b α r A s g); let χ := analyticCutoff b₁ γ
    let B k := χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y
    let E k := Rs * B k * Rs
    let H_Y i j := (deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j) +
      deriv χ (q g) * hessAt q g i j) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
      (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j
    have hsum_up : ∑ i, ∑ j, z i ⬝ᵥ ((E j * E i + Rs * H_Y i j * Rs) *ᵥ z j) ≤
        (CE + C13 + C2) * ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by
      have hsplit i j : z i ⬝ᵥ ((E j * E i + Rs * H_Y i j * Rs) *ᵥ z j) =
          z i ⬝ᵥ ((E j * E i) *ᵥ z j) +
          z i ⬝ᵥ ((Rs * ((deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) *
            fderiv ℝ q g (eVec j)) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
            (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j) * Rs) *ᵥ z j) +
          z i ⬝ᵥ ((Rs * ((deriv χ (q g) * hessAt q g i j) • Y) * Rs) *ᵥ z j) := by
        dsimp only [H_Y]
        simp only [Matrix.add_mulVec, dotProduct_add, Matrix.mul_add, Matrix.add_mul, add_smul]
        abel
      simp_rw [hsplit, Finset.sum_add_distrib]; linarith
    have hKb : CE + C13 + C2 ≤ K * b := (div_le_iff₀ hb).mp hK
    have hlow : (CE + C13 + C2) * ∑ i, ∑ j, (((s / r) • A i) * ((s / r) • A j)).trace *
        (z i ⬝ᵥ z j) ≤ (2 + K) * b * ∑ i, ∑ j, (((s / r) • A i) * ((s / r) • A j)).trace *
          (z i ⬝ᵥ z j) :=
      mul_le_mul_of_nonneg_right (by linarith) hQD_nn
    have hK_ramp := mul_le_mul_of_nonneg_left hramp_ge hK0
    dsimp only [E, B, H_Y, Rs, χ, D, Y, q, hessAt, qFn, eVec] at hsum_up hq_ge hramp_ge ⊢
    nlinarith

end Papers.arxiv_2609_16100
