module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2610_25391.TreeRecursion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fisher-Rao Jacobian Contraction and Tree Path Covariance Decay

One-step Fisher-Rao `χ²` contraction for the tree list-coloring marginal recursion (`treeRecStep`),
multi-child branching `χ²` contraction, exact bridge to the tree covariance-Jacobian identity
(`tree_cov_root_subtree_eq_sum`), and exponential path decay bounds for strong spatial mixing
(`clmmC_SSM`) and total influence decay (`clmmC_TID`) from `[CLMM26, Proposition 8.8]`
(`arXiv:2610.25391v2`, `section/coupling-independence` and `appendix/CLMM-clarification`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.clmmC_SSM`, `Papers.arxiv_2610_25391.clmmC_TID`,
  `Papers.arxiv_2610_25391.chiSqNorm`, `Papers.arxiv_2610_25391.treeJacStep`,
  `Papers.arxiv_2610_25391.treeCovVec`.
* `Papers.arxiv_2610_25391.chiSqNorm_treeJacStep_le`,
  `Papers.arxiv_2610_25391.chiSqNorm_adjoint_branch_sum_le`,
  `Papers.arxiv_2610_25391.treeCovVec_root_subtree_eq_treeJacStep`,
  `Papers.arxiv_2610_25391.chiSqNorm_treeCovVec_le`,
  `Papers.arxiv_2610_25391.chiSqNorm_treeCovVec_le_exp`,
  `Papers.arxiv_2610_25391.tree_root_marginal_ge_exp_div_q`,
  `Papers.arxiv_2610_25391.abs_listColoringMarginal_sub_unpinnedMarginal_le`,
  `Papers.arxiv_2610_25391.tvDistVec_listColoringMarginal_singleton_le`,
  `Papers.arxiv_2610_25391.abs_listColoringMarginal_single_sub_le`.

## Source correspondence

`section/coupling-independence.tex`
and `appendix/CLMM-clarification.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Constants and Elementary Analytic Inequalities -/

section AnalyticBounds

/-- Strong spatial mixing constant `C_SSM = 2 q / (η Δ)^(1/2) * exp(1/η + η/4)` from
`[CLMM26, Proposition 8.8]`. -/
noncomputable def clmmC_SSM (q Δ : ℕ) (η : ℝ) : ℝ :=
  2 * (q : ℝ) / Real.sqrt (η * (Δ : ℝ)) * Real.exp (1 / η + η / 4)

/-- Total influence decay constant `C_TID = q^3 / ((η Δ)^(3/2) (q - 1)) * exp(3/η)` from
`[CLMM26, Proposition 8.8]`. -/
noncomputable def clmmC_TID (q Δ : ℕ) (η : ℝ) : ℝ :=
  (q : ℝ) ^ 3 / ((η * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1)) * Real.exp (3 / η)

lemma clmmC_SSM_pos {q Δ : ℕ} {η : ℝ} (hq : 0 < q) (hΔ : 0 < Δ) (hη : 0 < η) :
    0 < clmmC_SSM q Δ η := by
  unfold clmmC_SSM; positivity

lemma clmmC_TID_pos {q Δ : ℕ} {η : ℝ} (hq : 2 ≤ q) (hΔ : 0 < Δ) (hη : 0 < η) :
    0 < clmmC_TID q Δ η := by
  unfold clmmC_TID
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have h1 : 0 < ((η * (Δ : ℝ)) ^ ((3 : ℝ) / 2)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma mul_exp_neg_le_one (s : ℝ) : s * Real.exp (-s) ≤ 1 := by
  have h1 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  calc s * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma one_sub_inv_add_one_pow_ge_exp {M : ℝ} (hM : 0 < M) (d : ℕ) :
    Real.exp (-(d : ℝ) / M) ≤ (1 - 1 / (M + 1)) ^ d := by
  have hbase : Real.exp (-1 / M) ≤ 1 - 1 / (M + 1) := by
    have h1 : 1 + 1 / M ≤ Real.exp (1 / M) := by linarith [Real.add_one_le_exp (1 / M)]
    have hpos : 0 < 1 + 1 / M := by positivity
    have hinv := inv_anti₀ hpos h1
    rw [← Real.exp_neg] at hinv
    have heq1 : (1 + 1 / M)⁻¹ = 1 - 1 / (M + 1) := by field_simp; ring
    have heq2 : -(1 / M) = -1 / M := by ring
    rwa [heq1, heq2] at hinv
  calc Real.exp (-(d : ℝ) / M) = Real.exp ((d : ℝ) * (-1 / M)) := by ring_nf
    _ = (Real.exp (-1 / M)) ^ d := by rw [Real.exp_nat_mul]
    _ ≤ (1 - 1 / (M + 1)) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hbase d

lemma single_step_contraction_le_exp {M : ℝ} (hM : 7 ≤ M) {η : ℝ} (hη : η ≤ 1) :
    (M + 1) ^ 2 / M ^ 3 ≤ Real.exp (-η / 2) := by
  have h1 : (M + 1) ^ 2 / M ^ 3 ≤ 64 / 343 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (M - 7)]
  have h2 : (64 : ℝ) / 343 ≤ 1 - η / 2 := by linarith
  have h3 : 1 - η / 2 ≤ Real.exp (-η / 2) := by linarith [Real.add_one_le_exp (-η / 2)]
  exact h1.trans (h2.trans h3)

lemma inv_sq_contraction_le_exp {M : ℝ} (hM : 7 ≤ M) {η : ℝ} (hη : η ≤ 1) :
    1 / M ^ 2 ≤ Real.exp (-η / 2) := by
  have h1 : 1 / M ^ 2 ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2 : (1 : ℝ) / 49 ≤ 1 - η / 2 := by linarith
  have h3 : 1 - η / 2 ≤ Real.exp (-η / 2) := by linarith [Real.add_one_le_exp (-η / 2)]
  exact h1.trans (h2.trans h3)

private lemma exp_neg_half_eq_sq (η : ℝ) :
    Real.exp (-η / 2) = Real.exp (-η / 4) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

end AnalyticBounds

/-! ### Weighted `χ²` Norm on `Fin q → ℝ` -/

section ChiSqNorm

variable {q : ℕ}

/-- Weighted `χ²` norm `∑ c, φ(c)^2 / p(c)` (with `0 / 0 = 0`). -/
noncomputable def chiSqNorm (p φ : Fin q → ℝ) : ℝ :=
  ∑ c : Fin q, if p c = 0 then 0 else (φ c) ^ 2 / p c

lemma chiSqNorm_def (p φ : Fin q → ℝ) :
    chiSqNorm p φ = ∑ c : Fin q, if p c = 0 then 0 else (φ c) ^ 2 / p c := rfl

lemma chiSqNorm_nonneg {p : Fin q → ℝ} (hp : ∀ c, 0 ≤ p c) (φ : Fin q → ℝ) :
    0 ≤ chiSqNorm p φ := by
  refine Finset.sum_nonneg fun c _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (hp c)

lemma sq_le_mul_chiSqNorm {p φ : Fin q → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hsupp : ∀ c, p c = 0 → φ c = 0) (a : Fin q) :
    (φ a) ^ 2 ≤ p a * chiSqNorm p φ := by
  by_cases ha : p a = 0
  · simp [ha, hsupp a ha]
  · have hterm : (φ a) ^ 2 / p a ≤ chiSqNorm p φ := by
      have h1 := Finset.single_le_sum (f := fun c ↦ if p c = 0 then 0 else (φ c) ^ 2 / p c)
        (fun c _ ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (hp c)])
        (Finset.mem_univ a)
      simpa [chiSqNorm, ha] using h1
    calc (φ a) ^ 2 = p a * ((φ a) ^ 2 / p a) := (mul_div_cancel₀ _ ha).symm
      _ ≤ p a * chiSqNorm p φ := mul_le_mul_of_nonneg_left hterm (hp a)

lemma sum_abs_le_sqrt_chiSqNorm {p φ : Fin q → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hsum : ∑ c : Fin q, p c ≤ 1) (hsupp : ∀ c, p c = 0 → φ c = 0) :
    ∑ c : Fin q, |φ c| ≤ Real.sqrt (chiSqNorm p φ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
    (fun c ↦ Real.sqrt (p c))
    (fun c ↦ if p c = 0 then 0 else |φ c| / Real.sqrt (p c))
  have hlhs : ∑ c : Fin q, Real.sqrt (p c) *
      (if p c = 0 then 0 else |φ c| / Real.sqrt (p c)) = ∑ c : Fin q, |φ c| := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : p c = 0
    · simp [hc, hsupp c hc]
    · simp only [hc, ↓reduceIte]
      exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hp c) (Ne.symm hc)))
  have hrhs1 : ∑ c : Fin q, (Real.sqrt (p c)) ^ 2 = ∑ c : Fin q, p c :=
    Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (hp c)
  have hrhs2 : ∑ c : Fin q, (if p c = 0 then 0 else |φ c| / Real.sqrt (p c)) ^ 2 =
      chiSqNorm p φ := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : p c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, div_pow, sq_abs, Real.sq_sqrt (hp c)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq : (∑ c : Fin q, |φ c|) ^ 2 ≤ chiSqNorm p φ :=
    hcs.trans (mul_le_of_le_one_left (chiSqNorm_nonneg hp φ) hsum)
  calc ∑ c : Fin q, |φ c|
      = Real.sqrt ((∑ c : Fin q, |φ c|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
    _ ≤ Real.sqrt (chiSqNorm p φ) := Real.sqrt_le_sqrt hsq

lemma chiSqNorm_signed_indicator_sub_le {p : Fin q → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hsum : ∑ c : Fin q, p c = 1) (ε : Fin q → ℝ) (hε : ∀ c, ε c ^ 2 ≤ 1) :
    chiSqNorm p (fun b ↦ p b * (ε b - ∑ d : Fin q, p d * ε d)) ≤ 1 := by
  set m := ∑ d : Fin q, p d * ε d
  have hterm : ∀ b : Fin q,
      (if p b = 0 then 0 else (p b * (ε b - m)) ^ 2 / p b) = p b * (ε b - m) ^ 2 := fun b ↦ by
    by_cases hb : p b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]; field_simp
  have hexp : ∑ b : Fin q, p b * (ε b - m) ^ 2 =
      (∑ b : Fin q, p b * ε b ^ 2) - m ^ 2 := by
    have h1 : ∀ b, p b * (ε b - m) ^ 2 =
        p b * ε b ^ 2 - 2 * m * (p b * ε b) + m ^ 2 * p b := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
    ring
  calc chiSqNorm p (fun b ↦ p b * (ε b - m))
      = ∑ b : Fin q, p b * (ε b - m) ^ 2 := Finset.sum_congr rfl fun b _ ↦ hterm b
    _ = (∑ b : Fin q, p b * ε b ^ 2) - m ^ 2 := hexp
    _ ≤ ∑ b : Fin q, p b * ε b ^ 2 := sub_le_self _ (sq_nonneg m)
    _ ≤ ∑ b : Fin q, p b * 1 :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hε b) (hp b)
    _ = 1 := by simp [hsum]

end ChiSqNorm

/-! ### One-Step Fisher-Rao Jacobian Contraction and Tree Covariance Bridge -/

section TreeJacobianContraction

variable {q : ℕ}

/-- One-step Jacobian action of `treeRecStep` with respect to child marginal `p_w` at root
marginal `p_r`:
`(J φ)(a) = ∑ b, p_r(a) * (p_r(b) / (1 - p_w(b)) - 1_{a = b} / (1 - p_w(a))) * φ(b)`. -/
noncomputable def treeJacStep (p_r p_w φ : Fin q → ℝ) (a : Fin q) : ℝ :=
  ∑ b : Fin q,
    p_r a * (p_r b / (1 - p_w b) - (if a = b then (1 : ℝ) else 0) / (1 - p_w a)) * φ b

lemma treeJacStep_def (p_r p_w φ : Fin q → ℝ) (a : Fin q) :
    treeJacStep p_r p_w φ a =
      ∑ b : Fin q,
        p_r a * (p_r b / (1 - p_w b) - (if a = b then (1 : ℝ) else 0) / (1 - p_w a)) * φ b := rfl

lemma treeJacStep_eq_sub (p_r p_w φ : Fin q → ℝ) (a : Fin q) :
    treeJacStep p_r p_w φ a =
      p_r a * ((∑ b : Fin q, p_r b * φ b / (1 - p_w b)) - φ a / (1 - p_w a)) := by
  have h1 : ∀ b : Fin q,
      p_r a * (p_r b / (1 - p_w b) - (if a = b then (1 : ℝ) else 0) / (1 - p_w a)) * φ b =
        p_r a * (p_r b * φ b / (1 - p_w b)) -
          (if a = b then p_r a * (φ a / (1 - p_w a)) else 0) := fun b ↦ by
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab]; ring
  rw [treeJacStep_def]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, mul_sub]

lemma treeRecStep_le_one_sub_div_Z (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} (hp0 : ∀ y ∈ I, ∀ c, 0 ≤ p y c) (hp1 : ∀ y ∈ I, ∀ c, p y c ≤ 1)
    {w : ι} (hw : w ∈ I) (hZ : 0 < treeRecZ L I p) (a : Fin q) :
    treeRecStep L I p a ≤ (1 - p w a) / treeRecZ L I p := by
  classical
  rw [treeRecStep_def]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [treeRecWeight_def]
  split_ifs with ha
  · rw [← Finset.mul_prod_erase I (fun y ↦ 1 - p y a) hw]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hp1 w hw a))
      (Finset.prod_le_one₀ (fun y hy ↦ sub_nonneg.mpr (hp1 y (Finset.mem_of_mem_erase hy) a))
        (fun y hy ↦ sub_le_self 1 (hp0 y (Finset.mem_of_mem_erase hy) a)))
  · exact sub_nonneg.mpr (hp1 w hw a)

/-- One-step Fisher-Rao `χ²` contraction for a single child edge `w ∈ I`:
`χ²(p_r, J φ) ≤ (1 / (M * K)) * χ²(p_w, φ)` whenever `p_w(c) ≤ 1 / (M + 1)` and `Z ≥ K`. -/
theorem chiSqNorm_treeJacStep_le (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} {w : ι} (hw : w ∈ I)
    (hp0 : ∀ y ∈ I, ∀ c, 0 ≤ p y c) (hp1 : ∀ y ∈ I, ∀ c, p y c ≤ 1)
    {M K : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hw_le : ∀ c, p w c ≤ 1 / (M + 1)) (hZ : K ≤ treeRecZ L I p)
    {φ : Fin q → ℝ} (hsupp : ∀ c, p w c = 0 → φ c = 0) :
    chiSqNorm (treeRecStep L I p) (treeJacStep (treeRecStep L I p) (p w) φ) ≤
      (1 / (M * K)) * chiSqNorm (p w) φ := by
  let pr := treeRecStep L I p
  have hZpos : 0 < treeRecZ L I p := hK.trans_le hZ
  have hpr0 : ∀ a, 0 ≤ pr a := fun a ↦
    div_nonneg (treeRecWeight_nonneg L I hp1 a) hZpos.le
  have hpr_sum : ∑ a : Fin q, pr a = 1 := by
    simp only [pr, treeRecStep_def, ← Finset.sum_div, ← treeRecZ_def]
    exact div_self hZpos.ne'
  have h1pw : ∀ a, 0 < 1 - p w a := fun a ↦ by
    have := hw_le a
    have hlt : 1 / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  set S := ∑ b : Fin q, pr b * φ b / (1 - p w b)
  have hterm_eq : ∀ a : Fin q,
      (if pr a = 0 then 0 else (treeJacStep pr (p w) φ a) ^ 2 / pr a) =
        pr a * (S - φ a / (1 - p w a)) ^ 2 := fun a ↦ by
    by_cases ha : pr a = 0
    · simp [pr, ha]
    · simp only [ha, ↓reduceIte, treeJacStep_eq_sub, S]
      field_simp
  have hvar : ∑ a : Fin q, pr a * (S - φ a / (1 - p w a)) ^ 2 =
      (∑ a : Fin q, pr a * (φ a / (1 - p w a)) ^ 2) - S ^ 2 := by
    have h1 : ∀ a, pr a * (S - φ a / (1 - p w a)) ^ 2 =
        pr a * (φ a / (1 - p w a)) ^ 2 - 2 * S * (pr a * φ a / (1 - p w a)) + S ^ 2 * pr a :=
      fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpr_sum, mul_one]
    ring
  have hterm_le : ∀ a : Fin q,
      pr a * (φ a / (1 - p w a)) ^ 2 ≤
        (1 / (M * K)) * (if p w a = 0 then 0 else (φ a) ^ 2 / p w a) := fun a ↦ by
    by_cases hwa : p w a = 0
    · simp [hwa, hsupp a hwa]
    · simp only [hwa, ↓reduceIte]
      have hwpos : 0 < p w a := lt_of_le_of_ne (hp0 w hw a) (Ne.symm hwa)
      have h1wpos : 0 < 1 - p w a := h1pw a
      have hpr_le : pr a ≤ (1 - p w a) / K :=
        (treeRecStep_le_one_sub_div_Z L I hp0 hp1 hw hZpos a).trans
          (div_le_div_of_nonneg_left (sub_nonneg.mpr (hp1 w hw a)) hK hZ)
      have hratio : p w a / (1 - p w a) ≤ 1 / M := by
        rw [div_le_div_iff₀ h1wpos hM]
        have := hw_le a
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      calc pr a * (φ a / (1 - p w a)) ^ 2
          ≤ ((1 - p w a) / K) * (φ a / (1 - p w a)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpr_le (sq_nonneg _)
        _ = (p w a / (1 - p w a)) * (1 / K) * ((φ a) ^ 2 / p w a) := by
            field_simp
        _ ≤ (1 / M) * (1 / K) * ((φ a) ^ 2 / p w a) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hratio (by positivity))
              (div_nonneg (sq_nonneg _) hwpos.le)
        _ = (1 / (M * K)) * ((φ a) ^ 2 / p w a) := by ring
  calc chiSqNorm pr (treeJacStep pr (p w) φ)
      = ∑ a : Fin q, pr a * (S - φ a / (1 - p w a)) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ hterm_eq a
    _ = (∑ a : Fin q, pr a * (φ a / (1 - p w a)) ^ 2) - S ^ 2 := hvar
    _ ≤ ∑ a : Fin q, pr a * (φ a / (1 - p w a)) ^ 2 := sub_le_self _ (sq_nonneg S)
    _ ≤ ∑ a : Fin q, (1 / (M * K)) * (if p w a = 0 then 0 else (φ a) ^ 2 / p w a) :=
        Finset.sum_le_sum fun a _ ↦ hterm_le a
    _ = (1 / (M * K)) * chiSqNorm (p w) φ := by rw [← Finset.mul_sum, chiSqNorm_def]

/-- Multi-child branching Fisher-Rao `χ²` contraction across all children `w ∈ I`:
`∑ w ∈ I, χ²(p_w, b ↦ p_w(b) * ψ(b) / (1 - p_w(b))) ≤ ((M + 1)^2 / M^3) * χ²(p_r, ψ)`. -/
theorem chiSqNorm_adjoint_branch_sum_le (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} (hp0 : ∀ y ∈ I, ∀ c, 0 ≤ p y c) (hp1 : ∀ y ∈ I, ∀ c, p y c ≤ 1)
    {M : ℝ} (hM : 0 < M) (hw_le : ∀ y ∈ I, ∀ c, p y c ≤ 1 / (M + 1))
    (hZ : M ≤ treeRecZ L I p) {ψ : Fin q → ℝ} (hsupp : ∀ c, treeRecStep L I p c = 0 → ψ c = 0) :
    ∑ w ∈ I, chiSqNorm (p w) (fun c ↦ p w c * ψ c / (1 - p w c)) ≤
      ((M + 1) ^ 2 / M ^ 3) * chiSqNorm (treeRecStep L I p) ψ := by
  let pr := treeRecStep L I p
  have hZpos : 0 < treeRecZ L I p := hM.trans_le hZ
  have h1pw : ∀ y ∈ I, ∀ c, 0 < 1 - p y c := fun y hy c ↦ by
    have := hw_le y hy c
    have hlt : 1 / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hterm_eq : ∀ w ∈ I, ∀ c : Fin q,
      (if p w c = 0 then 0 else (p w c * ψ c / (1 - p w c)) ^ 2 / p w c) =
        p w c / (1 - p w c) ^ 2 * (ψ c) ^ 2 := fun w hw c ↦ by
    by_cases hwc : p w c = 0
    · simp [hwc]
    · have h1 := (h1pw w hw c).ne'
      simp only [hwc, ↓reduceIte]; field_simp
  simp only [chiSqNorm]
  rw [Finset.sum_comm]
  have hcol : ∀ c : Fin q,
      (∑ w ∈ I, if p w c = 0 then 0 else (p w c * ψ c / (1 - p w c)) ^ 2 / p w c) ≤
        ((M + 1) ^ 2 / M ^ 3) * (if pr c = 0 then 0 else (ψ c) ^ 2 / pr c) := fun c ↦ by
    have hsum_w : (∑ w ∈ I, if p w c = 0 then 0 else (p w c * ψ c / (1 - p w c)) ^ 2 / p w c) =
        (∑ w ∈ I, p w c / (1 - p w c) ^ 2) * (ψ c) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w hw ↦ hterm_eq w hw c
    rw [hsum_w]
    by_cases hprc : pr c = 0
    · simp [hprc, hsupp c hprc]
    · simp only [hprc, ↓reduceIte]
      have hpr_pos : 0 < pr c := lt_of_le_of_ne
        (div_nonneg (treeRecWeight_nonneg L I hp1 c) hZpos.le) (Ne.symm hprc)
      have hcL : c ∈ L := by
        by_contra hcL
        simp [pr, treeRecStep_def, treeRecWeight_def, hcL] at hprc
      set s := ∑ w ∈ I, p w c
      have hprod_le : ∏ w ∈ I, (1 - p w c) ≤ Real.exp (-s) := by
        calc ∏ w ∈ I, (1 - p w c) ≤ ∏ w ∈ I, Real.exp (-p w c) :=
              Finset.prod_le_prod₀ (fun w hw ↦ sub_nonneg.mpr (hp1 w hw c))
                (fun w _ ↦ one_sub_le_exp_neg _)
          _ = Real.exp (-s) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
      have hpr_upper : pr c ≤ Real.exp (-s) / M := by
        have h1 : pr c = (∏ w ∈ I, (1 - p w c)) / treeRecZ L I p := by
          simp [pr, treeRecStep_def, treeRecWeight_def, hcL]
        rw [h1]
        exact (div_le_div_of_nonneg_right hprod_le hZpos.le).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le hM hZ)
      have hdenom_lb : ∀ w ∈ I, (M / (M + 1)) ^ 2 ≤ (1 - p w c) ^ 2 := fun w hw ↦ by
        have h1 : M / (M + 1) ≤ 1 - p w c := by
          have := hw_le w hw c
          have h2 : M / (M + 1) = 1 - 1 / (M + 1) := by field_simp; ring
          linarith
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hsum_ratio : ∑ w ∈ I, p w c / (1 - p w c) ^ 2 ≤ ((M + 1) / M) ^ 2 * s := by
        calc ∑ w ∈ I, p w c / (1 - p w c) ^ 2
            ≤ ∑ w ∈ I, p w c / (M / (M + 1)) ^ 2 :=
              Finset.sum_le_sum fun w hw ↦
                div_le_div_of_nonneg_left (hp0 w hw c) (by positivity) (hdenom_lb w hw)
          _ = ((M + 1) / M) ^ 2 * s := by
              rw [← Finset.sum_div]; dsimp only [s]; field_simp
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun w hw ↦ hp0 w hw c
      have hfactor : (∑ w ∈ I, p w c / (1 - p w c) ^ 2) * pr c ≤ (M + 1) ^ 2 / M ^ 3 := by
        calc (∑ w ∈ I, p w c / (1 - p w c) ^ 2) * pr c
            ≤ (((M + 1) / M) ^ 2 * s) * (Real.exp (-s) / M) :=
              mul_le_mul hsum_ratio hpr_upper hpr_pos.le (by positivity)
          _ = ((M + 1) ^ 2 / M ^ 3) * (s * Real.exp (-s)) := by field_simp
          _ ≤ ((M + 1) ^ 2 / M ^ 3) * 1 :=
              mul_le_mul_of_nonneg_left (mul_exp_neg_le_one s) (by positivity)
          _ = (M + 1) ^ 2 / M ^ 3 := mul_one _
      calc (∑ w ∈ I, p w c / (1 - p w c) ^ 2) * (ψ c) ^ 2
          = ((∑ w ∈ I, p w c / (1 - p w c) ^ 2) * pr c) * ((ψ c) ^ 2 / pr c) := by
            field_simp
        _ ≤ ((M + 1) ^ 2 / M ^ 3) * ((ψ c) ^ 2 / pr c) :=
            mul_le_mul_of_nonneg_right hfactor (div_nonneg (sq_nonneg _) hpr_pos.le)
  calc ∑ c : Fin q, ∑ w ∈ I,
        (if p w c = 0 then (0 : ℝ) else (p w c * ψ c / (1 - p w c)) ^ 2 / p w c)
      ≤ ∑ c : Fin q,
          ((M + 1) ^ 2 / M ^ 3) * (if pr c = 0 then (0 : ℝ) else (ψ c) ^ 2 / pr c) :=
        Finset.sum_le_sum fun c _ ↦ hcol c
    _ = ((M + 1) ^ 2 / M ^ 3) * chiSqNorm pr ψ := by rw [← Finset.mul_sum, chiSqNorm_def]

end TreeJacobianContraction

/-! ### Exact Covariance Vector and Tree Recursion Bridge -/

section TreeCovarianceBridge

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {q : ℕ}

/-- Two-site covariance vector `a ↦ μ(r ← a, u ← c) - μ(r ← a) * μ(u ← c)` at vertex `r` for
target color `c` at `u`. -/
noncomputable def treeCovVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (r u : V) (c : Fin q) (a : Fin q) : ℝ :=
  unpinnedJointMarginal G L r u a c - unpinnedMarginal G L r a * unpinnedMarginal G L u c

lemma treeCovVec_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (r u : V) (c a : Fin q) :
    treeCovVec G L r u c a =
      unpinnedJointMarginal G L r u a c - unpinnedMarginal G L r a * unpinnedMarginal G L u c :=
  rfl

lemma treeCovVec_eq_zero_of_marginal_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (r u : V) (c : Fin q) {a : Fin q}
    (ha : unpinnedMarginal G L r a = 0) :
    treeCovVec G L r u c a = 0 := by
  rw [treeCovVec_def, unpinnedJointMarginal_eq_zero_of_marginal_eq_zero ha, ha, zero_mul, sub_zero]

lemma sum_treeCovVec_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset (Fin q)} (hL : (properListColorings G L).Nonempty) (r u : V) (c : Fin q) :
    ∑ a : Fin q, treeCovVec G L r u c a = 0 := by
  simp only [treeCovVec_def, Finset.sum_sub_distrib, sum_unpinnedJointMarginal_left,
    ← Finset.sum_mul, sum_unpinnedMarginal_eq_one hL r, one_mul, sub_self]

lemma chiSqNorm_treeCovVec_self_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset (Fin q)} (hL : (properListColorings G L).Nonempty) (u : V) (c : Fin q) :
    chiSqNorm (unpinnedMarginal G L u) (treeCovVec G L u u c) ≤
      unpinnedMarginal G L u c * (1 - unpinnedMarginal G L u c) := by
  let pu := unpinnedMarginal G L u
  have hpu0 : ∀ a, 0 ≤ pu a := fun a ↦ unpinnedMarginal_nonneg G L u a
  have hpu_sum : ∑ a : Fin q, pu a = 1 := sum_unpinnedMarginal_eq_one hL u
  have hcov : ∀ a : Fin q, treeCovVec G L u u c a =
      pu a * ((if a = c then (1 : ℝ) else 0) - pu c) := fun a ↦ by
    rw [treeCovVec_def, unpinnedJointMarginal_self]
    split_ifs <;> ring
  have hterm : ∀ a : Fin q,
      (if pu a = 0 then 0 else (treeCovVec G L u u c a) ^ 2 / pu a) =
        pu a * ((if a = c then (1 : ℝ) else 0) - pu c) ^ 2 := fun a ↦ by
    rw [hcov a]
    by_cases ha : pu a = 0
    · simp [ha]
    · simp only [ha, ↓reduceIte]; field_simp
  have hexp : ∑ a : Fin q, pu a * ((if a = c then (1 : ℝ) else 0) - pu c) ^ 2 =
      pu c * (1 - pu c) := by
    have h1 : ∀ a : Fin q, pu a * ((if a = c then (1 : ℝ) else 0) - pu c) ^ 2 =
        (if a = c then pu c * (1 - 2 * pu c) else 0) + (pu c) ^ 2 * pu a := fun a ↦ by
      by_cases hac : a = c
      · subst hac; simp; ring
      · simp [hac]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [← Finset.mul_sum, hpu_sum]
    simp; ring
  exact le_of_eq ((Finset.sum_congr rfl fun a _ ↦ hterm a).trans hexp)

/-- Bridge between `tree_cov_root_subtree_eq_sum` and `treeJacStep` along a child edge `r - w`. -/
theorem treeCovVec_root_subtree_eq_treeJacStep (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) {w u : V} (hw : w ∈ T.neighborFinset r)
    (hu : u ∈ subtreeVerts T r w) (c : Fin q) [DecidablePred (· ∈ subtreeVerts T r w)] :
    treeCovVec T L r u c =
      treeJacStep (unpinnedMarginal T L r)
        (unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩)
        (treeCovVec (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, hu⟩ c) := by
  ext a
  exact tree_cov_root_subtree_eq_sum hT L hL r hw hu a c

end TreeCovarianceBridge

/-! ### Path Induction, Covariance Decay, Sphere Bounds, and Marginal Ratio Bounds -/

section TreePathDecay

private lemma tree_dist_subtree_eq_of_dist_eq_succ {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {r w u : V} {n : ℕ}
    (hadj : T.Adj r w) (hu : u ∈ subtreeVerts T r w) (hdist : T.dist r u = n + 1) :
    (T.induce (subtreeVerts T r w)).dist
      ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, hu⟩ = n := by
  have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
  have hed := subtreeVerts_branch_edist hT hadj hu
  have hed1 : T.edist r u = (T.dist r u : ℕ∞) := by
    rw [edist_eq_length_of_isPath hT (treePath_isPath hT r u), length_treePath]
  have hed2 : (T.induce (subtreeVerts T r w)).edist ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, hu⟩ =
      ((T.induce (subtreeVerts T r w)).dist ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, hu⟩ : ℕ∞) := by
    rw [edist_eq_length_of_isPath hTw (treePath_isPath hTw _ _), length_treePath]
  rw [hed1, hed2, hdist] at hed
  norm_cast at hed
  omega

private lemma subtreeVerts_slack {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ}
    (L : V → Finset (Fin q)) {r w : V} (hadj : T.Adj r w) {M : ℕ}
    (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    [DecidablePred (· ∈ subtreeVerts T r w)] (x : subtreeVerts T r w) :
    (T.induce (subtreeVerts T r w)).degree x + M ≤ (L x.1).card := by
  rcases x with ⟨x, hx⟩
  have hLx := hL x
  by_cases hxw : x = w
  · subst hxw
    have hdeg := subtreeVerts_branch_degree hT hadj
    change (T.induce (subtreeVerts T r x)).degree ⟨x, mem_subtreeVerts_self hT r x⟩ + M ≤
      (L x).card
    omega
  · rw [subtreeVerts_branch_degree_ne hT hadj hx hxw]; exact hLx

/-- Multi-step Fisher-Rao `χ²` covariance decay along the unique path in `T` from `r` to `u`:
if `T.degree x + M ≤ (L x).card` (`1 ≤ M`) for all `x`, then
`χ²(μ_T(r ← ·), Cov_T(r ← ·, u ← c)) ≤ (1 / M^2)^(dist_T(r, u)) * (1 / M)`. -/
theorem chiSqNorm_treeCovVec_le {q : ℕ} {M : ℕ} (hM : 1 ≤ M) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      {T : SimpleGraph V} [DecidableRel T.Adj], T.IsTree →
      ∀ (L : V → Finset (Fin q)) (_hL : ∀ x : V, T.degree x + M ≤ (L x).card)
      (r u : V) (_hdist : T.dist r u = n) (c : Fin q),
      chiSqNorm (unpinnedMarginal T L r) (treeCovVec T L r u c) ≤
        (1 / (M : ℝ) ^ 2) ^ n * (1 / (M : ℝ))
  | 0, V, _, _, T, _, hT, L, hL, r, u, hdist, c => by
    classical
    have hru : r = u := hT.connected.dist_eq_zero_iff.mp hdist
    subst hru
    have hNe : (properListColorings T L).Nonempty :=
      card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by
        have := hL x; omega
    have hself := chiSqNorm_treeCovVec_self_le hNe r c
    have hbounds := tree_root_marginal_bounds hT L r hM hM
      (fun x _ ↦ hL x) (hL r)
    have hle : unpinnedMarginal T L r c ≤ 1 / (M : ℝ) := (hbounds.2.2.1 c).2
    have h1 : 1 - unpinnedMarginal T L r c ≤ 1 := by
      linarith [unpinnedMarginal_nonneg T L r c]
    simp only [pow_zero, one_mul]
    exact hself.trans ((mul_le_of_le_one_right (unpinnedMarginal_nonneg T L r c) h1).trans hle)
  | n + 1, V, _, _, T, _, hT, L, hL, r, u, hdist, c => by
    classical
    have hur : u ≠ r := fun h ↦ by subst h; simp at hdist
    obtain ⟨w, ⟨hw, hu⟩, _⟩ := exists_unique_branch_of_ne hT hur
    have hadj : T.Adj r w := (T.mem_neighborFinset r w).mp hw
    have hNe : (properListColorings T L).Nonempty :=
      card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by
        have := hL x; omega
    let Tw := T.induce (subtreeVerts T r w)
    let Lw : subtreeVerts T r w → Finset (Fin q) := fun x ↦ L x.1
    let w₀ : subtreeVerts T r w := ⟨w, mem_subtreeVerts_self hT r w⟩
    let u₀ : subtreeVerts T r w := ⟨u, hu⟩
    have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
    have hdist' : Tw.dist w₀ u₀ = n := tree_dist_subtree_eq_of_dist_eq_succ hT hadj hu hdist
    have hL' : ∀ x : subtreeVerts T r w, Tw.degree x + M ≤ (Lw x).card :=
      subtreeVerts_slack hT L hadj hL
    have ih := chiSqNorm_treeCovVec_le hM n hTw Lw hL' w₀ u₀ hdist' c
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    let pChild : V → Fin q → ℝ := fun y a ↦
      unpinnedMarginal (T.induce (subtreeVerts T r y)) (fun x ↦ L x.1)
        ⟨y, mem_subtreeVerts_self hT r y⟩ a
    have hbounds := tree_root_marginal_bounds hT L r hM hM (fun x _ ↦ hL x) (hL r)
    have hZ_ge : (M : ℝ) ≤ treeRecZ (L r) (T.neighborFinset r) pChild := hbounds.1
    have hrec_eq : unpinnedMarginal T L r = treeRecStep (L r) (T.neighborFinset r) pChild := by
      ext a; exact tree_marginal_recursion hT L hNe r a
    have hcov_eq : treeCovVec T L r u c =
        treeJacStep (unpinnedMarginal T L r) (pChild w) (treeCovVec Tw Lw w₀ u₀ c) :=
      treeCovVec_root_subtree_eq_treeJacStep hT L hNe r hw hu c
    have hstep := chiSqNorm_treeJacStep_le (L r) (T.neighborFinset r) (p := pChild) hw
      (fun _ _ ↦ unpinnedMarginal_nonneg _ _ _)
      (fun _ _ ↦ unpinnedMarginal_le_one _ _ _)
      hMpos hMpos
      (fun a ↦ tree_nonroot_marginal_le hT L r hM (fun x _ ↦ hL x) hw a)
      hZ_ge
      (fun a ha ↦ treeCovVec_eq_zero_of_marginal_eq_zero Tw Lw w₀ u₀ c ha)
    rw [hcov_eq, hrec_eq]
    calc chiSqNorm _ _ ≤ (1 / ((M : ℝ) * (M : ℝ))) * chiSqNorm _ _ := hstep
      _ ≤ (1 / ((M : ℝ) * (M : ℝ))) * ((1 / (M : ℝ) ^ 2) ^ n * (1 / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / (M : ℝ) ^ 2) ^ (n + 1) * (1 / (M : ℝ)) := by
          rw [pow_succ', pow_one]; ring

/-- Exponential `χ²` decay along a tree path when `M ≥ 7` and `η ≤ 1`. -/
theorem chiSqNorm_treeCovVec_le_exp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q M : ℕ}
    (hM7 : 7 ≤ M) {η : ℝ} (hη : η ≤ 1)
    (L : V → Finset (Fin q)) (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    (r u : V) (c : Fin q) :
    chiSqNorm (unpinnedMarginal T L r) (treeCovVec T L r u c) ≤
      Real.exp (-η / 2 * (T.dist r u : ℝ)) * (1 / (M : ℝ)) := by
  have hM1 : 1 ≤ M := by omega
  have hMreal : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM7
  have hbase := chiSqNorm_treeCovVec_le hM1 (T.dist r u) hT L hL r u rfl c
  have hstep := inv_sq_contraction_le_exp hMreal hη
  calc chiSqNorm (unpinnedMarginal T L r) (treeCovVec T L r u c)
      ≤ (1 / (M : ℝ) ^ 2) ^ T.dist r u * (1 / (M : ℝ)) := hbase
    _ ≤ (Real.exp (-η / 2)) ^ T.dist r u * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hstep _) (by positivity)
    _ = Real.exp (-η / 2 * (T.dist r u : ℝ)) * (1 / (M : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 2; ring

/-- Root marginal lower bound `exp(-Δ / M) / q ≤ μ_T(r ← a)` for `a ∈ L r` on a tree with maximum
degree at most `Δ` and list-degree slack `M ≥ 1`. -/
theorem tree_root_marginal_ge_exp_div_q {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ M : ℕ}
    (hM : 1 ≤ M) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    (L : V → Finset (Fin q)) (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    (r : V) {a : Fin q} (ha : a ∈ L r) :
    Real.exp (-(Δ : ℝ) / (M : ℝ)) / (q : ℝ) ≤ unpinnedMarginal T L r a := by
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbounds := tree_root_marginal_bounds hT L r hM hM (fun x _ ↦ hL x) (hL r)
  have hlow := (hbounds.2.2.2 a ha).2
  have hbase : 0 ≤ 1 - 1 / ((M : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hpow : (1 - 1 / ((M : ℝ) + 1)) ^ Δ ≤ (1 - 1 / ((M : ℝ) + 1)) ^ T.degree r :=
    pow_le_pow_of_le_one hbase (sub_le_self 1 (by positivity)) (hΔ r)
  have hLcard : ((L r).card : ℝ) ≤ (q : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ (L r)))
  have hLpos : (0 : ℝ) < (L r).card := by
    have : 1 ≤ (L r).card := by have := hL r; omega
    exact Nat.cast_pos.mpr this
  calc Real.exp (-(Δ : ℝ) / (M : ℝ)) / (q : ℝ)
      ≤ (1 - 1 / ((M : ℝ) + 1)) ^ Δ / (q : ℝ) :=
        div_le_div_of_nonneg_right (one_sub_inv_add_one_pow_ge_exp hMpos Δ) (Nat.cast_nonneg q)
    _ ≤ (1 - 1 / ((M : ℝ) + 1)) ^ T.degree r / (q : ℝ) :=
        div_le_div_of_nonneg_right hpow (Nat.cast_nonneg q)
    _ ≤ (1 - 1 / ((M : ℝ) + 1)) ^ T.degree r / ((L r).card : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hbase _) hLpos hLcard
    _ ≤ unpinnedMarginal T L r a := hlow

/-- Single-vertex conditional marginal decay `|μ_T(u ← c | r ← a) - μ_T(u ← c)|` along a tree
path of length `ℓ = T.dist r u`. -/
theorem abs_listColoringMarginal_sub_unpinnedMarginal_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ M : ℕ}
    (hM7 : 7 ≤ M) {η : ℝ} (hη : η ≤ 1) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    (L : V → Finset (Fin q)) (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    (r u : V) {a : Fin q} (ha : a ∈ L r) (c : Fin q) :
    |listColoringMarginal T L {r} (fun _ ↦ a) u c - unpinnedMarginal T L u c| ≤
      Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
        Real.exp (-η / 4 * (T.dist r u : ℝ)) := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr
    (lt_of_lt_of_le (Finset.card_pos.mpr ⟨a, ha⟩) (by simpa using Finset.card_le_univ (L r)))
  have hpr_ge := tree_root_marginal_ge_exp_div_q hT hM1 hΔ L hL r ha
  have hpr_pos : 0 < unpinnedMarginal T L r a := lt_of_lt_of_le (by positivity) hpr_ge
  have hcov_eq : listColoringMarginal T L {r} (fun _ ↦ a) u c - unpinnedMarginal T L u c =
      treeCovVec T L r u c a / unpinnedMarginal T L r a := by
    rw [treeCovVec_def, unpinnedJointMarginal_eq_mul_listColoringMarginal]
    field_simp
  rw [hcov_eq, abs_div, abs_of_pos hpr_pos]
  have hsq := (sq_le_mul_chiSqNorm (unpinnedMarginal_nonneg T L r)
    (fun b hb ↦ treeCovVec_eq_zero_of_marginal_eq_zero T L r u c hb) a).trans
    (mul_le_mul_of_nonneg_left (chiSqNorm_treeCovVec_le_exp hT hM7 hη L hL r u c)
      (unpinnedMarginal_nonneg T L r a))
  have habs_le : |treeCovVec T L r u c a| ≤
      Real.sqrt (unpinnedMarginal T L r a *
        (Real.exp (-η / 2 * (T.dist r u : ℝ)) * (1 / (M : ℝ)))) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hinv_sqrt : 1 / Real.sqrt (unpinnedMarginal T L r a) ≤
      Real.sqrt (q : ℝ) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) := by
    have h1 : Real.exp (-(Δ : ℝ) / (2 * (M : ℝ))) / Real.sqrt (q : ℝ) ≤
        Real.sqrt (unpinnedMarginal T L r a) := by
      calc Real.exp (-(Δ : ℝ) / (2 * (M : ℝ))) / Real.sqrt (q : ℝ)
          = Real.sqrt (Real.exp (-(Δ : ℝ) / (M : ℝ)) / (q : ℝ)) := by
            rw [Real.sqrt_div (Real.exp_pos _).le, ← Real.exp_half]
            congr 2; ring
        _ ≤ Real.sqrt (unpinnedMarginal T L r a) := Real.sqrt_le_sqrt hpr_ge
    calc 1 / Real.sqrt (unpinnedMarginal T L r a)
        ≤ 1 / (Real.exp (-(Δ : ℝ) / (2 * (M : ℝ))) / Real.sqrt (q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) h1
      _ = Real.sqrt (q : ℝ) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) := by
          rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  have hsqrt_ne : Real.sqrt (unpinnedMarginal T L r a) ≠ 0 := (Real.sqrt_pos.mpr hpr_pos).ne'
  have hexp_eq : Real.exp (-η / 2 * (T.dist r u : ℝ) / 2) =
      Real.exp (-η / 4 * (T.dist r u : ℝ)) := by congr 1; ring
  calc |treeCovVec T L r u c a| / unpinnedMarginal T L r a
      ≤ Real.sqrt (unpinnedMarginal T L r a *
          (Real.exp (-η / 2 * (T.dist r u : ℝ)) * (1 / (M : ℝ)))) /
          unpinnedMarginal T L r a := div_le_div_of_nonneg_right habs_le hpr_pos.le
    _ = (1 / Real.sqrt (unpinnedMarginal T L r a)) *
          (Real.exp (-η / 4 * (T.dist r u : ℝ)) * (1 / Real.sqrt (M : ℝ))) := by
        rw [Real.sqrt_mul (unpinnedMarginal_nonneg T L r a),
          Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, Real.sqrt_div zero_le_one,
          Real.sqrt_one, hexp_eq]
        conv_lhs => rhs; rw [← Real.sq_sqrt (unpinnedMarginal_nonneg T L r a)]
        field_simp
    _ ≤ (Real.sqrt (q : ℝ) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ)))) *
          (Real.exp (-η / 4 * (T.dist r u : ℝ)) * (1 / Real.sqrt (M : ℝ))) :=
        mul_le_mul_of_nonneg_right hinv_sqrt (by positivity)
    _ = Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
          Real.exp (-η / 4 * (T.dist r u : ℝ)) := by
        rw [Real.sqrt_div (Nat.cast_nonneg q)]; ring

/-- Single-vertex total-variation influence decay between two feasible root colors `a, b ∈ L r`
at any vertex `u` in `T`. -/
theorem tvDistVec_listColoringMarginal_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ M : ℕ}
    (hM7 : 7 ≤ M) {η : ℝ} (hη : η ≤ 1) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    (L : V → Finset (Fin q)) (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    (r u : V) {a b : Fin q} (ha : a ∈ L r) (hb : b ∈ L r) :
    tvDistVec (listColoringMarginal T L {r} (fun _ ↦ a) u)
        (listColoringMarginal T L {r} (fun _ ↦ b) u) ≤
      (q : ℝ) * Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
        Real.exp (-η / 4 * (T.dist r u : ℝ)) := by
  rw [tvDistVec_apply]
  have hterm : ∀ c : Fin q,
      |listColoringMarginal T L {r} (fun _ ↦ a) u c -
          listColoringMarginal T L {r} (fun _ ↦ b) u c| ≤
        2 * (Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
          Real.exp (-η / 4 * (T.dist r u : ℝ))) := fun c ↦ by
    calc |listColoringMarginal T L {r} (fun _ ↦ a) u c -
            listColoringMarginal T L {r} (fun _ ↦ b) u c|
        ≤ |listColoringMarginal T L {r} (fun _ ↦ a) u c - unpinnedMarginal T L u c| +
            |listColoringMarginal T L {r} (fun _ ↦ b) u c - unpinnedMarginal T L u c| := by
          simpa [sub_sub_sub_cancel_right] using
            abs_sub (listColoringMarginal T L {r} (fun _ ↦ a) u c - unpinnedMarginal T L u c)
              (listColoringMarginal T L {r} (fun _ ↦ b) u c - unpinnedMarginal T L u c)
      _ ≤ _ := by
          linarith [abs_listColoringMarginal_sub_unpinnedMarginal_le hT hM7 hη hΔ L hL r u ha c,
            abs_listColoringMarginal_sub_unpinnedMarginal_le hT hM7 hη hΔ L hL r u hb c]
  calc (1 / 2 : ℝ) * ∑ c : Fin q,
        |listColoringMarginal T L {r} (fun _ ↦ a) u c -
          listColoringMarginal T L {r} (fun _ ↦ b) u c|
      ≤ (1 / 2 : ℝ) * ∑ _c : Fin q,
          (2 * (Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
            Real.exp (-η / 4 * (T.dist r u : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hterm c) (by norm_num)
    _ = (q : ℝ) * Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
          Real.exp (-η / 4 * (T.dist r u : ℝ)) := by
        simp; ring

/-- Symmetric single-boundary influence decay `|μ_T(r ← c | u ← a) - μ_T(r ← c | u ← b)|`
for two feasible colors `a, b ∈ L u` at distance `T.dist r u` from `r`. -/
theorem abs_listColoringMarginal_single_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ M : ℕ}
    (hM7 : 7 ≤ M) {η : ℝ} (hη : η ≤ 1) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    (L : V → Finset (Fin q)) (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    (r u : V) {a b : Fin q} (ha : a ∈ L u) (hb : b ∈ L u) (c : Fin q) :
    |listColoringMarginal T L {u} (fun _ ↦ a) r c -
        listColoringMarginal T L {u} (fun _ ↦ b) r c| ≤
      2 * Real.sqrt ((q : ℝ) / (M : ℝ)) * Real.exp ((Δ : ℝ) / (2 * (M : ℝ))) *
        Real.exp (-η / 4 * (T.dist r u : ℝ)) := by
  have h1 := abs_listColoringMarginal_sub_unpinnedMarginal_le hT hM7 hη hΔ L hL u r ha c
  have h2 := abs_listColoringMarginal_sub_unpinnedMarginal_le hT hM7 hη hΔ L hL u r hb c
  rw [dist_comm] at h1 h2
  calc |listColoringMarginal T L {u} (fun _ ↦ a) r c -
          listColoringMarginal T L {u} (fun _ ↦ b) r c|
      ≤ |listColoringMarginal T L {u} (fun _ ↦ a) r c - unpinnedMarginal T L r c| +
          |listColoringMarginal T L {u} (fun _ ↦ b) r c - unpinnedMarginal T L r c| := by
        simpa [sub_sub_sub_cancel_right] using
          abs_sub (listColoringMarginal T L {u} (fun _ ↦ a) r c - unpinnedMarginal T L r c)
            (listColoringMarginal T L {u} (fun _ ↦ b) r c - unpinnedMarginal T L r c)
    _ ≤ _ := by linarith

end TreePathDecay

end Papers.arxiv_2610_25391
