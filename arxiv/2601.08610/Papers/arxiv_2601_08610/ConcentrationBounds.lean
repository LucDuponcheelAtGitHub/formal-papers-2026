module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2601_08610.ProjectionBounds

import Mathlib.Tactic.IntervalCases

/-!
# Concentration Bounds for Quadratic and Bilinear Forms

This module formalizes monomial integrability on product probability spaces (`Measure.pi`),
Chebyshev's and Markov's tail bounds, second-moment concentration inequalities for quadratic and
bilinear forms (Lemma 10, compiled from Lemma 6), and the product-measure conditioning inequality
from Appendix G.1, Appendix I.2, and Appendix J of Guo, Toulis, and Wang (2026),
*Finite-sample Valid Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `integrable_id_of_integrable_sq`, `integrable_id_of_integrable_rpow`,
  `integrable_pow_of_le_two`: Lower-order monomial integrability on finite measure spaces.
* `measureReal_abs_ge_le_integral_sq_div`, `measureReal_abs_ge_le_integral_abs_div`:
  Chebyshev's second-moment inequality and Markov's $L^1$ inequality.
* `integrable_pi_comp_mul_comp`, `integral_pi_comp_mul_comp`,
  `integrable_pi_eval_mul_eval`, `integral_pi_eval_mul_eval`,
  `integrable_pi_four_eval_of_ne`, `integral_pi_four_eval_of_ne`: Product-measure integrability
  and expectation formulas for coordinate products of mean-zero i.i.d. random variables.
* `quadFormVec`, `bilinFormVec`, `integral_sq_quadFormVec_le`,
  `measureReal_abs_quadFormVec_div_ge_le`, `measureReal_quadFormVec_gt_le`,
  `integral_sq_bilinFormVec_eq`, `integral_sq_bilinFormVec_le`,
  `measureReal_abs_bilinFormVec_div_ge_le`, `measureReal_bilinFormVec_gt_le`:
  Lemma 10 (source Lemma 6):
  variance bounds and tail inequalities for quadratic forms $u^\top M u$ and bilinear forms
  $u^\top N v$.
* `measureReal_prod_le_of_section_le`: Product-space conditioning inequality
  $(\mu_1 \times \mu_2)(A) \le b + \mu_1(E^\complement)$ on good sections $E$.

## Source correspondence

* Appendix G.1 (line 1346) and Appendix I.2 (line 1622): `measureReal_prod_le_of_section_le`.
* Appendix J, Lemma 10 (compiled from Lemma 6 via `\addtocounter{lemma}{4}` at line 1632):
  Eq. (29) (`measureReal_abs_quadFormVec_div_ge_le`) and
  Eq. (30) (`measureReal_abs_bilinFormVec_div_ge_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory Matrix
open scoped ENNReal Finset Matrix

/-! ### 1. Monomial Integration on `Measure.pi`, Chebyshev's Inequality, and Lemma 10 -/

theorem integrable_id_of_integrable_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) : Integrable (fun x : ℝ ↦ x) ν := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem integrable_id_of_integrable_rpow {ν : Measure ℝ} [IsFiniteMeasure ν]
    {t : ℝ} (ht0 : 0 ≤ t) (ht : Integrable (fun x : ℝ ↦ |x| ^ (1 + t)) ν) :
    Integrable (fun x : ℝ ↦ x) ν := by
  refine ((integrable_const (1 : ℝ)).add ht).mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  by_cases hx : |x| ≤ 1
  · linarith [Real.rpow_nonneg (abs_nonneg x) (1 + t)]
  · have h1 : |x| ^ (1 : ℝ) ≤ |x| ^ (1 + t) :=
      Real.rpow_le_rpow_of_exponent_le (not_le.mp hx).le (by linarith)
    rw [Real.rpow_one] at h1; linarith

theorem integrable_pow_of_le_two {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) {k : ℕ} (hk : k ≤ 2) :
    Integrable (fun x : ℝ ↦ x ^ k) ν := by
  interval_cases k
  · simp
  · simpa using integrable_id_of_integrable_sq hsq
  · exact hsq

/-- Chebyshev's inequality: $\mathbb{P}(|Z| \ge \delta) \le \mathbb{E}[Z^2] / \delta^2$. -/
theorem measureReal_abs_ge_le_integral_sq_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable (fun ω ↦ (Z ω) ^ 2) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |Z ω|} ≤ (∫ ω, (Z ω) ^ 2 ∂μ) / δ ^ 2 := by
  let S : Set Ω := {ω | δ ≤ |Z ω|}
  have hS : MeasurableSet S := measurableSet_le measurable_const hZ_meas.norm
  have h_ind : ∀ ω : Ω, Set.indicator S (fun _ ↦ δ ^ 2) ω ≤ (Z ω) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]; exact (pow_le_pow_left₀ hδ.le hω 2).trans_eq (sq_abs (Z ω))
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg (Z ω)
  have hint_le := integral_mono ((integrable_const (δ ^ 2)).indicator hS) hZ_int h_ind
  rw [integral_indicator_const _ hS, smul_eq_mul] at hint_le
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr hint_le

/-- Markov's $L^1$ inequality: $\mathbb{P}(|Z| \ge \delta) \le \mathbb{E}[|Z|] / \delta$. -/
theorem measureReal_abs_ge_le_integral_abs_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |Z ω|} ≤ (∫ ω, |Z ω| ∂μ) / δ := by
  let S : Set Ω := {ω | δ ≤ |Z ω|}
  have hS : MeasurableSet S := measurableSet_le measurable_const hZ_meas.norm
  have h_ind : ∀ ω : Ω, Set.indicator S (fun _ ↦ δ) ω ≤ |Z ω| := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]; exact hω
    · rw [Set.indicator_of_notMem hω]; exact abs_nonneg (Z ω)
  have hZ_abs : Integrable (fun ω ↦ |Z ω|) μ := by simpa [Real.norm_eq_abs] using hZ_int.norm
  have hint_le := integral_mono ((integrable_const δ).indicator hS) hZ_abs h_ind
  rw [integral_indicator_const _ hS, smul_eq_mul] at hint_le
  exact (le_div_iff₀ hδ).mpr hint_le

private lemma prod_pow_ite_single {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    (∏ r : Fin m, (u r) ^ (if r = i then 1 else 0)) = u i := by
  have h : ∀ r : Fin m, (u r) ^ (if r = i then 1 else 0) = if r = i then u r else 1 := by
    intro r; by_cases hr : r = i <;> simp [hr]
  simp_rw [h]; simp

private lemma prod_pow_pair_eq_mul {m : ℕ} (u : Fin m → ℝ) (i j : Fin m) :
    (∏ r : Fin m, (u r) ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0))) =
      u i * u j := by
  simp_rw [pow_add, Finset.prod_mul_distrib, prod_pow_ite_single]

private lemma prod_pow_quad_eq_mul {m : ℕ} (u : Fin m → ℝ) (i j i' j' : Fin m) :
    (∏ r : Fin m,
      (u r) ^ (((if r = i then 1 else 0) + (if r = j then 1 else 0)) +
        ((if r = i' then 1 else 0) + (if r = j' then 1 else 0)))) =
      (u i * u j) * (u i' * u j') := by
  simp_rw [pow_add, Finset.prod_mul_distrib, prod_pow_ite_single]

theorem integrable_pi_comp_mul_comp {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_sq : Integrable (fun x : ℝ ↦ (g x) ^ 2) ν)
    (i j : Fin m) :
    Integrable (fun u : Fin m → ℝ ↦ g (u i) * g (u j))
      (Measure.pi fun _ : Fin m ↦ ν) := by
  have hrew : (fun u : Fin m → ℝ ↦ g (u i) * g (u j)) =
      fun u ↦ ∏ r : Fin m, (g (u r)) ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0)) :=
    funext fun u ↦ (prod_pow_pair_eq_mul (fun r ↦ g (u r)) i j).symm
  rw [hrew]
  have hg_id : Integrable g ν := by
    refine ((integrable_const (1 : ℝ)).add hg_sq).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)]
  refine Integrable.fintype_prod
    (f := fun r (x : ℝ) ↦ (g x) ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0))) fun r ↦ ?_
  have hk : (if r = i then 1 else 0) + (if r = j then 1 else 0) ≤ 2 := by
    have h1 : (if r = i then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if r = j then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  generalize (if r = i then 1 else 0) + (if r = j then 1 else 0) = k at hk
  interval_cases k
  · simp
  · simpa using hg_id
  · exact hg_sq

theorem integral_pi_comp_mul_comp {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mean : ∫ x : ℝ, g x ∂ν = 0)
    (hg_sq : Integrable (fun x : ℝ ↦ (g x) ^ 2) ν) (i j : Fin m) :
    (∫ u : Fin m → ℝ, g (u i) * g (u j) ∂(Measure.pi fun _ : Fin m ↦ ν)) =
      if i = j then ∫ x : ℝ, (g x) ^ 2 ∂ν else 0 := by
  have _ := hg_meas
  have _ := hg_sq
  have hrew : (fun u : Fin m → ℝ ↦ g (u i) * g (u j)) =
      fun u ↦ ∏ r : Fin m, (g (u r)) ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0)) :=
    funext fun u ↦ (prod_pow_pair_eq_mul (fun r ↦ g (u r)) i j).symm
  rw [hrew, integral_fintype_prod_eq_prod
    (fun r (x : ℝ) ↦ (g x) ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0)))]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hterm : ∀ r : Fin m,
        (∫ x : ℝ, (g x) ^ ((if r = i then 1 else 0) + (if r = i then 1 else 0)) ∂ν) =
          if r = i then ∫ x : ℝ, (g x) ^ 2 ∂ν else 1 := fun r ↦ by
      by_cases hr : r = i
      · subst hr; simp
      · simp [hr, probReal_univ]
    simp_rw [hterm]; simp
  · rw [ite_eq_right hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, hg_mean])

theorem integrable_pi_eval_mul_eval {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) (i j : Fin m) :
    Integrable (fun u : Fin m → ℝ ↦ u i * u j) (Measure.pi fun _ : Fin m ↦ ν) :=
  integrable_pi_comp_mul_comp measurable_id hsq i j

theorem integral_pi_eval_mul_eval {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) (i j : Fin m) :
    (∫ u : Fin m → ℝ, u i * u j ∂(Measure.pi fun _ : Fin m ↦ ν)) =
      if i = j then ∫ x : ℝ, x ^ 2 ∂ν else 0 :=
  integral_pi_comp_mul_comp (g := id) measurable_id hmean hsq i j

theorem integrable_pi_four_eval_of_ne {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {i j i' j' : Fin m} (hij : i ≠ j) (hi'j' : i' ≠ j') :
    Integrable (fun u : Fin m → ℝ ↦ (u i * u j) * (u i' * u j'))
      (Measure.pi fun _ : Fin m ↦ ν) := by
  have hrew : (fun u : Fin m → ℝ ↦ (u i * u j) * (u i' * u j')) =
      fun u ↦ ∏ r : Fin m,
        (u r) ^ (((if r = i then 1 else 0) + (if r = j then 1 else 0)) +
          ((if r = i' then 1 else 0) + (if r = j' then 1 else 0))) :=
    funext fun u ↦ (prod_pow_quad_eq_mul u i j i' j').symm
  rw [hrew]
  refine Integrable.fintype_prod fun r ↦ integrable_pow_of_le_two hsq ?_
  have h1 : (if r = i then 1 else 0) + (if r = j then 1 else 0) ≤ 1 := by
    by_cases hri : r = i
    · subst hri; simp [hij]
    · split_ifs <;> omega
  have h2 : (if r = i' then 1 else 0) + (if r = j' then 1 else 0) ≤ 1 := by
    by_cases hri : r = i'
    · subst hri; simp [hi'j']
    · split_ifs <;> omega
  omega

theorem integral_pi_four_eval_of_ne {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {i j i' j' : Fin m} (hij : i ≠ j) (hi'j' : i' ≠ j') :
    (∫ u : Fin m → ℝ, (u i * u j) * (u i' * u j') ∂(Measure.pi fun _ : Fin m ↦ ν)) =
      if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then (∫ x : ℝ, x ^ 2 ∂ν) ^ 2 else 0 := by
  have _ := hsq
  have hrew : (fun u : Fin m → ℝ ↦ (u i * u j) * (u i' * u j')) =
      fun u ↦ ∏ r : Fin m,
        (u r) ^ (((if r = i then 1 else 0) + (if r = j then 1 else 0)) +
          ((if r = i' then 1 else 0) + (if r = j' then 1 else 0))) :=
    funext fun u ↦ (prod_pow_quad_eq_mul u i j i' j').symm
  rw [hrew, integral_fintype_prod_eq_prod
    (fun r (x : ℝ) ↦
      x ^ (((if r = i then 1 else 0) + (if r = j then 1 else 0)) +
        ((if r = i' then 1 else 0) + (if r = j' then 1 else 0))))]
  by_cases hpair : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)
  · rw [ite_eq_left hpair]
    have hexp : ∀ r : Fin m,
        ((if r = i then 1 else 0) + (if r = j then 1 else 0)) +
          ((if r = i' then 1 else 0) + (if r = j' then 1 else 0)) =
          if r = i then 2 else if r = j then 2 else 0 := fun r ↦ by
      rcases hpair with ⟨hi', hj'⟩ | ⟨hi', hj'⟩ <;> { subst hi' hj'; split_ifs <;> omega }
    simp_rw [hexp]
    have hterm : ∀ r : Fin m,
        (∫ x : ℝ, x ^ (if r = i then 2 else if r = j then 2 else 0) ∂ν) =
          (if r = i then ∫ x : ℝ, x ^ 2 ∂ν else 1) *
            (if r = j then ∫ x : ℝ, x ^ 2 ∂ν else 1) := fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp [hij]
      · by_cases hrj : r = j
        · subst hrj; simp [hri]
        · simp [hri, hrj, probReal_univ]
    simp_rw [hterm]; rw [Finset.prod_mul_distrib]; simp [sq]
  · rw [ite_eq_right hpair]
    by_cases hi' : i' = i ∨ i' = j
    · have hj' : j' ≠ i ∧ j' ≠ j := by
        rcases hi' with rfl | rfl
        · exact ⟨fun h ↦ hi'j' h.symm, fun h ↦ hpair (Or.inl ⟨rfl, h⟩)⟩
        · exact ⟨fun h ↦ hpair (Or.inr ⟨rfl, h⟩), fun h ↦ hi'j' h.symm⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j') ?_
      have hi'j'_ne : j' ≠ i' := Ne.symm hi'j'
      simp [hj'.1, hj'.2, hi'j'_ne, hmean]
    · push Not at hi'
      exact Finset.prod_eq_zero (Finset.mem_univ i') (by simp [hi'.1, hi'.2, hi'j', hmean])

/-- Quadratic form $u^\top M u = \sum_{i, j} u_i M_{ij} u_j$ (Appendix J, Lemma 10). -/
def quadFormVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, M i j * (u i * u j)

theorem quadFormVec_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadFormVec M u = ∑ i : Fin m, ∑ j : Fin m, M i j * (u i * u j) := by rfl

theorem quadFormVec_eq_dotProduct_mulVec {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadFormVec M u = dotProduct u (M.mulVec u) := by
  simp only [quadFormVec_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem quadFormVec_eq_offDiagMatrix_add_diag {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadFormVec M u =
      quadFormVec (offDiagMatrix M) u + ∑ i : Fin m, M i i * (u i) ^ 2 := by
  rw [quadFormVec_def, quadFormVec_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ j : Fin m, M i j * (u i * u j) =
      offDiagMatrix M i j * (u i * u j) + if j = i then M i i * (u i) ^ 2 else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [offDiagMatrix_apply, sq]
    · have hij : i ≠ j := Ne.symm hji; simp [offDiagMatrix_apply, hij, hji]
  simp_rw [hterm]; rw [Finset.sum_add_distrib]; simp

theorem measurable_quadFormVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (quadFormVec M) := by
  rw [funext (quadFormVec_def M)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply i).mul (measurable_pi_apply j))

/-- Bilinear form $u^\top N v = \sum_{i, j} u_i N_{ij} v_j$ (Appendix J, Lemma 10). -/
def bilinFormVec {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, N i j * (u i * v j)

theorem bilinFormVec_def {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) :
    bilinFormVec N u v = ∑ i : Fin m, ∑ j : Fin k, N i j * (u i * v j) := by rfl

theorem bilinFormVec_eq_dotProduct_mulVec {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) :
    bilinFormVec N u v = dotProduct u (N.mulVec v) := by
  simp only [bilinFormVec_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem measurable_bilinFormVec_uncurry {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ) :
    Measurable (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ bilinFormVec N p.1 p.2) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))

theorem sq_quadFormVec_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    (quadFormVec M u) ^ 2 =
      ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
        (M p.1 p.2 * M q.1 q.2) * ((u p.1 * u p.2) * (u q.1 * u q.2)) := by
  have h1 : quadFormVec M u = ∑ p : Fin m × Fin m, M p.1 p.2 * (u p.1 * u p.2) := by
    rw [quadFormVec_def, Fintype.sum_prod_type]
  rw [h1, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

theorem integrable_sq_quadFormVec_of_diag_zero {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i : Fin m, M i i = 0) :
    Integrable (fun u : Fin m → ℝ ↦ (quadFormVec M u) ^ 2)
      (Measure.pi fun _ : Fin m ↦ ν) := by
  simp_rw [sq_quadFormVec_eq_sum]
  refine integrable_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ ?_
  by_cases hp : p.1 = p.2
  · simp [hp, hM p.2]
  · by_cases hq : q.1 = q.2
    · simp [hq, hM q.2]
    · exact (integrable_pi_four_eval_of_ne hsq hp hq).const_mul _

/-- Second-moment bound $\mathbb{E}[(u^\top M u)^2] \le 2 (\mathbb{E}[u_1^2])^2 \|M\|_F^2$
for zero-diagonal $M$ (Lemma 10, line 1658). -/
theorem integral_sq_quadFormVec_le {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i : Fin m, M i i = 0) :
    (∫ u : Fin m → ℝ, (quadFormVec M u) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
      2 * (∫ x : ℝ, x ^ 2 ∂ν) ^ 2 * frobeniusNormSq M := by
  let s2 := ∫ x : ℝ, x ^ 2 ∂ν
  have hs2_nn : 0 ≤ s2 ^ 2 := sq_nonneg s2
  have hint_term : ∀ p q : Fin m × Fin m,
      Integrable (fun u : Fin m → ℝ ↦
        (M p.1 p.2 * M q.1 q.2) * ((u p.1 * u p.2) * (u q.1 * u q.2)))
        (Measure.pi fun _ : Fin m ↦ ν) := fun p q ↦ by
    by_cases hp : p.1 = p.2
    · simp [hp, hM p.2]
    · by_cases hq : q.1 = q.2
      · simp [hq, hM q.2]
      · exact (integrable_pi_four_eval_of_ne hsq hp hq).const_mul _
  have hinner : ∀ p : Fin m × Fin m,
      (∑ q : Fin m × Fin m,
        ∫ u : Fin m → ℝ, (M p.1 p.2 * M q.1 q.2) * ((u p.1 * u p.2) * (u q.1 * u q.2))
          ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
        s2 ^ 2 * ((3 / 2 : ℝ) * (M p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (M p.2 p.1) ^ 2) := fun p ↦ by
    by_cases hp : p.1 = p.2
    · have h0 : M p.1 p.2 = 0 := by rw [hp, hM p.2]
      simp only [h0, zero_mul, integral_zero, Finset.sum_const_zero]
      exact mul_nonneg hs2_nn (by positivity)
    · have hq_eval : ∀ q : Fin m × Fin m,
          (∫ u : Fin m → ℝ, (M p.1 p.2 * M q.1 q.2) * ((u p.1 * u p.2) * (u q.1 * u q.2))
            ∂(Measure.pi fun _ : Fin m ↦ ν)) =
            (if q = p then M p.1 p.2 * M p.1 p.2 * s2 ^ 2 else 0) +
              (if q = (p.2, p.1) then M p.1 p.2 * M p.2 p.1 * s2 ^ 2 else 0) := fun q ↦ by
        by_cases hq : q.1 = q.2
        · have hq0 : M q.1 q.2 = 0 := by rw [hq, hM q.2]
          have hqp : q ≠ p := fun h ↦ hp (by rw [← h, hq])
          have hqp' : q ≠ (p.2, p.1) := fun h ↦ hp (by
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            dsimp at h1 h2; rw [← h1, ← h2, hq])
          simp [hq0, hqp, hqp']
        · rw [integral_const_mul, integral_pi_four_eval_of_ne hmean hsq hp hq]
          have hne_swap : p ≠ (p.2, p.1) := fun h ↦ hp (congrArg Prod.fst h)
          by_cases hqp : q = p
          · subst hqp; simp [hne_swap, s2]
          · by_cases hqp' : q = (p.2, p.1)
            · subst hqp'; simp [hqp, s2]
            · have hnot : ¬ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) := by
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact hqp (Prod.ext h1 h2)
                · exact hqp' (Prod.ext h1 h2)
              simp [hqp, hqp', hnot]
      simp_rw [hq_eval]; rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h_amgm : M p.1 p.2 * M p.1 p.2 + M p.1 p.2 * M p.2 p.1 ≤
          (3 / 2 : ℝ) * (M p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (M p.2 p.1) ^ 2 := by
        nlinarith [sq_nonneg (M p.1 p.2 - M p.2 p.1)]
      nlinarith [mul_le_mul_of_nonneg_right h_amgm hs2_nn]
  simp_rw [sq_quadFormVec_eq_sum]
  rw [integral_finsetSum Finset.univ
    (fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦ hint_term p q)]
  calc (∑ p : Fin m × Fin m, ∫ u : Fin m → ℝ, ∑ q : Fin m × Fin m,
          (M p.1 p.2 * M q.1 q.2) * ((u p.1 * u p.2) * (u q.1 * u q.2))
          ∂(Measure.pi fun _ : Fin m ↦ ν))
      = ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
          ∫ u : Fin m → ℝ, (M p.1 p.2 * M q.1 q.2) * ((u p.1 * u p.2) * (u q.1 * u q.2))
            ∂(Measure.pi fun _ : Fin m ↦ ν) :=
        Finset.sum_congr rfl fun p _ ↦ integral_finsetSum Finset.univ (fun q _ ↦ hint_term p q)
    _ ≤ ∑ p : Fin m × Fin m,
          s2 ^ 2 * ((3 / 2 : ℝ) * (M p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (M p.2 p.1) ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hinner p
    _ = 2 * s2 ^ 2 * frobeniusNormSq M := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : (∑ p : Fin m × Fin m, (M p.1 p.2) ^ 2) = frobeniusNormSq M := by
          rw [frobeniusNormSq_def, Fintype.sum_prod_type]
        have h2 : (∑ p : Fin m × Fin m, (M p.2 p.1) ^ 2) = frobeniusNormSq M := by
          rw [Fintype.sum_prod_type, ← frobeniusNormSq_transpose, frobeniusNormSq_def]; rfl
        rw [h1, h2]; ring

/-- **Lemma 10 (source Lemma 6), Part 1**. -/
theorem measureReal_abs_quadFormVec_div_ge_le {m n : ℕ} (hn : 0 < n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {σ_sq : ℝ} (hσ : (∫ x : ℝ, x ^ 2 ∂ν) ≤ σ_sq)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i : Fin m, M i i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ | δ ≤ |quadFormVec M u / (n : ℝ) ^ 2|} ≤
      (2 * σ_sq ^ 2 * frobeniusNormSq M) / ((n : ℝ) ^ 4 * δ ^ 2) := by
  have _ := hn
  have hZ_meas : Measurable (fun u : Fin m → ℝ ↦ quadFormVec M u / (n : ℝ) ^ 2) :=
    (measurable_quadFormVec M).div_const _
  have hZ_int : Integrable (fun u : Fin m → ℝ ↦ (quadFormVec M u / (n : ℝ) ^ 2) ^ 2)
      (Measure.pi fun _ : Fin m ↦ ν) := by
    simp_rw [div_pow]; exact (integrable_sq_quadFormVec_of_diag_zero hsq hM).div_const _
  have hcheb := measureReal_abs_ge_le_integral_sq_div hZ_meas hZ_int hδ
  have hint_le : (∫ u : Fin m → ℝ, (quadFormVec M u / (n : ℝ) ^ 2) ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
      (2 * σ_sq ^ 2 * frobeniusNormSq M) / (n : ℝ) ^ 4 := by
    simp_rw [div_pow]; rw [integral_div]
    have h1 := integral_sq_quadFormVec_le hmean hsq hM
    have hs2_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg x
    have h2 : 2 * (∫ x : ℝ, x ^ 2 ∂ν) ^ 2 * frobeniusNormSq M ≤
        2 * σ_sq ^ 2 * frobeniusNormSq M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs2_nn hσ 2) (by norm_num))
        (frobeniusNormSq_nonneg M)
    have hpow : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
    rw [hpow]; exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
  calc (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ | δ ≤ |quadFormVec M u / (n : ℝ) ^ 2|}
      ≤ ((2 * σ_sq ^ 2 * frobeniusNormSq M) / (n : ℝ) ^ 4) / δ ^ 2 :=
        hcheb.trans (div_le_div_of_nonneg_right hint_le (by positivity))
    _ = (2 * σ_sq ^ 2 * frobeniusNormSq M) / ((n : ℝ) ^ 4 * δ ^ 2) := div_div _ _ _

theorem measureReal_quadFormVec_gt_le {m n : ℕ} (hn : 0 < n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    (hσ : (∫ x : ℝ, x ^ 2 ∂ν) ≤ 2)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i : Fin m, M i i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ | δ < quadFormVec M u / (n : ℝ) ^ 2} ≤
      (8 * frobeniusNormSq M) / ((n : ℝ) ^ 4 * δ ^ 2) := by
  have hsub : {u : Fin m → ℝ | δ < quadFormVec M u / (n : ℝ) ^ 2} ⊆
      {u : Fin m → ℝ | δ ≤ |quadFormVec M u / (n : ℝ) ^ 2|} :=
    fun u (hu : δ < _) ↦ hu.le.trans (le_abs_self _)
  refine (measureReal_mono hsub).trans ?_
  have h := measureReal_abs_quadFormVec_div_ge_le (n := n) hn hmean hsq hσ hM hδ
  have h8 : 2 * (2 : ℝ) ^ 2 * frobeniusNormSq M = 8 * frobeniusNormSq M := by ring
  rwa [h8] at h

theorem sq_bilinFormVec_eq_sum {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) :
    (bilinFormVec N u v) ^ 2 =
      ∑ a : Fin m × Fin k, ∑ b : Fin m × Fin k,
        (N a.1 a.2 * N b.1 b.2) * ((u a.1 * u b.1) * (v a.2 * v b.2)) := by
  have h1 : bilinFormVec N u v = ∑ a : Fin m × Fin k, N a.1 a.2 * (u a.1 * v a.2) := by
    rw [bilinFormVec_def, Fintype.sum_prod_type]
  rw [h1, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

theorem integrable_sq_bilinFormVec {m k : ℕ} {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hsq₁ : Integrable (fun x : ℝ ↦ x ^ 2) ν₁) (hsq₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν₂)
    (N : Matrix (Fin m) (Fin k) ℝ) :
    Integrable (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ (bilinFormVec N p.1 p.2) ^ 2)
      ((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂)) := by
  simp_rw [sq_bilinFormVec_eq_sum]
  exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    ((integrable_pi_eval_mul_eval hsq₁ a.1 b.1).mul_prod
      (integrable_pi_eval_mul_eval hsq₂ a.2 b.2)).const_mul _

theorem integral_sq_bilinFormVec_eq {m k : ℕ} {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmean₁ : ∫ x : ℝ, x ∂ν₁ = 0) (hsq₁ : Integrable (fun x : ℝ ↦ x ^ 2) ν₁)
    (hmean₂ : ∫ x : ℝ, x ∂ν₂ = 0) (hsq₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν₂)
    (N : Matrix (Fin m) (Fin k) ℝ) :
    (∫ p : (Fin m → ℝ) × (Fin k → ℝ), (bilinFormVec N p.1 p.2) ^ 2
      ∂((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂))) =
      (∫ x : ℝ, x ^ 2 ∂ν₁) * (∫ x : ℝ, x ^ 2 ∂ν₂) * frobeniusNormSq N := by
  have hint_term : ∀ a b : Fin m × Fin k,
      Integrable (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦
        (N a.1 a.2 * N b.1 b.2) * ((p.1 a.1 * p.1 b.1) * (p.2 a.2 * p.2 b.2)))
        ((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂)) :=
    fun a b ↦ ((integrable_pi_eval_mul_eval hsq₁ a.1 b.1).mul_prod
      (integrable_pi_eval_mul_eval hsq₂ a.2 b.2)).const_mul _
  simp_rw [sq_bilinFormVec_eq_sum]
  rw [integral_finsetSum Finset.univ
    (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hint_term a b)]
  have hinner : ∀ a : Fin m × Fin k,
      (∫ p : (Fin m → ℝ) × (Fin k → ℝ), ∑ b : Fin m × Fin k,
        (N a.1 a.2 * N b.1 b.2) * ((p.1 a.1 * p.1 b.1) * (p.2 a.2 * p.2 b.2))
        ∂((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂))) =
        (∫ x : ℝ, x ^ 2 ∂ν₁) * (∫ x : ℝ, x ^ 2 ∂ν₂) * (N a.1 a.2) ^ 2 := fun a ↦ by
    rw [integral_finsetSum Finset.univ (fun b _ ↦ hint_term a b)]
    have hb_eval : ∀ b : Fin m × Fin k,
        (∫ p : (Fin m → ℝ) × (Fin k → ℝ),
          (N a.1 a.2 * N b.1 b.2) * ((p.1 a.1 * p.1 b.1) * (p.2 a.2 * p.2 b.2))
          ∂((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂))) =
          if b = a then
            (∫ x : ℝ, x ^ 2 ∂ν₁) * (∫ x : ℝ, x ^ 2 ∂ν₂) * (N a.1 a.2) ^ 2
          else 0 := fun b ↦ by
      rw [integral_const_mul,
        integral_prod_mul (fun u : Fin m → ℝ ↦ u a.1 * u b.1)
          (fun v : Fin k → ℝ ↦ v a.2 * v b.2),
        integral_pi_eval_mul_eval hmean₁ hsq₁ a.1 b.1,
        integral_pi_eval_mul_eval hmean₂ hsq₂ a.2 b.2]
      by_cases hba : b = a
      · subst hba; simp [sq]; ring
      · by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h2 ↦ hba (Prod.ext h1.symm h2.symm)
          simp [hba, h1, h2]
        · simp [hba, h1]
    simp_rw [hb_eval]; simp
  simp_rw [hinner, ← Finset.mul_sum]; rw [frobeniusNormSq_def, Fintype.sum_prod_type]

theorem integral_sq_bilinFormVec_le {m k : ℕ} {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmean₁ : ∫ x : ℝ, x ∂ν₁ = 0) (hsq₁ : Integrable (fun x : ℝ ↦ x ^ 2) ν₁)
    (hmean₂ : ∫ x : ℝ, x ∂ν₂ = 0) (hsq₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν₂)
    {σ₁_sq σ₂_sq : ℝ} (hσ₁ : (∫ x : ℝ, x ^ 2 ∂ν₁) ≤ σ₁_sq)
    (hσ₂ : (∫ x : ℝ, x ^ 2 ∂ν₂) ≤ σ₂_sq) (N : Matrix (Fin m) (Fin k) ℝ) :
    (∫ p : (Fin m → ℝ) × (Fin k → ℝ), (bilinFormVec N p.1 p.2) ^ 2
      ∂((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂))) ≤
      σ₁_sq * σ₂_sq * frobeniusNormSq N := by
  rw [integral_sq_bilinFormVec_eq hmean₁ hsq₁ hmean₂ hsq₂ N]
  have hs1_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂ν₁ := integral_nonneg fun x ↦ sq_nonneg x
  have hs2_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂ν₂ := integral_nonneg fun x ↦ sq_nonneg x
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hσ₁ hσ₂ hs2_nn (hs1_nn.trans hσ₁)) (frobeniusNormSq_nonneg N)

/-- **Lemma 10 (source Lemma 6), Part 2**. -/
theorem measureReal_abs_bilinFormVec_div_ge_le {m k n : ℕ} (hn : 0 < n) {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmean₁ : ∫ x : ℝ, x ∂ν₁ = 0) (hsq₁ : Integrable (fun x : ℝ ↦ x ^ 2) ν₁)
    (hmean₂ : ∫ x : ℝ, x ∂ν₂ = 0) (hsq₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν₂)
    {σ₁_sq σ₂_sq : ℝ} (hσ₁ : (∫ x : ℝ, x ^ 2 ∂ν₁) ≤ σ₁_sq)
    (hσ₂ : (∫ x : ℝ, x ^ 2 ∂ν₂) ≤ σ₂_sq)
    (N : Matrix (Fin m) (Fin k) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂)).real
        {p : (Fin m → ℝ) × (Fin k → ℝ) | δ ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|} ≤
      (σ₁_sq * σ₂_sq * frobeniusNormSq N) / ((n : ℝ) ^ 4 * δ ^ 2) := by
  have _ := hn
  have hZ_meas : Measurable (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦
      bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2) :=
    (measurable_bilinFormVec_uncurry N).div_const _
  have hZ_int : Integrable (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦
      (bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2) ^ 2)
      ((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂)) := by
    simp_rw [div_pow]; exact (integrable_sq_bilinFormVec hsq₁ hsq₂ N).div_const _
  have hcheb := measureReal_abs_ge_le_integral_sq_div hZ_meas hZ_int hδ
  have hint_le : (∫ p : (Fin m → ℝ) × (Fin k → ℝ), (bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2) ^ 2
      ∂((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂))) ≤
      (σ₁_sq * σ₂_sq * frobeniusNormSq N) / (n : ℝ) ^ 4 := by
    simp_rw [div_pow]; rw [integral_div]
    have h1 := integral_sq_bilinFormVec_le hmean₁ hsq₁ hmean₂ hsq₂ hσ₁ hσ₂ N
    have hpow : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
    rw [hpow]; exact div_le_div_of_nonneg_right h1 (by positivity)
  calc ((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂)).real
        {p : (Fin m → ℝ) × (Fin k → ℝ) | δ ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|}
      ≤ ((σ₁_sq * σ₂_sq * frobeniusNormSq N) / (n : ℝ) ^ 4) / δ ^ 2 :=
        hcheb.trans (div_le_div_of_nonneg_right hint_le (by positivity))
    _ = (σ₁_sq * σ₂_sq * frobeniusNormSq N) / ((n : ℝ) ^ 4 * δ ^ 2) := div_div _ _ _

theorem measureReal_bilinFormVec_gt_le {m k n : ℕ} (hn : 0 < n) {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmean₁ : ∫ x : ℝ, x ∂ν₁ = 0) (hsq₁ : Integrable (fun x : ℝ ↦ x ^ 2) ν₁)
    (hmean₂ : ∫ x : ℝ, x ∂ν₂ = 0) (hsq₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν₂)
    (hσ₁ : (∫ x : ℝ, x ^ 2 ∂ν₁) ≤ 2) (hσ₂ : (∫ x : ℝ, x ^ 2 ∂ν₂) ≤ 2)
    (N : Matrix (Fin m) (Fin k) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ((Measure.pi fun _ : Fin m ↦ ν₁).prod (Measure.pi fun _ : Fin k ↦ ν₂)).real
        {p : (Fin m → ℝ) × (Fin k → ℝ) | δ < bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2} ≤
      (4 * frobeniusNormSq N) / ((n : ℝ) ^ 4 * δ ^ 2) := by
  have hsub : {p : (Fin m → ℝ) × (Fin k → ℝ) | δ < bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2} ⊆
      {p : (Fin m → ℝ) × (Fin k → ℝ) | δ ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|} :=
    fun p (hp : δ < _) ↦ hp.le.trans (le_abs_self _)
  refine (measureReal_mono hsub).trans ?_
  have h := measureReal_abs_bilinFormVec_div_ge_le (n := n) hn hmean₁ hsq₁ hmean₂ hsq₂ hσ₁ hσ₂ N hδ
  have h4 : (2 : ℝ) * 2 * frobeniusNormSq N = 4 * frobeniusNormSq N := by ring
  rwa [h4] at h

/-! ### 2. Conditioning Inequality on Product Probability Spaces -/

/-- Conditioning inequality on a product probability space: if every $\omega_1$-section of $A$
for $\omega_1 \in E$ has $\mu_2$-probability at most $b$, then
$(\mu_1 \times \mu_2)(A) \le b + \mu_1(E^\complement)$ (Appendix G.1, line 1346;
Appendix I.2, line 1622). -/
theorem measureReal_prod_le_of_section_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A)
    {E : Set Ω₁} (hE : MeasurableSet E) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ ω₁ ∈ E, μ₂.real (Prod.mk ω₁ ⁻¹' A) ≤ b) :
    (μ₁.prod μ₂).real A ≤ b + μ₁.real Eᶜ := by
  let A₁ : Set (Ω₁ × Ω₂) := A ∩ Prod.fst ⁻¹' E
  let A₂ : Set (Ω₁ × Ω₂) := Eᶜ ×ˢ Set.univ
  have hA₁ : MeasurableSet A₁ := hA.inter (hE.preimage measurable_fst)
  have hsub : A ⊆ A₁ ∪ A₂ := fun p hp ↦ by
    by_cases hp1 : p.1 ∈ E
    · exact Or.inl ⟨hp, hp1⟩
    · exact Or.inr ⟨hp1, trivial⟩
  have hA₂_eq : (μ₁.prod μ₂).real A₂ = μ₁.real Eᶜ := by
    dsimp [A₂]; rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hA₁_le : (μ₁.prod μ₂).real A₁ ≤ b := by
    have h_enn : (μ₁.prod μ₂) A₁ ≤ ENNReal.ofReal b := by
      rw [Measure.prod_apply hA₁]
      calc (∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' A₁) ∂μ₁)
          ≤ ∫⁻ _, ENNReal.ofReal b ∂μ₁ := by
            refine lintegral_mono fun ω₁ ↦ ?_
            by_cases hω₁ : ω₁ ∈ E
            · have hpre : Prod.mk ω₁ ⁻¹' A₁ = Prod.mk ω₁ ⁻¹' A := by ext ω₂; simp [A₁, hω₁]
              rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _), ← measureReal_def]
              exact ENNReal.ofReal_le_ofReal (hsec ω₁ hω₁)
            · have hpre : Prod.mk ω₁ ⁻¹' A₁ = ∅ := by ext ω₂; simp [A₁, hω₁]
              simp [hpre]
        _ = ENNReal.ofReal b := by simp
    rw [measureReal_def, ← ENNReal.toReal_ofReal hb]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  calc (μ₁.prod μ₂).real A
      ≤ (μ₁.prod μ₂).real A₁ + (μ₁.prod μ₂).real A₂ :=
        (measureReal_mono hsub).trans (measureReal_union_le A₁ A₂)
    _ ≤ b + μ₁.real Eᶜ := by linarith

end Papers.arxiv_2601_08610
