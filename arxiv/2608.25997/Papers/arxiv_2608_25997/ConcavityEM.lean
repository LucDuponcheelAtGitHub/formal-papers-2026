module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2608_25997.Model
public import Papers.arxiv_2608_25997.SupportReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# Strict Concavity, Uniqueness, Continuity, and EM Algorithm for the Laplace NPMLE

Formalizes Section 3.2 (Corollary 3.5, Algorithm 1) and Appendix A
(Lemma A.1, proof of Corollary 3.5) of Yifei Xiong,
Nianqiao Phyllis Ju, and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace
Noise" (`arXiv:2608.25997`, `CC BY 4.0`), together with continuity/measurability of the canonical
NPMLE estimator and global convergence of the EM algorithm:

1. **Laplace likelihood matrix (Appendix A, Lemma A.1)**: `projFinset`, `projNu`,
   `distinctProjVal`, `distinctProj`, `laplaceLikMatrix`, `linearIndependent_laplaceLikMatrix_cols`.
2. **Strict concavity and uniqueness (Corollary 3.5)**: `simplexSet`,
   `reducedLogLik`, `strictConcaveOn_reducedLogLik`, `second_deriv_reducedLogLik_line`,
   `existsUnique_reducedLogLik_isMaxOn`, and `existsUnique_isNPMLE`.
3. **Canonical `npmle` estimator**: `npmle`, `continuous_npmle`, `measurable_dist_npmle`,
   `continuous_l1_mixtureDensity_npmle`, and `continuous_hellingerSq_npmle`.
4. **EM algorithm (Algorithm 1)**: `emResponsibility`, `emStep`, `emIter`, `laplaceEMStep`,
   `laplaceEMIter`, `emHaltIndex`, `laplaceEMOutput`, monotone likelihood ascent, finite
   termination, interior fixed-point optimality, and global convergence to `npmle`.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  Appendix A, Lemma A.1 (L856–937), Corollary 3.5 (L294–300,
  proof L940–965), and Algorithm 1 (L302–340).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Distinct projected observations and full column rank of the likelihood matrix -/

section LaplaceFullRank

/-- Finite set of distinct projected observations `{Π_{[-a, a]}(X_i) : i < n}`. -/
def projFinset {n : ℕ} (a : ℝ) (X : Fin n → ℝ) : Finset ℝ :=
  Finset.univ.image (fun i : Fin n ↦ projIcc (-a) a (X i))

/-- Definitional unfolding of `projFinset`. -/
theorem projFinset_def {n : ℕ} (a : ℝ) (X : Fin n → ℝ) :
    projFinset a X = Finset.univ.image (fun i : Fin n ↦ projIcc (-a) a (X i)) := by rfl

/-- Membership characterization for `projFinset`. -/
@[simp] theorem mem_projFinset {n : ℕ} {a : ℝ} {X : Fin n → ℝ} {u : ℝ} :
    u ∈ projFinset a X ↔ ∃ i : Fin n, projIcc (-a) a (X i) = u := by simp [projFinset_def]

/-- Number `ν` of distinct projected observations among `Π_{[-a, a]}(X_i)`. -/
def projNu {n : ℕ} (a : ℝ) (X : Fin n → ℝ) : ℕ := (projFinset a X).card

/-- Definitional unfolding of `projNu`. -/
theorem projNu_def {n : ℕ} (a : ℝ) (X : Fin n → ℝ) : projNu a X = (projFinset a X).card := by rfl

/-- When `0 < n`, there is at least one distinct projected observation. -/
theorem projNu_pos {n : ℕ} (hn : 0 < n) (a : ℝ) (X : Fin n → ℝ) : 0 < projNu a X :=
  Finset.card_pos.mpr ⟨projIcc (-a) a (X ⟨0, hn⟩), mem_projFinset.mpr ⟨⟨0, hn⟩, rfl⟩⟩

/-- When `0 < n`, `1 ≤ projNu a X`. -/
theorem one_le_projNu {n : ℕ} (hn : 0 < n) (a : ℝ) (X : Fin n → ℝ) : 1 ≤ projNu a X :=
  projNu_pos hn a X

/-- Increasing enumeration `u_0 < ... < u_{ν-1}` of distinct projected observations in `ℝ`. -/
def distinctProjVal {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (j : Fin (projNu a X)) : ℝ :=
  (projFinset a X).orderEmbOfFin (projNu_def a X).symm j

/-- Definitional unfolding of `distinctProjVal`. -/
theorem distinctProjVal_def {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (j : Fin (projNu a X)) :
    distinctProjVal a X j = (projFinset a X).orderEmbOfFin (projNu_def a X).symm j := by rfl

/-- `distinctProjVal a X` is strictly increasing. -/
theorem strictMono_distinctProjVal {n : ℕ} (a : ℝ) (X : Fin n → ℝ) :
    StrictMono (distinctProjVal a X) :=
  fun _ _ h ↦ ((projFinset a X).orderEmbOfFin (projNu_def a X).symm).strictMono h

/-- Every `distinctProjVal a X j` belongs to `projFinset a X`. -/
theorem distinctProjVal_mem_projFinset {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (j : Fin (projNu a X)) :
    distinctProjVal a X j ∈ projFinset a X :=
  (projFinset a X).orderEmbOfFin_mem (projNu_def a X).symm j

/-- Every `distinctProjVal a X j` lies in the range of `i ↦ projIcc (-a) a (X i)`. -/
theorem distinctProjVal_mem_range {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (j : Fin (projNu a X)) :
    distinctProjVal a X j ∈ Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) :=
  mem_projFinset.mp (distinctProjVal_mem_projFinset a X j)

/-- The range of `i ↦ projIcc (-a) a (X i)` equals the range of `distinctProjVal a X`. -/
theorem range_projIcc_eq_range_distinctProjVal {n : ℕ} (a : ℝ) (X : Fin n → ℝ) :
    Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) = Set.range (distinctProjVal a X) := by
  rw [show distinctProjVal a X = (projFinset a X).orderEmbOfFin (projNu_def a X).symm from rfl,
    Finset.range_orderEmbOfFin, projFinset_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- When `0 ≤ a`, every `distinctProjVal a X j` belongs to `Set.Icc (-a) a`. -/
theorem distinctProjVal_mem_Icc {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ)
    (j : Fin (projNu a X)) : distinctProjVal a X j ∈ Set.Icc (-a) a := by
  obtain ⟨i, hi⟩ := distinctProjVal_mem_range a X j
  dsimp only at hi; rw [← hi]; exact projIcc_mem_Icc (by linarith) (X i)

/-- Increasing enumeration `u_0 < ... < u_{ν-1}` of distinct projected points in `[-a, a]`. -/
def distinctProj {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ) (j : Fin (projNu a X)) :
    Set.Icc (-a) a := ⟨distinctProjVal a X j, distinctProjVal_mem_Icc ha X j⟩

/-- Real coercion of `distinctProj`. -/
@[simp] theorem coe_distinctProj {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ)
    (j : Fin (projNu a X)) : (distinctProj ha X j : ℝ) = distinctProjVal a X j := by rfl

/-- `fun j ↦ (distinctProj ha X j : ℝ)` is strictly increasing. -/
theorem strictMono_distinctProj {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ) :
    StrictMono (fun j ↦ (distinctProj ha X j : ℝ)) := strictMono_distinctProjVal a X

/-- Every `(distinctProj ha X j : ℝ)` lies in the range of `i ↦ projIcc (-a) a (X i)`. -/
theorem distinctProj_mem_range {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ) (j : Fin (projNu a X)) :
    (distinctProj ha X j : ℝ) ∈ Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) :=
  distinctProjVal_mem_range a X j

/-- Range of `i ↦ projIcc (-a) a (X i)` equals range of `j ↦ (distinctProj ha X j : ℝ)`. -/
theorem range_projIcc_eq_range_distinctProj {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ) :
    Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) =
      Set.range (fun j ↦ (distinctProj ha X j : ℝ)) := range_projIcc_eq_range_distinctProjVal a X

/-- The `n × ν` Laplace likelihood matrix `s_{ij} = f_b(X_i - u_j)`. -/
def laplaceLikMatrix {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) : Matrix (Fin n) (Fin (projNu a X)) ℝ :=
  fun i j ↦ laplaceKernel b (X i - distinctProjVal a X j)

/-- Definitional unfolding of `laplaceLikMatrix`. -/
theorem laplaceLikMatrix_def {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) :
    laplaceLikMatrix a b X = fun i j ↦ laplaceKernel b (X i - distinctProjVal a X j) := by rfl

/-- Entry evaluation for `laplaceLikMatrix`. -/
@[simp] theorem laplaceLikMatrix_apply {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (i : Fin n)
    (j : Fin (projNu a X)) :
    laplaceLikMatrix a b X i j = laplaceKernel b (X i - distinctProjVal a X j) := by rfl

/-- Every entry of `laplaceLikMatrix` is strictly positive when `b > 0`. -/
theorem laplaceLikMatrix_pos {n : ℕ} {a b : ℝ} (hb : 0 < b) (X : Fin n → ℝ) (i : Fin n)
    (j : Fin (projNu a X)) : 0 < laplaceLikMatrix a b X i j := laplaceKernel_pos hb _

private lemma exp_div_mul_exp_div (b x y : ℝ) :
    Real.exp (x / b) * Real.exp (y / b) = Real.exp ((x + y) / b) := by rw [← Real.exp_add, add_div]

private lemma neg_le_distinctProjVal {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (j : Fin (projNu a X)) :
    -a ≤ distinctProjVal a X j := by
  obtain ⟨i, hi⟩ := distinctProjVal_mem_range a X j
  dsimp only at hi; rw [← hi, projIcc_def]; exact le_max_left _ _

private lemma distinctProjVal_le_of_pos {n : ℕ} (a : ℝ) (X : Fin n → ℝ) {j : Fin (projNu a X)}
    (hj : 0 < j.val) : distinctProjVal a X j ≤ a := by
  have hlt : -a < distinctProjVal a X j := (neg_le_distinctProjVal a X
    ⟨0, lt_trans hj j.isLt⟩).trans_lt (strictMono_distinctProjVal a X (Fin.mk_lt_mk.mpr hj))
  obtain ⟨i, hi⟩ := distinctProjVal_mem_range a X j; dsimp only at hi
  rw [← hi, projIcc_def] at hlt ⊢
  rcases max_choice (-a) (min (X i) a) with h | h <;> linarith [min_le_right (X i) a]

private lemma exists_eq_distinctProjVal_of_lt {n : ℕ} (a : ℝ) (X : Fin n → ℝ)
    {j : Fin (projNu a X)} (hj0 : 0 < j.val) (hja : distinctProjVal a X j < a) :
    ∃ i : Fin n, X i = distinctProjVal a X j := by
  have hlt : -a < distinctProjVal a X j := (neg_le_distinctProjVal a X
    ⟨0, lt_trans hj0 j.isLt⟩).trans_lt (strictMono_distinctProjVal a X (Fin.mk_lt_mk.mpr hj0))
  obtain ⟨i, hi⟩ := distinctProjVal_mem_range a X j; dsimp only at hi; rw [projIcc_def] at hi
  have hmin : min (X i) a = distinctProjVal a X j := by
    rcases max_choice (-a) (min (X i) a) with h | h <;> linarith
  have hXi_lt : X i < a := by by_contra! hge; rw [min_eq_right hge] at hmin; linarith
  exact ⟨i, by rw [← hmin, min_eq_left hXi_lt.le]⟩

private lemma exists_min_X_le_first {n : ℕ} (hn : 0 < n) (a : ℝ) (X : Fin n → ℝ)
    (hnu : 2 ≤ projNu a X) :
    ∃ iMin : Fin n, X iMin ≤ distinctProjVal a X ⟨0, lt_of_lt_of_le Nat.zero_lt_two hnu⟩ := by
  have hj0_lt_a : distinctProjVal a X ⟨0, lt_of_lt_of_le Nat.zero_lt_two hnu⟩ < a :=
    (strictMono_distinctProjVal a X (Fin.mk_lt_mk.mpr Nat.zero_lt_one)).trans_le
      (distinctProjVal_le_of_pos a X (j := ⟨1, hnu⟩) Nat.zero_lt_one)
  obtain ⟨i0, hi0⟩ := distinctProjVal_mem_range a X ⟨0, lt_of_lt_of_le Nat.zero_lt_two hnu⟩
  obtain ⟨iMin, _, hmin_all⟩ :=
    Finset.exists_min_image Finset.univ X ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨iMin, (hmin_all i0 (Finset.mem_univ i0)).trans ?_⟩
  dsimp only at hi0; rw [← hi0, projIcc_def] at hj0_lt_a ⊢
  rcases le_or_gt a (X i0) with hge | hlt
  · exact absurd (le_trans (le_max_right _ _) (by rw [min_eq_right hge])) (not_le_of_gt hj0_lt_a)
  · rw [min_eq_left hlt.le]; exact le_max_right _ _

private lemma sum_filter_ge_split {ν : ℕ} (k : ℕ) (hk : k < ν) (g : Fin ν → ℝ)
    (hg : ∀ j : Fin ν, j.val < k → g j = 0) : ∑ j : Fin ν, g j = g ⟨k, hk⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin ν ↦ k + 1 ≤ j.val), g j := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin ν ↦ k ≤ j.val) Finset.univ)
    fun j _ hj ↦ hg j (by simpa [not_le] using hj),
    show Finset.univ.filter (fun j : Fin ν ↦ k ≤ j.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin ν ↦ k + 1 ≤ j.val)) from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega,
    Finset.sum_insert (by simp)]

private lemma elim_coeff_of_hit {n : ℕ} {a b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    (c : Fin (projNu a X) → ℝ)
    (hc_exp : ∀ i : Fin n, ∑ j, c j * Real.exp (-|X i - distinctProjVal a X j| / b) = 0)
    (hleft : ∑ j, c j * Real.exp (-distinctProjVal a X j / b) = 0)
    {k : ℕ} (hk : k + 1 < projNu a X) (hind : ∀ j : Fin (projNu a X), j.val < k → c j = 0)
    (t : Fin n) (ht : X t = distinctProjVal a X ⟨k + 1, hk⟩) :
    c ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 := by
  let ν := projNu a X; let u := distinctProjVal a X; have hu := strictMono_distinctProjVal a X
  let k0 : Fin ν := ⟨k, Nat.lt_of_succ_lt hk⟩; let k1 : Fin ν := ⟨k + 1, hk⟩
  have hsum_hi : ∑ j ∈ Finset.univ.filter (fun j : Fin ν ↦ k + 1 ≤ j.val),
      c j * Real.exp (-u j / b) = -(c k0 * Real.exp (-u k0 / b)) := by
    linarith [hleft, sum_filter_ge_split k k0.isLt (fun j ↦ c j * Real.exp (-u j / b))
      fun j hj ↦ by rw [hind j hj, zero_mul]]
  have hxt := hc_exp t; rw [ht] at hxt
  rw [sum_filter_ge_split k k0.isLt (fun j ↦ c j * Real.exp (-|u k1 - u j| / b))
    fun j hj ↦ by rw [hind j hj, zero_mul]] at hxt
  have hk0_lt : u k0 < u k1 := hu (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hterm0 : c k0 * Real.exp (-|u k1 - u k0| / b) = c k0 * Real.exp ((u k0 - u k1) / b) := by
    rw [abs_of_pos (sub_pos.mpr hk0_lt)]; congr 2; ring
  have hsum_hi2 : ∑ j ∈ Finset.univ.filter (fun j : Fin ν ↦ k + 1 ≤ j.val),
      c j * Real.exp (-|u k1 - u j| / b) = Real.exp (u k1 / b) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin ν ↦ k + 1 ≤ j.val), c j * Real.exp (-u j / b) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.monotone (Fin.mk_le_mk.mpr hj))),
      mul_left_comm, exp_div_mul_exp_div]; congr 2; ring
  rw [hterm0, hsum_hi2, hsum_hi] at hxt
  have h1 : Real.exp (u k1 / b) * Real.exp (-u k0 / b) = Real.exp ((u k1 - u k0) / b) := by
    rw [exp_div_mul_exp_div, sub_eq_add_neg]
  have h2 : Real.exp ((u k0 - u k1) / b) = Real.exp (-((u k1 - u k0) / b)) := by congr 1; ring
  have hcomb : c k0 * (-2 * Real.sinh ((u k1 - u k0) / b)) = 0 := by
    rw [Real.sinh_eq]
    calc c k0 * (-2 * ((Real.exp ((u k1 - u k0) / b) - Real.exp (-((u k1 - u k0) / b))) / 2))
        = c k0 * Real.exp ((u k0 - u k1) / b) -
            Real.exp (u k1 / b) * (c k0 * Real.exp (-u k0 / b)) := by rw [← h2, ← h1]; ring
      _ = 0 := by linear_combination hxt
  exact (mul_eq_zero.mp hcomb).resolve_right (mul_ne_zero (by norm_num)
    (Real.sinh_pos_iff.mpr (div_pos (sub_pos.mpr hk0_lt) hb)).ne')

/-- Full column rank of the `n × ν` Laplace likelihood matrix (Appendix A, Lemma A.1). -/
theorem linearIndependent_laplaceLikMatrix_cols {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ}
    (hb : 0 < b) (X : Fin n → ℝ) :
    LinearIndependent ℝ
      (fun j : Fin (projNu a X) ↦ fun i : Fin n ↦ laplaceLikMatrix a b X i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  let ν := projNu a X; let u := distinctProjVal a X; have hu := strictMono_distinctProjVal a X
  have hc_exp : ∀ i : Fin n, ∑ k : Fin ν, c k * Real.exp (-|X i - u k| / b) = 0 := fun i ↦ by
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      laplaceLikMatrix_apply, laplaceKernel_of_pos hb] at hi
    simp_rw [mul_left_comm (c _)] at hi; rw [← Finset.mul_sum] at hi
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (by positivity))
  have hν_pos : 0 < ν := projNu_pos hn a X
  by_cases hnu : ν < 2
  · have h0 := hc_exp ⟨0, hn⟩; rw [show j = ⟨0, hν_pos⟩ from Fin.ext (by omega)]
    rw [Finset.sum_eq_single ⟨0, hν_pos⟩ (fun k _ hk ↦ absurd (Fin.ext (by omega)) hk)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Real.exp_pos _).ne'
  · have hnu2 : 2 ≤ ν := Nat.le_of_not_lt hnu
    obtain ⟨iMin, hiMin⟩ := exists_min_X_le_first hn a X hnu2
    have hleft : ∑ k : Fin ν, c k * Real.exp (-u k / b) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (Real.exp_pos (X iMin / b)).ne'
      rw [Finset.mul_sum, ← hc_exp iMin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hiMin.trans (hu.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))), mul_left_comm,
        exp_div_mul_exp_div]; congr 2; ring
    have hprefix : ∀ m ≤ ν - 2, ∀ k : Fin ν, k.val < m → c k = 0 := fun m hm ↦ by
      induction m with
      | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero _)
      | succ m ih =>
        intro k hk; have hm_le : m ≤ ν - 2 := Nat.le_of_succ_le hm
        have hm1_lt : m + 1 < projNu a X := by change m ≤ ν - 2 at hm_le; dsimp [ν] at hnu2 ⊢; omega
        have hm1_lt_a : u ⟨m + 1, hm1_lt⟩ < a :=
          (hu (Fin.mk_lt_mk.mpr (by change m + 1 < ν - 1; omega))).trans_le
            (distinctProjVal_le_of_pos a X (j := ⟨ν - 1, Nat.sub_lt hν_pos zero_lt_one⟩)
              (Nat.sub_pos_of_lt hnu2))
        obtain ⟨tm, htm⟩ := exists_eq_distinctProjVal_of_lt a X (Nat.succ_pos m) hm1_lt_a
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
        · exact ih hm_le k hkm
        · exact elim_coeff_of_hit hb X c hc_exp hleft hm1_lt (ih hm_le) tm htm
    let kLast2 : Fin ν := ⟨ν - 2, by omega⟩; let kLast1 : Fin ν := ⟨ν - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun k : Fin ν ↦ ν - 2 + 1 ≤ k.val) = {kLast1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, kLast1]; omega
    have hlast_pair : c kLast2 * Real.exp (-u kLast2 / b) +
        c kLast1 * Real.exp (-u kLast1 / b) = 0 := by
      have hsp := sum_filter_ge_split (ν - 2) kLast2.isLt (fun k ↦ c k * Real.exp (-u k / b))
        fun k hk ↦ by rw [hprefix (ν - 2) le_rfl k hk, zero_mul]
      rw [hleft, hfilt, Finset.sum_singleton] at hsp; exact hsp.symm
    have hlast_zero : c kLast2 = 0 ∧ c kLast1 = 0 := by
      by_cases hex : ∃ t : Fin n, X t = u kLast1
      · obtain ⟨t, ht⟩ := hex
        have hc2 : c kLast2 = 0 := by
          simpa [kLast2] using elim_coeff_of_hit hb X c hc_exp hleft
            (by dsimp [ν] at hnu2 ⊢; omega) (hprefix (ν - 2) le_rfl) t
            (ht.trans (congrArg u (Fin.ext (by simp [kLast1]; omega))))
        rw [hc2, zero_mul, zero_add] at hlast_pair
        exact ⟨hc2, (mul_eq_zero.mp hlast_pair).resolve_right (Real.exp_pos _).ne'⟩
      · have hu_eq : u kLast1 = a := (distinctProjVal_le_of_pos a X (j := kLast1)
            (Nat.sub_pos_of_lt hnu2)).eq_or_lt.resolve_right fun hlt ↦
          hex (exists_eq_distinctProjVal_of_lt a X (Nat.sub_pos_of_lt hnu2) hlt)
        obtain ⟨r, hr⟩ := distinctProjVal_mem_range a X kLast1; dsimp only at hr
        have hXr_gt : a < X r := by
          have hk0_lt : -a < u kLast1 := (neg_le_distinctProjVal a X
            ⟨0, lt_of_lt_of_le Nat.zero_lt_two hnu2⟩).trans_lt
              (hu (Fin.mk_lt_mk.mpr (Nat.sub_pos_of_lt hnu2)))
          by_contra! hle; rcases lt_or_eq_of_le hle with hlt | heq
          · have hproj : projIcc (-a) a (X r) < a := by
              rw [projIcc_def]; exact max_lt (hk0_lt.trans_eq hu_eq)
                (lt_of_le_of_lt (min_le_left _ _) hlt)
            linarith [hr, hu_eq]
          · exact hex ⟨r, by rw [heq, hu_eq]⟩
        have hxr := hc_exp r
        rw [sum_filter_ge_split (ν - 2) kLast2.isLt (fun k ↦ c k * Real.exp (-|X r - u k| / b))
          fun k hk ↦ by rw [hprefix (ν - 2) le_rfl k hk, zero_mul], hfilt,
          Finset.sum_singleton] at hxr
        have hlt2_a : u kLast2 < a := (hu (Fin.mk_lt_mk.mpr (by omega))).trans_eq hu_eq
        have hright_pair :
            c kLast2 * Real.exp (u kLast2 / b) + c kLast1 * Real.exp (a / b) = 0 := by
          refine (mul_eq_zero.mp ?_).resolve_left (Real.exp_pos (-X r / b)).ne'
          rw [← hxr, mul_add]; congr 1
          · rw [abs_of_pos (sub_pos.mpr (hlt2_a.trans hXr_gt)), mul_left_comm,
              exp_div_mul_exp_div]; congr 2; ring
          · rw [hu_eq, abs_of_pos (sub_pos.mpr hXr_gt), mul_left_comm, exp_div_mul_exp_div]
            congr 2; ring
        rw [hu_eq] at hlast_pair
        have hl' : c kLast2 * Real.exp ((a - u kLast2) / b) + c kLast1 = 0 := by
          have h := congrArg (Real.exp (a / b) * ·) hlast_pair; rw [mul_zero, mul_add] at h
          rw [mul_left_comm, exp_div_mul_exp_div, mul_left_comm (Real.exp (a / b)),
            exp_div_mul_exp_div, add_neg_cancel, zero_div, Real.exp_zero, mul_one,
            ← sub_eq_add_neg] at h; exact h
        have hr' : c kLast2 * Real.exp ((u kLast2 - a) / b) + c kLast1 = 0 := by
          have h := congrArg (Real.exp (-a / b) * ·) hright_pair; rw [mul_zero, mul_add] at h
          rw [mul_left_comm, exp_div_mul_exp_div, mul_left_comm (Real.exp (-a / b)),
            exp_div_mul_exp_div, neg_add_cancel, zero_div, Real.exp_zero, mul_one,
            neg_add_eq_sub] at h; exact h
        have hsub : c kLast2 *
            (Real.exp ((a - u kLast2) / b) - Real.exp ((u kLast2 - a) / b)) = 0 := by
          linear_combination hl' - hr'
        have hc2 : c kLast2 = 0 := (mul_eq_zero.mp hsub).resolve_right
          (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hb)).ne')
        rw [hc2, zero_mul, zero_add] at hl'; exact ⟨hc2, hl'⟩
    by_cases hj_lt : j.val < ν - 2; · exact hprefix (ν - 2) le_rfl j hj_lt
    rcases (show j = kLast2 ∨ j = kLast1 by simp only [Fin.ext_iff, kLast2, kLast1]; omega)
      with rfl | rfl <;> [exact hlast_zero.1; exact hlast_zero.2]

/-- Nullspace triviality of the Laplace likelihood matrix: `S *ᵥ c = 0 ↔ c = 0`. -/
theorem laplaceLikMatrix_mulVec_eq_zero_iff {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) (c : Fin (projNu a X) → ℝ) :
    laplaceLikMatrix a b X *ᵥ c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ Fintype.linearIndependent_iff.mp
    (linearIndependent_laplaceLikMatrix_cols hn a hb X) c (funext fun i ↦ by
      simpa [Matrix.mulVec_apply_eq_sum, mul_comm, smul_eq_mul] using congrFun h i) j,
    fun h ↦ by simp [h]⟩

end LaplaceFullRank

/-! ### 2. Strict concavity of the reduced log-likelihood and NPMLE uniqueness -/

section StrictConcavityAndUniqueness

/-- Standard `ν`-simplex `{w : Fin ν → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}`. -/
def simplexSet (ν : ℕ) : Set (Fin ν → ℝ) := {w : Fin ν → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

/-- Membership characterization for `simplexSet`. -/
@[simp] theorem mem_simplexSet_iff {ν : ℕ} {w : Fin ν → ℝ} :
    w ∈ simplexSet ν ↔ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := by rfl

/-- `simplexSet ν` is convex. -/
theorem convex_simplexSet (ν : ℕ) : Convex ℝ (simplexSet ν) := by
  rintro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ ht12
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ht₁ (hw₁.1 j)) (mul_nonneg ht₂ (hw₂.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one, ht12]

/-- `simplexSet ν` is closed in `Fin ν → ℝ`. -/
theorem isClosed_simplexSet (ν : ℕ) : IsClosed (simplexSet ν) := by
  rw [show simplexSet ν = (⋂ j : Fin ν, {w : Fin ν → ℝ | 0 ≤ w j}) ∩
      {w : Fin ν → ℝ | ∑ j : Fin ν, w j = 1} by ext w; simp [mem_simplexSet_iff]]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)

/-- `simplexSet ν` is compact in `Fin ν → ℝ`. -/
theorem isCompact_simplexSet (ν : ℕ) : IsCompact (simplexSet ν) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_simplexSet ν)
    fun _ hw j _ ↦ ⟨hw.1 j, hw.2 ▸ Finset.single_le_sum (fun k _ ↦ hw.1 k) (Finset.mem_univ j)⟩

/-- When `0 < ν`, `simplexSet ν` is nonempty. -/
theorem nonempty_simplexSet {ν : ℕ} (hν : 0 < ν) : (simplexSet ν).Nonempty :=
  ⟨fun _ ↦ (ν : ℝ)⁻¹, fun _ ↦ by positivity, by simp [(Nat.cast_pos.mpr hν).ne']⟩

/-- Reduced log-likelihood `ℓ_n(w) = ∑ i, log (∑ j, w_j f_b(X_i - u_j))` on weights `w`. -/
def reducedLogLik {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w : Fin (projNu a X) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (∑ j : Fin (projNu a X), w j * laplaceLikMatrix a b X i j)

/-- Definitional unfolding of `reducedLogLik`. -/
theorem reducedLogLik_def {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w : Fin (projNu a X) → ℝ) :
    reducedLogLik a b X w =
      ∑ i : Fin n, Real.log (∑ j : Fin (projNu a X), w j * laplaceLikMatrix a b X i j) := by rfl

/-- Equivalence between `reducedLogLik` and `laplaceLogLik` of `finsetMixture`. -/
theorem reducedLogLik_eq_laplaceLogLik {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ)
    (w : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    reducedLogLik a b X w = laplaceLogLik b X (finsetMixture (distinctProj ha X) w hw0 hw1) := by
  rw [reducedLogLik_def, laplaceLogLik_finsetMixture]; simp

/-- Positivity of every mixture density value `∑ j, w_j s_{ij}` for `w ∈ simplexSet`. -/
theorem sum_mul_laplaceLikMatrix_pos {n : ℕ} {a b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    {w : Fin (projNu a X) → ℝ} (hw : w ∈ simplexSet (projNu a X)) (i : Fin n) :
    0 < ∑ j : Fin (projNu a X), w j * laplaceLikMatrix a b X i j := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (projNu a X), 0 < w j0 := by
    by_contra! hle
    linarith [hw.2, Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (hle j) (hw.1 j)]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw.1 j) (laplaceLikMatrix_pos hb X i j).le)
    ⟨j0, Finset.mem_univ j0, mul_pos hj0 (laplaceLikMatrix_pos hb X i j0)⟩

/-- Continuity of `reducedLogLik a b X` on `simplexSet (projNu a X)` when `0 < b`. -/
theorem continuousOn_reducedLogLik {n : ℕ} (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ) :
    ContinuousOn (reducedLogLik a b X) (simplexSet (projNu a X)) := by
  rw [show reducedLogLik a b X =
      fun w ↦ ∑ i : Fin n, Real.log (∑ j : Fin (projNu a X), w j * laplaceLikMatrix a b X i j)
      from funext (reducedLogLik_def a b X)]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.log
    ((continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const)
      |>.continuousOn) fun w hw ↦ (sum_mul_laplaceLikMatrix_pos hb X hw i).ne'

/-- Strict concavity of `reducedLogLik` on `simplexSet` (Corollary 3.5). -/
theorem strictConcaveOn_reducedLogLik {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) : StrictConcaveOn ℝ (simplexSet (projNu a X)) (reducedLogLik a b X) := by
  refine ⟨convex_simplexSet _, fun w₀ hw₀ w₁ hw₁ hne t₀ t₁ ht₀ ht₁ ht01 ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n,
      ∑ j, w₀ j * laplaceLikMatrix a b X i₀ j ≠ ∑ j, w₁ j * laplaceLikMatrix a b X i₀ j := by
    by_contra! hall
    have hmul : laplaceLikMatrix a b X *ᵥ (w₁ - w₀) = 0 := by
      ext i; simp only [Matrix.mulVec_apply_eq_sum, Pi.sub_apply, Pi.zero_apply, mul_sub,
        Finset.sum_sub_distrib, sub_eq_zero]
      simpa only [mul_comm] using (hall i).symm
    exact hne ((sub_eq_zero.mp ((laplaceLikMatrix_mulVec_eq_zero_iff hn a hb X _).mp hmul)).symm)
  have hlin : ∀ i, ∑ j, (t₀ • w₀ + t₁ • w₁) j * laplaceLikMatrix a b X i j =
      t₀ * ∑ j, w₀ j * laplaceLikMatrix a b X i j + t₁ * ∑ j, w₁ j * laplaceLikMatrix a b X i j :=
    fun i ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      t₀ * Real.log (∑ j, w₀ j * laplaceLikMatrix a b X i j) +
        t₁ * Real.log (∑ j, w₁ j * laplaceLikMatrix a b X i j) ≤
          Real.log (∑ j, (t₀ • w₀ + t₁ • w₁) j * laplaceLikMatrix a b X i j) := fun i _ ↦ by
    rw [hlin i]; exact strictConcaveOn_log_Ioi.concaveOn.2
      (sum_mul_laplaceLikMatrix_pos hb X hw₀ i) (sum_mul_laplaceLikMatrix_pos hb X hw₁ i)
      ht₀.le ht₁.le ht01
  have hlt_i0 : t₀ * Real.log (∑ j, w₀ j * laplaceLikMatrix a b X i₀ j) +
        t₁ * Real.log (∑ j, w₁ j * laplaceLikMatrix a b X i₀ j) <
      Real.log (∑ j, (t₀ • w₀ + t₁ • w₁) j * laplaceLikMatrix a b X i₀ j) := by
    rw [hlin i₀]; exact strictConcaveOn_log_Ioi.2 (sum_mul_laplaceLikMatrix_pos hb X hw₀ i₀)
      (sum_mul_laplaceLikMatrix_pos hb X hw₁ i₀) hi₀ ht₀ ht₁ ht01
  have hsum_lt := Finset.sum_lt_sum hle_i ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul] at hsum_lt ⊢
  simpa only [reducedLogLik_def] using hsum_lt

/-- Explicit second directional derivative of `reducedLogLik` along any line `w + t • v`
(Corollary 3.5 Hessian quadratic form). -/
theorem second_deriv_reducedLogLik_line {n : ℕ} (a b : ℝ) (X : Fin n → ℝ)
    {w : Fin (projNu a X) → ℝ} (hw : ∀ i : Fin n, 0 < ∑ j, w j * laplaceLikMatrix a b X i j)
    (v : Fin (projNu a X) → ℝ) :
    deriv^[2] (fun t : ℝ ↦ reducedLogLik a b X (w + t • v)) 0 =
      -∑ i : Fin n, (∑ j, v j * laplaceLikMatrix a b X i j) ^ 2 /
        (∑ l, w l * laplaceLikMatrix a b X i l) ^ 2 := by
  let A : Fin n → ℝ := fun i ↦ ∑ l, w l * laplaceLikMatrix a b X i l
  let B : Fin n → ℝ := fun i ↦ ∑ j, v j * laplaceLikMatrix a b X i j
  have hlin : ∀ t i, ∑ j, (w + t • v) j * laplaceLikMatrix a b X i j = A i + t * B i := fun t i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, A, B]
  have hopen : IsOpen {t : ℝ | ∀ i : Fin n, 0 < A i + t * B i} := by
    simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun i : Fin n ↦
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin n, B i / (A i + t * B i)
  have hev : deriv (fun t : ℝ ↦ reducedLogLik a b X (w + t • v)) =ᶠ[𝓝 0] g' := by
    filter_upwards [hopen.mem_nhds (fun i ↦ by simpa only [A, zero_mul, add_zero] using hw i)]
      with t ht
    refine HasDerivAt.deriv ?_
    rw [show (fun u : ℝ ↦ reducedLogLik a b X (w + u • v)) =
        fun u ↦ ∑ i : Fin n, Real.log (A i + u * B i) from
      funext fun u ↦ by simp only [reducedLogLik_def, hlin u]]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin_d : HasDerivAt (fun u : ℝ ↦ A i + u * B i) (B i) t := by
      simpa using (hasDerivAt_const t (A i)).fun_add ((hasDerivAt_id t).mul_const (B i))
    simpa only [div_eq_mul_inv, mul_comm] using hlin_d.log (ht i).ne'
  have hd2 : HasDerivAt g' (-∑ i : Fin n, B i ^ 2 / A i ^ 2) 0 := by
    have hterm : ∀ i : Fin n, HasDerivAt (fun t ↦ B i / (A i + t * B i)) (-(B i ^ 2 / A i ^ 2)) 0 :=
        fun i ↦ by
      have hlin_d : HasDerivAt (fun t : ℝ ↦ A i + t * B i) (B i) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (A i)).fun_add ((hasDerivAt_id 0).mul_const (B i))
      have hval : A i + (0 : ℝ) * B i = A i := by ring
      convert (hasDerivAt_const (0 : ℝ) (B i)).fun_div hlin_d
        (by rw [hval]; exact (hw i).ne') using 1; rw [hval]; ring
    simpa only [g', Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun i _ ↦ hterm i
  change deriv (deriv (fun t : ℝ ↦ reducedLogLik a b X (w + t • v))) 0 = _
  rw [hev.deriv_eq, hd2.deriv]

/-- Strict negativity of the second directional derivative of `reducedLogLik` along `v ≠ 0`. -/
theorem second_deriv_reducedLogLik_line_lt_zero {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w : Fin (projNu a X) → ℝ}
    (hw : ∀ i : Fin n, 0 < ∑ j, w j * laplaceLikMatrix a b X i j)
    {v : Fin (projNu a X) → ℝ} (hv : v ≠ 0) :
    deriv^[2] (fun t : ℝ ↦ reducedLogLik a b X (w + t • v)) 0 < 0 := by
  rw [second_deriv_reducedLogLik_line a b X hw v, neg_lt_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ∑ j, v j * laplaceLikMatrix a b X i₀ j ≠ 0 := by
    by_contra! hall; apply (laplaceLikMatrix_mulVec_eq_zero_iff hn a hb X v).not.mpr hv
    ext i; simpa [Matrix.mulVec_apply_eq_sum, mul_comm] using hall i
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, div_pos (sq_pos_of_ne_zero hi₀) (sq_pos_of_ne_zero (hw i₀).ne')⟩

/-- Existence and uniqueness of the maximizer of `reducedLogLik a b X` on `simplexSet`. -/
theorem existsUnique_reducedLogLik_isMaxOn {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) :
    ∃! w : Fin (projNu a X) → ℝ,
      w ∈ simplexSet (projNu a X) ∧ IsMaxOn (reducedLogLik a b X) (simplexSet (projNu a X)) w := by
  obtain ⟨w, hw_mem, hw_max⟩ := (isCompact_simplexSet (projNu a X)).exists_isMaxOn
    (nonempty_simplexSet (projNu_pos hn a X)) (continuousOn_reducedLogLik a hb X)
  exact ⟨w, ⟨hw_mem, hw_max⟩, fun w' ⟨hw'_mem, hw'_max⟩ ↦
    (strictConcaveOn_reducedLogLik hn a hb X).eq_of_isMaxOn hw'_max hw_max hw'_mem hw_mem⟩

private lemma finsetMixture_recombine {m : ℕ} {a : ℝ} (θ : Fin m → Set.Icc (-a) a)
    (w : Fin m → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {ν : ℕ} (ψ : Fin ν → Set.Icc (-a) a) (idx : Fin m → Fin ν)
    (hidx : ∀ k, (θ k : ℝ) = (ψ (idx k) : ℝ)) :
    let w' : Fin ν → ℝ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = j), w k
    (∀ j, 0 ≤ w' j) ∧ ∑ j, w' j = 1 ∧
      ∃ hw0' hw1', finsetMixture θ w hw0 hw1 = finsetMixture ψ w' hw0' hw1' := by
  intro w'; have hw0' : ∀ j, 0 ≤ w' j := fun j ↦ Finset.sum_nonneg fun k _ ↦ hw0 k
  have hw1' : ∑ j, w' j = 1 := by
    simpa only [w', hw1] using Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) idx w
  refine ⟨hw0', hw1', hw0', hw1', MeasureTheory.WassersteinIcc.toMeasure_injective ?_⟩
  rw [toMeasure_finsetMixture, toMeasure_finsetMixture]
  simp_rw [show ∀ k, ENNReal.ofReal (w k) • Measure.dirac (θ k : ℝ) =
      ENNReal.ofReal (w k) • Measure.dirac (ψ (idx k) : ℝ) from fun k ↦ by rw [hidx k]]
  rw [(Finset.sum_fiberwise Finset.univ idx _).symm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2], ← Finset.sum_smul,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw0 k]

private lemma eq_finsetMixture_distinctProj_of_isNPMLE {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a}
    (hnpmle : IsNPMLE b X gHat) : ∃ (w : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 ≤ w j)
      (hw1 : ∑ j, w j = 1), gHat = finsetMixture (distinctProj ha X) w hw0 hw1 := by
  classical
  obtain ⟨θ, w0, hw0, hw1, hmem, hg⟩ := eq_finsetMixture_proj_of_isNPMLE hn hb hnpmle
  have hrange : ∀ k, ∃ j, (θ k : ℝ) = (distinctProj ha X j : ℝ) := fun k ↦ by
    have hk : (θ k : ℝ) ∈ Set.range (fun j ↦ (distinctProj ha X j : ℝ)) := by
      rw [← range_projIcc_eq_range_distinctProj ha X]
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem k); exact ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hk; exact ⟨j, hj.symm⟩
  obtain ⟨_, _, hw0', hw1', hmix⟩ := finsetMixture_recombine θ w0 hw0 hw1 (distinctProj ha X)
    (fun k ↦ (hrange k).choose) (fun k ↦ (hrange k).choose_spec)
  exact ⟨_, hw0', hw1', hg.trans hmix⟩

/-- Global existence and uniqueness of the Laplace NPMLE over `WassersteinIcc 1 (-a) a`. -/
theorem existsUnique_isNPMLE {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (X : Fin n → ℝ) : ∃! gHat : MeasureTheory.WassersteinIcc 1 (-a) a, IsNPMLE b X gHat := by
  obtain ⟨gHat, hnpmle⟩ := exists_isNPMLE ha hb X; refine ⟨gHat, hnpmle, fun g' hg' ↦ ?_⟩
  obtain ⟨w₁, hw₁0, hw₁1, hg₁⟩ := eq_finsetMixture_distinctProj_of_isNPMLE hn ha hb hnpmle
  obtain ⟨w₂, hw₂0, hw₂1, hg₂⟩ := eq_finsetMixture_distinctProj_of_isNPMLE hn ha hb hg'
  have hmax : ∀ (w : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1),
      IsNPMLE b X (finsetMixture (distinctProj ha X) w hw0 hw1) →
        IsMaxOn (reducedLogLik a b X) (simplexSet (projNu a X)) w := fun w hw0 hw1 hnp w' hw' ↦ by
    change reducedLogLik a b X w' ≤ reducedLogLik a b X w
    rw [reducedLogLik_eq_laplaceLogLik ha X w' hw'.1 hw'.2,
      reducedLogLik_eq_laplaceLogLik ha X w hw0 hw1]; exact (isNPMLE_iff _ _ _).mp hnp _
  have heq := (strictConcaveOn_reducedLogLik hn a hb X).eq_of_isMaxOn
    (hmax w₂ hw₂0 hw₂1 (hg₂ ▸ hg')) (hmax w₁ hw₁0 hw₁1 (hg₁ ▸ hnpmle)) ⟨hw₂0, hw₂1⟩ ⟨hw₁0, hw₁1⟩
  rw [hg₁, hg₂]; subst heq; rfl

end StrictConcavityAndUniqueness

/-! ### 3. Canonical `npmle` estimator, continuity, and measurability -/

section CanonicalNPMLE

/-- The unique Laplace NPMLE over `MeasureTheory.WassersteinIcc 1 (-a) a`. -/
def npmle {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ) :
    MeasureTheory.WassersteinIcc 1 (-a) a :=
  Classical.choose (existsUnique_isNPMLE hn ha hb X).exists

/-- `npmle hn ha hb X` is an NPMLE for `X`. -/
theorem isNPMLE_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (X : Fin n → ℝ) :
    IsNPMLE b X (npmle hn ha hb X) :=
  Classical.choose_spec (existsUnique_isNPMLE hn ha hb X).exists

/-- Any NPMLE for `X` coincides with `npmle hn ha hb X`. -/
theorem npmle_eq_of_isNPMLE {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {X : Fin n → ℝ} {g : MeasureTheory.WassersteinIcc 1 (-a) a} (hg : IsNPMLE b X g) :
    g = npmle hn ha hb X :=
  (existsUnique_isNPMLE hn ha hb X).unique hg (isNPMLE_npmle hn ha hb X)

/-- Characterization `g = npmle hn ha hb X ↔ IsNPMLE b X g`. -/
theorem eq_npmle_iff_isNPMLE {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (X : Fin n → ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    g = npmle hn ha hb X ↔ IsNPMLE b X g :=
  ⟨fun h ↦ h ▸ isNPMLE_npmle hn ha hb X, npmle_eq_of_isNPMLE hn ha hb⟩

private lemma abs_indicator_sub_integrable_eq (c₁ c₂ : ℝ) :
    Integrable (fun x : ℝ ↦ |(if c₁ ≤ x then (1 : ℝ) else 0) - (if c₂ ≤ x then 1 else 0)|) ∧
      ∫ x : ℝ, |(if c₁ ≤ x then (1 : ℝ) else 0) - (if c₂ ≤ x then 1 else 0)| = |c₁ - c₂| := by
  have heq : (fun x : ℝ ↦ |(if c₁ ≤ x then (1 : ℝ) else 0) - (if c₂ ≤ x then 1 else 0)|) =
      (Set.Ico (min c₁ c₂) (max c₁ c₂)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rcases le_total c₁ c₂ with h | h <;>
      [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]] <;>
      · by_cases h1 : c₁ ≤ x <;> by_cases h2 : c₂ ≤ x <;> simp [Set.indicator, h1, h2]; linarith
  rw [heq]
  refine ⟨(integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
    measurableSet_Ico, ?_⟩
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico_of_le min_le_max]
  rcases le_total c₁ c₂ with h | h <;> [rw [max_eq_right h, min_eq_left h, abs_sub_comm];
    rw [max_eq_left h, min_eq_right h]] <;> exact (abs_of_nonneg (sub_nonneg.mpr h)).symm

/-- Quantitative `W₁` continuity bound for finite discrete mixtures on `[-a, a]`. -/
theorem dist_finsetMixture_le {m : ℕ} {a : ℝ} (θ₁ θ₂ : Fin m → Set.Icc (-a) a)
    (w₁ w₂ : Fin m → ℝ) (hw0₁ : ∀ j, 0 ≤ w₁ j) (hw1₁ : ∑ j, w₁ j = 1)
    (hw0₂ : ∀ j, 0 ≤ w₂ j) (hw1₂ : ∑ j, w₂ j = 1) :
    dist (finsetMixture θ₁ w₁ hw0₁ hw1₁) (finsetMixture θ₂ w₂ hw0₂ hw1₂) ≤
      2 * a * ∑ j : Fin m, |w₁ j - w₂ j| +
        ∑ j : Fin m, w₁ j * |(θ₁ j : ℝ) - (θ₂ j : ℝ)| := by
  let g₁ := finsetMixture θ₁ w₁ hw0₁ hw1₁; let g₂ := finsetMixture θ₂ w₂ hw0₂ hw1₂
  rw [wassersteinDist_eq_integral_abs_cdf_sub g₁ g₂]
  have ha : 0 ≤ a := by
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp at hw1₁
    linarith [(θ₁ ⟨0, hm⟩).2.1, (θ₁ ⟨0, hm⟩).2.2]
  let f₁ : ℝ → ℝ := (Set.Icc (-a) a).indicator (fun _ ↦ ∑ j : Fin m, |w₁ j - w₂ j|)
  let f₂ : ℝ → ℝ := fun x ↦ ∑ j : Fin m,
    w₁ j * |(if (θ₁ j : ℝ) ≤ x then (1 : ℝ) else 0) - (if (θ₂ j : ℝ) ≤ x then 1 else 0)|
  have hpoint : ∀ x : ℝ, |g₁.cdf x - g₂.cdf x| ≤ (f₁ + f₂) x := fun x ↦ by
    dsimp only [Pi.add_apply, f₁, f₂]; by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx, cdf_finsetMixture, cdf_finsetMixture, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show w₁ j * (if (θ₁ j : ℝ) ≤ x then (1 : ℝ) else 0) -
            w₂ j * (if (θ₂ j : ℝ) ≤ x then 1 else 0) = (w₁ j - w₂ j) *
            (if (θ₂ j : ℝ) ≤ x then 1 else 0) + w₁ j * ((if (θ₁ j : ℝ) ≤ x then 1 else 0) -
            (if (θ₂ j : ℝ) ≤ x then 1 else 0)) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> norm_num)
      · rw [abs_mul, abs_of_nonneg (hw0₁ j)]
    · have h0 : g₁.cdf x - g₂.cdf x = 0 := by
        rcases not_and_or.mp (Set.mem_Icc.not.mp hx) with h | h
        · rw [g₁.cdf_eq_zero_of_lt (not_le.mp h), g₂.cdf_eq_zero_of_lt (not_le.mp h), sub_self]
        · rw [wassersteinIcc_cdf_eq_one_of_le g₁ (not_le.mp h).le,
            wassersteinIcc_cdf_eq_one_of_le g₂ (not_le.mp h).le, sub_self]
      rw [h0, abs_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) x)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw0₁ j) (abs_nonneg _))
  have hint1 : Integrable f₁ :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hint2_j : ∀ j, Integrable (fun x : ℝ ↦ w₁ j *
      |(if (θ₁ j : ℝ) ≤ x then (1 : ℝ) else 0) - (if (θ₂ j : ℝ) ≤ x then 1 else 0)|) :=
    fun j ↦ (abs_indicator_sub_integrable_eq _ _).1.const_mul _
  have hint2 : Integrable f₂ := integrable_finsetSum Finset.univ fun j _ ↦ hint2_j j
  refine (integral_mono (integrable_abs_cdf_sub g₁ g₂) (hint1.add hint2) hpoint).trans_eq ?_
  simp_rw [Pi.add_apply]; rw [integral_add hint1 hint2, integral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -a ≤ a),
    integral_finsetSum Finset.univ fun j _ ↦ hint2_j j,
    show (a - -a) * ∑ j : Fin m, |w₁ j - w₂ j| = 2 * a * ∑ j : Fin m, |w₁ j - w₂ j| by ring]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, (abs_indicator_sub_integrable_eq _ _).2]

private def projAtom {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin n → ℝ) (i : Fin n) : Set.Icc (-a) a :=
  ⟨projIcc (-a) a (X i), projIcc_mem_Icc (by linarith) (X i)⟩

/-- Continuity of the canonical Laplace NPMLE `X ↦ npmle hn ha hb X`. -/
theorem continuous_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Continuous (npmle hn ha hb : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a) := by
  rw [continuous_iff_seqContinuous]; intro Xseq X hX
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmem : ∀ k : ℕ, ∃ (w : Fin n → ℝ) (hw : w ∈ simplexSet n),
      npmle hn ha hb (Xseq (ns k)) = finsetMixture (projAtom ha (Xseq (ns k))) w hw.1 hw.2 :=
    fun k ↦ by
      classical
      obtain ⟨w, hw0, hw1, hg⟩ :=
        eq_finsetMixture_distinctProj_of_isNPMLE hn ha hb (isNPMLE_npmle hn ha hb (Xseq (ns k)))
      have hrange : ∀ j, ∃ i, (distinctProj ha (Xseq (ns k)) j : ℝ) =
          (projAtom ha (Xseq (ns k)) i : ℝ) :=
        fun j ↦ let ⟨i, hi⟩ := distinctProj_mem_range ha (Xseq (ns k)) j; ⟨i, hi.symm⟩
      obtain ⟨_, _, hw0', hw1', hmix⟩ := finsetMixture_recombine (distinctProj ha (Xseq (ns k)))
        w hw0 hw1 (projAtom ha (Xseq (ns k))) (fun j ↦ (hrange j).choose)
        (fun j ↦ (hrange j).choose_spec)
      exact ⟨_, ⟨hw0', hw1'⟩, hg.trans hmix⟩
  let wSeq : ℕ → Fin n → ℝ := fun k ↦ (hmem k).choose
  have hwSeq_mem : ∀ k, wSeq k ∈ simplexSet n := fun k ↦ (hmem k).choose_spec.choose
  have hwSeq_eq : ∀ k, npmle hn ha hb (Xseq (ns k)) = finsetMixture (projAtom ha (Xseq (ns k)))
      (wSeq k) (hwSeq_mem k).1 (hwSeq_mem k).2 := fun k ↦ (hmem k).choose_spec.choose_spec
  obtain ⟨wStar, hwStar_mem, ms, hms_mono, hms_tend⟩ :=
    (isCompact_simplexSet n).tendsto_subseq hwSeq_mem
  let gStar := finsetMixture (projAtom ha X) wStar hwStar_mem.1 hwStar_mem.2
  have hXsub := hX.comp (hns.comp hms_mono.tendsto_atTop)
  have hproj_cont : Continuous (projIcc (-a) a) := by
    rw [show projIcc (-a) a = fun x : ℝ ↦ max (-a) (min x a) from funext (projIcc_def (-a) a)]
    exact continuous_const.max (continuous_id.min continuous_const)
  have ht_w : ∀ j, Filter.Tendsto (fun m ↦ wSeq (ms m) j) Filter.atTop (𝓝 (wStar j)) :=
    fun j ↦ (continuous_apply j).continuousAt.tendsto.comp hms_tend
  have ht_p : ∀ j : Fin n, Filter.Tendsto (fun m ↦ (projAtom ha (Xseq (ns (ms m))) j : ℝ))
      Filter.atTop (𝓝 (projAtom ha X j : ℝ)) := fun j ↦
    (hproj_cont.tendsto (X j)).comp ((continuous_apply j).continuousAt.tendsto.comp hXsub)
  have hg_tend : Filter.Tendsto (fun m ↦ npmle hn ha hb (Xseq (ns (ms m))))
      Filter.atTop (𝓝 gStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] using
          ((tendsto_finsetSum Finset.univ fun j _ ↦ ((ht_w j).sub_const (wStar j)).abs).const_mul
            (2 * a)).add (tendsto_finsetSum Finset.univ fun j _ ↦
              (ht_w j).mul (((ht_p j).sub_const (projAtom ha X j : ℝ)).abs)))
      (fun _ ↦ dist_nonneg) fun m ↦ by
        rw [hwSeq_eq (ms m)]; exact dist_finsetMixture_le _ _ _ _ _ _ _ _
  have hnpmle_star : IsNPMLE b X gStar := by
    rw [isNPMLE_iff]; intro g'
    have hlhs_tend : Filter.Tendsto (fun m ↦ laplaceLogLik b (Xseq (ns (ms m))) g')
        Filter.atTop (𝓝 (laplaceLogLik b X g')) := by
      simp only [laplaceLogLik_def]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        (((continuous_mixtureDensity b g').tendsto _).comp
          ((continuous_apply i).tendsto _ |>.comp hXsub)).log (mixtureDensity_pos hb g' (X i)).ne'
    have hrhs_tend : Filter.Tendsto
        (fun m ↦ laplaceLogLik b (Xseq (ns (ms m))) (npmle hn ha hb (Xseq (ns (ms m)))))
        Filter.atTop (𝓝 (laplaceLogLik b X gStar)) := by
      have heq_m : ∀ m, laplaceLogLik b (Xseq (ns (ms m))) (npmle hn ha hb (Xseq (ns (ms m)))) =
          ∑ i : Fin n, Real.log (∑ j : Fin n, wSeq (ms m) j *
            laplaceKernel b (Xseq (ns (ms m)) i - (projAtom ha (Xseq (ns (ms m))) j : ℝ))) :=
        fun m ↦ by rw [hwSeq_eq (ms m), laplaceLogLik_finsetMixture]
      have heq_star : laplaceLogLik b X gStar = ∑ i : Fin n, Real.log (∑ j : Fin n, wStar j *
          laplaceKernel b (X i - (projAtom ha X j : ℝ))) := by rw [laplaceLogLik_finsetMixture]
      simp_rw [heq_m]; rw [heq_star]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ Filter.Tendsto.log (tendsto_finsetSum
        Finset.univ fun j _ ↦ (ht_w j).mul ((continuous_laplaceKernel b).continuousAt.tendsto.comp
          (((continuous_apply i).continuousAt.tendsto.comp hXsub).sub (ht_p j)))) ?_
      rw [← mixtureDensity_finsetMixture]; exact (mixtureDensity_pos hb gStar (X i)).ne'
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall fun m ↦
      (isNPMLE_iff _ _ _).mp (isNPMLE_npmle hn ha hb (Xseq (ns (ms m)))) g')
  rw [← npmle_eq_of_isNPMLE hn ha hb hnpmle_star]; exact ⟨ms, hg_tend⟩

/-- Continuity of `X ↦ dist (npmle hn ha hb X) g₀`. -/
theorem continuous_dist_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (fun X : Fin n → ℝ ↦ dist (npmle hn ha hb X) g₀) :=
  (continuous_npmle hn ha hb).dist continuous_const

/-- Measurability of `X ↦ dist (npmle hn ha hb X) g₀`. -/
theorem measurable_dist_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measurable (fun X : Fin n → ℝ ↦ dist (npmle hn ha hb X) g₀) :=
  (continuous_dist_npmle hn ha hb g₀).measurable

/-- Global Lipschitz bound `|m_{g₁}(x) - m_{g₂}(x)| ≤ (2 * b ^ 2)⁻¹ * W₁(g₁, g₂)`. -/
theorem abs_mixtureDensity_sub_le_dist {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    |mixtureDensity b g₁ x - mixtureDensity b g₂ x| ≤ (2 * b ^ 2)⁻¹ * dist g₁ g₂ := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hm_eq : ∀ g : MeasureTheory.WassersteinIcc 1 (-a) a,
      mixtureDensity b g x = ∫ t, laplaceKernel b (x - g.quantile t) ∂U := fun g ↦ by
    rw [mixtureDensity_def]
    have hf : AEStronglyMeasurable (fun θ : ℝ ↦ laplaceKernel b (x - θ))
        (Measure.map g.toMeasure.quantile U) :=
      ((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id) :
        Continuous fun θ : ℝ ↦ laplaceKernel b (x - θ)).aestronglyMeasurable
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo g.toMeasure]
    rw [integral_map (Measure.measurable_quantile g.toMeasure).aemeasurable hf]
    simp_rw [MeasureTheory.WassersteinIcc.quantile_apply]
  have hint_kern : ∀ g : MeasureTheory.WassersteinIcc 1 (-a) a,
      Integrable (fun t ↦ laplaceKernel b (x - g.quantile t)) U := fun g ↦
    Integrable.of_bound ((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)
      |>.measurable.comp (Measure.measurable_quantile g.toMeasure)).aestronglyMeasurable (2 * b)⁻¹
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
  have hint_q : Integrable (fun t ↦ |g₁.quantile t - g₂.quantile t|) U := by
    refine Integrable.of_mem_Icc (-(2 * a)) (2 * a) (continuous_abs.measurable.comp
      (g₁.measurable_quantile.sub g₂.measurable_quantile)).aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := g₁.quantile_mem_Icc ht; have h2 := g₂.quantile_mem_Icc ht
    exact ⟨by linarith [abs_nonneg (g₁.quantile t - g₂.quantile t), g₁.le],
      abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩⟩
  have hdist : ∫ t, |g₁.quantile t - g₂.quantile t| ∂U = dist g₁ g₂ := by
    have hof : ENNReal.ofReal (∫ t, |g₁.quantile t - g₂.quantile t| ∂U) =
        ∫⁻ t, ‖g₁.toMeasure.quantile t - g₂.toMeasure.quantile t‖ₑ ∂U := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun t ↦ by
        simp_rw [MeasureTheory.WassersteinIcc.quantile_apply]
        exact (Real.eNorm_eq_ofReal_abs _).symm
    rw [wassersteinDist_eq_lintegral_enorm_cdf_sub g₁ g₂]
    simp_rw [MeasureTheory.WassersteinIcc.cdf_apply]
    rw [← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub g₁.toMeasure g₂.toMeasure,
      ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [hm_eq g₁, hm_eq g₂, ← integral_sub (hint_kern g₁) (hint_kern g₂)]
  calc |∫ t, (laplaceKernel b (x - g₁.quantile t) - laplaceKernel b (x - g₂.quantile t)) ∂U|
      ≤ ∫ t, |laplaceKernel b (x - g₁.quantile t) - laplaceKernel b (x - g₂.quantile t)| ∂U := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun t ↦ laplaceKernel b (x - g₁.quantile t) - laplaceKernel b (x - g₂.quantile t))
    _ ≤ ∫ t, (2 * b ^ 2)⁻¹ * |g₁.quantile t - g₂.quantile t| ∂U :=
        integral_mono ((hint_kern g₁).sub (hint_kern g₂)).norm (hint_q.const_mul _) fun t ↦ by
          simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
            laplaceKernel_lipschitz hb (x - g₁.quantile t) (x - g₂.quantile t)
    _ = (2 * b ^ 2)⁻¹ * dist g₁ g₂ := by rw [integral_const_mul, hdist]

/-- Pointwise continuity of `g ↦ mixtureDensity b g x` on `WassersteinIcc 1 (-a) a`. -/
theorem continuous_mixtureDensity_eval {a b : ℝ} (hb : 0 < b) (x : ℝ) :
    Continuous (fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦ mixtureDensity b g x) := by
  rw [Metric.continuous_iff]; intro g ε hε; have hpos : (0 : ℝ) < 2 * b ^ 2 := by positivity
  refine ⟨ε * (2 * b ^ 2), by positivity, fun g' hg' ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_mixtureDensity_sub_le_dist hb g' g x).trans_lt
    ((mul_lt_mul_of_pos_left hg' (inv_pos.mpr hpos)).trans_eq (by field_simp [hpos.ne']))

private lemma mixtureDensity_le_exp_mul_laplaceKernel {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureDensity b g x ≤ Real.exp (a / b) * laplaceKernel b x := by
  have hae : ∀ᵐ θ ∂g.toMeasure, laplaceKernel b (x - θ) ≤ Real.exp (a / b) * laplaceKernel b x := by
    filter_upwards [g.ae_mem_Icc] with θ hθ
    rw [laplaceKernel_of_pos hb, laplaceKernel_of_pos hb]
    calc (2 * b)⁻¹ * Real.exp (-|x - θ| / b)
        ≤ (2 * b)⁻¹ * Real.exp ((a - |x|) / b) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
            hb.le)) (by positivity)
          linarith [abs_le.mpr hθ, abs_sub_abs_le_abs_sub x θ, abs_sub_comm x θ]
      _ = Real.exp (a / b) * ((2 * b)⁻¹ * Real.exp (-|x| / b)) := by
          rw [show (a - |x|) / b = a / b + -|x| / b by ring, Real.exp_add]; ring
  rw [mixtureDensity_def]
  refine (integral_mono_ae ?_ (integrable_const _) hae).trans_eq (by simp)
  exact Integrable.of_bound
    ((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (2 * b)⁻¹ (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)

private lemma continuous_integral_dominated_mixture {a : ℝ} (b : ℝ)
    (f : MeasureTheory.WassersteinIcc 1 (-a) a → ℝ → ℝ) (hf_meas : ∀ g, Measurable (f g))
    (hf_bound : ∀ g x, ‖f g x‖ ≤ 2 * Real.exp (a / b) * laplaceKernel b x)
    (hf_cont : ∀ x, Continuous fun g ↦ f g x) : Continuous fun g ↦ ∫ x : ℝ, f g x := by
  rw [continuous_iff_seqContinuous]; intro gSeq g hg
  exact tendsto_integral_of_dominated_convergence _ (fun k ↦ (hf_meas _).aestronglyMeasurable)
    ((integrable_laplaceKernel b).const_mul _) (fun k ↦ Filter.Eventually.of_forall (hf_bound _))
    (Filter.Eventually.of_forall fun x ↦ ((hf_cont x).tendsto g).comp hg)

/-- Continuity of `g ↦ ∫ x, |mixtureDensity b g x - mixtureDensity b g₀ x|`. -/
theorem continuous_l1_mixtureDensity {a b : ℝ} (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦
      ∫ x : ℝ, |mixtureDensity b g x - mixtureDensity b g₀ x|) := by
  refine continuous_integral_dominated_mixture b _
    (fun g ↦ ((continuous_mixtureDensity b g).sub (continuous_mixtureDensity b g₀)).abs.measurable)
    (fun g x ↦ ?_) (fun x ↦ ((continuous_mixtureDensity_eval hb x).sub continuous_const).abs)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have h1 : |mixtureDensity b g x - mixtureDensity b g₀ x| ≤
      mixtureDensity b g x + mixtureDensity b g₀ x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mixtureDensity_nonneg b _ x)] using
      abs_sub (mixtureDensity b g x) (mixtureDensity b g₀ x)
  linarith [h1, mixtureDensity_le_exp_mul_laplaceKernel hb g x,
    mixtureDensity_le_exp_mul_laplaceKernel hb g₀ x]

/-- Continuity of `X ↦ ∫ x, |mixtureDensity b (npmle hn ha hb X) x - mixtureDensity b g₀ x|`. -/
theorem continuous_l1_mixtureDensity_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (fun X : Fin n → ℝ ↦
      ∫ x : ℝ, |mixtureDensity b (npmle hn ha hb X) x - mixtureDensity b g₀ x|) :=
  (continuous_l1_mixtureDensity hb g₀).comp (continuous_npmle hn ha hb)

/-- Measurability of `X ↦ ∫ x, |m_{npmle(X)}(x) - m_{g₀}(x)|`. -/
theorem measurable_l1_mixtureDensity_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measurable (fun X : Fin n → ℝ ↦
      ∫ x : ℝ, |mixtureDensity b (npmle hn ha hb X) x - mixtureDensity b g₀ x|) :=
  (continuous_l1_mixtureDensity_npmle hn ha hb g₀).measurable

/-- Integral representation of `InformationTheory.hellingerSq` between `mixtureMeasure b g₁` and
`mixtureMeasure b g₂` in terms of `mixtureDensity`. -/
theorem hellingerSq_mixtureMeasure {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    InformationTheory.hellingerSq (mixtureMeasure b g₁) (mixtureMeasure b g₂) =
      ∫ x : ℝ, (√(mixtureDensity b g₁ x) - √(mixtureDensity b g₂ x)) ^ 2 := by
  have h1 := isProbabilityMeasure_mixtureMeasure hb g₁
  have h2 := isProbabilityMeasure_mixtureMeasure hb g₂
  have hac1 : mixtureMeasure b g₁ ≪ volume := by
    rw [mixtureMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hac2 : mixtureMeasure b g₂ ≪ volume := by
    rw [mixtureMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  rw [InformationTheory.hellingerSq_eq_integral_of_ac hac1 hac2]; refine integral_congr_ae ?_
  filter_upwards [rnDeriv_mixtureMeasure b g₁, rnDeriv_mixtureMeasure b g₂] with x hx1 hx2
  rw [hx1, hx2, ENNReal.toReal_ofReal (mixtureDensity_nonneg b g₁ x),
    ENNReal.toReal_ofReal (mixtureDensity_nonneg b g₂ x)]

/-- Continuity of `g ↦ hellingerSq (mixtureMeasure b g) (mixtureMeasure b g₀)`. -/
theorem continuous_hellingerSq_mixtureMeasure {a b : ℝ} (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦
      InformationTheory.hellingerSq (mixtureMeasure b g) (mixtureMeasure b g₀)) := by
  simp_rw [hellingerSq_mixtureMeasure hb]
  refine continuous_integral_dominated_mixture b _
    (fun g ↦ (((continuous_mixtureDensity b g).sqrt).sub
      ((continuous_mixtureDensity b g₀).sqrt)).pow 2 |>.measurable) (fun g x ↦ ?_)
    (fun x ↦ ((((continuous_mixtureDensity_eval hb x).sqrt).sub continuous_const).pow 2))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [Real.sq_sqrt (mixtureDensity_nonneg b g x),
    Real.sq_sqrt (mixtureDensity_nonneg b g₀ x), Real.sqrt_nonneg (mixtureDensity b g x),
    Real.sqrt_nonneg (mixtureDensity b g₀ x), mixtureDensity_le_exp_mul_laplaceKernel hb g x,
    mixtureDensity_le_exp_mul_laplaceKernel hb g₀ x]

/-- Continuity of `X ↦ hellingerSq (mixtureMeasure b (npmle(X))) (mixtureMeasure b g₀)`. -/
theorem continuous_hellingerSq_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (fun X : Fin n → ℝ ↦
      InformationTheory.hellingerSq (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)) :=
  (continuous_hellingerSq_mixtureMeasure hb g₀).comp (continuous_npmle hn ha hb)

/-- Measurability of `X ↦ hellingerSq (mixtureMeasure b (npmle(X))) (mixtureMeasure b g₀)`. -/
theorem measurable_hellingerSq_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measurable (fun X : Fin n → ℝ ↦
      InformationTheory.hellingerSq (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)) :=
  (continuous_hellingerSq_npmle hn ha hb g₀).measurable

end CanonicalNPMLE

/-! ### 4. EM algorithm: monotonicity, halting, optimality, and global convergence -/

section EMAlgorithm

/-- Posterior responsibility `r_{ij} = w_j K_{ij} / ∑_k w_k K_{ik}` (Algorithm 1). -/
def emResponsibility {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w : Fin ν → ℝ) (i : Fin n) (j : Fin ν) :
    ℝ := w j * K i j / ∑ k : Fin ν, w k * K i k

/-- Definitional unfolding of `emResponsibility`. -/
theorem emResponsibility_def {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w : Fin ν → ℝ) (i : Fin n)
    (j : Fin ν) : emResponsibility K w i j = w j * K i j / ∑ k : Fin ν, w k * K i k := by rfl

/-- Single EM weight update `w'_j = n⁻¹ ∑_i r_{ij}` (Algorithm 1). -/
def emStep {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w : Fin ν → ℝ) : Fin ν → ℝ :=
  fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, emResponsibility K w i j

/-- Definitional unfolding of `emStep`. -/
theorem emStep_def {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w : Fin ν → ℝ) :
    emStep K w = fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, emResponsibility K w i j := by rfl

/-- Coordinate evaluation of `emStep`. -/
@[simp] theorem emStep_apply {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w : Fin ν → ℝ) (j : Fin ν) :
    emStep K w j = (n : ℝ)⁻¹ * ∑ i : Fin n, emResponsibility K w i j := by rfl

/-- Recursive EM iterate sequence `t ↦ w^{(t)}`. -/
def emIter {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w₀ : Fin ν → ℝ) : ℕ → (Fin ν → ℝ) :=
  fun t ↦ Nat.rec w₀ (fun _ w ↦ emStep K w) t

/-- Base case `emIter K w₀ 0 = w₀`. -/
@[simp] theorem emIter_zero {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w₀ : Fin ν → ℝ) :
    emIter K w₀ 0 = w₀ := by rfl

/-- Recursive step `emIter K w₀ (t + 1) = emStep K (emIter K w₀ t)`. -/
@[simp] theorem emIter_succ {n ν : ℕ} (K : Fin n → Fin ν → ℝ) (w₀ : Fin ν → ℝ) (t : ℕ) :
    emIter K w₀ (t + 1) = emStep K (emIter K w₀ t) := by rfl

/-- Specialized EM update for the Laplace likelihood matrix `laplaceLikMatrix a b X`. -/
def laplaceEMStep {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w : Fin (projNu a X) → ℝ) :
    Fin (projNu a X) → ℝ := emStep (laplaceLikMatrix a b X) w

/-- Definitional unfolding of `laplaceEMStep`. -/
theorem laplaceEMStep_def {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w : Fin (projNu a X) → ℝ) :
    laplaceEMStep a b X w = emStep (laplaceLikMatrix a b X) w := by rfl

/-- Coordinate evaluation of `laplaceEMStep`. -/
@[simp] theorem laplaceEMStep_apply {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w : Fin (projNu a X) → ℝ)
    (j : Fin (projNu a X)) : laplaceEMStep a b X w j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, emResponsibility (laplaceLikMatrix a b X) w i j := by rfl

/-- Specialized EM iterate sequence for the Laplace likelihood matrix. -/
def laplaceEMIter {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w₀ : Fin (projNu a X) → ℝ) (t : ℕ) :
    Fin (projNu a X) → ℝ := emIter (laplaceLikMatrix a b X) w₀ t

/-- Base case `laplaceEMIter a b X w₀ 0 = w₀`. -/
@[simp] theorem laplaceEMIter_zero {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w₀ : Fin (projNu a X) → ℝ) :
    laplaceEMIter a b X w₀ 0 = w₀ := by rfl

/-- Recursive step `laplaceEMIter a b X w₀ (t + 1) = laplaceEMStep a b X (laplaceEMIter ...)` -/
@[simp] theorem laplaceEMIter_succ {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (w₀ : Fin (projNu a X) → ℝ)
    (t : ℕ) : laplaceEMIter a b X w₀ (t + 1) = laplaceEMStep a b X (laplaceEMIter a b X w₀ t) := by
  rfl

/-- Positivity of posterior responsibilities and row sum `∑ j, emResponsibility K w i j = 1`. -/
theorem emResponsibility_pos_and_sum_one {n ν : ℕ} (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w : Fin ν → ℝ} (hw : ∀ j, 0 < w j) (i : Fin n) :
    (∀ j, 0 < emResponsibility K w i j) ∧ ∑ j : Fin ν, emResponsibility K w i j = 1 := by
  have hden : 0 < ∑ k : Fin ν, w k * K i k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hw k) (hK i k)) ⟨⟨0, hν⟩, Finset.mem_univ _⟩
  refine ⟨fun j ↦ div_pos (mul_pos (hw j) (hK i j)) hden, ?_⟩
  simp_rw [emResponsibility_def, ← Finset.sum_div]; exact div_self hden.ne'

/-- Positivity and simplex normalization are preserved by `emStep`. -/
theorem emStep_pos_and_sum_one {n ν : ℕ} (hn : 0 < n) (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w : Fin ν → ℝ} (hw : ∀ j, 0 < w j) :
    (∀ j, 0 < emStep K w j) ∧ ∑ j : Fin ν, emStep K w j = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun j ↦ mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun i _ ↦
    (emResponsibility_pos_and_sum_one hν hK hw i).1 j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩), ?_⟩
  simp_rw [emStep_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [fun i ↦ (emResponsibility_pos_and_sum_one hν hK hw i).2, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ hn_pos.ne'

/-- Every EM step lies in `simplexSet ν`. -/
theorem emStep_mem_simplexSet {n ν : ℕ} (hn : 0 < n) (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w : Fin ν → ℝ} (hw : ∀ j, 0 < w j) : emStep K w ∈ simplexSet ν :=
  have h := emStep_pos_and_sum_one hn hν hK hw; ⟨fun j ↦ (h.1 j).le, h.2⟩

/-- Every EM iterate remains strictly positive and normalized in `simplexSet ν`. -/
theorem emIter_pos_and_sum_one {n ν : ℕ} (hn : 0 < n) (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w₀ : Fin ν → ℝ} (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1)
    (t : ℕ) : (∀ j, 0 < emIter K w₀ t j) ∧ ∑ j : Fin ν, emIter K w₀ t j = 1 := by
  induction t with
  | zero => exact ⟨hw0, hw1⟩
  | succ _ ih => exact emStep_pos_and_sum_one hn hν hK ih.1

private lemma sub_lt_mul_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x) :
    y - x < y * Real.log (y / x) := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hx hy)
    (by rw [ne_eq, div_eq_one_iff_eq hy.ne']; exact hne.symm)
  have hneg : y * Real.log (x / y) < x - y :=
    (mul_lt_mul_of_pos_left hlog hy).trans_eq (by rw [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one])
  rw [Real.log_div hy.ne' hx.ne', ← neg_sub (Real.log x) _, ← Real.log_div hx.ne' hy.ne']; linarith

private lemma sub_le_mul_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * Real.log (y / x) := by
  rcases eq_or_ne y x with rfl | hne; · simp
  exact (sub_lt_mul_log_div hx hy hne).le

private lemma logLik_emStep_sub_ge_kl {n ν : ℕ} (hn : 0 < n) (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w : Fin ν → ℝ} (hw0 : ∀ j, 0 < w j) :
    (n : ℝ) * ∑ j : Fin ν, emStep K w j * Real.log (emStep K w j / w j) ≤
      (∑ i : Fin n, Real.log (∑ j : Fin ν, emStep K w j * K i j)) -
        (∑ i : Fin n, Real.log (∑ j : Fin ν, w j * K i j)) := by
  have hw'_pos := (emStep_pos_and_sum_one hn hν hK hw0).1
  have hjensen : ∀ i : Fin n, ∑ j : Fin ν, emResponsibility K w i j *
      Real.log (emStep K w j / w j) ≤ Real.log (∑ j : Fin ν, emStep K w j * K i j) -
        Real.log (∑ j : Fin ν, w j * K i j) := fun i ↦ by
    have hresp := emResponsibility_pos_and_sum_one hν hK hw0 i
    have hden : 0 < ∑ j, w j * K i j :=
      Finset.sum_pos (fun j _ ↦ mul_pos (hw0 j) (hK i j)) ⟨⟨0, hν⟩, Finset.mem_univ _⟩
    have hnum : 0 < ∑ j, emStep K w j * K i j :=
      Finset.sum_pos (fun j _ ↦ mul_pos (hw'_pos j) (hK i j)) ⟨⟨0, hν⟩, Finset.mem_univ _⟩
    have hconc := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := fun j ↦ emResponsibility K w i j) (p := fun j ↦ emStep K w j / w j)
      (fun j _ ↦ (hresp.1 j).le) hresp.2 (fun j _ ↦ div_pos (hw'_pos j) (hw0 j))
    have hsum_eq : ∑ j : Fin ν, emResponsibility K w i j * (emStep K w j / w j) =
        (∑ j : Fin ν, emStep K w j * K i j) / (∑ j : Fin ν, w j * K i j) := by
      simp_rw [emResponsibility_def]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(hw0 j).ne', hden.ne']
    simp only [smul_eq_mul] at hconc; rwa [hsum_eq, Real.log_div hnum.ne' hden.ne'] at hconc
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hjensen i
  rw [Finset.sum_sub_distrib] at hsum_i; refine le_trans (le_of_eq ?_) hsum_i
  rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, emStep_apply, mul_inv_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

/-- Monotonicity of log-likelihood under a single EM step: `ℓ(w) ≤ ℓ(emStep K w)`. -/
theorem logLik_emStep_ge {n ν : ℕ} (hn : 0 < n) (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w : Fin ν → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) :
    ∑ i : Fin n, Real.log (∑ j : Fin ν, w j * K i j) ≤
      ∑ i : Fin n, Real.log (∑ j : Fin ν, emStep K w j * K i j) := by
  have hw' := emStep_pos_and_sum_one hn hν hK hw0
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ sub_le_mul_log_div (hw0 j) (hw'.1 j)
  simp only [Finset.sum_sub_distrib, hw'.2, hw1, sub_self] at hsum
  linarith [logLik_emStep_sub_ge_kl hn hν hK hw0, mul_nonneg (Nat.cast_nonneg n) hsum]

/-- Strict log-likelihood increase whenever `emStep K w ≠ w`. -/
theorem logLik_lt_logLik_emStep {n ν : ℕ} (hn : 0 < n) (hν : 0 < ν) {K : Fin n → Fin ν → ℝ}
    (hK : ∀ i j, 0 < K i j) {w : Fin ν → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hne : emStep K w ≠ w) : ∑ i : Fin n, Real.log (∑ j : Fin ν, w j * K i j) <
      ∑ i : Fin n, Real.log (∑ j : Fin ν, emStep K w j * K i j) := by
  have hw' := emStep_pos_and_sum_one hn hν hK hw0
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, emStep K w j₀ ≠ w j₀ := by by_contra! h; exact hne (funext h)
  have hsum := Finset.sum_lt_sum (fun j _ ↦ sub_le_mul_log_div (hw0 j) (hw'.1 j))
    ⟨j₀, Finset.mem_univ j₀, sub_lt_mul_log_div (hw0 j₀) (hw'.1 j₀) hj₀⟩
  simp only [Finset.sum_sub_distrib, hw'.2, hw1, sub_self] at hsum
  linarith [logLik_emStep_sub_ge_kl hn hν hK hw0, mul_pos (Nat.cast_pos.mpr hn) hsum]

/-- Preservation of positivity and simplex normalization under `laplaceEMStep`. -/
theorem laplaceEMStep_pos_and_sum_one {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w : Fin (projNu a X) → ℝ} (hw : ∀ j, 0 < w j) :
    (∀ j, 0 < laplaceEMStep a b X w j) ∧ ∑ j, laplaceEMStep a b X w j = 1 :=
  emStep_pos_and_sum_one hn (projNu_pos hn a X) (laplaceLikMatrix_pos hb X) hw

/-- Preservation of positivity and simplex normalization under `laplaceEMIter`. -/
theorem laplaceEMIter_pos_and_sum_one {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w₀ : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1)
    (t : ℕ) : (∀ j, 0 < laplaceEMIter a b X w₀ t j) ∧ ∑ j, laplaceEMIter a b X w₀ t j = 1 :=
  emIter_pos_and_sum_one hn (projNu_pos hn a X) (laplaceLikMatrix_pos hb X) hw0 hw1 t

/-- Every `laplaceEMIter` iterate lies in `simplexSet (projNu a X)`. -/
theorem laplaceEMIter_mem_simplexSet {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w₀ : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1)
    (t : ℕ) : laplaceEMIter a b X w₀ t ∈ simplexSet (projNu a X) :=
  have h := laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 t; ⟨fun j ↦ (h.1 j).le, h.2⟩

/-- Monotonicity of `reducedLogLik` along `laplaceEMStep`. -/
theorem reducedLogLik_laplaceEMStep_ge {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) :
    reducedLogLik a b X w ≤ reducedLogLik a b X (laplaceEMStep a b X w) :=
  logLik_emStep_ge hn (projNu_pos hn a X) (laplaceLikMatrix_pos hb X) hw0 hw1

/-- Strict increase of `reducedLogLik` when `laplaceEMStep a b X w ≠ w`. -/
theorem reducedLogLik_lt_laplaceEMStep {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hne : laplaceEMStep a b X w ≠ w) :
    reducedLogLik a b X w < reducedLogLik a b X (laplaceEMStep a b X w) :=
  logLik_lt_logLik_emStep hn (projNu_pos hn a X) (laplaceLikMatrix_pos hb X) hw0 hw1 hne

/-- Monotonicity of `t ↦ reducedLogLik a b X (laplaceEMIter a b X w₀ t)`. -/
theorem monotone_reducedLogLik_laplaceEMIter {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w₀ : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) :
    Monotone (fun t : ℕ ↦ reducedLogLik a b X (laplaceEMIter a b X w₀ t)) :=
  monotone_nat_of_le_succ fun t ↦ have ht := laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 t
    reducedLogLik_laplaceEMStep_ge hn a hb X ht.1 ht.2

/-- Upper bound `reducedLogLik a b X w ≤ n * Real.log ((2 * b)⁻¹)` for `w ∈ simplexSet`. -/
theorem reducedLogLik_le_mul_log {n : ℕ} (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    {w : Fin (projNu a X) → ℝ} (hw : w ∈ simplexSet (projNu a X)) :
    reducedLogLik a b X w ≤ (n : ℝ) * Real.log ((2 * b)⁻¹) := by
  rw [reducedLogLik_def]
  refine (Finset.sum_le_sum fun i _ ↦ Real.log_le_log (sum_mul_laplaceLikMatrix_pos hb X hw i)
    ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (laplaceKernel_le hb _)
      (hw.1 j)).trans_eq (by rw [← Finset.sum_mul, hw.2, one_mul]))).trans_eq ?_
  simp [nsmul_eq_mul]

/-- Finite termination of the EM stopping criterion `|ℓ_n(w^{(t+1)}) - ℓ_n(w^{(t)})| < Δ`. -/
theorem exists_laplaceEMIter_halt {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1)
    {Δ : ℝ} (hΔ : 0 < Δ) : ∃ t : ℕ, |reducedLogLik a b X (laplaceEMIter a b X w₀ (t + 1)) -
      reducedLogLik a b X (laplaceEMIter a b X w₀ t)| < Δ := by
  by_contra! hge; have hmono := monotone_reducedLogLik_laplaceEMIter hn a hb X hw0 hw1
  have hgrow : ∀ t : ℕ, reducedLogLik a b X w₀ + (t : ℝ) * Δ ≤
      reducedLogLik a b X (laplaceEMIter a b X w₀ t) := fun t ↦ by
    induction t with | zero => simp | succ t ih =>
      have ht := hge t
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ t)))] at ht; push_cast; linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (((n : ℝ) * Real.log ((2 * b)⁻¹) - reducedLogLik a b X w₀) / Δ)
  linarith [(div_lt_iff₀ hΔ).mp hT, hgrow T,
    reducedLogLik_le_mul_log a hb X (laplaceEMIter_mem_simplexSet hn a hb X hw0 hw1 T)]

/-- First positive iteration index `T ≥ 1` where `|ℓ_n(w^{(T)}) - ℓ_n(w^{(T - 1)})| < Δ`
(Algorithm 1). -/
def emHaltIndex {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) {Δ : ℝ}
    (hΔ : 0 < Δ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_laplaceEMIter_halt hn a hb X w₀ hw0 hw1 hΔ) + 1

/-- `1 ≤ emHaltIndex`. -/
theorem one_le_emHaltIndex {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) {Δ : ℝ}
    (hΔ : 0 < Δ) : 1 ≤ emHaltIndex hn a hb X w₀ hw0 hw1 hΔ := Nat.le_add_left 1 _

/-- Halting specification at `T = emHaltIndex`: `|ℓ_n(w^{(T)}) - ℓ_n(w^{(T - 1)})| < Δ`. -/
theorem emHaltIndex_spec {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) {Δ : ℝ}
    (hΔ : 0 < Δ) : let T := emHaltIndex hn a hb X w₀ hw0 hw1 hΔ
    |reducedLogLik a b X (laplaceEMIter a b X w₀ T) -
      reducedLogLik a b X (laplaceEMIter a b X w₀ (T - 1))| < Δ := by
  simpa only [emHaltIndex, Nat.add_sub_cancel] using
    @Nat.find_spec _ (Classical.decPred _) (exists_laplaceEMIter_halt hn a hb X w₀ hw0 hw1 hΔ)

/-- Minimality of `emHaltIndex`: for `1 ≤ k < T`, the increment is at least `Δ`. -/
theorem emHaltIndex_minimal {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) {Δ : ℝ}
    (hΔ : 0 < Δ) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k < emHaltIndex hn a hb X w₀ hw0 hw1 hΔ) :
    Δ ≤ |reducedLogLik a b X (laplaceEMIter a b X w₀ k) -
      reducedLogLik a b X (laplaceEMIter a b X w₀ (k - 1))| := by
  simpa only [Nat.sub_add_cancel hk1] using not_lt.mp (@Nat.find_min _ (Classical.decPred _)
    (exists_laplaceEMIter_halt hn a hb X w₀ hw0 hw1 hΔ) (k - 1)
    (by dsimp only [emHaltIndex] at hkT; omega))

/-- Discrete mixture distribution returned upon termination of Algorithm 1. -/
def laplaceEMOutput {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (X : Fin n → ℝ)
    (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) {Δ : ℝ}
    (hΔ : 0 < Δ) : MeasureTheory.WassersteinIcc 1 (-a) a :=
  let T := emHaltIndex hn a hb X w₀ hw0 hw1 hΔ
  let hT := laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 T
  finsetMixture (distinctProj ha X) (laplaceEMIter a b X w₀ T) (fun j ↦ (hT.1 j).le) hT.2

/-- Log-likelihood improvement from initialization `w₀` to `laplaceEMOutput`. -/
theorem reducedLogLik_le_laplaceLogLik_laplaceEMOutput {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (X : Fin n → ℝ) (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j)
    (hw1 : ∑ j, w₀ j = 1) {Δ : ℝ} (hΔ : 0 < Δ) :
    reducedLogLik a b X w₀ ≤ laplaceLogLik b X (laplaceEMOutput hn ha hb X w₀ hw0 hw1 hΔ) := by
  rw [laplaceEMOutput, ← reducedLogLik_eq_laplaceLogLik ha X]
  exact monotone_reducedLogLik_laplaceEMIter hn a hb X hw0 hw1 (Nat.zero_le _)

private lemma npmle_eq_finsetMixture_of_isMaxOn {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (X : Fin n → ℝ) {w : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (hmax : IsMaxOn (reducedLogLik a b X) (simplexSet (projNu a X)) w) :
    finsetMixture (distinctProj ha X) w hw0 hw1 = npmle hn ha hb X := by
  refine npmle_eq_of_isNPMLE hn ha hb ?_; rw [isNPMLE_iff]; intro g'
  obtain ⟨w', hw'0, hw'1, hg'⟩ :=
    eq_finsetMixture_distinctProj_of_isNPMLE hn ha hb (isNPMLE_npmle hn ha hb X)
  refine ((isNPMLE_iff _ _ _).mp (isNPMLE_npmle hn ha hb X) g').trans ?_
  rw [hg', ← reducedLogLik_eq_laplaceLogLik ha X w' hw'0 hw'1,
    ← reducedLogLik_eq_laplaceLogLik ha X w hw0 hw1]; exact hmax ⟨hw'0, hw'1⟩

/-- Any strictly positive EM fixed point `laplaceEMStep a b X w = w` is the unique global maximizer
of `reducedLogLik a b X` on `simplexSet (projNu a X)`. -/
theorem emFixedPoint_isMaxOn {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ)
    {w : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hfix : laplaceEMStep a b X w = w) :
    IsMaxOn (reducedLogLik a b X) (simplexSet (projNu a X)) w := by
  let S := laplaceLikMatrix a b X; let p : Fin n → ℝ := fun i ↦ ∑ k, w k * S i k
  have hp_pos : ∀ i, 0 < p i := fun i ↦
    sum_mul_laplaceLikMatrix_pos hb X ⟨fun j ↦ (hw0 j).le, hw1⟩ i
  have hcol : ∀ j, ∑ i : Fin n, S i j / p i = (n : ℝ) := fun j ↦ by
    have hmul : (n : ℝ)⁻¹ * (w j * ∑ i : Fin n, S i j / p i) = w j := by
      have hfix_j : (n : ℝ)⁻¹ * ∑ i : Fin n, w j * S i j / p i = w j := congrFun hfix j
      simpa only [Finset.mul_sum, mul_div_assoc] using hfix_j
    exact mul_left_cancel₀ (hw0 j).ne'
      (((inv_mul_eq_iff_eq_mul₀ (Nat.cast_pos.mpr hn).ne').mp hmul).trans (mul_comm _ _))
  intro w' hw'; let p' : Fin n → ℝ := fun i ↦ ∑ j, w' j * S i j
  have hp'_pos : ∀ i, 0 < p' i := fun i ↦ sum_mul_laplaceLikMatrix_pos hb X hw' i
  have hsum_ratio : ∑ i : Fin n, p' i / p i = (n : ℝ) := by
    simp_rw [p', Finset.sum_div, mul_div_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hw'.2, one_mul]
  have hsum_log : ∑ i, (Real.log (p' i) - Real.log (p i)) ≤ ∑ i, (p' i / p i - 1) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← Real.log_div (hp'_pos i).ne' (hp_pos i).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hp'_pos i) (hp_pos i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_ratio, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, sub_self] at hsum_log
  change ∑ i, Real.log (p' i) ≤ ∑ i, Real.log (p i); linarith

/-- Any strictly positive EM fixed point induces the canonical `npmle`. -/
theorem emFixedPoint_eq_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (X : Fin n → ℝ) {w : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hfix : laplaceEMStep a b X w = w) :
    finsetMixture (distinctProj ha X) w (fun j ↦ (hw0 j).le) hw1 = npmle hn ha hb X :=
  npmle_eq_finsetMixture_of_isMaxOn hn ha hb X (fun j ↦ (hw0 j).le) hw1
    (emFixedPoint_isMaxOn hn a hb X hw0 hw1 hfix)

private lemma hasDerivAt_reducedLogLik_unit {n ν : ℕ} (K : Fin n → Fin ν → ℝ)
    (w v : Fin ν → ℝ) (hw : ∀ i : Fin n, 0 < ∑ j, w j * K i j) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, Real.log (∑ j, ((1 - t) • w + t • v) j * K i j))
      (∑ i : Fin n, (∑ j, v j * K i j) / (∑ j, w j * K i j) - (n : ℝ)) 0 := by
  let p : Fin n → ℝ := fun i ↦ ∑ j, w j * K i j; let q : Fin n → ℝ := fun i ↦ ∑ j, v j * K i j
  rw [show (fun t : ℝ ↦ ∑ i : Fin n, Real.log (∑ j, ((1 - t) • w + t • v) j * K i j)) =
      fun t : ℝ ↦ ∑ i : Fin n, Real.log ((1 - t) * p i + t * q i) from funext fun t ↦
    Finset.sum_congr rfl fun i _ ↦ congrArg Real.log <| by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, p, q]]
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t ↦ Real.log ((1 - t) * p i + t * q i)) (q i / p i - 1) 0 := fun i ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * p i) (-p i) 0 := by
      simpa using ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id 0)).mul_const (p i)
    have hl : HasDerivAt (fun t : ℝ ↦ (1 - t) * p i + t * q i) (q i - p i) 0 := by
      convert h1.fun_add (by simpa using (hasDerivAt_id 0).mul_const (q i)) using 1; ring
    have hval : (1 - (0 : ℝ)) * p i + (0 : ℝ) * q i = p i := by ring
    convert hl.log (by rw [hval]; exact (hw i).ne') using 1; rw [hval, sub_div, div_self (hw i).ne']
  convert HasDerivAt.fun_sum fun i _ ↦ hterm i using 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma deriv_nonpos_of_isMaxOn_Icc {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0) : d ≤ 0 := by
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun _ ↦ ne_of_gt (by positivity)⟩
  have hten : Filter.Tendsto (fun k : ℕ ↦ (f (1 / ((k : ℝ) + 1)) - f 0) / (1 / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 d) := ((hasDerivAt_iff_tendsto_slope.mp hf).comp ht0).congr fun k ↦ by
    simp [Function.comp_apply, slope_def_field]
  refine le_of_tendsto hten (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ ⟨hk_pos.le,
    (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩)) hk_pos.le

private lemma kkt_reducedLogLik_isMaxOn {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {wHat : Fin (projNu a X) → ℝ} (hwHat_mem : wHat ∈ simplexSet (projNu a X))
    (hwHat_max : IsMaxOn (reducedLogLik a b X) (simplexSet (projNu a X)) wHat) :
    ∀ j : Fin (projNu a X), 0 < wHat j → (n : ℝ)⁻¹ * ∑ i : Fin n,
      laplaceLikMatrix a b X i j / ∑ k, wHat k * laplaceLikMatrix a b X i k = 1 := by
  classical
  let S := laplaceLikMatrix a b X; let p : Fin n → ℝ := fun i ↦ ∑ k, wHat k * S i k
  have hp_pos : ∀ i, 0 < p i := fun i ↦ sum_mul_laplaceLikMatrix_pos hb X hwHat_mem i
  have hle : ∀ j, (n : ℝ)⁻¹ * ∑ i : Fin n, S i j / p i ≤ 1 := fun j ↦ by
    let e_j : Fin (projNu a X) → ℝ := Pi.single j 1
    have he_mem : e_j ∈ simplexSet (projNu a X) :=
      ⟨fun k ↦ by by_cases hk : k = j <;> simp [e_j, hk], by simp [e_j]⟩
    have hd := deriv_nonpos_of_isMaxOn_Icc (hasDerivAt_reducedLogLik_unit S wHat e_j hp_pos) (by
      simpa [reducedLogLik_def, S] using fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ hwHat_max
        ((convex_simplexSet _) hwHat_mem he_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)))
    have hq_i : ∀ i, ∑ k, e_j k * S i k = S i j := fun i ↦ by simp [e_j, Pi.single_apply]
    simp_rw [hq_i] at hd; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')
  intro j hj_pos
  have h1 : ∑ k : Fin (projNu a X), wHat k * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i k / p i) = 1 := by
    calc ∑ k : Fin (projNu a X), wHat k * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i k / p i)
        = (n : ℝ)⁻¹ * ∑ k : Fin (projNu a X), ∑ i : Fin n, wHat k * S i k / p i := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin (projNu a X), wHat k * S i k) / p i := by
          rw [Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_div])
      _ = (n : ℝ)⁻¹ * (n : ℝ) := by
          simp_rw [show ∀ i : Fin n, (∑ k : Fin (projNu a X), wHat k * S i k) / p i = 1 from
            fun i ↦ div_self (hp_pos i).ne', Finset.sum_const, Finset.card_fin]
          simp [nsmul_eq_mul]
      _ = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne'
  have hsum0 : ∑ k, wHat k * (1 - (n : ℝ)⁻¹ * ∑ i : Fin n, S i k / p i) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwHat_mem.2, h1, sub_self]
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (hwHat_mem.1 k) (sub_nonneg.mpr (hle k))).mp hsum0 j (Finset.mem_univ j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_left hj_pos.ne')).symm

/-- Csiszár–Tusnády KL descent and `O(1/t)` log-likelihood gap bound for `laplaceEMIter`. -/
theorem reducedLogLik_max_sub_laplaceEMIter_le {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (X : Fin n → ℝ) {w₀ : Fin (projNu a X) → ℝ} (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1)
    {wHat : Fin (projNu a X) → ℝ} (hwHat_mem : wHat ∈ simplexSet (projNu a X))
    (hwHat_max : IsMaxOn (reducedLogLik a b X) (simplexSet (projNu a X)) wHat)
    {t : ℕ} (ht : 0 < t) :
    0 ≤ reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ t) ∧
      reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ t) ≤
        (n : ℝ) * (∑ j : Fin (projNu a X), wHat j * Real.log (wHat j / w₀ j)) / (t : ℝ) := by
  let S := laplaceLikMatrix a b X
  let kl : (Fin (projNu a X) → ℝ) → ℝ := fun w ↦ ∑ j, wHat j * Real.log (wHat j / w j)
  have hkl_nonneg : ∀ w : Fin (projNu a X) → ℝ, (∀ j, 0 < w j) → ∑ j, w j = 1 → 0 ≤ kl w :=
    fun w hw_pos hw_sum ↦ by
      have hsum : ∑ j, (wHat j - w j) ≤ kl w := Finset.sum_le_sum fun j _ ↦
        (hwHat_mem.1 j).eq_or_lt.elim (fun hj0 ↦ by rw [← hj0]; linarith [hw_pos j])
          fun hj_pos ↦ sub_le_mul_log_div (hw_pos j) hj_pos
      rwa [Finset.sum_sub_distrib, hwHat_mem.2, hw_sum, sub_self] at hsum
  have hkkt := kkt_reducedLogLik_isMaxOn hn a hb X hwHat_mem hwHat_max
  have hstep_kl : ∀ s : ℕ,
      (n : ℝ)⁻¹ * (reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ s)) ≤
        kl (laplaceEMIter a b X w₀ s) - kl (laplaceEMIter a b X w₀ (s + 1)) := fun s ↦ by
    let ws := laplaceEMIter a b X w₀ s; let ws1 := laplaceEMIter a b X w₀ (s + 1)
    have hws := laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 s
    have hws1 := laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 (s + 1)
    have hdiff_kl : kl ws - kl ws1 = ∑ j, wHat j * Real.log (ws1 j / ws j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦
        (hwHat_mem.1 j).eq_or_lt.elim (fun hj0 ↦ by simp [← hj0]) fun hj_pos ↦ by
          rw [Real.log_div hj_pos.ne' (hws.1 j).ne', Real.log_div hj_pos.ne' (hws1.1 j).ne',
            Real.log_div (hws1.1 j).ne' (hws.1 j).ne']; ring
    rw [hdiff_kl]; let pHat : Fin n → ℝ := fun i ↦ ∑ k, wHat k * S i k
    let ps : Fin n → ℝ := fun i ↦ ∑ k, ws k * S i k
    have hpHat_pos : ∀ i, 0 < pHat i := fun i ↦ sum_mul_laplaceLikMatrix_pos hb X hwHat_mem i
    have hps_pos : ∀ i, 0 < ps i :=
      fun i ↦ sum_mul_laplaceLikMatrix_pos hb X ⟨fun j ↦ (hws.1 j).le, hws.2⟩ i
    have hterm_j : ∀ j, wHat j * ((n : ℝ)⁻¹ * ∑ i : Fin n, (S i j / pHat i) *
        Real.log (pHat i / ps i)) ≤ wHat j * Real.log (ws1 j / ws j) := fun j ↦ by
      rcases (hwHat_mem.1 j).eq_or_lt with hj0 | hj_pos; · simp [← hj0]
      refine mul_le_mul_of_nonneg_left ?_ hj_pos.le
      have hconc := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
        (w := fun i ↦ (n : ℝ)⁻¹ * (S i j / pHat i)) (p := fun i ↦ pHat i / ps i)
        (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (div_nonneg (laplaceLikMatrix_pos hb X i j).le (hpHat_pos i).le))
        (by simpa only [← Finset.mul_sum] using hkkt j hj_pos)
        (fun i _ ↦ div_pos (hpHat_pos i) (hps_pos i))
      have hsum_eq : ∑ i : Fin n, ((n : ℝ)⁻¹ * (S i j / pHat i)) * (pHat i / ps i) =
          ws1 j / ws j := by
        change _ = laplaceEMStep a b X ws j / ws j
        rw [laplaceEMStep_apply, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((n : ℝ)⁻¹ * (S i j / pHat i)) * (pHat i / ps i) =
          (n : ℝ)⁻¹ * (ws j * S i j / ps i) / ws j
        have hws_j : ws j ≠ 0 := (hws.1 j).ne'
        field_simp [(hpHat_pos i).ne', hws_j, (hps_pos i).ne', (Nat.cast_pos.mpr hn).ne']
      simp only [smul_eq_mul, hsum_eq] at hconc; simpa only [Finset.mul_sum, mul_assoc] using hconc
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ ↦ hterm_j j)
    calc (n : ℝ)⁻¹ * (reducedLogLik a b X wHat - reducedLogLik a b X ws)
        = (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.log (pHat i) - Real.log (ps i)) := by
          rw [Finset.sum_sub_distrib]; rfl
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((∑ j : Fin (projNu a X), wHat j * S i j) / pHat i) * Real.log (pHat i / ps i) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change _ = (pHat i / pHat i) * Real.log (pHat i / ps i)
          rw [div_self (hpHat_pos i).ne', one_mul, Real.log_div (hpHat_pos i).ne' (hps_pos i).ne']
      _ = (n : ℝ)⁻¹ * ∑ j : Fin (projNu a X), ∑ i : Fin n,
            wHat j * S i j / pHat i * Real.log (pHat i / ps i) := by
          rw [Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_div, Finset.sum_mul])
      _ = ∑ j : Fin (projNu a X),
            wHat j * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i j / pHat i * Real.log (pHat i / ps i)) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
  have htele : (n : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
      (reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ s)) ≤ kl w₀ := by
    rw [Finset.mul_sum]; have hwt := laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 t
    linarith [hkl_nonneg _ hwt.1 hwt.2, (Finset.sum_le_sum fun s _ ↦ hstep_kl s).trans_eq
      (by simpa only [laplaceEMIter_zero] using
        Finset.sum_range_sub' (fun s ↦ kl (laplaceEMIter a b X w₀ s)) t)]
  have hgap_t : (t : ℝ) * (reducedLogLik a b X wHat -
      reducedLogLik a b X (laplaceEMIter a b X w₀ t)) ≤ ∑ s ∈ Finset.range t,
        (reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ s)) := by
    have hsum_ge : ∑ _s ∈ Finset.range t,
          (reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ t)) ≤
        ∑ s ∈ Finset.range t,
          (reducedLogLik a b X wHat - reducedLogLik a b X (laplaceEMIter a b X w₀ s)) :=
      Finset.sum_le_sum fun s hs ↦ sub_le_sub_left
        (monotone_reducedLogLik_laplaceEMIter hn a hb X hw0 hw1 (Finset.mem_range.mp hs).le) _
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_ge
  refine ⟨sub_nonneg.mpr (hwHat_max (laplaceEMIter_mem_simplexSet hn a hb X hw0 hw1 t)), ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [le_div_iff₀ ht_pos, mul_comm _ (t : ℝ)]
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hgap_t (inv_nonneg.mpr hn_pos.le)).trans htele) hn_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h

/-- Global convergence of `laplaceEMIter a b X w₀ t` to `npmle` (Algorithm 1). -/
theorem tendsto_laplaceEMIter_npmle {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (X : Fin n → ℝ) (w₀ : Fin (projNu a X) → ℝ) (hw0 : ∀ j, 0 < w₀ j) (hw1 : ∑ j, w₀ j = 1) :
    Filter.Tendsto (fun t : ℕ ↦ finsetMixture (distinctProj ha X) (laplaceEMIter a b X w₀ t)
        (fun j ↦ ((laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 t).1 j).le)
        (laplaceEMIter_pos_and_sum_one hn a hb X hw0 hw1 t).2)
      Filter.atTop (𝓝 (npmle hn ha hb X)) := by
  obtain ⟨wHat, ⟨hwHat_mem, hwHat_max⟩, _⟩ := existsUnique_reducedLogLik_isMaxOn hn a hb X
  have hlog_tend : Filter.Tendsto (fun t ↦ reducedLogLik a b X (laplaceEMIter a b X w₀ t))
      Filter.atTop (𝓝 (reducedLogLik a b X wHat)) := by
    let C : ℝ := (n : ℝ) * ∑ j : Fin (projNu a X), wHat j * Real.log (wHat j / w₀ j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using (tendsto_const_nhds (x := reducedLogLik a b X wHat)).sub
          ((tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))))
      tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun t ↦
        hwHat_max (laplaceEMIter_mem_simplexSet hn a hb X hw0 hw1 t))
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    linarith [(reducedLogLik_max_sub_laplaceEMIter_le hn a hb X hw0 hw1 hwHat_mem hwHat_max ht).2]
  have hw_tend : Filter.Tendsto (laplaceEMIter a b X w₀) Filter.atTop (𝓝 wHat) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨wStar, hwStar_mem, ms, hms_mono, hms_tend⟩ := (isCompact_simplexSet _).tendsto_subseq
      fun k ↦ laplaceEMIter_mem_simplexSet hn a hb X hw0 hw1 (ns k)
    have hlog_eq := tendsto_nhds_unique (((continuousOn_reducedLogLik a hb X).continuousWithinAt
      hwStar_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hms_tend
        (Filter.Eventually.of_forall fun m ↦
          laplaceEMIter_mem_simplexSet hn a hb X hw0 hw1 (ns (ms m)))))
      (hlog_tend.comp (hns.comp hms_mono.tendsto_atTop))
    exact ⟨ms, ((strictConcaveOn_reducedLogLik hn a hb X).eq_of_isMaxOn
      (fun w hw ↦ (hwHat_max hw).trans_eq hlog_eq.symm) hwHat_max hwStar_mem hwHat_mem) ▸ hms_tend⟩
  rw [← npmle_eq_finsetMixture_of_isMaxOn hn ha hb X hwHat_mem.1 hwHat_mem.2 hwHat_max,
    tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ dist_nonneg)
    fun t ↦ by
      simpa only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero, add_zero] using
        dist_finsetMixture_le (distinctProj ha X) (distinctProj ha X)
          (laplaceEMIter a b X w₀ t) wHat _ _ hwHat_mem.1 hwHat_mem.2
  simpa only [Function.comp_apply, sub_self, abs_zero, Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).continuousAt.tendsto.comp hw_tend).sub_const (wHat j)).abs).const_mul
      (2 * a)

end EMAlgorithm

end Papers.arxiv_2608_25997
