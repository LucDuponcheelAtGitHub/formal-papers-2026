module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suhan Zhong, Jinling Zhou, Jiawang Nie, and Xindong Tang, "Sparse Copositive Polynomial
Optimization", arXiv:2604.00180 (v1), https://arxiv.org/abs/2604.00180. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import «Papers».arxiv_2604_00180.Problem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Cop-SOS Convexity and Exactness of Sparse Moment–SOS Relaxations

Formalizes Sections 4 and 5 (Example 5.2 and tensor copositivity) of Zhong–Zhou–Nie–Tang,
*Sparse Copositive Polynomial Optimization* (`arXiv:2604.00180v1`) under standard Lean axioms:

1. **Convex sparse copositive KKT & polynomial decomposition (Theorem 4.1)**:
   `SparseCopositiveProblem.IsKKTPoint`, `exists_kkt_of_isMinimizer`,
   `exists_kkt_and_poly_decomp_of_convexOn_of_isMinimizer`.
2. **Cop-SOS-concave polynomials & moment Jensen inequality (Definition 4.2, Lemma 4.3)**:
   `IsCopSOSConcave`, `isCopSOSConvex_eval_projVec_le_subRiesz`.
3. **Exactness under cop-SOS convexity (Theorem 4.4)**:
   `isMomentTight_and_isMinimizer_of_copSOSConvex`,
   `sosOptVal_eq_momentOptVal_of_isStrictlyFeasible`,
   `isSOSTight_and_mem_sparseQMod_initOrder_of_copSOSConvex`.
4. **Example 5.2 & copositive tensors**: `example52Problem`, `example52_isCopSOSConvex`,
   `IsCopositiveForm`, `tensorPoly`, `IsCopositiveTensor`, `simplexProblem`,
   `isCopositiveForm_iff_simplexProblem_optVal_nonneg`.

## Main declarations

- `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsKKTPoint`,
  `Papers.arxiv_2604_00180.exists_kkt_of_isMinimizer`,
  `Papers.arxiv_2604_00180.exists_kkt_and_poly_decomp_of_convexOn_of_isMinimizer`,
  `Papers.arxiv_2604_00180.IsCopSOSConcave`,
  `Papers.arxiv_2604_00180.isCopSOSConvex_eval_projVec_le_subRiesz`,
  `Papers.arxiv_2604_00180.isMomentTight_and_isMinimizer_of_copSOSConvex`,
  `Papers.arxiv_2604_00180.sosOptVal_eq_momentOptVal_of_isStrictlyFeasible`,
  `Papers.arxiv_2604_00180.isSOSTight_and_mem_sparseQMod_initOrder_of_copSOSConvex`,
  `Papers.arxiv_2604_00180.example52Problem`, `Papers.arxiv_2604_00180.example52_isCopSOSConvex`,
  `Papers.arxiv_2604_00180.IsCopositiveForm`, `Papers.arxiv_2604_00180.tensorPoly`,
  `Papers.arxiv_2604_00180.IsCopositiveTensor`, `Papers.arxiv_2604_00180.simplexProblem`,
  `Papers.arxiv_2604_00180.isCopositiveForm_iff_simplexProblem_optVal_nonneg`.

## Source correspondence

- Sec. 4 (Theorem 4.1, Eqs. (4.1)–(4.2)):
  `SparseCopositiveProblem.IsKKTPoint`, `exists_kkt_of_isMinimizer`,
  `exists_kkt_and_poly_decomp_of_convexOn_of_isMinimizer`.
- Sec. 4 (Definition 4.2, Lemma 4.3): `IsCopSOSConcave`,
  `isCopSOSConvex_eval_projVec_le_subRiesz`.
- Sec. 4 (Theorem 4.4): `isMomentTight_and_isMinimizer_of_copSOSConvex`,
  `sosOptVal_eq_momentOptVal_of_isStrictlyFeasible`,
  `isSOSTight_and_mem_sparseQMod_initOrder_of_copSOSConvex`.
- Sec. 5 (Example 5.2, Eqs. (5.2)–(5.4)): `example52Problem`,
  `example52_isCopSOSConvex`, `IsCopositiveForm`, `tensorPoly`, `IsCopositiveTensor`,
  `simplexProblem`, `isCopositiveForm_iff_simplexProblem_optVal_nonneg`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2604_00180

/-! ### 1. KKT Optimality and Sparse Convex Decomposition (Theorem 4.1) -/

namespace SparseCopositiveProblem

/-- Karush–Kuhn–Tucker optimality conditions (Eq. (4.1)) at `u : Fin n → ℝ` with Lagrange
multipliers `(λ, μ, η) ∈ ℝ^{m₁} × ℝ_+^{m₂} × ℝ_+^n`. -/
def IsKKTPoint {n m m₁ m₂ : ℕ} (P : SparseCopositiveProblem n m m₁ m₂)
    (u : Fin n → ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) (eta : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, eval u (pderiv j P.objective) = (P.Aᵀ *ᵥ lam + P.Cᵀ *ᵥ mu + eta) j) ∧
    ((∀ r, 0 ≤ mu r) ∧ (∀ r, mu r * ((P.C *ᵥ u) r - P.d r) = 0)) ∧
    ((∀ j, 0 ≤ eta j) ∧ (∀ j, eta j * u j = 0))

/-- Definitional formula for `SparseCopositiveProblem.IsKKTPoint`. -/
theorem isKKTPoint_def {n m m₁ m₂ : ℕ} (P : SparseCopositiveProblem n m m₁ m₂)
    (u : Fin n → ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) (eta : Fin n → ℝ) :
    P.IsKKTPoint u lam mu eta =
      ((∀ j : Fin n, eval u (pderiv j P.objective) = (P.Aᵀ *ᵥ lam + P.Cᵀ *ᵥ mu + eta) j) ∧
        ((∀ r, 0 ≤ mu r) ∧ (∀ r, mu r * ((P.C *ᵥ u) r - P.d r) = 0)) ∧
        ((∀ j, 0 ≤ eta j) ∧ (∀ j, eta j * u j = 0))) := by rfl

@[grind =] theorem isKKTPoint_iff {n m m₁ m₂ : ℕ} {P : SparseCopositiveProblem n m m₁ m₂}
    {u : Fin n → ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} {eta : Fin n → ℝ} :
    P.IsKKTPoint u lam mu eta ↔
      (∀ j : Fin n, eval u (pderiv j P.objective) = (P.Aᵀ *ᵥ lam + P.Cᵀ *ᵥ mu + eta) j) ∧
        ((∀ r, 0 ≤ mu r) ∧ (∀ r, mu r * ((P.C *ᵥ u) r - P.d r) = 0)) ∧
        ((∀ j, 0 ≤ eta j) ∧ (∀ j, eta j * u j = 0)) := Iff.rfl

end SparseCopositiveProblem

section ConvexKKT

private noncomputable def linePoly {σ : Type*} (u w : σ → ℝ) :
    MvPolynomial σ ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval fun j : σ ↦ Polynomial.C (u j) + Polynomial.X * Polynomial.C (w j)

private lemma linePoly_eval {σ : Type*} (u w : σ → ℝ) (p : MvPolynomial σ ℝ) (t : ℝ) :
    (linePoly u w p).eval t = eval (u + t • w) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [linePoly]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X p₁ j h₁ =>
    simp only [linePoly, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [h₁]

private lemma pderiv_X_ite {σ : Type*} [DecidableEq σ] (a j : σ) :
    pderiv a (X j : MvPolynomial σ ℝ) = if j = a then 1 else 0 := by
  by_cases h : j = a
  · subst h; simp
  · simp [pderiv_X_of_ne h, h]
private lemma derivative_linePoly {σ : Type*} [Fintype σ] (u w : σ → ℝ) (p : MvPolynomial σ ℝ) :
    Polynomial.derivative (linePoly u w p) =
      ∑ j : σ, linePoly u w (pderiv j p) * Polynomial.C (w j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [linePoly]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_mul, Finset.sum_add_distrib]
  | mul_X p₁ i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp,
      show Polynomial.derivative (linePoly u w (X i)) = Polynomial.C (w i) by simp [linePoly],
      Finset.sum_mul]
    simp_rw [fun j : σ ↦ show linePoly u w (pderiv j (p₁ * X i)) * Polynomial.C (w j) =
        linePoly u w (pderiv j p₁) * Polynomial.C (w j) * linePoly u w (X i) +
          (if i = j then linePoly u w p₁ * Polynomial.C (w j) else 0) by
      rw [pderiv_mul, pderiv_X_ite]; split_ifs <;> simp [map_add, map_mul] <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), add_comm]

private lemma directional_deriv_le_of_ray_le {σ : Type*} [Fintype σ] {u w : σ → ℝ}
    {p : MvPolynomial σ ℝ} {c t : ℝ} (ht : 0 < t)
    (hle : ∀ s ∈ Set.Ioo (0 : ℝ) t, eval (u + s • w) p ≤ eval u p + s * c) :
    ∑ j : σ, eval u (pderiv j p) * w j ≤ c := by
  let q : Polynomial ℝ := Polynomial.X * Polynomial.C c - linePoly u w p
  have hderiv0 : (Polynomial.derivative q).eval 0 = c - ∑ j : σ, eval u (pderiv j p) * w j := by
    change Polynomial.evalRingHom 0 (Polynomial.derivative q) = _
    simp only [q, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_zero, add_zero, one_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, derivative_linePoly, map_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (linePoly u w (pderiv j p) * Polynomial.C (w j)).eval 0 = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, linePoly_eval, zero_smul, add_zero]
  obtain ⟨q₁, hq₁⟩ : Polynomial.X ∣ q - Polynomial.C (q.eval 0) :=
    Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self])
  have hq_eq : q = Polynomial.C (q.eval 0) + Polynomial.X * q₁ := eq_add_of_sub_eq' hq₁
  have hq1_0 : (Polynomial.derivative q).eval 0 = q₁.eval 0 := by
    rw [hq_eq, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero]
  have hlim : Filter.Tendsto (fun s : ℝ ↦ (q.eval s - q.eval 0) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Polynomial.derivative q).eval 0)) := by
    rw [hq1_0]
    refine Filter.Tendsto.congr' ?_ ((q₁.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hqs : q.eval s = q.eval 0 + s * q₁.eval s := by
      conv_lhs => rw [hq_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hqs, add_sub_cancel_left, mul_div_cancel_left₀ _ (ne_of_gt hs)]
  have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ (q.eval s - q.eval 0) / s := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT ht) fun s hs ↦ ?_
    have h0 : q.eval 0 = -eval u p := by simp [q, linePoly_eval]
    have hs_eq : q.eval s = s * c - eval (u + s • w) p := by simp [q, linePoly_eval]; ring
    change 0 ≤ (q.eval s - q.eval 0) / s
    rw [h0, hs_eq]; exact div_nonneg (by linarith [hle s hs]) hs.1.le
  linarith [ge_of_tendsto hlim hev]

private lemma exists_feasible_ray_of_tangent {n m m₁ m₂ : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} {u w : Fin n → ℝ} (hu : u ∈ P.feasibleSet)
    (hwA : P.A *ᵥ w = 0) (hwC : ∀ r, (P.C *ᵥ u) r = P.d r → 0 ≤ (P.C *ᵥ w) r)
    (hwu : ∀ j, u j = 0 → 0 ≤ w j) :
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, u + s • w ∈ P.feasibleSet := by
  classical
  let sC : Finset ℝ := (Finset.univ.filter fun r : Fin m₂ ↦ P.d r < (P.C *ᵥ u) r).image
    fun r ↦ ((P.C *ᵥ u) r - P.d r) / (|(P.C *ᵥ w) r| + 1)
  let su : Finset ℝ := (Finset.univ.filter fun j : Fin n ↦ 0 < u j).image
    fun j ↦ u j / (|w j| + 1)
  let S : Finset ℝ := insert 1 (sC ∪ su)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let t : ℝ := S.min' hS_ne
  have ht_pos : 0 < t := (Finset.lt_min'_iff S hS_ne).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hx' with hxC | hxu
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxC
        exact div_pos (sub_pos.mpr (Finset.mem_filter.mp hr).2) (by positivity)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxu
        exact div_pos (Finset.mem_filter.mp hj).2 (by positivity)
  refine ⟨t, ht_pos, fun s hs ↦ ?_⟩
  rw [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff] at hu ⊢
  refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu.1, hwA, smul_zero, add_zero]
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (hu.2.1 r) with hr_eq | hr_lt
    · have := hwC r hr_eq.symm; nlinarith [hs.1]
    · have hmem : ((P.C *ᵥ u) r - P.d r) / (|(P.C *ᵥ w) r| + 1) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lt⟩, rfl⟩))
      have hbd := (le_div_iff₀ (by positivity : 0 < |(P.C *ᵥ w) r| + 1)).mp
        (hs.2.trans (Finset.min'_le S _ hmem))
      have habs := mul_le_mul_of_nonneg_left (neg_abs_le ((P.C *ᵥ w) r)) hs.1
      nlinarith [abs_nonneg ((P.C *ᵥ w) r)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (hu.2.2 j) with hj_eq | hj_lt
    · have := hwu j hj_eq.symm; nlinarith [hs.1]
    · have hmem : u j / (|w j| + 1) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩, rfl⟩))
      have hbd := (le_div_iff₀ (by positivity : 0 < |w j| + 1)).mp
        (hs.2.trans (Finset.min'_le S _ hmem))
      have habs := mul_le_mul_of_nonneg_left (neg_abs_le (w j)) hs.1
      nlinarith [abs_nonneg (w j)]

/-- **KKT Necessity for Linearly Constrained Polynomial Optimization**: if `u` is a global
minimizer of `P`, then there exist multipliers `(λ, μ, η)` satisfying
`P.IsKKTPoint u lam mu eta`. -/
theorem exists_kkt_of_isMinimizer {n m m₁ m₂ : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} {u : Fin n → ℝ} (hu : P.IsMinimizer u) :
    ∃ (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) (eta : Fin n → ℝ),
      P.IsKKTPoint u lam mu eta := by
  classical
  let g : Fin n → ℝ := fun j ↦ eval u (pderiv j P.objective)
  let Row := Fin m₁ ⊕ Fin m₁ ⊕ {r : Fin m₂ // (P.C *ᵥ u) r = P.d r} ⊕ {j : Fin n // u j = 0}
  let M : Matrix Row (Fin n) ℝ := Matrix.of fun row j ↦ match row with
    | Sum.inl r => P.A r j
    | Sum.inr (Sum.inl r) => -P.A r j
    | Sum.inr (Sum.inr (Sum.inl r)) => -P.C r.1 j
    | Sum.inr (Sum.inr (Sum.inr k)) => if k.1 = j then -1 else 0
  have hhom : ∀ w : Fin n → ℝ, M *ᵥ w ≤ 0 → (-g) ⬝ᵥ w ≤ 0 := by
    intro w hw
    have hwA : P.A *ᵥ w = 0 := by
      ext r
      have h1 := hw (Sum.inl r); have h2 := hw (Sum.inr (Sum.inl r))
      change (∑ j, P.A r j * w j) ≤ 0 at h1; change (∑ j, -P.A r j * w j) ≤ 0 at h2
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      change (∑ j, P.A r j * w j) = 0; linarith
    have hwC : ∀ r, (P.C *ᵥ u) r = P.d r → 0 ≤ (P.C *ᵥ w) r := fun r hr ↦ by
      have h1 := hw (Sum.inr (Sum.inr (Sum.inl ⟨r, hr⟩)))
      change (∑ j, -P.C r j * w j) ≤ 0 at h1
      simp only [neg_mul, Finset.sum_neg_distrib] at h1
      change 0 ≤ ∑ j, P.C r j * w j; linarith
    have hwu : ∀ j, u j = 0 → 0 ≤ w j := fun j hj ↦ by
      have h1 := hw (Sum.inr (Sum.inr (Sum.inr ⟨j, hj⟩)))
      change (∑ k, (if j = k then (-1 : ℝ) else 0) * w k) ≤ 0 at h1
      rw [Finset.sum_eq_single j] at h1
      · simp only [↓reduceIte, neg_one_mul, neg_nonpos] at h1; exact h1
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hu_m := SparseCopositiveProblem.isMinimizer_iff.mp hu
    obtain ⟨t, ht, hray⟩ := exists_feasible_ray_of_tangent hu_m.1 hwA hwC hwu
    have hneg_le : ∑ j : Fin n, eval u (pderiv j (-P.objective)) * w j ≤ 0 :=
      directional_deriv_le_of_ray_le ht fun s hs ↦ by
        simp only [map_neg, mul_zero, add_zero, neg_le_neg_iff]
        exact hu_m.2 (u + s • w) (hray s ⟨hs.1.le, hs.2.le⟩)
    simpa only [dotProduct, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, neg_nonpos, g]
      using hneg_le
  obtain ⟨α, hα, hMα⟩ := (M.farkas_homogeneous (-g)).mpr hhom
  let lam : Fin m₁ → ℝ := fun r ↦ α (Sum.inr (Sum.inl r)) - α (Sum.inl r)
  let mu : Fin m₂ → ℝ :=
    fun r ↦ if h : (P.C *ᵥ u) r = P.d r then α (Sum.inr (Sum.inr (Sum.inl ⟨r, h⟩))) else 0
  let eta : Fin n → ℝ := fun j ↦ if h : u j = 0 then α (Sum.inr (Sum.inr (Sum.inr ⟨j, h⟩))) else 0
  refine ⟨lam, mu, eta, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro j
    have hj := congrFun hMα j
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply,
      Matrix.of_apply] at hj
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hj
    have hCsum : (∑ r : {r : Fin m₂ // (P.C *ᵥ u) r = P.d r},
        -P.C r.1 j * α (Sum.inr (Sum.inr (Sum.inl r)))) =
        -∑ r : Fin m₂, P.C r j * mu r := by
      have hfilt : (∑ r : Fin m₂, P.C r j * mu r) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m₂ ↦ (P.C *ᵥ u) r = P.d r), P.C r j * mu r := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [mu]; split_ifs <;> ring
      let s := Finset.univ.filter (fun r : Fin m₂ ↦ (P.C *ᵥ u) r = P.d r)
      rw [hfilt, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort s, ← Equiv.sum_comp
        ({ toFun r := ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
           invFun r := ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
           left_inv _ := rfl, right_inv _ := rfl } :
          {r : Fin m₂ // (P.C *ᵥ u) r = P.d r} ≃ s)]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [mu, Equiv.coe_fn_mk, r.2, ↓reduceDIte]; ring
    have hetaSum : (∑ k : {k : Fin n // u k = 0},
        (if k.1 = j then (-1 : ℝ) else 0) * α (Sum.inr (Sum.inr (Sum.inr k)))) = -eta j := by
      by_cases huj : u j = 0
      · rw [Finset.sum_eq_single ⟨j, huj⟩
          (fun k _ hk ↦ by simp [show k.1 ≠ j from fun h ↦ hk (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [eta, huj]
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ j from fun h ↦ huj (h ▸ k.2)]]
        simp [eta, huj]
    rw [hCsum, hetaSum] at hj
    have hAsum : (∑ r : Fin m₁, P.A r j * α (Sum.inl r)) +
        ∑ r : Fin m₁, -P.A r j * α (Sum.inr (Sum.inl r)) =
        -∑ r : Fin m₁, P.A r j * lam r := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [lam]; ring
    have hrhs : (P.Aᵀ *ᵥ lam + P.Cᵀ *ᵥ mu + eta) j = (∑ r : Fin m₁, P.A r j * lam r) +
        (∑ r : Fin m₂, P.C r j * mu r) + eta j := by simp [Matrix.mulVec, dotProduct]
    rw [hrhs]; dsimp only [g] at hj; linarith
  · intro r; dsimp only [mu]; split_ifs <;> [exact hα _; exact le_rfl]
  · intro r; by_cases h : (P.C *ᵥ u) r = P.d r <;> simp [mu, h]
  · intro j; dsimp only [eta]; split_ifs <;> [exact hα _; exact le_rfl]
  · intro j; by_cases h : u j = 0 <;> simp [eta, h]

private lemma pderiv_liftPoly_of_mem {n : ℕ} (Δ : Finset (Fin n)) (q : MvPolynomial Δ ℝ)
    {j : Fin n} (hj : j ∈ Δ) :
    pderiv j (liftPoly Δ q) = liftPoly Δ (pderiv ⟨j, hj⟩ q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X q₁ s h₁ =>
    rw [map_mul, liftPoly_X, pderiv_mul, h₁, pderiv_mul, map_add, map_mul, liftPoly_X,
      pderiv_X_ite, pderiv_X_ite]
    by_cases hs : s.1 = j
    · simp [show s = ⟨j, hj⟩ from Subtype.ext hs]
    · simp [hs, show s ≠ ⟨j, hj⟩ from fun h ↦ hs (congrArg Subtype.val h)]

/-- **Theorem 4.1**: if `P.Δ` is a clique cover, every clique polynomial
`P.f i` is convex on `ℝ_+^{Δ_i}`, and `u` is a global minimizer of `P`, then there exist a KKT
multiplier triple `(λ, μ, η)` and clique polynomials `p_i ∈ ℝ[x_{Δ_i}]` satisfying
`∑ i, p_i + g(x; λ, μ) + f(u) = 0` and `f_i + p_i ≥ 0` on `ℝ_+^{Δ_i}`. -/
theorem exists_kkt_and_poly_decomp_of_convexOn_of_isMinimizer {n m m₁ m₂ : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hΔ : IsCliqueCover P.Δ)
    (hconv : ∀ i : Fin m, ConvexOn ℝ {y : P.Δ i → ℝ | ∀ s, 0 ≤ y s} (fun y ↦ eval y (P.f i)))
    {u : Fin n → ℝ} (hu : P.IsMinimizer u) :
    ∃ (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) (eta : Fin n → ℝ)
      (p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ),
      P.IsKKTPoint u lam mu eta ∧
        (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + C (eval u P.objective) = 0 ∧
        ∀ (i : Fin m) (y : P.Δ i → ℝ), (∀ s, 0 ≤ y s) → 0 ≤ eval y (P.f i + p i) := by
  classical
  obtain ⟨lam, mu, eta, hkkt⟩ := exists_kkt_of_isMinimizer hu
  let i₀ : Fin n → Fin m := fun j ↦ Classical.choose (hΔ.exists_mem j)
  have hi₀ : ∀ j : Fin n, j ∈ P.Δ (i₀ j) := fun j ↦ Classical.choose_spec (hΔ.exists_mem j)
  let etaClique : (i : Fin m) → P.Δ i → ℝ := fun i s ↦ if i = i₀ s.1 then eta s.1 else 0
  let p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ := fun i ↦
    -C (eval (restrictVec (P.Δ i) u) (P.f i)) -
      ∑ s : P.Δ i, C (eval (restrictVec (P.Δ i) u) (pderiv s (P.f i)) - etaClique i s) *
        (X s - C (u s.1))
  refine ⟨lam, mu, eta, p, hkkt, ?_, ?_⟩
  · refine MvPolynomial.funext fun x ↦ ?_
    simp only [map_add, map_sum, eval_liftPoly, eval_C, map_zero]
    have hp_eval : ∀ i : Fin m, eval (restrictVec (P.Δ i) x) (p i) =
        -eval (restrictVec (P.Δ i) u) (P.f i) -
          (∑ s : P.Δ i, eval (restrictVec (P.Δ i) u) (pderiv s (P.f i)) * (x s.1 - u s.1)) +
          ∑ s : P.Δ i, etaClique i s * (x s.1 - u s.1) := fun i ↦ by
      simp only [p, map_sub, map_neg, map_sum, map_mul, eval_C, eval_X, restrictVec_apply,
        sub_mul, Finset.sum_sub_distrib]; ring
    have hgrad_clique : ∀ i : Fin m,
        (∑ s : P.Δ i, eval (restrictVec (P.Δ i) u) (pderiv s (P.f i)) * (x s.1 - u s.1)) =
        ∑ j ∈ P.Δ i, eval u (pderiv j (liftPoly (P.Δ i) (P.f i))) * (x j - u j) := fun i ↦ by
      rw [← Finset.sum_coe_sort (P.Δ i)]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [pderiv_liftPoly_of_mem (P.Δ i) (P.f i) s.2, eval_liftPoly]
    have hgrad_sum :
        (∑ i : Fin m, ∑ s : P.Δ i,
          eval (restrictVec (P.Δ i) u) (pderiv s (P.f i)) * (x s.1 - u s.1)) =
        ∑ j : Fin n, (P.Aᵀ *ᵥ lam + P.Cᵀ *ᵥ mu + eta) j * (x j - u j) := by
      simp_rw [fun i : Fin m ↦ show (∑ s : P.Δ i,
          eval (restrictVec (P.Δ i) u) (pderiv s (P.f i)) * (x s.1 - u s.1)) =
          ∑ j : Fin n, if j ∈ P.Δ i then
            eval u (pderiv j (liftPoly (P.Δ i) (P.f i))) * (x j - u j) else 0 by
        rw [hgrad_clique i, Finset.sum_ite_mem, Finset.univ_inter]]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm_zero : ∀ i : Fin m, j ∉ P.Δ i → pderiv j (liftPoly (P.Δ i) (P.f i)) = 0 :=
        fun i hj ↦ by
          induction (P.f i) using MvPolynomial.induction_on with
          | C r => simp
          | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | mul_X q₁ s h₁ =>
            rw [map_mul, liftPoly_X, pderiv_mul, h₁, zero_mul, zero_add,
              pderiv_X_of_ne (fun (h : (s : Fin n) = j) ↦ hj (h ▸ s.2)), mul_zero]
      have hinner : (∑ i : Fin m,
          if j ∈ P.Δ i then eval u (pderiv j (liftPoly (P.Δ i) (P.f i))) * (x j - u j) else 0) =
          (∑ i : Fin m, eval u (pderiv j (liftPoly (P.Δ i) (P.f i)))) * (x j - u j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hj <;> [rfl; simp [hterm_zero i hj]]
      rw [hinner, ← map_sum, ← map_sum, ← SparseCopositiveProblem.objective_def, hkkt.1 j]
    have heta_sum :
        (∑ i : Fin m, ∑ s : P.Δ i, etaClique i s * (x s.1 - u s.1)) =
        ∑ j : Fin n, eta j * (x j - u j) := by
      have hterm : ∀ i : Fin m, (∑ s : P.Δ i, etaClique i s * (x s.1 - u s.1)) =
          ∑ j : Fin n, if i = i₀ j then eta j * (x j - u j) else 0 := fun i ↦ by
        rw [← Finset.sum_subset (f := fun j ↦ if i = i₀ j then eta j * (x j - u j) else 0)
            (Finset.subset_univ (P.Δ i)) (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦
              absurd (heq ▸ hi₀ j) hj), ← Finset.sum_coe_sort (P.Δ i)
            (fun j ↦ if i = i₀ j then eta j * (x j - u j) else 0)]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [etaClique]; split_ifs <;> ring
      simp_rw [hterm]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hlin_pair :
        (∑ j : Fin n, (P.Aᵀ *ᵥ lam + P.Cᵀ *ᵥ mu) j * (x j - u j)) =
        eval x (P.lagrangePoly lam mu) := by
      rw [eval_lagrangePoly]
      have hu_feas := SparseCopositiveProblem.isFeasible_iff.mp
        (SparseCopositiveProblem.mem_feasibleSet_iff.mp
          (SparseCopositiveProblem.isMinimizer_iff.mp hu).1)
      have hmat_pair : ∀ {m' : ℕ} (M' : Matrix (Fin m') (Fin n) ℝ) (v' : Fin m' → ℝ),
          (∑ j : Fin n, (M'ᵀ *ᵥ v') j * (x j - u j)) =
          ∑ r : Fin m', v' r * ((M' *ᵥ x) r - (M' *ᵥ u) r) := fun M' v' ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hA_pair : (∑ j : Fin n, (P.Aᵀ *ᵥ lam) j * (x j - u j)) =
          ∑ r : Fin m₁, lam r * ((P.A *ᵥ x) r - P.b r) := by
        rw [hmat_pair]; exact Finset.sum_congr rfl fun r _ ↦ by rw [congrFun hu_feas.1 r]
      have hC_pair : (∑ j : Fin n, (P.Cᵀ *ᵥ mu) j * (x j - u j)) =
          ∑ r : Fin m₂, mu r * ((P.C *ᵥ x) r - P.d r) := by
        rw [hmat_pair]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        linarith [hkkt.2.1.2 r, mul_sub (mu r) ((P.C *ᵥ x) r) ((P.C *ᵥ u) r),
          mul_sub (mu r) ((P.C *ᵥ x) r) (P.d r)]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; rw [hA_pair, hC_pair]
    simp_rw [hp_eval]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hgrad_sum, heta_sum,
      SparseCopositiveProblem.eval_objective]
    simp only [Finset.sum_neg_distrib, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
    linarith
  · intro i y hy
    let ui : P.Δ i → ℝ := restrictVec (P.Δ i) u
    have hui_nn : ∀ s : P.Δ i, 0 ≤ ui s := fun s ↦ by
      dsimp only [ui]; rw [restrictVec_apply]
      exact (SparseCopositiveProblem.isFeasible_iff.mp
        (SparseCopositiveProblem.mem_feasibleSet_iff.mp
          (SparseCopositiveProblem.isMinimizer_iff.mp hu).1)).2.2 s.1
    have hsupp : eval ui (P.f i) +
        ∑ s : P.Δ i, eval ui (pderiv s (P.f i)) * (y s - u s.1) ≤ eval y (P.f i) := by
      have hray : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          eval (ui + t • (y - ui)) (P.f i) ≤
            eval ui (P.f i) + t * (eval y (P.f i) - eval ui (P.f i)) := fun t ht ↦ by
        have hcomb : ui + t • (y - ui) = (1 - t) • ui + t • y := by
          ext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcomb]
        have hcvx := (hconv i).2 hui_nn hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        dsimp only at hcvx; rw [smul_eq_mul, smul_eq_mul] at hcvx; linarith
      have hslope := directional_deriv_le_of_ray_le zero_lt_one hray
      simp only [Pi.sub_apply, ui, restrictVec_apply] at hslope; linarith
    have heta_nn : 0 ≤ ∑ s : P.Δ i, etaClique i s * (y s - u s.1) := Finset.sum_nonneg fun s _ ↦ by
      dsimp only [etaClique]; split_ifs with hi
      · have hprod : eta s.1 * (y s - u s.1) = eta s.1 * y s := by
          linarith [hkkt.2.2.2 s.1, mul_sub (eta s.1) (y s) (u s.1)]
        rw [hprod]; exact mul_nonneg (hkkt.2.2.1 s.1) (hy s)
      · simp
    simp only [p, map_add, map_sub, map_neg, map_sum, map_mul, eval_C, eval_X, ui,
      sub_mul, Finset.sum_sub_distrib] at *
    linarith

end ConvexKKT

/-! ### 2. Cop-SOS-Concave Polynomials and Moment Jensen Inequality (Definition 4.2, Lemma 4.3) -/

section CopSOSConcaveAndJensen

/-- A multivariate real polynomial `p` is *cop-SOS-concave* if `-p` is cop-SOS-convex
(Definition 4.2). -/
def IsCopSOSConcave {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) : Prop :=
  IsCopSOSConvex (-p)
/-- Definitional formula for `Papers.arxiv_2604_00180.IsCopSOSConcave`. -/
theorem isCopSOSConcave_def {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    IsCopSOSConcave p = IsCopSOSConvex (-p) := by rfl
@[simp, grind =] theorem isCopSOSConcave_iff {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} :
    IsCopSOSConcave p ↔ IsCopSOSConvex (-p) := Iff.rfl

/-- **Lemma 4.3**: for `1 ≤ k`, `y` normalized (`y_0 = 1`) with
PSD clique moment and coordinate localizing matrices, and any cop-SOS-convex `P.f i` of degree
`≤ 2 * k`, `eval (restrictVec (P.Δ i) (projVec P.Δ y)) (P.f i) ≤ subRiesz y i (P.f i)`. -/
theorem isCopSOSConvex_eval_projVec_le_subRiesz {n m m₁ m₂ k : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hk : 1 ≤ k) {y : SparseTms P.Δ k}
    (hy0 : y (zeroSparseIndex P.Δ k) = 1) (i : Fin m)
    (hM : (momentMat y i).PosSemidef)
    (hloc : ∀ j : P.Δ i, (localizingCoordMat y i j).PosSemidef)
    (hcop : IsCopSOSConvex (P.f i)) (hdeg : (P.f i).totalDegree ≤ 2 * k) :
    eval (restrictVec (P.Δ i) (projVec P.Δ y)) (P.f i) ≤ subRiesz y i (P.f i) := by
  have hy0' : subTms y i ⟨0, by simp⟩ = 1 := by rw [subTms_apply, embedIndex_zero]; exact hy0
  have hjen := hcop.eval_firstMoment_le_truncatedRieszMap hdeg hy0'
    (by rw [← subRiesz_def, ← momentMat_def]; exact hM)
    fun _ j ↦ by rw [← subRiesz_def, ← localizingCoordMat_def]; exact hloc j
  have hvec : (fun s : P.Δ i ↦ truncatedRieszMap k (subTms y i) (X s)) =
      restrictVec (P.Δ i) (projVec P.Δ y) := by
    ext s; rw [restrictVec_apply, projVec_eq_subRiesz_X hk y s.2, subRiesz_def]
  rwa [hvec, ← subRiesz_def] at hjen
end CopSOSConcaveAndJensen

/-! ### 3. Tightness of Sparse Moment–SOS Relaxations under Cop-SOS Convexity (Theorem 4.4) -/

section CopSOSConvexTightness

private lemma clique_totalDegree_le_two_mul_of_copSOSConvex {n m m₁ m₂ k : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hcop : ∀ i, IsCopSOSConvex (P.f i))
    (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k) (i : Fin m) :
    (P.f i).totalDegree ≤ 2 * k := by
  have hlift : ∀ j : Fin m, IsCopSOSConvex (liftPoly (P.Δ j) (P.f j)) := fun j ↦ by
    rw [liftPoly_def]; exact (isCopSOSConvex_rename_iff Subtype.val_injective).mpr (hcop j)
  have hsum_deg := totalDegree_le_of_sum_isCopSOSConvex hlift i
  rw [liftPoly_totalDegree, ← SparseCopositiveProblem.objective_def] at hsum_deg
  have hobj_deg : P.objective.totalDegree ≤ 2 * k :=
    P.objective_totalDegree_le_two_mul_initOrder.trans (Nat.mul_le_mul_left 2 hk₀)
  omega

/-- **Theorem 4.4 (Part 1)**: if `P.Δ` is a clique cover and every
`P.f i` is cop-SOS-convex, then at any order `k ≥ max P.initOrder 1` and any moment minimizer
`yStar`, the sparse moment relaxation is tight (`P.IsMomentTight k`) and `projVec P.Δ yStar` is a
global minimizer of `P`. -/
theorem isMomentTight_and_isMinimizer_of_copSOSConvex {n m m₁ m₂ k : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hΔ : IsCliqueCover P.Δ)
    (hcop : ∀ i, IsCopSOSConvex (P.f i)) (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k)
    {yStar : SparseTms P.Δ k} (hyStar : P.IsMomentMinimizer k yStar) :
    P.IsMomentTight k ∧ P.IsMinimizer (projVec P.Δ yStar) := by
  have hy_f := SparseCopositiveProblem.isMomentFeasible_iff.mp
    (SparseCopositiveProblem.isMomentMinimizer_iff.mp hyStar).1
  let xStar := projVec P.Δ yStar
  have hxStar_feas : xStar ∈ P.feasibleSet := by
    rw [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff]
    exact ⟨hy_f.1, hy_f.2.1, projVec_nonneg_of_posSemidef hk hΔ hy_f.2.2.2.1⟩
  have hobj_le : eval xStar P.objective ≤ P.evalTms yStar := by
    rw [SparseCopositiveProblem.eval_objective, SparseCopositiveProblem.evalTms_def]
    exact Finset.sum_le_sum fun i _ ↦ isCopSOSConvex_eval_projVec_le_subRiesz hk
      hy_f.2.2.2.2 i (hy_f.2.2.1 i) (hy_f.2.2.2.1 i) (hcop i)
      (clique_totalDegree_le_two_mul_of_copSOSConvex hcop hk hk₀ i)
  have hchain : P.optVal ≤ ((eval xStar P.objective : ℝ) : EReal) ∧
      ((eval xStar P.objective : ℝ) : EReal) ≤ P.momentOptVal k ∧ P.momentOptVal k ≤ P.optVal :=
    ⟨optVal_le_of_mem hxStar_feas, hyStar.momentOptVal_eq ▸ EReal.coe_le_coe_iff.mpr hobj_le,
      momentOptVal_le_optVal hk hΔ hk₀⟩
  have heval_eq : ((eval xStar P.objective : ℝ) : EReal) = P.optVal :=
    le_antisymm (hchain.2.1.trans hchain.2.2) hchain.1
  exact ⟨SparseCopositiveProblem.isMomentTight_iff.mpr
    (le_antisymm hchain.2.2 (hchain.1.trans hchain.2.1)),
    SparseCopositiveProblem.isMinimizer_iff.mpr ⟨hxStar_feas,
      fun z hz ↦ EReal.coe_le_coe_iff.mp (heval_eq.trans_le (optVal_le_of_mem hz))⟩⟩

section SlaterStrongDuality

private def piProperCone {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (K : ∀ i, ProperCone ℝ (H i)) : ProperCone ℝ (WithLp 2 (∀ i, H i)) where
  carrier := {x | ∀ i, x.ofLp i ∈ K i}
  add_mem' ha hb i := (K i).add_mem (ha i) (hb i)
  zero_mem' i := (K i).zero_mem
  smul_mem' c _ ha i := (K i).smul_mem (ha i) c.2
  isClosed' := by
    rw [show {x : WithLp 2 (∀ i, H i) | ∀ i, x.ofLp i ∈ K i} =
      ⋂ i, {x : WithLp 2 (∀ i, H i) | x.ofLp i ∈ K i} by ext x; simp]
    exact isClosed_iInter fun i ↦ (K i).isClosed.preimage (PiLp.continuous_apply 2 _ i)

private lemma mem_interior_piProperCone_iff {ι : Type*} [Finite ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    {K : ∀ i, ProperCone ℝ (H i)} {x : WithLp 2 (∀ i, H i)} :
    x ∈ interior (piProperCone K : Set (WithLp 2 (∀ i, H i))) ↔
      ∀ i, x.ofLp i ∈ interior (K i : Set (H i)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hset : (piProperCone K : Set (WithLp 2 (∀ i, H i))) =
      ⋂ i : ι, {y : WithLp 2 (∀ i, H i) | y.ofLp i ∈ K i} := by
    ext y; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [hset, interior_iInter_of_finite, Set.mem_iInter]; refine forall_congr' fun i ↦ ?_
  let f : WithLp 2 (∀ i, H i) →L[ℝ] H i := PiLp.proj (p := 2) (𝕜 := ℝ) H i
  have hopen : IsOpenMap f := f.isOpenMap fun v ↦
    ⟨WithLp.toLp 2 (Function.update 0 i v), by simp [f]⟩
  rw [show {y : WithLp 2 (∀ i, H i) | y.ofLp i ∈ K i} = f ⁻¹' (K i : Set (H i)) from rfl,
    ← hopen.preimage_interior_eq_interior_preimage f.continuous]; rfl

private noncomputable def momentMatSymm {n m : ℕ} {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) : Matrix.SymmFrobenius (BoundedDegreeIndex (Δ i) k) :=
  Matrix.SymmFrobenius.ofIsSymm (momentMat y i)
    (by rw [momentMat_def]; exact momentMatrix_isSymm k (subRiesz y i))

private noncomputable def localizingCoordMatSymm {n m : ℕ} {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) (j : Δ i) :
    Matrix.SymmFrobenius (BoundedDegreeIndex (Δ i) (k - 1)) :=
  Matrix.SymmFrobenius.ofIsSymm (localizingCoordMat y i j)
    (by rw [localizingCoordMat_def]; exact localizingMatrix_isSymm (k - 1) (X j) (subRiesz y i))

private lemma exists_strict_moment_slater_witness {n m m₁ m₂ : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} (hk : 1 ≤ k)
    (hΔ : IsCliqueCover P.Δ) {x₀ : Fin n → ℝ} (hx₀ : P.IsStrictlyFeasible x₀) :
    ∃ y₀ : SparseTms P.Δ k,
      y₀ (zeroSparseIndex P.Δ k) = 1 ∧
      projVec P.Δ y₀ = x₀ ∧
      (∀ i : Fin m, (momentMat y₀ i).PosDef) ∧
      ∀ (i : Fin m) (s : P.Δ i), (localizingCoordMat y₀ i s).PosDef := by
  classical
  have hx₀_f := SparseCopositiveProblem.isStrictlyFeasible_iff.mp hx₀
  let r : ℝ := if hn : 0 < n then
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x₀) / 2 else 1
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with hn
    · have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      linarith [(Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hx₀_f.2.2 j]
    · exact zero_lt_one
  have hr_lt : ∀ j : Fin n, r < x₀ j := fun j ↦ by
    dsimp only [r]; split_ifs with hn
    · linarith [Finset.inf'_le x₀ (Finset.mem_univ j), hx₀_f.2.2 j]
    · exact absurd (Fin.pos j) hn
  let G : Fin n → Fin (2 * k + 1) → ℝ := fun j a ↦
    x₀ j + (((a : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)) * r
  have hG_inj : ∀ j : Fin n, Function.Injective (G j) := fun j a b hab ↦ by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [G] at hab
    have hsub := mul_right_cancel₀ hr_pos.ne' (add_left_cancel hab)
    have hcast : (a : ℝ) = (b : ℝ) := by have := (div_left_inj₀ hk1).mp hsub; linarith
    exact Fin.ext (Nat.cast_injective hcast)
  have hG_pos : ∀ (j : Fin n) (a : Fin (2 * k + 1)), 0 < G j a := fun j a ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha_ge : -(k : ℝ) ≤ (a : ℝ) - (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a.1]
    have hdiv : -1 < ((a : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) := by rw [lt_div_iff₀ hk1]; linarith
    have hmul : -r < (((a : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)) * r := by nlinarith [hr_pos]
    dsimp only [G]; linarith [hr_lt j]
  let N : ℝ := (2 * k + 1 : ℝ) ^ n
  have hN_pos : 0 < N := by positivity
  let y₀ : SparseTms P.Δ k :=
    (1 / N) • ∑ g : Fin n → Fin (2 * k + 1), pointEvalSparseTms P.Δ k (fun j ↦ G j (g j))
  have hv_eq_zero : ∀ (i : Fin m) {d : ℕ} (hd : d ≤ k) (v : BoundedDegreeIndex (P.Δ i) d → ℝ),
      (∀ g : Fin n → Fin (2 * k + 1),
        eval (fun t : P.Δ i ↦ G t.1 (g t.1))
          (∑ α : BoundedDegreeIndex (P.Δ i) d, C (v α) * monomial α.1 1) = 0) → v = 0 := by
    intro i d hd v hgrid
    let pv : MvPolynomial (P.Δ i) ℝ :=
      ∑ α : BoundedDegreeIndex (P.Δ i) d, C (v α) * monomial α.1 1
    have hpv_grid : ∀ r : P.Δ i → Fin (2 * k + 1),
        eval (fun t : P.Δ i ↦ G t.1 (r t)) pv = 0 := fun r ↦ by
      let g : Fin n → Fin (2 * k + 1) := fun j ↦
        if hj : j ∈ P.Δ i then r ⟨j, hj⟩ else ⟨0, by omega⟩
      have hfg : (fun t : P.Δ i ↦ G t.1 (g t.1)) = fun t : P.Δ i ↦ G t.1 (r t) := by
        ext t; simp [g, t.2]
      rw [← hfg]; exact hgrid g
    have hpv_deg : ∀ t : P.Δ i, pv.degreeOf t ≤ 2 * k := fun t ↦ by
      refine (MvPolynomial.degreeOf_le_totalDegree pv t).trans ?_
      refine (totalDegree_finsetSum_le (d := d) fun α _ ↦ ?_).trans (by omega)
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le α.1 (1 : ℝ)).trans α.2)
    have hpv_zero : pv = 0 := by
      generalize hG' : G = G' at hG_inj hpv_grid
      exact eq_zero_of_eval_grid_eq_zero (fun t ↦ hG_inj t.1) hpv_deg hpv_grid
    ext α
    have hc := congrArg (fun q : MvPolynomial (P.Δ i) ℝ ↦ q.coeff α.1) hpv_zero
    simp only [pv, coeff_sum, coeff_C_mul, coeff_monomial, AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single α
      (fun β _ hβα ↦ by simp [show β.1 ≠ α.1 from fun h ↦ hβα (Subtype.ext h)])
      (fun hα' ↦ absurd (Finset.mem_univ α) hα')] at hc
    simpa using hc
  have hquad_sum : ∀ {ι : Type} [Fintype ι] (M : SparseTms P.Δ k → Matrix ι ι ℝ),
      (M y₀ = (1 / N) • ∑ g : Fin n → Fin (2 * k + 1),
        M (pointEvalSparseTms P.Δ k (fun j ↦ G j (g j)))) →
      ∀ v : ι → ℝ, star v ⬝ᵥ ((M y₀) *ᵥ v) =
        (1 / N) * ∑ g : Fin n → Fin (2 * k + 1),
          star v ⬝ᵥ ((M (pointEvalSparseTms P.Δ k (fun j ↦ G j (g j)))) *ᵥ v) := fun M hmat v ↦ by
    rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  refine ⟨y₀, ?_, ?_, ?_, ?_⟩
  · simp only [y₀, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      pointEvalSparseTms_zeroSparseIndex, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one]
    rw [show (((2 * k + 1) ^ n : ℕ) : ℝ) = N by simp [N]]
    exact one_div_mul_cancel hN_pos.ne'
  · ext j; obtain ⟨i, hj⟩ := hΔ.exists_mem j
    rw [projVec_eq_subRiesz_X hk y₀ hj]
    have hsum_X : subRiesz y₀ i (X ⟨j, hj⟩) =
        (1 / N) * ∑ g : Fin n → Fin (2 * k + 1), G j (g j) := by
      have hlin : subRiesz y₀ i (X ⟨j, hj⟩) =
          (1 / N) * ∑ g : Fin n → Fin (2 * k + 1),
            subRiesz (pointEvalSparseTms P.Δ k (fun s ↦ G s (g s))) i (X ⟨j, hj⟩) := by
        simp only [y₀, subRiesz_apply, subTms_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hlin]
      refine congrArg ((1 / N) * ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
      have hpt := subRiesz_pointEvalSparseTms (fun s ↦ G s (g s)) i (p := X ⟨j, hj⟩)
        ((totalDegree_X _).le.trans (show 1 ≤ 2 * k by omega))
      simpa [restrictVec_apply] using hpt
    rw [hsum_X]
    let rev : Fin (2 * k + 1) → Fin (2 * k + 1) := fun a ↦ ⟨2 * k - a.1, by omega⟩
    have hflip_inv : ∀ g : Fin n → Fin (2 * k + 1),
        (fun s ↦ if s = j then rev (if j = j then rev (g j) else g j) else
          if s = j then rev (g j) else g s) = g := fun g ↦ by
      ext s; by_cases hs : s = j
      · subst hs; simp only [↓reduceIte, rev]; omega
      · simp [hs]
    let flip : (Fin n → Fin (2 * k + 1)) ≃ (Fin n → Fin (2 * k + 1)) :=
      { toFun g s := if s = j then rev (g j) else g s
        invFun g s := if s = j then rev (g j) else g s
        left_inv := hflip_inv, right_inv := hflip_inv }
    have hpair : ∀ g : Fin n → Fin (2 * k + 1), G j (g j) + G j (flip g j) = 2 * x₀ j := fun g ↦ by
      have hrev : ((rev (g j) : Fin (2 * k + 1)) : ℝ) = (2 * k : ℝ) - (g j : ℝ) := by
        dsimp only [rev]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, G, hrev]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
    have hdouble : (∑ g : Fin n → Fin (2 * k + 1), G j (g j)) +
        ∑ g : Fin n → Fin (2 * k + 1), G j (flip g j) = 2 * (N * x₀ j) := by
      rw [← Finset.sum_add_distrib]; simp_rw [hpair]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, nsmul_eq_mul, N]; push_cast; ring
    rw [Equiv.sum_comp flip (fun g ↦ G j (g j))] at hdouble
    have hsum_eq : ∑ g : Fin n → Fin (2 * k + 1), G j (g j) = N * x₀ j := by linarith
    rw [hsum_eq, ← mul_assoc, one_div_mul_cancel hN_pos.ne', one_mul]
  · intro i
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [momentMat_def]; exact momentMatrix_isHermitian k (subRiesz y₀ i)) fun v hv ↦ ?_
    let pv : MvPolynomial (P.Δ i) ℝ := ∑ α : BoundedDegreeIndex (P.Δ i) k, C (v α) * monomial α.1 1
    have hquad : star v ⬝ᵥ ((momentMat y₀ i) *ᵥ v) =
        (1 / N) * ∑ g : Fin n → Fin (2 * k + 1), (eval (fun s : P.Δ i ↦ G s.1 (g s.1)) pv) ^ 2 := by
      rw [hquad_sum (ι := BoundedDegreeIndex (P.Δ i) k) (fun y ↦ momentMat y i) (by
        ext α β
        simp only [momentMat_apply, subRiesz_apply, subTms_apply, y₀, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun γ _ ↦
          by ring)]
      refine congrArg ((1 / N) * ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
      have hpt : momentMat (pointEvalSparseTms P.Δ k (fun j ↦ G j (g j))) i =
          momentMatrix k (aeval (fun s : P.Δ i ↦ G s.1 (g s.1))).toLinearMap := by
        ext α β; rw [momentMat_apply, momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
        have hdeg : (α.1 + β.1).degree ≤ 2 * k := by rw [map_add]; have := α.2; have := β.2; omega
        simpa only [restrictVec_def] using subRiesz_pointEvalSparseTms (fun j ↦ G j (g j)) i
          ((totalDegree_monomial_le (α.1 + β.1) 1).trans hdeg)
      simp only [hpt, dotProduct_momentMatrix_mulVec, star_trivial, AlgHom.toLinearMap_apply,
        aeval_eq_eval, pv, sq, map_mul]
    rw [hquad]; refine mul_pos (one_div_pos.mpr hN_pos) ?_
    by_contra hle; push Not at hle
    have hzero : ∀ g : Fin n → Fin (2 * k + 1),
        (eval (fun s : P.Δ i ↦ G s.1 (g s.1)) pv) ^ 2 = 0 := fun g ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) g (Finset.mem_univ g)
    exact hv (hv_eq_zero i le_rfl v fun g ↦ sq_eq_zero_iff.mp (hzero g))
  · intro i s
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [localizingCoordMat_def]; exact localizingMatrix_isHermitian _ (X s) (subRiesz y₀ i))
      fun v hv ↦ ?_
    let qv : MvPolynomial (P.Δ i) ℝ :=
      ∑ α : BoundedDegreeIndex (P.Δ i) (k - 1), C (v α) * monomial α.1 1
    have hquad : star v ⬝ᵥ ((localizingCoordMat y₀ i s) *ᵥ v) =
        (1 / N) * ∑ g : Fin n → Fin (2 * k + 1),
          G s.1 (g s.1) * (eval (fun t : P.Δ i ↦ G t.1 (g t.1)) qv) ^ 2 := by
      rw [hquad_sum (ι := BoundedDegreeIndex (P.Δ i) (k - 1)) (fun y ↦ localizingCoordMat y i s) (by
        ext α β
        simp only [localizingCoordMat_apply, subRiesz_apply, subTms_apply, y₀, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun γ _ ↦
          by ring)]
      refine congrArg ((1 / N) * ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
      have hpt : localizingCoordMat (pointEvalSparseTms P.Δ k (fun j ↦ G j (g j))) i s =
          localizingMatrix (k - 1) (X s)
            (aeval (fun t : P.Δ i ↦ G t.1 (g t.1))).toLinearMap := by
        ext α β; rw [localizingCoordMat_apply, localizingMatrix_apply,
          AlgHom.toLinearMap_apply, aeval_eq_eval]
        have hdeg : (α.1 + β.1).degree ≤ 2 * k - 2 := by
          rw [map_add]; have := α.2; have := β.2; omega
        simpa only [restrictVec_def] using subRiesz_pointEvalSparseTms (fun j ↦ G j (g j)) i
          (p := X s * monomial (α.1 + β.1) 1) ((totalDegree_mul _ _).trans (by
            rw [totalDegree_X]
            have h1 := (totalDegree_monomial_le (α.1 + β.1) (1 : ℝ)).trans hdeg; omega))
      simp only [hpt, dotProduct_localizingMatrix_mulVec, star_trivial, AlgHom.toLinearMap_apply,
        aeval_eq_eval, qv, sq, map_mul, eval_X]
    rw [hquad]; refine mul_pos (one_div_pos.mpr hN_pos) ?_
    by_contra hle; push Not at hle
    have hzero : ∀ g : Fin n → Fin (2 * k + 1),
        G s.1 (g s.1) * (eval (fun t : P.Δ i ↦ G t.1 (g t.1)) qv) ^ 2 = 0 := fun g ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun g' _ ↦
        mul_nonneg (hG_pos s.1 (g' s.1)).le (sq_nonneg _)).mp
        (le_antisymm hle (Finset.sum_nonneg fun g' _ ↦
          mul_nonneg (hG_pos s.1 (g' s.1)).le (sq_nonneg _))) g (Finset.mem_univ g)
    exact hv (hv_eq_zero i (Nat.sub_le k 1) v fun g ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero g)).resolve_left (hG_pos s.1 (g s.1)).ne'))

private lemma projVec_add {n m k : ℕ} (Δ : Fin m → Finset (Fin n)) (y₁ y₂ : SparseTms Δ k) :
    projVec Δ (y₁ + y₂) = projVec Δ y₁ + projVec Δ y₂ := by
  classical ext j; simp only [projVec_def, Pi.add_apply]; split_ifs <;> simp
private lemma projVec_smul {n m k : ℕ} (Δ : Fin m → Finset (Fin n)) (c : ℝ)
    (y : SparseTms Δ k) : projVec Δ (c • y) = c • projVec Δ y := by
  classical ext j; simp only [projVec_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
private lemma momentMatSymm_add {n m k : ℕ} {Δ : Fin m → Finset (Fin n)}
    (y₁ y₂ : SparseTms Δ k) (i : Fin m) :
    momentMatSymm (y₁ + y₂) i = momentMatSymm y₁ i + momentMatSymm y₂ i :=
  Matrix.SymmFrobenius.ext fun _ _ ↦ by
    change momentMat (y₁ + y₂) i _ _ = momentMat y₁ i _ _ + momentMat y₂ i _ _
    simp [momentMat_apply, subRiesz_apply, subTms_apply, mul_add, Finset.sum_add_distrib]
private lemma momentMatSymm_smul {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (c : ℝ)
    (y : SparseTms Δ k) (i : Fin m) : momentMatSymm (c • y) i = c • momentMatSymm y i :=
  Matrix.SymmFrobenius.ext fun _ _ ↦ by
    change momentMat (c • y) i _ _ = c * momentMat y i _ _
    simp only [momentMat_apply, subRiesz_apply, subTms_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma localizingCoordMatSymm_add {n m k : ℕ} {Δ : Fin m → Finset (Fin n)}
    (y₁ y₂ : SparseTms Δ k) (i : Fin m) (j : Δ i) : localizingCoordMatSymm (y₁ + y₂) i j =
      localizingCoordMatSymm y₁ i j + localizingCoordMatSymm y₂ i j :=
  Matrix.SymmFrobenius.ext fun _ _ ↦ by
    change localizingCoordMat (y₁ + y₂) i j _ _ =
      localizingCoordMat y₁ i j _ _ + localizingCoordMat y₂ i j _ _
    simp [localizingCoordMat_apply, subRiesz_apply, subTms_apply, mul_add, Finset.sum_add_distrib]
private lemma localizingCoordMatSymm_smul {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (c : ℝ)
    (y : SparseTms Δ k) (i : Fin m) (j : Δ i) :
    localizingCoordMatSymm (c • y) i j = c • localizingCoordMatSymm y i j :=
  Matrix.SymmFrobenius.ext fun _ _ ↦ by
    change localizingCoordMat (c • y) i j _ _ = c * localizingCoordMat y i j _ _
    simp only [localizingCoordMat_apply, subRiesz_apply, subTms_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Slater Strong Duality for Sparse Moment–SOS Relaxations** (used in Theorem 4.4):
if `1 ≤ k`, `P.initOrder ≤ k`, `P.Δ` is a clique cover, and `P` admits a strictly feasible point
`x₀`, then `P.sosOptVal k = P.momentOptVal k`. -/
theorem sosOptVal_eq_momentOptVal_of_isStrictlyFeasible {n m m₁ m₂ k : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k)
    (hΔ : IsCliqueCover P.Δ) (hstrict : ∃ x₀, P.IsStrictlyFeasible x₀) :
    P.sosOptVal k = P.momentOptVal k := by
  classical
  refine le_antisymm (sosOptVal_le_momentOptVal hk hΔ) ?_
  let E₁ := EuclideanSpace ℝ (sparseIndexSet P.Δ k)
  let E₂ := EuclideanSpace ℝ (Fin m₂)
  let E₃ := WithLp 2 ((i : Fin m) → Matrix.SymmFrobenius (BoundedDegreeIndex (P.Δ i) k))
  let E₄ := WithLp 2
    ((p : Σ i : Fin m, P.Δ i) → Matrix.SymmFrobenius (BoundedDegreeIndex (P.Δ p.1) (k - 1)))
  let E := WithLp 2 (E₁ × WithLp 2 (E₂ × WithLp 2 (E₃ × E₄)))
  let F₀ := EuclideanSpace ℝ Unit
  let F₁ := EuclideanSpace ℝ (Fin m₁)
  let F := WithLp 2 (F₀ × WithLp 2 (F₁ × WithLp 2 (E₂ × WithLp 2 (E₃ × E₄))))
  let K₃ : ProperCone ℝ E₃ := piProperCone fun i ↦ ProperCone.psdCone (BoundedDegreeIndex (P.Δ i) k)
  let K₄ : ProperCone ℝ E₄ :=
    piProperCone fun p ↦ ProperCone.psdCone (BoundedDegreeIndex (P.Δ p.1) (k - 1))
  let K : ProperCone ℝ E :=
    (⊤ : ProperCone ℝ E₁).prodLp ((ProperCone.nonnegOrthant (Fin m₂)).prodLp (K₃.prodLp K₄))
  have hF : ∀ {u v : F}, u.fst.ofLp () = v.fst.ofLp () →
      (∀ r, u.snd.fst.ofLp r = v.snd.fst.ofLp r) →
      (∀ r, u.snd.snd.fst.ofLp r = v.snd.snd.fst.ofLp r) →
      (∀ i a b, (u.snd.snd.snd.fst.ofLp i).toMatrix a b =
        (v.snd.snd.snd.fst.ofLp i).toMatrix a b) →
      (∀ p a b, (u.snd.snd.snd.snd.ofLp p).toMatrix a b =
        (v.snd.snd.snd.snd.ofLp p).toMatrix a b) → u = v := fun h0 h1 h2 h3 h4 ↦
    (WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective (funext fun ⟨⟩ ↦ h0))
      ((WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective (funext h1))
        ((WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective (funext h2))
          ((WithLp.equiv 2 _).injective (Prod.ext
            ((WithLp.equiv 2 _).injective (funext fun i ↦ Matrix.SymmFrobenius.ext (h3 i)))
            ((WithLp.equiv 2 _).injective (funext fun p ↦ Matrix.SymmFrobenius.ext (h4 p))))))))))
  let Llin : E →ₗ[ℝ] F :=
    { toFun x :=
        let y : SparseTms P.Δ k := x.fst.ofLp; let s : Fin m₂ → ℝ := x.snd.fst.ofLp
        let xm := x.snd.snd.fst.ofLp; let xl := x.snd.snd.snd.ofLp
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Unit ↦ y (zeroSparseIndex P.Δ k)),
          WithLp.toLp 2 (WithLp.toLp 2 (P.A *ᵥ projVec P.Δ y),
            WithLp.toLp 2 (WithLp.toLp 2 (P.C *ᵥ projVec P.Δ y - s),
              WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ momentMatSymm y i - xm i),
                WithLp.toLp 2 (fun p ↦ localizingCoordMatSymm y p.1 p.2 - xl p)))))
      map_add' x₁ x₂ := hF rfl
        (fun r ↦ by
          change (P.A *ᵥ projVec P.Δ (x₁.fst.ofLp + x₂.fst.ofLp)) r =
            (P.A *ᵥ projVec P.Δ x₁.fst.ofLp + P.A *ᵥ projVec P.Δ x₂.fst.ofLp) r
          rw [projVec_add, Matrix.mulVec_add])
        (fun r ↦ by
          change (P.C *ᵥ projVec P.Δ (x₁.fst.ofLp + x₂.fst.ofLp)) r - (x₁.snd.fst.ofLp r +
            x₂.snd.fst.ofLp r) = ((P.C *ᵥ projVec P.Δ x₁.fst.ofLp - x₁.snd.fst.ofLp) +
              (P.C *ᵥ projVec P.Δ x₂.fst.ofLp - x₂.snd.fst.ofLp)) r
          rw [projVec_add, Matrix.mulVec_add]; simp; ring)
        (fun i a b ↦ by
          change (momentMatSymm (x₁.fst.ofLp + x₂.fst.ofLp) i - (x₁.snd.snd.fst.ofLp +
            x₂.snd.snd.fst.ofLp) i).toMatrix a b = ((momentMatSymm x₁.fst.ofLp i -
              x₁.snd.snd.fst.ofLp i) + (momentMatSymm x₂.fst.ofLp i -
                x₂.snd.snd.fst.ofLp i)).toMatrix a b
          rw [momentMatSymm_add]; simp; ring)
        (fun p a b ↦ by
          change (localizingCoordMatSymm (x₁.fst.ofLp + x₂.fst.ofLp) p.1 p.2 -
            (x₁.snd.snd.snd.ofLp + x₂.snd.snd.snd.ofLp) p).toMatrix a b =
            ((localizingCoordMatSymm x₁.fst.ofLp p.1 p.2 - x₁.snd.snd.snd.ofLp p) +
              (localizingCoordMatSymm x₂.fst.ofLp p.1 p.2 - x₂.snd.snd.snd.ofLp p)).toMatrix a b
          rw [localizingCoordMatSymm_add]; simp; ring)
      map_smul' c x := hF
        (by change (c • x.fst.ofLp) (zeroSparseIndex P.Δ k) =
              c * x.fst.ofLp (zeroSparseIndex P.Δ k); simp [smul_eq_mul])
        (fun r ↦ by change (P.A *ᵥ projVec P.Δ (c • x.fst.ofLp)) r =
                      c * (P.A *ᵥ projVec P.Δ x.fst.ofLp) r
                    rw [projVec_smul, Matrix.mulVec_smul]; simp [smul_eq_mul])
        (fun r ↦ by change (P.C *ᵥ projVec P.Δ (c • x.fst.ofLp)) r - (c • x.snd.fst.ofLp) r =
                      c * ((P.C *ᵥ projVec P.Δ x.fst.ofLp) r - x.snd.fst.ofLp r)
                    rw [projVec_smul, Matrix.mulVec_smul]; simp [smul_eq_mul]; ring)
        (fun i a b ↦ by
          change (momentMatSymm (c • x.fst.ofLp) i - (c • x.snd.snd.fst.ofLp) i).toMatrix a b =
            (c • (momentMatSymm x.fst.ofLp i - x.snd.snd.fst.ofLp i)).toMatrix a b
          rw [momentMatSymm_smul]; simp [smul_eq_mul]; ring)
        (fun p a b ↦ by
          change (localizingCoordMatSymm (c • x.fst.ofLp) p.1 p.2 -
            (c • x.snd.snd.snd.ofLp) p).toMatrix a b = (c • (localizingCoordMatSymm
              x.fst.ofLp p.1 p.2 - x.snd.snd.snd.ofLp p)).toMatrix a b
          rw [localizingCoordMatSymm_smul]; simp [smul_eq_mul]; ring) }
  let L : E →L[ℝ] F := Llin.toContinuousLinearMap
  have hL_apply : ∀ x : E, L x = Llin x := fun _ ↦ rfl
  let b : F := WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ)),
    WithLp.toLp 2 (WithLp.toLp 2 P.b,
      WithLp.toLp 2 (WithLp.toLp 2 P.d, WithLp.toLp 2 ((0 : E₃), (0 : E₄)))))
  let c : E := WithLp.toLp 2
    (WithLp.toLp 2 (fun α : sparseIndexSet P.Δ k ↦ globalRiesz (Pi.single α 1) P.objective),
      WithLp.toLp 2 ((0 : E₂), WithLp.toLp 2 ((0 : E₃), (0 : E₄))))
  have hc_inner : ∀ x : E, inner ℝ c x = P.evalTms x.fst.ofLp := fun x ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [c, inner_zero_left, add_zero, evalTms_eq_globalRiesz_objective, globalRiesz_apply]
    rw [WithLp.toLp_fst, PiLp.inner_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; rw [Finset.sum_eq_single α
      (fun β _ hβα ↦ by simp [Pi.single_eq_of_ne hβα]) (fun hα' ↦ absurd (Finset.mem_univ α) hα')]
    simp [mul_comm]
  have hprimal_eq : K.primalOptVal L b c = P.momentOptVal k := by
    refine le_antisymm (SparseCopositiveProblem.le_momentOptVal_iff.mpr fun y hy ↦ ?_)
      (ProperCone.le_primalOptVal_iff.mpr fun x hx ↦ ?_)
    · have hy_f := SparseCopositiveProblem.isMomentFeasible_iff.mp hy
      let x : E := WithLp.toLp 2 (WithLp.toLp 2 y,
        WithLp.toLp 2 (WithLp.toLp 2 (P.C *ᵥ projVec P.Δ y - P.d),
          WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ momentMatSymm y i),
            WithLp.toLp 2 (fun p ↦ localizingCoordMatSymm y p.1 p.2))))
      have hx_mem : x ∈ K.primalFeasible L b := by
        refine ⟨⟨trivial, fun r ↦ by simp [x, sub_nonneg, hy_f.2.1 r],
          fun i ↦ ProperCone.mem_psdCone_iff.mpr (hy_f.2.2.1 i),
          fun p ↦ ProperCone.mem_psdCone_iff.mpr (hy_f.2.2.2.1 p.1 p.2)⟩, ?_⟩
        rw [hL_apply]; exact hF (by simp [Llin, x, b, hy_f.2.2.2.2])
          (fun r ↦ by simp [Llin, x, b, hy_f.1]) (fun r ↦ by simp [Llin, x, b])
          (fun i a' b' ↦ by simp [Llin, x, b]) (fun p a' b' ↦ by simp [Llin, x, b])
      have hle := ProperCone.primalOptVal_le_of_mem (c := c) hx_mem
      rwa [hc_inner x] at hle
    · have hy : P.IsMomentFeasible k x.fst.ofLp := by
        have hLx := hx.2; rw [hL_apply] at hLx
        rw [SparseCopositiveProblem.isMomentFeasible_iff]
        refine ⟨congrArg (fun z : F ↦ z.snd.fst.ofLp) hLx, fun r ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
          congrArg (fun z : F ↦ z.fst.ofLp ()) hLx⟩
        · have hr1 := congrFun (congrArg (fun z : F ↦ z.snd.snd.fst.ofLp) hLx) r
          have hr2 : 0 ≤ x.snd.fst.ofLp r := hx.1.2.1 r
          change (P.C *ᵥ projVec P.Δ x.fst.ofLp) r - x.snd.fst.ofLp r = P.d r at hr1; linarith
        · exact ProperCone.mem_psdCone_iff.mp (sub_eq_zero.mp
            (congrFun (congrArg (fun z : F ↦ z.snd.snd.snd.fst.ofLp) hLx) i) ▸ hx.1.2.2.1 i)
        · exact ProperCone.mem_psdCone_iff.mp (sub_eq_zero.mp
            (congrFun (congrArg (fun z : F ↦ z.snd.snd.snd.snd.ofLp) hLx) ⟨i, j⟩) ▸
            hx.1.2.2.2 ⟨i, j⟩)
      have hle := SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible hy
      rwa [← hc_inner x] at hle
  obtain ⟨x₀, hx₀⟩ := hstrict
  have hx₀_f := SparseCopositiveProblem.isStrictlyFeasible_iff.mp hx₀
  obtain ⟨y₀, hy₀_one, hy₀_proj, hy₀_M, hy₀_L⟩ :=
    exists_strict_moment_slater_witness (P := P) (k := k) hk hΔ hx₀
  have hslater : K.HasPrimalSlater L b := by
    let xSlater : E := WithLp.toLp 2 (WithLp.toLp 2 y₀,
      WithLp.toLp 2 (WithLp.toLp 2 (P.C *ᵥ x₀ - P.d),
        WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ momentMatSymm y₀ i),
          WithLp.toLp 2 (fun p ↦ localizingCoordMatSymm y₀ p.1 p.2))))
    refine ⟨xSlater, ?_, ?_⟩
    · rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_prodLp_iff,
        ProperCone.mem_interior_prodLp_iff]
      refine ⟨by rw [ClosedSubmodule.coe_top, interior_univ]; trivial,
        ProperCone.mem_interior_nonnegOrthant_iff.mpr fun r ↦ by simp [xSlater, hx₀_f.2.1 r],
        mem_interior_piProperCone_iff.mpr fun i ↦ ProperCone.mem_interior_psdCone_iff.mpr (hy₀_M i),
        mem_interior_piProperCone_iff.mpr fun p ↦
          ProperCone.mem_interior_psdCone_iff.mpr (hy₀_L p.1 p.2)⟩
    · rw [hL_apply]; exact hF (by simp [Llin, xSlater, b, hy₀_one])
        (fun r ↦ by simp [Llin, xSlater, b, hy₀_proj, hx₀_f.1])
        (fun r ↦ by simp [Llin, xSlater, b, hy₀_proj])
        (fun i a' b' ↦ by simp [Llin, xSlater, b]) (fun p a' b' ↦ by simp [Llin, xSlater, b])
  rw [← hprimal_eq, ← hslater.dualOptVal_eq_primalOptVal]
  refine ProperCone.dualOptVal_le_iff.mpr fun w hw ↦ ?_
  have hw_nonneg : ∀ x ∈ K, inner ℝ (L x) w ≤ inner ℝ c x := fun x hx ↦ by
    have h : 0 ≤ inner ℝ x (c - L.adjoint w) := ProperCone.mem_dualFeasible_iff.mp hw hx
    rwa [inner_sub_right, L.adjoint_inner_right, sub_nonneg, real_inner_comm c x] at h
  let γ : ℝ := inner ℝ b w
  let lam : Fin m₁ → ℝ := w.snd.fst.ofLp; let mu : Fin m₂ → ℝ := w.snd.snd.fst.ofLp
  let QM := w.snd.snd.snd.fst.ofLp; let QL := w.snd.snd.snd.snd.ofLp
  have hLw : ∀ (y : SparseTms P.Δ k) (s : E₂) (xm : E₃) (xl : E₄),
      inner ℝ (L (WithLp.toLp 2 (WithLp.toLp 2 y, WithLp.toLp 2 (s, WithLp.toLp 2 (xm, xl))))) w =
        w.fst.ofLp () * y (zeroSparseIndex P.Δ k) +
        (∑ r : Fin m₁, lam r * (P.A *ᵥ projVec P.Δ y) r) +
        (∑ r : Fin m₂, mu r * ((P.C *ᵥ projVec P.Δ y) r - s.ofLp r)) +
        (∑ i : Fin m, inner ℝ (QM i) (momentMatSymm y i - xm.ofLp i)) +
        ∑ p : Σ i : Fin m, P.Δ i, inner ℝ (QL p) (localizingCoordMatSymm y p.1 p.2 - xl.ofLp p) :=
    fun y s xm xl ↦ by
      rw [hL_apply]; dsimp only [Llin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
        WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        PiLp.inner_apply, PiLp.inner_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, WithLp.ofLp_fst,
        WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, lam, mu, QM, QL]
      simp_rw [real_inner_comm (momentMatSymm y _ - _),
        real_inner_comm (localizingCoordMatSymm y _ _ - _), Pi.sub_apply, mul_sub]
      rw [Finset.sum_sub_distrib]; ring
  have hzero_elim : P.evalTms (0 : SparseTms P.Δ k) = 0 ∧ projVec P.Δ (0 : SparseTms P.Δ k) = 0 ∧
      (∀ i, momentMatSymm (0 : SparseTms P.Δ k) i = 0) ∧
      (∀ i j, localizingCoordMatSymm (0 : SparseTms P.Δ k) i j = 0) :=
    ⟨by simp [SparseCopositiveProblem.evalTms_def, subRiesz_apply], by ext j; simp [projVec_def],
     fun i ↦ Matrix.SymmFrobenius.ext fun α β ↦ by
       change momentMat 0 i α β = 0; simp [momentMat_apply, subRiesz_apply],
     fun i j ↦ Matrix.SymmFrobenius.ext fun α β ↦ by
       change localizingCoordMat 0 i j α β = 0; simp [localizingCoordMat_apply, subRiesz_apply]⟩
  have hzero_inner : ∀ (s : E₂) (xm : E₃) (xl : E₄),
      WithLp.toLp 2 ((0 : E₁), WithLp.toLp 2 (s, WithLp.toLp 2 (xm, xl))) ∈ K →
      0 ≤ (∑ r : Fin m₂, mu r * s.ofLp r) + (∑ i : Fin m, inner ℝ (QM i) (xm.ofLp i)) +
        ∑ p : Σ i : Fin m, P.Δ i, inner ℝ (QL p) (xl.ofLp p) := fun s xm xl hxK ↦ by
    have hle := hw_nonneg _ hxK; rw [hc_inner] at hle
    simp only [WithLp.toLp_fst, WithLp.ofLp_zero, hzero_elim.1] at hle
    rw [show (0 : E₁) = WithLp.toLp 2 (0 : SparseTms P.Δ k) from rfl, hLw, hzero_elim.2.1] at hle
    simp only [Pi.zero_apply, mul_zero, Matrix.mulVec_zero, zero_sub, Finset.sum_const_zero,
      zero_add, hzero_elim.2.2.1, hzero_elim.2.2.2, mul_neg, inner_neg_right,
      Finset.sum_neg_distrib] at hle; linarith
  have hmu_nn : ∀ r : Fin m₂, 0 ≤ mu r := fun r ↦ by
    have h := hzero_inner (WithLp.toLp 2 (Pi.single r 1)) 0 0 ⟨trivial, fun r' ↦ by
      simp only [WithLp.toLp_snd, WithLp.toLp_fst, WithLp.ofLp_toLp, Pi.single_apply]
      by_cases hr' : r' = r <;> simp [hr'],
      fun _ ↦ (ProperCone.psdCone _).zero_mem, fun _ ↦ (ProperCone.psdCone _).zero_mem⟩
    simpa [Pi.single_apply] using h
  have hpsd_of_inner : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {idx : ι → Type} [∀ j, Fintype (idx j)] [∀ j, DecidableEq (idx j)]
      (M : ∀ j, Matrix.SymmFrobenius (idx j)),
      (∀ (j : ι) (Q : Matrix.SymmFrobenius (idx j)),
        Q ∈ ProperCone.psdCone (idx j) → 0 ≤ inner ℝ (M j) Q) →
      ∀ j, (M j).toMatrix.PosSemidef := fun M hM j ↦
    ProperCone.mem_psdCone_iff.mp (ProperCone.mem_psdCone_iff_forall_inner_nonneg.mpr (hM j))
  have hQM_psd : ∀ i : Fin m, (QM i).toMatrix.PosSemidef := hpsd_of_inner QM fun i Q hQ ↦ by
    have h := hzero_inner 0 (WithLp.toLp 2 (Pi.single i Q)) 0 ⟨trivial, fun _ ↦ le_rfl,
      fun i' ↦ if hi' : i' = i then by subst hi'; simpa else by simp [Pi.single_eq_of_ne hi'],
      fun _ ↦ (ProperCone.psdCone _).zero_mem⟩
    simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      inner_zero_right, add_zero] at h
    rwa [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Pi.single_eq_of_ne hi'])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi'), Pi.single_eq_same] at h
  have hQL_psd : ∀ p : Σ i : Fin m, P.Δ i, (QL p).toMatrix.PosSemidef :=
    hpsd_of_inner QL fun p R hR ↦ by
      have h := hzero_inner 0 0 (WithLp.toLp 2 (Pi.single p R)) ⟨trivial, fun _ ↦ le_rfl,
        fun _ ↦ (ProperCone.psdCone _).zero_mem,
        fun p' ↦ if hp' : p' = p then by subst hp'; simpa else by simp [Pi.single_eq_of_ne hp']⟩
      simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
        inner_zero_right] at h
      rwa [Finset.sum_eq_single p (fun p' _ hp' ↦ by simp [Pi.single_eq_of_ne hp'])
        (fun hp' ↦ absurd (Finset.mem_univ p) hp'), Pi.single_eq_same] at h
  let rhsPoly : MvPolynomial (Fin n) ℝ := C γ + P.lagrangePoly lam mu +
    ∑ i : Fin m, liftPoly (P.Δ i)
      (gramPoly (QM i).toMatrix + ∑ j : P.Δ i, X j * gramPoly (QL ⟨i, j⟩).toMatrix)
  have hriesz_eq : ∀ y : SparseTms P.Δ k, globalRiesz y P.objective = globalRiesz y rhsPoly :=
    fun y ↦ by
      let xPos : E := WithLp.toLp 2 (WithLp.toLp 2 y, WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)))
      let xNeg : E := WithLp.toLp 2 (WithLp.toLp 2 (-y), WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)))
      have hK0 : ∀ z : SparseTms P.Δ k,
          WithLp.toLp 2 (WithLp.toLp 2 z, WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0))) ∈ K :=
        fun _ ↦ ⟨trivial, fun _ ↦ le_rfl, fun _ ↦ (ProperCone.psdCone _).zero_mem,
          fun _ ↦ (ProperCone.psdCone _).zero_mem⟩
      have h1 := hw_nonneg xPos (hK0 y); have h2 := hw_nonneg xNeg (hK0 (-y))
      rw [hc_inner xPos] at h1; rw [hc_inner xNeg] at h2
      change inner ℝ (L xPos) w ≤ P.evalTms y at h1
      have hxPosNeg : xPos + xNeg = 0 := (WithLp.equiv 2 _).injective <| Prod.ext
        ((WithLp.equiv 2 _).injective <| funext fun α ↦ by
          change (WithLp.toLp 2 y + WithLp.toLp 2 (-y)).ofLp α = 0; simp)
        ((WithLp.equiv 2 _).injective <| Prod.ext (add_zero _) (add_zero _))
      have hxNeg_eq : L xNeg = -L xPos :=
        eq_neg_of_add_eq_zero_right (by rw [← map_add, hxPosNeg, map_zero])
      have hcNeg_eq : P.evalTms xNeg.fst.ofLp = -P.evalTms y := by
        simp [xNeg, SparseCopositiveProblem.evalTms_def, subRiesz_apply, subTms_apply]
      rw [hxNeg_eq, inner_neg_left, hcNeg_eq] at h2
      have hLy : inner ℝ (L xPos) w = P.evalTms y := by linarith
      rw [← evalTms_eq_globalRiesz_objective y, ← hLy, show xPos =
        WithLp.toLp 2 (WithLp.toLp 2 y, WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0))) from rfl, hLw]
      have hγ_eq :
          γ = w.fst.ofLp () + ∑ r : Fin m₁, lam r * P.b r + ∑ r : Fin m₂, mu r * P.d r := by
        dsimp only [γ, b, lam, mu]
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
          Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, inner_zero_left,
          add_zero, mul_one]; rw [← add_assoc]
      have hlin_part :
          w.fst.ofLp () * y (zeroSparseIndex P.Δ k) +
            (∑ r : Fin m₁, lam r * (P.A *ᵥ projVec P.Δ y) r) +
            ∑ r : Fin m₂, mu r * (P.C *ᵥ projVec P.Δ y) r =
          globalRiesz y (C γ + P.lagrangePoly lam mu) := by
        have hblock : ∀ {m' : ℕ} (c' : Fin m' → ℝ) (M' : Matrix (Fin m') (Fin n) ℝ)
            (v' : Fin m' → ℝ),
            globalRiesz y (∑ r, C (c' r) * (∑ j, C (M' r j) * X j - C (v' r))) =
              ∑ r, c' r * ((M' *ᵥ projVec P.Δ y) r - v' r * y (zeroSparseIndex P.Δ k)) :=
          fun c' M' v' ↦ by
            rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← smul_eq_C_mul, map_smul, smul_eq_mul, map_sub, map_sum, C_eq_smul_one, map_smul,
              smul_eq_mul, globalRiesz_one]
            congr 1; simp only [Matrix.mulVec, dotProduct]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [← smul_eq_C_mul, map_smul, smul_eq_mul, globalRiesz_X hk hΔ y j]
        rw [map_add, globalRiesz_C, hγ_eq, SparseCopositiveProblem.lagrangePoly_def, map_add,
          hblock lam P.A P.b, hblock mu P.C P.d]
        simp only [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_mul, mul_assoc]; abel
      have hM_part : (∑ i : Fin m, inner ℝ (QM i) (momentMatSymm y i)) =
          ∑ i : Fin m, globalRiesz y (liftPoly (P.Δ i) (gramPoly (QM i).toMatrix)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm : momentMatSymm y i = Matrix.SymmFrobenius.ofIsSymm
            (momentMatrix k (subRiesz y i)) (momentMatrix_isSymm k (subRiesz y i)) :=
          Matrix.SymmFrobenius.ext fun _ _ ↦ by simp [momentMatSymm, momentMat_def]
        rw [hm, ← rieszLinearMap_gramPoly_eq_inner_momentMatrix (subRiesz y i) (QM i),
          subRiesz_eq_globalRiesz_liftPoly]
      have hL_part : (∑ p : Σ i : Fin m, P.Δ i, inner ℝ (QL p) (localizingCoordMatSymm y p.1 p.2)) =
          ∑ i : Fin m, ∑ j : P.Δ i,
            globalRiesz y (liftPoly (P.Δ i) (X j * gramPoly (QL ⟨i, j⟩).toMatrix)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← subRiesz_eq_globalRiesz_liftPoly,
          rieszLinearMap_mul_gramPoly_eq_trace_mul (X j) (subRiesz y i) (QL ⟨i, j⟩).toMatrix,
          Matrix.SymmFrobenius.inner_eq_sum, Matrix.trace]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        change (QL ⟨i, j⟩).toMatrix α β * localizingCoordMat y i j α β =
          (QL ⟨i, j⟩).toMatrix α β * localizingMatrix (k - 1) (X j) (subRiesz y i) β α
        rw [localizingCoordMat_apply, localizingMatrix_apply, add_comm β.1 α.1]
      dsimp only [rhsPoly]; rw [map_add, ← hlin_part, map_sum]; simp_rw [map_add, map_sum]
      rw [Finset.sum_add_distrib, ← hM_part, ← hL_part]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, add_assoc]
  have hpoly_eq : P.objective = rhsPoly := by
    ext α; by_cases hα : α ∈ sparseIndexSet P.Δ k
    · have hev := hriesz_eq (Pi.single ⟨α, hα⟩ 1); simp only [globalRiesz_apply] at hev
      rw [Finset.sum_eq_single ⟨α, hα⟩ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ⟨α, hα⟩ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
          (fun h ↦ absurd (Finset.mem_univ _) h)] at hev
      simpa using hev
    · have hsupp_lift : ∀ (i : Fin m) (q : MvPolynomial (P.Δ i) ℝ),
          α ∈ (liftPoly (P.Δ i) q).support → α.support ⊆ P.Δ i := fun i q hq ↦ by
        rw [q.as_sum, map_sum] at hq
        obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp (support_sum hq)
        rw [liftPoly_monomial, support_monomial] at hs; split_ifs at hs with hc
        · simp at hs
        · rw [Finset.mem_singleton.mp hs]; intro v hv
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv); exact t.2
      have hobj0 : P.objective.coeff α = 0 := notMem_support_iff.mp fun hmem ↦ hα <|
        mem_sparseIndexSet_iff.mpr ⟨(le_totalDegree hmem).trans
          (P.objective_totalDegree_le_two_mul_initOrder.trans (Nat.mul_le_mul_left 2 hk₀)), by
          rw [SparseCopositiveProblem.objective_def] at hmem
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (support_sum hmem)
          exact Or.inr ⟨i, hsupp_lift i (P.f i) hi⟩⟩
      have hrhs0 : rhsPoly.coeff α = 0 := by
        have hC0 : (C γ : MvPolynomial (Fin n) ℝ).coeff α = 0 := by
          rw [coeff_C]; exact ite_eq_right_iff.mpr fun h0 ↦
            absurd (h0 ▸ zeroSparseIndex_coe P.Δ k ▸ (zeroSparseIndex P.Δ k).2) hα
        have hlag0 : (P.lagrangePoly lam mu).coeff α = 0 := notMem_support_iff.mp fun hmem ↦ by
          have hdeg1 := (le_totalDegree hmem).trans (lagrangePoly_totalDegree_le P lam mu)
          change α.degree ≤ 1 at hdeg1
          rcases Nat.eq_zero_or_pos α.degree with hd0 | hd1
          · have hα0 : α = 0 := Finsupp.ext fun j ↦ by
              rw [Finsupp.zero_apply]; by_contra hj
              have hle : α j ≤ α.degree := Finset.single_le_sum (f := fun x ↦ α x)
                (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
              omega
            exact hα (hα0 ▸ zeroSparseIndex_coe P.Δ k ▸ (zeroSparseIndex P.Δ k).2)
          · obtain ⟨j, hj⟩ : α.support.Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at he
              simp [he] at hd1
            have hj1 : α j = 1 := by
              have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
              have hle : α j ≤ α.degree :=
                Finset.single_le_sum (f := fun x ↦ α x) (fun _ _ ↦ Nat.zero_le _) hj
              omega
            have hα_single : α = Finsupp.single j 1 := Finsupp.ext fun s ↦ by
              by_cases hsj : s = j
              · subst hsj; simp [hj1]
              · simp only [Finsupp.single_eq_of_ne hsj]; by_contra hs0
                have hle : α j + α s ≤ α.degree := Finset.add_le_sum (f := fun x ↦ α x)
                  (fun _ _ ↦ Nat.zero_le _) hj (Finsupp.mem_support_iff.mpr hs0) (Ne.symm hsj)
                omega
            obtain ⟨i, hij⟩ := hΔ.exists_mem j
            refine hα (hα_single ▸ mem_sparseIndexSet_iff.mpr
              ⟨by simp [Finsupp.degree_single]; omega, Or.inr ⟨i, fun s hs ↦ ?_⟩⟩)
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]; exact hij
        dsimp only [rhsPoly]
        rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, MvPolynomial.coeff_sum, hC0, hlag0, zero_add, zero_add]
        refine Finset.sum_eq_zero fun i _ ↦ notMem_support_iff.mp fun hmem ↦ hα ?_
        have hq_deg : (gramPoly (QM i).toMatrix +
            ∑ j : P.Δ i, X j * gramPoly (QL ⟨i, j⟩).toMatrix).totalDegree ≤ 2 * k :=
          (totalDegree_add _ _).trans (max_le (gramPoly_totalDegree_le _)
            (totalDegree_finsetSum_le fun j _ ↦ by
              refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_X]
              have hdeg := gramPoly_totalDegree_le (QL ⟨i, j⟩).toMatrix; omega))
        exact mem_sparseIndexSet_iff.mpr
          ⟨(le_totalDegree hmem).trans (by rw [liftPoly_totalDegree]; exact hq_deg),
            Or.inr ⟨i, hsupp_lift i _ hmem⟩⟩
      rw [hobj0, hrhs0]
  have hsos : P.IsSOSFeasible k γ lam mu := SparseCopositiveProblem.isSOSFeasible_iff.mpr
    ⟨hmu_nn, isSparseQMod_iff.mpr <| by
      rw [show P.objective - P.lagrangePoly lam mu - C γ =
          ∑ i : Fin m, liftPoly (P.Δ i)
            (gramPoly (QM i).toMatrix + ∑ j : P.Δ i, X j * gramPoly (QL ⟨i, j⟩).toMatrix) by
        rw [hpoly_eq]; dsimp only [rhsPoly]; abel]
      exact ⟨fun i ↦ gramPoly (QM i).toMatrix + ∑ j : P.Δ i, X j * gramPoly (QL ⟨i, j⟩).toMatrix,
        fun i ↦ (isNonnegOrthantQMod_of_isBoundedDegreeSOS
          (isBoundedDegreeSOS_gramPoly_of_posSemidef (hQM_psd i))).add
          (IsNonnegOrthantQMod.sum fun j _ ↦ isNonnegOrthantQMod_X_mul_of_isBoundedDegreeSOS hk j
            (isBoundedDegreeSOS_gramPoly_of_posSemidef (hQL_psd ⟨i, j⟩))), rfl⟩⟩
  exact SparseCopositiveProblem.le_sosOptVal_of_isSOSFeasible hsos
end SlaterStrongDuality
/-- **Theorem 4.4 (Part 2)**: under the assumptions of Part 1, if in
addition `P` admits a strictly feasible point and `(γStar, lamStar, muStar)` is an SOS maximizer
at order `k`, then `P.optVal = (γStar : EReal)`, `P.IsSOSTight k`, and
`P.objective - P.lagrangePoly lamStar muStar - C γStar` belongs to
`IsSparseQMod P.Δ P.initOrder`. -/
theorem isSOSTight_and_mem_sparseQMod_initOrder_of_copSOSConvex {n m m₁ m₂ k : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hΔ : IsCliqueCover P.Δ)
    (hcop : ∀ i, IsCopSOSConvex (P.f i)) (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k)
    {yStar : SparseTms P.Δ k} (hyStar : P.IsMomentMinimizer k yStar)
    (hstrict : ∃ x₀, P.IsStrictlyFeasible x₀)
    {γStar : ℝ} {lamStar : Fin m₁ → ℝ} {muStar : Fin m₂ → ℝ}
    (hsosMax : P.IsSOSMaximizer k γStar lamStar muStar) :
    P.optVal = (γStar : EReal) ∧ P.IsSOSTight k ∧
      IsSparseQMod P.Δ P.initOrder
        (P.objective - P.lagrangePoly lamStar muStar - C γStar) := by
  have hsosTight : P.IsSOSTight k := SparseCopositiveProblem.isSOSTight_iff.mpr
    ((sosOptVal_eq_momentOptVal_of_isStrictlyFeasible hk hk₀ hΔ hstrict).trans
      (SparseCopositiveProblem.isMomentTight_iff.mp
        (isMomentTight_and_isMinimizer_of_copSOSConvex hΔ hcop hk hk₀ hyStar).1))
  have hopt_eq : P.optVal = (γStar : EReal) :=
    (SparseCopositiveProblem.isSOSTight_iff.mp hsosTight).symm.trans hsosMax.sosOptVal_eq
  have hsos_f := SparseCopositiveProblem.isSOSFeasible_iff.mp
    (SparseCopositiveProblem.isSOSMaximizer_iff.mp hsosMax).1
  refine ⟨hopt_eq, hsosTight, ?_⟩
  rcases Nat.eq_zero_or_pos P.initOrder with h0 | hpos
  · obtain ⟨x₀, hx₀⟩ := hstrict
    have hx₀_f := SparseCopositiveProblem.isStrictlyFeasible_iff.mp hx₀
    let c₀ : ℝ := P.objective.coeff 0
    have hobj_C : P.objective = C c₀ := totalDegree_eq_zero_iff_eq_C.mp
      (by have := P.objective_totalDegree_le_two_mul_initOrder; omega)
    have hopt_c : P.optVal = (c₀ : EReal) := le_antisymm
      (by have h := optVal_le_of_mem
            (SparseCopositiveProblem.mem_feasibleSet_iff.mpr hx₀.isFeasible)
          rwa [hobj_C, eval_C] at h)
      (coe_le_optVal_iff.mpr fun z _ ↦ by rw [hobj_C, eval_C])
    have hγc : γStar = c₀ := EReal.coe_eq_coe_iff.mp (hopt_eq.symm.trans hopt_c)
    let q : MvPolynomial (Fin n) ℝ := -P.lagrangePoly lamStar muStar
    have hq_eq : P.objective - P.lagrangePoly lamStar muStar - C γStar = q := by
      rw [hobj_C, hγc]; dsimp only [q]; abel
    have hq_nn : ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → 0 ≤ eval x q := fun x hx ↦
      hq_eq ▸ hsos_f.2.eval_nonneg hx
    let a₀ : ℝ := ∑ r, lamStar r * P.b r + ∑ r, muStar r * P.d r
    let a : Fin n → ℝ := fun j ↦ -(∑ r, lamStar r * P.A r j + ∑ r, muStar r * P.C r j)
    have hq_aff : ∀ x : Fin n → ℝ, eval x q = a₀ + ∑ j : Fin n, a j * x j := fun x ↦ by
      simp only [q, map_neg, eval_lagrangePoly, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum, a₀, a]
      have hswap : ∀ {k' : ℕ} (c : Fin k' → ℝ) (M : Matrix (Fin k') (Fin n) ℝ),
          ∑ r, ∑ j, c r * (M r j * x j) = ∑ j, (∑ r, c r * M r j) * x j := fun c M ↦ by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
      rw [hswap lamStar P.A, hswap muStar P.C]
      simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
    have ha₀_nn : 0 ≤ a₀ := by
      have h := hq_nn 0 fun _ ↦ le_rfl
      rwa [hq_aff 0, Finset.sum_eq_zero (fun _ _ ↦ mul_zero _), add_zero] at h
    have ha_nn : ∀ j : Fin n, 0 ≤ a j := fun j ↦ by_contra fun hlt ↦ by
      push Not at hlt
      let x : Fin n → ℝ := fun s ↦ if s = j then (a₀ + 1) / (-a j) else 0
      have hval := hq_nn x fun s ↦ by
        dsimp only [x]; split_ifs
        · exact (div_pos (by linarith) (neg_pos.mpr hlt)).le
        · exact le_rfl
      rw [hq_aff x, Finset.sum_eq_single j (fun s _ hs ↦ by simp [x, hs])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hval
      have hneg : a j * x j = -(a₀ + 1) := by simp only [x, ↓reduceIte]; field_simp [hlt.ne]
      linarith
    have hqx₀_le : a₀ + ∑ j, a j * x₀ j ≤ 0 := by
      rw [← hq_aff x₀]; simp only [q, map_neg, eval_lagrangePoly]
      have hA : ∑ r, lamStar r * ((P.A *ᵥ x₀) r - P.b r) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [congrFun hx₀_f.1 r, sub_self, mul_zero]
      have hC : 0 ≤ ∑ r, muStar r * ((P.C *ᵥ x₀) r - P.d r) :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (hsos_f.1 r) (sub_nonneg.mpr (hx₀_f.2.1 r).le)
      linarith
    have hterm_nn : ∀ j, 0 ≤ a j * x₀ j := fun j ↦ mul_nonneg (ha_nn j) (hx₀_f.2.2 j).le
    have hsum_nn : 0 ≤ ∑ j, a j * x₀ j := Finset.sum_nonneg fun j _ ↦ hterm_nn j
    have ha₀_0 : a₀ = 0 := by linarith
    have ha_0 : ∀ j, a j = 0 := fun j ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nn l).mp
        (by linarith) j (Finset.mem_univ j))).resolve_right (hx₀_f.2.2 j).ne'
    have hq_0 : q = 0 := MvPolynomial.funext fun x ↦ by
      rw [hq_aff x, ha₀_0, zero_add, map_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ha_0 j, zero_mul]
    rw [hq_eq, hq_0, h0]; exact isSparseQMod_zero P.Δ 0
  · have hdeg_le : (P.objective - P.lagrangePoly lamStar muStar - C γStar).totalDegree ≤
        2 * P.initOrder := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (P.lagrangePoly _ _), ← map_neg]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        P.objective_totalDegree_le_two_mul_initOrder ((totalDegree_smul_le _ _).trans
          ((lagrangePoly_totalDegree_le P lamStar muStar).trans (by omega))))) ?_)
      rw [totalDegree_C]; exact Nat.zero_le _
    exact isSparseQMod_of_totalDegree_le hsos_f.2 hdeg_le

end CopSOSConvexTightness

/-! ### 4. Example 5.2 and Copositive Tensors -/

section ExamplesAndTensors

private lemma pderiv_ite_one_zero {σ : Type*} (w : σ) (p : Prop) [Decidable p] :
    pderiv w (if p then (1 : MvPolynomial σ ℝ) else 0) = 0 := by split_ifs <;> simp

private lemma isCopSOSConvex_X_add_X_cube {σ : Type*} [Fintype σ] {a b : σ} (hab : a ≠ b) :
    IsCopSOSConvex ((X a + X b : MvPolynomial σ ℝ) ^ 3) := by
  classical
  let v : σ → ℝ := fun u ↦ if u = a ∨ u = b then Real.sqrt 6 else 0
  let M : Matrix σ σ (MvPolynomial σ ℝ) := (Matrix.vecMulVec v v).map C
  have hM : IsSOSMatrix M := isSOSMatrix_map_C_of_posSemidef
    (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v)
  refine ⟨0, fun l ↦ if l = a ∨ l = b then M else 0, isSOSMatrix_zero,
    fun l ↦ by dsimp only; split_ifs with hl <;> [exact hM; exact isSOSMatrix_zero], ?_⟩
  have hp1 : ∀ u : σ, pderiv u ((X a + X b : MvPolynomial σ ℝ) ^ 3) =
      C 3 * (X a + X b) ^ 2 * ((if a = u then 1 else 0) + (if b = u then 1 else 0)) := fun u ↦ by
    rw [pderiv_pow, map_add, pderiv_X_ite, pderiv_X_ite, ← map_natCast C, Nat.cast_ofNat,
      show (3 - 1 : ℕ) = 2 from rfl]
  have h1 : ∀ z : σ, z = a ∨ z = b → (if a = z then (1 : MvPolynomial σ ℝ) else 0) +
      (if b = z then 1 else 0) = 1 := by rintro z (rfl | rfl) <;> simp [hab, Ne.symm hab]
  have h0 : ∀ z : σ, ¬(z = a ∨ z = b) → (if a = z then (1 : MvPolynomial σ ℝ) else 0) +
      (if b = z then 1 else 0) = 0 := fun z hz ↦
    by simp only [not_or] at hz; simp [Ne.symm hz.1, Ne.symm hz.2]
  refine Matrix.ext fun w u ↦ ?_
  simp only [hessianMatrix_apply, hp1, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
    map_add, pderiv_X_ite, pderiv_ite_one_zero, Nat.cast_ofNat, Matrix.add_apply,
    Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : (∑ l : σ, (X l : MvPolynomial σ ℝ) * (if l = a ∨ l = b then M else 0) w u) =
      (X a + X b) * M w u := by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset σ)) (fun l _ hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl; simp [hl.1, hl.2]),
      Finset.sum_pair hab]; simp [add_mul]
  rw [hsum, show (2 - 1 : ℕ) = 1 from rfl]
  simp only [M, Matrix.map_apply, Matrix.vecMulVec_apply, map_mul, v]
  by_cases hw : w = a ∨ w = b <;> by_cases hu : u = a ∨ u = b
  · simp only [hw, hu, ↓reduceIte, h1 _ hw, h1 _ hu, mul_one, ← map_mul,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    have h32 : (C 3 : MvPolynomial σ ℝ) * 2 = C 6 := by
      rw [show (2 : MvPolynomial σ ℝ) = C 2 from rfl, ← map_mul]; norm_num
    linear_combination (X a + X b) * h32
  all_goals first | simp [hu, h0 _ hu] | simp [hw, h0 _ hw]

private lemma isCopSOSConvex_X_sub_X_pow_four {σ : Type*} [Fintype σ] {b c : σ} :
    IsCopSOSConvex ((X b - X c : MvPolynomial σ ℝ) ^ 4) := by
  classical
  let V : Matrix (Fin 1) σ (MvPolynomial σ ℝ) := Matrix.of fun _ u ↦
    C (Real.sqrt 12) * (X b - X c) * ((if b = u then 1 else 0) - (if c = u then 1 else 0))
  refine IsSOSConvex.isCopSOSConvex ⟨1, V, Matrix.ext fun w u ↦ ?_⟩
  have hp1 : ∀ s : σ, pderiv s ((X b - X c : MvPolynomial σ ℝ) ^ 4) =
      C 4 * (X b - X c) ^ 3 * ((if b = s then 1 else 0) - (if c = s then 1 else 0)) := fun s ↦ by
    rw [pderiv_pow, map_sub, pderiv_X_ite, pderiv_X_ite, ← map_natCast C, Nat.cast_ofNat,
      show (4 - 1 : ℕ) = 3 from rfl]
  simp only [hessianMatrix_apply, hp1, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
    map_sub, pderiv_X_ite, pderiv_ite_one_zero, Nat.cast_ofNat, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.transpose_apply, V, Matrix.of_apply]
  rw [show (3 - 1 : ℕ) = 2 from rfl]
  have h12 : (C (Real.sqrt 12) : MvPolynomial σ ℝ) * C (Real.sqrt 12) = C 4 * 3 := by
    rw [← map_mul, Real.mul_self_sqrt (by norm_num),
      show (3 : MvPolynomial σ ℝ) = C 3 from rfl, ← map_mul]; norm_num
  trans (C 4 * 3) * (X b - X c) ^ 2 * ((if b = w then 1 else 0) - if c = w then 1 else 0) *
      ((if b = u then 1 else 0) - if c = u then 1 else 0)
  · ring
  · rw [← h12]; ring

private lemma example52_block_deg {σ : Type*} (a b : σ) {r : MvPolynomial σ ℝ}
    (hr : r.totalDegree ≤ 5) :
    ((X a + X b : MvPolynomial σ ℝ) ^ 3 + X a ^ 5 + X b ^ 2 + r).totalDegree ≤ 6 := by
  have hX : ∀ z : σ, (X z : MvPolynomial σ ℝ).totalDegree ≤ 1 := fun z ↦ (totalDegree_X z).le
  have h1 := (totalDegree_pow _ 3).trans (Nat.mul_le_mul_left 3 ((totalDegree_add _ _).trans
    (max_le (hX a) (hX b))))
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ((totalDegree_add
    _ _).trans (max_le (h1.trans (by omega)) (((totalDegree_pow _ 5).trans
      (Nat.mul_le_mul_left 5 (hX a))).trans (by omega))))
    (((totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hX b))).trans (by omega))))
    (hr.trans (by omega)))

/-- Clique family `Δ₁ = {0,1,2}`, `Δ₂ = {2,3,4}`, `Δ₃ = {4,5,6}`, `Δ₄ = {6,7}` of Example 5.2. -/
@[expose] def example52Clique : Fin 4 → Finset (Fin 8)
  | 0 => {0, 1, 2} | 1 => {2, 3, 4} | 2 => {4, 5, 6} | 3 => {6, 7}

/-- The 8-variable degree-5 sparse copositive polynomial optimization problem of Example 5.2. -/
@[expose] noncomputable def example52Problem : SparseCopositiveProblem 8 4 1 1 where
  Δ := example52Clique
  f
    | 0 => (X ⟨0, by decide⟩ + X ⟨1, by decide⟩) ^ 3 + X ⟨0, by decide⟩ ^ 5 +
        X ⟨1, by decide⟩ ^ 2 + (X ⟨1, by decide⟩ - X ⟨2, by decide⟩) ^ 4
    | 1 => (X ⟨2, by decide⟩ + X ⟨3, by decide⟩) ^ 3 + X ⟨2, by decide⟩ ^ 5 +
        X ⟨3, by decide⟩ ^ 2 + (X ⟨3, by decide⟩ - X ⟨4, by decide⟩) ^ 4
    | 2 => (X ⟨4, by decide⟩ + X ⟨5, by decide⟩) ^ 3 + X ⟨4, by decide⟩ ^ 5 +
        X ⟨5, by decide⟩ ^ 2 + (X ⟨5, by decide⟩ - X ⟨6, by decide⟩) ^ 4
    | 3 => (X ⟨6, by decide⟩ + X ⟨7, by decide⟩) ^ 3 + X ⟨6, by decide⟩ ^ 5 +
        X ⟨7, by decide⟩ ^ 2 + X ⟨7, by decide⟩ ^ 3
  A := Matrix.of fun _ j ↦ (j.1 + 1 : ℝ); b := ![1]
  C := Matrix.of fun _ j ↦ if Even j.1 then 1 else -1; d := ![0]

/-- **Example 5.2**: `example52Clique` is a clique cover, every
objective block `example52Problem.f i` is cop-SOS-convex, `example52Problem.initOrder ≤ 3`, and
`example52Problem` is strictly feasible. -/
theorem example52_isCopSOSConvex :
    IsCliqueCover example52Problem.Δ ∧
      (∀ i : Fin 4, IsCopSOSConvex (example52Problem.f i)) ∧
      example52Problem.initOrder ≤ 3 ∧
      ∃ x₀ : Fin 8 → ℝ, example52Problem.IsStrictlyFeasible x₀ := by
  have hbase : ∀ {i : Fin 4} {a b : example52Clique i}, a ≠ b →
      IsCopSOSConvex ((X a + X b : MvPolynomial (example52Clique i) ℝ) ^ 3 + X a ^ 5 + X b ^ 2) :=
    fun hab ↦ ((isCopSOSConvex_X_add_X_cube hab).add (isCopSOSConvex_X_pow _ 5)).add
      (isCopSOSConvex_X_pow _ 2)
  refine ⟨isCliqueCover_iff.mpr fun j ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases j <;> first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  · dsimp only [example52Problem]; fin_cases i
    · exact (hbase (ne_of_apply_ne Subtype.val (by decide))).add isCopSOSConvex_X_sub_X_pow_four
    · exact (hbase (ne_of_apply_ne Subtype.val (by decide))).add isCopSOSConvex_X_sub_X_pow_four
    · exact (hbase (ne_of_apply_ne Subtype.val (by decide))).add isCopSOSConvex_X_sub_X_pow_four
    · exact (hbase (ne_of_apply_ne Subtype.val (by decide))).add (isCopSOSConvex_X_pow _ 3)
  · refine example52Problem.initOrder_le_iff.mpr ?_
    rw [SparseCopositiveProblem.objective_def]; refine totalDegree_finsetSum_le fun i _ ↦ ?_
    have hsub : ∀ {i : Fin 4} (a b : example52Clique i),
        ((X a - X b : MvPolynomial (example52Clique i) ℝ) ^ 4).totalDegree ≤ 5 := fun a b ↦
      (totalDegree_pow _ 4).trans ((Nat.mul_le_mul_left 4 ((totalDegree_sub _ _).trans
        (max_le (totalDegree_X _).le (totalDegree_X _).le))).trans (by decide))
    rw [liftPoly_totalDegree]; dsimp only [example52Problem]; fin_cases i
    · exact example52_block_deg _ _ (hsub (⟨1, by decide⟩ : example52Clique 0) ⟨2, by decide⟩)
    · exact example52_block_deg _ _ (hsub (⟨3, by decide⟩ : example52Clique 1) ⟨4, by decide⟩)
    · exact example52_block_deg _ _ (hsub (⟨5, by decide⟩ : example52Clique 2) ⟨6, by decide⟩)
    · exact example52_block_deg _ _ ((totalDegree_pow _ 3).trans
        ((Nat.mul_le_mul_left 3 (totalDegree_X _).le).trans (by decide)))
  · refine ⟨![7 / 96, 1 / 24, 1 / 24, 1 / 32, 1 / 32, 1 / 48, 1 / 48, 1 / 48],
      SparseCopositiveProblem.isStrictlyFeasible_iff.mpr
        ⟨by ext r; fin_cases r; simp [example52Problem, Matrix.mulVec, dotProduct,
            Fin.sum_univ_eight]; norm_num,
          fun r ↦ by fin_cases r; simp [example52Problem, Matrix.mulVec, dotProduct,
            Fin.sum_univ_eight, Nat.even_iff]; norm_num,
          fun j ↦ by fin_cases j <;> norm_num⟩⟩

/-- A polynomial `p ∈ ℝ[x_1, ..., x_n]` is *copositive* if `0 ≤ eval x p` on `ℝ_+^n`. -/
@[expose] def IsCopositiveForm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → 0 ≤ eval x p
/-- Definitional formula for `Papers.arxiv_2604_00180.IsCopositiveForm`. -/
theorem isCopositiveForm_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsCopositiveForm p = (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → 0 ≤ eval x p) := rfl
@[grind =] theorem isCopositiveForm_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsCopositiveForm p ↔ ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → 0 ≤ eval x p := Iff.rfl
/-- Homogeneous polynomial `𝒜(x) = ∑_{i_1, ..., i_d} 𝒜_{i_1 ... i_d} x_{i_1} ⋯ x_{i_d}`
associated to a `d`th-order `n`-dimensional tensor `𝒜` (Eq. (5.3)). -/
@[expose] noncomputable def tensorPoly {d n : ℕ} (A : (Fin d → Fin n) → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ idx : Fin d → Fin n, C (A idx) * ∏ k : Fin d, X (idx k)
/-- Definitional formula for `Papers.arxiv_2604_00180.tensorPoly`. -/
theorem tensorPoly_def {d n : ℕ} (A : (Fin d → Fin n) → ℝ) :
    tensorPoly A = ∑ idx : Fin d → Fin n, C (A idx) * ∏ k : Fin d, X (idx k) := rfl
/-- A tensor `𝒜` is *copositive* if `tensorPoly A` is copositive (Eq. (5.4)). -/
@[expose] def IsCopositiveTensor {d n : ℕ} (A : (Fin d → Fin n) → ℝ) : Prop :=
  IsCopositiveForm (tensorPoly A)
/-- Definitional formula for `Papers.arxiv_2604_00180.IsCopositiveTensor`. -/
theorem isCopositiveTensor_def {d n : ℕ} (A : (Fin d → Fin n) → ℝ) :
    IsCopositiveTensor A = IsCopositiveForm (tensorPoly A) := rfl
@[simp, grind =] theorem isCopositiveTensor_iff {d n : ℕ} {A : (Fin d → Fin n) → ℝ} :
    IsCopositiveTensor A ↔ IsCopositiveForm (tensorPoly A) := Iff.rfl
/-- Standard-simplex problem `min { p(x) | ∑ j, x j = 1, x ≥ 0 }` (Eq. (5.4)). -/
@[expose] noncomputable def simplexProblem {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    SparseCopositiveProblem n 1 1 0 where
  Δ := fun _ ↦ Finset.univ
  f := fun _ ↦ MvPolynomial.rename (fun j ↦ ⟨j, Finset.mem_univ j⟩) p
  A := Matrix.of fun _ _ ↦ 1; b := ![1]; C := 0; d := 0
/-- The objective of `simplexProblem p` equals `p`. -/
@[simp] theorem simplexProblem_objective {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (simplexProblem p).objective = p := by
  rw [SparseCopositiveProblem.objective_def, Fin.sum_univ_one]
  exact MvPolynomial.funext fun x ↦ by
    change eval x (liftPoly (Finset.univ : Finset (Fin n)) (MvPolynomial.rename _ p)) = eval x p
    rw [eval_liftPoly, MvPolynomial.eval_rename]; simp [Function.comp_def]
/-- **Simplex Equivalence for Copositive Forms and Tensors (Eq. (5.4))**: a homogeneous
polynomial `p` of degree `d ≥ 1` is copositive iff `0 ≤ (simplexProblem p).optVal`. -/
theorem isCopositiveForm_iff_simplexProblem_optVal_nonneg {n d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    IsCopositiveForm p ↔ 0 ≤ (simplexProblem p).optVal := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, coe_le_optVal_iff]
  simp only [simplexProblem_objective, isCopositiveForm_iff]
  refine ⟨fun hcop x hx ↦ hcop x (SparseCopositiveProblem.isFeasible_iff.mp
    (SparseCopositiveProblem.mem_feasibleSet_iff.mp hx)).2.2, fun hsimp x hx ↦ ?_⟩
  let s : ℝ := ∑ j : Fin n, x j
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hx j) with hs0 | hs_pos
  · have hx0 : x = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hx j').mp hs0.symm j (Finset.mem_univ j)
    subst hx0; simpa only [zero_smul, smul_eq_mul, zero_pow (by omega : d ≠ 0), zero_mul,
      mul_zero] using (MvPolynomial.IsHomogeneous.eval_smul hp (0 : ℝ) (0 : Fin n → ℝ)).ge
  · have hval := hsimp (s⁻¹ • x) <| by
      rw [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff]
      refine ⟨by ext r; fin_cases r; simp [simplexProblem, Matrix.mulVec, dotProduct,
        ← Finset.mul_sum, s, inv_mul_cancel₀ hs_pos.ne'],
        fun r ↦ r.elim0, fun j ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx j)⟩
    have hev : eval (s⁻¹ • x) p = s⁻¹ ^ d * eval x p := by
      simpa only [smul_eq_mul, mul_comm (eval x p)] using hp.eval_smul s⁻¹ x
    rw [hev] at hval; have hmul := mul_nonneg (pow_pos hs_pos d).le hval
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul] at hmul
end ExamplesAndTensors
end Papers.arxiv_2604_00180
end
