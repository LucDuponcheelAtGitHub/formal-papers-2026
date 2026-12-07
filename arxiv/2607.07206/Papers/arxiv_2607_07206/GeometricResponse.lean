module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07206.OptimalReplication
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Moments.SubGaussian

/-!
# Structured Geometric Response Classes, Trajectory Complexity, and Diagonal Sign Null

This module formalizes Section 7, Appendix C.9, and Appendix D of Zavier Li, *Causal Optimizer
Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions*
(`arXiv:2607.07206v2`), under standard Lean axioms:

1. Full-SPD geometricization and critical-point boundary (Proposition 2, Corollary 2,
   `critical_point_pure_geometric_eq_zero`, App D.1--D.2).
2. Positive diagonal expressivity, closed-form residual, non-attainment on zero-update coordinates,
   and bounded-diagonal projection (Propositions 3--4, App D.3--D.4).
3. Block-diagonal positive definiteness and block expressivity (Proposition 5, App D.5).
4. Path-variation continuity and convexity, compact convex sufficient condition for
   `restrictedResponseClass`, bounded-diagonal and layer-scalar instantiations, Theorem 4(i)
   specialization, trajectory shadowing, and `trajectoryExplanationRate` bounds (Section 7.2).
5. Analytic diagonal sign null: bridge from independent symmetric gradient signs to weighted
   Bernoulli sums, mean `1/2`, variance, weighted Hoeffding bound, and convergence in probability
   as effective dimension tends to infinity (Appendix C.9).

## Source correspondence

* `sections/07_geometric_response_classes.tex`.
* `appendix/d_geometry_proofs.tex` (`\label{prop:bounded-diagonal-residual}`, D.1--D.5).
* `appendix/c_observation_proof.tex` (Section C.9, lines 246--274).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open MeasureTheory ProbabilityTheory Matrix Finset Set Filter VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Full-SPD geometricization and critical-point boundary (Prop 2, Cor 2) -/

private lemma inner_euclidean_eq_dot {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Proposition 2 (Full-SPD geometricization)**: for nonzero $g$ and $u$, there exists
$P \succ 0$ with $u = -P g$ iff $\langle g, u \rangle < 0$. -/
theorem fullSPD_geometricization_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g u : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    (∃ P : Matrix ι ι ℝ, P.PosDef ∧ u = -(P.toEuclideanLin g)) ↔ ⟪g, u⟫_ℝ < 0 := by
  classical
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [inner_neg_right, inner_euclidean_eq_dot]
    have hg0 : g.ofLp ≠ 0 := fun h ↦ hg (PiLp.ext fun i ↦ congrFun h i)
    have hpos : 0 < g.ofLp ⬝ᵥ (P *ᵥ g.ofLp) := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_pos hg0
    exact neg_lt_zero.mpr hpos
  · intro hgu
    let b : ι → ℝ := -u.ofLp; let α : ℝ := -⟪g, u⟫_ℝ
    have hα : 0 < α := neg_pos.mpr hgu
    have hg_sq : 0 < g.ofLp ⬝ᵥ g.ofLp := by
      rw [← inner_euclidean_eq_dot, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hgb : g.ofLp ⬝ᵥ b = α := by simp only [α, b, dotProduct_neg, inner_euclidean_eq_dot]
    let γ : ℝ := α / (2 * (g.ofLp ⬝ᵥ g.ofLp))
    have hγ : 0 < γ := div_pos hα (mul_pos zero_lt_two hg_sq)
    let v : ι → ℝ := b - γ • g.ofLp
    let P : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) + (2 / α) • Matrix.vecMulVec v v
    have hP_herm : P.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext i j
      simp [P, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    have hvv_mul : ∀ x : ι → ℝ, Matrix.vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := fun x ↦ by
      ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hP_pd : P.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_herm fun x hx ↦ ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hx_sq : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      have hquad : star x ⬝ᵥ (P *ᵥ x) = γ * (x ⬝ᵥ x) + (2 / α) * (v ⬝ᵥ x) ^ 2 := by
        simp only [star_trivial, P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hvv_mul, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm x v, sq]
      rw [hquad]
      linarith [mul_pos hγ hx_sq, mul_nonneg (by positivity : 0 ≤ 2 / α) (sq_nonneg (v ⬝ᵥ x))]
    refine ⟨P, hP_pd, PiLp.ext fun i ↦ ?_⟩
    have hvg : v ⬝ᵥ g.ofLp = α / 2 := by
      dsimp only [v, γ]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm b g.ofLp, hgb]
      have hg0 : g.ofLp ⬝ᵥ g.ofLp ≠ 0 := hg_sq.ne'; field_simp [hg0]; ring
    have hPgi : (P *ᵥ g.ofLp) i = b i := by
      simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvv_mul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hvg]
      have hα0 : α ≠ 0 := hα.ne'
      rw [show (2 / α) * ((α / 2) * v i) = v i by field_simp [hα0]]; simp [v]
    change u.ofLp i = -((P *ᵥ g.ofLp) i); simp [hPgi, b]

/-- At a critical point $g = 0$, every matrix update $-P g$ vanishes by linearity. -/
theorem critical_point_pure_geometric_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι} (hg : g = 0) (P : Matrix ι ι ℝ) :
    -(P.toEuclideanLin g) = 0 := by rw [hg, map_zero, neg_zero]

/-- **Corollary 2 (Critical-point boundary)**: if $g = 0$ and $u \ne 0$, no matrix $P$ satisfies
$u = -P g$, and every decomposition $u = -P g + r$ requires $r \ne 0$. -/
theorem critical_boundary_not_geometric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g u : EuclideanSpace ℝ ι} (hg : g = 0) (hu : u ≠ 0) :
    (¬ ∃ P : Matrix ι ι ℝ, u = -(P.toEuclideanLin g)) ∧
      ∀ (P : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι), u = -(P.toEuclideanLin g) + r → r ≠ 0 :=
  ⟨fun ⟨P, hP⟩ ↦ hu (hP.trans (critical_point_pure_geometric_eq_zero hg P)),
    fun P r hur hr0 ↦ hu (by simpa [critical_point_pure_geometric_eq_zero hg P, hr0] using hur)⟩

/-! ### 2. Positive diagonal expressivity, residual, and bounded projection (Props 3--4) -/

private lemma diagonal_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (g : EuclideanSpace ℝ ι) (i : ι) :
    ((Matrix.diagonal p).toEuclideanLin g).ofLp i = p i * g.ofLp i :=
  Matrix.mulVec_diagonal p g.ofLp i

/-- **Proposition 3 (Diagonal expressivity)**: exact expression $u = -\mathrm{diag}(p) g$ with
$p_i > 0$ holds iff $g_i = 0 \implies u_i = 0$ and $g_i \ne 0 \implies u_i g_i < 0$ for all $i$. -/
theorem diagonal_expressivity_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g u : EuclideanSpace ℝ ι) :
    (∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ u = -((Matrix.diagonal p).toEuclideanLin g)) ↔
      ∀ i, (g.ofLp i = 0 → u.ofLp i = 0) ∧ (g.ofLp i ≠ 0 → u.ofLp i * g.ofLp i < 0) := by
  constructor
  · rintro ⟨p, hp, rfl⟩ i; simp only [PiLp.neg_apply, diagonal_toEuclideanLin_apply]
    exact ⟨fun hg0 ↦ by simp [hg0], fun hgn0 ↦ by nlinarith [hp i, sq_pos_of_ne_zero hgn0]⟩
  · intro hcoord
    refine ⟨fun i ↦ if g.ofLp i = 0 then 1 else -(u.ofLp i) / g.ofLp i, fun i ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hg0
      · exact zero_lt_one
      · rw [show -(u.ofLp i) / g.ofLp i = -(u.ofLp i * g.ofLp i) / g.ofLp i ^ 2 by
          field_simp [hg0]]
        exact div_pos (neg_pos.mpr ((hcoord i).2 hg0)) (sq_pos_of_ne_zero hg0)
    · ext i; simp only [PiLp.neg_apply, diagonal_toEuclideanLin_apply]
      split_ifs with hg0
      · simp [hg0, (hcoord i).1 hg0]
      · field_simp [hg0]

/-- Diagonal expressivity phrased directly via `Matrix.PosDef` for diagonal matrices. -/
theorem diagonal_posDef_expressivity_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g u : EuclideanSpace ℝ ι) :
    (∃ P : Matrix ι ι ℝ, P.PosDef ∧ (∃ p : ι → ℝ, P = Matrix.diagonal p) ∧
        u = -(P.toEuclideanLin g)) ↔
      ∀ i, (g.ofLp i = 0 → u.ofLp i = 0) ∧ (g.ofLp i ≠ 0 → u.ofLp i * g.ofLp i < 0) := by
  rw [← diagonal_expressivity_iff g u]
  exact ⟨fun ⟨P, hP, ⟨p, hp⟩, hu⟩ ↦ ⟨p, Matrix.posDef_diagonal_iff.mp (hp ▸ hP), hp ▸ hu⟩,
    fun ⟨p, hp, hu⟩ ↦ ⟨Matrix.diagonal p, Matrix.posDef_diagonal_iff.mpr hp, ⟨p, rfl⟩, hu⟩⟩

/-- Unbounded positive diagonal squared residual
$\rho_{\mathrm{diag}}(u; g)^2 = \inf_{p_i > 0} \|u + \mathrm{diag}(p) g\|^2$. -/
noncomputable def diagonalResidualSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u g : EuclideanSpace ℝ ι) : ℝ :=
  sInf {d : ℝ | ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
    ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = d}

/-- Definitional unfolding of `diagonalResidualSq`. -/
theorem diagonalResidualSq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u g : EuclideanSpace ℝ ι) :
    diagonalResidualSq u g = sInf {d : ℝ | ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
      ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = d} := by rfl

private lemma norm_sq_add_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u g : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 =
      ∑ i : ι, (u.ofLp i + p i * g.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [diagonal_toEuclideanLin_apply]

private noncomputable def diagCoordTarget (u_i g_i : ℝ) : ℝ :=
  @ite ℝ (g_i = 0) (Classical.propDecidable _) (u_i ^ 2)
    (@ite ℝ (0 < u_i * g_i) (Classical.propDecidable _) (u_i ^ 2) 0)

private lemma diagCoordTarget_le {a b p : ℝ} (hp : 0 < p) :
    diagCoordTarget a b ≤ (a + p * b) ^ 2 := by
  classical
  dsimp only [diagCoordTarget]; split_ifs with hb _
  · simp [hb]
  · nlinarith [sq_nonneg (p * b)]
  · exact sq_nonneg _

private lemma sum_diagCoordTarget_eq {ι : Type*} [Fintype ι] (u g : EuclideanSpace ℝ ι) :
    (∑ i : ι, diagCoordTarget (u.ofLp i) (g.ofLp i)) =
      (∑ i ∈ @Finset.filter ι (fun i ↦ g.ofLp i = 0) (Classical.decPred _) Finset.univ,
        u.ofLp i ^ 2) +
      (∑ i ∈ @Finset.filter ι (fun i ↦ g.ofLp i ≠ 0 ∧ 0 < u.ofLp i * g.ofLp i)
        (Classical.decPred _) Finset.univ, u.ofLp i ^ 2) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [diagCoordTarget]
  by_cases hg0 : g.ofLp i = 0 <;> by_cases hpos : 0 < u.ofLp i * g.ofLp i <;> simp [hg0, hpos]

/-- **Proposition 3 (Closed-form diagonal residual)**:
$\rho_{\mathrm{diag}}(u; g)^2 = \sum_{i : g_i = 0} u_i^2 + \sum_{i : g_i \ne 0,\, u_i g_i > 0}
u_i^2$. -/
theorem diagonalResidualSq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u g : EuclideanSpace ℝ ι) :
    diagonalResidualSq u g =
      (∑ i ∈ @Finset.filter ι (fun i ↦ g.ofLp i = 0) (Classical.decPred _) Finset.univ,
        u.ofLp i ^ 2) +
      (∑ i ∈ @Finset.filter ι (fun i ↦ g.ofLp i ≠ 0 ∧ 0 < u.ofLp i * g.ofLp i)
        (Classical.decPred _) Finset.univ, u.ofLp i ^ 2) := by
  classical
  rw [diagonalResidualSq_def, ← sum_diagCoordTarget_eq u g]
  let S_diag : Set ℝ := {d : ℝ | ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
    ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = d}
  have hS_ne : S_diag.Nonempty := ⟨_, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hS_ne ?_)
  · let S : ℝ := ∑ i : ι, (2 * |u.ofLp i * g.ofLp i| + g.ofLp i ^ 2)
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sq_nonneg _)
    let M : ℝ := 1 + S
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    let t : ℝ := min 1 (ε / (2 * M))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (mul_pos zero_lt_two hM_pos))
    let p : ι → ℝ := fun i ↦
      if g.ofLp i = 0 then 1 else if u.ofLp i * g.ofLp i < 0 then -(u.ofLp i) / g.ofLp i else t
    have hp_pos : ∀ i, 0 < p i := fun i ↦ by
      dsimp only [p]; split_ifs with hg0 hneg
      · exact zero_lt_one
      · rw [show -(u.ofLp i) / g.ofLp i = -(u.ofLp i * g.ofLp i) / g.ofLp i ^ 2 by field_simp [hg0]]
        exact div_pos (neg_pos.mpr hneg) (sq_pos_of_ne_zero hg0)
      · exact ht_pos
    have hcoord_le : ∀ i : ι, (u.ofLp i + p i * g.ofLp i) ^ 2 ≤
        diagCoordTarget (u.ofLp i) (g.ofLp i) + t * (2 * |u.ofLp i * g.ofLp i| + g.ofLp i ^ 2) :=
      fun i ↦ by
        have htn : 0 ≤ t * (2 * |u.ofLp i * g.ofLp i| + g.ofLp i ^ 2) :=
          mul_nonneg ht_pos.le (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sq_nonneg _))
        dsimp only [p, diagCoordTarget]
        by_cases hg0 : g.ofLp i = 0
        · simp [hg0]
        · by_cases hneg : u.ofLp i * g.ofLp i < 0
          · have hz : u.ofLp i + (-(u.ofLp i) / g.ofLp i) * g.ofLp i = 0 := by
              field_simp [hg0]; ring
            simp only [hg0, ↓reduceIte, hneg, not_lt.mpr hneg.le, hz, zero_pow two_ne_zero,
              zero_add]; exact htn
          · have hge : 0 ≤ u.ofLp i * g.ofLp i := not_lt.mp hneg
            have ht1 : t ≤ 1 := min_le_left _ _
            have hbound : 2 * (u.ofLp i * g.ofLp i) + t * g.ofLp i ^ 2 ≤
                2 * |u.ofLp i * g.ofLp i| + g.ofLp i ^ 2 := by
              nlinarith [le_abs_self (u.ofLp i * g.ofLp i), sq_nonneg (g.ofLp i)]
            rcases eq_or_lt_of_le hge with heq0 | hpos
            · have hu0 : u.ofLp i = 0 := (mul_eq_zero.mp heq0.symm).resolve_right hg0
              simp only [hg0, ↓reduceIte, hu0, zero_mul, lt_irrefl, zero_add, abs_zero, mul_zero]
              nlinarith [sq_nonneg (g.ofLp i)]
            · simp only [hg0, ↓reduceIte, hneg, hpos]
              rw [show (u.ofLp i + t * g.ofLp i) ^ 2 =
                  u.ofLp i ^ 2 + t * (2 * (u.ofLp i * g.ofLp i) + t * g.ofLp i ^ 2) by ring]
              nlinarith
    have hsum_le : ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 ≤
        (∑ i : ι, diagCoordTarget (u.ofLp i) (g.ofLp i)) + t * S := by
      rw [norm_sq_add_diagonal]
      refine (Finset.sum_le_sum fun i _ ↦ hcoord_le i).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htS : t * S ≤ ε / 2 := by
      calc t * S ≤ (ε / (2 * M)) * M := mul_le_mul (min_le_right _ _)
            (by dsimp only [M]; linarith) hS_nn (div_pos hε (mul_pos zero_lt_two hM_pos)).le
        _ = ε / 2 := by have hM0 : M ≠ 0 := hM_pos.ne'; field_simp [hM0]
    have hinf : sInf S_diag ≤ ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 :=
      csInf_le ⟨(0 : ℝ), by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨p, hp_pos, rfl⟩
    linarith
  · rintro _ ⟨p, hp, rfl⟩; rw [norm_sq_add_diagonal]
    exact Finset.sum_le_sum fun i _ ↦ diagCoordTarget_le (hp i)

/-- **Proposition 3 (Coordinatewise non-attainment)**: if $g_i \ne 0$ and $u_i = 0$, the
coordinate squared-residual infimum over $p_i > 0$ is $0$ and is never attained. -/
theorem diagonalResidualSq_coord_nonattainment {ι : Type*} {g u : EuclideanSpace ℝ ι}
    {i : ι} (hg : g.ofLp i ≠ 0) (hu : u.ofLp i = 0) :
    sInf {d : ℝ | ∃ t : ℝ, 0 < t ∧ (u.ofLp i + t * g.ofLp i) ^ 2 = d} = 0 ∧
      ∀ t : ℝ, 0 < t → 0 < (u.ofLp i + t * g.ofLp i) ^ 2 := by
  have hpos : ∀ t : ℝ, 0 < t → 0 < (u.ofLp i + t * g.ofLp i) ^ 2 := fun t ht ↦ by
    rw [hu, zero_add]; exact sq_pos_of_ne_zero (mul_ne_zero ht.ne' hg)
  refine ⟨le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf ⟨_, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _)), hpos⟩
  let t : ℝ := √(ε / 2) / |g.ofLp i|
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (half_pos hε)) (abs_pos.mpr hg)
  have hval : (u.ofLp i + t * g.ofLp i) ^ 2 = ε / 2 := by
    rw [hu, zero_add, mul_pow, div_pow, Real.sq_sqrt (half_pos hε).le, sq_abs]
    have hg2 : g.ofLp i ^ 2 ≠ 0 := pow_ne_zero 2 hg; field_simp [hg2]
  have hle : sInf {d : ℝ | ∃ t : ℝ, 0 < t ∧ (u.ofLp i + t * g.ofLp i) ^ 2 = d} ≤
      (u.ofLp i + t * g.ofLp i) ^ 2 :=
    csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨t, ht_pos, rfl⟩
  linarith

/-- **Proposition 3 (Global non-attainment)**: whenever some coordinate satisfies $g_i \ne 0$ and
$u_i = 0$, every $p > 0$ has squared residual strictly above `diagonalResidualSq u g`. -/
theorem diagonalResidualSq_not_attained_of_exists_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g u : EuclideanSpace ℝ ι} (h : ∃ i, g.ofLp i ≠ 0 ∧ u.ofLp i = 0) :
    (∀ p : ι → ℝ, (∀ i, 0 < p i) →
        diagonalResidualSq u g < ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2) ∧
      ¬ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = diagonalResidualSq u g := by
  have hstrict : ∀ p : ι → ℝ, (∀ i, 0 < p i) →
      diagonalResidualSq u g < ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 := fun p hp ↦ by
    rcases h with ⟨i₀, hg0, hu0⟩
    rw [diagonalResidualSq_eq_sum, ← sum_diagCoordTarget_eq, norm_sq_add_diagonal]
    refine Finset.sum_lt_sum (fun i _ ↦ diagCoordTarget_le (hp i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have htarg : diagCoordTarget (u.ofLp i₀) (g.ofLp i₀) = 0 := by
      classical
      simp [diagCoordTarget, hg0, hu0]
    rw [htarg, hu0, zero_add]; exact sq_pos_of_ne_zero (mul_ne_zero (hp i₀).ne' hg0)
  exact ⟨hstrict, fun ⟨p, hp, heq⟩ ↦ (hstrict p hp).ne' heq⟩

/-- Bounded positive diagonal squared residual
$\rho_{\mathrm{diag}^{[\lambda, L]}, I}(u; g)^2$. -/
noncomputable def boundedDiagonalResidualSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam L : ℝ) (u g : EuclideanSpace ℝ ι) : ℝ :=
  sInf {d : ℝ | ∃ p : ι → ℝ, (∀ i, p i ∈ Set.Icc lam L) ∧
    ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = d}

/-- Definitional unfolding of `boundedDiagonalResidualSq`. -/
theorem boundedDiagonalResidualSq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam L : ℝ) (u g : EuclideanSpace ℝ ι) :
    boundedDiagonalResidualSq lam L u g = sInf {d : ℝ | ∃ p : ι → ℝ, (∀ i, p i ∈ Set.Icc lam L) ∧
      ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = d} := by rfl

/-- Optimal bounded-diagonal weight $p_i^\star = \min\{L, \max\{\lambda, -u_i / g_i\}\}$. -/
noncomputable def boundedDiagonalOptWeight {ι : Type*} (lam L : ℝ)
    (u g : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  @ite ℝ (g.ofLp i = 0) (Classical.propDecidable _) lam
    (min L (max lam (-(u.ofLp i) / g.ofLp i)))

/-- Definitional unfolding of `boundedDiagonalOptWeight`. -/
theorem boundedDiagonalOptWeight_def {ι : Type*} (lam L : ℝ) (u g : EuclideanSpace ℝ ι) :
    boundedDiagonalOptWeight lam L u g = fun i ↦ @ite ℝ (g.ofLp i = 0) (Classical.propDecidable _)
      lam (min L (max lam (-(u.ofLp i) / g.ofLp i))) := by rfl

/-- Evaluation of `boundedDiagonalOptWeight` when $g_i = 0$. -/
@[simp] theorem boundedDiagonalOptWeight_apply_eq_zero {ι : Type*} (lam L : ℝ)
    {u g : EuclideanSpace ℝ ι} {i : ι} (hg : g.ofLp i = 0) :
    boundedDiagonalOptWeight lam L u g i = lam := by
  classical
  simp [boundedDiagonalOptWeight, hg]

/-- Evaluation of `boundedDiagonalOptWeight` when $g_i \ne 0$. -/
@[simp] theorem boundedDiagonalOptWeight_apply_ne_zero {ι : Type*} (lam L : ℝ)
    {u g : EuclideanSpace ℝ ι} {i : ι} (hg : g.ofLp i ≠ 0) :
    boundedDiagonalOptWeight lam L u g i = min L (max lam (-(u.ofLp i) / g.ofLp i)) := by
  classical
  simp [boundedDiagonalOptWeight, hg]

/-- Feasibility `boundedDiagonalOptWeight lam L u g i ∈ [lam, L]` whenever `lam ≤ L`. -/
theorem boundedDiagonalOptWeight_mem_Icc {ι : Type*} {lam L : ℝ} (hlamL : lam ≤ L)
    (u g : EuclideanSpace ℝ ι) (i : ι) :
    boundedDiagonalOptWeight lam L u g i ∈ Set.Icc lam L := by
  by_cases hg0 : g.ofLp i = 0
  · rw [boundedDiagonalOptWeight_apply_eq_zero lam L hg0]; exact ⟨le_rfl, hlamL⟩
  · rw [boundedDiagonalOptWeight_apply_ne_zero lam L hg0]
    exact ⟨le_min hlamL (le_max_left _ _), min_le_left _ _⟩

private lemma sq_sub_clamp_le {lam L x p : ℝ} (hlamL : lam ≤ L) (hp : p ∈ Set.Icc lam L) :
    (min L (max lam x) - x) ^ 2 ≤ (p - x) ^ 2 := by
  rcases le_total x lam with hxlam | hlamx
  · rw [max_eq_left hxlam, min_eq_right hlamL]; nlinarith [hp.1]
  · rcases le_total L x with hLx | hxL
    · rw [max_eq_right hlamx, min_eq_left hLx]; nlinarith [hp.2]
    · rw [max_eq_right hlamx, min_eq_right hxL, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _

/-- **Proposition 4 (Bounded diagonal residual)**: for $0 < \lambda \le L$, the bounded diagonal
infimum equals $\sum_i (u_i + p_i^\star g_i)^2$ and is globally attained at the SPD matrix
$\mathrm{diag}(p^\star)$, while on $g_i = 0$ every $q \in [\lambda, L]$ yields $u_i^2$. -/
theorem boundedDiagonalResidualSq_eq_sum_and_attained {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam L : ℝ} (hlam : 0 < lam) (hlamL : lam ≤ L) (u g : EuclideanSpace ℝ ι) :
    let pStar := boundedDiagonalOptWeight lam L u g
    (∀ i, pStar i ∈ Set.Icc lam L) ∧ (Matrix.diagonal pStar).PosDef ∧
      boundedDiagonalResidualSq lam L u g = ∑ i : ι, (u.ofLp i + pStar i * g.ofLp i) ^ 2 ∧
      ‖u + (Matrix.diagonal pStar).toEuclideanLin g‖ ^ 2 = boundedDiagonalResidualSq lam L u g ∧
      (∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc lam L) →
        boundedDiagonalResidualSq lam L u g ≤ ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2) ∧
      (∀ i, g.ofLp i = 0 → ∀ q ∈ Set.Icc lam L, (u.ofLp i + q * g.ofLp i) ^ 2 = u.ofLp i ^ 2) := by
  intro pStar
  have hpStar_mem : ∀ i, pStar i ∈ Set.Icc lam L := boundedDiagonalOptWeight_mem_Icc hlamL u g
  have hglobal : ∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc lam L) →
      ∑ i : ι, (u.ofLp i + pStar i * g.ofLp i) ^ 2 ≤
        ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 := fun p hp ↦ by
    rw [norm_sq_add_diagonal]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hg0 : g.ofLp i = 0
    · simp [hg0]
    · have hid : ∀ t : ℝ, (u.ofLp i + t * g.ofLp i) ^ 2 =
          g.ofLp i ^ 2 * (t - (-(u.ofLp i) / g.ofLp i)) ^ 2 := fun t ↦ by
        rw [show u.ofLp i + t * g.ofLp i = g.ofLp i * (t - (-(u.ofLp i) / g.ofLp i)) by
          field_simp [hg0]; ring, mul_pow]
      dsimp only [pStar]; rw [boundedDiagonalOptWeight_apply_ne_zero lam L hg0, hid, hid]
      exact mul_le_mul_of_nonneg_left (sq_sub_clamp_le hlamL (hp i)) (sq_nonneg _)
  have hval : ‖u + (Matrix.diagonal pStar).toEuclideanLin g‖ ^ 2 =
      ∑ i : ι, (u.ofLp i + pStar i * g.ofLp i) ^ 2 := norm_sq_add_diagonal u g pStar
  have heq : boundedDiagonalResidualSq lam L u g = ∑ i : ι, (u.ofLp i + pStar i * g.ofLp i) ^ 2 :=
    le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨pStar, hpStar_mem, hval⟩)
      (le_csInf ⟨_, pStar, hpStar_mem, hval⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hglobal p hp))
  exact ⟨hpStar_mem, Matrix.posDef_diagonal_iff.mpr fun i ↦ hlam.trans_le (hpStar_mem i).1, heq,
    hval.trans heq.symm, fun p hp ↦ heq ▸ hglobal p hp, fun i hg0 q _ ↦ by simp [hg0]⟩

/-! ### 3. Block-diagonal positive definiteness and block expressivity (Prop 5) -/

/-- Matrix `P` is block-diagonal with respect to `blocks : κ → Finset ι`. -/
def IsBlockDiagonalOn {κ ι R : Type*} [Zero R] (blocks : κ → Finset ι)
    (P : Matrix ι ι R) : Prop :=
  ∀ ⦃k₁ k₂ : κ⦄, k₁ ≠ k₂ → ∀ i ∈ blocks k₁, ∀ j ∈ blocks k₂, P i j = 0

/-- Definitional unfolding of `IsBlockDiagonalOn`. -/
theorem isBlockDiagonalOn_def {κ ι R : Type*} [Zero R] (blocks : κ → Finset ι)
    (P : Matrix ι ι R) : IsBlockDiagonalOn blocks P =
      (∀ ⦃k₁ k₂ : κ⦄, k₁ ≠ k₂ → ∀ i ∈ blocks k₁, ∀ j ∈ blocks k₂, P i j = 0) := by rfl

/-- Characterization of `IsBlockDiagonalOn`. -/
@[simp] theorem isBlockDiagonalOn_iff {κ ι R : Type*} [Zero R] {blocks : κ → Finset ι}
    {P : Matrix ι ι R} : IsBlockDiagonalOn blocks P ↔
      ∀ ⦃k₁ k₂ : κ⦄, k₁ ≠ k₂ → ∀ i ∈ blocks k₁, ∀ j ∈ blocks k₂, P i j = 0 := Iff.rfl

/-- Restriction of `x : EuclideanSpace ℝ ι` onto block `blocks k`. -/
def blockVec {κ ι : Type*} (blocks : κ → Finset ι) (k : κ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (blocks k) :=
  WithLp.toLp 2 (fun i : blocks k ↦ x.ofLp i.1)

/-- Definitional unfolding of `blockVec`. -/
theorem blockVec_def {κ ι : Type*} (blocks : κ → Finset ι) (k : κ) : blockVec blocks k =
    fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun i : blocks k ↦ x.ofLp i.1) := by ext x i; rfl

/-- Coordinate evaluation of `blockVec`. -/
@[simp] theorem blockVec_apply {κ ι : Type*} (blocks : κ → Finset ι) (k : κ)
    (x : EuclideanSpace ℝ ι) (i : blocks k) : (blockVec blocks k x).ofLp i = x.ofLp i.1 := by rfl

/-- Principal submatrix of `P : Matrix ι ι R` on block `blocks k`. -/
def blockSubmatrix {κ ι R : Type*} (blocks : κ → Finset ι) (k : κ) (P : Matrix ι ι R) :
    Matrix (blocks k) (blocks k) R :=
  P.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `blockSubmatrix`. -/
theorem blockSubmatrix_def {κ ι R : Type*} (blocks : κ → Finset ι) (k : κ) (P : Matrix ι ι R) :
    blockSubmatrix blocks k P = P.submatrix Subtype.val Subtype.val := by ext i j; rfl

/-- Entry evaluation of `blockSubmatrix`. -/
@[simp] theorem blockSubmatrix_apply {κ ι R : Type*} (blocks : κ → Finset ι) (k : κ)
    (P : Matrix ι ι R) (i j : blocks k) : blockSubmatrix blocks k P i j = P i.1 j.1 := by rfl

private lemma exists_unique_block_of_partition {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {blocks : κ → Finset ι} (hdisj : Pairwise (Function.onFun Disjoint blocks))
    (hcov : Finset.univ.biUnion blocks = Finset.univ) (i : ι) :
    ∃ k : κ, i ∈ blocks k ∧ ∀ k', i ∈ blocks k' → k' = k := by
  rcases Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ i) with ⟨k, -, hik⟩
  exact ⟨k, hik, fun k' hik' ↦ by_contra fun hne ↦ (Finset.disjoint_left.mp (hdisj hne)) hik' hik⟩

private lemma block_row_sum_eq {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {blocks : κ → Finset ι} (hdisj : Pairwise (Function.onFun Disjoint blocks))
    (hcov : Finset.univ.biUnion blocks = Finset.univ) {P : Matrix ι ι ℝ}
    (hP : IsBlockDiagonalOn blocks P) {k : κ} (i : blocks k) (x : ι → ℝ) :
    ∑ j : ι, P i.1 j * x j = ∑ j : blocks k, blockSubmatrix blocks k P i j * x j.1 := by
  simp only [blockSubmatrix_apply]; rw [Finset.sum_coe_sort (blocks k) (fun j ↦ P i.1 j * x j)]
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  rcases exists_unique_block_of_partition hdisj hcov j with ⟨k', hjk', _⟩
  rw [hP (fun heq : k = k' ↦ hj_not (heq ▸ hjk')) i.1 i.2 j hjk', zero_mul]

private lemma block_lin_eq_of_isBlockDiagonalOn {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {blocks : κ → Finset ι} (hdisj : Pairwise (Function.onFun Disjoint blocks))
    (hcov : Finset.univ.biUnion blocks = Finset.univ) {P : Matrix ι ι ℝ}
    (hP : IsBlockDiagonalOn blocks P) (k : κ) (g : EuclideanSpace ℝ ι) :
    blockVec blocks k (P.toEuclideanLin g) =
      (blockSubmatrix blocks k P).toEuclideanLin (blockVec blocks k g) := by
  ext i; rw [blockVec_apply]
  change (P *ᵥ g.ofLp) i.1 = ((blockSubmatrix blocks k P) *ᵥ (blockVec blocks k g).ofLp) i
  simp only [Matrix.mulVec, dotProduct, blockVec_apply]
  exact block_row_sum_eq hdisj hcov hP i g.ofLp

/-- A block-diagonal matrix over a disjoint covering is positive definite iff every principal
diagonal block is positive definite. -/
theorem isBlockDiagonalOn_posDef_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {blocks : κ → Finset ι} (hdisj : Pairwise (Function.onFun Disjoint blocks))
    (hcov : Finset.univ.biUnion blocks = Finset.univ) {P : Matrix ι ι ℝ}
    (hP_blk : IsBlockDiagonalOn blocks P) :
    P.PosDef ↔ ∀ k : κ, (blockSubmatrix blocks k P).PosDef := by
  classical
  refine ⟨fun hP k ↦ hP.submatrix Subtype.val_injective, fun hblocks ↦ ?_⟩
  have hP_herm : P.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    rcases exists_unique_block_of_partition hdisj hcov j with ⟨k₁, hjk₁, _⟩
    rcases exists_unique_block_of_partition hdisj hcov i with ⟨k₂, hik₂, _⟩
    by_cases hk : k₁ = k₂
    · subst hk
      exact (Matrix.isHermitian_iff_isSymm.mp (hblocks k₁).isHermitian).apply ⟨i, hik₂⟩ ⟨j, hjk₁⟩
    · rw [Matrix.transpose_apply, hP_blk hk j hjk₁ i hik₂, hP_blk (Ne.symm hk) i hik₂ j hjk₁]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_herm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (P *ᵥ x) = ∑ k : κ, star (fun i : blocks k ↦ x i.1) ⬝ᵥ
      ((blockSubmatrix blocks k P) *ᵥ (fun i : blocks k ↦ x i.1)) := by
    have hsplit : ∀ f : ι → ℝ, ∑ i : ι, f i = ∑ k : κ, ∑ i ∈ blocks k, f i := fun f ↦ by
      rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hdisj hab), hcov]
    simp only [star_trivial, dotProduct, Matrix.mulVec]; rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_coe_sort (blocks k)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (block_row_sum_eq hdisj hcov hP_blk i x)
  rw [hquad]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rcases exists_unique_block_of_partition hdisj hcov i₀ with ⟨k₀, hik₀, _⟩
  exact Finset.sum_pos' (fun k _ ↦ (hblocks k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, (hblocks k₀).dotProduct_mulVec_pos
      (fun hz ↦ hi₀ (congrFun hz ⟨i₀, hik₀⟩))⟩

/-- **Proposition 5 (Block expressivity)**: over a disjoint coordinate covering, a block-diagonal
$P \succ 0$ satisfies $u = -P g$ iff each block obeys $g_{B_k} = 0 \implies u_{B_k} = 0$ and
$g_{B_k} \ne 0 \implies \langle g_{B_k}, u_{B_k} \rangle < 0$. -/
theorem block_expressivity_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {blocks : κ → Finset ι} (hdisj : Pairwise (Function.onFun Disjoint blocks))
    (hcov : Finset.univ.biUnion blocks = Finset.univ) (g u : EuclideanSpace ℝ ι) :
    (∃ P : Matrix ι ι ℝ, P.PosDef ∧ IsBlockDiagonalOn blocks P ∧ u = -(P.toEuclideanLin g)) ↔
      ∀ k : κ, (blockVec blocks k g = 0 → blockVec blocks k u = 0) ∧
        (blockVec blocks k g ≠ 0 → ⟪blockVec blocks k g, blockVec blocks k u⟫_ℝ < 0) := by
  classical
  constructor
  · rintro ⟨P, hP, hP_blk, rfl⟩ k
    have hPk := (isBlockDiagonalOn_posDef_iff hdisj hcov hP_blk).mp hP k
    have hblk : blockVec blocks k (-(P.toEuclideanLin g)) =
        -((blockSubmatrix blocks k P).toEuclideanLin (blockVec blocks k g)) := by
      ext i; simpa using congrArg (fun v : EuclideanSpace ℝ (blocks k) ↦ v.ofLp i)
        (block_lin_eq_of_isBlockDiagonalOn hdisj hcov hP_blk k g)
    rw [hblk]
    exact ⟨fun hg0 ↦ by rw [hg0, map_zero, neg_zero],
      fun hgn0 ↦ (fullSPD_geometricization_iff hgn0).mp ⟨blockSubmatrix blocks k P, hPk, rfl⟩⟩
  · intro hk
    have hblk_sol : ∀ k : κ, ∃ B : Matrix (blocks k) (blocks k) ℝ,
        B.PosDef ∧ blockVec blocks k u = -(B.toEuclideanLin (blockVec blocks k g)) := fun k ↦ by
      by_cases hgk : blockVec blocks k g = 0
      · exact ⟨1, Matrix.PosDef.one, by rw [hgk, map_zero, neg_zero, (hk k).1 hgk]⟩
      · exact (fullSPD_geometricization_iff hgk).mpr ((hk k).2 hgk)
    choose B hB_pd hB_eq using hblk_sol
    let P : Matrix ι ι ℝ := Matrix.of fun i j ↦
      ∑ k : κ, if hi : i ∈ blocks k then if hj : j ∈ blocks k then B k ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else 0
    have hP_blk : IsBlockDiagonalOn blocks P := by
      intro k₁ k₂ hne i hi j hj; refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hik hjk
      · exact False.elim (hne ((by_contra fun h ↦ Finset.disjoint_left.mp (hdisj h) hik hi :
            k = k₁).symm.trans (by_contra fun h ↦ Finset.disjoint_left.mp (hdisj h) hjk hj)))
      · rfl
      · rfl
    have hP_sub : ∀ k : κ, blockSubmatrix blocks k P = B k := fun k ↦ by
      ext i j; rw [blockSubmatrix_apply]
      change (∑ k' : κ, if hi : i.1 ∈ blocks k' then if hj : j.1 ∈ blocks k' then
        B k' ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) = B k i j
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ by
          split_ifs with hik' _
          · exact False.elim (Finset.disjoint_left.mp (hdisj hne) hik' i.2)
          · rfl
          · rfl) (fun h ↦ False.elim (h (Finset.mem_univ k)))]
      simp [i.2, j.2]
    have hP_pd : P.PosDef := (isBlockDiagonalOn_posDef_iff hdisj hcov hP_blk).mpr fun k ↦ by
      rw [hP_sub k]; exact hB_pd k
    refine ⟨P, hP_pd, hP_blk, PiLp.ext fun i ↦ ?_⟩
    rcases exists_unique_block_of_partition hdisj hcov i with ⟨k, hik, _⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (blocks k) ↦ v.ofLp ⟨i, hik⟩) (hB_eq k)
    have h2 := congrArg (fun v : EuclideanSpace ℝ (blocks k) ↦ v.ofLp ⟨i, hik⟩)
      (block_lin_eq_of_isBlockDiagonalOn hdisj hcov hP_blk k g)
    rw [hP_sub k] at h2; simp only [blockVec_apply, PiLp.neg_apply] at h1 h2 ⊢; rw [h1, h2]

/-! ### 4. Trajectory residual complexity, compactness, shadowing, and TGER (Sec 7.2) -/

/-- Continuity of `pathVariation` on `Fin N → QSpace`. -/
theorem continuous_pathVariation {QSpace : Type*} [SeminormedAddCommGroup QSpace] {N : ℕ} :
    Continuous (pathVariation (QSpace := QSpace) (N := N)) := by
  have hfun : pathVariation (QSpace := QSpace) (N := N) = ∑ k : Fin (N - 1),
      fun Q : Fin N → QSpace ↦ ‖Q ⟨k.1 + 1, by omega⟩ - Q ⟨k.1, by omega⟩‖ := by
    ext Q; rw [pathVariation_def, Finset.sum_apply]
  rw [hfun]
  exact Finset.sum_induction
    (fun (k : Fin (N - 1)) (Q : Fin N → QSpace) ↦ ‖Q ⟨k.1 + 1, by omega⟩ - Q ⟨k.1, by omega⟩‖)
    (fun f ↦ Continuous f) (fun _ _ ha hb ↦ ha.add hb) continuous_const
    fun k _ ↦ ((continuous_apply (⟨k.1 + 1, by omega⟩ : Fin N)).sub
      (continuous_apply (⟨k.1, by omega⟩ : Fin N))).norm

/-- Global convexity of `pathVariation` on `Fin N → QSpace`. -/
theorem convexOn_pathVariation {QSpace : Type*} [SeminormedAddCommGroup QSpace]
    [NormedSpace ℝ QSpace] {N : ℕ} :
    ConvexOn ℝ Set.univ (pathVariation (QSpace := QSpace) (N := N)) := by
  refine ⟨convex_univ, fun Q₁ _ Q₂ _ a b ha hb _ ↦ ?_⟩
  simp only [pathVariation_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : (a • Q₁ + b • Q₂) ⟨k.1 + 1, by omega⟩ - (a • Q₁ + b • Q₂) ⟨k.1, by omega⟩ =
      a • (Q₁ ⟨k.1 + 1, by omega⟩ - Q₁ ⟨k.1, by omega⟩) +
        b • (Q₂ ⟨k.1 + 1, by omega⟩ - Q₂ ⟨k.1, by omega⟩) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
  rw [hlin]
  calc ‖a • (Q₁ ⟨k.1 + 1, by omega⟩ - Q₁ ⟨k.1, by omega⟩) +
        b • (Q₂ ⟨k.1 + 1, by omega⟩ - Q₂ ⟨k.1, by omega⟩)‖
      ≤ ‖a • (Q₁ ⟨k.1 + 1, by omega⟩ - Q₁ ⟨k.1, by omega⟩)‖ +
          ‖b • (Q₂ ⟨k.1 + 1, by omega⟩ - Q₂ ⟨k.1, by omega⟩)‖ := norm_add_le _ _
    _ = a * ‖Q₁ ⟨k.1 + 1, by omega⟩ - Q₁ ⟨k.1, by omega⟩‖ +
          b * ‖Q₂ ⟨k.1 + 1, by omega⟩ - Q₂ ⟨k.1, by omega⟩‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **Section 7.2 sufficient condition**: when `QSpace` is finite-dimensional, each `fiber k` is
compact convex, each `act k` is linear, and a budget-feasible path `Q₀` exists (which implies
every `fiber k` is nonempty), `restrictedResponseClass fiber (fun k Q ↦ act k Q) B` is nonempty,
compact, closed, and convex. -/
theorem restrictedResponseClass_nonempty_compact_convex
    {QSpace HSpace : Type*} [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [FiniteDimensional ℝ QSpace] [NormedAddCommGroup HSpace] [NormedSpace ℝ HSpace]
    {N : ℕ} {fiber : Fin N → Set QSpace} (hfiber_comp : ∀ k, IsCompact (fiber k))
    (hfiber_conv : ∀ k, Convex ℝ (fiber k)) (act : Fin N → (QSpace →ₗ[ℝ] HSpace)) {B : ℝ}
    (hfeas : ∃ Q₀ : Fin N → QSpace, (∀ k, Q₀ k ∈ fiber k) ∧ pathVariation Q₀ ≤ B) :
    let M := restrictedResponseClass fiber (fun k Q ↦ act k Q) B
    M.Nonempty ∧ IsCompact M ∧ IsClosed M ∧ Convex ℝ M := by
  intro M
  let F : Set (Fin N → QSpace) := Set.pi Set.univ fiber ∩ {Q | pathVariation Q ≤ B}
  have hF_ne : F.Nonempty := let ⟨Q₀, h1, h2⟩ := hfeas; ⟨Q₀, fun k _ ↦ h1 k, h2⟩
  have hF_comp : IsCompact F := (isCompact_univ_pi hfiber_comp).inter_right
    (isClosed_le continuous_pathVariation continuous_const)
  have hF_conv : Convex ℝ F := by
    dsimp only [F]
    rw [show {Q : Fin N → QSpace | pathVariation Q ≤ B} =
        {Q : Fin N → QSpace | Q ∈ Set.univ ∧ pathVariation Q ≤ B} from by ext; simp]
    exact (convex_pi fun k _ ↦ hfiber_conv k).inter (convexOn_pathVariation.convex_le B)
  let evalAct : (Fin N → QSpace) →ₗ[ℝ] PiLp 2 (fun _ : Fin N ↦ HSpace) :=
    { toFun := fun Q ↦ WithLp.toLp 2 fun k ↦ -(act k (Q k))
      map_add' := fun Q₁ Q₂ ↦ PiLp.ext fun k ↦ by simp [map_add]; abel
      map_smul' := fun c Q ↦ PiLp.ext fun k ↦ by simp [map_smul, smul_neg] }
  have heval_cont : Continuous evalAct :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ HSpace)).comp
      (continuous_pi fun k ↦ (act k).continuous_of_finiteDimensional.neg.comp (continuous_apply k))
  have hM_eq : M = evalAct '' F := by
    ext u; simp only [M, mem_restrictedResponseClass_iff, Set.mem_image, F, Set.mem_inter_iff,
      Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨Q, h1, h2, hu⟩ ↦ ⟨Q, ⟨h1, h2⟩, PiLp.ext fun k ↦ (hu k).symm⟩,
      fun ⟨Q, ⟨h1, h2⟩, hu⟩ ↦ ⟨Q, h1, h2, fun k ↦ hu ▸ rfl⟩⟩
  rw [hM_eq]; have hM_comp : IsCompact (evalAct '' F) := hF_comp.image heval_cont
  exact ⟨hF_ne.image evalAct, hM_comp, hM_comp.isClosed, hF_conv.linear_image evalAct⟩

/-- Shared constant parameter paths provide budget-feasible paths whenever `0 ≤ B`. -/
theorem exists_constant_feasiblePath {QSpace : Type*} [SeminormedAddCommGroup QSpace]
    {N : ℕ} {fiber : Fin N → Set QSpace} {Q_shared : QSpace} (hQ : ∀ k, Q_shared ∈ fiber k)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ Q₀ : Fin N → QSpace, (∀ k, Q₀ k ∈ fiber k) ∧ pathVariation Q₀ ≤ B :=
  ⟨fun _ ↦ Q_shared, hQ, by simp [pathVariation_def, hB]⟩

/-- Bounded-diagonal parameter fiber $\{p \in \mathbb{R}^\iota : \lambda \le p_i \le L\}$. -/
def boundedDiagonalFiber (ι : Type*) (lam L : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {p | ∀ i : ι, p.ofLp i ∈ Set.Icc lam L}

/-- Definitional unfolding of `boundedDiagonalFiber`. -/
theorem boundedDiagonalFiber_def (ι : Type*) (lam L : ℝ) :
    boundedDiagonalFiber ι lam L =
      {p : EuclideanSpace ℝ ι | ∀ i : ι, p.ofLp i ∈ Set.Icc lam L} := by ext p; rfl

/-- Membership characterization for `boundedDiagonalFiber`. -/
@[simp] theorem mem_boundedDiagonalFiber_iff {ι : Type*} {lam L : ℝ}
    {p : EuclideanSpace ℝ ι} :
    p ∈ boundedDiagonalFiber ι lam L ↔ ∀ i : ι, p.ofLp i ∈ Set.Icc lam L := Iff.rfl

/-- Linear diagonal action $p \mapsto \mathrm{diag}(p)\,\alpha_k$ on `EuclideanSpace ℝ ι`. -/
noncomputable def boundedDiagonalAct {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (α : Fin N → EuclideanSpace ℝ ι) (k : Fin N) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun p := (Matrix.diagonal p.ofLp).toEuclideanLin (α k)
  map_add' p q := PiLp.ext fun i ↦ by simp [diagonal_toEuclideanLin_apply]; ring
  map_smul' c p := PiLp.ext fun i ↦ by simp [diagonal_toEuclideanLin_apply]

/-- Evaluation of `boundedDiagonalAct`. -/
@[simp] theorem boundedDiagonalAct_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (α : Fin N → EuclideanSpace ℝ ι) (k : Fin N) (p : EuclideanSpace ℝ ι) :
    boundedDiagonalAct α k p = (Matrix.diagonal p.ofLp).toEuclideanLin (α k) := by rfl

/-- Concrete bounded-diagonal instantiation: for $\lambda \le L$ and $0 \le B$, the bounded
diagonal restricted response class is nonempty, compact, closed, and convex. -/
theorem boundedDiagonalResponseClass_nonempty_compact_convex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} {lam L B : ℝ} (hlamL : lam ≤ L) (hB : 0 ≤ B)
    (α : Fin N → EuclideanSpace ℝ ι) :
    let M := restrictedResponseClass (fun _ : Fin N ↦ boundedDiagonalFiber ι lam L)
      (fun k p ↦ boundedDiagonalAct α k p) B
    M.Nonempty ∧ IsCompact M ∧ IsClosed M ∧ Convex ℝ M := by
  have hcomp : IsCompact (boundedDiagonalFiber ι lam L) := by
    have himg : boundedDiagonalFiber ι lam L = (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ''
        (Set.pi Set.univ fun _ : ι ↦ Set.Icc lam L) := by
      ext p; simp only [mem_boundedDiagonalFiber_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
        true_imp_iff]
      exact ⟨fun hp ↦ ⟨p.ofLp, hp, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact hq⟩
    rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  exact restrictedResponseClass_nonempty_compact_convex (fun _ ↦ hcomp)
    (fun _ p hp q hq a b ha hb hab i ↦ convex_Icc lam L (hp i) (hq i) ha hb hab)
    (boundedDiagonalAct α) (exists_constant_feasiblePath
      (Q_shared := WithLp.toLp 2 (fun _ ↦ lam)) (fun _ _ ↦ ⟨le_rfl, hlamL⟩) hB)

/-- Linear layer-scalar action $c \mapsto c \cdot \alpha_k$ in `HSpace`. -/
def layerScalarAct {HSpace : Type*} [NormedAddCommGroup HSpace] [NormedSpace ℝ HSpace]
    {N : ℕ} (α : Fin N → HSpace) (k : Fin N) : ℝ →ₗ[ℝ] HSpace :=
  LinearMap.toSpanSingleton ℝ HSpace (α k)

/-- Evaluation of `layerScalarAct`. -/
@[simp] theorem layerScalarAct_apply {HSpace : Type*} [NormedAddCommGroup HSpace]
    [NormedSpace ℝ HSpace] {N : ℕ} (α : Fin N → HSpace) (k : Fin N) (c : ℝ) :
    layerScalarAct α k c = c • α k := by rfl

/-- Concrete layer-scalar instantiation: for $\lambda \le L$ and $0 \le B$, the layer-scalar
restricted response class ($c_k \in [\lambda, L]$) is nonempty, compact, closed, and convex. -/
theorem layerScalarResponseClass_nonempty_compact_convex {HSpace : Type*}
    [NormedAddCommGroup HSpace] [NormedSpace ℝ HSpace] {N : ℕ} {lam L B : ℝ}
    (hlamL : lam ≤ L) (hB : 0 ≤ B) (α : Fin N → HSpace) :
    let M := restrictedResponseClass (fun _ : Fin N ↦ Set.Icc lam L)
      (fun k c ↦ layerScalarAct α k c) B
    M.Nonempty ∧ IsCompact M ∧ IsClosed M ∧ Convex ℝ M :=
  restrictedResponseClass_nonempty_compact_convex (fun _ ↦ isCompact_Icc)
    (fun _ ↦ convex_Icc lam L) (layerScalarAct α) (exists_constant_feasiblePath
      (fiber := fun _ ↦ Set.Icc lam L) (Q_shared := lam) (fun _ ↦ ⟨le_rfl, hlamL⟩) hB)

/-- Linear isometric equivalence identifying the stacked trajectory space
`PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι)` with `EuclideanSpace ℝ (Fin N × ι)`. -/
noncomputable def piLpProdEquiv (N : ℕ) (ι : Type*) [Fintype ι] :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × ι) where
  toFun x := WithLp.toLp 2 fun p : Fin N × ι ↦ (x.ofLp p.1).ofLp p.2
  invFun y := WithLp.toLp 2 fun k : Fin N ↦ WithLp.toLp 2 fun i : ι ↦ y.ofLp (k, i)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ (PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) (x.ofLp k)).symm

/-- Coordinate evaluation of `piLpProdEquiv`. -/
@[simp] theorem piLpProdEquiv_apply {N : ℕ} {ι : Type*} [Fintype ι]
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι)) (p : Fin N × ι) :
    (piLpProdEquiv N ι x).ofLp p = (x.ofLp p.1).ofLp p.2 := by rfl

private lemma toEuclideanLin_posDefInvSqrt_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (y : EuclideanSpace ℝ κ) : (Matrix.posDefInvSqrt (1 : Matrix κ κ ℝ)).toEuclideanLin y = y := by
  have h1 : (1 : Matrix κ κ ℝ) = Matrix.posDefInvSqrt 1 :=
    (Matrix.PosDef.one.eq_posDefInvSqrt_iff Matrix.PosDef.one.posSemidef).mpr (by simp)
  rw [← h1]; exact PiLp.ext fun i ↦ by change (1 *ᵥ y.ofLp) i = y.ofLp i; simp

private lemma norm_sub_eq_trc_of_le {E : Type*} [SeminormedAddCommGroup E] {M : Set E} {u m : E}
    (hm : m ∈ M) (hmin : ∀ n ∈ M, ‖u - m‖ ≤ ‖u - n‖) :
    ‖u - m‖ = trajectoryResidualComplexity M u := by
  rw [trajectoryResidualComplexity_def]
  exact le_antisymm
    (le_csInf ⟨‖u - m‖, Set.mem_image_of_mem _ hm⟩ (by rintro _ ⟨n, hn, rfl⟩; exact hmin n hn))
    (csInf_le ⟨(0 : ℝ), by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
      (Set.mem_image_of_mem (fun w ↦ ‖u - w‖) hm))

/-- Under `piLpProdEquiv`, identity-precision `precisionResidual 1` on any nonempty closed convex
trajectory class `M` coincides with `trajectoryResidualComplexity M`. -/
theorem precisionResidual_one_image_piLpProdEquiv {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Set (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι))}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι)) :
    precisionResidual (1 : Matrix (Fin N × ι) (Fin N × ι) ℝ)
      (piLpProdEquiv N ι '' M) (piLpProdEquiv N ι u) = trajectoryResidualComplexity M u := by
  let e := piLpProdEquiv N ι; let M' := e '' M
  have hM'_ne : M'.Nonempty := hM_ne.image e
  have hM'_cl : IsClosed M' := by
    rw [show M' = e.symm ⁻¹' M from
      congrFun (Set.image_eq_preimage_of_inverse e.left_inv e.right_inv) M]
    exact hM_cl.preimage e.symm.continuous
  have hM'_conv : Convex ℝ M' := hM_conv.linear_image e.toLinearMap
  rcases precisionShadow_mem Matrix.PosDef.one hM'_ne hM'_cl hM'_conv (e u) with
    ⟨m₀, hm₀M, hm₀_eq⟩
  rw [precisionResidual_eq_mahalanobisDist_shadow Matrix.PosDef.one hM'_ne hM'_cl hM'_conv (e u),
    mahalanobisDist_one, ← hm₀_eq, ← map_sub, e.norm_map]
  refine norm_sub_eq_trc_of_le hm₀M fun n hn ↦ ?_
  have hle := precisionShadow_le Matrix.PosDef.one hM'_ne hM'_cl hM'_conv (e u)
    (Set.mem_image_of_mem e hn)
  rw [← hm₀_eq] at hle
  simp only [mahalanobisForm_one, ← map_sub, e.norm_map] at hle
  nlinarith [norm_nonneg (u - m₀), norm_nonneg (u - n)]

/-- **Theorem 4(i) specialization for `restrictedResponseClass`**: under the sufficient
conditions, `M' = piLpProdEquiv '' M` admits a unique `precisionShadow`, support duality
(`iSup_precisionResidual_dual`), and 1-Lipschitz stability (`abs_precisionResidual_sub_le`) for
every `V.PosDef`, and specializing `V = 1` yields unique `TRC` attainment and stability. -/
theorem restrictedResponseClass_precisionShadow_dual_stability
    {QSpace ι : Type*} [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [FiniteDimensional ℝ QSpace] [Fintype ι] [DecidableEq ι]
    {N : ℕ} {fiber : Fin N → Set QSpace} (hfiber_comp : ∀ k, IsCompact (fiber k))
    (hfiber_conv : ∀ k, Convex ℝ (fiber k)) (act : Fin N → (QSpace →ₗ[ℝ] EuclideanSpace ℝ ι))
    {B : ℝ} (hfeas : ∃ Q₀ : Fin N → QSpace, (∀ k, Q₀ k ∈ fiber k) ∧ pathVariation Q₀ ≤ B)
    {V : Matrix (Fin N × ι) (Fin N × ι) ℝ} (hV : V.PosDef)
    (u u' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι)) :
    let M := restrictedResponseClass fiber (fun k Q ↦ act k Q) B
    let M' := piLpProdEquiv N ι '' M
    (∃! m' : EuclideanSpace ℝ (Fin N × ι), m' ∈ M' ∧
        ∀ n' ∈ M', (1 / 2 : ℝ) * mahalanobisForm V (piLpProdEquiv N ι u - m') ≤
          (1 / 2 : ℝ) * mahalanobisForm V (piLpProdEquiv N ι u - n')) ∧
      ((⨆ q : EuclideanSpace ℝ (Fin N × ι),
          (((q.ofLp ⬝ᵥ (piLpProdEquiv N ι u).ofLp : ℝ) : EReal) -
            VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin N × ι))) M' q -
            (((1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp)) : ℝ) : EReal))) =
        (((1 / 2 : ℝ) * precisionResidual V M' (piLpProdEquiv N ι u) ^ 2 : ℝ) : EReal)) ∧
      |precisionResidual V M' (piLpProdEquiv N ι u) -
          precisionResidual V M' (piLpProdEquiv N ι u')| ≤
        mahalanobisDist V (piLpProdEquiv N ι u') (piLpProdEquiv N ι u) ∧
      (∃! m ∈ M, ‖u - m‖ = trajectoryResidualComplexity M u) ∧
      |trajectoryResidualComplexity M u - trajectoryResidualComplexity M u'| ≤ ‖u - u'‖ := by
  intro M M'
  obtain ⟨hM_ne, hM_comp, hM_cl, hM_conv⟩ := restrictedResponseClass_nonempty_compact_convex
    hfiber_comp hfiber_conv act hfeas
  let e := piLpProdEquiv N ι
  have hM'_ne : M'.Nonempty := hM_ne.image e
  have hM'_cl : IsClosed M' := (hM_comp.image e.continuous).isClosed
  have hM'_conv : Convex ℝ M' := hM_conv.linear_image e.toLinearMap
  have h3 := abs_precisionResidual_sub_le hV hM'_ne (e u) (e u')
  have h4 : ∃! m ∈ M, ‖u - m‖ = trajectoryResidualComplexity M u := by
    obtain ⟨_, ⟨⟨m₀, hm₀M, rfl⟩, hmin'₀⟩, huniq'₀⟩ :=
      existsUnique_precisionShadow (Matrix.PosDef.one (n := Fin N × ι) (R := ℝ))
        hM'_ne hM'_cl hM'_conv (e u)
    have hnorm_iff : ∀ a b : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ ι),
        (1 / 2 : ℝ) * mahalanobisForm 1 (e u - e a) ≤
          (1 / 2 : ℝ) * mahalanobisForm 1 (e u - e b) ↔ ‖u - a‖ ≤ ‖u - b‖ := fun a b ↦ by
      simp only [mahalanobisForm_one, ← e.map_sub, e.norm_map]
      constructor <;> intro h <;> nlinarith [norm_nonneg (u - a), norm_nonneg (u - b)]
    refine ⟨m₀, ⟨hm₀M, norm_sub_eq_trc_of_le hm₀M fun n hn ↦
        (hnorm_iff m₀ n).mp (hmin'₀ (e n) (Set.mem_image_of_mem e hn))⟩,
      fun m₁ ⟨hm₁M, hm₁_eq⟩ ↦ e.injective (huniq'₀ (e m₁) ⟨Set.mem_image_of_mem e hm₁M, ?_⟩)⟩
    rintro _ ⟨n, hn, rfl⟩; refine (hnorm_iff m₁ n).mpr (hm₁_eq ▸ ?_)
    rw [trajectoryResidualComplexity_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
      (Set.mem_image_of_mem (fun m ↦ ‖u - m‖) hn)
  have h5 : |trajectoryResidualComplexity M u - trajectoryResidualComplexity M u'| ≤ ‖u - u'‖ := by
    have h1 := abs_precisionResidual_sub_le
      (Matrix.PosDef.one (n := Fin N × ι) (R := ℝ)) hM'_ne (e u) (e u')
    rwa [precisionResidual_one_image_piLpProdEquiv hM_ne hM_cl hM_conv,
      precisionResidual_one_image_piLpProdEquiv hM_ne hM_cl hM_conv,
      mahalanobisDist_one, ← map_sub, e.norm_map] at h1
  exact ⟨existsUnique_precisionShadow hV hM'_ne hM'_cl hM'_conv (e u),
    iSup_precisionResidual_dual hV hM'_ne hM'_cl hM'_conv (e u), h3, h4, h5⟩

/-- Nesting monotonicity for `trajectoryResidualComplexity`. -/
theorem trajectoryResidualComplexity_anti {QSpace HSpace : Type*}
    [SeminormedAddCommGroup QSpace] [SeminormedAddCommGroup HSpace] {N : ℕ}
    {fiber₁ fiber₂ : Fin N → Set QSpace} (hfiber : ∀ k, fiber₁ k ⊆ fiber₂ k)
    (act : Fin N → QSpace → HSpace) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    (hne : (restrictedResponseClass fiber₁ act B₁).Nonempty)
    (u : PiLp 2 (fun _ : Fin N ↦ HSpace)) :
    trajectoryResidualComplexity (restrictedResponseClass fiber₂ act B₂) u ≤
      trajectoryResidualComplexity (restrictedResponseClass fiber₁ act B₁) u := by
  have hsub : restrictedResponseClass fiber₁ act B₁ ⊆ restrictedResponseClass fiber₂ act B₂ := by
    rintro m hm; rw [mem_restrictedResponseClass_iff] at hm ⊢
    rcases hm with ⟨Q, hQ_mem, hQ_var, hm⟩
    exact ⟨Q, fun k ↦ hfiber k (hQ_mem k), hQ_var.trans hB, hm⟩
  rw [trajectoryResidualComplexity_def, trajectoryResidualComplexity_def]
  exact csInf_le_csInf ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    (hne.image (fun m ↦ ‖u - m‖)) (Set.image_mono hsub)

/-- Nesting monotonicity for `trajectoryExplanationRate`. -/
theorem trajectoryExplanationRate_mono {QSpace HSpace : Type*}
    [SeminormedAddCommGroup QSpace] [SeminormedAddCommGroup HSpace] {N : ℕ}
    {fiber₁ fiber₂ : Fin N → Set QSpace} (hfiber : ∀ k, fiber₁ k ⊆ fiber₂ k)
    (act : Fin N → QSpace → HSpace) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    (hne : (restrictedResponseClass fiber₁ act B₁).Nonempty)
    (u : PiLp 2 (fun _ : Fin N ↦ HSpace)) :
    trajectoryExplanationRate (restrictedResponseClass fiber₁ act B₁) u ≤
      trajectoryExplanationRate (restrictedResponseClass fiber₂ act B₂) u := by
  simp only [trajectoryExplanationRate_def]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (trajectoryResidualComplexity_anti hfiber act hB hne u) (norm_nonneg u)) 1

/-- Linear step-accumulation map $L_t(r_0, \ldots, r_{N-1}) = \sum_{k < t} r_k$ on `PiLp 2`. -/
noncomputable def accumOp (HSpace : Type*) [NormedAddCommGroup HSpace] [NormedSpace ℝ HSpace]
    (N t : ℕ) : PiLp 2 (fun _ : Fin N ↦ HSpace) →L[ℝ] HSpace :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ ∑ k : Fin N, if k.1 < t then r.ofLp k else 0
      map_add' := fun r₁ r₂ ↦ by
        simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      map_smul' := fun c r ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp }
    N fun r ↦ by
      have hcoord : ∀ k : Fin N, ‖r.ofLp k‖ ≤ ‖r‖ := fun k ↦ by
        have hsq : ‖r.ofLp k‖ ^ 2 ≤ ‖r‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖r.ofLp j‖) (Finset.mem_univ k)
        nlinarith [norm_nonneg (r.ofLp k), norm_nonneg r]
      calc ‖∑ k : Fin N, if k.1 < t then r.ofLp k else 0‖
          ≤ ∑ k : Fin N, ‖if k.1 < t then r.ofLp k else 0‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin N, ‖r‖ := Finset.sum_le_sum fun k _ ↦ by
            split_ifs; exacts [hcoord k, by simp [norm_nonneg]]
        _ = (N : ℝ) * ‖r‖ := by simp

/-- Evaluation of `accumOp`. -/
@[simp] theorem accumOp_apply (HSpace : Type*) [NormedAddCommGroup HSpace] [NormedSpace ℝ HSpace]
    (N t : ℕ) (r : PiLp 2 (fun _ : Fin N ↦ HSpace)) :
    accumOp HSpace N t r = ∑ k : Fin N, if k.1 < t then r.ofLp k else 0 := by simp [accumOp]

/-- General trajectory shadowing infimum bound: for any nonempty response class $M$,
$\inf_{m \in M} \|L_t(u - m)\| \le \|L_t\|_{\mathrm{op}}\,\mathrm{TRC}_M(u)$. -/
theorem iInf_norm_accumOp_sub_le {HSpace : Type*} [NormedAddCommGroup HSpace]
    [NormedSpace ℝ HSpace] {N t : ℕ} {M : Set (PiLp 2 (fun _ : Fin N ↦ HSpace))}
    (hM_ne : M.Nonempty) (u : PiLp 2 (fun _ : Fin N ↦ HSpace)) :
    sInf ((fun m ↦ ‖accumOp HSpace N t (u - m)‖) '' M) ≤
      ‖accumOp HSpace N t‖ * trajectoryResidualComplexity M u := by
  let L := accumOp HSpace N t
  change sInf ((fun m ↦ ‖L (u - m)‖) '' M) ≤ ‖L‖ * trajectoryResidualComplexity M u
  by_cases hL0 : ‖L‖ = 0
  · have hset : (fun m ↦ ‖L (u - m)‖) '' M = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff, norm_eq_zero.mp hL0, zero_apply,
        norm_zero]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨m₀, hm₀⟩ := hM_ne; ⟨m₀, hm₀, h.symm⟩⟩
    rw [hset, csInf_singleton, hL0, zero_mul]
  · have hL_pos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0)
    rw [← div_le_iff₀' hL_pos, trajectoryResidualComplexity_def]
    refine le_csInf (hM_ne.image (fun m ↦ ‖u - m‖)) ?_
    rintro _ ⟨m, hm, rfl⟩; rw [div_le_iff₀' hL_pos]
    exact (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
      (Set.mem_image_of_mem _ hm)).trans (L.le_opNorm (u - m))

/-- **Trajectory shadowing attainment (compact class)**: when $M$ is nonempty and compact, there
exists $m \in M$ satisfying $\|L_t u - L_t m\| \le \|L_t\|_{\mathrm{op}}\,\mathrm{TRC}_M(u)$. -/
theorem exists_accumOp_sub_le_of_compact {HSpace : Type*} [NormedAddCommGroup HSpace]
    [NormedSpace ℝ HSpace] {N t : ℕ} {M : Set (PiLp 2 (fun _ : Fin N ↦ HSpace))}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M) (u : PiLp 2 (fun _ : Fin N ↦ HSpace)) :
    ∃ m ∈ M, ‖accumOp HSpace N t u - accumOp HSpace N t m‖ ≤
      ‖accumOp HSpace N t‖ * trajectoryResidualComplexity M u := by
  obtain ⟨m, hmM, hm_min⟩ := hM_comp.exists_isMinOn hM_ne
    ((continuous_const.sub continuous_id).norm).continuousOn
  have htrc := norm_sub_eq_trc_of_le hmM fun n hn ↦ hm_min hn
  exact ⟨m, hmM, by rw [← map_sub, ← htrc]; exact (accumOp HSpace N t).le_opNorm (u - m)⟩

/-- **Trajectory shadowing attainment (closed convex Hilbert class)**: when $M$ is nonempty,
closed, and convex in `PiLp 2` over a Hilbert space `HSpace`, attainment holds via Hilbert
projection. -/
theorem exists_accumOp_sub_le_of_closed_convex {HSpace : Type*} [NormedAddCommGroup HSpace]
    [InnerProductSpace ℝ HSpace] [CompleteSpace HSpace] {N t : ℕ}
    {M : Set (PiLp 2 (fun _ : Fin N ↦ HSpace))}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M)
    (u : PiLp 2 (fun _ : Fin N ↦ HSpace)) :
    ∃ m ∈ M, ‖accumOp HSpace N t u - accumOp HSpace N t m‖ ≤
      ‖accumOp HSpace N t‖ * trajectoryResidualComplexity M u := by
  obtain ⟨m, hmM, hm_eq⟩ := exists_norm_eq_iInf_of_complete_convex hM_ne hM_cl.isComplete hM_conv u
  have htrc := norm_sub_eq_trc_of_le hmM fun n hn ↦ hm_eq ▸ ciInf_le (f := fun w : M ↦ ‖u - w.1‖)
    ⟨(0 : ℝ), by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨n, hn⟩
  exact ⟨m, hmM, by rw [← map_sub, ← htrc]; exact (accumOp HSpace N t).le_opNorm (u - m)⟩

/-- Nonnegativity of `trajectoryResidualComplexity`. -/
theorem trajectoryResidualComplexity_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (M : Set E) (u : E) : 0 ≤ trajectoryResidualComplexity M u := by
  rw [trajectoryResidualComplexity_def]
  by_cases hM : M.Nonempty
  · exact le_csInf (hM.image (fun m ↦ ‖u - m‖)) (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  · simp [Set.not_nonempty_iff_eq_empty.mp hM]

/-- Upper bound $\mathrm{TGER}_{\mathcal{M}}(u) \le 1$. -/
theorem trajectoryExplanationRate_le_one {E : Type*} [SeminormedAddCommGroup E]
    (M : Set E) (u : E) : trajectoryExplanationRate M u ≤ 1 := by
  rw [trajectoryExplanationRate_def]
  linarith [div_nonneg (trajectoryResidualComplexity_nonneg M u) (norm_nonneg u)]

/-- Characterization $\mathrm{TGER}_{\mathcal{M}}(u) = 0 \iff \mathrm{TRC}_{\mathcal{M}}(u) =
\|u\|$ when $\|u\| > 0$. -/
theorem trajectoryExplanationRate_eq_zero_iff {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} {u : E} (hu : 0 < ‖u‖) :
    trajectoryExplanationRate M u = 0 ↔ trajectoryResidualComplexity M u = ‖u‖ := by
  rw [trajectoryExplanationRate_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq hu.ne']

/-- Concrete witness with $0 \notin \mathcal{M}$ and $\mathrm{TGER}_{\mathcal{M}}(u) < 0$. -/
theorem trajectoryExplanationRate_neg_witness :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let M := restrictedResponseClass (fun _ : Fin 1 ↦ Set.Icc (1 : ℝ) 2)
      (fun k c ↦ layerScalarAct α k c) 0
    let u : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∉ M ∧ 0 < ‖u‖ ∧
      trajectoryResidualComplexity M u = 2 ∧ trajectoryExplanationRate M u = -1 ∧
      trajectoryExplanationRate M u < 0 := by
  intro α M u
  have h0_not : (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∉ M := by
    rintro hmem; rw [mem_restrictedResponseClass_iff] at hmem
    rcases hmem with ⟨Q, hQ_mem, _, hQ_eq⟩
    have h0 : (0 : ℝ) = -(Q 0 * 1) := by simpa [α] using hQ_eq 0
    linarith [(hQ_mem 0).1]
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]; simp [u]
  have htrc : trajectoryResidualComplexity M u = 2 := by
    let m₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    have hm₀ : m₀ ∈ M := mem_restrictedResponseClass_iff.mpr
      ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, by norm_num⟩, by simp, fun _ ↦ by simp [m₀, α]⟩
    have hnorm0 : ‖u - m₀‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]; simp [u, m₀]; norm_num
    rw [← hnorm0]; refine (norm_sub_eq_trc_of_le hm₀ fun m hm ↦ ?_).symm
    rcases mem_restrictedResponseClass_iff.mp hm with ⟨Q, hQ_mem, _, hm⟩
    have hQ0 : 1 ≤ Q 0 := (hQ_mem 0).1
    have hsq : (2 : ℝ) ^ 2 ≤ ‖u - m‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs, show m.ofLp 0 = -(Q 0 * 1) from hm 0]
      change (2 : ℝ) ^ 2 ≤ (1 - -(Q 0 * 1)) ^ 2; nlinarith
    rw [hnorm0]; nlinarith [norm_nonneg (u - m)]
  have htger : trajectoryExplanationRate M u = -1 := by
    rw [trajectoryExplanationRate_def, htrc, hu_norm]; norm_num
  exact ⟨h0_not, by rw [hu_norm]; exact zero_lt_one, htrc, htger, by linarith⟩

/-- Concrete non-degenerate joint witness for bounded-diagonal and layer-scalar classes. -/
theorem boundedDiagonal_layerScalar_nondegenerate_witness :
    let α : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
      else WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else -1)
    let M_diag := restrictedResponseClass (fun _ : Fin 2 ↦ boundedDiagonalFiber (Fin 2) 1 2)
      (fun k p ↦ boundedDiagonalAct α k p) 1
    let M_scal := restrictedResponseClass (fun _ : Fin 2 ↦ Set.Icc (1 : ℝ) 2)
      (fun k c ↦ layerScalarAct α k c) 1
    M_diag.Nonempty ∧ IsCompact M_diag ∧ Convex ℝ M_diag ∧
      M_scal.Nonempty ∧ IsCompact M_scal ∧ Convex ℝ M_scal ∧
      trajectoryResidualComplexity M_diag (WithLp.toLp 2 fun k ↦ -(α k)) = 0 := by
  intro α M_diag M_scal
  obtain ⟨hd1, hd2, _, hd4⟩ := boundedDiagonalResponseClass_nonempty_compact_convex
    (N := 2) (ι := Fin 2) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) α
  obtain ⟨hs1, hs2, _, hs4⟩ := layerScalarResponseClass_nonempty_compact_convex
    (N := 2) (HSpace := EuclideanSpace ℝ (Fin 2))
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) α
  let u : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 fun k ↦ -(α k)
  have hu_mem : u ∈ M_diag := mem_restrictedResponseClass_iff.mpr
    ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun _ _ ↦ ⟨le_rfl, by norm_num⟩,
      by simp [pathVariation_def], fun k ↦ by ext i; simp [u]⟩
  have htrc : trajectoryResidualComplexity M_diag u = 0 := le_antisymm
    (by
      rw [trajectoryResidualComplexity_def]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
        (by simpa using Set.mem_image_of_mem (fun m ↦ ‖u - m‖) hu_mem))
    (trajectoryResidualComplexity_nonneg M_diag u)
  exact ⟨hd1, hd2, hd4, hs1, hs2, hs4, htrc⟩

/-! ### 5. Analytic diagonal sign null and convergence in probability (App C.9) -/

/-- Unbounded open positive-diagonal response class
$\mathcal{M}_{\mathrm{diag}}(g) = \{-\mathrm{diag}(p) g : \forall i,\, p_i > 0\}$. -/
def positiveDiagonalClass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {m | ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ m = -((Matrix.diagonal p).toEuclideanLin g)}

/-- Definitional unfolding of `positiveDiagonalClass`. -/
theorem positiveDiagonalClass_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι) : positiveDiagonalClass g =
      {m | ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ m = -((Matrix.diagonal p).toEuclideanLin g)} := by
  ext m; rfl

/-- Membership characterization for `positiveDiagonalClass`. -/
@[simp] theorem mem_positiveDiagonalClass_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g m : EuclideanSpace ℝ ι} : m ∈ positiveDiagonalClass g ↔
      ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ m = -((Matrix.diagonal p).toEuclideanLin g) := Iff.rfl

/-- Bridge from `trajectoryResidualComplexity (positiveDiagonalClass g) u` to
`diagonalResidualSq u g`. -/
theorem trajectoryResidualComplexity_positiveDiagonalClass {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u g : EuclideanSpace ℝ ι) :
    trajectoryResidualComplexity (positiveDiagonalClass g) u = √(diagonalResidualSq u g) := by
  let S_diag : Set ℝ := {d : ℝ | ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
    ‖u + (Matrix.diagonal p).toEuclideanLin g‖ ^ 2 = d}
  have hS_diag_ne : S_diag.Nonempty := ⟨_, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have hm₀ : -((Matrix.diagonal fun _ : ι ↦ (1 : ℝ)).toEuclideanLin g) ∈ positiveDiagonalClass g :=
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have hD_nn : 0 ≤ diagonalResidualSq u g :=
    le_csInf hS_diag_ne (by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _)
  rw [trajectoryResidualComplexity_def]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf ⟨_, Set.mem_image_of_mem _ hm₀⟩ ?_)
  · let C : ℝ := √(diagonalResidualSq u g) + ε / 2
    have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (half_pos hε)
    have hlt : sInf S_diag < C ^ 2 := by
      have hsq : √(diagonalResidualSq u g) ^ 2 = diagonalResidualSq u g := Real.sq_sqrt hD_nn
      rw [← diagonalResidualSq_def]; dsimp only [C]
      nlinarith [Real.sqrt_nonneg (diagonalResidualSq u g)]
    obtain ⟨_, ⟨p, hp, rfl⟩, hd_lt⟩ := exists_lt_of_csInf_lt hS_diag_ne hlt
    have hnorm_lt : ‖u - -((Matrix.diagonal p).toEuclideanLin g)‖ < C := by
      rw [sub_neg_eq_add]; nlinarith [norm_nonneg (u + (Matrix.diagonal p).toEuclideanLin g)]
    have htrc_le : sInf ((fun m ↦ ‖u - m‖) '' positiveDiagonalClass g) ≤
        ‖u - -((Matrix.diagonal p).toEuclideanLin g)‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
        (Set.mem_image_of_mem (fun m ↦ ‖u - m‖) ⟨p, hp, rfl⟩)
    dsimp only [C] at hnorm_lt; linarith
  · rintro _ ⟨m, ⟨p, hp, rfl⟩, rfl⟩; dsimp only; rw [sub_neg_eq_add]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩; rw [diagonalResidualSq_def]
    exact csInf_le ⟨(0 : ℝ), by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨p, hp, rfl⟩

/-- Normalized diagonal null weights $w_i = u_i^2 / \sum_j u_j^2 = u_i^2 / \|u\|^2$. -/
noncomputable def diagNullWeight {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  u.ofLp i ^ 2 / ‖u‖ ^ 2

/-- Definitional unfolding of `diagNullWeight`. -/
theorem diagNullWeight_def {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    diagNullWeight u = fun i ↦ u.ofLp i ^ 2 / ‖u‖ ^ 2 := funext fun _ ↦ rfl

/-- Effective dimension $d_{\mathrm{eff}}(u) = (\sum_i w_i^2)^{-1}$. -/
noncomputable def diagNullEffectiveDim {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : ι, diagNullWeight u i ^ 2)⁻¹

/-- Definitional unfolding of `diagNullEffectiveDim`. -/
theorem diagNullEffectiveDim_def {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    diagNullEffectiveDim u = (∑ i : ι, diagNullWeight u i ^ 2)⁻¹ := by rfl

/-- Nonnegativity and unit sum of `diagNullWeight` when $u \ne 0$. -/
theorem diagNullWeight_nonneg_and_sum_eq_one {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    (∀ i, 0 ≤ diagNullWeight u i) ∧ ∑ i : ι, diagNullWeight u i = 1 := by
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  refine ⟨fun i ↦ div_nonneg (sq_nonneg _) hu2.le, ?_⟩
  simp only [diagNullWeight, ← Finset.sum_div]
  have hsum : ∑ i : ι, u.ofLp i ^ 2 = ‖u‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
  rw [hsum, div_self hu2.ne']

/-- Positivity of $\sum_i w_i^2$ whenever $\sum_i w_i = 1$. -/
theorem sum_sq_pos_of_sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∑ i : ι, w i = 1) :
    0 < ∑ i : ι, w i ^ 2 := by
  by_contra hle
  have h0 : ∑ i : ι, w i ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hw0 : ∀ i : ι, w i = 0 := fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i))
  simp [hw0] at hw

/-- Normalized weighted Bernoulli sum $R(\omega) = \sum_i w_i B_i(\omega)$. -/
def diagNullNormalizedResidual {ι Ω : Type*} [Fintype ι] (w : ι → ℝ) (B : ι → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ i : ι, w i * B i ω

/-- Definitional unfolding of `diagNullNormalizedResidual`. -/
theorem diagNullNormalizedResidual_def {ι Ω : Type*} [Fintype ι] (w : ι → ℝ)
    (B : ι → Ω → ℝ) :
    diagNullNormalizedResidual w B = fun ω ↦ ∑ i : ι, w i * B i ω := funext fun _ ↦ rfl

/-- Sign-null Bernoulli indicator $B_i(\omega) \in \{0, 1\}$. -/
noncomputable def diagNullSignIndicator {ι Ω : Type*} (u : EuclideanSpace ℝ ι)
    (s : ι → Ω → ℝ) (i : ι) (ω : Ω) : ℝ :=
  @ite ℝ ((@ite ℝ (0 ≤ u.ofLp i) (Classical.propDecidable _) (s i ω) (-s i ω)) = 1)
    (Classical.propDecidable _) 1 0

/-- Measurability, mutual independence, `{0, 1}` range, mean `1/2`, and variance `1/4` of
`diagNullSignIndicator` under independent symmetric signs $s_i \in \{\pm 1\}$. -/
theorem diagNullSignIndicator_properties {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (u : EuclideanSpace ℝ ι) {s : ι → Ω → ℝ}
    (hs_meas : ∀ i, Measurable (s i)) (hs_indep : iIndepFun s μ)
    (hs_sign : ∀ i ω, s i ω = 1 ∨ s i ω = -1)
    (hs_symm : ∀ i, μ.real {ω | s i ω = 1} = μ.real {ω | s i ω = -1}) :
    let B := diagNullSignIndicator u s
    (∀ i, Measurable (B i)) ∧ iIndepFun B μ ∧
      (∀ i ω, (B i ω = 0 ∨ B i ω = 1) ∧ B i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, μ[B i] = 1 / 2) ∧ (∀ i, Var[B i; μ] = 1 / 4) := by
  classical
  intro B
  let φ : ι → ℝ → ℝ := fun i x ↦ if (if 0 ≤ u.ofLp i then x else -x) = 1 then 1 else 0
  have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦ by
    dsimp only [φ]; by_cases hu : 0 ≤ u.ofLp i <;> simp only [hu, ↓reduceIte] <;>
      exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
        measurable_const measurable_const
  have hB_meas : ∀ i, Measurable (B i) := fun i ↦ (hφ_meas i).comp (hs_meas i)
  have hB_vals : ∀ i ω, (B i ω = 0 ∨ B i ω = 1) ∧ B i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦ by
    dsimp only [B, diagNullSignIndicator]; split_ifs <;> simp [zero_le_one]
  have hmeas_eq1 : ∀ i, μ.real {ω | s i ω = 1} = 1 / 2 := fun i ↦ by
    have hdisj : Disjoint {ω | s i ω = 1} {ω | s i ω = -1} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    have hunion : {ω | s i ω = 1} ∪ {ω | s i ω = -1} = Set.univ := by ext ω; simp [hs_sign i ω]
    have hsum : μ.real {ω | s i ω = 1} + μ.real {ω | s i ω = -1} = 1 := by
      rw [← measureReal_union hdisj ((hs_meas i) (measurableSet_singleton (-1))), hunion]
      simp [measureReal_def]
    linarith [hs_symm i]
  have hB_int : ∀ i, μ[B i] = 1 / 2 := fun i ↦ by
    let A : Set Ω := {ω | B i ω = 1}
    have hA_meas : MeasurableSet A := (hB_meas i) (measurableSet_singleton 1)
    have hB_ind : B i = A.indicator 1 := funext fun ω ↦
      (hB_vals i ω).1.elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h])
    have hA_real : μ.real A = 1 / 2 := by
      by_cases hu : 0 ≤ u.ofLp i
      · rw [show A = {ω | s i ω = 1} from Set.ext fun ω ↦ by
            simp [A, B, diagNullSignIndicator, hu], hmeas_eq1 i]
      · rw [show A = {ω | s i ω = -1} from Set.ext fun ω ↦ by
            simp [A, B, diagNullSignIndicator, hu, neg_eq_iff_eq_neg], ← hs_symm i, hmeas_eq1 i]
    rw [hB_ind, integral_indicator_one hA_meas, hA_real]
  have hB_var : ∀ i, Var[B i; μ] = 1 / 4 := fun i ↦ by
    have hmem : MemLp (B i) 2 μ := MemLp.of_bound (hB_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hB_vals i ω).2.1]; exact (hB_vals i ω).2.2)
    have hsq : (B i) ^ 2 = B i := funext fun ω ↦
      (hB_vals i ω).1.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    rw [variance_eq_sub hmem, hsq, hB_int i]; norm_num
  exact ⟨hB_meas, hs_indep.comp φ hφ_meas, hB_vals, hB_int, hB_var⟩

/-- **Appendix C.9 Bridge**: under independent symmetric gradient signs $g_i(\omega) = s_i(\omega)
a_i$ with $a_i > 0$ and $s_i(\omega) \in \{\pm 1\}$,
$\rho_{\mathrm{diag}, I}(u; g(\omega))^2 / \|u\|^2 = \sum_i w_i B_i(\omega)$ and
$\mathrm{TGER}(\mathcal{M}_{\mathrm{diag}}(g(\omega)), u) = 1 - \sqrt{R(\omega)}$. -/
theorem diagonalResidualSq_div_norm_sq_eq_weighted_sum {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {s : ι → Ω → ℝ} (hs_sign : ∀ i ω, s i ω = 1 ∨ s i ω = -1) (ω : Ω) :
    let g : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ s i ω * a i
    let R := diagNullNormalizedResidual (diagNullWeight u) (diagNullSignIndicator u s) ω
    diagonalResidualSq u g / ‖u‖ ^ 2 = R ∧
      trajectoryExplanationRate (positiveDiagonalClass g) u = 1 - √R := by
  classical
  intro g R
  have hg_ne : ∀ i : ι, g.ofLp i ≠ 0 := fun i ↦ by
    change s i ω * a i ≠ 0; rcases hs_sign i ω with h1 | h1 <;> simp [h1, (ha i).ne']
  have hdiag : diagonalResidualSq u g =
      ∑ i : ι, u.ofLp i ^ 2 * diagNullSignIndicator u s i ω := by
    rw [diagonalResidualSq_eq_sum]
    have hzero : @Finset.filter ι (fun i ↦ g.ofLp i = 0) (Classical.decPred _) Finset.univ = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ hg_ne i
    rw [hzero, Finset.sum_empty, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hu0 : u.ofLp i = 0
    · simp [hu0]
    · have hg_sgn : 0 < u.ofLp i * g.ofLp i ↔
          (@ite ℝ (0 ≤ u.ofLp i) (Classical.propDecidable _) (s i ω) (-s i ω)) = 1 := by
        change 0 < u.ofLp i * (s i ω * a i) ↔ _
        rcases hs_sign i ω with hs1 | hs1 <;> rcases lt_or_gt_of_ne hu0 with hun | hup
        · rw [hs1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hun)]
          exact ⟨fun h ↦ by linarith [mul_neg_of_neg_of_pos hun (ha i)], fun h ↦ by norm_num at h⟩
        · rw [hs1, ite_eq_left_iff.mpr fun h ↦ absurd hup.le h]
          exact ⟨fun _ ↦ rfl, fun _ ↦ by nlinarith [ha i]⟩
        · rw [hs1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hun)]
          exact ⟨fun _ ↦ by norm_num, fun _ ↦ by nlinarith [ha i]⟩
        · rw [hs1, ite_eq_left_iff.mpr fun h ↦ absurd hup.le h]
          exact ⟨fun h ↦ by linarith [mul_pos hup (ha i)], fun h ↦ by norm_num at h⟩
      by_cases hcond : g.ofLp i ≠ 0 ∧ 0 < u.ofLp i * g.ofLp i
      · simp [hcond, diagNullSignIndicator, hg_sgn.mp hcond.2]
      · have h1 : (@ite ℝ (0 ≤ u.ofLp i) (Classical.propDecidable _) (s i ω) (-s i ω)) ≠ 1 :=
          fun h ↦ hcond ⟨hg_ne i, hg_sgn.mpr h⟩
        simp [hcond, diagNullSignIndicator, h1]
  have hR : diagonalResidualSq u g / ‖u‖ ^ 2 = R := by
    rw [hdiag, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [diagNullWeight, div_mul_eq_mul_div]
  have hD_nn : 0 ≤ diagonalResidualSq u g :=
    le_csInf ⟨_, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _)
  refine ⟨hR, ?_⟩
  rw [trajectoryExplanationRate_def, trajectoryResidualComplexity_positiveDiagonalClass,
    ← Real.sqrt_sq (norm_pos_iff.mpr hu).le, ← Real.sqrt_div hD_nn, hR]

private lemma integrable_and_integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hfa := hf a (Finset.mem_cons_self a s)
    have hcons : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_cons _
    exact ⟨hcons ▸ hfa.add hint_s, by rw [hcons, Finset.sum_cons, integral_add hfa hint_s, heq_s]⟩

/-- Exact expectation $\mathbb{E}[R] = 1/2$ of the normalized diagonal residual. -/
theorem integral_diagNullNormalizedResidual_eq_half {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    {B : ι → Ω → ℝ} (hB_meas : ∀ i, AEMeasurable (B i) μ)
    (hB_mem : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1) (hB_mean : ∀ i, μ[B i] = 1 / 2) :
    μ[diagNullNormalizedResidual w B] = 1 / 2 := by
  have hB_int : ∀ i, Integrable (fun ω ↦ w i * B i ω) μ := fun i ↦
    (Integrable.of_mem_Icc 0 1 (hB_meas i) (hB_mem i)).const_mul (w i)
  rw [diagNullNormalizedResidual_def,
    (integrable_and_integral_finset_sum_real Finset.univ fun i _ ↦ hB_int i).2]
  simp_rw [integral_const_mul, hB_mean, ← Finset.sum_mul, hw, one_mul]

/-- Exact variance $\mathrm{Var}(R) = \frac{1}{4} \sum_i w_i^2$ of the normalized diagonal
residual. -/
theorem variance_diagNullNormalizedResidual_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (w : ι → ℝ) {B : ι → Ω → ℝ}
    (hB_meas : ∀ i, AEMeasurable (B i) μ) (hB_indep : iIndepFun B μ)
    (hB_mem : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1) (hB_var : ∀ i, Var[B i; μ] = 1 / 4) :
    Var[diagNullNormalizedResidual w B; μ] = (1 / 4 : ℝ) * ∑ i : ι, w i ^ 2 := by
  classical
  have hB_lp : ∀ i : ι, MemLp (B i) 2 μ := fun i ↦ MemLp.of_bound (hB_meas i).aestronglyMeasurable 1
    (by filter_upwards [hB_mem i] with ω hω; rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hX_lp : ∀ i : ι, MemLp (fun ω ↦ w i * B i ω) 2 μ := fun i ↦ (hB_lp i).const_mul (w i)
  rw [diagNullNormalizedResidual_def, variance_fun_sum hX_lp]
  have hcov : ∀ i j : ι, cov[fun ω ↦ w i * B i ω, fun ω ↦ w j * B j ω; μ] =
      if i = j then w i ^ 2 * (1 / 4) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        covariance_self (hX_lp i).aemeasurable, variance_const_mul, hB_var i]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
      exact ((hB_indep.indepFun hij).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)).covariance_eq_zero (hX_lp i) (hX_lp j)
  simp_rw [hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, mul_comm]

private lemma measureReal_weighted_sum_tail_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (w : ι → ℝ) {B : ι → Ω → ℝ}
    (hB_meas : ∀ i, AEMeasurable (B i) μ) (hB_indep : iIndepFun B μ)
    (hB_mem : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1) (hB_mean : ∀ i, μ[B i] = 1 / 2)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i : ι, (c * w i) * (B i ω - 1 / 2)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, (c * w i) ^ 2) := by
  have hc_val : ((‖(1 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext; norm_num
  have h0 : ∀ i : ι, HasSubgaussianMGF (fun ω ↦ B i ω - 1 / 2) (1 / 4 : ℝ≥0) μ := fun i ↦ by
    refine hc_val ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hB_meas i).sub_const _) ?_ ?_
    · filter_upwards [hB_mem i] with ω hω; exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    · have hint : Integrable (B i) μ := Integrable.of_mem_Icc 0 1 (hB_meas i) (hB_mem i)
      rw [integral_sub hint (integrable_const _), hB_mean i, integral_const, smul_eq_mul]
      simp [measureReal_def]
  have hind : iIndepFun (fun i ω ↦ (c * w i) * (B i ω - 1 / 2)) μ :=
    hB_indep.comp (fun i x ↦ (c * w i) * (x - 1 / 2))
      fun i ↦ measurable_const.mul (measurable_id.sub_const _)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := Finset.univ)
    (fun i _ ↦ (h0 i).const_mul (c * w i)) ht
  refine htail.trans_eq ?_
  congr 1; simp only [NNReal.coe_sum]
  have hval_r : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  change -t ^ 2 / (2 * ∑ i : ι, (c * w i) ^ 2 * ((1 / 4 : ℝ≥0) : ℝ)) =
    -2 * t ^ 2 / ∑ i : ι, (c * w i) ^ 2
  rw [hval_r, ← Finset.sum_mul,
    show 2 * ((∑ i : ι, (c * w i) ^ 2) * (1 / 4 : ℝ)) = (∑ i : ι, (c * w i) ^ 2) / 2 by ring,
    div_div_eq_mul_div]; ring

/-- **Appendix C.9 Weighted Hoeffding bound**:
$\mathbb{P}\{|R - 1/2| \ge t\} \le 2 \exp(-2 t^2 / \sum_i w_i^2)$ for all $t \ge 0$. -/
theorem measureReal_abs_sub_half_ge_le_exp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    {B : ι → Ω → ℝ} (hB_meas : ∀ i, AEMeasurable (B i) μ) (hB_indep : iIndepFun B μ)
    (hB_mem : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1) (hB_mean : ∀ i, μ[B i] = 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |diagNullNormalizedResidual w B ω - 1 / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, w i ^ 2) := by
  have hpos_sum : ∀ ω, (∑ i : ι, (1 * w i) * (B i ω - 1 / 2)) =
      diagNullNormalizedResidual w B ω - 1 / 2 := fun ω ↦ by
    simp only [one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
      diagNullNormalizedResidual_def]
  have hneg_sum : ∀ ω, (∑ i : ι, (-1 * w i) * (B i ω - 1 / 2)) =
      -(diagNullNormalizedResidual w B ω - 1 / 2) := fun ω ↦ by
    rw [← hpos_sum ω, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpos_tail : μ.real {ω | t ≤ diagNullNormalizedResidual w B ω - 1 / 2} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, w i ^ 2) := by
    have h := measureReal_weighted_sum_tail_le w hB_meas hB_indep hB_mem hB_mean 1 ht
    simp_rw [hpos_sum, one_mul] at h; exact h
  have hneg_tail : μ.real {ω | t ≤ -(diagNullNormalizedResidual w B ω - 1 / 2)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, w i ^ 2) := by
    have h := measureReal_weighted_sum_tail_le w hB_meas hB_indep hB_mem hB_mean (-1) ht
    simp_rw [hneg_sum, neg_one_mul, neg_sq] at h; exact h
  have hsub : {ω | t ≤ |diagNullNormalizedResidual w B ω - 1 / 2|} ⊆
      {ω | t ≤ diagNullNormalizedResidual w B ω - 1 / 2} ∪
        {ω | t ≤ -(diagNullNormalizedResidual w B ω - 1 / 2)} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    exact (le_abs'.mp hω).elim (fun h ↦ Or.inr (by linarith)) Or.inl
  calc μ.real {ω | t ≤ |diagNullNormalizedResidual w B ω - 1 / 2|}
      ≤ μ.real ({ω | t ≤ diagNullNormalizedResidual w B ω - 1 / 2} ∪
          {ω | t ≤ -(diagNullNormalizedResidual w B ω - 1 / 2)}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ diagNullNormalizedResidual w B ω - 1 / 2} +
          μ.real {ω | t ≤ -(diagNullNormalizedResidual w B ω - 1 / 2)} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, w i ^ 2) := by linarith

/-- Weighted Hoeffding bound written in terms of `diagNullEffectiveDim u`. -/
theorem measureReal_abs_sub_half_ge_le_exp_effectiveDim {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) {B : ι → Ω → ℝ}
    (hB_meas : ∀ i, AEMeasurable (B i) μ) (hB_indep : iIndepFun B μ)
    (hB_mem : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1) (hB_mean : ∀ i, μ[B i] = 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |diagNullNormalizedResidual (diagNullWeight u) B ω - 1 / 2|} ≤
      2 * Real.exp (-2 * diagNullEffectiveDim u * t ^ 2) := by
  have hle := measureReal_abs_sub_half_ge_le_exp (diagNullWeight_nonneg_and_sum_eq_one hu).2
    hB_meas hB_indep hB_mem hB_mean ht
  refine hle.trans_eq ?_; congr 2; rw [diagNullEffectiveDim_def, div_eq_mul_inv]; ring

/-- **Appendix C.9 Convergence in probability (general varying spaces)**: as
$d_{\mathrm{eff}} = (\sum_i w_i^2)^{-1} \to \infty$, $R \to 1/2$ in probability and
$1 - \sqrt{R} \to 1 - 1 / \sqrt{2}$ in probability. -/
theorem tendsto_measureReal_diagNullNormalizedResidual {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ n, Fintype (ι n)] {Ω : α → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {w : ∀ n, ι n → ℝ} (hw : ∀ n, ∑ i : ι n, w n i = 1)
    {B : ∀ n, ι n → Ω n → ℝ} (hB_meas : ∀ n i, AEMeasurable (B n i) (μ n))
    (hB_indep : ∀ n, iIndepFun (B n) (μ n))
    (hB_mem : ∀ n i, ∀ᵐ ω ∂(μ n), B n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hB_mean : ∀ n i, (μ n)[B n i] = 1 / 2)
    (hd_eff : Tendsto (fun n ↦ (∑ i : ι n, w n i ^ 2)⁻¹) l atTop) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
        {ω | ε ≤ |diagNullNormalizedResidual (w n) (B n) ω - 1 / 2|}) l (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
        {ω | ε ≤ |(1 - √(diagNullNormalizedResidual (w n) (B n) ω)) - (1 - 1 / √2)|}) l (𝓝 0)) := by
  have hR : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
      {ω | ε ≤ |diagNullNormalizedResidual (w n) (B n) ω - 1 / 2|}) l (𝓝 0) := fun ε hε ↦ by
    have hexp : Tendsto (fun n ↦ 2 * Real.exp (-2 * (∑ i : ι n, w n i ^ 2)⁻¹ * ε ^ 2)) l (𝓝 0) := by
      have hneg : -2 * ε ^ 2 < 0 := by nlinarith [sq_pos_of_pos hε]
      have hrate : Tendsto (fun n ↦ (-2 * ε ^ 2) * (∑ i : ι n, w n i ^ 2)⁻¹) l atBot :=
        (Tendsto.const_mul_atTop_of_neg hneg tendsto_id).comp hd_eff
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hrate) :
          Tendsto (fun n ↦ 2 * Real.exp ((-2 * ε ^ 2) * (∑ i : ι n, w n i ^ 2)⁻¹)) l (𝓝 (2 * 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
      (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
    refine (measureReal_abs_sub_half_ge_le_exp (hw n) (hB_meas n) (hB_indep n)
      (hB_mem n) (hB_mean n) hε.le).trans_eq ?_
    congr 2; rw [div_eq_mul_inv]; ring
  refine ⟨hR, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp
    (ContinuousAt.sub (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2))
      Real.continuous_sqrt.continuousAt) ε hε
  have hhalf : 1 - √(1 / 2 : ℝ) = 1 - 1 / √2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR δ hδ)
    (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ measureReal_mono fun ω hω ↦ ?_
  by_contra hlt
  have hsmall := hδ_map (by
    simpa [Real.dist_eq] using not_le.mp (by simpa [Set.mem_ofPred_eq] using hlt))
  change |(1 - √(diagNullNormalizedResidual (w n) (B n) ω)) - (1 - √(1 / 2 : ℝ))| < ε at hsmall
  rw [hhalf] at hsmall; exact not_lt.mpr hω hsmall

/-- Fixed-probability-space `TendstoInMeasure` specialization of Appendix C.9. -/
theorem tendstoInMeasure_diagNullNormalizedResidual {α Ω : Type*} {l : Filter α}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : α → Type*} [∀ n, Fintype (ι n)]
    {w : ∀ n, ι n → ℝ} (hw : ∀ n, ∑ i : ι n, w n i = 1)
    {B : ∀ n, ι n → Ω → ℝ} (hB_meas : ∀ n i, AEMeasurable (B n i) μ)
    (hB_indep : ∀ n, iIndepFun (B n) μ)
    (hB_mem : ∀ n i, ∀ᵐ ω ∂μ, B n i ω ∈ Set.Icc (0 : ℝ) 1) (hB_mean : ∀ n i, μ[B n i] = 1 / 2)
    (hd_eff : Tendsto (fun n ↦ (∑ i : ι n, w n i ^ 2)⁻¹) l atTop) :
    TendstoInMeasure μ (fun n ω ↦ diagNullNormalizedResidual (w n) (B n) ω) l (fun _ ↦ 1 / 2) ∧
      TendstoInMeasure μ (fun n ω ↦ 1 - √(diagNullNormalizedResidual (w n) (B n) ω)) l
        (fun _ ↦ 1 - 1 / √2) := by
  obtain ⟨hR, hT⟩ := tendsto_measureReal_diagNullNormalizedResidual hw hB_meas hB_indep hB_mem
    hB_mean hd_eff
  rw [tendstoInMeasure_iff_measureReal_norm, tendstoInMeasure_iff_measureReal_norm]
  simpa only [Real.norm_eq_abs] using ⟨hR, hT⟩

/-- End-to-end Appendix C.9 sign-null theorem combining the independent-sign bridge, mean,
variance, Hoeffding bound, and convergence in probability of both normalized residual and TGER. -/
theorem tendsto_diagNull_signModel {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {Ω : α → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {u : ∀ n, EuclideanSpace ℝ (ι n)} (hu : ∀ n, u n ≠ 0)
    {a : ∀ n, ι n → ℝ} (ha : ∀ n i, 0 < a n i)
    {s : ∀ n, ι n → Ω n → ℝ} (hs_meas : ∀ n i, Measurable (s n i))
    (hs_indep : ∀ n, iIndepFun (s n) (μ n))
    (hs_sign : ∀ n i ω, s n i ω = 1 ∨ s n i ω = -1)
    (hs_symm : ∀ n i, (μ n).real {ω | s n i ω = 1} = (μ n).real {ω | s n i ω = -1})
    (hd_eff : Tendsto (fun n ↦ diagNullEffectiveDim (u n)) l atTop) :
    let g := fun n ω ↦ WithLp.toLp 2 (fun i ↦ s n i ω * a n i)
    let R := fun n ω ↦ diagonalResidualSq (u n) (g n ω) / ‖u n‖ ^ 2
    let T := fun n ω ↦ trajectoryExplanationRate (positiveDiagonalClass (g n ω)) (u n)
    (∀ n, (μ n)[R n] = 1 / 2) ∧
      (∀ n, Var[R n; μ n] = (1 / 4 : ℝ) * ∑ i : ι n, diagNullWeight (u n) i ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |R n ω - 1 / 2|}) l (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |T n ω - (1 - 1 / √2)|}) l (𝓝 0)) := by
  intro g R T
  have hB := fun n ↦ diagNullSignIndicator_properties (u n) (hs_meas n) (hs_indep n)
    (hs_sign n) (hs_symm n)
  have hR_eq : ∀ n, R n = diagNullNormalizedResidual (diagNullWeight (u n))
      (diagNullSignIndicator (u n) (s n)) := fun n ↦ funext fun ω ↦
    (diagonalResidualSq_div_norm_sq_eq_weighted_sum (hu n) (ha n) (hs_sign n) ω).1
  have hT_eq : ∀ n, T n = fun ω ↦ 1 - √(diagNullNormalizedResidual (diagNullWeight (u n))
      (diagNullSignIndicator (u n) (s n)) ω) := fun n ↦ funext fun ω ↦
    (diagonalResidualSq_div_norm_sq_eq_weighted_sum (hu n) (ha n) (hs_sign n) ω).2
  obtain ⟨htR, htT⟩ := tendsto_measureReal_diagNullNormalizedResidual
    (fun n ↦ (diagNullWeight_nonneg_and_sum_eq_one (hu n)).2)
    (fun n i ↦ ((hB n).1 i).aemeasurable) (fun n ↦ (hB n).2.1)
    (fun n i ↦ Filter.Eventually.of_forall fun ω ↦ ((hB n).2.2.1 i ω).2)
    (fun n ↦ (hB n).2.2.2.1) hd_eff
  refine ⟨fun n ↦ hR_eq n ▸ integral_diagNullNormalizedResidual_eq_half
      (diagNullWeight_nonneg_and_sum_eq_one (hu n)).2 (fun i ↦ ((hB n).1 i).aemeasurable)
      (fun i ↦ Filter.Eventually.of_forall fun ω ↦ ((hB n).2.2.1 i ω).2) (hB n).2.2.2.1,
    fun n ↦ hR_eq n ▸ variance_diagNullNormalizedResidual_eq (diagNullWeight (u n))
      (fun i ↦ ((hB n).1 i).aemeasurable) (hB n).2.1
      (fun i ↦ Filter.Eventually.of_forall fun ω ↦ ((hB n).2.2.1 i ω).2) (hB n).2.2.2.2,
    fun ε hε ↦ by simpa only [hR_eq] using htR ε hε,
    fun ε hε ↦ by simpa only [hT_eq] using htT ε hε⟩

end Papers.arxiv_2607_07206
