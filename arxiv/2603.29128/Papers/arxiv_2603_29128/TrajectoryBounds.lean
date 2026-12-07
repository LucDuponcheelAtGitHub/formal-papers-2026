module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.ProximalGap
public import Papers.arxiv_2603_29128.BacktrackingInit

import Papers.arxiv_2603_29128.Convergence
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Compact-Ball Trajectory Boundedness and Local Lipschitz Bounds for ADUCA

Formalization of uniform $\boldsymbol{\Lambda}$-ball trajectory boundedness for `ADUCA` iterates
$(\mathbf{u}_k, \mathbf{v}_k)_{k \ge 0}$ and the resulting uniform finite bounds on the local
full and delayed-cyclic Lipschitz ratios $L_k, \widehat{L}_k$ (`arXiv:2603.29128v1`, Section 3.2,
footnote 2, and Theorem 4.4).

## Main declarations

- `Papers.arxiv_2603_29128.aduca_iterates_mem_compact_ball`: uniform compact
  $\boldsymbol{\Lambda}$-ball containment for $(\mathbf{u}_k, \mathbf{v}_k)$ around
  $\mathbf{u}^*$ together with finite local Lipschitz bounds $L_{\mathrm{loc}},
  \widehat{L}_{\mathrm{loc}} > 0$ on $L_k$ and $\widehat{L}_k$ for all $k \ge 1$.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `main.tex:824-833` (footnote 2) and Theorem 4.4 (`main.tex:1084-1091`):
  `aduca_iterates_mem_compact_ball`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- Uniform compact-ball trajectory boundedness and local Lipschitz finiteness
(`main.tex:826`): under `theorem_bound_gap`, all iterates
$\mathbf{u}_k, \mathbf{v}_k$ ($k \ge 0$) stay inside a compact $\boldsymbol{\Lambda}$-ball around
$\mathbf{u}^*$, and there exist finite positive bounds
$L_{\mathrm{loc}}, \widehat{L}_{\mathrm{loc}}$ bounding $L_k$ and $\widehat{L}_k$ for every
$k \ge 1$. -/
theorem aduca_iterates_mem_compact_ball {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ : ℝ} {a : ℕ → ℝ} {u₀ uStar : TotalVec d}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ) (hlip : LocalBlockLipschitzOp lam F)
    (hp : ValidHyperparams β γ ρ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ (a 0)
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      a)
    (hInit : BacktrackStopCond lam F gBlock u₀ (a 0)) :
    ∃ R : ℝ, 0 ≤ R ∧
      IsCompact (Matrix.weightedClosedBall (concatDiag lam) uStar R) ∧
      (∀ k : ℕ, aducaV lam F gBlock β ρ μ u₀ a k ∈
          Matrix.weightedClosedBall (concatDiag lam) uStar R ∧
        aducaU lam F gBlock β ρ μ u₀ a k ∈
          Matrix.weightedClosedBall (concatDiag lam) uStar R) ∧
      ∃ L_loc hatL_loc : ℝ, 0 < L_loc ∧ 0 < hatL_loc ∧
        ∀ k : ℕ, 1 ≤ k →
          localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a k)
            (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) ≤ L_loc ∧
          localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a k)
            (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) ≤ hatL_loc := by
  set M := concatDiag lam
  have hM_pd : M.PosDef := posDef_concatDiag hg.posDiag
  have hM_psd : M.PosSemidef := hM_pd.posSemidef
  have ha := hStep.a_pos; have hμ := hg.mu_nonneg; have hβ := hp.beta_pos
  have h1β := hp.one_sub_beta_pos
  set d₀ := Matrix.weightedNorm M (uStar - u₀)
  have hd₀_nn : 0 ≤ d₀ := Matrix.weightedNorm_nonneg _ _
  set C_dist := aducaDistConst β γ μ (a 0) lam u₀ uStar
  set R_v := max (3 * d₀) (Real.sqrt C_dist)
  have hR_v_nn : 0 ≤ R_v := le_trans (by linarith) (le_max_left _ _)
  have hv_bound : ∀ k : ℕ, Matrix.weightedNorm M (uStar - aducaV lam F gBlock β ρ μ u₀ a k) ≤
      R_v := fun k ↦ by
    rcases k with _ | _ | K
    · rw [aducaV_zero]; exact le_trans (by linarith) (le_max_left _ _)
    · have hv1_eq : uStar - aducaV lam F gBlock β ρ μ u₀ a 1 =
          (1 - β) • (uStar - aducaU lam F gBlock β ρ μ u₀ a 1) + β • (uStar - u₀) := by
        rw [aducaV_succ, aducaV_zero]; module
      have htri := Matrix.weightedNorm_add_le_of_posSemidef hM_psd
        ((1 - β) • (uStar - aducaU lam F gBlock β ρ μ u₀ a 1)) (β • (uStar - u₀))
      rw [← hv1_eq, Matrix.weightedNorm_smul, Matrix.weightedNorm_smul, abs_of_pos h1β,
        abs_of_pos hβ] at htri
      have hu1_tri := Matrix.weightedNorm_add_le_of_posSemidef hM_psd
        (uStar - u₀) (-(aducaU lam F gBlock β ρ μ u₀ a 1 - u₀))
      rw [← sub_eq_add_neg, show (uStar - u₀) - (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) =
        uStar - aducaU lam F gBlock β ρ μ u₀ a 1 by abel, Matrix.weightedNorm_neg] at hu1_tri
      have h1_sq := first_step_dist_sq_le (β := β) (ρ := ρ) hsol hg (ha 0) hInit
      have h1_norm : Matrix.weightedNorm M (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ≤
          2 * d₀ := by
        nlinarith [sq_nonneg d₀,
          Matrix.weightedNorm_nonneg M (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀)]
      exact le_trans (by nlinarith) (le_max_left _ _)
    · have hmain := (theorem_bound_gap hmono hsol hg hlip hp hStep hInit
        (show 1 ≤ K + 1 by omega)).2.2
      have h1θ := one_le_aducaTheta hp hμ ha (K + 1)
      have hsq_le : Matrix.weightedNorm M
          (uStar - aducaV lam F gBlock β ρ μ u₀ a (K + 1 + 1)) ^ 2 ≤ C_dist := by
        nlinarith [sq_nonneg
          (Matrix.weightedNorm M (uStar - aducaV lam F gBlock β ρ μ u₀ a (K + 1 + 1)))]
      exact le_trans (Real.le_sqrt_of_sq_le hsq_le) (le_max_right _ _)
  set R := ((1 + β) / (1 - β)) * R_v
  have hR_nn : 0 ≤ R := by positivity
  have hR_ge : R_v ≤ R := by
    have : 1 ≤ (1 + β) / (1 - β) := (one_le_div h1β).mpr (by linarith); nlinarith
  have hu_bound : ∀ k : ℕ, Matrix.weightedNorm M (uStar - aducaU lam F gBlock β ρ μ u₀ a k) ≤
      R := fun k ↦ by
    rcases k with _ | k
    · rw [aducaU_zero]; exact le_trans (le_trans (by linarith) (le_max_left _ _)) hR_ge
    · have hu_id : uStar - aducaU lam F gBlock β ρ μ u₀ a (k + 1) =
          (1 / (1 - β)) • (uStar - aducaV lam F gBlock β ρ μ u₀ a (k + 1)) +
            (-(β / (1 - β))) • (uStar - aducaV lam F gBlock β ρ μ u₀ a k) := by
        have hscaled : (1 - β) • (uStar - aducaU lam F gBlock β ρ μ u₀ a (k + 1)) =
            (uStar - aducaV lam F gBlock β ρ μ u₀ a (k + 1)) -
              β • (uStar - aducaV lam F gBlock β ρ μ u₀ a k) := by rw [aducaV_succ]; module
        calc uStar - aducaU lam F gBlock β ρ μ u₀ a (k + 1)
            = (1 - β)⁻¹ • ((1 - β) • (uStar - aducaU lam F gBlock β ρ μ u₀ a (k + 1))) := by
              rw [smul_smul, inv_mul_cancel₀ h1β.ne', one_smul]
          _ = (1 - β)⁻¹ • ((uStar - aducaV lam F gBlock β ρ μ u₀ a (k + 1)) -
                β • (uStar - aducaV lam F gBlock β ρ μ u₀ a k)) := by rw [hscaled]
          _ = _ := by rw [smul_sub, smul_smul, one_div]; module
      have htri := Matrix.weightedNorm_add_le_of_posSemidef hM_psd
        ((1 / (1 - β)) • (uStar - aducaV lam F gBlock β ρ μ u₀ a (k + 1)))
        ((-(β / (1 - β))) • (uStar - aducaV lam F gBlock β ρ μ u₀ a k))
      rw [← hu_id, Matrix.weightedNorm_smul, Matrix.weightedNorm_smul,
        abs_of_pos (div_pos zero_lt_one h1β), abs_neg, abs_of_pos (div_pos hβ h1β)] at htri
      have h1 := mul_le_mul_of_nonneg_left (hv_bound (k + 1)) (by positivity : 0 ≤ 1 / (1 - β))
      have h2 := mul_le_mul_of_nonneg_left (hv_bound k) (by positivity : 0 ≤ β / (1 - β))
      linarith [show (1 / (1 - β)) * R_v + (β / (1 - β)) * R_v = R by dsimp only [R]; ring]
  set R_hyb := Real.sqrt 2 * R
  obtain ⟨Q, hQ_psd, hQ_lip⟩ := (localBlockLipschitzOp_def lam F).mp hlip
    (Matrix.weightedClosedBall M uStar R_hyb)
    (Matrix.isCompact_weightedClosedBall_of_posDef hM_pd uStar R_hyb)
  have hhyb_mem : ∀ k i, cyclicHybrid (aducaU lam F gBlock β ρ μ u₀ a k)
      (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) i ∈
      Matrix.weightedClosedBall M uStar R_hyb := fun k i ↦ by
    rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def]
    have hsplit : ∑ j : Fin m, Matrix.weightedNorm (blockDiag lam j)
        (blockExtract (uStar - cyclicHybrid (aducaU lam F gBlock β ρ μ u₀ a k)
          (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) i) j) ^ 2 ≤
        ∑ j : Fin m, (Matrix.weightedNorm (blockDiag lam j)
            (blockExtract (uStar - aducaU lam F gBlock β ρ μ u₀ a k) j) ^ 2 +
          Matrix.weightedNorm (blockDiag lam j)
            (blockExtract (uStar - aducaU lam F gBlock β ρ μ u₀ a (k - 1)) j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [blockExtract_sub, blockExtract_sub, blockExtract_sub]
      by_cases hji : j < i
      · rw [blockExtract_cyclicHybrid_of_lt _ _ hji]
        linarith [sq_nonneg (Matrix.weightedNorm (blockDiag lam j)
          (blockExtract uStar j - blockExtract (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) j))]
      · rw [blockExtract_cyclicHybrid_of_le _ _ (not_lt.mp hji)]
        linarith [sq_nonneg (Matrix.weightedNorm (blockDiag lam j)
          (blockExtract uStar j - blockExtract (aducaU lam F gBlock β ρ μ u₀ a k) j))]
    have hsq : Matrix.weightedNorm M (uStar - cyclicHybrid (aducaU lam F gBlock β ρ μ u₀ a k)
        (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) i) ^ 2 ≤ R_hyb ^ 2 := by
      rw [weightedNorm_concatDiag_sq hg.posDiag]
      have hsum_bd : ∑ j : Fin m, (Matrix.weightedNorm (blockDiag lam j)
            (blockExtract (uStar - aducaU lam F gBlock β ρ μ u₀ a k) j) ^ 2 +
          Matrix.weightedNorm (blockDiag lam j)
            (blockExtract (uStar - aducaU lam F gBlock β ρ μ u₀ a (k - 1)) j) ^ 2) =
          Matrix.weightedNorm M (uStar - aducaU lam F gBlock β ρ μ u₀ a k) ^ 2 +
          Matrix.weightedNorm M (uStar - aducaU lam F gBlock β ρ μ u₀ a (k - 1)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← weightedNorm_concatDiag_sq hg.posDiag,
          ← weightedNorm_concatDiag_sq hg.posDiag]
      have hb1 := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hu_bound k) 2
      have hb2 := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hu_bound (k - 1)) 2
      dsimp only [R_hyb]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    nlinarith [Matrix.weightedNorm_nonneg M (uStar - cyclicHybrid
      (aducaU lam F gBlock β ρ μ u₀ a k) (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) i),
      mul_nonneg (Real.sqrt_nonneg 2) hR_nn]
  have hu_mem_hyb : ∀ k, aducaU lam F gBlock β ρ μ u₀ a k ∈
      Matrix.weightedClosedBall M uStar R_hyb := fun k ↦ by
    have hR_le : R ≤ R_hyb := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      dsimp only [R_hyb]; nlinarith
    exact Matrix.weightedClosedBall_mono M uStar hR_le
      (by rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def]; exact hu_bound k)
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ w : TotalVec d, c * ‖w‖ ^ 2 ≤ Matrix.weightedNorm M w ^ 2 := by
    by_cases hne : (Finset.univ : Finset (BlockIdx d)).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ :=
        Finset.exists_min_image Finset.univ (fun p : BlockIdx d ↦ lam p.1 p.2) hne
      refine ⟨lam p₀.1 p₀.2, (isPosBlockDiag_iff.mp hg.posDiag) p₀.1 p₀.2, fun w ↦ ?_⟩
      rw [Matrix.weightedNorm_sq_of_posSemidef hM_psd]
      have hdot : ⟪w, M.toEuclideanLin w⟫_ℝ = ∑ p : BlockIdx d, lam p.1 p.2 * w.ofLp p ^ 2 := by
        rw [show M.toEuclideanLin w = Matrix.toEuclideanCLM (𝕜 := ℝ) M w by rfl,
          Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, M, concatDiag_def, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hdot, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hp₀ p (Finset.mem_univ p)) (sq_nonneg _)
    · refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hemp : IsEmpty (BlockIdx d) := ⟨fun p ↦ by
        have := Finset.mem_univ p; rw [hne] at this; exact Finset.notMem_empty p this⟩
      have hw0 : w = 0 := by apply WithLp.ofLp_injective 2; ext p; exact hemp.elim p
      simp [hw0]
  obtain ⟨c, hc_pos, hc_bd⟩ := hlow
  have hQ_bound : ∀ i : Fin m, ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ w : TotalVec d, Matrix.weightedNorm (Q i) w ^ 2 ≤ Cq * Matrix.weightedNorm M w ^ 2 := by
    intro i
    obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hQ_psd i)
    have hAT : Aᵀ * A = Q i := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
    refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 / c, by positivity, fun w ↦ ?_⟩
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm w
    rw [show A.toEuclideanLin w = Matrix.toEuclideanCLM (𝕜 := ℝ) A w by rfl]
    have hsq1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A w‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ‖w‖ ^ 2 := by
      have := mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (norm_nonneg w)
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A w)]
    have hdiv : ‖w‖ ^ 2 ≤ Matrix.weightedNorm M w ^ 2 / c :=
      (le_div_iff₀ hc_pos).mpr (by linarith [hc_bd w])
    have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖)
    linarith [show ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * (Matrix.weightedNorm M w ^ 2 / c) =
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 / c) * Matrix.weightedNorm M w ^ 2 by ring]
  choose CQ hCQ_nn hCQ_bd using hQ_bound
  set Lsq := ∑ i : Fin m, CQ i; set L_loc := Real.sqrt Lsq + 1
  have hLsq_nn : 0 ≤ Lsq := Finset.sum_nonneg fun i _ ↦ hCQ_nn i
  have hL_pos : 0 < L_loc := by positivity
  have hLsq_le : Lsq ≤ L_loc ^ 2 := by
    nlinarith [Real.sq_sqrt hLsq_nn, Real.sqrt_nonneg Lsq]
  refine ⟨R, hR_nn, Matrix.isCompact_weightedClosedBall_of_posDef hM_pd uStar R,
    fun k ↦ ⟨by rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def]
                exact le_trans (hv_bound k) hR_ge,
      by rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def]; exact hu_bound k⟩,
    L_loc, L_loc, hL_pos, hL_pos, fun k _ ↦ ?_⟩
  set uk := aducaU lam F gBlock β ρ μ u₀ a k
  set uk1 := aducaU lam F gBlock β ρ μ u₀ a (k - 1)
  have hL_le : localLipL lam F uk uk1 ≤ L_loc := by
    rw [localLipL_def]
    rcases eq_or_lt_of_le (Matrix.weightedNorm_nonneg M (uk - uk1)) with h0 | hpos
    · rw [← h0, div_zero]; exact hL_pos.le
    · rw [div_le_iff₀ hpos]
      have hsq : Matrix.weightedNorm (concatDiagInv lam) (F uk - F uk1) ^ 2 ≤
          L_loc ^ 2 * Matrix.weightedNorm M (uk - uk1) ^ 2 := by
        rw [weightedNorm_concatDiagInv_sq hg.posDiag]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hLsq_le (sq_nonneg _))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [blockExtract_sub, ← blockOp_def, ← blockOp_def]
        exact le_trans (pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _)
          (hQ_lip i uk (hu_mem_hyb k) uk1 (hu_mem_hyb (k - 1))) 2) (hCQ_bd i (uk - uk1))
      nlinarith [Matrix.weightedNorm_nonneg (concatDiagInv lam) (F uk - F uk1),
        mul_nonneg hL_pos.le hpos.le]
  have hhatL_le : localLipHatL lam F uk uk1 ≤ L_loc := by
    rw [localLipHatL_def]
    rcases eq_or_lt_of_le (Matrix.weightedNorm_nonneg M (uk - uk1)) with h0 | hpos
    · rw [← h0, div_zero]; exact hL_pos.le
    · rw [div_le_iff₀ hpos]
      have hsq : Matrix.weightedNorm (concatDiagInv lam)
          (F uk - delayedCyclicOp F uk uk1) ^ 2 ≤
          L_loc ^ 2 * Matrix.weightedNorm M (uk - uk1) ^ 2 := by
        rw [weightedNorm_concatDiagInv_sq hg.posDiag]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hLsq_le (sq_nonneg _))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [blockExtract_sub, blockExtract_delayedCyclicOp, ← blockOp_def]
        have hli := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _)
          (hQ_lip i uk (hu_mem_hyb k) (cyclicHybrid uk uk1 i) (hhyb_mem k i)) 2
        have htrunc_le : Matrix.weightedNorm M (uk - cyclicHybrid uk uk1 i) ^ 2 ≤
            Matrix.weightedNorm M (uk - uk1) ^ 2 := by
          rw [weightedNorm_concatDiag_sq hg.posDiag, weightedNorm_concatDiag_sq hg.posDiag]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [blockExtract_sub, blockExtract_sub]
          by_cases hji : j < i
          · rw [blockExtract_cyclicHybrid_of_lt _ _ hji, sub_self, Matrix.weightedNorm_zero,
              sq, zero_mul]
            exact sq_nonneg _
          · rw [blockExtract_cyclicHybrid_of_le _ _ (not_lt.mp hji)]
        exact le_trans hli
          (le_trans (hCQ_bd i _) (mul_le_mul_of_nonneg_left htrunc_le (hCQ_nn i)))
      nlinarith [Matrix.weightedNorm_nonneg (concatDiagInv lam) (F uk - delayedCyclicOp F uk uk1),
        mul_nonneg hL_pos.le hpos.le]
  exact ⟨hL_le, hhatL_le⟩

end Papers.arxiv_2603_29128

end
