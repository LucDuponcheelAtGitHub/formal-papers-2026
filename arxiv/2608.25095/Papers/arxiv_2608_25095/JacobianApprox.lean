module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25095.JacobianLemmas

/-!
# $M$-Step Truncated Power-Flow Jacobian Approximation Error

Formalizes Proposition 1 (`prop:approx_error`, `main.tex:313-335`, `appendix.tex:378-455`) of
`arXiv:2608.25095v2` under standard Lean axioms, together with Implicit Function Theorem
corollaries, a sharp counterexample for $0 < v^{\mathrm{min}} < 1$, and a $2$-node non-vacuity
witness.

## Main declarations

* `Papers.arxiv_2608_25095.approxErrorCoeffPaper`, `approxErrorCoeffRepaired`,
  `approxErrorCoeffRepaired_le_paper_of_one_le`: Printed and repaired error coefficients.
* `Papers.arxiv_2608_25095.prop_approx_error_repaired`, `prop_approx_error_of_one_le_vMin`:
  Proposition 1 on a local fixed-point branch (repaired for all $v^{\mathrm{min}} > 0$, and
  exact printed bound for $v^{\mathrm{min}} \ge 1$).
* `Papers.arxiv_2608_25095.prop_approx_error_repaired_ift`,
  `prop_approx_error_of_one_le_vMin_ift`: IFT corollaries eliminating external branch binders.
* `Papers.arxiv_2608_25095.prop_approx_error_counterexample`, `prop_approx_error_nonvacuous`:
  $1$-node counterexample for $0 < v^{\mathrm{min}} < 1$ and $2$-node non-vacuity witness.

## Formalization Notes

In `appendix.tex:418`, $\|J_{\mathbf{s}}\mathbf{G}(\mathbf{v}_\star, \mathbf{s}) -
J_{\mathbf{s}}\mathbf{G}(\mathbf{v}_{k-M+m}, \mathbf{s})\|_\infty$ is bounded by
$L_{\mathbf{s}} \|\Delta \mathbf{v}_{k-M+m}\|_\infty$ instead of the sharp bound
$(L_{\mathbf{s}} / v^{\mathrm{min}}) \|\Delta \mathbf{v}_{k-M+m}\|_\infty$ (`jacSG_lipschitz_v`).
The printed bound holds when $v^{\mathrm{min}} \ge 1$ (`prop_approx_error_of_one_le_vMin`), can
fail when $0 < v^{\mathrm{min}} < 1$ (`prop_approx_error_counterexample`), and holds for all
$v^{\mathrm{min}} > 0$ after replacing $L_{\mathbf{s}}$ by $L_{\mathbf{s}} / v^{\mathrm{min}}$
(`prop_approx_error_repaired`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_25095

open Matrix
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Operator Topology

/-! ### Proposition 1 Coefficients and Proof -/

section Proposition1

/-- Printed coefficient $L_j$ in Proposition 1. -/
noncomputable def approxErrorCoeffPaper {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) (M j : ℕ) : ℝ :=
  if j < M then
    lipSConst R vMin + (lipVConst R sMax vMin * lipSConst R vMin) / (1 - betaConst R sMax vMin)
  else lipSConst R vMin

lemma approxErrorCoeffPaper_def {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) (M j : ℕ) :
    approxErrorCoeffPaper R sMax vMin M j = if j < M then
      lipSConst R vMin + (lipVConst R sMax vMin * lipSConst R vMin) / (1 - betaConst R sMax vMin)
    else lipSConst R vMin := by rfl

/-- Repaired coefficient $L_j^{\mathrm{rep}}$ replacing leading $L_{\mathbf{s}}$ by
$L_{\mathbf{s}} / v^{\mathrm{min}}$. -/
noncomputable def approxErrorCoeffRepaired {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) (M j : ℕ) : ℝ :=
  if j < M then
    lipSConst R vMin / vMin +
      (lipVConst R sMax vMin * lipSConst R vMin) / (1 - betaConst R sMax vMin)
  else lipSConst R vMin / vMin

lemma approxErrorCoeffRepaired_def {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) (M j : ℕ) :
    approxErrorCoeffRepaired R sMax vMin M j = if j < M then
      lipSConst R vMin / vMin +
        (lipVConst R sMax vMin * lipSConst R vMin) / (1 - betaConst R sMax vMin)
    else lipSConst R vMin / vMin := by rfl

/-- When $v^{\mathrm{min}} \ge 1$, $L_j^{\mathrm{rep}} \le L_j$. -/
lemma approxErrorCoeffRepaired_le_paper_of_one_le {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax : ℝ) {vMin : ℝ}
    (hvMin : 1 ≤ vMin) (M j : ℕ) :
    approxErrorCoeffRepaired R sMax vMin M j ≤ approxErrorCoeffPaper R sMax vMin M j := by
  have hLs : 0 ≤ lipSConst R vMin := by
    rw [lipSConst_def]; exact div_nonneg (norm_nonneg R) (by linarith)
  have hdiv : lipSConst R vMin / vMin ≤ lipSConst R vMin := div_le_self hLs hvMin
  rw [approxErrorCoeffRepaired_def, approxErrorCoeffPaper_def]
  split_ifs <;> linarith

/-- Double-sum reindexing and geometric-series bound for $\mathbf{T}_2$ in Proposition 1. -/
private lemma double_sum_geometric_bound (M : ℕ) {β C : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C) (d : ℕ → ℝ) (hd : ∀ s < M, 0 ≤ d s) :
    ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range (M - 1 - m), C * (β ^ (M - 2 - m) * d (m + 1 + s)) ≤
      (C / (1 - β)) * ∑ j ∈ Finset.Icc 1 M,
        (if j < M then (1 : ℝ) else 0) * β ^ (j - 1) * d (M - j) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rcases M with _ | M
  · simp
  · have hstep1 :
        ∑ m ∈ Finset.range (M + 1),
          ∑ s ∈ Finset.range (M + 1 - 1 - m), C * (β ^ (M + 1 - 2 - m) * d (m + 1 + s)) =
        ∑ m ∈ Finset.range M, ∑ r ∈ Finset.Ico (m + 1) (M + 1), C * (β ^ (M - 1 - m) * d r) := by
      rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, Finset.range_zero,
        Finset.sum_empty, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [show M + 1 - 2 - m = M - 1 - m by omega, Finset.sum_Ico_eq_sum_range,
        show M + 1 - (m + 1) = M - m by omega]
    have hswap :
        ∑ m ∈ Finset.range M, ∑ r ∈ Finset.Ico (m + 1) (M + 1), C * (β ^ (M - 1 - m) * d r) =
        ∑ r ∈ Finset.Ico 1 (M + 1), C * d r * (∑ m ∈ Finset.range r, β ^ (M - 1 - m)) := by
      have hfilter :
          ∑ m ∈ Finset.range M, ∑ r ∈ Finset.Ico (m + 1) (M + 1), C * (β ^ (M - 1 - m) * d r) =
          ∑ m ∈ Finset.range (M + 1), ∑ r ∈ Finset.Ico 1 (M + 1),
            if m < r then C * (β ^ (M - 1 - m) * d r) else 0 := by
        rw [Finset.sum_range_succ]
        have hlast : ∑ r ∈ Finset.Ico 1 (M + 1),
            (if M < r then C * (β ^ (M - 1 - M) * d r) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by rw [Finset.mem_Ico] at hr; simp [show ¬(M < r) by omega]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hfilter, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr; rw [← Finset.sum_filter, Finset.mul_sum,
        show (Finset.range (M + 1)).filter (fun m ↦ m < r) = Finset.range r by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hgeom_le : ∀ r ∈ Finset.Ico 1 (M + 1),
        ∑ m ∈ Finset.range r, β ^ (M - 1 - m) ≤ β ^ (M - r) / (1 - β) := fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      have hfactor : ∑ m ∈ Finset.range r, β ^ (M - 1 - m) =
          β ^ (M - r) * ∑ j ∈ Finset.range r, β ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j ↦ β ^ (M - r) * β ^ j) r]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm; rw [← pow_add, show M - r + (r - 1 - m) = M - 1 - m by omega]
      rw [hfactor, geom_sum_eq (ne_of_lt hβ1),
        show (β ^ r - 1) / (β - 1) = (1 - β ^ r) / (1 - β) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt h1β)
      simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hβ0 r)) (pow_nonneg hβ0 _)
    rw [hstep1, hswap]
    calc
      ∑ r ∈ Finset.Ico 1 (M + 1), C * d r * (∑ m ∈ Finset.range r, β ^ (M - 1 - m))
        ≤ ∑ r ∈ Finset.Ico 1 (M + 1), C * d r * (β ^ (M - r) / (1 - β)) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hgeom_le r hr)
            (mul_nonneg hC (hd r (Finset.mem_Ico.mp hr).2))
      _ = (C / (1 - β)) * ∑ r ∈ Finset.Ico 1 (M + 1), β ^ (M - r) * d r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (C / (1 - β)) * ∑ j ∈ Finset.Icc 1 (M + 1),
            (if j < M + 1 then (1 : ℝ) else 0) * β ^ (j - 1) * d (M + 1 - j) := by
          congr 1
          rw [show Finset.Icc 1 (M + 1) = Insert.insert (M + 1) (Finset.Ico 1 (M + 1)) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp)]
          simp only [lt_irrefl, ↓reduceIte, zero_mul, zero_add]
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
            show M + 1 - 1 = M by omega, ← Finset.sum_range_reflect
              (fun k ↦ (if 1 + k < M + 1 then (1 : ℝ) else 0) *
                β ^ (1 + k - 1) * d (M + 1 - (1 + k))) M]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp only [show 1 + (M - 1 - k) < M + 1 by omega, ↓reduceIte, one_mul]
          rw [show M - (1 + k) = 1 + (M - 1 - k) - 1 by omega,
            show M + 1 - (1 + (M - 1 - k)) = 1 + k by omega]

/-- **Proposition 1** (Repaired for all $v^{\mathrm{min}} > 0$ on a local fixed-point branch). -/
theorem prop_approx_error_repaired {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {M k : ℕ} (hMk : M ≤ k)
    {vInit : Fin N_p → ℂ} {vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ)} {s : Fin N_p → ℂ}
    (hfp : ∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s')
    (hDiff : DifferentiableAt ℝ vStar s)
    (hΩStar : (vStar s, s) ∈ operatingDomain sMax vMin)
    (hΩIter : ∀ j ∈ Finset.Icc 1 M,
      (psiIter R w (k - j) vInit s, s) ∈ operatingDomain sMax vMin) :
    ‖mStepApproxJac R w M k vInit s - fderiv ℝ vStar s‖ ≤
      ((betaConst R sMax vMin) ^ M / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
        ∑ j ∈ Finset.Icc 1 M, approxErrorCoeffRepaired R sMax vMin M j *
          (betaConst R sMax vMin) ^ (j - 1) *
          ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
  set β := betaConst R sMax vMin
  set Ls := lipSConst R vMin
  set Lv := lipVConst R sMax vMin
  set A := jacVPsi R w M (vStar s) s
  set B := jacSPsi R w M (vStar s) s
  set Btilde := mStepApproxJac R w M k vInit s
  set Jstar := fderiv ℝ vStar s
  have hfps : powerFlowMap R w (vStar s) s = vStar s := hfp.self_of_nhds
  have h1β : 0 < 1 - β := sub_pos.mpr hAs.betaConst_lt_one
  have hBounds := le_Jac_M_bounds hAs w M hfps hΩStar
  have hJrel := fixedPoint_fderiv_relation hAs w M hfp hΩStar hDiff
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have hBtilde0 : Btilde = 0 := by
      change mStepApproxJac R w 0 k vInit s = 0
      rw [mStepApproxJac_def, jacSPsi_def]
      simpa using (hasFDerivAt_psiIter_s R w 0 (psiIter R w (k - 0) vInit s) s (by simp)).fderiv
    rw [hBtilde0, zero_sub, norm_neg, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero,
      pow_zero]
    have hBounds1 := le_Jac_M_bounds hAs w 1 hfps hΩStar
    have hA1 : ‖jacVPsi R w 1 (vStar s) s‖ < 1 :=
      lt_of_le_of_lt (by simpa using hBounds1.1) hAs.betaConst_lt_one
    have hIneq1 := le_matrix_ineq (jacVPsi R w 1 (vStar s) s) (jacSPsi R w 1 (vStar s) s) 0 Jstar
      hA1 (fixedPoint_fderiv_relation hAs w 1 hfp hΩStar hDiff)
    rw [sub_zero, sub_zero] at hIneq1
    have hB1 : ‖jacSPsi R w 1 (vStar s) s‖ ≤ Ls := by
      have h := hBounds1.2; rwa [pow_one, div_self (ne_of_gt h1β), one_mul] at h
    have hfrac : ‖jacVPsi R w 1 (vStar s) s‖ / (1 - ‖jacVPsi R w 1 (vStar s) s‖) ≤ β / (1 - β) := by
      have hle : ‖jacVPsi R w 1 (vStar s) s‖ ≤ β := by simpa using hBounds1.1
      rw [div_le_div_iff₀ (sub_pos.mpr hA1) h1β]; nlinarith
    calc
      ‖Jstar‖ ≤ _ := hIneq1
      _ ≤ (β / (1 - β)) * Ls + Ls := add_le_add (mul_le_mul hfrac hB1 (norm_nonneg _)
          (div_nonneg hAs.betaConst_nonneg (le_of_lt h1β))) hB1
      _ = (1 / (1 - β)) * Ls := by have hne := ne_of_gt h1β; field_simp [hne]; ring
  · have hβM_lt_one : β ^ M < 1 :=
      pow_lt_one₀ hAs.betaConst_nonneg hAs.betaConst_lt_one (ne_of_gt hMpos)
    have hA_lt_one : ‖A‖ < 1 := lt_of_le_of_lt hBounds.1 hβM_lt_one
    have hMatIneq := le_matrix_ineq A B Btilde Jstar hA_lt_one hJrel
    rw [norm_sub_rev Btilde Jstar]
    have hFirstTerm : (‖A‖ / (1 - ‖A‖)) * ‖B‖ ≤ (β ^ M / (1 - β)) * Ls := by
      have hfrac : ‖A‖ / (1 - ‖A‖) ≤ β ^ M / (1 - β ^ M) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hA_lt_one) (sub_pos.mpr hβM_lt_one)]
        nlinarith [hBounds.1]
      calc
        (‖A‖ / (1 - ‖A‖)) * ‖B‖
          ≤ (β ^ M / (1 - β ^ M)) * (((1 - β ^ M) / (1 - β)) * Ls) :=
            mul_le_mul hfrac hBounds.2 (norm_nonneg B)
              (div_nonneg (pow_nonneg hAs.betaConst_nonneg M) (le_of_lt (sub_pos.mpr hβM_lt_one)))
        _ = (β ^ M / (1 - β)) * Ls := by
            have hneM := ne_of_gt (sub_pos.mpr hβM_lt_one); have hne1 := ne_of_gt h1β
            field_simp [hneM, hne1]
    have hΩt : ∀ t < M, (psiIter R w t (psiIter R w (k - M) vInit s) s, s) ∈
        operatingDomain sMax vMin := fun t ht ↦ by
      rw [← psiIter_add, show t + (k - M) = k - (M - t) by omega]
      exact hΩIter (M - t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hv0Star : ∀ t < M, ∀ i : Fin N_p, psiIter R w t (vStar s) s i ≠ 0 := fun t _ i ↦ by
      rw [psiIter_of_fixedPoint R w (vStar s) s hfps t]; exact hAs.v_ne_zero hΩStar i
    have hv0Iter : ∀ t < M, ∀ i : Fin N_p,
        psiIter R w t (psiIter R w (k - M) vInit s) s i ≠ 0 :=
      fun t ht i ↦ hAs.v_ne_zero (hΩt t ht) i
    let AstarFn (t : ℕ) := jacVGExplicit R (psiIter R w t (vStar s) s) s
    let AtFn (t : ℕ) := jacVGExplicit R (psiIter R w t (psiIter R w (k - M) vInit s) s) s
    let BstarFn (m : ℕ) := jacSGExplicit R (psiIter R w m (vStar s) s)
    let BtFn (m : ℕ) := jacSGExplicit R (psiIter R w m (psiIter R w (k - M) vInit s) s)
    have hBeq : B =
        ∑ m ∈ Finset.range M, (opDescProd AstarFn (m + 1) (M - 1 - m)).comp (BstarFn m) := by
      change jacSPsi R w M (vStar s) s = _
      rw [jacSPsi_def]; exact (hasFDerivAt_psiIter_s R w M (vStar s) s hv0Star).fderiv
    have hBtildeEq : Btilde = ∑ m ∈ Finset.range M,
        (opDescProd AtFn (m + 1) (M - 1 - m)).comp (BtFn m) := by
      change mStepApproxJac R w M k vInit s = _; rw [mStepApproxJac_def, jacSPsi_def]
      exact (hasFDerivAt_psiIter_s R w M (psiIter R w (k - M) vInit s) s hv0Iter).fderiv
    have hSplitT1T2 : B - Btilde =
        (∑ m ∈ Finset.range M, (opDescProd AtFn (m + 1) (M - 1 - m)).comp (BstarFn m - BtFn m)) +
        (∑ m ∈ Finset.range M, (opDescProd AstarFn (m + 1) (M - 1 - m) -
          opDescProd AtFn (m + 1) (M - 1 - m)).comp (BstarFn m)) := by
      rw [hBeq, hBtildeEq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; ext ds : 1; ext i; simp
    have hContStar := lem_continuity hAs w hΩStar hΩStar hΩStar
    have hAstarNorm : ∀ t < M, ‖AstarFn t‖ ≤ β := fun t _ ↦ by
      dsimp [AstarFn]; rw [psiIter_of_fixedPoint R w (vStar s) s hfps t,
        ← jacVG_eq_explicit R w (vStar s) s (hAs.v_ne_zero hΩStar)]; exact hContStar.1
    have hBstarNorm : ∀ m < M, ‖BstarFn m‖ ≤ Ls := fun m _ ↦ by
      dsimp [BstarFn]; rw [psiIter_of_fixedPoint R w (vStar s) s hfps m,
        ← jacSG_eq_explicit R w (vStar s) s]; exact hContStar.2.1
    have hAtNorm : ∀ t < M, ‖AtFn t‖ ≤ β := fun t ht ↦ by
      dsimp [AtFn]; rw [← jacVG_eq_explicit R w _ s (hv0Iter t ht)]
      exact (lem_continuity hAs w (hΩt t ht) (hΩt t ht) (hΩt t ht)).1
    let d (t : ℕ) : ℝ := ‖iterDiscrepancy R w vInit (vStar s) s (k - M + t)‖
    have hDiffEq : ∀ t < M, ‖(vStar s) - psiIter R w t (psiIter R w (k - M) vInit s) s‖ = d t :=
      fun t _ ↦ by
        dsimp [d]; rw [iterDiscrepancy_def, ← psiIter_add, show t + (k - M) = k - M + t by omega,
          norm_sub_rev]
    have hAdiff : ∀ t < M, ‖AstarFn t - AtFn t‖ ≤ Lv * d t := fun t ht ↦ by
      dsimp [AstarFn, AtFn]; rw [psiIter_of_fixedPoint R w (vStar s) s hfps t,
        ← jacVG_eq_explicit R w (vStar s) s (hAs.v_ne_zero hΩStar),
        ← jacVG_eq_explicit R w _ s (hv0Iter t ht), ← hDiffEq t ht]
      exact (lem_continuity hAs w hΩStar hΩStar (hΩt t ht)).2.2
    have hBdiff : ∀ m < M, ‖BstarFn m - BtFn m‖ ≤ (Ls / vMin) * d m := fun m hm ↦ by
      dsimp [BstarFn, BtFn]; rw [psiIter_of_fixedPoint R w (vStar s) s hfps m,
        ← jacSG_eq_explicit R w (vStar s) s, ← jacSG_eq_explicit R w _ s, ← hDiffEq m hm]
      exact jacSG_lipschitz_v hAs w hΩStar (hΩt m hm)
    have hT1 :
        ‖∑ m ∈ Finset.range M, (opDescProd AtFn (m + 1) (M - 1 - m)).comp (BstarFn m - BtFn m)‖ ≤
        ∑ j ∈ Finset.Icc 1 M, (Ls / vMin) * β ^ (j - 1) * d (M - j) := by
      have hreidx : ∑ m ∈ Finset.range M, (Ls / vMin) * β ^ (M - 1 - m) * d m =
          ∑ j ∈ Finset.Icc 1 M, (Ls / vMin) * β ^ (j - 1) * d (M - j) := by
        rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range,
          show M + 1 - 1 = M by omega, ← Finset.sum_range_reflect
            (fun k ↦ (Ls / vMin) * β ^ (1 + k - 1) * d (M - (1 + k))) M]
        refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
        rw [show 1 + (M - 1 - m) - 1 = M - 1 - m by omega,
          show M - (1 + (M - 1 - m)) = m by omega]
      rw [← hreidx]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      have hprod := norm_opDescProd_le AtFn (m + 1) (M - 1 - m) hAs.betaConst_nonneg fun t ht ↦
        hAtNorm (m + 1 + t) (by omega)
      calc
        ‖(opDescProd AtFn (m + 1) (M - 1 - m)).comp (BstarFn m - BtFn m)‖
          ≤ ‖opDescProd AtFn (m + 1) (M - 1 - m)‖ * ‖BstarFn m - BtFn m‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ β ^ (M - 1 - m) * ((Ls / vMin) * d m) :=
            mul_le_mul hprod (hBdiff m hm) (norm_nonneg _) (pow_nonneg hAs.betaConst_nonneg _)
        _ = (Ls / vMin) * β ^ (M - 1 - m) * d m := by ring
    have hT2 :
        ‖∑ m ∈ Finset.range M, (opDescProd AstarFn (m + 1) (M - 1 - m) -
          opDescProd AtFn (m + 1) (M - 1 - m)).comp (BstarFn m)‖ ≤
        ((Lv * Ls) / (1 - β)) * ∑ j ∈ Finset.Icc 1 M,
          (if j < M then (1 : ℝ) else 0) * β ^ (j - 1) * d (M - j) := by
      refine le_trans (norm_sum_le _ _) (le_trans ?_
        (double_sum_geometric_bound M hAs.betaConst_nonneg hAs.betaConst_lt_one
          (mul_nonneg hAs.lipVConst_nonneg hAs.lipSConst_nonneg) d fun _ _ ↦ norm_nonneg _))
      refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_range] at hm
      have hProdDiff := norm_opDescProd_sub_le AstarFn AtFn (m + 1) (M - 1 - m)
        hAs.betaConst_nonneg (fun t ht ↦ hAstarNorm (m + 1 + t) (by omega))
        (fun t ht ↦ hAtNorm (m + 1 + t) (by omega))
      calc
        ‖(opDescProd AstarFn (m + 1) (M - 1 - m) -
            opDescProd AtFn (m + 1) (M - 1 - m)).comp (BstarFn m)‖
          ≤ ‖opDescProd AstarFn (m + 1) (M - 1 - m) -
              opDescProd AtFn (m + 1) (M - 1 - m)‖ * ‖BstarFn m‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (∑ s ∈ Finset.range (M - 1 - m),
              β ^ (M - 1 - m - 1) * ‖AstarFn (m + 1 + s) - AtFn (m + 1 + s)‖) * Ls :=
            mul_le_mul hProdDiff (hBstarNorm m hm) (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (pow_nonneg hAs.betaConst_nonneg _) (norm_nonneg _))
        _ ≤ ∑ s ∈ Finset.range (M - 1 - m), (Lv * Ls) * (β ^ (M - 2 - m) * d (m + 1 + s)) := by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.mem_range] at hs; rw [show M - 1 - m - 1 = M - 2 - m by omega]
            calc
              β ^ (M - 2 - m) * ‖AstarFn (m + 1 + s) - AtFn (m + 1 + s)‖ * Ls
                ≤ β ^ (M - 2 - m) * (Lv * d (m + 1 + s)) * Ls :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (hAdiff (m + 1 + s) (by omega)) (pow_nonneg hAs.betaConst_nonneg _))
                    hAs.lipSConst_nonneg
              _ = (Lv * Ls) * (β ^ (M - 2 - m) * d (m + 1 + s)) := by ring
    have hBsub : ‖B - Btilde‖ ≤
        ∑ j ∈ Finset.Icc 1 M, approxErrorCoeffRepaired R sMax vMin M j * β ^ (j - 1) *
          ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
      have hCombine :
          (∑ j ∈ Finset.Icc 1 M, (Ls / vMin) * β ^ (j - 1) * d (M - j)) +
            ((Lv * Ls) / (1 - β)) * ∑ j ∈ Finset.Icc 1 M,
              (if j < M then (1 : ℝ) else 0) * β ^ (j - 1) * d (M - j) =
          ∑ j ∈ Finset.Icc 1 M, approxErrorCoeffRepaired R sMax vMin M j * β ^ (j - 1) *
            ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
        have hdj : d (M - j) = ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
          dsimp [d]; rw [show k - M + (M - j) = k - j by omega]
        rw [hdj, approxErrorCoeffRepaired_def]; split_ifs <;> ring
      rw [hSplitT1T2]
      exact le_trans (norm_add_le _ _) (le_trans (add_le_add hT1 hT2) (le_of_eq hCombine))
    linarith

/-- **Proposition 1** (Printed bound when $v^{\mathrm{min}} \ge 1$ on a local branch). -/
theorem prop_approx_error_of_one_le_vMin {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin) (hvMin1 : 1 ≤ vMin)
    (w : Fin N_p → ℂ) {M k : ℕ} (hMk : M ≤ k)
    {vInit : Fin N_p → ℂ} {vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ)} {s : Fin N_p → ℂ}
    (hfp : ∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s')
    (hDiff : DifferentiableAt ℝ vStar s) (hΩStar : (vStar s, s) ∈ operatingDomain sMax vMin)
    (hΩIter : ∀ j ∈ Finset.Icc 1 M,
      (psiIter R w (k - j) vInit s, s) ∈ operatingDomain sMax vMin) :
    ‖mStepApproxJac R w M k vInit s - fderiv ℝ vStar s‖ ≤
      ((betaConst R sMax vMin) ^ M / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
        ∑ j ∈ Finset.Icc 1 M, approxErrorCoeffPaper R sMax vMin M j *
          (betaConst R sMax vMin) ^ (j - 1) *
          ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
  refine le_trans (prop_approx_error_repaired hAs w hMk hfp hDiff hΩStar hΩIter)
    (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (approxErrorCoeffRepaired_le_paper_of_one_le R sMax hvMin1 M j)
    (pow_nonneg hAs.betaConst_nonneg _)) (norm_nonneg _)

/-- **Proposition 1** (IFT corollary for all $v^{\mathrm{min}} > 0$): constructs the local
differentiable branch $\mathbf{v}_\star$ directly from a fixed point $\mathbf{v}_{\star,0}$. -/
theorem prop_approx_error_repaired_ift {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {M k : ℕ} (hMk : M ≤ k) {vInit vStar₀ s : Fin N_p → ℂ}
    (hfp₀ : powerFlowMap R w vStar₀ s = vStar₀)
    (hΩStar : (vStar₀, s) ∈ operatingDomain sMax vMin)
    (hΩIter : ∀ j ∈ Finset.Icc 1 M,
      (psiIter R w (k - j) vInit s, s) ∈ operatingDomain sMax vMin) :
    ∃ vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ), vStar s = vStar₀ ∧
      (∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s') ∧ DifferentiableAt ℝ vStar s ∧
      ‖mStepApproxJac R w M k vInit s - fderiv ℝ vStar s‖ ≤
        ((betaConst R sMax vMin) ^ M / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
          ∑ j ∈ Finset.Icc 1 M, approxErrorCoeffRepaired R sMax vMin M j *
            (betaConst R sMax vMin) ^ (j - 1) *
            ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
  obtain ⟨vStar, hvStar_s, hfp, hDiff, _⟩ :=
    exists_local_fixedPoint_branch hAs w vStar₀ s hΩStar hfp₀
  have hΩ' : (vStar s, s) ∈ operatingDomain sMax vMin := by rwa [hvStar_s]
  exact ⟨vStar, hvStar_s, hfp, hDiff, prop_approx_error_repaired hAs w hMk hfp hDiff hΩ' hΩIter⟩

/-- **Proposition 1** (IFT corollary for $v^{\mathrm{min}} \ge 1$): constructs the local
differentiable branch $\mathbf{v}_\star$ directly from a fixed point $\mathbf{v}_{\star,0}$. -/
theorem prop_approx_error_of_one_le_vMin_ift {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin) (hvMin1 : 1 ≤ vMin)
    (w : Fin N_p → ℂ) {M k : ℕ} (hMk : M ≤ k) {vInit vStar₀ s : Fin N_p → ℂ}
    (hfp₀ : powerFlowMap R w vStar₀ s = vStar₀)
    (hΩStar : (vStar₀, s) ∈ operatingDomain sMax vMin)
    (hΩIter : ∀ j ∈ Finset.Icc 1 M,
      (psiIter R w (k - j) vInit s, s) ∈ operatingDomain sMax vMin) :
    ∃ vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ), vStar s = vStar₀ ∧
      (∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s') ∧ DifferentiableAt ℝ vStar s ∧
      ‖mStepApproxJac R w M k vInit s - fderiv ℝ vStar s‖ ≤
        ((betaConst R sMax vMin) ^ M / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
          ∑ j ∈ Finset.Icc 1 M, approxErrorCoeffPaper R sMax vMin M j *
            (betaConst R sMax vMin) ^ (j - 1) *
            ‖iterDiscrepancy R w vInit (vStar s) s (k - j)‖ := by
  obtain ⟨vStar, hvStar_s, hfp, hDiff, _⟩ :=
    exists_local_fixedPoint_branch hAs w vStar₀ s hΩStar hfp₀
  have hΩ' : (vStar s, s) ∈ operatingDomain sMax vMin := by rwa [hvStar_s]
  exact ⟨vStar, hvStar_s, hfp, hDiff,
    prop_approx_error_of_one_le_vMin hAs hvMin1 w hMk hfp hDiff hΩ' hΩIter⟩

end Proposition1

/-! ### Counterexample for $0 < v^{\mathrm{min}} < 1$ and Intended-Domain Non-Vacuity -/

section CounterexampleAndNonVacuity

private lemma pi_norm_complex_fin_one (v : Fin 1 → ℂ) : ‖v‖ = ‖v 0‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg (v 0))).mpr fun i ↦ by rw [Fin.eq_zero i])
    (norm_le_pi_norm v 0)

private lemma norm_one_matrix (n : ℕ) [NeZero n] : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = 1 := by
  rw [← norm_matrixMulVecCLM, show matrixMulVecCLM (1 : Matrix (Fin n) (Fin n) ℂ) =
    ContinuousLinearMap.id ℝ (Fin n → ℂ) by ext v; simp, ContinuousLinearMap.norm_id]

/-- **Counterexample to the literal $L_M = L_{\mathbf{s}}$ formula in Proposition 1 when
$0 < v^{\mathrm{min}} < 1$**: $1$-node feeder with $\mathbf{R} = \mathbf{I}_1$,
$s^{\mathrm{max}} = 1/128$, $v^{\mathrm{min}} = 1/4$ ($\beta = 1/8$), $w_0 = 1/4$, $s = 0$,
$v_0 = 1/2$, and $M = k = 1$, where the printed bound is $11/7 < 2$ while the true error is $2$. -/
theorem prop_approx_error_counterexample :
    ∃ (R : Matrix (Fin 1) (Fin 1) ℂ) (sMax vMin : ℝ) (w vInit s : Fin 1 → ℂ)
      (vStar : (Fin 1 → ℂ) → (Fin 1 → ℂ)),
      IsUnit R ∧ 0 < sMax ∧ 0 < betaConst R sMax vMin ∧
      OperatingDomainAssumption R sMax vMin ∧ vInit ≠ vStar s ∧
      (∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s') ∧
      DifferentiableAt ℝ vStar s ∧
      (vStar s, s) ∈ operatingDomain sMax vMin ∧
      (psiIter R w (1 - 1) vInit s, s) ∈ operatingDomain sMax vMin ∧
      ((betaConst R sMax vMin) ^ 1 / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
        ∑ j ∈ Finset.Icc 1 1, approxErrorCoeffPaper R sMax vMin 1 j *
          (betaConst R sMax vMin) ^ (j - 1) *
          ‖iterDiscrepancy R w vInit (vStar s) s (1 - j)‖ <
        ‖mStepApproxJac R w 1 1 vInit s - fderiv ℝ vStar s‖ := by
  let R : Matrix (Fin 1) (Fin 1) ℂ := 1
  let sMax : ℝ := 1 / 128; let vMin : ℝ := 1 / 4
  let w : Fin 1 → ℂ := fun _ ↦ (1 / 4 : ℂ); let vInit : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let s : Fin 1 → ℂ := 0
  have hR : ‖R‖ = 1 := norm_one_matrix 1
  have hβ : betaConst R sMax vMin = 1 / 8 := by rw [betaConst_def, hR]; norm_num [sMax, vMin]
  have hAs : OperatingDomainAssumption R sMax vMin :=
    ⟨by norm_num [vMin], by norm_num [sMax], by rw [hR]; norm_num [sMax, vMin]⟩
  have hfp₀ : powerFlowMap R w w s = w := by
    ext i; simp [powerFlowMap_apply, s, Matrix.mulVec, dotProduct]
  have hΩw : (w, s) ∈ operatingDomain sMax vMin :=
    (mem_operatingDomain_iff ..).mpr ⟨by simp [s, sMax], fun _ ↦ by simp [w, vMin]⟩
  have hΩv : (psiIter R w (1 - 1) vInit s, s) ∈ operatingDomain sMax vMin :=
    (mem_operatingDomain_iff ..).mpr ⟨by simp [s, sMax], fun _ ↦ by simp [vInit, vMin]; norm_num⟩
  obtain ⟨vStar, hvStar_s, hfp, hDiff, _⟩ := exists_local_fixedPoint_branch hAs w w s hΩw hfp₀
  have hΩStar : (vStar s, s) ∈ operatingDomain sMax vMin := by rwa [hvStar_s]
  have hne : vInit ≠ vStar s := by
    rw [hvStar_s]; intro h; have h0 := congrFun h 0; dsimp [vInit, w] at h0; norm_num at h0
  have hJstar : fderiv ℝ vStar s = jacSGExplicit R w := by
    have hrel := fixedPoint_fderiv_relation hAs w 1 hfp hΩStar hDiff; rw [hvStar_s] at hrel
    have hv0w : ∀ t < 1, ∀ i : Fin 1, psiIter R w t w s i ≠ 0 := fun t ht i ↦ by
      rw [Nat.lt_one_iff.mp ht, psiIter_zero]; simp [w]
    have hA0 : jacVPsi R w 1 w s = 0 := by
      rw [jacVPsi_def, (hasFDerivAt_psiIter_v R w 1 w s hv0w).fderiv]
      ext dv i; simp [s, jacVGExplicit_apply, Matrix.mulVec, dotProduct]
    have hB0 : jacSPsi R w 1 w s = jacSGExplicit R w := by
      rw [jacSPsi_def, (hasFDerivAt_psiIter_s R w 1 w s hv0w).fderiv]; simp
    rwa [hA0, hB0, ContinuousLinearMap.zero_comp, sub_zero] at hrel
  have hRHS : ((betaConst R sMax vMin) ^ 1 / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
      ∑ j ∈ Finset.Icc 1 1, approxErrorCoeffPaper R sMax vMin 1 j *
        (betaConst R sMax vMin) ^ (j - 1) *
        ‖iterDiscrepancy R w vInit (vStar s) s (1 - j)‖ = 11 / 7 := by
    have hLs : lipSConst R vMin = 4 := by rw [lipSConst_def, hR]; norm_num [vMin]
    have hCoeff : approxErrorCoeffPaper R sMax vMin 1 1 = 4 := by
      rw [approxErrorCoeffPaper_def]; simp [hLs]
    have hDisc : ‖iterDiscrepancy R w vInit (vStar s) s 0‖ = 1 / 4 := by
      rw [hvStar_s, iterDiscrepancy_def, psiIter_zero, pi_norm_complex_fin_one]
      simp [vInit, w]; norm_num
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, hβ, hCoeff, hDisc, hLs]
    norm_num
  have hLHS : (2 : ℝ) ≤ ‖mStepApproxJac R w 1 1 vInit s - fderiv ℝ vStar s‖ := by
    let e1 : Fin 1 → ℂ := fun _ ↦ 1
    have he1 : ‖e1‖ = 1 := by rw [pi_norm_complex_fin_one]; simp [e1]
    have hM1 : mStepApproxJac R w 1 1 vInit s = jacSGExplicit R vInit := by
      rw [mStepApproxJac_def, jacSPsi_def, Nat.sub_self, psiIter_zero]
      have hv0 : ∀ t < 1, ∀ i : Fin 1, psiIter R w t vInit s i ≠ 0 := fun t ht i ↦ by
        rw [Nat.lt_one_iff.mp ht, psiIter_zero]; simp [vInit]
      rw [(hasFDerivAt_psiIter_s R w 1 vInit s hv0).fderiv]; simp
    have hEval : ‖(mStepApproxJac R w 1 1 vInit s - fderiv ℝ vStar s) e1‖ = 2 := by
      rw [hM1, hJstar, pi_norm_complex_fin_one]
      simp only [sub_apply, Pi.sub_apply, jacSGExplicit_apply, R, Matrix.one_mulVec, vInit, w, e1]
      have hval : ((star (1 / 2 : ℂ))⁻¹ * star (1 : ℂ) -
          (star (1 / 4 : ℂ))⁻¹ * star (1 : ℂ)) = (-2 : ℂ) := by simp; norm_num
      rw [hval, norm_neg]; norm_num
    have hOp := ContinuousLinearMap.le_opNorm
      (mStepApproxJac R w 1 1 vInit s - fderiv ℝ vStar s) e1
    rwa [hEval, he1, mul_one] at hOp
  refine ⟨R, sMax, vMin, w, vInit, s, vStar, isUnit_one, by norm_num [sMax],
    by rw [hβ]; norm_num, hAs, hne, hfp, hDiff, hΩStar, hΩv, ?_⟩
  linarith

/-- Non-vacuity witness for Proposition 1 on a $2$-node feeder with invertible
$\mathbf{R} = \tfrac{1}{2}\mathbf{I}_2$, $\mathbf{s} \neq 0$, $\beta = 1/2$, $v^{\mathrm{min}} = 1$,
and $\mathbf{v}_0 \neq \mathbf{v}_\star(\mathbf{s})$. -/
theorem prop_approx_error_nonvacuous :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℂ) (sMax vMin : ℝ) (w vInit s : Fin 2 → ℂ)
      (vStar : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
      IsUnit R ∧ 0 < sMax ∧ 1 ≤ vMin ∧ 0 < betaConst R sMax vMin ∧ s ≠ 0 ∧
      OperatingDomainAssumption R sMax vMin ∧ vInit ≠ vStar s ∧
      (∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s') ∧
      DifferentiableAt ℝ vStar s ∧
      (vStar s, s) ∈ operatingDomain sMax vMin ∧
      (∀ j ∈ Finset.Icc 1 2,
        (psiIter R w (2 - j) vInit s, s) ∈ operatingDomain sMax vMin) ∧
      ‖mStepApproxJac R w 2 2 vInit s - fderiv ℝ vStar s‖ ≤
        ((betaConst R sMax vMin) ^ 2 / (1 - betaConst R sMax vMin)) * lipSConst R vMin +
          ∑ j ∈ Finset.Icc 1 2, approxErrorCoeffPaper R sMax vMin 2 j *
            (betaConst R sMax vMin) ^ (j - 1) *
            ‖iterDiscrepancy R w vInit (vStar s) s (2 - j)‖ := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let sMax : ℝ := 1; let vMin : ℝ := 1
  let s : Fin 2 → ℂ := fun _ ↦ 1; let v₀ : Fin 2 → ℂ := fun _ ↦ 2
  let w : Fin 2 → ℂ := fun _ ↦ (7 / 4 : ℂ)
  let vInit : Fin 2 → ℂ := fun i ↦ if i = 0 then (3 : ℂ) else (2 : ℂ)
  have hR_unit : IsUnit R :=
    ⟨⟨R, (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by simp [R, smul_smul],
      by simp [R, smul_smul]⟩, rfl⟩
  have hR_norm : ‖R‖ = 1 / 2 := by
    change ‖(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 / 2
    rw [norm_smul, norm_one_matrix 2]; norm_num
  have hβ : betaConst R sMax vMin = 1 / 2 := by rw [betaConst_def, hR_norm]; norm_num [sMax, vMin]
  have hAs : OperatingDomainAssumption R sMax vMin :=
    ⟨zero_lt_one, zero_le_one, by rw [hR_norm]; norm_num [sMax, vMin]⟩
  have hs_ne : s ≠ 0 := fun h ↦ by have h0 := congrFun h 0; dsimp [s] at h0; norm_num at h0
  have hs_norm : ‖s‖ ≤ sMax := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; simp [s]
  have hRmul : ∀ (v : Fin 2 → ℂ) (i : Fin 2), R.mulVec v i = (1 / 2 : ℂ) * v i := fun v i ↦ by
    simp [R, Matrix.smul_mulVec]
  have hfp₀ : powerFlowMap R w v₀ s = v₀ := by
    ext i; rw [powerFlowMap_apply, hRmul]; simp [w, v₀, s]; norm_num
  have hΩStar₀ : (v₀, s) ∈ operatingDomain sMax vMin :=
    (mem_operatingDomain_iff ..).mpr ⟨hs_norm, fun _ ↦ by dsimp [v₀, vMin]; norm_num⟩
  have hΩIter : ∀ j ∈ Finset.Icc 1 2,
      (psiIter R w (2 - j) vInit s, s) ∈ operatingDomain sMax vMin := by
    intro j hj; rw [Finset.mem_Icc] at hj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · refine (mem_operatingDomain_iff ..).mpr ⟨hs_norm, fun i ↦ ?_⟩
      rw [show 2 - 1 = 1 by omega, psiIter_succ, psiIter_zero, powerFlowMap_apply, hRmul]
      fin_cases i
      · have hv : w 0 + (1 / 2 : ℂ) * ((star (vInit 0))⁻¹ * star (s 0)) = (23 / 12 : ℂ) := by
          simp [w, vInit, s]; norm_num
        rw [Fin.zero_eta, hv]; dsimp [vMin]; norm_num
      · have hv : w 1 + (1 / 2 : ℂ) * ((star (vInit 1))⁻¹ * star (s 1)) = (2 : ℂ) := by
          simp [w, vInit, s]; norm_num
        rw [Fin.mk_one, hv]; dsimp [vMin]; norm_num
    · refine (mem_operatingDomain_iff ..).mpr ⟨hs_norm, fun i ↦ ?_⟩
      rw [Nat.sub_self, psiIter_zero]; fin_cases i <;> (dsimp [vInit, vMin]; norm_num)
  obtain ⟨vStar, hvStar_s, hfp, hDiff, hBound⟩ :=
    prop_approx_error_of_one_le_vMin_ift hAs le_rfl w (le_refl 2) hfp₀ hΩStar₀ hΩIter
  have hne : vInit ≠ vStar s := by
    rw [hvStar_s]; intro h; have h0 := congrFun h 0; dsimp [vInit, v₀] at h0; norm_num at h0
  have hΩStar : (vStar s, s) ∈ operatingDomain sMax vMin := by rwa [hvStar_s]
  exact ⟨R, sMax, vMin, w, vInit, s, vStar, hR_unit, zero_lt_one, le_rfl,
    by rw [hβ]; norm_num, hs_ne, hAs, hne, hfp, hDiff, hΩStar, hΩIter, hBound⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2608_25095
