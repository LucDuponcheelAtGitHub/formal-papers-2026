module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Papers.arxiv_2603_16710.Homogeneous

import Mathlib.Analysis.Convex.Extrema

/-!
# Homogeneous Grid Transit Network Geometric Programming and Global Optimality

Standard-form geometric programming formulation and log-coordinate global optimality (Section 3),
together with the uniform-demand benchmark joint-satisfiability witness (Section 4.1, Appendix A),
for homogeneous grid-based transit network design from Haoyang Mao, Weihua Gu, Wenbo Fan,
Zhicheng Jin, and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of Continuous
Approximation Models via Geometric Programming* (`arXiv:2603.16710v1`).

## Main declarations

- **Positive-term posynomial and local-to-global GP optimality helpers**:
  - `TransitNetwork.nonnegPosynomial`, `TransitNetwork.nonnegPosynomial_eval`,
    `TransitNetwork.nonempty_of_nonnegPosynomial_eval_pos`,
    `TransitNetwork.singleTermPosynomial`, `TransitNetwork.singleTermPosynomial_eval`,
    `TransitNetwork.geometricProgram_isPrimalOpt_of_isLocalMinOn`.
- **Standard-form GP formulation and global optimality (Section 3)**:
  - `TransitNetwork.homnetTermCoeff`, `TransitNetwork.homnetTermExp`,
    `TransitNetwork.homnetCapCoeff`, `TransitNetwork.homnetCapExp`,
    `TransitNetwork.homnetGP`, `TransitNetwork.homnetGP_obj_eval`,
    `TransitNetwork.homnetGP_isFeasible_iff`, `TransitNetwork.homnetGP_isFeasible_iff_ofVec`,
    `TransitNetwork.homnetGP_convex_logFeasibleSet`,
    `TransitNetwork.homnet_isOptimal_of_isLocalOptimal`,
    `TransitNetwork.homPolicy_isOptimal_of_isLocalOptimal`.
- **Benchmark joint-satisfiability witness (Section 4.1, Appendix A)**:
  - `TransitNetwork.uniformDemandField`, `TransitNetwork.benchmarkHomPolicy`,
    `TransitNetwork.homnet_benchmark_joint_satisfiability`.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 3:
    `homnetGP`, `homnetGP_obj_eval`, `homnetGP_isFeasible_iff`, `homnetGP_convex_logFeasibleSet`,
    `homnet_isOptimal_of_isLocalOptimal`, `homPolicy_isOptimal_of_isLocalOptimal`.
  - Section 4.1 & Appendix A:
    `uniformDemandField`, `benchmarkHomPolicy`, `homnet_benchmark_joint_satisfiability`.

## Formalization Notes

None (see `Papers/arxiv_2603_16710/Homogeneous.lean` for Section 2.4 Eq. (11)).
-/

public section

open scoped Topology

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

open Optimization

/-! ### 1. Positive-Coefficient Posynomials and Local-to-Global GP Optimality -/

section GPBridge

/-- Posynomial formed by filtering a finite family of candidate monomials with nonnegative
coefficients to the strictly positive active terms `{k : κ // 0 < c k}`. -/
@[expose] noncomputable def nonnegPosynomial {ι κ : Type*} (c : κ → ℝ) (a : κ → ι → ℝ) :
    Posynomial ι {k : κ // 0 < c k} where
  terms k := ⟨c k.1, k.2, a k.1⟩

/-- Evaluation of `nonnegPosynomial c a` equals the full sum over `κ` whenever every coefficient
`c k` is nonnegative (zero-coefficient terms drop out identically). -/
theorem nonnegPosynomial_eval {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : κ → ℝ} (hc : ∀ k, 0 ≤ c k) (a : κ → ι → ℝ) (x : ι → ℝ) :
    (nonnegPosynomial c a).eval x = ∑ k : κ, c k * ∏ i : ι, (x i) ^ (a k i) := by
  classical
  rw [Posynomial.eval_def]
  simp only [nonnegPosynomial, Monomial.eval_def]
  have hsub : (∑ k : {k : κ // 0 < c k}, c k.1 * ∏ i : ι, (x i) ^ (a k.1 i)) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < c k), c k * ∏ i : ι, (x i) ^ (a k i) := by
    symm
    exact Finset.sum_subtype (Finset.univ.filter fun k ↦ 0 < c k)
      (fun k ↦ by simp) (fun k ↦ c k * ∏ i : ι, (x i) ^ (a k i))
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ 0 < c k)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ 0 < c k),
      c k * ∏ i : ι, (x i) ^ (a k i) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    rw [le_antisymm hk (hc k), zero_mul]
  rw [hzero, add_zero]

/-- Strict positivity of `(nonnegPosynomial c a).eval x` implies nonemptiness of the active
positive-coefficient index subtype `{k : κ // 0 < c k}`. -/
theorem nonempty_of_nonnegPosynomial_eval_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : κ → ℝ} {a : κ → ι → ℝ} {x : ι → ℝ}
    (hpos : 0 < (nonnegPosynomial c a).eval x) :
    Nonempty {k : κ // 0 < c k} := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Posynomial.eval_def, Finset.univ_eq_empty, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Single-term posynomial `c * ∏ i, x i ^ (a i)` with `0 < c`. -/
@[expose] noncomputable def singleTermPosynomial {ι : Type*} (c : ℝ) (hc : 0 < c) (a : ι → ℝ) :
    Posynomial ι Unit where
  terms _ := ⟨c, hc, a⟩

@[simp] theorem singleTermPosynomial_eval {ι : Type*} [Fintype ι]
    (c : ℝ) (hc : 0 < c) (a : ι → ℝ) (x : ι → ℝ) :
    (singleTermPosynomial c hc a).eval x = c * ∏ i : ι, (x i) ^ (a i) := by
  simp [Posynomial.eval_def, singleTermPosynomial, Monomial.eval_def]

/-- **Local-to-global optimality for standard-form geometric programs**: via the
coordinatewise exponential homeomorphism `coordExp`, any local minimum of a standard-form geometric
program with nonempty objective and inequality term types is globally optimal. -/
theorem geometricProgram_isPrimalOpt_of_isLocalMinOn
    {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [Nonempty κ₀] [∀ j, Fintype (κIneq j)] [∀ j, Nonempty (κIneq j)]
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) {x : ι → ℝ}
    (hx : G.IsFeasible x)
    (hloc : IsLocalMinOn G.obj.eval {z | G.IsFeasible z} x) :
    G.IsPrimalOpt x := by
  let y : ι → ℝ := coordLog x
  have hxy : coordExp y = x := coordExp_coordLog hx.1
  have hy_feas : G.IsLogFeasible y := (G.isFeasible_coordExp_iff y).mp (by rwa [hxy])
  have hy_mem : y ∈ G.logFeasibleSet := hy_feas
  have hsub : G.logFeasibleSet ⊆ coordExp ⁻¹' {z | G.IsFeasible z} := fun u hu ↦
    (G.isFeasible_coordExp_iff u).mpr hu
  have hcont : Continuous (coordExp (ι := ι)) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  have hloc' : IsLocalMinOn G.obj.eval {z | G.IsFeasible z} (coordExp y) := by rwa [hxy]
  have hloc_exp : IsLocalMinOn (G.obj.eval ∘ coordExp) G.logFeasibleSet y :=
    hloc'.comp_continuousOn hsub hcont.continuousOn hy_mem
  have hloc_log : IsLocalMinOn (fun u ↦ Real.log (G.obj.eval (coordExp u))) G.logFeasibleSet y :=
    Filter.Eventually.mono hloc_exp fun u hu ↦
      Real.log_le_log (G.obj.eval_pos (coordExp_mem_positiveOrthant y)) hu
  have hconv : ConvexOn ℝ G.logFeasibleSet (fun u ↦ Real.log (G.obj.eval (coordExp u))) :=
    G.obj.convexOn_univ_log_eval_coordExp.subset (Set.subset_univ _) G.convex_logFeasibleSet
  have hmin_log : IsMinOn (fun u ↦ Real.log (G.obj.eval (coordExp u))) G.logFeasibleSet y := by
    intro z hz
    have hnhds : {u | Real.log (G.obj.eval (coordExp y)) ≤ Real.log (G.obj.eval (coordExp u))} ∈
        nhdsWithin y G.logFeasibleSet := hloc_log
    rw [mem_nhdsWithin] at hnhds
    rcases hnhds with ⟨U, hU_open, hyU, hU_sub⟩
    rcases Metric.isOpen_iff.mp hU_open y hyU with ⟨δ, hδ, hball⟩
    set t : ℝ := min (1 / 2) (δ / (2 * (dist z y + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
    set w : ι → ℝ := (1 - t) • y + t • z
    have hw_mem : w ∈ G.logFeasibleSet :=
      G.convex_logFeasibleSet hy_mem hz h1t_pos.le ht_pos.le (by ring)
    have hw_sub : w - y = t • (z - y) := by
      simp only [w]
      module
    have hw_dist : dist w y < δ := by
      rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      have ht_le : t ≤ δ / (2 * (dist z y + 1)) := min_le_right _ _
      have hden : 0 < 2 * (dist z y + 1) := by positivity
      calc
        t * dist z y ≤ (δ / (2 * (dist z y + 1))) * dist z y :=
          mul_le_mul_of_nonneg_right ht_le dist_nonneg
        _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [dist_nonneg (x := z) (y := y)]
    have hfy_le_fw : Real.log (G.obj.eval (coordExp y)) ≤ Real.log (G.obj.eval (coordExp w)) :=
      hU_sub ⟨hball (Metric.mem_ball.mpr hw_dist), hw_mem⟩
    have hfw_le : Real.log (G.obj.eval (coordExp w)) ≤
        (1 - t) * Real.log (G.obj.eval (coordExp y)) +
        t * Real.log (G.obj.eval (coordExp z)) :=
      hconv.2 hy_mem hz h1t_pos.le ht_pos.le (by ring)
    have ht_mul : t * Real.log (G.obj.eval (coordExp y)) ≤
        t * Real.log (G.obj.eval (coordExp z)) := by
      linarith
    exact le_of_mul_le_mul_left ht_mul ht_pos
  have hx_opt : G.IsPrimalOpt (coordExp y) :=
    (G.isPrimalOpt_coordExp_iff y).mpr ⟨hy_feas, fun y' hy' ↦ hmin_log hy'⟩
  rwa [hxy] at hx_opt

end GPBridge

/-! ### 2. Homogeneous Standard-Form Geometric Program (Section 3) -/

section HomGP

/-- Coefficients of the 17 monomial terms in the homogeneous total system cost
`Z = Z_A / \mu + Z_P`. -/
@[expose] noncomputable def homnetTermCoeff (p : TransitParams) (lam : DemandField) : Fin 17 → ℝ :=
  ![2 * p.unitLineCost * p.sideLen ^ 2 / p.vot,
    2 * p.unitLineCost * p.sideLen ^ 2 / p.vot,
    4 * p.unitStopCost * p.sideLen ^ 2 / p.vot,
    2 * p.unitVehDistCost * p.sideLen ^ 2 / p.vot,
    2 * p.unitVehDistCost * p.sideLen ^ 2 / p.vot,
    2 * p.unitVehTimeCost * p.sideLen ^ 2 / (p.vot * p.cruiseSpeed),
    2 * p.unitVehTimeCost * p.sideLen ^ 2 / (p.vot * p.cruiseSpeed),
    2 * p.unitVehTimeCost * p.sideLen ^ 2 * p.stopDelay / p.vot,
    2 * p.unitVehTimeCost * p.sideLen ^ 2 * p.stopDelay / p.vot,
    p.walkFactor *
      (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) /
      (4 * p.walkSpeed),
    p.walkFactor *
      (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) /
      (4 * p.walkSpeed),
    (rectIntegral p.sideLen (fun xy ↦ lam.bo .east xy + lam.tr .east xy) +
      rectIntegral p.sideLen (fun xy ↦ lam.bo .west xy + lam.tr .west xy)) / 2,
    (rectIntegral p.sideLen (fun xy ↦ lam.bo .north xy + lam.tr .north xy) +
      rectIntegral p.sideLen (fun xy ↦ lam.bo .south xy + lam.tr .south xy)) / 2,
    (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed,
    p.stopDelay *
      (rectIntegral p.sideLen (lam.fl .east) + rectIntegral p.sideLen (lam.fl .west)),
    p.stopDelay *
      (rectIntegral p.sideLen (lam.fl .north) + rectIntegral p.sideLen (lam.fl .south)),
    p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i)]

/-- Exponent vectors in `Fin 4 → ℝ` for the 17 homogeneous cost terms over
`r = (\delta_{EW}, \delta_{NS}, h_{EW}, h_{NS})`. -/
@[expose] def homnetTermExp : Fin 17 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![1, 1, 0, 0],
    ![1, 0, -1, 0],
    ![0, 1, 0, -1],
    ![1, 0, -1, 0],
    ![0, 1, 0, -1],
    ![1, 1, -1, 0],
    ![1, 1, 0, -1],
    ![-1, 0, 0, 0],
    ![0, -1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 0],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 0]]

/-- Nonnegativity of all 17 homogeneous cost coefficients for positive parameters and nonnegative
demand on `[0, |R|]^2`. -/
theorem homnetTermCoeff_nonneg {p : TransitParams} {lam : DemandField}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (k : Fin 17) :
    0 ≤ homnetTermCoeff p lam k := by
  have hR : 0 ≤ p.sideLen := hp.sideLen_nonneg
  fin_cases k <;> simp only [homnetTermCoeff]
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitLineCost_nonneg) (sq_nonneg _))
      hp.vot_pos.le
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitLineCost_nonneg) (sq_nonneg _))
      hp.vot_pos.le
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitStopCost_nonneg) (sq_nonneg _))
      hp.vot_pos.le
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitVehDistCost_nonneg) (sq_nonneg _))
      hp.vot_pos.le
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitVehDistCost_nonneg) (sq_nonneg _))
      hp.vot_pos.le
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitVehTimeCost_nonneg) (sq_nonneg _))
      (mul_pos hp.vot_pos hp.cruiseSpeed_pos).le
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitVehTimeCost_nonneg) (sq_nonneg _))
      (mul_pos hp.vot_pos hp.cruiseSpeed_pos).le
  · exact div_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hp.unitVehTimeCost_nonneg) (sq_nonneg _))
      hp.stopDelay_nonneg) hp.vot_pos.le
  · exact div_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hp.unitVehTimeCost_nonneg) (sq_nonneg _))
      hp.stopDelay_nonneg) hp.vot_pos.le
  · refine div_nonneg (mul_nonneg hp.walkFactor_pos.le (Finset.sum_nonneg fun i _ ↦ ?_))
      (mul_nonneg (by norm_num) hp.walkSpeed_pos.le)
    exact rectIntegral_nonneg hR fun _ _ hx hy ↦
      add_nonneg (hlam.bo_nonneg i hx hy) (hlam.al_nonneg i hx hy)
  · refine div_nonneg (mul_nonneg hp.walkFactor_pos.le (Finset.sum_nonneg fun i _ ↦ ?_))
      (mul_nonneg (by norm_num) hp.walkSpeed_pos.le)
    exact rectIntegral_nonneg hR fun _ _ hx hy ↦
      add_nonneg (hlam.bo_nonneg i hx hy) (hlam.al_nonneg i hx hy)
  · refine div_nonneg (add_nonneg ?_ ?_) (by norm_num)
    · exact rectIntegral_nonneg hR fun _ _ hx hy ↦
        add_nonneg (hlam.bo_nonneg .east hx hy) (hlam.tr_nonneg .east hx hy)
    · exact rectIntegral_nonneg hR fun _ _ hx hy ↦
        add_nonneg (hlam.bo_nonneg .west hx hy) (hlam.tr_nonneg .west hx hy)
  · refine div_nonneg (add_nonneg ?_ ?_) (by norm_num)
    · exact rectIntegral_nonneg hR fun _ _ hx hy ↦
        add_nonneg (hlam.bo_nonneg .north hx hy) (hlam.tr_nonneg .north hx hy)
    · exact rectIntegral_nonneg hR fun _ _ hx hy ↦
        add_nonneg (hlam.bo_nonneg .south hx hy) (hlam.tr_nonneg .south hx hy)
  · exact div_nonneg (Finset.sum_nonneg fun i _ ↦
      rectIntegral_nonneg hR fun _ _ hx hy ↦ hlam.fl_nonneg i hx hy) hp.cruiseSpeed_pos.le
  · exact mul_nonneg hp.stopDelay_nonneg (add_nonneg
      (rectIntegral_nonneg hR fun _ _ hx hy ↦ hlam.fl_nonneg .east hx hy)
      (rectIntegral_nonneg hR fun _ _ hx hy ↦ hlam.fl_nonneg .west hx hy))
  · exact mul_nonneg hp.stopDelay_nonneg (add_nonneg
      (rectIntegral_nonneg hR fun _ _ hx hy ↦ hlam.fl_nonneg .north hx hy)
      (rectIntegral_nonneg hR fun _ _ hx hy ↦ hlam.fl_nonneg .south hx hy))
  · exact mul_nonneg hp.transferPenalty_nonneg (Finset.sum_nonneg fun i _ ↦
      rectIntegral_nonneg hR fun _ _ hx hy ↦ hlam.tr_nonneg i hx hy)

/-- Normalized capacity constraint coefficients `\lambda_{fl}^{EW} / C` (`0`) and
`\lambda_{fl}^{NS} / C` (`1`) for homogeneous networks. -/
@[expose] noncomputable def homnetCapCoeff (p : TransitParams) (lam : DemandField) : Fin 2 → ℝ
  | 0 => maxFluxHomEW p.sideLen lam / p.vehCapacity
  | 1 => maxFluxHomNS p.sideLen lam / p.vehCapacity

/-- Exponent vectors for the normalized homogeneous capacity constraints
`(\lambda_{fl}^{EW} / C) \delta_{EW}^{-1} h_{EW} \le 1` (`0`) and
`(\lambda_{fl}^{NS} / C) \delta_{NS}^{-1} h_{NS} \le 1` (`1`). -/
@[expose] def homnetCapExp : Fin 2 → Fin 4 → ℝ
  | 0 => ![-1, 0, 1, 0]
  | 1 => ![0, -1, 0, 1]

/-- Standard-form geometric program for homogeneous grid transit
network design over `(\delta_{EW}, \delta_{NS}, h_{EW}, h_{NS}) \in \mathbb{R}_{++}^4`. -/
@[expose] noncomputable def homnetGP (p : TransitParams) (lam : DemandField) :
    GeometricProgram (Fin 4) {k : Fin 17 // 0 < homnetTermCoeff p lam k}
      Empty {u : Fin 2 // 0 < homnetCapCoeff p lam u} (fun _ ↦ Unit) where
  obj := nonnegPosynomial (homnetTermCoeff p lam) homnetTermExp
  eqCon := Empty.elim
  ineqCon u := singleTermPosynomial (homnetCapCoeff p lam u.1) u.2 (homnetCapExp u.1)

/-- Definitional unfolding of `homnetGP`. -/
theorem homnetGP_def (p : TransitParams) (lam : DemandField) :
    homnetGP p lam =
      { obj := nonnegPosynomial (homnetTermCoeff p lam) homnetTermExp
        eqCon := Empty.elim
        ineqCon := fun u ↦
          singleTermPosynomial (homnetCapCoeff p lam u.1) u.2 (homnetCapExp u.1) } :=
  rfl

private noncomputable def homnetTermVal (p : TransitParams) (lam : DemandField) (pol : HomPolicy) :
    Fin 17 → ℝ :=
  ![(2 * p.unitLineCost * p.sideLen ^ 2 / p.vot) * pol.deltaEW,
    (2 * p.unitLineCost * p.sideLen ^ 2 / p.vot) * pol.deltaNS,
    (4 * p.unitStopCost * p.sideLen ^ 2 / p.vot) * (pol.deltaEW * pol.deltaNS),
    (2 * p.unitVehDistCost * p.sideLen ^ 2 / p.vot) * (pol.deltaEW * pol.hEW⁻¹),
    (2 * p.unitVehDistCost * p.sideLen ^ 2 / p.vot) * (pol.deltaNS * pol.hNS⁻¹),
    (2 * p.unitVehTimeCost * p.sideLen ^ 2 / (p.vot * p.cruiseSpeed)) *
      (pol.deltaEW * pol.hEW⁻¹),
    (2 * p.unitVehTimeCost * p.sideLen ^ 2 / (p.vot * p.cruiseSpeed)) *
      (pol.deltaNS * pol.hNS⁻¹),
    (2 * p.unitVehTimeCost * p.sideLen ^ 2 * p.stopDelay / p.vot) *
      (pol.deltaEW * pol.deltaNS * pol.hEW⁻¹),
    (2 * p.unitVehTimeCost * p.sideLen ^ 2 * p.stopDelay / p.vot) *
      (pol.deltaEW * pol.deltaNS * pol.hNS⁻¹),
    (p.walkFactor *
      (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) /
      (4 * p.walkSpeed)) * pol.deltaEW⁻¹,
    (p.walkFactor *
      (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) /
      (4 * p.walkSpeed)) * pol.deltaNS⁻¹,
    ((rectIntegral p.sideLen (fun xy ↦ lam.bo .east xy + lam.tr .east xy) +
      rectIntegral p.sideLen (fun xy ↦ lam.bo .west xy + lam.tr .west xy)) / 2) * pol.hEW,
    ((rectIntegral p.sideLen (fun xy ↦ lam.bo .north xy + lam.tr .north xy) +
      rectIntegral p.sideLen (fun xy ↦ lam.bo .south xy + lam.tr .south xy)) / 2) * pol.hNS,
    (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed,
    (p.stopDelay *
      (rectIntegral p.sideLen (lam.fl .east) + rectIntegral p.sideLen (lam.fl .west))) *
      pol.deltaNS,
    (p.stopDelay *
      (rectIntegral p.sideLen (lam.fl .north) + rectIntegral p.sideLen (lam.fl .south))) *
      pol.deltaEW,
    p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i)]

private theorem homnetTerm_eval_eq (p : TransitParams) (lam : DemandField) (pol : HomPolicy)
    (k : Fin 17) :
    homnetTermCoeff p lam k * ∏ i : Fin 4, (pol.toVec i) ^ (homnetTermExp k i) =
      homnetTermVal p lam pol k := by
  fin_cases k <;>
    simp [Fin.prod_univ_four, homnetTermCoeff, homnetTermExp, homnetTermVal, Real.rpow_neg_one]

private theorem homnetTermVal_agency_eq {p : TransitParams} {lam : DemandField} {pol : HomPolicy}
    (hp : p.IsPos) (hpol : pol.IsPos) :
    homnetTermVal p lam pol 0 + homnetTermVal p lam pol 1 + homnetTermVal p lam pol 2 +
      homnetTermVal p lam pol 3 + homnetTermVal p lam pol 4 + homnetTermVal p lam pol 5 +
      homnetTermVal p lam pol 6 + homnetTermVal p lam pol 7 + homnetTermVal p lam pol 8 =
    agencyCost p pol.toTransitPolicy / p.vot := by
  simp only [homnetTermVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [agencyCost_homPolicy, HomPolicy.qEW_def, HomPolicy.qNS_def]
  have hvot : p.vot ≠ 0 := hp.vot_pos.ne'
  have hspd : p.cruiseSpeed ≠ 0 := hp.cruiseSpeed_pos.ne'
  have hdEW : pol.deltaEW ≠ 0 := hpol.deltaEW_ne_zero
  have hdNS : pol.deltaNS ≠ 0 := hpol.deltaNS_ne_zero
  have hhEW : pol.hEW ≠ 0 := hpol.hEW_ne_zero
  have hhNS : pol.hNS ≠ 0 := hpol.hNS_ne_zero
  field_simp
  ring

private theorem homnetTermVal_passenger_eq {p : TransitParams} {lam : DemandField} {pol : HomPolicy}
    (hp : p.IsPos) (hpol : pol.IsPos) :
    homnetTermVal p lam pol 9 + homnetTermVal p lam pol 10 + homnetTermVal p lam pol 11 +
      homnetTermVal p lam pol 12 + homnetTermVal p lam pol 13 + homnetTermVal p lam pol 14 +
      homnetTermVal p lam pol 15 + homnetTermVal p lam pol 16 =
    passengerCost p lam pol.toTransitPolicy := by
  simp only [homnetTermVal, Matrix.cons_val]
  rw [passengerCost_homPolicy]
  have hspd : p.cruiseSpeed ≠ 0 := hp.cruiseSpeed_pos.ne'
  have hvw : p.walkSpeed ≠ 0 := hp.walkSpeed_pos.ne'
  have hdEW : pol.deltaEW ≠ 0 := hpol.deltaEW_ne_zero
  have hdNS : pol.deltaNS ≠ 0 := hpol.deltaNS_ne_zero
  field_simp

/-- Exact equality between `(homnetGP p lam).obj.eval pol.toVec` and `totalCost` on positive
homogeneous policies for positive parameters and nonnegative demand. -/
theorem homnetGP_obj_eval {p : TransitParams} {lam : DemandField} {pol : HomPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (hpol : pol.IsPos) :
    (homnetGP p lam).obj.eval pol.toVec = totalCost p lam pol.toTransitPolicy := by
  rw [homnetGP_def, nonnegPosynomial_eval (homnetTermCoeff_nonneg hp hlam)]
  simp_rw [homnetTerm_eval_eq]
  have hsum : ∑ k : Fin 17, homnetTermVal p lam pol k =
      (homnetTermVal p lam pol 0 + homnetTermVal p lam pol 1 + homnetTermVal p lam pol 2 +
        homnetTermVal p lam pol 3 + homnetTermVal p lam pol 4 + homnetTermVal p lam pol 5 +
        homnetTermVal p lam pol 6 + homnetTermVal p lam pol 7 + homnetTermVal p lam pol 8) +
      (homnetTermVal p lam pol 9 + homnetTermVal p lam pol 10 + homnetTermVal p lam pol 11 +
        homnetTermVal p lam pol 12 + homnetTermVal p lam pol 13 + homnetTermVal p lam pol 14 +
        homnetTermVal p lam pol 15 + homnetTermVal p lam pol 16) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    exact (by ring :
      homnetTermVal p lam pol 0 + (homnetTermVal p lam pol 1 + (homnetTermVal p lam pol 2 +
        (homnetTermVal p lam pol 3 + (homnetTermVal p lam pol 4 + (homnetTermVal p lam pol 5 +
        (homnetTermVal p lam pol 6 + (homnetTermVal p lam pol 7 + (homnetTermVal p lam pol 8 +
        (homnetTermVal p lam pol 9 + (homnetTermVal p lam pol 10 + (homnetTermVal p lam pol 11 +
        (homnetTermVal p lam pol 12 + (homnetTermVal p lam pol 13 + (homnetTermVal p lam pol 14 +
        (homnetTermVal p lam pol 15 + homnetTermVal p lam pol 16))))))))))))))) =
      (homnetTermVal p lam pol 0 + homnetTermVal p lam pol 1 + homnetTermVal p lam pol 2 +
        homnetTermVal p lam pol 3 + homnetTermVal p lam pol 4 + homnetTermVal p lam pol 5 +
        homnetTermVal p lam pol 6 + homnetTermVal p lam pol 7 + homnetTermVal p lam pol 8) +
      (homnetTermVal p lam pol 9 + homnetTermVal p lam pol 10 + homnetTermVal p lam pol 11 +
        homnetTermVal p lam pol 12 + homnetTermVal p lam pol 13 + homnetTermVal p lam pol 14 +
        homnetTermVal p lam pol 15 + homnetTermVal p lam pol 16))
  rw [hsum, homnetTermVal_agency_eq hp hpol, homnetTermVal_passenger_eq hp hpol, totalCost_eq_div]

private theorem homnetGP_ineq_zero_eval {p : TransitParams} {lam : DemandField} {pol : HomPolicy}
    (hpol : pol.IsPos) (h0 : 0 < homnetCapCoeff p lam 0) :
    ((homnetGP p lam).ineqCon ⟨0, h0⟩).eval pol.toVec =
      (maxFluxHomEW p.sideLen lam / pol.qEW) / p.vehCapacity := by
  simp [homnetGP_def, singleTermPosynomial_eval, homnetCapCoeff, homnetCapExp,
    Fin.prod_univ_four, HomPolicy.qEW_def, Real.rpow_neg_one]
  have hd : pol.deltaEW ≠ 0 := hpol.deltaEW_ne_zero
  have hh : pol.hEW ≠ 0 := hpol.hEW_ne_zero
  field_simp

private theorem homnetGP_ineq_one_eval {p : TransitParams} {lam : DemandField} {pol : HomPolicy}
    (hpol : pol.IsPos) (h1 : 0 < homnetCapCoeff p lam 1) :
    ((homnetGP p lam).ineqCon ⟨1, h1⟩).eval pol.toVec =
      (maxFluxHomNS p.sideLen lam / pol.qNS) / p.vehCapacity := by
  simp [homnetGP_def, singleTermPosynomial_eval, homnetCapCoeff, homnetCapExp,
    Fin.prod_univ_four, HomPolicy.qNS_def, Real.rpow_neg_one]
  have hd : pol.deltaNS ≠ 0 := hpol.deltaNS_ne_zero
  have hh : pol.hNS ≠ 0 := hpol.hNS_ne_zero
  field_simp

/-- Equivalence between GP feasibility of `pol.toVec` for `homnetGP p lam` and physical
positivity plus capacity satisfaction of `pol.toTransitPolicy`. -/
theorem homnetGP_isFeasible_iff {p : TransitParams} {lam : DemandField} {pol : HomPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hbdd : ∀ i : Direction, BddAbove (lam.fl i '' (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))) :
    (homnetGP p lam).IsFeasible pol.toVec ↔
      pol.IsPos ∧ pol.toTransitPolicy.SatisfiesCapacity p lam := by
  rw [GeometricProgram.isFeasible_iff, HomPolicy.toVec_mem_posOrthant_iff]
  refine ⟨fun ⟨hpol, _, hineq⟩ ↦ ⟨hpol, ?_⟩, fun ⟨hpol, hcap⟩ ↦ ⟨hpol, fun w ↦ Empty.elim w, ?_⟩⟩
  · rw [homPolicy_satisfiesCapacity_iff hp hpol hbdd]
    refine ⟨?_, ?_⟩
    · by_cases h0 : 0 < homnetCapCoeff p lam 0
      · have h := hineq ⟨0, h0⟩
        rwa [homnetGP_ineq_zero_eval hpol h0, div_le_one hp.vehCapacity_pos] at h
      · have hflux0 : maxFluxHomEW p.sideLen lam = 0 := by
          have hle : maxFluxHomEW p.sideLen lam ≤ 0 :=
            (div_nonpos_iff.mp (not_lt.mp h0)).resolve_left
              (fun h ↦ not_le.mpr hp.vehCapacity_pos h.2) |>.1
          exact le_antisymm hle (maxFluxHomEW_nonneg hp.sideLen_nonneg hlam (hbdd .east))
        rw [hflux0, zero_div]
        exact hp.vehCapacity_pos.le
    · by_cases h1 : 0 < homnetCapCoeff p lam 1
      · have h := hineq ⟨1, h1⟩
        rwa [homnetGP_ineq_one_eval hpol h1, div_le_one hp.vehCapacity_pos] at h
      · have hflux1 : maxFluxHomNS p.sideLen lam = 0 := by
          have hle : maxFluxHomNS p.sideLen lam ≤ 0 :=
            (div_nonpos_iff.mp (not_lt.mp h1)).resolve_left
              (fun h ↦ not_le.mpr hp.vehCapacity_pos h.2) |>.1
          exact le_antisymm hle (maxFluxHomNS_nonneg hp.sideLen_nonneg hlam (hbdd .north))
        rw [hflux1, zero_div]
        exact hp.vehCapacity_pos.le
  · rw [homPolicy_satisfiesCapacity_iff hp hpol hbdd] at hcap
    rintro ⟨u, hu⟩
    fin_cases u <;> simp only [Fin.reduceFinMk] at hu ⊢
    · rw [homnetGP_ineq_zero_eval hpol hu, div_le_one hp.vehCapacity_pos]
      exact hcap.1
    · rw [homnetGP_ineq_one_eval hpol hu, div_le_one hp.vehCapacity_pos]
      exact hcap.2

/-- Vector-form feasibility equivalence for `homnetGP p lam`. -/
theorem homnetGP_isFeasible_iff_ofVec {p : TransitParams} {lam : DemandField}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hbdd : ∀ i : Direction, BddAbove (lam.fl i '' (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)))
    (r : Fin 4 → ℝ) :
    (homnetGP p lam).IsFeasible r ↔
      (HomPolicy.ofVec r).IsPos ∧ (HomPolicy.ofVec r).toTransitPolicy.SatisfiesCapacity p lam := by
  have h := homnetGP_isFeasible_iff (pol := HomPolicy.ofVec r) hp hlam hbdd
  simpa only [HomPolicy.toVec_ofVec] using h

/-- Continuous-flux corollary of `homnetGP_isFeasible_iff`. -/
theorem homnetGP_isFeasible_iff_of_continuousOn {p : TransitParams} {lam : DemandField}
    {pol : HomPolicy} (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hcont : ∀ i : Direction,
      ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)) :
    (homnetGP p lam).IsFeasible pol.toVec ↔
      pol.IsPos ∧ pol.toTransitPolicy.SatisfiesCapacity p lam :=
  homnetGP_isFeasible_iff hp hlam fun i ↦ bddAbove_flux_image_of_continuousOn i (hcont i)

/-- Unconditional convexity of the log-transformed feasible set `(homnetGP p lam).logFeasibleSet`
in `ℝ^4`. -/
theorem homnetGP_convex_logFeasibleSet (p : TransitParams) (lam : DemandField) :
    Convex ℝ (homnetGP p lam).logFeasibleSet :=
  GeometricProgram.convex_logFeasibleSet (homnetGP p lam)

/-- Main theorem (Section 3): for positive parameters, nonnegative demand on `[0, |R|]^2`, and
bounded directional flux images, every local minimum of the homogeneous total system cost on the
primal feasible set in `Fin 4 → ℝ` is a global minimum. -/
theorem homnet_isOptimal_of_isLocalOptimal {p : TransitParams} {lam : DemandField}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hbdd : ∀ i : Direction, BddAbove (lam.fl i '' (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)))
    {r : Fin 4 → ℝ}
    (hr : r ∈ {r : Fin 4 → ℝ |
      (HomPolicy.ofVec r).IsPos ∧ (HomPolicy.ofVec r).toTransitPolicy.SatisfiesCapacity p lam})
    (hloc : IsLocalMinOn (fun x : Fin 4 → ℝ ↦ totalCost p lam (HomPolicy.ofVec x).toTransitPolicy)
      {x : Fin 4 → ℝ | (HomPolicy.ofVec x).IsPos ∧
        (HomPolicy.ofVec x).toTransitPolicy.SatisfiesCapacity p lam} r) :
    IsMinOn (fun x : Fin 4 → ℝ ↦ totalCost p lam (HomPolicy.ofVec x).toTransitPolicy)
      {x : Fin 4 → ℝ | (HomPolicy.ofVec x).IsPos ∧
        (HomPolicy.ofVec x).toTransitPolicy.SatisfiesCapacity p lam} r := by
  let S : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ |
    (HomPolicy.ofVec x).IsPos ∧ (HomPolicy.ofVec x).toTransitPolicy.SatisfiesCapacity p lam}
  have hfeasSet : {z | (homnetGP p lam).IsFeasible z} = S := by
    ext x
    exact homnetGP_isFeasible_iff_ofVec hp hlam hbdd x
  have hevalOn : ∀ x ∈ S,
      totalCost p lam (HomPolicy.ofVec x).toTransitPolicy = (homnetGP p lam).obj.eval x := by
    intro x hx
    have h := homnetGP_obj_eval (pol := HomPolicy.ofVec x) hp hlam hx.1
    simpa only [HomPolicy.toVec_ofVec] using h.symm
  have hcost_nonneg : 0 ≤ totalCost p lam (HomPolicy.ofVec r).toTransitPolicy :=
    totalCost_nonneg hp hlam (HomPolicy.toTransitPolicy_isPositiveOn hr.1 p.sideLen)
  rcases eq_or_lt_of_le hcost_nonneg with hzero | hpos
  · intro x hx
    change totalCost p lam (HomPolicy.ofVec r).toTransitPolicy ≤
      totalCost p lam (HomPolicy.ofVec x).toTransitPolicy
    rw [← hzero]
    exact totalCost_nonneg hp hlam (HomPolicy.toTransitPolicy_isPositiveOn hx.1 p.sideLen)
  · have hobj_pos : 0 < (homnetGP p lam).obj.eval r := by
      rwa [← hevalOn r hr]
    have hne : Nonempty {k : Fin 17 // 0 < homnetTermCoeff p lam k} :=
      nonempty_of_nonnegPosynomial_eval_pos hobj_pos
    have hlocGP : IsLocalMinOn (homnetGP p lam).obj.eval {z | (homnetGP p lam).IsFeasible z} r := by
      rw [hfeasSet]
      exact hloc.congr (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hevalOn x hx) hr
    have hr_feas : r ∈ {z | (homnetGP p lam).IsFeasible z} := by
      rw [hfeasSet]
      exact hr
    have hoptGP := geometricProgram_isPrimalOpt_of_isLocalMinOn (homnetGP p lam) hr_feas hlocGP
    intro x hx
    have hx_feas : x ∈ {z | (homnetGP p lam).IsFeasible z} := by
      rw [hfeasSet]
      exact hx
    change totalCost p lam (HomPolicy.ofVec r).toTransitPolicy ≤
      totalCost p lam (HomPolicy.ofVec x).toTransitPolicy
    rw [hevalOn r hr, hevalOn x hx]
    exact hoptGP.2 x hx_feas

/-- Continuous-flux corollary of `homnet_isOptimal_of_isLocalOptimal`. -/
theorem homnet_isOptimal_of_isLocalOptimal_of_continuousOn {p : TransitParams} {lam : DemandField}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hcont : ∀ i : Direction,
      ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    {r : Fin 4 → ℝ}
    (hr : r ∈ {r : Fin 4 → ℝ |
      (HomPolicy.ofVec r).IsPos ∧ (HomPolicy.ofVec r).toTransitPolicy.SatisfiesCapacity p lam})
    (hloc : IsLocalMinOn (fun x : Fin 4 → ℝ ↦ totalCost p lam (HomPolicy.ofVec x).toTransitPolicy)
      {x : Fin 4 → ℝ |
        (HomPolicy.ofVec x).IsPos ∧
        (HomPolicy.ofVec x).toTransitPolicy.SatisfiesCapacity p lam} r) :
    IsMinOn (fun x : Fin 4 → ℝ ↦ totalCost p lam (HomPolicy.ofVec x).toTransitPolicy)
      {x : Fin 4 → ℝ |
        (HomPolicy.ofVec x).IsPos ∧
        (HomPolicy.ofVec x).toTransitPolicy.SatisfiesCapacity p lam} r :=
  homnet_isOptimal_of_isLocalOptimal hp hlam
    (fun i ↦ bddAbove_flux_image_of_continuousOn i (hcont i)) hr hloc

/-- Homogeneous-policy formulation of global optimality from local optimality, transferred from
`Fin 4 → ℝ` via `HomPolicy.toVecHomeomorph` / `HomPolicy.ofVec`. -/
theorem homPolicy_isOptimal_of_isLocalOptimal {p : TransitParams} {lam : DemandField}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hbdd : ∀ i : Direction, BddAbove (lam.fl i '' (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)))
    {pol : HomPolicy}
    (hpol : pol ∈ {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam})
    (hloc : IsLocalMinOn (fun q : HomPolicy ↦ totalCost p lam q.toTransitPolicy)
      {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam} pol) :
    IsMinOn (fun q : HomPolicy ↦ totalCost p lam q.toTransitPolicy)
      {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam} pol := by
  let S : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ |
    (HomPolicy.ofVec x).IsPos ∧ (HomPolicy.ofVec x).toTransitPolicy.SatisfiesCapacity p lam}
  let T : Set HomPolicy := {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam}
  have hsub : S ⊆ HomPolicy.ofVec ⁻¹' T := fun _ hx ↦ hx
  have hpol_eq : HomPolicy.ofVec pol.toVec = pol := HomPolicy.ofVec_toVec pol
  have hloc' : IsLocalMinOn (fun q : HomPolicy ↦ totalCost p lam q.toTransitPolicy) T
      (HomPolicy.ofVec pol.toVec) := by
    rwa [hpol_eq]
  have hr : pol.toVec ∈ S := by
    change (HomPolicy.ofVec pol.toVec).IsPos ∧
      (HomPolicy.ofVec pol.toVec).toTransitPolicy.SatisfiesCapacity p lam
    rwa [hpol_eq]
  have hloc_vec : IsLocalMinOn
      (fun x : Fin 4 → ℝ ↦ totalCost p lam (HomPolicy.ofVec x).toTransitPolicy) S pol.toVec :=
    hloc'.comp_continuousOn hsub HomPolicy.continuous_ofVec.continuousOn hr
  have hmin_vec := homnet_isOptimal_of_isLocalOptimal hp hlam hbdd hr hloc_vec
  intro q hq
  have hqS : q.toVec ∈ S := by
    change (HomPolicy.ofVec q.toVec).IsPos ∧
      (HomPolicy.ofVec q.toVec).toTransitPolicy.SatisfiesCapacity p lam
    rwa [HomPolicy.ofVec_toVec]
  have hle : totalCost p lam pol.toTransitPolicy ≤
      totalCost p lam (HomPolicy.ofVec q.toVec).toTransitPolicy := hmin_vec hqS
  change totalCost p lam pol.toTransitPolicy ≤ totalCost p lam q.toTransitPolicy
  rwa [HomPolicy.ofVec_toVec] at hle

/-- Continuous-flux corollary of `homPolicy_isOptimal_of_isLocalOptimal`. -/
theorem homPolicy_isOptimal_of_isLocalOptimal_of_continuousOn {p : TransitParams}
    {lam : DemandField} (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen)
    (hcont : ∀ i : Direction,
      ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    {pol : HomPolicy}
    (hpol : pol ∈ {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam})
    (hloc : IsLocalMinOn (fun q : HomPolicy ↦ totalCost p lam q.toTransitPolicy)
      {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam} pol) :
    IsMinOn (fun q : HomPolicy ↦ totalCost p lam q.toTransitPolicy)
      {q : HomPolicy | q.IsPos ∧ q.toTransitPolicy.SatisfiesCapacity p lam} pol :=
  homPolicy_isOptimal_of_isLocalOptimal hp hlam
    (fun i ↦ bddAbove_flux_image_of_continuousOn i (hcont i)) hpol hloc

end HomGP

/-! ### 3. Intended-Domain Joint-Satisfiability and Benchmark Witness -/

section BenchmarkWitness

/-- Spatially uniform positive passenger demand field calibrated to total demand `D` on a square
city `[0, R]^2`, with uniform directional boarding/alighting/transferring density `D / (4 R^2)`
and peak directional on-board flux `D / (4 R)`. -/
@[expose] noncomputable def uniformDemandField (D R : ℝ) : DemandField where
  bo _ _ := D / (4 * R ^ 2)
  al _ _ := D / (4 * R ^ 2)
  fl _ _ := D / (4 * R)
  tr _ _ := D / (4 * R ^ 2)

/-- Definitional unfolding of `uniformDemandField`. -/
theorem uniformDemandField_def (D R : ℝ) :
    uniformDemandField D R =
      { bo := fun _ _ ↦ D / (4 * R ^ 2)
        al := fun _ _ ↦ D / (4 * R ^ 2)
        fl := fun _ _ ↦ D / (4 * R)
        tr := fun _ _ ↦ D / (4 * R ^ 2) } := rfl

@[simp] theorem uniformDemandField_bo (D R : ℝ) (i : Direction) (xy : ℝ × ℝ) :
    (uniformDemandField D R).bo i xy = D / (4 * R ^ 2) := rfl

/-- Function-level form of `uniformDemandField_bo`. -/
theorem uniformDemandField_bo_fun (D R : ℝ) (i : Direction) :
    (uniformDemandField D R).bo i = fun _ ↦ D / (4 * R ^ 2) := rfl

@[simp] theorem uniformDemandField_al (D R : ℝ) (i : Direction) (xy : ℝ × ℝ) :
    (uniformDemandField D R).al i xy = D / (4 * R ^ 2) := rfl

@[simp] theorem uniformDemandField_fl (D R : ℝ) (i : Direction) (xy : ℝ × ℝ) :
    (uniformDemandField D R).fl i xy = D / (4 * R) := rfl

@[simp] theorem uniformDemandField_tr (D R : ℝ) (i : Direction) (xy : ℝ × ℝ) :
    (uniformDemandField D R).tr i xy = D / (4 * R ^ 2) := rfl

/-- Total integrated boarding demand equals `D` for `uniformDemandField D R` when `R ≠ 0`. -/
theorem totalBoardings_uniformDemandField {D R : ℝ} (hR : R ≠ 0) :
    ∑ i : Direction, rectIntegral R ((uniformDemandField D R).bo i) = D := by
  rw [sum_direction_eq]
  simp only [uniformDemandField_bo_fun, rectIntegral_const]
  field_simp
  ring

/-- Function-level form of `uniformDemandField_tr`. -/
theorem uniformDemandField_tr_fun (D R : ℝ) (i : Direction) :
    (uniformDemandField D R).tr i = fun _ ↦ D / (4 * R ^ 2) := rfl

/-- Closed-form transfer cost `T_t = \sigma D (|R|/R_0)^2` for `uniformDemandField D R`
when `R ≠ 0`. -/
theorem transferCost_uniformDemandField (p : TransitParams) {D R : ℝ} (hR : R ≠ 0) :
    transferCost p (uniformDemandField D R) =
      p.transferPenalty * D * (p.sideLen / R) ^ 2 := by
  rw [transferCost_def p (uniformDemandField D R), sum_direction_eq]
  simp only [uniformDemandField_tr_fun, rectIntegral_const]
  field_simp
  ring

/-- Exact transfer cost `T_t = \sigma D` for `uniformDemandField D p.sideLen` when
`p.sideLen ≠ 0`. -/
theorem transferCost_uniformDemandField_self (p : TransitParams) (D : ℝ) (hR : p.sideLen ≠ 0) :
    transferCost p (uniformDemandField D p.sideLen) = p.transferPenalty * D := by
  rw [transferCost_uniformDemandField p hR, div_self hR, one_pow, mul_one]

/-- Nonnegativity of `uniformDemandField D R` when `0 ≤ D` and `0 ≤ R`. -/
theorem uniformDemandField_isNonnegOn {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) :
    (uniformDemandField D R).IsNonnegOn R := by
  rw [DemandField.isNonnegOn_iff]
  intro i x y _ _
  refine ⟨div_nonneg hD (by positivity), div_nonneg hD (by positivity),
    div_nonneg hD (by positivity), div_nonneg hD (by positivity)⟩

/-- Continuity of directional flux density for `uniformDemandField D R` on `[0, R]^2`. -/
theorem uniformDemandField_fl_continuousOn (D R : ℝ) (i : Direction) :
    ContinuousOn ((uniformDemandField D R).fl i) (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
  continuous_const.continuousOn

private theorem uniformDemandField_fl_image {D R : ℝ} (hR : 0 ≤ R) (i : Direction) :
    (uniformDemandField D R).fl i '' (Set.Icc 0 R ×ˢ Set.Icc 0 R) = {D / (4 * R)} := by
  have hne : (Set.Icc 0 R ×ˢ Set.Icc 0 R).Nonempty :=
    ⟨(0, 0), Set.left_mem_Icc.mpr hR, Set.left_mem_Icc.mpr hR⟩
  ext z
  simp only [Set.mem_image, uniformDemandField_fl, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, rfl⟩
    rfl
  · intro hz
    obtain ⟨xy, hxy⟩ := hne
    exact ⟨xy, hxy, hz.symm⟩

/-- Closed-form east/west peak flux for `uniformDemandField D R` when `0 ≤ R`. -/
theorem maxFluxHomEW_uniformDemandField {D R : ℝ} (hR : 0 ≤ R) :
    maxFluxHomEW R (uniformDemandField D R) = D / (4 * R) := by
  rw [maxFluxHomEW_def, uniformDemandField_fl_image hR .east,
    uniformDemandField_fl_image hR .west, csSup_singleton, max_self]

/-- Closed-form north/south peak flux for `uniformDemandField D R` when `0 ≤ R`. -/
theorem maxFluxHomNS_uniformDemandField {D R : ℝ} (hR : 0 ≤ R) :
    maxFluxHomNS R (uniformDemandField D R) = D / (4 * R) := by
  rw [maxFluxHomNS_def, uniformDemandField_fl_image hR .north,
    uniformDemandField_fl_image hR .south, csSup_singleton, max_self]

/-- Concrete feasible homogeneous policy for the `10 × 10` km benchmark city (`0.5` km line
spacing and `0.1` hr = `6` min headways, giving vehicle flow `20` veh/(km·hr) and load `62.5 ≤ 80`
pas/veh at `D = 50,000`). -/
@[expose] noncomputable def benchmarkHomPolicy : HomPolicy where
  deltaEW := 2
  deltaNS := 2
  hEW := 1 / 10
  hNS := 1 / 10

/-- Definitional unfolding of `benchmarkHomPolicy`. -/
theorem benchmarkHomPolicy_def : benchmarkHomPolicy = ⟨2, 2, 1 / 10, 1 / 10⟩ := rfl

@[simp] theorem benchmarkHomPolicy_deltaEW : benchmarkHomPolicy.deltaEW = 2 := rfl
@[simp] theorem benchmarkHomPolicy_deltaNS : benchmarkHomPolicy.deltaNS = 2 := rfl
@[simp] theorem benchmarkHomPolicy_hEW : benchmarkHomPolicy.hEW = 1 / 10 := rfl
@[simp] theorem benchmarkHomPolicy_hNS : benchmarkHomPolicy.hNS = 1 / 10 := rfl

/-- Joint intended-domain satisfiability and non-vacuity witness on `paperBenchmarkParams 25`
(`|R| = 10` km, `\mu = 25` $/hr, `C = 80` pas/veh), uniform demand `D = 50,000` pas, and
`benchmarkHomPolicy`: simultaneously establishes parameter/policy positivity, demand nonnegativity
and flux continuity, strict positivity of peak directional fluxes, bidirectional symmetry, capacity
feasibility, GP feasibility, positive GP objective and constraint values, exact cost agreement,
and log-domain feasible-set convexity. -/
theorem homnet_benchmark_joint_satisfiability :
    let p := paperBenchmarkParams 25
    let lam := uniformDemandField 50000 10
    let pol := benchmarkHomPolicy
    p.IsPos ∧
      lam.IsNonnegOn p.sideLen ∧
      (∀ i : Direction, ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)) ∧
      0 < maxFluxHomEW p.sideLen lam ∧
      0 < maxFluxHomNS p.sideLen lam ∧
      pol.IsPos ∧
      pol.toTransitPolicy.IsPositiveOn p.sideLen ∧
      pol.toTransitPolicy.IsBidirectionalSymmetric ∧
      pol.toTransitPolicy.SatisfiesCapacity p lam ∧
      (homnetGP p lam).IsFeasible pol.toVec ∧
      0 < (homnetGP p lam).obj.eval pol.toVec ∧
      (homnetGP p lam).obj.eval pol.toVec = totalCost p lam pol.toTransitPolicy ∧
      (∀ u : {u : Fin 2 // 0 < homnetCapCoeff p lam u},
        0 < ((homnetGP p lam).ineqCon u).eval pol.toVec ∧
        ((homnetGP p lam).ineqCon u).eval pol.toVec ≤ 1) ∧
      Convex ℝ (homnetGP p lam).logFeasibleSet := by
  intro p lam pol
  have hp : p.IsPos := paperBenchmarkParams_25_isPos
  have hlam : lam.IsNonnegOn p.sideLen := by
    simpa only [p, paperBenchmarkParams_sideLen] using
      uniformDemandField_isNonnegOn (by norm_num) (by norm_num)
  have hcont : ∀ i : Direction,
      ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) := fun i ↦ by
    simpa only [p, paperBenchmarkParams_sideLen] using
      uniformDemandField_fl_continuousOn 50000 10 i
  have hbdd : ∀ i : Direction,
      BddAbove (lam.fl i '' (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)) := fun i ↦
    bddAbove_flux_image_of_continuousOn i (hcont i)
  have hEW_val : maxFluxHomEW p.sideLen lam = 1250 := by
    simpa only [p, paperBenchmarkParams_sideLen] using
      (maxFluxHomEW_uniformDemandField (D := 50000) (R := 10) (by norm_num)).trans (by norm_num)
  have hNS_val : maxFluxHomNS p.sideLen lam = 1250 := by
    simpa only [p, paperBenchmarkParams_sideLen] using
      (maxFluxHomNS_uniformDemandField (D := 50000) (R := 10) (by norm_num)).trans (by norm_num)
  have hEW_pos : 0 < maxFluxHomEW p.sideLen lam := by rw [hEW_val]; norm_num
  have hNS_pos : 0 < maxFluxHomNS p.sideLen lam := by rw [hNS_val]; norm_num
  have hpol : pol.IsPos := by
    simp only [pol, HomPolicy.isPos_iff, benchmarkHomPolicy_deltaEW,
      benchmarkHomPolicy_deltaNS, benchmarkHomPolicy_hEW, benchmarkHomPolicy_hNS]
    norm_num
  have hpol_on : pol.toTransitPolicy.IsPositiveOn p.sideLen :=
    HomPolicy.toTransitPolicy_isPositiveOn hpol p.sideLen
  have hsymm : pol.toTransitPolicy.IsBidirectionalSymmetric :=
    HomPolicy.toTransitPolicy_isBidirectionalSymmetric pol
  have hqEW : pol.qEW = 20 := by
    rw [HomPolicy.qEW_def]
    simp only [pol, benchmarkHomPolicy_deltaEW, benchmarkHomPolicy_hEW]
    norm_num
  have hqNS : pol.qNS = 20 := by
    rw [HomPolicy.qNS_def]
    simp only [pol, benchmarkHomPolicy_deltaNS, benchmarkHomPolicy_hNS]
    norm_num
  have hcap : pol.toTransitPolicy.SatisfiesCapacity p lam := by
    rw [homPolicy_satisfiesCapacity_iff hp hpol hbdd, hEW_val, hNS_val, hqEW, hqNS]
    simp only [p, paperBenchmarkParams_vehCapacity]
    norm_num
  have hfeas : (homnetGP p lam).IsFeasible pol.toVec :=
    (homnetGP_isFeasible_iff hp hlam hbdd).mpr ⟨hpol, hcap⟩
  have heval_eq : (homnetGP p lam).obj.eval pol.toVec = totalCost p lam pol.toTransitPolicy :=
    homnetGP_obj_eval hp hlam hpol
  have hcost_pos : 0 < totalCost p lam pol.toTransitPolicy := by
    have hwait_pos : 0 < waitTime p lam pol.toTransitPolicy := by
      rw [waitTime_homPolicy]
      simp only [p, lam, pol, paperBenchmarkParams_sideLen, uniformDemandField_bo,
        uniformDemandField_tr, benchmarkHomPolicy_hEW, benchmarkHomPolicy_hNS, rectIntegral_const]
      norm_num
    have hpass_pos : 0 < passengerCost p lam pol.toTransitPolicy := by
      rw [passengerCost_def]
      have ha := accessTime_nonneg hp hlam hpol_on
      have hr := rideTime_nonneg hp hlam hpol_on
      have ht := transferCost_nonneg hp hlam
      linarith
    have hag := agencyCost_nonneg hp hpol_on
    rw [totalCost_eq_div]
    exact add_pos_of_nonneg_of_pos (div_nonneg hag hp.vot_pos.le) hpass_pos
  have hobj_eval_pos : 0 < (homnetGP p lam).obj.eval pol.toVec := by
    rwa [heval_eq]
  have hineq_all : ∀ u : {u : Fin 2 // 0 < homnetCapCoeff p lam u},
      0 < ((homnetGP p lam).ineqCon u).eval pol.toVec ∧
      ((homnetGP p lam).ineqCon u).eval pol.toVec ≤ 1 := by
    rintro ⟨u, hu⟩
    refine ⟨?_, hfeas.2.2 ⟨u, hu⟩⟩
    fin_cases u <;> simp only [Fin.reduceFinMk] at hu ⊢
    · rw [homnetGP_ineq_zero_eval hpol hu, hEW_val, hqEW]
      simp only [p, paperBenchmarkParams_vehCapacity]
      norm_num
    · rw [homnetGP_ineq_one_eval hpol hu, hNS_val, hqNS]
      simp only [p, paperBenchmarkParams_vehCapacity]
      norm_num
  exact ⟨hp, hlam, hcont, hEW_pos, hNS_pos, hpol, hpol_on, hsymm, hcap, hfeas,
    hobj_eval_pos, heval_eq, hineq_all, homnetGP_convex_logFeasibleSet p lam⟩

end BenchmarkWitness

end TransitNetwork

end Papers.arxiv_2603_16710
