module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.ConicKKT
public import Papers.arxiv_2603_26503.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Sequences

/-!
# Clarke KKT Multiplier Existence and Failure of Clarke Subdifferential

Establishes existence of Clarke KKT Lagrange multipliers at RCQ-qualified primal solutions via exact
distance-squared penalty approximation, and formalizes the smooth counterexample showing that the
adjoint state method output can fall outside the Clarke generalized gradient of the value function
for `arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `exists_clarke_kkt_multiplier_of_mem_primalSol`: existence of a Clarke KKT multiplier under RCQ.
- `failClarkeExample`, `failClarkeXStar`, `failClarkeLamStar`,
  `failClarkeExample_valueFun_eq_zero`, `failClarkeExample_hasMFCQ`,
  `failClarkeExample_mem_primalDualSol`, `failClarkeExample_asmMap_eq`,
  `failClarkeExample_asmOutput_not_mem_clarkeGradSubdiff`: explicit smooth parametric program
  whose adjoint state output falls outside `clarkeGradSubdiff valueFun 0`.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Equation (4.2) (`paper.tex:736–739`), Proposition 4.6 (`paper.tex:750–752`), Example 2.7
    (`paper.tex:509–531`).
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal

namespace Papers.arxiv_2603_26503

section ClarkeKKTAndFailClarke

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private lemma hasFDerivAt_half_norm_sub_sq {n : ℕ} (xStar y : Eucl n) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2) (innerSL ℝ (y - xStar)) y := by
  rw [show (fun x ↦ (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * ⟪x - xStar, x - xStar⟫_ℝ from
    funext fun x ↦ by rw [real_inner_self_eq_norm_sq]]
  have hu : HasFDerivAt (fun x : Eucl n ↦ x - xStar) (ContinuousLinearMap.id ℝ (Eucl n)) y :=
    (hasFDerivAt_id y).sub_const xStar
  convert (HasFDerivAt.inner ℝ hu hu).const_mul (1 / 2 : ℝ) using 1
  ext d
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm d (y - xStar)]; ring

private lemma exists_strictMono_norm_gt {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (hunb : ∀ M : ℝ, 0 ≤ M → ∃ j : ℕ, M < ‖u j‖) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i : ℕ, (i : ℝ) + 1 < ‖u (ψ i)‖ := by
  have hstep : ∀ m : ℕ, ∃ j : ℕ, m < j ∧ (m : ℝ) + 2 < ‖u j‖ := fun m ↦ by
    have hne_r : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    let S := (Finset.range (m + 1)).sup' hne_r fun k ↦ ‖u k‖ + 1
    obtain ⟨j, hj⟩ := hunb (max ((m : ℝ) + 2) S) (le_trans (by positivity) (le_max_left _ _))
    refine ⟨j, ?_, (le_max_left _ S).trans_lt hj⟩
    by_contra! hle
    have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have hleS : ‖u j‖ + 1 ≤ S := Finset.le_sup' (fun k ↦ ‖u k‖ + 1) hmem
    linarith [le_max_right ((m : ℝ) + 2) S]
  choose g hg_gt hg_norm using hstep
  let ψ : ℕ → ℕ := Nat.rec (g 0) fun _ prev ↦ g prev
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun i ↦ hg_gt (ψ i)
  refine ⟨ψ, hψ_mono, fun i ↦ ?_⟩
  cases i with
  | zero =>
    have h0 := hg_norm 0
    push_cast at h0 ⊢
    change (0 : ℝ) + 1 < ‖u (g 0)‖
    linarith
  | succ i =>
    have hle : i ≤ ψ i := hψ_mono.id_le i
    have hi : (Nat.cast i : ℝ) ≤ Nat.cast (ψ i) := Nat.cast_le.mpr hle
    have hgt : (Nat.cast (ψ i) : ℝ) + 2 < ‖u (g (ψ i))‖ := hg_norm (ψ i)
    push_cast; dsimp only [ψ]
    linarith

/-- Existence of a Clarke KKT Lagrange multiplier at any primal solution `xStar ∈ P.primalSol θ`
satisfying `P.HasRCQ xStar θ` when `P.objF` is locally Lipschitz and `P.conC` is `C¹`. -/
theorem exists_clarke_kkt_multiplier_of_mem_primalSol {n q m : ℕ}
    {P : ParamConicProgram n q m} {xStar : EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin q)}
    (hF : LocallyLipschitz P.objF) (hC : ContDiff ℝ 1 P.conC)
    (hx : xStar ∈ P.primalSol θ) (hRCQ : P.HasRCQ xStar θ) :
    ∃ lam ∈ P.coneK.polar,
      ⟪lam, P.conC (toJoint xStar θ)⟫_ℝ = 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        partialClarkeSubdiff P.objF xStar θ +
          ({(partialFDerivX P.conC xStar θ).adjoint lam} : Set (EuclideanSpace ℝ (Fin n))) := by
  set K := P.coneK
  let Kset : Set (Eucl m) := K
  let B : Set (Eucl n) := Metric.closedBall xStar 1
  have hB_comp : IsCompact B := isCompact_closedBall xStar 1
  have hB_ne : B.Nonempty := ⟨xStar, Metric.mem_closedBall_self zero_le_one⟩
  let fθ : Eucl n → ℝ := fun x ↦ P.objF (toJoint x θ)
  have hfθ_lip : LocallyLipschitz fθ := by
    have htoJ_lip : LipschitzWith 1 (fun x : Eucl n ↦ toJoint x θ) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← toJoint_sub, sub_self]
        have hsq := norm_toJoint_sq (x₁ - x₂) (0 : Eucl q)
        rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
        nlinarith [norm_nonneg (toJoint (x₁ - x₂) (0 : Eucl q)), norm_nonneg (x₁ - x₂)]
    intro x
    obtain ⟨L₀, U₀, hU₀, hLip₀⟩ := hF (toJoint x θ)
    exact ⟨L₀, (fun y ↦ toJoint y θ) ⁻¹' U₀,
      htoJ_lip.continuous.continuousAt.preimage_mem_nhds hU₀,
      LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦
        (hLip₀.dist_le_mul _ hy₁ _ hy₂).trans
          (mul_le_mul_of_nonneg_left (by simpa using htoJ_lip.dist_le_mul y₁ y₂) L₀.coe_nonneg)⟩
  have hhalf_cont :
      Continuous (fun x ↦ VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint x θ))) := by
    rw [show (fun x ↦ VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint x θ))) =
        fun x ↦ (1 / 2 : ℝ) * ‖K.polar.proj (P.conC (toJoint x θ))‖ ^ 2 from
      funext fun _ ↦ VariationalAnalysis.halfInfDistSq_properCone_eq_half_norm_polar_proj_sq K _]
    exact continuous_const.mul ((K.polar.continuous_proj.comp
      (hC.continuous.comp (continuous_toJoint.comp
        (continuous_id.prodMk continuous_const)))).norm.pow 2)
  let hPen : ℕ → Eucl n → ℝ := fun k x ↦
    ((k : ℝ) + 1) * VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint x θ)) +
      (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2
  let Φ : ℕ → Eucl n → ℝ := fun k x ↦ fθ x + hPen k x
  have hΦ_cont : ∀ k : ℕ, Continuous (Φ k) := fun _ ↦
    hfθ_lip.continuous.add ((continuous_const.mul hhalf_cont).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))
  choose xSeq hxSeq_B hxSeq_min using fun k : ℕ ↦
    hB_comp.exists_isMinOn hB_ne (hΦ_cont k).continuousOn
  have hΦ_xStar : ∀ k : ℕ, Φ k xStar = fθ xStar := fun k ↦ by
    have hmemK : P.conC (toJoint xStar θ) ∈ Kset :=
      P.mem_feasibleSet_iff.mp (P.mem_primalSol_iff.mp hx).1
    simp [Φ, hPen, VariationalAnalysis.halfInfDistSq_of_mem hmemK]
  obtain ⟨xMinB, _, hxMinB_le⟩ := hB_comp.exists_isMinOn hB_ne hfθ_lip.continuous.continuousOn
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 xStar) := by
    by_contra hnot_lim
    obtain ⟨V, hV_nhds, hfreq⟩ :=
      Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot_lim
    obtain ⟨ψ, hψ_mono, hψ_prop⟩ := exists_strictMono_of_frequently hfreq 0
    obtain ⟨xBar, _, χ, hχ_mono, hx_sub_lim⟩ :=
      hB_comp.tendsto_subseq fun j ↦ hxSeq_B (ψ j)
    have hxBar_ne : xBar ≠ xStar := fun heq ↦ by
      subst heq
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hx_sub_lim.eventually hV_nhds)
      exact (hψ_prop (χ J)).2 (hJ J le_rfl)
    have hpen_le : ∀ k : ℕ, VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint (xSeq k) θ)) ≤
        (fθ xStar - fθ xMinB) / ((k : ℝ) + 1) := fun k ↦ by
      have hmin_k := (hxSeq_min k (Metric.mem_closedBall_self zero_le_one)).trans_eq (hΦ_xStar k)
      have hmin_b : fθ xMinB ≤ fθ (xSeq k) := hxMinB_le (hxSeq_B k)
      have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ‖xSeq k - xStar‖ ^ 2 := by positivity
      refine (le_div_iff₀' (by positivity)).mpr ?_
      dsimp [Φ, hPen] at hmin_k
      linarith [hmin_b, hsq_nn]
    have hhalf_zero : VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint xBar θ)) = 0 :=
      tendsto_nhds_unique ((hhalf_cont.tendsto xBar).comp hx_sub_lim) <|
        squeeze_zero (fun _ ↦ VariationalAnalysis.halfInfDistSq_nonneg _ _)
          (fun j ↦ hpen_le (ψ (χ j))) (by
            simpa [div_eq_mul_inv, Function.comp_def] using
              (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (fθ xStar - fθ xMinB)).comp
                (hψ_mono.comp hχ_mono).tendsto_atTop)
    have hxBar_feas : xBar ∈ P.feasibleSet θ :=
      P.mem_feasibleSet_iff.mpr
        ((VariationalAnalysis.halfInfDistSq_eq_zero_iff K.nonempty K.isClosed).mp hhalf_zero)
    have hquad_le : fθ xBar + (1 / 2 : ℝ) * ‖xBar - xStar‖ ^ 2 ≤ fθ xStar := by
      refine le_of_tendsto' (((hfθ_lip.continuous.tendsto xBar).comp hx_sub_lim).add
        (((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).tendsto
          xBar).comp hx_sub_lim)) fun j ↦ ?_
      change fθ (xSeq (ψ (χ j))) + (1 / 2 : ℝ) * ‖xSeq (ψ (χ j)) - xStar‖ ^ 2 ≤ fθ xStar
      have hmin_j := (hxSeq_min (ψ (χ j))
        (Metric.mem_closedBall_self zero_le_one)).trans_eq (hΦ_xStar _)
      have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ (ψ (χ j) : ℝ) + 1)
        (VariationalAnalysis.halfInfDistSq_nonneg Kset (P.conC (toJoint (xSeq (ψ (χ j))) θ)))
      dsimp [Φ, hPen] at hmin_j; linarith
    have hpos_sq : 0 < (1 / 2 : ℝ) * ‖xBar - xStar‖ ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxBar_ne)))
    linarith [(P.mem_primalSol_iff.mp hx).2 xBar hxBar_feas]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hxSeq_lim.eventually (Metric.ball_mem_nhds xStar zero_lt_one))
  let gPen : ℕ → Eucl n → Eucl n := fun k y ↦
    (partialFDerivX P.conC y θ).adjoint
      (((k : ℝ) + 1) • K.polar.proj (P.conC (toJoint y θ))) + (y - xStar)
  have hgPen_fderiv : ∀ (k : ℕ) (y : Eucl n),
      HasFDerivAt (hPen k) (innerSL ℝ (gPen k y)) y := fun k y ↦ by
    have hCy : HasFDerivAt (fun z ↦ P.conC (toJoint z θ)) (partialFDerivX P.conC y θ) y := by
      rw [partialFDerivX_def]
      exact ((hC.differentiable one_ne_zero (toJoint y θ)).comp y
        (hasFDerivAt_toJoint_left y θ).differentiableAt).hasFDerivAt
    have hgrad := hasGradientAt_iff_hasFDerivAt.mp
      (VariationalAnalysis.hasGradientAt_halfInfDistSq_properCone K (P.conC (toJoint y θ)))
    refine (((hgrad.comp y hCy).const_mul ((k : ℝ) + 1)).add
      (hasFDerivAt_half_norm_sub_sq xStar y)).congr_fderiv ?_
    ext d
    simp only [gPen, map_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hgPen_cont : ∀ k : ℕ, Continuous (gPen k) := fun k ↦ by
    refine Continuous.add ((continuous_partialFDerivX_adjoint hC).comp
      (continuous_id.prodMk ((continuous_const (y := θ)).prodMk ?_)))
      (continuous_id.sub (continuous_const (y := xStar)))
    exact (continuous_const (y := (k : ℝ) + 1)).smul (K.polar.continuous_proj.comp
      (hC.continuous.comp (continuous_toJoint.comp
        (continuous_id.prodMk (continuous_const (y := θ))))))
  let lamSeq : ℕ → Eucl m := fun j ↦
    (((j + N : ℕ) : ℝ) + 1) • K.polar.proj (P.conC (toJoint (xSeq (j + N)) θ))
  let vSeq : ℕ → Eucl n := fun j ↦ -gPen (j + N) (xSeq (j + N))
  have hvSeq_mem : ∀ j : ℕ, vSeq j ∈ VariationalAnalysis.clarkeGradSubdiff fθ (xSeq (j + N)) := by
    intro j; set k := j + N
    have hloc_min : IsLocalMin (Φ k) (xSeq k) :=
      (hxSeq_min k).isLocalMin (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (hN k (Nat.le_add_left N j))) Metric.ball_subset_closedBall)
    have hstrict : HasStrictFDerivAt (hPen k) (innerSL ℝ (gPen k (xSeq k))) (xSeq k) :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (Filter.Eventually.of_forall (hgPen_fderiv k))
        ((innerSL ℝ).continuous.continuousAt.comp (hgPen_cont k).continuousAt)
    have h0_mem := VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hloc_min
    change (0 : Eucl n) ∈ VariationalAnalysis.clarkeGradSubdiff (fθ + hPen k) (xSeq k) at h0_mem
    rw [VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict,
      Set.mem_add] at h0_mem
    obtain ⟨v, hv, _, hsing, hv_eq⟩ := h0_mem
    rw [Set.mem_singleton_iff] at hsing; subst hsing
    have hv_neg : v = -gPen k (xSeq k) := eq_neg_of_add_eq_zero_left hv_eq
    rw [hv_neg] at hv
    exact hv
  have hlam_pol : ∀ j : ℕ, lamSeq j ∈ K.polar := fun _ ↦
    K.polar.smul_mem (K.polar.proj_mem _) (by positivity)
  have hlam_orth : ∀ j : ℕ,
      ⟪lamSeq j, K.proj (P.conC (toJoint (xSeq (j + N)) θ))⟫_ℝ = 0 := fun _ ↦ by
    dsimp only [lamSeq]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, K.inner_proj_polar_proj, mul_zero]
  have hx_sub_lim : Tendsto (fun j ↦ xSeq (j + N)) atTop (𝓝 xStar) :=
    hxSeq_lim.comp (tendsto_add_atTop_nat N)
  have hKproj_lim : Tendsto (fun j ↦ K.proj (P.conC (toJoint (xSeq (j + N)) θ))) atTop
      (𝓝 (P.conC (toJoint xStar θ))) := by
    have hproj_eq : K.proj (P.conC (toJoint xStar θ)) = P.conC (toJoint xStar θ) :=
      K.proj_of_mem (P.hasRCQ_iff.mp hRCQ).1
    have hlim := (K.continuous_proj.tendsto (P.conC (toJoint xStar θ))).comp
      ((hC.continuous.tendsto (toJoint xStar θ)).comp
        ((continuous_toJoint.tendsto (xStar, θ)).comp
          (hx_sub_lim.prodMk_nhds (tendsto_const_nhds (x := θ)))))
    rw [hproj_eq] at hlim
    exact hlim
  obtain ⟨L_f, hLf_at⟩ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hfθ_lip xStar
  obtain ⟨hLf_nn, U_f, hUf_nhds, hUf_lip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hLf_at
  obtain ⟨r_f, hr_f_pos, hr_f_sub⟩ := Metric.mem_nhds_iff.mp hUf_nhds
  have hv_norm_ev : ∀ᶠ j : ℕ in atTop, ‖vSeq j‖ ≤ L_f := by
    filter_upwards [hx_sub_lim.eventually (Metric.ball_mem_nhds xStar (half_pos hr_f_pos))]
      with j hj
    refine (VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨hLf_nn, Metric.ball (xSeq (j + N)) (r_f / 2), Metric.ball_mem_nhds _ (half_pos hr_f_pos),
        fun y hy z hz ↦ hUf_lip y
          (hr_f_sub (Metric.mem_ball.mpr <| (dist_triangle y (xSeq (j + N)) xStar).trans_lt
            ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hj)).trans_eq
              (add_halves r_f)))) z
          (hr_f_sub (Metric.mem_ball.mpr <| (dist_triangle z (xSeq (j + N)) xStar).trans_lt
            ((add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hj)).trans_eq
              (add_halves r_f))))⟩).norm_le_of_mem_clarkeGradSubdiff (hvSeq_mem j)
  obtain ⟨N_v, hNv⟩ := eventually_atTop.mp hv_norm_ev
  have hlam_bdd : ∃ M_lam : ℝ, 0 ≤ M_lam ∧ ∀ j : ℕ, ‖lamSeq j‖ ≤ M_lam := by
    by_contra! hunbdd
    obtain ⟨ψ, hψ_mono, hψ_gt⟩ := exists_strictMono_norm_gt hunbdd
    have hlam_ne : ∀ i : ℕ, lamSeq (ψ i) ≠ 0 := fun i h0 ↦ by
      have h := hψ_gt i; rw [h0, norm_zero] at h; linarith [show (0 : ℝ) ≤ i by positivity]
    set αSeq := fun i : ℕ ↦ (‖lamSeq (ψ i)‖)⁻¹ • lamSeq (ψ i)
    have hα_sp : ∀ i : ℕ, αSeq i ∈ Metric.sphere (0 : Eucl m) 1 := fun i ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlam_ne i))]
    obtain ⟨α, hα_s, χ, hχ_mono, hα_lim⟩ :=
      (isCompact_sphere (0 : Eucl m) 1).tendsto_subseq hα_sp
    have hα_norm : ‖α‖ = 1 := mem_sphere_zero_iff_norm.mp hα_s
    have hα_pol : α ∈ K.polar :=
      K.polar.isClosed.mem_of_tendsto hα_lim <| Filter.Eventually.of_forall fun _ ↦
        K.polar.smul_mem (hlam_pol _) (inv_nonneg.mpr (norm_nonneg _))
    have hcomp0 : ⟪P.conC (toJoint xStar θ), α⟫_ℝ = 0 := by
      rw [real_inner_comm]
      refine tendsto_nhds_unique (hα_lim.inner
        (hKproj_lim.comp (hψ_mono.comp hχ_mono).tendsto_atTop)) ?_
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun _ ↦ ?_)
      dsimp only [αSeq, Function.comp_apply]
      rw [inner_smul_left, RCLike.conj_to_real, hlam_orth, mul_zero]
    have hinv_zero : Tendsto (fun i : ℕ ↦ (‖lamSeq (ψ i)‖)⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
        (fun i ↦ (inv_le_inv₀ (by linarith [hψ_gt i, show (0 : ℝ) ≤ i by positivity])
          (by positivity)).mpr (hψ_gt i).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1))
    have hadj_eq : ∀ i : ℕ,
        (partialFDerivX P.conC (xSeq (ψ i + N)) θ).adjoint (αSeq i) =
          -(‖lamSeq (ψ i)‖)⁻¹ • (vSeq (ψ i) + (xSeq (ψ i + N) - xStar)) := fun i ↦ by
      have hv_plus : vSeq (ψ i) + (xSeq (ψ i + N) - xStar) =
          -((partialFDerivX P.conC (xSeq (ψ i + N)) θ).adjoint (lamSeq (ψ i))) := by
        dsimp only [vSeq, gPen, lamSeq]; abel
      dsimp only [αSeq]
      rw [map_smul, hv_plus, smul_neg, neg_smul, neg_neg]
    have hadj_lim2 : Tendsto
        (fun r ↦ (partialFDerivX P.conC (xSeq (ψ (χ r) + N)) θ).adjoint (αSeq (χ r)))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (f := fun r ↦ ‖(partialFDerivX P.conC (xSeq (ψ (χ r) + N)) θ).adjoint (αSeq (χ r))‖)
        (g := fun r ↦ (‖lamSeq (ψ (χ r))‖)⁻¹ * (L_f + 1)) ?_
        (by simpa using (hinv_zero.comp hχ_mono.tendsto_atTop).mul_const (L_f + 1))
      filter_upwards [(hψ_mono.comp hχ_mono).tendsto_atTop.eventually (eventually_ge_atTop N_v)]
        with r hr
      rw [hadj_eq, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hNv _ hr) ?_))
        (inv_nonneg.mpr (norm_nonneg _))
      exact (Metric.mem_ball.mp (hN _ (Nat.le_add_left N _))).le
    have hadj_lim1 := ((continuous_partialFDerivX_adjoint hC).tendsto (xStar, θ, α)).comp
      ((hx_sub_lim.comp (hψ_mono.comp hχ_mono).tendsto_atTop).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds hα_lim))
    have hα0 : α = 0 :=
      (P.hasRCQ_iff.mp hRCQ).2 α hα_pol hcomp0 (tendsto_nhds_unique hadj_lim1 hadj_lim2)
    rw [hα0, norm_zero] at hα_norm; norm_num at hα_norm
  obtain ⟨M_lam, _, hM_lam_bd⟩ := hlam_bdd
  have hlam_cb : ∀ j : ℕ, lamSeq j ∈ Metric.closedBall (0 : Eucl m) M_lam :=
    fun j ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hM_lam_bd j
  obtain ⟨lam, _, φ, hφ_mono, hlam_lim⟩ :=
    (isCompact_closedBall (0 : Eucl m) M_lam).tendsto_subseq hlam_cb
  have hlam_in_pol : lam ∈ K.polar :=
    K.polar.isClosed.mem_of_tendsto hlam_lim (Filter.Eventually.of_forall fun j ↦ hlam_pol (φ j))
  have hlam_comp : ⟪lam, P.conC (toJoint xStar θ)⟫_ℝ = 0 :=
    tendsto_nhds_unique (hlam_lim.inner (hKproj_lim.comp hφ_mono.tendsto_atTop))
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun j ↦ (hlam_orth (φ j)).symm))
  have hv_lim : Tendsto (fun j ↦ vSeq (φ j)) atTop
      (𝓝 (-(partialFDerivX P.conC xStar θ).adjoint lam)) := by
    rw [show (fun j ↦ vSeq (φ j)) = fun j ↦
          -(partialFDerivX P.conC (xSeq (φ j + N)) θ).adjoint (lamSeq (φ j)) -
            (xSeq (φ j + N) - xStar) from funext fun _ ↦ by dsimp only [vSeq, gPen, lamSeq]; abel,
        show -(partialFDerivX P.conC xStar θ).adjoint lam =
          -(partialFDerivX P.conC xStar θ).adjoint lam - (xStar - xStar) by simp]
    exact (((continuous_partialFDerivX_adjoint hC).tendsto (xStar, θ, lam)).comp
      ((hx_sub_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds hlam_lim))).neg.sub
      ((hx_sub_lim.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds)
  have hv_in_clarke : -(partialFDerivX P.conC xStar θ).adjoint lam ∈
      partialClarkeSubdiff P.objF xStar θ :=
    mem_partialClarkeSubdiff_iff.mpr <| VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hfθ_lip xStar)
      (hx_sub_lim.comp hφ_mono.tendsto_atTop) hv_lim
      (Filter.Eventually.of_forall fun j ↦ hvSeq_mem (φ j))
  refine ⟨lam, hlam_in_pol, hlam_comp, ?_⟩
  rw [Set.mem_add]
  exact ⟨-(partialFDerivX P.conC xStar θ).adjoint lam, hv_in_clarke,
    (partialFDerivX P.conC xStar θ).adjoint lam, rfl, neg_add_cancel _⟩

/-- Smooth parametric nonlinear program (`n = 2, q = 1, m = 3, p = 0`) whose adjoint state method
output at `θ = 0` produces a vector outside the Clarke subdifferential of its identically zero
value function. -/
noncomputable def failClarkeExample : ParamNLP 2 1 3 0 where
  objF := fun z ↦ z.fst.ofLp 0 * z.fst.ofLp 1
  ineqG := fun z ↦
    (euclToFin 3).symm ![z.fst.ofLp 0, z.fst.ofLp 1 - z.snd.ofLp 0, z.fst.ofLp 1 + z.snd.ofLp 0]
  eqH := fun _ ↦ 0

/-- Primal KKT solution `x* = (-1, 0)` for `failClarkeExample` at `θ = 0`. -/
noncomputable def failClarkeXStar : EuclideanSpace ℝ (Fin 2) := (euclToFin 2).symm ![-1, 0]

/-- Dual KKT multiplier `λ* = (0, 0, 1)` for `failClarkeExample` at `θ = 0`. -/
noncomputable def failClarkeLamStar : EuclideanSpace ℝ (Fin 3) := (euclToFin 3).symm ![0, 0, 1]

private lemma failClarke_feasible_nonpos {x : Eucl 2} {θ : Eucl 1}
    (hfeas : failClarkeExample.IsFeasible x θ) : x.ofLp 0 ≤ 0 ∧ x.ofLp 1 ≤ 0 := by
  obtain ⟨hg, _⟩ := ParamNLP.isFeasible_iff.mp hfeas
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2
  simp only [failClarkeExample, toJoint_fst, toJoint_snd, euclToFin_symm_apply] at h0 h1 h2
  change x.ofLp 0 ≤ 0 at h0
  change x.ofLp 1 - θ.ofLp 0 ≤ 0 at h1
  change x.ofLp 1 + θ.ofLp 0 ≤ 0 at h2
  exact ⟨h0, by linarith⟩

/-- The optimal value function of `failClarkeExample` is identically zero on `ℝ¹`. -/
theorem failClarkeExample_valueFun_eq_zero (θ : EuclideanSpace ℝ (Fin 1)) :
    failClarkeExample.valueFun θ = 0 := by
  let x₀ : Eucl 2 := (euclToFin 2).symm ![0, -|θ.ofLp 0|]
  have hx₀_sol : x₀ ∈ failClarkeExample.primalSol θ := by
    rw [ParamNLP.mem_primalSol_iff, ParamNLP.isFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, rfl⟩, fun x' hx' ↦ ?_⟩
    · fin_cases i
      · simp [failClarkeExample, x₀]
      · simp only [failClarkeExample, x₀, toJoint_fst, toJoint_snd, euclToFin_symm_apply]
        change (-|θ.ofLp 0|) - θ.ofLp 0 ≤ 0; linarith [neg_abs_le (θ.ofLp 0)]
      · simp only [failClarkeExample, x₀, toJoint_fst, toJoint_snd, euclToFin_symm_apply]
        change (-|θ.ofLp 0|) + θ.ofLp 0 ≤ 0; linarith [le_abs_self (θ.ofLp 0)]
    · obtain ⟨h0, h1⟩ := failClarke_feasible_nonpos (ParamNLP.mem_feasibleSet_iff.mp hx')
      rw [show failClarkeExample.objF (toJoint x₀ θ) = 0 by simp [failClarkeExample, x₀]]
      change 0 ≤ x'.ofLp 0 * x'.ofLp 1
      exact mul_nonneg_of_nonpos_of_nonpos h0 h1
  rw [failClarkeExample.valueFun_eq_of_mem_primalSol hx₀_sol]
  simp [failClarkeExample, x₀]

private lemma partialGradX_failClarke_ineqG (x : Eucl 2) (θ : Eucl 1) (i : Fin 3) :
    partialGradX (fun z ↦ (failClarkeExample.ineqG z).ofLp i) x θ =
      EuclideanSpace.single (if i = 0 then (0 : Fin 2) else 1) (1 : ℝ) := by
  rw [partialGradX_def]
  fin_cases i <;> dsimp
  · refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [show (fun x' : Eucl 2 ↦ (failClarkeExample.ineqG (toJoint x' θ)).ofLp 0) =
        InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 0 (1 : ℝ)) from by
      funext x'; simp [failClarkeExample, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left]]
    exact (InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 0 (1 : ℝ))).hasFDerivAt
  · refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [show (fun x' : Eucl 2 ↦ (failClarkeExample.ineqG (toJoint x' θ)).ofLp 1) =
        fun x' ↦ InnerProductSpace.toDual ℝ (Eucl 2)
          (EuclideanSpace.single 1 (1 : ℝ)) x' - θ.ofLp 0 from by
      funext x'; simp [failClarkeExample, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left]]
    simpa using ((InnerProductSpace.toDual ℝ (Eucl 2)
      (EuclideanSpace.single 1 (1 : ℝ))).hasFDerivAt (x := x)).sub_const (θ.ofLp 0)
  · refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [show (fun x' : Eucl 2 ↦ (failClarkeExample.ineqG (toJoint x' θ)).ofLp 2) =
        fun x' ↦ InnerProductSpace.toDual ℝ (Eucl 2)
          (EuclideanSpace.single 1 (1 : ℝ)) x' + θ.ofLp 0 from by
      funext x'; simp [failClarkeExample, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left]]
    simpa using ((InnerProductSpace.toDual ℝ (Eucl 2)
      (EuclideanSpace.single 1 (1 : ℝ))).hasFDerivAt (x := x)).add_const (θ.ofLp 0)

/-- MFCQ holds at every feasible point `(x, θ)` of `failClarkeExample`. -/
theorem failClarkeExample_hasMFCQ (θ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2))
    (hfeas : failClarkeExample.IsFeasible x θ) :
    failClarkeExample.HasMFCQ x θ := by
  rw [ParamNLP.hasMFCQ_iff]
  refine ⟨hfeas, fun lam mu hlam_act hsum ↦ ?_⟩
  have hmu0 : mu = 0 := by ext j; exact Fin.elim0 j
  rw [hmu0, map_zero, add_zero, Fin.sum_univ_three] at hsum
  simp only [partialGradX_failClarke_ineqG, ↓reduceIte, Fin.reduceEq] at hsum
  classical
  set a0 : ℝ := if (0 : Fin 3) ∈ failClarkeExample.activeSet x θ then lam.ofLp 0 else 0
  set a1 : ℝ := if (1 : Fin 3) ∈ failClarkeExample.activeSet x θ then lam.ofLp 1 else 0
  set a2 : ℝ := if (2 : Fin 3) ∈ failClarkeExample.activeSet x θ then lam.ofLp 2 else 0
  have ha1_nn : 0 ≤ a1 := by
    dsimp [a1]; split_ifs with h1 <;> [exact hlam_act 1 h1; exact le_rfl]
  have ha2_nn : 0 ≤ a2 := by
    dsimp [a2]; split_ifs with h2 <;> [exact hlam_act 2 h2; exact le_rfl]
  have hsum_eq : a0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      a1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
      a2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := by
    simpa only [a0, a1, a2, ite_smul, zero_smul] using hsum
  have hc0 : a0 = 0 := by
    have h := congrArg (fun w : Eucl 2 ↦ w.ofLp 0) hsum_eq; simpa using h
  have hc1 : a1 + a2 = 0 := by
    have h := congrArg (fun w : Eucl 2 ↦ w.ofLp 1) hsum_eq; simpa using h
  refine ⟨hmu0, fun i hi ↦ ?_⟩
  fin_cases i <;> dsimp at hi ⊢
  · have h0' : a0 = lam.ofLp 0 := by simp only [a0, hi, ↓reduceIte]
    linarith
  · have h1' : a1 = lam.ofLp 1 := by simp only [a1, hi, ↓reduceIte]
    have h1_nn : 0 ≤ lam.ofLp 1 := hlam_act 1 hi
    linarith
  · have h2' : a2 = lam.ofLp 2 := by simp only [a2, hi, ↓reduceIte]
    have h2_nn : 0 ≤ lam.ofLp 2 := hlam_act 2 hi
    linarith

/-- `(failClarkeXStar, failClarkeLamStar, 0)` is a primal-dual KKT solution of `failClarkeExample`
at `θ = 0`. -/
theorem failClarkeExample_mem_primalDualSol :
    (failClarkeXStar, failClarkeLamStar, (0 : EuclideanSpace ℝ (Fin 0))) ∈
      failClarkeExample.primalDualSol 0 := by
  rw [ParamNLP.mem_primalDualSol_iff]
  have hfeas : failClarkeExample.IsFeasible failClarkeXStar 0 := by
    rw [ParamNLP.isFeasible_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [failClarkeExample, failClarkeXStar], rfl⟩
  have hsol : failClarkeXStar ∈ failClarkeExample.primalSol 0 := by
    rw [ParamNLP.mem_primalSol_iff]
    refine ⟨hfeas, fun x' hx' ↦ ?_⟩
    obtain ⟨h0, h1⟩ := failClarke_feasible_nonpos (ParamNLP.mem_feasibleSet_iff.mp hx')
    rw [show failClarkeExample.objF (toJoint failClarkeXStar 0) = 0 by
      simp [failClarkeExample, failClarkeXStar]]
    change 0 ≤ x'.ofLp 0 * x'.ofLp 1
    exact mul_nonneg_of_nonpos_of_nonpos h0 h1
  have hlam_nn : ∀ i : Fin 3, 0 ≤ failClarkeLamStar.ofLp i := fun i ↦ by
    fin_cases i <;> simp [failClarkeLamStar]
  have hcomp : ⟪failClarkeExample.ineqG (toJoint failClarkeXStar 0), failClarkeLamStar⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [failClarkeExample, failClarkeXStar, failClarkeLamStar]
  have hgradF : partialGradX failClarkeExample.objF failClarkeXStar 0 =
      -EuclideanSpace.single 1 (1 : ℝ) := by
    rw [partialGradX_def]
    let l0 : Eucl 2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 0 1)
    let l1 : Eucl 2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 1 1)
    rw [show (fun x' : Eucl 2 ↦ failClarkeExample.objF (toJoint x' 0)) = fun x' ↦ l0 x' * l1 x' from
      by funext x'; simp [failClarkeExample, l0, l1, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left]]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [show InnerProductSpace.toDual ℝ (Eucl 2) (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        l0 failClarkeXStar • l1 + l1 failClarkeXStar • l0 from by
      ext d; simp [l0, l1, failClarkeXStar, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left]]
    exact l0.hasFDerivAt.mul l1.hasFDerivAt
  have hadjG : (partialFDerivX failClarkeExample.ineqG failClarkeXStar 0).adjoint
      failClarkeLamStar = EuclideanSpace.single 1 (1 : ℝ) := by
    let Lg : Eucl 2 →L[ℝ] Eucl 3 := (euclToFin 3).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![
        InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 0 (1 : ℝ)),
        InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 1 (1 : ℝ)),
        InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 1 (1 : ℝ))])
    have hfG : partialFDerivX failClarkeExample.ineqG failClarkeXStar 0 = Lg := by
      rw [partialFDerivX_def, show (fun x' : Eucl 2 ↦ failClarkeExample.ineqG (toJoint x' 0)) = Lg
        from by funext x'; ext i; fin_cases i <;>
          simp [failClarkeExample, Lg, InnerProductSpace.toDual_apply_apply,
            EuclideanSpace.inner_single_left]]
      exact Lg.fderiv
    rw [hfG]; apply ext_inner_right ℝ; intro d
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_three]
    simp [Lg, failClarkeLamStar, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  refine ⟨hsol, hlam_nn, hcomp, ?_⟩
  rw [hgradF, hadjG, map_zero, neg_add_cancel, add_zero]

/-- At `(failClarkeXStar, failClarkeLamStar, 0)` and `θ = 0`, the adjoint state map evaluates to
`1 ∈ ℝ¹` (`EuclideanSpace.single 0 1`). -/
theorem failClarkeExample_asmMap_eq :
    failClarkeExample.asmMap failClarkeXStar failClarkeLamStar 0 0 =
      EuclideanSpace.single 0 (1 : ℝ) := by
  rw [ParamNLP.asmMap_def]
  have hgradθ : partialGradTheta failClarkeExample.objF failClarkeXStar 0 = 0 := by
    rw [partialGradTheta_def, show (fun θ' : Eucl 1 ↦
        failClarkeExample.objF (toJoint failClarkeXStar θ')) = fun _ ↦ 0 from by
      funext θ'; simp [failClarkeExample, failClarkeXStar]]
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by simpa using hasFDerivAt_const (0 : ℝ) (0 : Eucl 1))).gradient
  have hadjθ : (partialFDerivTheta failClarkeExample.ineqG failClarkeXStar 0).adjoint
      failClarkeLamStar = EuclideanSpace.single 0 (1 : ℝ) := by
    let vθ : Eucl 3 := (euclToFin 3).symm ![0, -1, 1]
    let cθ : Eucl 3 := (euclToFin 3).symm ![-1, 0, 0]
    let Lθ : Eucl 1 →L[ℝ] Eucl 3 :=
      (InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))).smulRight vθ
    have hfGθ : partialFDerivTheta failClarkeExample.ineqG failClarkeXStar 0 = Lθ := by
      rw [partialFDerivTheta_def, show (fun θ' : Eucl 1 ↦
          failClarkeExample.ineqG (toJoint failClarkeXStar θ')) = fun θ' ↦ cθ + Lθ θ' from by
        funext θ'; ext i; fin_cases i <;>
          simp [failClarkeExample, failClarkeXStar, cθ, Lθ, vθ,
            InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]]
      exact (Lθ.hasFDerivAt.const_add cθ).fderiv
    rw [hfGθ]; apply ext_inner_right ℝ; intro d
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_three]
    simp [Lθ, vθ, failClarkeLamStar, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  rw [hgradθ, hadjθ, map_zero, zero_add, add_zero]

/-- The Clarke subdifferential of `failClarkeExample.valueFun` is `{0}` everywhere, so the adjoint
state output `EuclideanSpace.single 0 1 ∈ failClarkeExample.asmOutputSet 0` does not belong to
`VariationalAnalysis.clarkeGradSubdiff failClarkeExample.valueFun 0`. -/
theorem failClarkeExample_asmOutput_not_mem_clarkeGradSubdiff :
    VariationalAnalysis.clarkeGradSubdiff failClarkeExample.valueFun 0 = {0} ∧
    EuclideanSpace.single 0 (1 : ℝ) ∈ failClarkeExample.asmOutputSet 0 ∧
    EuclideanSpace.single 0 (1 : ℝ) ∉
      VariationalAnalysis.clarkeGradSubdiff failClarkeExample.valueFun 0 := by
  have hclarke : VariationalAnalysis.clarkeGradSubdiff failClarkeExample.valueFun 0 = {0} := by
    rw [show failClarkeExample.valueFun = fun _ ↦ (0 : ℝ) from
      funext failClarkeExample_valueFun_eq_zero]
    exact VariationalAnalysis.clarkeGradSubdiff_const 0 0
  refine ⟨hclarke, ?_, ?_⟩
  · rw [ParamNLP.mem_asmOutputSet_iff]
    exact ⟨failClarkeXStar, failClarkeLamStar, 0, failClarkeExample_mem_primalDualSol,
      failClarkeExample_asmMap_eq.symm⟩
  · rw [hclarke, Set.mem_singleton_iff]
    intro h0
    have hc := congrArg (fun w : Eucl 1 ↦ w.ofLp 0) h0
    simp at hc

end ClarkeKKTAndFailClarke

end Papers.arxiv_2603_26503
