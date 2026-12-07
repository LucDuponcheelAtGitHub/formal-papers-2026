module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.Consistency

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local Quadratic Criterion, Centered Decomposition, and C^3 Taylor Bounds

Local quadratic LAN criterion `Q_n`, exact centered empirical-plus-KL likelihood decomposition,
coercivity of positive definite information matrices, and uniform `C^1`, `C^2`, and `C^3` Taylor
bounds around `(0, θ_0)` for Poisson Makeham models.

## Main declarations

* `Papers.arxiv_2610_03685.lanQuad`: quadratic LAN criterion
  `Q_n(w) = ⟪w, S_n⟫ - (1 / 2) ⟪w, I w⟫`.
* `Papers.arxiv_2610_03685.logLik_sub_null_eq`: exact centered empirical-plus-KL decomposition
  of `ℓ_n(κ, θ) - ℓ_n(0, θ_0)`.
* `Papers.arxiv_2610_03685.exists_pos_mul_norm_sq_le_inner_of_posDef`: coercivity of positive
  definite quadratic forms on `EuclideanSpace ℝ (Fin k)`.
* `Papers.arxiv_2610_03685.exists_local_taylor_bounds`: uniform `C^1`/`C^2`/`C^3` ball bounds
  around `(0, θ_0)`.

## Source correspondence

* Appendix B.1 in `main.tex`
  (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 1. Quadratic LAN Criterion and Exact Centered Decomposition -/

section CenteredAndQuadratic

variable {m p : ℕ}

/-- Local asymptotic normality quadratic approximation `Q_n(w) = ⟪w, S_n⟫ - (1 / 2) ⟪w, I w⟫`
(`app:lan`). -/
def lanQuad (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  ⟪w, normScore M n d⟫ -
    (1 / 2) * ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) w⟫

theorem lanQuad_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) :
    lanQuad M n d w =
      ⟪w, normScore M n d⟫ -
        (1 / 2) * ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) w⟫ := by
  unfold lanQuad; rfl

theorem lanQuad_consVec (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (u : ℝ)
    (t : EuclideanSpace ℝ (Fin p)) :
    lanQuad M n d (consVec u t) =
      u * normScore M n d 0 + ⟪t, tailVec (normScore M n d)⟫ -
        (1 / 2) * (u ^ 2 * infoKappaKappa M + 2 * u * ⟪infoThetaKappa M, t⟫ +
          ⟪t, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) t⟫) := by
  rw [lanQuad_def, fisherInfoMatrix_quadraticForm_block]
  have hlin : ⟪consVec u t, normScore M n d⟫ =
      u * normScore M n d 0 + ⟪t, tailVec (normScore M n d)⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      consVec_zero, consVec_succ, tailVec_apply]
    ring
  rw [hlin]

/-- Exact centered decomposition of `ℓ_n(κ, θ) - ℓ_n(0, θ_0)` into centered Poisson residuals
multiplying `log((κ + h_i(θ)) / h_i(θ_0))` plus `n * ℓ_∞(κ, θ)`. -/
theorem logLik_sub_null_eq (M : MakehamModel m p) {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hh0 : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hμ : ∀ i : Fin m, 0 < totalHazard M κ θ i) (d : Fin m → ℕ) :
    logLik M n κ θ d - logLik M n 0 M.theta0 d =
      ∑ i : Fin m, ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
        Real.log (totalHazard M κ θ i / M.h i M.theta0) +
      (n : ℝ) * limitLogLik M κ θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [logLik_def, logLik_def, limitLogLik_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [totalHazard_zero, Real.log_div (hμ i).ne' (hh0 i).ne']
  ring

/-- Coercivity of any positive-definite symmetric matrix on `EuclideanSpace ℝ (Fin k)`:
there exists `c > 0` such that `c * ‖v‖ ^ 2 ≤ ⟪v, A v⟫` for all `v`. -/
theorem exists_pos_mul_norm_sq_le_inner_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin k),
      c * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 i
    simp [hv0]
  | succ k' =>
    let S : Set (EuclideanSpace ℝ (Fin (k' + 1))) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have he0 : EuclideanSpace.single (0 : Fin (k' + 1)) (1 : ℝ) ∈ S := by
      simp [S]
    have hS_ne : S.Nonempty := ⟨_, he0⟩
    let q : EuclideanSpace ℝ (Fin (k' + 1)) → ℝ :=
      fun v ↦ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫
    have hq_cont : Continuous q :=
      continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous)
    obtain ⟨u, huS, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [S] using huS
    have hu_ne : u.ofLp ≠ 0 := by
      intro h0
      have hu0 : u = 0 := by ext j; exact congrFun h0 j
      rw [hu0, norm_zero] at hu_norm
      linarith
    have hq_pos : 0 < q u := by
      rw [Matrix.posDef_iff_dotProduct_mulVec] at hA
      have h1 := hA.2 (x := u.ofLp) hu_ne
      rw [star_trivial] at h1
      have heq : u.ofLp ⬝ᵥ A.mulVec u.ofLp = q u := by
        simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rwa [heq] at h1
    refine ⟨q u, hq_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv, q]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin (k' + 1)) := (‖v‖⁻¹) • v
      have hwS : w ∈ S := by
        simp [S, w, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hvw : v = ‖v‖ • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hvn.ne']
      have hscale : q v = ‖v‖ ^ 2 * q w := by
        conv_lhs => rw [hvw]
        simp only [q, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      change q u * ‖v‖ ^ 2 ≤ q v
      rw [hscale]
      have hle := hu_min hwS
      calc q u * ‖v‖ ^ 2 = ‖v‖ ^ 2 * q u := mul_comm _ _
        _ ≤ ‖v‖ ^ 2 * q w := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

end CenteredAndQuadratic

/-! ### 2. Local C^2 and C^3 Taylor Bounds Around `(0, θ_0)` -/

section TaylorBounds

variable {m p : ℕ}

private def tailCLM (p : ℕ) : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := tailVec
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }

private lemma norm_tailVec_le (v : EuclideanSpace ℝ (Fin (p + 1))) :
    ‖tailVec v‖ ≤ ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (tailVec v)), ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, tailVec_apply]
  rw [Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma norm_zero_coord_le (v : EuclideanSpace ℝ (Fin (p + 1))) :
    |v 0| ≤ ‖v‖ := by
  have h1 : |v 0| = ‖v 0‖ := (Real.norm_eq_abs _).symm
  rw [h1]
  exact PiLp.norm_apply_le v 0

private def totalHazardLift (M : MakehamModel m p) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  v 0 + M.h i (M.theta0 + tailVec v)

private def logRatioLift (M : MakehamModel m p) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  Real.log (totalHazardLift M i v / M.h i M.theta0)

private def limitLogLikLift (M : MakehamModel m p) (v : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  limitLogLik M (v 0) (M.theta0 + tailVec v)

private lemma norm_iteratedFDerivWithin_ray_le {k : ℕ} (hk1 : 1 ≤ k)
    (v : EuclideanSpace ℝ (Fin (p + 1))) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ‖iteratedFDerivWithin ℝ k (fun s : ℝ ↦ s • v) (Set.Icc 0 1) t‖ ≤ ‖v‖ ^ k := by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have hs_smooth : ContDiffAt ℝ k (fun s : ℝ ↦ s • v) t :=
    (contDiff_id.smul contDiff_const).contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hs_smooth ht]
  rcases eq_or_lt_of_le hk1 with rfl | hgt
  · have h1 : iteratedDeriv 1 (fun s : ℝ ↦ s • v) t = v := by
      rw [iteratedDeriv_one]
      exact (((hasDerivAt_id' t).smul_const v).congr_deriv (one_smul _ _)).deriv
    rw [h1, pow_one]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have h1 : deriv (fun s : ℝ ↦ s • v) = fun _ : ℝ ↦ v :=
      funext fun s ↦ (((hasDerivAt_id' s).smul_const v).congr_deriv (one_smul _ _)).deriv
    have hzero (n : ℕ) (x : ℝ) :
        iteratedDeriv n (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (p + 1)))) x = 0 := by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
        have hfun :
            iteratedDeriv n (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (p + 1)))) = fun _ ↦ 0 :=
          funext fun y ↦ ih y
        rw [iteratedDeriv_succ, hfun, deriv_const]
    have h2 : iteratedDeriv (k' + 2) (fun s : ℝ ↦ s • v) t = 0 := by
      rw [show k' + 2 = (k' + 1) + 1 from rfl, iteratedDeriv_succ', h1]
      have hc : deriv (fun _ : ℝ ↦ v) = fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (p + 1))) :=
        funext fun s ↦ deriv_const s v
      rw [iteratedDeriv_succ', hc]
      exact hzero k' t
    rw [h2, norm_zero]
    positivity

/-- Uniform local `C^1`, `C^2`, and `C^3` Taylor bounds on `totalHazard`,
`log((κ + h_i(θ)) / h_i(θ_0))`, and `limitLogLik` around `(0, θ_0)`. -/
theorem exists_local_taylor_bounds (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U) :
    ∃ r₀ C₁ C₂ C₃ : ℝ, 0 < r₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ i : Fin m, ∀ v : EuclideanSpace ℝ (Fin (p + 1)), ‖v‖ ≤ r₀ →
        0 < totalHazard M (v 0) (M.theta0 + tailVec v) i) ∧
      (∀ i : Fin m, ∀ v : EuclideanSpace ℝ (Fin (p + 1)), ‖v‖ ≤ r₀ →
        |Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0)| ≤
          C₁ * ‖v‖) ∧
      (∀ i : Fin m, ∀ v : EuclideanSpace ℝ (Fin (p + 1)), ‖v‖ ≤ r₀ →
        |Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0) -
          ⟪scoreBasis M i, v⟫ / M.h i M.theta0| ≤ C₂ * ‖v‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin (p + 1)), ‖v‖ ≤ r₀ →
        |limitLogLik M (v 0) (M.theta0 + tailVec v) +
          (1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫| ≤
          C₃ * ‖v‖ ^ 3) := by
  obtain ⟨U, hU_nhds, hU_cont⟩ := hcont
  obtain ⟨U₀, hU₀_sub, hU₀_open, hθ₀_U₀⟩ := mem_nhds_iff.mp hU_nhds
  let U₁ : Set (EuclideanSpace ℝ (Fin p)) :=
    U₀ ∩ ⋂ i : Fin m, (U₀ ∩ {θ | M.h i M.theta0 / 2 < M.h i θ})
  have hU₁_open : IsOpen U₁ := by
    refine hU₀_open.inter (isOpen_iInter_of_finite fun i ↦ ?_)
    exact ((hU_cont i).mono hU₀_sub).continuousOn.isOpen_inter_preimage hU₀_open isOpen_Ioi
  have hθ₀_U₁ : M.theta0 ∈ U₁ := by
    refine ⟨hθ₀_U₀, Set.mem_iInter.mpr fun i ↦ ⟨hθ₀_U₀, ?_⟩⟩
    exact half_lt_self (hh_pos i)
  obtain ⟨rθ, hrθ_pos, hrθ_ball⟩ := Metric.isOpen_iff.mp hU₁_open M.theta0 hθ₀_U₁
  let rκ : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ.inf' hne fun i : Fin m ↦ M.h i M.theta0) / 4 else 1
  have hrκ_pos : 0 < rκ := by
    by_cases hne : (Finset.univ : Finset (Fin m)).Nonempty
    · simp only [rκ, hne, ↓reduceDIte]
      have hmin : 0 < Finset.univ.inf' hne fun i : Fin m ↦ M.h i M.theta0 :=
        (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hh_pos i
      linarith
    · simp [rκ, hne]
  let r₀ : ℝ := min (rθ / 2) rκ
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) hrκ_pos
  let W : Set (EuclideanSpace ℝ (Fin (p + 1))) := Metric.ball 0 (3 * r₀ / 2)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hW_uniq : UniqueDiffOn ℝ W := hW_open.uniqueDiffOn
  have hW_maps : ∀ v ∈ W, M.theta0 + tailVec v ∈ U₁ := by
    intro v hv
    refine hrθ_ball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hv' : ‖v‖ < 3 * r₀ / 2 := by simpa [W, Metric.mem_ball, dist_zero_right] using hv
    have hr₀_le : r₀ ≤ rθ / 2 := min_le_left _ _
    exact (norm_tailVec_le v).trans_lt (hv'.trans_le (by linarith))
  have hW_pos : ∀ i : Fin m, ∀ v ∈ W, M.h i M.theta0 / 8 < totalHazardLift M i v := by
    intro i v hv
    have hv' : ‖v‖ < 3 * r₀ / 2 := by simpa [W, Metric.mem_ball, dist_zero_right] using hv
    have hmemU₁ := hW_maps v hv
    have hh_low : M.h i M.theta0 / 2 < M.h i (M.theta0 + tailVec v) :=
      (Set.mem_iInter.mp hmemU₁.2 i).2
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hrκ_eq : rκ = (Finset.univ.inf' hne fun j : Fin m ↦ M.h j M.theta0) / 4 := by
      simp [rκ, hne]
    have hinf_le : Finset.univ.inf' hne (fun j : Fin m ↦ M.h j M.theta0) ≤ M.h i M.theta0 :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hr₀_le : r₀ ≤ M.h i M.theta0 / 4 := (min_le_right _ _).trans (by linarith [hrκ_eq])
    have hv0 : |v 0| < 3 * (M.h i M.theta0 / 4) / 2 :=
      (norm_zero_coord_le v).trans_lt (hv'.trans_le (by linarith))
    have hneg : -(3 * M.h i M.theta0 / 8) < v 0 := by
      have hle : -(3 * (M.h i M.theta0 / 4) / 2) < v 0 := (abs_lt.mp hv0).1
      linarith
    dsimp only [totalHazardLift]
    linarith [hh_low, hneg]
  have hW_pos' : ∀ i : Fin m, ∀ v ∈ W, 0 < totalHazardLift M i v := fun i v hv ↦
    lt_trans (div_pos (hh_pos i) (by norm_num)) (hW_pos i v hv)
  let p0 : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (p + 1) ↦ ℝ) 0
  have hshift_cont :
      ContDiff ℝ 3 (fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ M.theta0 + tailVec v) :=
    contDiff_const.add (tailCLM p).contDiff
  have hhaz_cont (i : Fin m) : ContDiffOn ℝ 3 (totalHazardLift M i) W := by
    have h1 :
        ContDiffOn ℝ 3 (fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ M.h i (M.theta0 + tailVec v))
          W := (hU_cont i).comp hshift_cont.contDiffOn fun v hv ↦ hU₀_sub (hW_maps v hv).1
    exact p0.contDiff.contDiffOn.add h1
  have hlog_cont (i : Fin m) : ContDiffOn ℝ 3 (logRatioLift M i) W := by
    refine ((hhaz_cont i).div_const (M.h i M.theta0)).log fun v hv ↦ ?_
    exact (div_pos (hW_pos' i v hv) (hh_pos i)).ne'
  have hlim_cont : ContDiffOn ℝ 3 (limitLogLikLift M) W := by
    have hsum : limitLogLikLift M = fun v ↦ ∑ i : Fin m, M.eBar i *
        (M.h i M.theta0 * logRatioLift M i v - (totalHazardLift M i v - M.h i M.theta0)) := by
      ext v
      simp only [limitLogLikLift, limitLogLik_def, logRatioLift, totalHazardLift, totalHazard_def]
    rw [hsum]
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact contDiffOn_const.mul ((contDiffOn_const.mul (hlog_cont i)).sub
      ((hhaz_cont i).sub contDiffOn_const))
  let K : Set (EuclideanSpace ℝ (Fin (p + 1))) := Metric.closedBall 0 r₀
  have hK_comp : IsCompact K := isCompact_closedBall 0 r₀
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hK_sub : K ⊆ W := fun v hv ↦ by
    have h1 : ‖v‖ ≤ r₀ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
    simpa [W, Metric.mem_ball, dist_zero_right] using h1.trans_lt (by linarith)
  have hex_bound2 (i : Fin m) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 2, ∀ v ∈ K,
      ‖iteratedFDerivWithin ℝ k (logRatioLift M i) W v‖ ≤ B := by
    have hb (k : ℕ) (hk : k ≤ 2) : ∃ B : ℝ, ∀ v ∈ K,
        ‖iteratedFDerivWithin ℝ k (logRatioLift M i) W v‖ ≤ B := by
      have hcont_k : ContinuousOn (fun v ↦ ‖iteratedFDerivWithin ℝ k (logRatioLift M i) W v‖) K :=
        ((hlog_cont i).continuousOn_iteratedFDerivWithin
          (by exact_mod_cast hk.trans (by omega : 2 ≤ 3)) hW_uniq).norm.mono hK_sub
      obtain ⟨v₀, _, hv₀⟩ := hK_comp.exists_isMaxOn hK_ne hcont_k
      exact ⟨‖iteratedFDerivWithin ℝ k (logRatioLift M i) W v₀‖, fun v hv ↦ hv₀ hv⟩
    obtain ⟨B0, hB0⟩ := hb 0 (by omega)
    obtain ⟨B1, hB1⟩ := hb 1 (by omega)
    obtain ⟨B2, hB2⟩ := hb 2 (by omega)
    refine ⟨max 0 (max B0 (max B1 B2)), le_max_left _ _, fun k hk v hv ↦ ?_⟩
    interval_cases k
    · exact (hB0 v hv).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB1 v hv).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hB2 v hv).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  choose B_log hB_log_nn hB_log using hex_bound2
  let C₂ : ℝ := 2 * (∑ i : Fin m, B_log i) + 1
  have hC₂_pos : 0 < C₂ := by
    have hsum : 0 ≤ ∑ i : Fin m, B_log i := Finset.sum_nonneg fun i _ ↦ hB_log_nn i
    dsimp only [C₂]; linarith
  let C₁ : ℝ := (∑ i : Fin m, ‖scoreBasis M i‖ / M.h i M.theta0) + C₂ * r₀ + 1
  have hC₁_pos : 0 < C₁ := by
    have hsum : 0 ≤ ∑ i : Fin m, ‖scoreBasis M i‖ / M.h i M.theta0 :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (hh_pos i).le
    dsimp only [C₁]; nlinarith [hC₂_pos, hr₀_pos]
  have hex_bound3 : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 3, ∀ v ∈ K,
      ‖iteratedFDerivWithin ℝ k (limitLogLikLift M) W v‖ ≤ B := by
    have hb (k : ℕ) (hk : k ≤ 3) : ∃ B : ℝ, ∀ v ∈ K,
        ‖iteratedFDerivWithin ℝ k (limitLogLikLift M) W v‖ ≤ B := by
      have hcont_k :
          ContinuousOn (fun v ↦ ‖iteratedFDerivWithin ℝ k (limitLogLikLift M) W v‖) K :=
        (hlim_cont.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hW_uniq).norm.mono
          hK_sub
      obtain ⟨v₀, _, hv₀⟩ := hK_comp.exists_isMaxOn hK_ne hcont_k
      exact ⟨‖iteratedFDerivWithin ℝ k (limitLogLikLift M) W v₀‖, fun v hv ↦ hv₀ hv⟩
    obtain ⟨B0, hB0⟩ := hb 0 (by omega)
    obtain ⟨B1, hB1⟩ := hb 1 (by omega)
    obtain ⟨B2, hB2⟩ := hb 2 (by omega)
    obtain ⟨B3, hB3⟩ := hb 3 (by omega)
    refine ⟨max 0 (max B0 (max B1 (max B2 B3))), le_max_left _ _, fun k hk v hv ↦ ?_⟩
    interval_cases k
    · exact (hB0 v hv).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB1 v hv).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hB2 v hv).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (hB3 v hv).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨B₃, hB₃_nn, hB₃⟩ := hex_bound3
  let C₃ : ℝ := 3 * B₃ + 1
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; linarith [hB₃_nn]
  have hC₂_bound : ∀ i : Fin m, ∀ v : EuclideanSpace ℝ (Fin (p + 1)), ‖v‖ ≤ r₀ →
      |logRatioLift M i v - ⟪scoreBasis M i, v⟫ / M.h i M.theta0| ≤ C₂ * ‖v‖ ^ 2 := by
    intro i v hv
    let γ : ℝ → EuclideanSpace ℝ (Fin (p + 1)) := fun s ↦ s • v
    have hγ_mapsK : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ K := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖s • v‖ = |s| * ‖v‖ := norm_smul _ _
        _ = s * ‖v‖ := by rw [abs_of_nonneg hs.1]
        _ ≤ 1 * r₀ := mul_le_mul hs.2 hv (norm_nonneg v) zero_le_one
        _ = r₀ := one_mul r₀
    have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) W := fun s hs ↦ hK_sub (hγ_mapsK s hs)
    have hγ_cont : ContDiffOn ℝ 3 γ (Set.Icc 0 1) := (contDiff_id.smul contDiff_const).contDiffOn
    let ψ : ℝ → ℝ := logRatioLift M i ∘ γ
    have hψ_cont : ContDiffOn ℝ 2 ψ (Set.Icc 0 1) :=
      ((hlog_cont i).of_le (by norm_num)).comp (hγ_cont.of_le (by norm_num)) hγ_maps
    have hψ_deriv_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin 2 ψ (Set.Icc 0 1) y‖ ≤ 2 * B_log i * ‖v‖ ^ 2 := by
      intro y hy
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      have hcomp := norm_iteratedFDerivWithin_comp_le ((hlog_cont i).of_le (by norm_num))
        (hγ_cont.of_le (by norm_num)) le_rfl hW_uniq
        (uniqueDiffOn_Icc zero_lt_one) hγ_maps hy
        (fun k hk ↦ hB_log i k hk (γ y) (hγ_mapsK y hy))
        (fun k hk1 _ ↦ norm_iteratedFDerivWithin_ray_le hk1 v y hy)
      simpa [Nat.factorial] using hcomp
    have htay := taylor_mean_remainder_bound (n := 1) hψ_cont
      (Set.right_mem_Icc.mpr zero_le_one) hψ_deriv_bound
    have htv0_log : tailVec (γ 0) = 0 := by ext j; simp [γ]
    have hγ0_0 : (γ 0) 0 = 0 := by simp [γ]
    have hψ0 : ψ 0 = 0 := by
      change logRatioLift M i (γ 0) = 0
      dsimp only [logRatioLift, totalHazardLift]
      rw [htv0_log, hγ0_0, zero_add, add_zero, div_self (hh_pos i).ne', Real.log_one]
    have hdh0 : HasDerivAt (fun s : ℝ ↦ totalHazardLift M i (γ s)) ⟪scoreBasis M i, v⟫ 0 := by
      have h0_diff : DifferentiableAt ℝ (M.h i) M.theta0 :=
        (((hU_cont i).mono hU₀_sub).differentiableOn (by norm_num) M.theta0
          hθ₀_U₀).differentiableAt (hU₀_open.mem_nhds hθ₀_U₀)
      have hgrad_base : HasGradientAt (M.h i) (gradH M i) M.theta0 := by
        rw [gradH_def]
        exact h0_diff.hasGradientAt
      have h0eq : M.theta0 + (0 : ℝ) • tailVec v = M.theta0 := by rw [zero_smul, add_zero]
      have hgrad : HasFDerivAt (M.h i)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (gradH M i))
          (M.theta0 + (0 : ℝ) • tailVec v) := by
        rw [h0eq]; exact hgrad_base.hasFDerivAt
      have h0 : HasDerivAt (fun s : ℝ ↦ s * v 0) (v 0) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).congr_deriv (one_mul _)
      have htail : HasDerivAt (fun s : ℝ ↦ M.theta0 + s • tailVec v) (tailVec v) 0 := by
        refine ((hasDerivAt_const (0 : ℝ) M.theta0).fun_add
          ((hasDerivAt_id' (0 : ℝ)).smul_const (tailVec v))).congr_deriv ?_
        simp
      have hcomp := hgrad.comp_hasDerivAt (0 : ℝ) htail
      have heq : (fun s : ℝ ↦ totalHazardLift M i (γ s)) =
          fun s ↦ s * v 0 + M.h i (M.theta0 + s • tailVec v) := by
        ext s
        have htv : tailVec (γ s) = s • tailVec v := by ext j; simp [γ]
        change (s • v) 0 + M.h i (M.theta0 + tailVec (γ s)) = _
        rw [htv, PiLp.smul_apply, smul_eq_mul]
      rw [heq]
      refine (h0.fun_add hcomp).congr_deriv ?_
      rw [InnerProductSpace.toDual_apply_apply, inner_scoreBasis_eq]
    have hdψ0 : HasDerivAt ψ (⟪scoreBasis M i, v⟫ / M.h i M.theta0) 0 := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ totalHazardLift M i (γ s) / M.h i M.theta0)
          (⟪scoreBasis M i, v⟫ / M.h i M.theta0) 0 := hdh0.div_const (M.h i M.theta0)
      have hμ0 : totalHazardLift M i (γ 0) = M.h i M.theta0 := by
        dsimp only [totalHazardLift]
        rw [htv0_log, hγ0_0, zero_add, add_zero]
      have hnonzero : totalHazardLift M i (γ 0) / M.h i M.theta0 ≠ 0 := by
        rw [hμ0, div_self (hh_pos i).ne']; exact one_ne_zero
      have hlog := (Real.hasDerivAt_log hnonzero).comp (0 : ℝ) hdiv
      refine hlog.congr_deriv ?_
      rw [hμ0, div_self (hh_pos i).ne', inv_one, one_mul]
    have htay_eval : taylorWithinEval ψ 1 (Set.Icc 0 1) 0 1 =
        ⟪scoreBasis M i, v⟫ / M.h i M.theta0 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      have hderiv1 : iteratedDerivWithin 1 ψ (Set.Icc 0 1) 0 =
          ⟪scoreBasis M i, v⟫ / M.h i M.theta0 := by
        rw [iteratedDerivWithin_one]
        exact hdψ0.hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
      simp [hψ0, hderiv1]
    rw [htay_eval] at htay
    have hrem2 : |logRatioLift M i v - ⟪scoreBasis M i, v⟫ / M.h i M.theta0| ≤
        (2 * B_log i) * ‖v‖ ^ 2 := by
      simpa [ψ, γ, Real.norm_eq_abs] using htay
    have h1 : 2 * B_log i ≤ C₂ := by
      have hle := Finset.single_le_sum (f := B_log) (fun j _ ↦ hB_log_nn j) (Finset.mem_univ i)
      dsimp only [C₂]; linarith
    exact hrem2.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  refine ⟨r₀, C₁, C₂, C₃, hr₀_pos, hC₁_pos, hC₂_pos, hC₃_pos, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    have hvK : v ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
    rw [totalHazard_def]
    exact hW_pos' i v (hK_sub hvK)
  · intro i v hv
    have hrem := hC₂_bound i v hv
    have hlin : |⟪scoreBasis M i, v⟫ / M.h i M.theta0| ≤
        (‖scoreBasis M i‖ / M.h i M.theta0) * ‖v‖ := by
      rw [abs_div, abs_of_pos (hh_pos i), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (hh_pos i).le
    have h2 : ‖scoreBasis M i‖ / M.h i M.theta0 ≤
        ∑ j : Fin m, ‖scoreBasis M j‖ / M.h j M.theta0 :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (norm_nonneg _) (hh_pos j).le) (Finset.mem_univ i)
    have hrem_lin : |logRatioLift M i v - ⟪scoreBasis M i, v⟫ / M.h i M.theta0| ≤
        (C₂ * r₀) * ‖v‖ := by
      calc |logRatioLift M i v - ⟪scoreBasis M i, v⟫ / M.h i M.theta0|
          ≤ C₂ * ‖v‖ ^ 2 := hrem
        _ = C₂ * ‖v‖ * ‖v‖ := by ring
        _ ≤ C₂ * r₀ * ‖v‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv hC₂_pos.le) (norm_nonneg v)
    have habs_tri : |logRatioLift M i v| ≤
        |logRatioLift M i v - ⟪scoreBasis M i, v⟫ / M.h i M.theta0| +
          |⟪scoreBasis M i, v⟫ / M.h i M.theta0| := by
      calc |logRatioLift M i v|
          = |(logRatioLift M i v - ⟪scoreBasis M i, v⟫ / M.h i M.theta0) +
              ⟪scoreBasis M i, v⟫ / M.h i M.theta0| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    calc |Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0)|
        = |logRatioLift M i v| := by rw [totalHazard_def]; rfl
      _ ≤ (C₂ * r₀) * ‖v‖ + (‖scoreBasis M i‖ / M.h i M.theta0) * ‖v‖ :=
          habs_tri.trans (add_le_add hrem_lin hlin)
      _ ≤ (C₂ * r₀ + ∑ j : Fin m, ‖scoreBasis M j‖ / M.h j M.theta0) * ‖v‖ := by
          nlinarith [h2, norm_nonneg v]
      _ ≤ C₁ * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          dsimp only [C₁]; linarith
  · intro i v hv
    rw [totalHazard_def]
    exact hC₂_bound i v hv
  · intro v hv
    let γ : ℝ → EuclideanSpace ℝ (Fin (p + 1)) := fun s ↦ s • v
    have hγ_mapsK : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ K := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖s • v‖ = |s| * ‖v‖ := norm_smul _ _
        _ = s * ‖v‖ := by rw [abs_of_nonneg hs.1]
        _ ≤ 1 * r₀ := mul_le_mul hs.2 hv (norm_nonneg v) zero_le_one
        _ = r₀ := one_mul r₀
    have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) W := fun s hs ↦ hK_sub (hγ_mapsK s hs)
    have hγ_cont : ContDiffOn ℝ 3 γ (Set.Icc 0 1) := (contDiff_id.smul contDiff_const).contDiffOn
    let ψ : ℝ → ℝ := limitLogLikLift M ∘ γ
    have hψ_cont : ContDiffOn ℝ 3 ψ (Set.Icc 0 1) := hlim_cont.comp hγ_cont hγ_maps
    have hψ_deriv_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin 3 ψ (Set.Icc 0 1) y‖ ≤ 6 * B₃ * ‖v‖ ^ 3 := by
      intro y hy
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      have hcomp := norm_iteratedFDerivWithin_comp_le hlim_cont hγ_cont
        le_rfl hW_uniq (uniqueDiffOn_Icc zero_lt_one) hγ_maps hy
        (fun k hk ↦ hB₃ k hk (γ y) (hγ_mapsK y hy))
        (fun k hk1 _ ↦ norm_iteratedFDerivWithin_ray_le hk1 v y hy)
      simpa [Nat.factorial] using hcomp
    have htay := taylor_mean_remainder_bound (n := 2) hψ_cont
      (Set.right_mem_Icc.mpr zero_le_one) hψ_deriv_bound
    have hψ0 : ψ 0 = 0 := by
      change limitLogLik M ((γ 0) 0) (M.theta0 + tailVec (γ 0)) = 0
      have htv0 : tailVec (γ 0) = 0 := by ext j; simp [γ]
      have hγ0 : (γ 0) 0 = 0 := by simp [γ]
      rw [htv0, hγ0, add_zero]
      exact limitLogLik_zero_theta0 M hh_pos
    have hderiv_each (i : Fin m) : ∃ dφ_i : ℝ → ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun t ↦ M.eBar i * (M.h i M.theta0 * logRatioLift M i (γ t) -
            (totalHazardLift M i (γ t) - M.h i M.theta0))) (dφ_i s) s) ∧
        HasDerivAt dφ_i
          (-(M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2) 0 ∧
        dφ_i 0 = 0 := by
      let dh : ℝ → ℝ := fun s ↦
        (fderiv ℝ (M.h i) (M.theta0 + s • tailVec v)) (tailVec v)
      let μ : ℝ → ℝ := fun s ↦ totalHazardLift M i (γ s)
      let dφ_i : ℝ → ℝ := fun s ↦
        M.eBar i * (M.h i M.theta0 / μ s - 1) * (v 0 + dh s)
      refine ⟨dφ_i, fun s hs ↦ ?_, ?_, ?_⟩
      · have hsW : γ s ∈ W := hγ_maps hs
        have htv_s : tailVec (γ s) = s • tailVec v := by ext j; simp [γ]
        have hsU : M.theta0 + s • tailVec v ∈ U₀ := by
          have h1 := (hW_maps (γ s) hsW).1
          rwa [htv_s] at h1
        have hs_diff : DifferentiableAt ℝ (M.h i) (M.theta0 + s • tailVec v) :=
          (((hU_cont i).mono hU₀_sub).differentiableOn (by norm_num) _ hsU).differentiableAt
            (hU₀_open.mem_nhds hsU)
        have htail : HasDerivAt (fun t : ℝ ↦ M.theta0 + t • tailVec v) (tailVec v) s := by
          refine ((hasDerivAt_const s M.theta0).fun_add
            ((hasDerivAt_id' s).smul_const (tailVec v))).congr_deriv ?_
          simp
        have hh_deriv : HasDerivAt (fun t : ℝ ↦ M.h i (M.theta0 + t • tailVec v)) (dh s) s :=
          hs_diff.hasFDerivAt.comp_hasDerivAt s htail
        have h0_deriv : HasDerivAt (fun t : ℝ ↦ t * v 0) (v 0) s :=
          ((hasDerivAt_id' s).mul_const (v 0)).congr_deriv (one_mul _)
        have hμ_eq : μ = fun t ↦ t * v 0 + M.h i (M.theta0 + t • tailVec v) := by
          ext t
          have htv : tailVec (γ t) = t • tailVec v := by ext j; simp [γ]
          change (t • v) 0 + M.h i (M.theta0 + tailVec (γ t)) = _
          rw [htv, PiLp.smul_apply, smul_eq_mul]
        have hμ_deriv : HasDerivAt μ (v 0 + dh s) s := by
          rw [hμ_eq]; exact h0_deriv.fun_add hh_deriv
        have hμ_pos : 0 < μ s := hW_pos' i (γ s) hsW
        have hlog_deriv : HasDerivAt (fun t : ℝ ↦ logRatioLift M i (γ t))
            ((v 0 + dh s) / μ s) s := by
          have hdiv : HasDerivAt (fun t ↦ μ t / M.h i M.theta0)
              ((v 0 + dh s) / M.h i M.theta0) s := hμ_deriv.div_const (M.h i M.theta0)
          have hcomp := (Real.hasDerivAt_log (div_pos hμ_pos (hh_pos i)).ne').comp s hdiv
          refine hcomp.congr_deriv ?_
          field_simp [hμ_pos.ne', (hh_pos i).ne']
        have hsub : HasDerivAt (fun t ↦ M.h i M.theta0 * logRatioLift M i (γ t) -
            (μ t - M.h i M.theta0))
            (M.h i M.theta0 * ((v 0 + dh s) / μ s) - (v 0 + dh s)) s :=
          (hlog_deriv.const_mul (M.h i M.theta0)).fun_sub (hμ_deriv.sub_const _)
        refine (hsub.const_mul (M.eBar i)).congr_deriv ?_
        dsimp only [dφ_i]
        ring
      · have h0U : M.theta0 ∈ U₀ := hθ₀_U₀
        have htail_cont : ContDiff ℝ 2 (fun t : ℝ ↦ M.theta0 + t • tailVec v) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hfderiv_cont : ContDiffOn ℝ 2 (fderiv ℝ (M.h i)) U₀ :=
          ((hU_cont i).mono hU₀_sub).fderivWithin (hU₀_open.uniqueDiffOn) (by norm_num)
            |> fun hd ↦ hd.congr fun x hx ↦ (fderivWithin_of_isOpen hU₀_open hx).symm
        have hdh_diff : DifferentiableAt ℝ dh 0 := by
          have h0eq : M.theta0 + (0 : ℝ) • tailVec v = M.theta0 := by rw [zero_smul, add_zero]
          have hfd0 : ContDiffAt ℝ 2 (fderiv ℝ (M.h i)) (M.theta0 + (0 : ℝ) • tailVec v) := by
            rw [h0eq]; exact hfderiv_cont.contDiffAt (hU₀_open.mem_nhds h0U)
          have hcomp :
              ContDiffAt ℝ 2 (fun t : ℝ ↦ fderiv ℝ (M.h i) (M.theta0 + t • tailVec v)) 0 :=
            hfd0.comp (0 : ℝ) htail_cont.contDiffAt
          have happly : ContDiffAt ℝ 2 dh 0 :=
            (ContinuousLinearMap.apply ℝ ℝ (tailVec v)).contDiff.contDiffAt.comp (0 : ℝ) hcomp
          exact happly.differentiableAt (by norm_num)
        have h0_diff : DifferentiableAt ℝ (M.h i) M.theta0 :=
          (((hU_cont i).mono hU₀_sub).differentiableOn (by norm_num) _ h0U).differentiableAt
            (hU₀_open.mem_nhds h0U)
        have hgrad : gradH M i = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
            (fderiv ℝ (M.h i) M.theta0) := by
          rw [gradH_def, h0_diff.hasFDerivAt.hasGradientAt.gradient]
        have hdh0_val : dh 0 = ⟪gradH M i, tailVec v⟫ := by
          dsimp only [dh]
          rw [zero_smul, add_zero, hgrad]
          simp [InnerProductSpace.toDual_symm_apply]
        have htail : HasDerivAt (fun t : ℝ ↦ M.theta0 + t • tailVec v) (tailVec v) 0 := by
          refine ((hasDerivAt_const (0 : ℝ) M.theta0).fun_add
            ((hasDerivAt_id' (0 : ℝ)).smul_const (tailVec v))).congr_deriv ?_
          simp
        have hμ_deriv0 : HasDerivAt μ (v 0 + dh 0) 0 := by
          have h0eq : M.theta0 + (0 : ℝ) • tailVec v = M.theta0 := by rw [zero_smul, add_zero]
          have h0_diff' : DifferentiableAt ℝ (M.h i) (M.theta0 + (0 : ℝ) • tailVec v) := by
            rwa [h0eq]
          have hh_deriv : HasDerivAt (fun t : ℝ ↦ M.h i (M.theta0 + t • tailVec v)) (dh 0) 0 :=
            h0_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) htail
          have h0_deriv : HasDerivAt (fun t : ℝ ↦ t * v 0) (v 0) 0 :=
            ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).congr_deriv (one_mul _)
          have hμ_eq : μ = fun t ↦ t * v 0 + M.h i (M.theta0 + t • tailVec v) := by
            ext t
            have htv : tailVec (γ t) = t • tailVec v := by ext j; simp [γ]
            change (t • v) 0 + M.h i (M.theta0 + tailVec (γ t)) = _
            rw [htv, PiLp.smul_apply, smul_eq_mul]
          rw [hμ_eq]; exact h0_deriv.fun_add hh_deriv
        have htv0 : tailVec (γ 0) = 0 := by ext j; simp [γ]
        have hγ0 : (γ 0) 0 = 0 := by simp [γ]
        have hμ0_eq : μ 0 = M.h i M.theta0 := by
          dsimp only [μ, totalHazardLift]
          rw [htv0, hγ0, zero_add, add_zero]
        have hinv : HasDerivAt (fun t ↦ M.h i M.theta0 / μ t - 1)
            (-(v 0 + dh 0) / M.h i M.theta0) 0 := by
          have hinv' := hμ_deriv0.inv (by rw [hμ0_eq]; exact (hh_pos i).ne')
          refine ((hinv'.const_mul (M.h i M.theta0)).sub_const 1).congr_deriv ?_
          rw [hμ0_eq]
          field_simp [(hh_pos i).ne']
        have hprod := (hinv.const_mul (M.eBar i)).fun_mul
          ((hasDerivAt_const (0 : ℝ) (v 0)).fun_add hdh_diff.hasDerivAt)
        refine hprod.congr_deriv ?_
        have hzero_fac : M.eBar i * (M.h i M.theta0 / μ 0 - 1) = 0 := by
          rw [hμ0_eq, div_self (hh_pos i).ne', sub_self, mul_zero]
        rw [hzero_fac, zero_mul, add_zero, hdh0_val]
        ring
      · dsimp only [dφ_i]
        have htv0 : tailVec (γ 0) = 0 := by ext j; simp [γ]
        have hγ0 : (γ 0) 0 = 0 := by simp [γ]
        have hμ0_eq : μ 0 = M.h i M.theta0 := by
          dsimp only [μ, totalHazardLift]
          rw [htv0, hγ0, zero_add, add_zero]
        rw [hμ0_eq, div_self (hh_pos i).ne', sub_self, mul_zero, zero_mul]
    choose dφ_each hdφ_has hdφ_deriv2 hdφ_zero using hderiv_each
    let dφ : ℝ → ℝ := fun s ↦ ∑ i : Fin m, dφ_each i s
    have hψ_deriv1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (dφ s) s := by
      intro s hs
      have hsum : ψ = fun t ↦ ∑ i : Fin m, M.eBar i * (M.h i M.theta0 * logRatioLift M i (γ t) -
          (totalHazardLift M i (γ t) - M.h i M.theta0)) := by
        ext t
        change limitLogLik M ((γ t) 0) (M.theta0 + tailVec (γ t)) = _
        rw [limitLogLik_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [totalHazard_def]
        rfl
      rw [hsum]
      exact HasDerivAt.fun_sum fun i _ ↦ hdφ_has i s hs
    have hdφ0 : dφ 0 = 0 := Finset.sum_eq_zero fun i _ ↦ hdφ_zero i
    have hdφ_deriv2_sum : HasDerivAt dφ
        (-⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫) 0 := by
      have hsum_deriv : HasDerivAt dφ
          (∑ i : Fin m, -(M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2) 0 :=
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hdφ_deriv2 i
      refine hsum_deriv.congr_deriv ?_
      rw [fisherInfoMatrix_quadraticForm_sum M v, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hderiv1_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin 1 ψ (Set.Icc 0 1) s = dφ s := by
      intro s hs
      rw [iteratedDerivWithin_one]
      exact (hψ_deriv1 s hs).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) s hs)
    have hderiv1_0 : iteratedDerivWithin 1 ψ (Set.Icc 0 1) 0 = 0 := by
      rw [hderiv1_eq 0 (Set.left_mem_Icc.mpr zero_le_one), hdφ0]
    have hderiv2_0 : iteratedDerivWithin 2 ψ (Set.Icc 0 1) 0 =
        -⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ := by
      rw [iteratedDerivWithin_succ]
      rw [derivWithin_congr (fun s hs ↦ hderiv1_eq s hs)
        (hderiv1_eq 0 (Set.left_mem_Icc.mpr zero_le_one))]
      exact hdφ_deriv2_sum.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
    have htay_eval : taylorWithinEval ψ 2 (Set.Icc 0 1) 0 1 =
        -(1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hψ0, hderiv1_0, hderiv2_0, Nat.factorial]
    rw [htay_eval] at htay
    have hrem3 : |limitLogLikLift M v +
        (1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫| ≤
        (3 * B₃) * ‖v‖ ^ 3 := by
      have h1 : ψ 1 - -(1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ =
          limitLogLikLift M v +
            (1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ := by
        have hψ1 : ψ 1 = limitLogLikLift M v := by simp [ψ, γ]
        rw [hψ1]
        ring
      have h2 : 6 * B₃ * ‖v‖ ^ 3 * (1 - 0) ^ (2 + 1) / (Nat.factorial 2 : ℝ) =
          (3 * B₃) * ‖v‖ ^ 3 := by
        simp [Nat.factorial]; ring
      rw [← h1, ← h2]
      simpa [Real.norm_eq_abs] using htay
    refine hrem3.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) 3))
    dsimp only [C₃]; linarith

end TaylorBounds

end Papers.arxiv_2610_03685

end

