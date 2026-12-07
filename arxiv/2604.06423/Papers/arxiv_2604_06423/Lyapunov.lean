module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Upadhyaya, "The Chambolle--Pock method
   also converges weakly with $0 < \theta \le 1$ and $\tau\sigma\|L\|^{2} < 4\theta(2-\theta)/(1
   - 2\theta + 9\theta^{2} - 4\theta^{3})$", arXiv:2604.06423v2,
   https://arxiv.org/abs/2604.06423. Original paper copyright (c) 2026 Manu Upadhyaya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2604_06423.Preliminaries

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Lyapunov Function, Quadratic Lower Bound, and One-Step Descent Inequality

Lyapunov analysis for the primal-first Chambolle--Pock method over the entire parameter range
`0 < θ ≤ 1` (`arXiv:2604.06423v2`):

- Definition of the Lyapunov function `lyapunov` (`𝒱(k)`).
- Quadratic lower bound `lyapunov_lower_bound`:
  `1 / 2 * ‖(x^{k+1} - xStar, y^{k+1} - yStar)‖_P^2 ≤ 𝒱(k)` and `0 ≤ 𝒱(k)`.
- Normalized operator `normalizedOp` (`K`), descent coefficients `etaPlus` and `etaMinus`, their
  nonnegativity under `ParamCond` and strict positivity under `StrictParamCond`.
- One-step Lyapunov descent inequality `lyapunov_inequality`.

## Main declarations

- `lyapunov`, `lyapunov_def`, `realDualityGap_succ_eq_toReal`.
- `lyapunov_lower_bound`, `lyapunov_nonneg`.
- `normalizedOp`, `opNorm_normalizedOp_le_one`, `norm_smul_normalizedOp`.
- `etaPlus`, `etaMinus`, `etaPlus_nonneg`, `etaMinus_nonneg`, `etaPlus_pos`, `etaMinus_pos`.
- `lyapunov_inequality`.

## Source correspondence

Read against `main.tex`:
- `\label{def:lyapunov_function}`: `lyapunov`.
- `\label{prop:lyapunov_lower_bound}`: `lyapunov_lower_bound`, `lyapunov_nonneg`.
- `\label{prop:lyapunov_inequality}`: `normalizedOp`, `etaPlus`, `etaMinus`, `etaPlus_nonneg`,
  `etaMinus_nonneg`, `etaPlus_pos`, `etaMinus_pos`, `lyapunov_inequality`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_06423

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-! ### Lyapunov Function Definition -/

/-- Lyapunov function `𝒱(k)` associated with a Chambolle--Pock trajectory `(x, y)` and a KKT
point `(xStar, yStar)`. -/
def lyapunov [CompleteSpace H] [CompleteSpace G]
    (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) (τ σ θ : ℝ)
    (xStar : H) (yStar : G) (x : ℕ → H) (y : ℕ → G) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (x k - xStar, y k - yStar)) -
    (1 / 4 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (x (k + 1) - x k, y (k + 1) - y k)) -
    ((1 - θ) / 2) * realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1)) -
    ((1 - θ) / 2) *
      (⟪y k - yStar, L (x (k + 1) - x k)⟫_ℝ - ⟪L (x k - xStar), y (k + 1) - y k⟫_ℝ)

/-- Definitional unfolding of `lyapunov`. -/
theorem lyapunov_def [CompleteSpace H] [CompleteSpace G]
    (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) (τ σ θ : ℝ)
    (xStar : H) (yStar : G) (x : ℕ → H) (y : ℕ → G) (k : ℕ) :
    lyapunov f g L τ σ θ xStar yStar x y k =
      (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (x k - xStar, y k - yStar)) -
        (1 / 4 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (x (k + 1) - x k, y (k + 1) - y k)) -
        ((1 - θ) / 2) * realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1)) -
        ((1 - θ) / 2) *
          (⟪y k - yStar, L (x (k + 1) - x k)⟫_ℝ - ⟪L (x k - xStar), y (k + 1) - y k⟫_ℝ) :=
  rfl

/-- Along a Chambolle--Pock sequence, `realDualityGap` at `(x (k + 1), y (k + 1))` equals
`(dualityGap ...).toReal`. -/
theorem realDualityGap_succ_eq_toReal [CompleteSpace H] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1)) =
      (dualityGap f g L xStar yStar (x (k + 1)) (y (k + 1))).toReal := by
  have hx := chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hτ hseq k
  have hy := chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hσ hseq k
  rw [dualityGap_eq_coe L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt hx hy, EReal.toReal_coe]

/-! ### Quadratic Lower Bound on the Lyapunov Function -/

private lemma lyapunov_lower_bound_alg [CompleteSpace H] [CompleteSpace G]
    (L : H →L[ℝ] G) {τ σ θ : ℝ}
    (ex dx : H) (ey dy lxStar yStar : G) (fx1 fxS gy1 gyS : ℝ) :
    let z0 : WithLp 2 (H × G) := WithLp.toLp 2 (ex, ey)
    let dz : WithLp 2 (H × G) := WithLp.toLp 2 (dx, dy)
    let z1 : WithLp 2 (H × G) := WithLp.toLp 2 (ex + dx, ey + dy)
    let V0 := (1 / 2 : ℝ) * pdhgNormSq L τ σ θ z0 - (1 / 4 : ℝ) * pdhgNormSq L τ σ θ dz -
      ((1 - θ) / 2) * (fx1 + gy1 + ⟪yStar, lxStar + L ex + L dx⟫_ℝ -
        ⟪yStar + ey + dy, lxStar⟫_ℝ - fxS - gyS) -
      ((1 - θ) / 2) * (⟪ey, L dx⟫_ℝ - ⟪L ex, dy⟫_ℝ)
    let s1 := ((1 + θ) / 2) * (fxS - fx1 - ⟪yStar, L ex + L dx⟫_ℝ)
    let s2 := fx1 - fxS + ⟪τ⁻¹ • (-dx) - L.adjoint (yStar + ey), -(ex + dx)⟫_ℝ
    let s3 := ((1 + θ) / 2) * (gyS - gy1 + ⟪lxStar, ey + dy⟫_ℝ)
    let s4 := gy1 - gyS + ⟪-θ • (lxStar + L ex) + σ⁻¹ • (yStar + ey) +
      (1 + θ) • (lxStar + L ex + L dx) - σ⁻¹ • (yStar + ey + dy), -(ey + dy)⟫_ℝ
    V0 + s1 + s2 + s3 + s4 =
      (1 / 4 : ℝ) * pdhgNormSq L τ σ θ dz + (1 / 2 : ℝ) * pdhgNormSq L τ σ θ z1 := by
  intro z0 dz z1 V0 s1 s2 s3 s4
  dsimp only [V0, s1, s2, s3, s4, z0, dz, z1]
  rw [pdhgNormSq_eq, pdhgNormSq_eq, pdhgNormSq_eq]
  simp only [map_add, inner_add_left, inner_add_right, inner_sub_left, inner_neg_left,
    inner_neg_right, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    norm_add_sq_real, real_inner_self_eq_norm_sq]
  simp only [real_inner_comm dx ex, real_inner_comm dy ey, real_inner_comm (L dx) ey,
    real_inner_comm (L ex) ey, real_inner_comm lxStar ey, real_inner_comm lxStar dy]
  ring

/-- Quadratic lower bound `1 / 2 * ‖(x^{k+1} - xStar, y^{k+1} - yStar)‖_P^2 ≤ 𝒱(k)` and
nonnegativity for all `k ∈ ℕ`. -/
theorem lyapunov_lower_bound [CompleteSpace H] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (x (k + 1) - xStar, y (k + 1) - yStar)) ≤
        lyapunov f g L τ σ θ xStar yStar x y k ∧
      0 ≤ (1 / 2 : ℝ) *
        pdhgNormSq L τ σ θ (WithLp.toLp 2 (x (k + 1) - xStar, y (k + 1) - yStar)) := by
  have hτ := hparam.1
  have hσ := hparam.2.1
  have hθ0 := hparam.2.2.1
  have hx1_dom := chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hτ hseq k
  have hy1_dom := chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hσ hseq k
  have hxStar_dom := hkkt.apply_ne_top
  have hyStar_dom := hkkt.fenchelConjugate_ne_top
  have hx1_sub := chambollePockSeq_fst_mem_subdifferential L hf_prop hf_conv hf_lsc hτ hseq k
  have hy1_sub := chambollePockSeq_snd_mem_subdifferential L hg_prop hg_conv hg_lsc hσ hseq k
  have hsub1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hkkt.1 hx1_dom
  have hsub2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hx1_sub hxStar_dom
  have hsub3 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hkkt.2 hy1_dom
  have hsub4 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hy1_sub hyStar_dom
  rw [innerₗ_apply_apply] at hsub1 hsub2 hsub3 hsub4
  set ex : H := x k - xStar
  set dx : H := x (k + 1) - x k
  set ey : G := y k - yStar
  set dy : G := y (k + 1) - y k
  have hx1_eq : x (k + 1) - xStar = ex + dx := by simp only [ex, dx]; abel
  have hxStar_eq : xStar - x (k + 1) = -(ex + dx) := by simp only [ex, dx]; abel
  have hy1_eq : y (k + 1) - yStar = ey + dy := by simp only [ey, dy]; abel
  have hyStar_eq : yStar - y (k + 1) = -(ey + dy) := by simp only [ey, dy]; abel
  have hxk_eq : x k - x (k + 1) = -dx := by simp only [dx]; abel
  have hyk_eq : y k = yStar + ey := by simp only [ey]; abel
  have hLxk_eq : L (x k) = L xStar + L ex := by rw [← map_add]; congr 1; simp only [ex]; abel
  have hLx1_eq : L (x (k + 1)) = L xStar + L ex + L dx := by
    rw [← map_add, ← map_add]; congr 1; simp only [ex, dx]; abel
  have hyk1_eq : y (k + 1) = yStar + ey + dy := by simp only [ey, dy]; abel
  have hs1_le : ((1 + θ) / 2) *
      ((f xStar).toReal - (f (x (k + 1))).toReal - ⟪yStar, L ex + L dx⟫_ℝ) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    rw [hx1_eq, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm yStar _, map_add] at hsub1
    linarith
  have hs2_le : (f (x (k + 1))).toReal - (f xStar).toReal +
      ⟪τ⁻¹ • (-dx) - L.adjoint (yStar + ey), -(ex + dx)⟫_ℝ ≤ 0 := by
    rw [hxk_eq, hyk_eq, hxStar_eq, real_inner_comm _ (-(ex + dx))] at hsub2
    linarith
  have hs3_le : ((1 + θ) / 2) *
      ((TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
        (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal +
        ⟪L xStar, ey + dy⟫_ℝ) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    rw [hy1_eq, real_inner_comm (L xStar) _] at hsub3
    linarith
  have hs4_le : (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal -
      (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal +
      ⟪-θ • (L xStar + L ex) + σ⁻¹ • (yStar + ey) +
        (1 + θ) • (L xStar + L ex + L dx) - σ⁻¹ • (yStar + ey + dy), -(ey + dy)⟫_ℝ ≤ 0 := by
    rw [hyStar_eq, hLxk_eq, hyk_eq, hLx1_eq, hyk1_eq, real_inner_comm _ (-(ey + dy))] at hsub4
    rw [hyk1_eq]
    linarith
  have halg := lyapunov_lower_bound_alg L (τ := τ) (σ := σ) (θ := θ) ex dx ey dy (L xStar) yStar
    (f (x (k + 1))).toReal (f xStar).toReal
    (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal
    (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal
  have hV_eq : lyapunov f g L τ σ θ xStar yStar x y k =
      (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (ex, ey)) -
        (1 / 4 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (dx, dy)) -
        ((1 - θ) / 2) * ((f (x (k + 1))).toReal +
          (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal +
          ⟪yStar, L xStar + L ex + L dx⟫_ℝ -
          ⟪yStar + ey + dy, L xStar⟫_ℝ -
          (f xStar).toReal - (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal) -
        ((1 - θ) / 2) * (⟪ey, L dx⟫_ℝ - ⟪L ex, dy⟫_ℝ) := by
    rw [lyapunov_def, realDualityGap_def, ← hLx1_eq, ← hyk1_eq]
  have hdz_nn : 0 ≤ pdhgNormSq L τ σ θ (WithLp.toLp 2 (dx, dy)) :=
    pdhgNormSq_nonneg hparam _
  have hz1_nn : 0 ≤ pdhgNormSq L τ σ θ (WithLp.toLp 2 (x (k + 1) - xStar, y (k + 1) - yStar)) :=
    pdhgNormSq_nonneg hparam _
  refine ⟨?_, mul_nonneg (by positivity) hz1_nn⟩
  rw [hx1_eq, hy1_eq]
  linarith

/-- Nonnegativity `0 ≤ 𝒱(k)` of the Lyapunov function for all `k ∈ ℕ`. -/
theorem lyapunov_nonneg [CompleteSpace H] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    0 ≤ lyapunov f g L τ σ θ xStar yStar x y k :=
  let h := lyapunov_lower_bound L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hparam hkkt hseq k
  h.2.trans h.1

/-! ### Normalized Operator and Lyapunov Descent Coefficients -/

/-- Normalized bounded linear operator `K = L / ‖L‖` if `L ≠ 0`, and `K = 0` if `L = 0`. -/
def normalizedOp (L : H →L[ℝ] G) : H →L[ℝ] G := by
  classical
  exact if L = 0 then 0 else (‖L‖⁻¹ : ℝ) • L

/-- Definitional unfolding of `normalizedOp`. -/
theorem normalizedOp_def (L : H →L[ℝ] G) :
    normalizedOp L = by
      classical
      exact if L = 0 then 0 else (‖L‖⁻¹ : ℝ) • L :=
  rfl

/-- Operator norm bound `‖normalizedOp L‖ ≤ 1`. -/
theorem opNorm_normalizedOp_le_one (L : H →L[ℝ] G) : ‖normalizedOp L‖ ≤ 1 := by
  classical
  rw [normalizedOp_def]
  split_ifs with hL
  · simp
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg L)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL)]

/-- Scaling identity `‖L‖ • normalizedOp L = L`. -/
theorem norm_smul_normalizedOp (L : H →L[ℝ] G) : ‖L‖ • normalizedOp L = L := by
  classical
  rw [normalizedOp_def]
  split_ifs with hL
  · simp [hL]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hL), one_smul]

/-- Descent quadratic-form coefficient `η₊`. -/
def etaPlus (L : H →L[ℝ] G) (τ σ θ : ℝ) : ℝ :=
  (4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * paramDenominator θ) /
    (8 * (1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)))

/-- Definitional unfolding of `etaPlus`. -/
theorem etaPlus_def (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    etaPlus L τ σ θ =
      (4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * paramDenominator θ) /
        (8 * (1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ))) :=
  rfl

/-- Descent quadratic-form coefficient `η₋`. -/
def etaMinus (L : H →L[ℝ] G) (τ σ θ : ℝ) : ℝ :=
  (4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * paramDenominator θ) /
    (8 * (1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)))

/-- Definitional unfolding of `etaMinus`. -/
theorem etaMinus_def (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    etaMinus L τ σ θ =
      (4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * paramDenominator θ) /
        (8 * (1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ))) :=
  rfl

/-- Positivity of the denominator of `etaPlus` under `ParamCond`. -/
theorem etaPlus_denom_pos {L : H →L[ℝ] G} {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ) :
    0 < 8 * (1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) := by
  have hθ0 := hparam.2.2.1
  have hθ1 := hparam.2.2.2.1
  have hterm : 0 ≤ Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) := by
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    positivity
  linarith

/-- Positivity of the denominator of `etaMinus` under `ParamCond`. -/
theorem etaMinus_denom_pos {L : H →L[ℝ] G} {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ) :
    0 < 8 * (1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) := by
  have hθ0 := hparam.2.2.1
  have hθ1 := hparam.2.2.2.1
  have hsqrt := hparam.sqrt_mul_le
  have hr_nn : 0 ≤ Real.sqrt (τ * σ) * ‖L‖ := by positivity
  have hr_le : Real.sqrt (τ * σ) * ‖L‖ ≤ 2 := by
    have h1 : Real.sqrt (τ * σ) * ‖L‖ ≤ Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ := by
      nlinarith
    linarith
  have hθ_prod_nn : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0.le (sub_nonneg.mpr hθ1)
  have hbound : Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≤ 2 * θ * (1 - θ) := by
    calc Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)
        = (Real.sqrt (τ * σ) * ‖L‖) * (θ * (1 - θ)) := by ring
      _ ≤ 2 * (θ * (1 - θ)) := mul_le_mul_of_nonneg_right hr_le hθ_prod_nn
      _ = 2 * θ * (1 - θ) := by ring
  have hstrict : 2 * θ * (1 - θ) < 1 := by
    nlinarith [sq_pos_of_pos hθ0, sq_nonneg (1 - θ)]
  linarith

/-- Nonnegativity `0 ≤ etaPlus L τ σ θ` under `ParamCond`. -/
theorem etaPlus_nonneg {L : H →L[ℝ] G} {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ) :
    0 ≤ etaPlus L τ σ θ :=
  div_nonneg hparam.poly_nonneg (etaPlus_denom_pos hparam).le

/-- Nonnegativity `0 ≤ etaMinus L τ σ θ` under `ParamCond`. -/
theorem etaMinus_nonneg {L : H →L[ℝ] G} {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ) :
    0 ≤ etaMinus L τ σ θ :=
  div_nonneg hparam.poly_nonneg (etaMinus_denom_pos hparam).le

/-- Strict positivity `0 < etaPlus L τ σ θ` under `StrictParamCond`. -/
theorem etaPlus_pos {L : H →L[ℝ] G} {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ) :
    0 < etaPlus L τ σ θ :=
  div_pos hstrict.poly_pos (etaPlus_denom_pos hstrict.paramCond)

/-- Strict positivity `0 < etaMinus L τ σ θ` under `StrictParamCond`. -/
theorem etaMinus_pos {L : H →L[ℝ] G} {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ) :
    0 < etaMinus L τ σ θ :=
  div_pos hstrict.poly_pos (etaMinus_denom_pos hstrict.paramCond)

/-! ### One-Step Lyapunov Descent Inequality -/

private lemma lyapunov_unnormalized_alg [CompleteSpace H] [CompleteSpace G]
    (L : H →L[ℝ] G) {τ σ θ : ℝ}
    (ex dx0 dx1 : H) (ey dy0 dy1 lxStar yStar : G) (fx1 fx2 fxS gy1 gy2 gyS : ℝ) :
    let z0 : WithLp 2 (H × G) := WithLp.toLp 2 (ex, ey)
    let z1 : WithLp 2 (H × G) := WithLp.toLp 2 (ex + dx0, ey + dy0)
    let dz0 : WithLp 2 (H × G) := WithLp.toLp 2 (dx0, dy0)
    let dz1 : WithLp 2 (H × G) := WithLp.toLp 2 (dx1, dy1)
    let V0 := (1 / 2 : ℝ) * pdhgNormSq L τ σ θ z0 - (1 / 4 : ℝ) * pdhgNormSq L τ σ θ dz0 -
      ((1 - θ) / 2) * (fx1 + gy1 + ⟪yStar, lxStar + L ex + L dx0⟫_ℝ -
        ⟪yStar + ey + dy0, lxStar⟫_ℝ - fxS - gyS) -
      ((1 - θ) / 2) * (⟪ey, L dx0⟫_ℝ - ⟪L ex, dy0⟫_ℝ)
    let V1 := (1 / 2 : ℝ) * pdhgNormSq L τ σ θ z1 - (1 / 4 : ℝ) * pdhgNormSq L τ σ θ dz1 -
      ((1 - θ) / 2) * (fx2 + gy2 + ⟪yStar, lxStar + L ex + L dx0 + L dx1⟫_ℝ -
        ⟪yStar + ey + dy0 + dy1, lxStar⟫_ℝ - fxS - gyS) -
      ((1 - θ) / 2) * (⟪ey + dy0, L dx1⟫_ℝ - ⟪L ex + L dx0, dy1⟫_ℝ)
    let gap1 := fx1 + gy1 + ⟪yStar, lxStar + L ex + L dx0⟫_ℝ -
      ⟪yStar + ey + dy0, lxStar⟫_ℝ - fxS - gyS
    let t1 := ((1 - θ) / 2) *
      (fx2 - fx1 - ⟪τ⁻¹ • (-dx0) - L.adjoint (yStar + ey), dx1⟫_ℝ)
    let t2 := fxS - fx1 - ⟪τ⁻¹ • (-dx0) - L.adjoint (yStar + ey), -(ex + dx0)⟫_ℝ
    let t3 := ((1 - θ) / 2) *
      (gy2 - gy1 - ⟪-θ • (lxStar + L ex) + σ⁻¹ • (yStar + ey) +
        (1 + θ) • (lxStar + L ex + L dx0) - σ⁻¹ • (yStar + ey + dy0), dy1⟫_ℝ)
    let t4 := gyS - gy1 -
      ⟪-θ • (lxStar + L ex) + σ⁻¹ • (yStar + ey) +
        (1 + θ) • (lxStar + L ex + L dx0) - σ⁻¹ • (yStar + ey + dy0), -(ey + dy0)⟫_ℝ
    V1 - V0 + gap1 + t1 + t2 + t3 + t4 =
      -(1 / 4 : ℝ) * (τ⁻¹ * ‖dx0‖ ^ 2 + τ⁻¹ * ‖dx1‖ ^ 2 + σ⁻¹ * ‖dy0‖ ^ 2 + σ⁻¹ * ‖dy1‖ ^ 2 -
        2 * (1 - θ) * τ⁻¹ * ⟪dx0, dx1⟫_ℝ - 2 * (1 - θ) * σ⁻¹ * ⟪dy0, dy1⟫_ℝ -
        (1 + θ) * ⟪L dx0, dy0⟫_ℝ + 2 * (1 - θ) * ⟪L dx1, dy0⟫_ℝ -
        (1 + θ) * ⟪L dx1, dy1⟫_ℝ + 2 * θ * (1 - θ) * ⟪L dx0, dy1⟫_ℝ) := by
  intro z0 z1 dz0 dz1 V0 V1 gap1 t1 t2 t3 t4
  dsimp only [V0, V1, gap1, t1, t2, t3, t4, z0, z1, dz0, dz1]
  rw [pdhgNormSq_eq, pdhgNormSq_eq, pdhgNormSq_eq, pdhgNormSq_eq]
  simp only [map_add, inner_add_left, inner_add_right, inner_sub_left, inner_neg_left,
    inner_neg_right, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    norm_add_sq_real, real_inner_self_eq_norm_sq]
  simp only [real_inner_comm dx0 ex, real_inner_comm dx1 dx0, real_inner_comm dy0 ey,
    real_inner_comm dy1 ey, real_inner_comm dy1 dy0, real_inner_comm (L dx0) ey,
    real_inner_comm (L dx1) ey, real_inner_comm (L dx1) dy0, real_inner_comm (L ex) ey,
    real_inner_comm lxStar ey, real_inner_comm lxStar dy0, real_inner_comm lxStar dy1]
  ring

private lemma complete_square_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα : α ≠ 0) (β γ : ℝ) (u v : E) :
    α * ‖u - (β / α) • v‖ ^ 2 + (γ - β ^ 2 / α) * ‖v‖ ^ 2 =
      α * ‖u‖ ^ 2 - 2 * β * ⟪u, v⟫_ℝ + γ * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  field_simp [hα]
  ring

private lemma etaPlus_eq_sub_sq (L : H →L[ℝ] G) {τ σ θ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hden : 1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≠ 0) :
    let r : ℝ := Real.sqrt (τ * σ) * ‖L‖
    ((1 + r * (1 - θ)) / 2) -
        ((2 * (1 - θ) + (1 + θ) * r) / 4) ^ 2 / ((1 + r * θ * (1 - θ)) / 2) =
      etaPlus L τ σ θ := by
  intro r
  have hr2 : r ^ 2 = σ * τ * ‖L‖ ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hτ hσ)]
    ring
  rw [etaPlus_def, paramDenominator_def]
  change ((1 + r * (1 - θ)) / 2) -
      ((2 * (1 - θ) + (1 + θ) * r) / 4) ^ 2 / ((1 + r * θ * (1 - θ)) / 2) =
    (4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * (1 - 2 * θ + 9 * θ ^ 2 - 4 * θ ^ 3)) /
      (8 * (1 + r * θ * (1 - θ)))
  rw [← hr2]
  have hden' : 1 + r * θ - r * θ ^ 2 ≠ 0 := by convert hden using 1; ring
  have h1 : 1 + r * θ * (1 - θ) = 1 + r * θ - r * θ ^ 2 := by ring
  rw [h1]
  field_simp [hden']
  ring

private lemma etaMinus_eq_sub_sq (L : H →L[ℝ] G) {τ σ θ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hden : 1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≠ 0) :
    let r : ℝ := Real.sqrt (τ * σ) * ‖L‖
    ((1 - r * (1 - θ)) / 2) -
        ((2 * (1 - θ) - (1 + θ) * r) / 4) ^ 2 / ((1 - r * θ * (1 - θ)) / 2) =
      etaMinus L τ σ θ := by
  intro r
  have hr2 : r ^ 2 = σ * τ * ‖L‖ ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hτ hσ)]
    ring
  rw [etaMinus_def, paramDenominator_def]
  change ((1 - r * (1 - θ)) / 2) -
      ((2 * (1 - θ) - (1 + θ) * r) / 4) ^ 2 / ((1 - r * θ * (1 - θ)) / 2) =
    (4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * (1 - 2 * θ + 9 * θ ^ 2 - 4 * θ ^ 3)) /
      (8 * (1 - r * θ * (1 - θ)))
  rw [← hr2]
  have hden' : 1 - r * θ + r * θ ^ 2 ≠ 0 := by convert hden using 1; ring
  have h1 : 1 - r * θ * (1 - θ) = 1 - r * θ + r * θ ^ 2 := by ring
  rw [h1]
  field_simp [hden']
  ring

private lemma lyapunov_completed_square_alg (L : H →L[ℝ] G) {τ σ θ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hden_p : 1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≠ 0)
    (hden_m : 1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≠ 0)
    (dx0 dx1 : H) (dy0 dy1 : G) :
    let K := normalizedOp L
    let hx0 : H := (Real.sqrt τ)⁻¹ • dx0
    let hx1 : H := (Real.sqrt τ)⁻¹ • dx1
    let dx0s : G := K hx0
    let dx1s : G := K hx1
    let dy0s : G := (Real.sqrt σ)⁻¹ • dy0
    let dy1s : G := (Real.sqrt σ)⁻¹ • dy1
    let r : ℝ := Real.sqrt (τ * σ) * ‖L‖
    let αp : ℝ := (1 + r * θ * (1 - θ)) / 2
    let βp : ℝ := (2 * (1 - θ) + (1 + θ) * r) / 4
    let αm : ℝ := (1 - r * θ * (1 - θ)) / 2
    let βm : ℝ := (2 * (1 - θ) - (1 + θ) * r) / 4
    let Ek : ℝ := (‖hx0‖ ^ 2 + ‖hx1‖ ^ 2 - 2 * (1 - θ) * ⟪hx0, hx1⟫_ℝ) -
      (‖dx0s‖ ^ 2 + ‖dx1s‖ ^ 2 - 2 * (1 - θ) * ⟪dx0s, dx1s⟫_ℝ)
    τ⁻¹ * ‖dx0‖ ^ 2 + τ⁻¹ * ‖dx1‖ ^ 2 + σ⁻¹ * ‖dy0‖ ^ 2 + σ⁻¹ * ‖dy1‖ ^ 2 -
        2 * (1 - θ) * τ⁻¹ * ⟪dx0, dx1⟫_ℝ - 2 * (1 - θ) * σ⁻¹ * ⟪dy0, dy1⟫_ℝ -
        (1 + θ) * ⟪L dx0, dy0⟫_ℝ + 2 * (1 - θ) * ⟪L dx1, dy0⟫_ℝ -
        (1 + θ) * ⟪L dx1, dy1⟫_ℝ + 2 * θ * (1 - θ) * ⟪L dx0, dy1⟫_ℝ =
      Ek +
        αp * ‖(dx0s + dy1s) - (βp / αp) • (dx1s + dy0s)‖ ^ 2 +
        etaPlus L τ σ θ * ‖dx1s + dy0s‖ ^ 2 +
        αm * ‖(dx0s - dy1s) - (βm / αm) • (dx1s - dy0s)‖ ^ 2 +
        etaMinus L τ σ θ * ‖dx1s - dy0s‖ ^ 2 := by
  intro K hx0 hx1 dx0s dx1s dy0s dy1s r αp βp αm βm Ek
  have hαp_ne : αp ≠ 0 := by dsimp only [αp, r]; exact div_ne_zero hden_p (by norm_num)
  have hαm_ne : αm ≠ 0 := by dsimp only [αm, r]; exact div_ne_zero hden_m (by norm_num)
  have hτ_eq : (Real.sqrt τ)⁻¹ ^ 2 = τ⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hτ.le]
  have hσ_eq : (Real.sqrt σ)⁻¹ ^ 2 = σ⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hσ.le]
  have hL0 : L dx0 = (Real.sqrt τ * ‖L‖) • dx0s := by
    have hdx : dx0 = Real.sqrt τ • hx0 := by
      simp only [hx0, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ).ne', one_smul]
    calc L dx0 = L (Real.sqrt τ • hx0) := by rw [← hdx]
      _ = Real.sqrt τ • L hx0 := map_smul L _ _
      _ = (Real.sqrt τ * ‖L‖) • dx0s := by
          simpa [K, dx0s, smul_smul] using
            congrArg (Real.sqrt τ • ·) (DFunLike.congr_fun (norm_smul_normalizedOp L).symm hx0)
  have hL1 : L dx1 = (Real.sqrt τ * ‖L‖) • dx1s := by
    have hdx : dx1 = Real.sqrt τ • hx1 := by
      simp only [hx1, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ).ne', one_smul]
    calc L dx1 = L (Real.sqrt τ • hx1) := by rw [← hdx]
      _ = Real.sqrt τ • L hx1 := map_smul L _ _
      _ = (Real.sqrt τ * ‖L‖) • dx1s := by
          simpa [K, dx1s, smul_smul] using
            congrArg (Real.sqrt τ • ·) (DFunLike.congr_fun (norm_smul_normalizedOp L).symm hx1)
  have hdy0 : dy0 = Real.sqrt σ • dy0s := by
    simp only [dy0s, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]
  have hdy1 : dy1 = Real.sqrt σ • dy1s := by
    simp only [dy1s, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]
  have hdx0_norm : τ⁻¹ * ‖dx0‖ ^ 2 = ‖hx0‖ ^ 2 := by
    rw [show ‖hx0‖ ^ 2 = ((Real.sqrt τ)⁻¹ * ‖dx0‖) ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ))],
      mul_pow, hτ_eq]
  have hdx1_norm : τ⁻¹ * ‖dx1‖ ^ 2 = ‖hx1‖ ^ 2 := by
    rw [show ‖hx1‖ ^ 2 = ((Real.sqrt τ)⁻¹ * ‖dx1‖) ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ))],
      mul_pow, hτ_eq]
  have hdy0_norm : σ⁻¹ * ‖dy0‖ ^ 2 = ‖dy0s‖ ^ 2 := by
    rw [show ‖dy0s‖ ^ 2 = ((Real.sqrt σ)⁻¹ * ‖dy0‖) ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg σ))],
      mul_pow, hσ_eq]
  have hdy1_norm : σ⁻¹ * ‖dy1‖ ^ 2 = ‖dy1s‖ ^ 2 := by
    rw [show ‖dy1s‖ ^ 2 = ((Real.sqrt σ)⁻¹ * ‖dy1‖) ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg σ))],
      mul_pow, hσ_eq]
  have hdx_in : τ⁻¹ * ⟪dx0, dx1⟫_ℝ = ⟪hx0, hx1⟫_ℝ := by
    rw [show ⟪hx0, hx1⟫_ℝ = (Real.sqrt τ)⁻¹ * ((Real.sqrt τ)⁻¹ * ⟪dx0, dx1⟫_ℝ) by
      simp only [hx0, hx1, real_inner_smul_left, real_inner_smul_right]]
    rw [← mul_assoc, ← sq, hτ_eq]
  have hdy_in : σ⁻¹ * ⟪dy0, dy1⟫_ℝ = ⟪dy0s, dy1s⟫_ℝ := by
    rw [show ⟪dy0s, dy1s⟫_ℝ = (Real.sqrt σ)⁻¹ * ((Real.sqrt σ)⁻¹ * ⟪dy0, dy1⟫_ℝ) by
      simp only [dy0s, dy1s, real_inner_smul_left, real_inner_smul_right]]
    rw [← mul_assoc, ← sq, hσ_eq]
  have hL00 : ⟪L dx0, dy0⟫_ℝ = r * ⟪dx0s, dy0s⟫_ℝ := by
    conv_lhs => rw [hL0, hdy0]
    dsimp only [r]
    rw [real_inner_smul_left, real_inner_smul_right, Real.sqrt_mul hτ.le σ]
    ring
  have hL10 : ⟪L dx1, dy0⟫_ℝ = r * ⟪dx1s, dy0s⟫_ℝ := by
    conv_lhs => rw [hL1, hdy0]
    dsimp only [r]
    rw [real_inner_smul_left, real_inner_smul_right, Real.sqrt_mul hτ.le σ]
    ring
  have hL11 : ⟪L dx1, dy1⟫_ℝ = r * ⟪dx1s, dy1s⟫_ℝ := by
    conv_lhs => rw [hL1, hdy1]
    dsimp only [r]
    rw [real_inner_smul_left, real_inner_smul_right, Real.sqrt_mul hτ.le σ]
    ring
  have hL01 : ⟪L dx0, dy1⟫_ℝ = r * ⟪dx0s, dy1s⟫_ℝ := by
    conv_lhs => rw [hL0, hdy1]
    dsimp only [r]
    rw [real_inner_smul_left, real_inner_smul_right, Real.sqrt_mul hτ.le σ]
    ring
  have hp_sq := complete_square_vec hαp_ne βp ((1 + r * (1 - θ)) / 2)
    (dx0s + dy1s) (dx1s + dy0s)
  have hm_sq := complete_square_vec hαm_ne βm ((1 - r * (1 - θ)) / 2)
    (dx0s - dy1s) (dx1s - dy0s)
  have heta_p := etaPlus_eq_sub_sq L hτ.le hσ.le hden_p
  have heta_m := etaMinus_eq_sub_sq L hτ.le hσ.le hden_m
  dsimp only [r, αp, βp, αm, βm] at hp_sq hm_sq heta_p heta_m ⊢
  rw [← heta_p, ← heta_m]
  have h_reassoc :
      Ek + ((((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2) *
          ‖(dx0s + dy1s) - (((2 * (1 - θ) + (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) /
            ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) • (dx1s + dy0s)‖ ^ 2 +
        (((1 + Real.sqrt (τ * σ) * ‖L‖ * (1 - θ)) / 2) -
          ((2 * (1 - θ) + (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) ^ 2 /
            ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) * ‖dx1s + dy0s‖ ^ 2) +
        (((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2) *
          ‖(dx0s - dy1s) - (((2 * (1 - θ) - (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) /
            ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) • (dx1s - dy0s)‖ ^ 2 +
        (((1 - Real.sqrt (τ * σ) * ‖L‖ * (1 - θ)) / 2) -
          ((2 * (1 - θ) - (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) ^ 2 /
            ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) * ‖dx1s - dy0s‖ ^ 2)) =
      Ek +
        ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2) *
          ‖(dx0s + dy1s) - (((2 * (1 - θ) + (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) /
            ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) • (dx1s + dy0s)‖ ^ 2 +
        (((1 + Real.sqrt (τ * σ) * ‖L‖ * (1 - θ)) / 2) -
          ((2 * (1 - θ) + (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) ^ 2 /
            ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) * ‖dx1s + dy0s‖ ^ 2 +
        ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2) *
          ‖(dx0s - dy1s) - (((2 * (1 - θ) - (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) /
            ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) • (dx1s - dy0s)‖ ^ 2 +
        (((1 - Real.sqrt (τ * σ) * ‖L‖ * (1 - θ)) / 2) -
          ((2 * (1 - θ) - (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) ^ 2 /
            ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) * ‖dx1s - dy0s‖ ^ 2 := by
    ring
  rw [← h_reassoc, hp_sq, hm_sq]
  simp only [mul_assoc]
  rw [hdx0_norm, hdx1_norm, hdy0_norm, hdy1_norm, hdx_in, hdy_in, hL00, hL10, hL11, hL01]
  dsimp only [Ek, r]
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  simp only [real_inner_comm dy1s dx0s, real_inner_comm dy1s dx1s, real_inner_comm dy1s dy0s,
    real_inner_comm dx1s dx0s, real_inner_comm dy0s dx0s, real_inner_comm dy0s dx1s]
  ring

/-- Lower bound on `Ek`: `Ek ≥ (θ / τ) * (‖x^{k+2} - x^{k+1}‖^2 - ‖K (x^{k+2} - x^{k+1})‖^2)`. -/
private lemma lyapunov_Ek_ge (L : H →L[ℝ] G) {τ θ : ℝ} (hτ : 0 < τ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (dx0 dx1 : H) :
    let K := normalizedOp L
    let hx0 : H := (Real.sqrt τ)⁻¹ • dx0
    let hx1 : H := (Real.sqrt τ)⁻¹ • dx1
    let dx0s : G := K hx0
    let dx1s : G := K hx1
    let Ek : ℝ := (‖hx0‖ ^ 2 + ‖hx1‖ ^ 2 - 2 * (1 - θ) * ⟪hx0, hx1⟫_ℝ) -
      (‖dx0s‖ ^ 2 + ‖dx1s‖ ^ 2 - 2 * (1 - θ) * ⟪dx0s, dx1s⟫_ℝ)
    (θ / τ) * (‖dx1‖ ^ 2 - ‖K dx1‖ ^ 2) ≤ Ek := by
  intro K hx0 hx1 dx0s dx1s Ek
  have hK_le : ‖K‖ ≤ 1 := opNorm_normalizedOp_le_one L
  have hsplit : Ek =
      θ * (‖hx0‖ ^ 2 - ‖dx0s‖ ^ 2) +
      (1 - θ) * (‖hx0 - hx1‖ ^ 2 - ‖dx0s - dx1s‖ ^ 2) +
      θ * (‖hx1‖ ^ 2 - ‖dx1s‖ ^ 2) := by
    dsimp only [Ek]
    rw [norm_sub_sq_real hx0 hx1, norm_sub_sq_real dx0s dx1s]
    ring
  have hterm1 : 0 ≤ θ * (‖hx0‖ ^ 2 - ‖dx0s‖ ^ 2) := by
    have hnorm : ‖dx0s‖ ≤ ‖hx0‖ := (K.le_opNorm hx0).trans
      (mul_le_of_le_one_left (norm_nonneg hx0) hK_le)
    have hsq : ‖dx0s‖ ^ 2 ≤ ‖hx0‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact mul_nonneg hθ0.le (sub_nonneg.mpr hsq)
  have hterm2 : 0 ≤ (1 - θ) * (‖hx0 - hx1‖ ^ 2 - ‖dx0s - dx1s‖ ^ 2) := by
    have hsub : dx0s - dx1s = K (hx0 - hx1) := (map_sub K hx0 hx1).symm
    have hnorm : ‖dx0s - dx1s‖ ≤ ‖hx0 - hx1‖ := by
      rw [hsub]
      exact (K.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hK_le)
    have hsq : ‖dx0s - dx1s‖ ^ 2 ≤ ‖hx0 - hx1‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hsq)
  have hterm3 : θ * (‖hx1‖ ^ 2 - ‖dx1s‖ ^ 2) = (θ / τ) * (‖dx1‖ ^ 2 - ‖K dx1‖ ^ 2) := by
    have hτ_eq : (Real.sqrt τ)⁻¹ ^ 2 = τ⁻¹ := by rw [inv_pow, Real.sq_sqrt hτ.le]
    have h1 : ‖hx1‖ ^ 2 = τ⁻¹ * ‖dx1‖ ^ 2 := by
      rw [show ‖hx1‖ ^ 2 = ((Real.sqrt τ)⁻¹ * ‖dx1‖) ^ 2 by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ))],
        mul_pow, hτ_eq]
    have h2 : ‖dx1s‖ ^ 2 = τ⁻¹ * ‖K dx1‖ ^ 2 := by
      have hK_smul : dx1s = (Real.sqrt τ)⁻¹ • K dx1 := map_smul K (Real.sqrt τ)⁻¹ dx1
      rw [hK_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ)),
        mul_pow, hτ_eq]
    rw [h1, h2]
    ring
  linarith

private lemma lyapunov_inequality_assemble
    {V0 V1 gap1 t1 t2 t3 t4 Ek sqp sqm dx1NormSq kDx1NormSq etaP etaM spNormSq smNormSq
      θ τ : ℝ}
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hEk : (θ / τ) * (dx1NormSq - kDx1NormSq) ≤ Ek)
    (hsqp : 0 ≤ sqp) (hsqm : 0 ≤ sqm)
    (halg : V1 - V0 + gap1 + t1 + t2 + t3 + t4 =
      -(1 / 4 : ℝ) * (Ek + sqp + etaP * spNormSq + sqm + etaM * smNormSq)) :
    V1 ≤ V0 - gap1 - (θ / (4 * τ)) * (dx1NormSq - kDx1NormSq) -
      (etaP / 4) * spNormSq - (etaM / 4) * smNormSq := by
  have hdist : -(1 / 4 : ℝ) * (Ek + sqp + etaP * spNormSq + sqm + etaM * smNormSq) =
      -(1 / 4 : ℝ) * Ek - (1 / 4 : ℝ) * sqp - (1 / 4 : ℝ) * (etaP * spNormSq) -
        (1 / 4 : ℝ) * sqm - (1 / 4 : ℝ) * (etaM * smNormSq) := by
    ring
  have h1 : (θ / (4 * τ)) * (dx1NormSq - kDx1NormSq) ≤ (1 / 4 : ℝ) * Ek := by
    have hmul := mul_le_mul_of_nonneg_left hEk (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hdiv : (1 / 4 : ℝ) * ((θ / τ) * (dx1NormSq - kDx1NormSq)) =
        (θ / (4 * τ)) * (dx1NormSq - kDx1NormSq) := by
      ring
    linarith
  have h2 : 0 ≤ (1 / 4 : ℝ) * sqp := mul_nonneg (by norm_num) hsqp
  have h3 : 0 ≤ (1 / 4 : ℝ) * sqm := mul_nonneg (by norm_num) hsqm
  linarith

/-- One-step Lyapunov descent inequality. -/
theorem lyapunov_inequality [CompleteSpace H] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    lyapunov f g L τ σ θ xStar yStar x y (k + 1) ≤
      lyapunov f g L τ σ θ xStar yStar x y k -
        realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1)) -
        (θ / (4 * τ)) *
          (‖x (k + 2) - x (k + 1)‖ ^ 2 - ‖normalizedOp L (x (k + 2) - x (k + 1))‖ ^ 2) -
        (etaPlus L τ σ θ / 4) *
          ‖(Real.sqrt τ)⁻¹ • normalizedOp L (x (k + 2) - x (k + 1)) +
            (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)‖ ^ 2 -
        (etaMinus L τ σ θ / 4) *
          ‖(Real.sqrt τ)⁻¹ • normalizedOp L (x (k + 2) - x (k + 1)) -
            (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)‖ ^ 2 := by
  have hτ := hparam.1
  have hσ := hparam.2.1
  have hθ0 := hparam.2.2.1
  have hθ1 := hparam.2.2.2.1
  have hx1_dom := chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hτ hseq k
  have hx2_dom := chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hτ hseq (k + 1)
  have hy1_dom := chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hσ hseq k
  have hy2_dom := chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hσ hseq (k + 1)
  have hxStar_dom := hkkt.apply_ne_top
  have hyStar_dom := hkkt.fenchelConjugate_ne_top
  have hx1_sub := chambollePockSeq_fst_mem_subdifferential L hf_prop hf_conv hf_lsc hτ hseq k
  have hy1_sub := chambollePockSeq_snd_mem_subdifferential L hg_prop hg_conv hg_lsc hσ hseq k
  have hsub1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hx1_sub hx2_dom
  have hsub2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hx1_sub hxStar_dom
  have hsub3 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hy1_sub hy2_dom
  have hsub4 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hy1_sub hyStar_dom
  rw [innerₗ_apply_apply] at hsub1 hsub2 hsub3 hsub4
  set ex : H := x k - xStar
  set dx0 : H := x (k + 1) - x k
  set dx1 : H := x (k + 2) - x (k + 1)
  set ey : G := y k - yStar
  set dy0 : G := y (k + 1) - y k
  set dy1 : G := y (k + 2) - y (k + 1)
  have hx1_eq : x (k + 1) - xStar = ex + dx0 := by simp only [ex, dx0]; abel
  have hx2_eq : x (k + 2) - xStar = ex + dx0 + dx1 := by simp only [ex, dx0, dx1]; abel
  have hxStar_eq : xStar - x (k + 1) = -(ex + dx0) := by simp only [ex, dx0]; abel
  have hy1_eq : y (k + 1) - yStar = ey + dy0 := by simp only [ey, dy0]; abel
  have hy2_eq : y (k + 2) - yStar = ey + dy0 + dy1 := by simp only [ey, dy0, dy1]; abel
  have hyStar_eq : yStar - y (k + 1) = -(ey + dy0) := by simp only [ey, dy0]; abel
  have hxk_eq : x k - x (k + 1) = -dx0 := by simp only [dx0]; abel
  have hyk_eq : y k = yStar + ey := by simp only [ey]; abel
  have hLxk_eq : L (x k) = L xStar + L ex := by rw [← map_add]; congr 1; simp only [ex]; abel
  have hLx1_eq : L (x (k + 1)) = L xStar + L ex + L dx0 := by
    rw [← map_add, ← map_add]; congr 1; simp only [ex, dx0]; abel
  have hLx2_eq : L (x (k + 2)) = L xStar + L ex + L dx0 + L dx1 := by
    rw [← map_add, ← map_add, ← map_add]; congr 1; simp only [ex, dx0, dx1]; abel
  have hyk1_eq : y (k + 1) = yStar + ey + dy0 := by simp only [ey, dy0]; abel
  have hyk2_eq : y (k + 2) = yStar + ey + dy0 + dy1 := by simp only [ey, dy0, dy1]; abel
  have ht1_nn : 0 ≤ ((1 - θ) / 2) *
      ((f (x (k + 2))).toReal - (f (x (k + 1))).toReal -
        ⟪τ⁻¹ • (-dx0) - L.adjoint (yStar + ey), dx1⟫_ℝ) := by
    refine mul_nonneg (by linarith) ?_
    rw [hxk_eq, hyk_eq, real_inner_comm _ dx1] at hsub1
    linarith
  have ht2_nn : 0 ≤ (f xStar).toReal - (f (x (k + 1))).toReal -
      ⟪τ⁻¹ • (-dx0) - L.adjoint (yStar + ey), -(ex + dx0)⟫_ℝ := by
    rw [hxk_eq, hyk_eq, hxStar_eq, real_inner_comm _ (-(ex + dx0))] at hsub2
    linarith
  have ht3_nn : 0 ≤ ((1 - θ) / 2) *
      ((TauCeti.fenchelConjugate (innerₗ G) g (y (k + 2))).toReal -
        (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal -
        ⟪-θ • (L xStar + L ex) + σ⁻¹ • (yStar + ey) +
          (1 + θ) • (L xStar + L ex + L dx0) - σ⁻¹ • (yStar + ey + dy0), dy1⟫_ℝ) := by
    refine mul_nonneg (by linarith) ?_
    rw [hLxk_eq, hyk_eq, hLx1_eq, hyk1_eq, real_inner_comm _ dy1] at hsub3
    rw [hyk1_eq]
    linarith
  have ht4_nn : 0 ≤ (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
      (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal -
      ⟪-θ • (L xStar + L ex) + σ⁻¹ • (yStar + ey) +
        (1 + θ) • (L xStar + L ex + L dx0) - σ⁻¹ • (yStar + ey + dy0), -(ey + dy0)⟫_ℝ := by
    rw [hyStar_eq, hLxk_eq, hyk_eq, hLx1_eq, hyk1_eq, real_inner_comm _ (-(ey + dy0))] at hsub4
    rw [hyk1_eq]
    linarith
  have halg1 := lyapunov_unnormalized_alg L (τ := τ) (σ := σ) (θ := θ) ex dx0 dx1 ey dy0 dy1
    (L xStar) yStar
    (f (x (k + 1))).toReal (f (x (k + 2))).toReal (f xStar).toReal
    (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal
    (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 2))).toReal
    (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal
  have hden_p : 1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≠ 0 := by
    have hp := etaPlus_denom_pos hparam
    linarith
  have hden_m : 1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ) ≠ 0 := by
    have hm := etaMinus_denom_pos hparam
    linarith
  have halg2 := lyapunov_completed_square_alg L hτ hσ hden_p hden_m dx0 dx1 dy0 dy1
  have hEk := lyapunov_Ek_ge L hτ hθ0 hθ1 dx0 dx1
  have hV0_eq : lyapunov f g L τ σ θ xStar yStar x y k =
      (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (ex, ey)) -
        (1 / 4 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (dx0, dy0)) -
        ((1 - θ) / 2) * ((f (x (k + 1))).toReal +
          (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal +
          ⟪yStar, L xStar + L ex + L dx0⟫_ℝ -
          ⟪yStar + ey + dy0, L xStar⟫_ℝ -
          (f xStar).toReal - (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal) -
        ((1 - θ) / 2) * (⟪ey, L dx0⟫_ℝ - ⟪L ex, dy0⟫_ℝ) := by
    rw [lyapunov_def, realDualityGap_def, ← hLx1_eq, ← hyk1_eq]
  have hdx1_eq : x (k + 2) - x (k + 1) = dx1 := rfl
  have hdy1_eq : y (k + 2) - y (k + 1) = dy1 := rfl
  have hV1_eq : lyapunov f g L τ σ θ xStar yStar x y (k + 1) =
      (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (ex + dx0, ey + dy0)) -
        (1 / 4 : ℝ) * pdhgNormSq L τ σ θ (WithLp.toLp 2 (dx1, dy1)) -
        ((1 - θ) / 2) * ((f (x (k + 2))).toReal +
          (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 2))).toReal +
          ⟪yStar, L xStar + L ex + L dx0 + L dx1⟫_ℝ -
          ⟪yStar + ey + dy0 + dy1, L xStar⟫_ℝ -
          (f xStar).toReal - (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal) -
        ((1 - θ) / 2) * (⟪ey + dy0, L dx1⟫_ℝ - ⟪L ex + L dx0, dy1⟫_ℝ) := by
    rw [lyapunov_def, realDualityGap_def, hdx1_eq, hdy1_eq, hx1_eq, hy1_eq, hLx2_eq, hyk2_eq,
      map_add]
  have hgap1_eq : realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1)) =
      (f (x (k + 1))).toReal + (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal +
        ⟪yStar, L xStar + L ex + L dx0⟫_ℝ -
        ⟪yStar + ey + dy0, L xStar⟫_ℝ -
        (f xStar).toReal - (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal := by
    rw [realDualityGap_def, ← hLx1_eq, ← hyk1_eq]
  have hsq_p_nn : 0 ≤ ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2) *
      ‖(normalizedOp L ((Real.sqrt τ)⁻¹ • dx0) + (Real.sqrt σ)⁻¹ • dy1) -
        (((2 * (1 - θ) + (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) /
          ((1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) •
        (normalizedOp L ((Real.sqrt τ)⁻¹ • dx1) + (Real.sqrt σ)⁻¹ • dy0)‖ ^ 2 := by
    have hp := etaPlus_denom_pos hparam
    have h1p : 0 ≤ (1 + Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2 := by linarith
    positivity
  have hsq_m_nn : 0 ≤ ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2) *
      ‖(normalizedOp L ((Real.sqrt τ)⁻¹ • dx0) - (Real.sqrt σ)⁻¹ • dy1) -
        (((2 * (1 - θ) - (1 + θ) * (Real.sqrt (τ * σ) * ‖L‖)) / 4) /
          ((1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2)) •
        (normalizedOp L ((Real.sqrt τ)⁻¹ • dx1) - (Real.sqrt σ)⁻¹ • dy0)‖ ^ 2 := by
    have hm := etaMinus_denom_pos hparam
    have h1m : 0 ≤ (1 - Real.sqrt (τ * σ) * ‖L‖ * θ * (1 - θ)) / 2 := by linarith
    positivity
  have hK_smul : normalizedOp L ((Real.sqrt τ)⁻¹ • dx1) =
      (Real.sqrt τ)⁻¹ • normalizedOp L dx1 :=
    map_smul (normalizedOp L) (Real.sqrt τ)⁻¹ dx1
  dsimp only at halg1 halg2 hEk
  rw [hK_smul] at halg2 hsq_p_nn hsq_m_nn hEk
  rw [halg2] at halg1
  rw [hV0_eq, hV1_eq, hgap1_eq]
  exact lyapunov_inequality_assemble ht1_nn ht2_nn ht3_nn ht4_nn hEk hsq_p_nn hsq_m_nn halg1

end Papers.arxiv_2604_06423

end

end
