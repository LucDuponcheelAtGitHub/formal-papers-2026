module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.BoundaryAndEquilibria
public import Papers.arxiv_2610_22189.GlobalWellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Linear Growth and Concrete Global Well-Posedness for Straight Laminar Wellbores

This module verifies joint continuity, global `ℓ^1`-Lipschitz continuity, and the global linear
growth hypothesis of `WellboreGeometry.pdeRiemannSource` for
constant-inclination wellbore sections (`θ_p'(z) = 0`) with laminar viscous drag, and combines
this with `thm_global_wellPosedness` and `linearBoundaryMap` to establish global existence and
uniqueness for both open-pipe and closed-pipe boundary configurations of Section 3.2.1 and
Appendix B.2 of
`arXiv:2610.22189v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_22189.WellboreGeometry.pdeRiemannSource_linearGrowth_of_straight_laminar`:
  joint continuity, global `ℓ^1`-Lipschitz continuity, and global linear growth of
  `G.pdeRiemannSource` for constant-inclination pipes under `laminarViscousDrag`.
* `Papers.arxiv_2610_22189.WellboreGeometry.global_wellPosedness_of_straight_laminar`:
  global existence and uniqueness of generalised solutions for straight-inclination wellbores with
  laminar viscous drag and affine boundary maps (including `openPipeBoundaryMap` and
  `closedPipeBoundaryMap`, ).

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.1
  (, lines 600–616) and Appendix B.2 (, lines
  1897–2034).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix

namespace WellboreGeometry

private lemma abs_div_le_mul {x d B : ℝ} (hd : 0 < d) (hB : 1 / d ≤ B) : |x / d| ≤ B * |x| := by
  rw [abs_div, abs_of_pos hd, div_eq_mul_inv, mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_right hB (abs_nonneg x)

private lemma exists_nonneg_bound_on_Icc {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ∃ B ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |φ z| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  exact ⟨max 0 B, le_max_left _ _, fun z hz ↦ (hB z hz).trans (le_max_right _ _)⟩

private lemma mul_three_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 ≤ (1 + a) * (1 + b) * (1 + c) ∧
      a * c ≤ (1 + a) * (1 + b) * (1 + c) ∧
      a * b ≤ (1 + a) * (1 + b) * (1 + c) :=
  ⟨by nlinarith [mul_nonneg ha hb],
    by nlinarith [mul_nonneg ha hb, mul_nonneg hb hc],
    by nlinarith [mul_nonneg ha hb, mul_nonneg hb hc]⟩

private lemma l1NormW_eq_norm_toLp (v : Fin 8 → ℝ) : l1NormW v = ‖WithLp.toLp 1 v‖ := by
  rw [l1NormW_eq_sum, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- For any wellbore geometry with constant pipe inclination (`θ_p'(z) = 0` on `[0, 1]`, e.g.,
vertical or horizontal wells) and linear laminar viscous drags `laminarViscousDrag`,
`G.pdeRiemannSource` is jointly continuous, globally `ℓ^1`-Lipschitz, and satisfies the global
linear growth condition. -/
theorem pdeRiemannSource_linearGrowth_of_straight_laminar (G : WellboreGeometry)
    (n₁ n₂ : ℕ) (kFricP kFricA kFricB : ℝ)
    (hθp_flat : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z) :
    let Dp := laminarViscousDrag G.Ap G.dHydP kFricP
    let Da := laminarViscousDrag G.Aa G.dHydA kFricA
    let Db := laminarViscousDrag G.Ab G.dHydB kFricB
    ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) ∧
    (∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1,
      ∀ (X₁ : FrBDIdx n₁ n₂ → ℝ) (w₁ : Fin 8 → ℝ) (X₂ : FrBDIdx n₁ n₂ → ℝ) (w₂ : Fin 8 → ℝ),
      l1NormW (G.pdeRiemannSource Dp Da Db X₁ w₁ z - G.pdeRiemannSource Dp Da Db X₂ w₂ z) ≤
        L_G * l1NormState (X₁ - X₂) (w₁ - w₂)) ∧
    (∃ M_G ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ),
      l1NormW (G.pdeRiemannSource Dp Da Db X w z) ≤ M_G + L_G * l1NormState X w) := by
  intro Dp Da Db
  let Q : Set ((FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ) := univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hAp := G.hAp_c1.continuousOn; have hAi := G.hAi_c1.continuousOn
  have hAs := G.hAs_c1.continuousOn; have hAa := G.hAa_c1.continuousOn
  have hAb := G.hAb_c1.continuousOn; have hdp := G.hdp_c1.continuousOn
  have hdai := G.hdai_c1.continuousOn; have hdao := G.hdao_c1.continuousOn
  have hdb := G.hdb_c1.continuousOn; have hθp := G.hθp_cont
  have hdAp := G.hAp_c1.continuousOn_derivWithin hu le_rfl
  have hdAi := G.hAi_c1.continuousOn_derivWithin hu le_rfl
  have hdAs := G.hAs_c1.continuousOn_derivWithin hu le_rfl
  have hdAa := G.hAa_c1.continuousOn_derivWithin hu le_rfl
  have hdAb := G.hAb_c1.continuousOn_derivWithin hu le_rfl
  have hcl_c : ContinuousOn G.annulusClingingFactor (Icc 0 1) :=
    (continuousOn_const.div (continuousOn_const.mul ((hdao.div hdai fun z hz ↦
        (G.hdai_pos hz).ne').log fun z hz ↦ (div_pos (G.hdao_pos hz) (G.hdai_pos hz)).ne'))
      fun z hz ↦ (G.annulusClinging_denoms_pos hz).1.ne').sub
      ((hdai.pow 2).div ((hdao.pow 2).sub (hdai.pow 2))
        fun z hz ↦ (G.annulusClinging_denoms_pos hz).2.ne')
  let cp (z : ℝ) := G.Ap z * kFricP / G.dp z ^ 2
  let ca (z : ℝ) := G.Aa z * kFricA / (G.dao z - G.dai z) ^ 2
  let cb (z : ℝ) := G.Ab z * kFricB / G.db z ^ 2
  let aiw (z : ℝ) := G.dai z / (G.dao z + G.dai z)
  let cX (z : ℝ) := (G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) / (G.ρs * G.As z)
  have hcp_c : ContinuousOn cp (Icc 0 1) :=
    (hAp.mul continuousOn_const).div (hdp.pow 2) fun z hz ↦ (pow_pos (G.hdp_pos z hz) 2).ne'
  have hca_c : ContinuousOn ca (Icc 0 1) :=
    (hAa.mul continuousOn_const).div ((hdao.sub hdai).pow 2)
      fun z hz ↦ (pow_pos (G.hdHydA_pos hz) 2).ne'
  have hcb_c : ContinuousOn cb (Icc 0 1) :=
    (hAb.mul continuousOn_const).div (hdb.pow 2) fun z hz ↦ (pow_pos (G.hdb_pos z hz) 2).ne'
  have haiw_c : ContinuousOn aiw (Icc 0 1) :=
    hdai.div (hdao.add hdai) fun z hz ↦ (add_pos (G.hdao_pos hz) (G.hdai_pos hz)).ne'
  have hcX_c : ContinuousOn cX (Icc 0 1) :=
    ((continuousOn_const.mul hAs).mul (Real.continuous_sin.comp_continuousOn hθp)).div
      (continuousOn_const.mul hAs) fun z hz ↦ (mul_pos G.hρs (G.hAs_pos hz)).ne'
  have hZ : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 1) →
      ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦ φ q.2.2) Q := fun hφ ↦
    hφ.comp (continuous_snd.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.2
  have hW : ∀ j : Fin 8,
      ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦ q.2.1 j) Q := fun j ↦
    ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousOn
  have hU_c : ∀ j : Fin 8, ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      (G.LMatrix q.2.2 *ᵥ q.2.1) j) Q := fun j ↦ by
    fin_cases j
    · exact ((continuousOn_const.div (continuousOn_const.mul (hZ hAp)) fun _ hq ↦
          (mul_pos two_pos (G.hAp_pos hq.2.2)).ne').mul ((hW 0).sub (hW 4))).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).1
    · exact (((hW 0).add (hW 4)).div_const 2).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.1
    · exact ((continuousOn_const.div (continuousOn_const.mul (hZ hAa)) fun _ hq ↦
          (mul_pos two_pos (G.hAa_pos _ hq.2.2)).ne').mul ((hW 1).sub (hW 5))).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.2.1
    · exact (((hW 1).add (hW 5)).div_const 2).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.2.2.1
    · exact ((continuousOn_const.div (continuousOn_const.mul (hZ hAb)) fun _ hq ↦
          (mul_pos two_pos (G.hAb_pos _ hq.2.2)).ne').mul ((hW 2).sub (hW 6))).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.2.2.2.1
    · exact (((hW 2).add (hW 6)).div_const 2).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.2.2.2.2.1
    · exact (continuousOn_const.mul ((hW 7).sub (hW 3))).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.2.2.2.2.2.1
    · exact (((hW 3).add (hW 7)).div_const 2).congr fun q _ ↦
        (G.LMatrix_mulVec_apply q.2.2 q.2.1).2.2.2.2.2.2.2
  let sc : ℝ := Real.sqrt (G.β / G.ρ)
  have hrow0 : ∀ (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ),
      G.pdeRiemannSource Dp Da Db X w z 0 = G.Ap z * G.grav * Real.cos (G.θp z) -
        G.Ap z / G.ρ * (cp z * ((G.LMatrix z *ᵥ w) 1 / G.Ap z - (G.LMatrix z *ᵥ w) 7)) +
        (w 0 - w 4) / (2 * G.Ap z * G.Ls) * sc * derivWithin G.Ap (Icc 0 1) z :=
    fun X w z ↦ by
      change G.Ap z * G.grav * Real.cos (G.θp z) - G.Ap z / G.ρ *
        (G.Ap z * kFricP * ((G.LMatrix z *ᵥ w) 1 / G.Ap z - (G.LMatrix z *ᵥ w) 7) / G.dp z ^ 2) +
        (w 0 - w 4) / (2 * G.Ap z * G.Ls) * sc * derivWithin G.Ap (Icc 0 1) z = _
      dsimp only [cp]; ring
  have hrow1 : ∀ (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) {z : ℝ}, z ∈ Icc (0 : ℝ) 1 →
      G.pdeRiemannSource Dp Da Db X w z 1 = G.Aa z * G.grav * Real.cos (G.θp z) -
        G.Aa z / G.ρ * (ca z * ((G.LMatrix z *ᵥ w) 3 / G.Aa z -
          G.annulusClingingFactor z * (G.LMatrix z *ᵥ w) 7)) +
        (w 1 - w 5) / (2 * G.Aa z * G.Ls) * sc * derivWithin G.Aa (Icc 0 1) z :=
    fun X w {z} hz ↦ by
      let va := G.relVelAnnulus ((G.LMatrix z *ᵥ w) 3) ((G.LMatrix z *ᵥ w) 7) z
      change G.Aa z * G.grav * Real.cos (G.θp z) -
        G.Aa z / G.ρ * (G.annulusInnerDrag Da va z + G.annulusOuterDrag Da va z) +
        (w 1 - w 5) / (2 * G.Aa z * G.Ls) * sc * derivWithin G.Aa (Icc 0 1) z = _
      rw [G.annulusInnerDrag_add_annulusOuterDrag Da va hz]
      change G.Aa z * G.grav * Real.cos (G.θp z) - G.Aa z / G.ρ *
        (G.Aa z * kFricA * ((G.LMatrix z *ᵥ w) 3 / G.Aa z -
          G.annulusClingingFactor z * (G.LMatrix z *ᵥ w) 7) / (G.dao z - G.dai z) ^ 2) +
        (w 1 - w 5) / (2 * G.Aa z * G.Ls) * sc * derivWithin G.Aa (Icc 0 1) z = _
      dsimp only [ca]; ring
  have hrow2 : ∀ (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ),
      G.pdeRiemannSource Dp Da Db X w z 2 = G.Ab z * G.grav * Real.cos (G.θb z) -
        G.Ab z / G.ρ * (cb z * ((G.LMatrix z *ᵥ w) 5 / G.Ab z)) +
        (w 2 - w 6) / (2 * G.Ab z * G.Lb) * sc * derivWithin G.Ab (Icc 0 1) z :=
    fun X w z ↦ by
      change G.Ab z * G.grav * Real.cos (G.θb z) - G.Ab z / G.ρ *
        (G.Ab z * kFricB * ((G.LMatrix z *ᵥ w) 5 / G.Ab z) / G.db z ^ 2) +
        (w 2 - w 6) / (2 * G.Ab z * G.Lb) * sc * derivWithin G.Ab (Icc 0 1) z = _
      dsimp only [cb]; ring
  have hrow3 : ∀ (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) {z : ℝ}, z ∈ Icc (0 : ℝ) 1 →
      G.pdeRiemannSource Dp Da Db X w z 3 =
        (G.LMatrix z *ᵥ w) 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
        cX z * X (.inl ()) + G.grav * Real.cos (G.θp z) +
        1 / (G.ρs * G.As z * G.Ls) * ((G.LMatrix z *ᵥ w) 2 * derivWithin G.Ai (Icc 0 1) z -
          (G.LMatrix z *ᵥ w) 0 * derivWithin G.Ap (Icc 0 1) z) +
        (G.Ap z * (cp z * ((G.LMatrix z *ᵥ w) 1 / G.Ap z - (G.LMatrix z *ᵥ w) 7)) +
          G.Aa z * (aiw z * (ca z * ((G.LMatrix z *ᵥ w) 3 / G.Aa z -
            G.annulusClingingFactor z * (G.LMatrix z *ᵥ w) 7)))) / (G.As z * G.ρs) :=
    fun X w {z} hz ↦ by
      change (G.LMatrix z *ᵥ w) 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
        (((G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) +
          G.effectiveTension (G.LMatrix z *ᵥ w) z / G.Ls * derivWithin G.θp (Icc 0 1) z) *
          X (.inl ())) / (G.ρs * G.As z) + G.grav * Real.cos (G.θp z) +
        1 / (G.ρs * G.As z * G.Ls) * ((G.LMatrix z *ᵥ w) 2 * derivWithin G.Ai (Icc 0 1) z -
          (G.LMatrix z *ᵥ w) 0 * derivWithin G.Ap (Icc 0 1) z) +
        (G.Ap z * (G.Ap z * kFricP * ((G.LMatrix z *ᵥ w) 1 / G.Ap z - (G.LMatrix z *ᵥ w) 7) /
            G.dp z ^ 2) + G.Aa z * (G.dai z / (G.dao z + G.dai z) *
          (G.Aa z * kFricA * ((G.LMatrix z *ᵥ w) 3 / G.Aa z - G.annulusClingingFactor z *
            (G.LMatrix z *ᵥ w) 7) / (G.dao z - G.dai z) ^ 2))) / (G.As z * G.ρs) = _
      rw [(hθp_flat z hz).derivWithin (hu z hz)]; dsimp only [cX, cp, ca, aiw]; ring
  have hsym : ∀ (m : Fin 8) (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ),
      G.pdeRiemannSource Dp Da Db X w z m =
        G.pdeRiemannSource Dp Da Db X w z ⟨m.1 % 4, by omega⟩ := fun m _ _ _ ↦ by
    fin_cases m <;> rfl
  have hcosθp := hZ (Real.continuous_cos.comp_continuousOn hθp)
  have hcosθb := hZ (Real.continuous_cos.comp_continuousOn G.hθb_cont)
  have hdp_c : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      cp q.2.2 * ((G.LMatrix q.2.2 *ᵥ q.2.1) 1 / G.Ap q.2.2 - (G.LMatrix q.2.2 *ᵥ q.2.1) 7)) Q :=
    (hZ hcp_c).mul (((hU_c 1).div (hZ hAp) fun _ hq ↦ (G.hAp_pos hq.2.2).ne').sub (hU_c 7))
  have hda_c : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      ca q.2.2 * ((G.LMatrix q.2.2 *ᵥ q.2.1) 3 / G.Aa q.2.2 -
        G.annulusClingingFactor q.2.2 * (G.LMatrix q.2.2 *ᵥ q.2.1) 7)) Q :=
    (hZ hca_c).mul (((hU_c 3).div (hZ hAa) fun _ hq ↦ (G.hAa_pos _ hq.2.2).ne').sub
      ((hZ hcl_c).mul (hU_c 7)))
  have hc0 : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2 0) Q :=
    ((((hZ hAp).mul continuousOn_const).mul hcosθp).sub (((hZ hAp).div_const _).mul hdp_c)).add
      (((((hW 0).sub (hW 4)).div ((continuousOn_const.mul (hZ hAp)).mul continuousOn_const)
        fun _ hq ↦ (mul_pos (mul_pos two_pos (G.hAp_pos hq.2.2)) G.hLs).ne').mul
        continuousOn_const).mul (hZ hdAp)) |>.congr fun q _ ↦ hrow0 q.1 q.2.1 q.2.2
  have hc1 : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2 1) Q :=
    ((((hZ hAa).mul continuousOn_const).mul hcosθp).sub (((hZ hAa).div_const _).mul hda_c)).add
      (((((hW 1).sub (hW 5)).div ((continuousOn_const.mul (hZ hAa)).mul continuousOn_const)
        fun _ hq ↦ (mul_pos (mul_pos two_pos (G.hAa_pos _ hq.2.2)) G.hLs).ne').mul
        continuousOn_const).mul (hZ hdAa)) |>.congr fun q hq ↦ hrow1 q.1 q.2.1 hq.2.2
  have hc2 : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2 2) Q :=
    ((((hZ hAb).mul continuousOn_const).mul hcosθb).sub
      (((hZ hAb).div_const _).mul ((hZ hcb_c).mul ((hU_c 5).div (hZ hAb) fun _ hq ↦
        (G.hAb_pos _ hq.2.2).ne')))).add
      (((((hW 2).sub (hW 6)).div ((continuousOn_const.mul (hZ hAb)).mul continuousOn_const)
        fun _ hq ↦ (mul_pos (mul_pos two_pos (G.hAb_pos _ hq.2.2)) G.hLb).ne').mul
        continuousOn_const).mul (hZ hdAb)) |>.congr fun q _ ↦ hrow2 q.1 q.2.1 q.2.2
  have hc3 : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2 3) Q := by
    have hd_s : ∀ q ∈ Q, G.ρs * G.As q.2.2 * G.Ls ≠ 0 := fun q hq ↦
      (mul_pos (mul_pos G.hρs (G.hAs_pos hq.2.2)) G.hLs).ne'
    have hd_a : ∀ q ∈ Q, G.As q.2.2 * G.ρs ≠ 0 :=
      fun q hq ↦ (mul_pos (G.hAs_pos hq.2.2) G.hρs).ne'
    have hden_c : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
        G.ρs * G.As q.2.2 * G.Ls) Q := (continuousOn_const.mul (hZ hAs)).mul continuousOn_const
    refine ((((((hU_c 6).div hden_c hd_s).mul (hZ hdAs)).add ((hZ hcX_c).mul
        ((continuous_apply (.inl () : FrBDIdx n₁ n₂)).comp continuous_fst).continuousOn)).add
      (continuousOn_const.mul hcosθp)).add ((continuousOn_const.div hden_c hd_s).mul
        (((hU_c 2).mul (hZ hdAi)).sub ((hU_c 0).mul (hZ hdAp))))).add
      ((((hZ hAp).mul hdp_c).add ((hZ hAa).mul ((hZ haiw_c).mul hda_c))).div
        ((hZ hAs).mul continuousOn_const) hd_a) |>.congr fun q hq ↦ hrow3 q.1 q.2.1 hq.2.2
  have hjoint : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2) Q := by
    rw [continuousOn_pi]; intro m
    have h4 : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
        G.pdeRiemannSource Dp Da Db q.1 q.2.1 q.2.2 ⟨m.1 % 4, by omega⟩) Q := by
      fin_cases m <;> first | exact hc0 | exact hc1 | exact hc2 | exact hc3
    exact h4.congr fun q _ ↦ hsym m q.1 q.2.1 q.2.2
  let φlist : Fin 18 → ℝ → ℝ := ![fun z ↦ 1 / G.Ap z, fun z ↦ 1 / G.Aa z, fun z ↦ 1 / G.Ab z,
    fun z ↦ 1 / G.As z, G.Ap, G.Aa, G.Ab, G.annulusClingingFactor, cp, ca, cb, aiw, cX,
    derivWithin G.Ap (Icc 0 1), derivWithin G.Ai (Icc 0 1), derivWithin G.As (Icc 0 1),
    derivWithin G.Aa (Icc 0 1), derivWithin G.Ab (Icc 0 1)]
  have hφ_c : ∀ k : Fin 18, ContinuousOn (φlist k) (Icc 0 1) := fun k ↦ by
    fin_cases k
    · exact continuousOn_const.div hAp fun z hz ↦ (G.hAp_pos hz).ne'
    · exact continuousOn_const.div hAa fun z hz ↦ (G.hAa_pos z hz).ne'
    · exact continuousOn_const.div hAb fun z hz ↦ (G.hAb_pos z hz).ne'
    · exact continuousOn_const.div hAs fun z hz ↦ (G.hAs_pos hz).ne'
    · exact hAp
    · exact hAa
    · exact hAb
    · exact hcl_c
    · exact hcp_c
    · exact hca_c
    · exact hcb_c
    · exact haiw_c
    · exact hcX_c
    · exact hdAp
    · exact hdAi
    · exact hdAs
    · exact hdAa
    · exact hdAb
  obtain ⟨B_sum, _, hBsum⟩ := exists_nonneg_bound_on_Icc
    (continuousOn_finsetSum Finset.univ fun k _ ↦ (hφ_c k).abs)
  let Bz : ℝ := max 1 B_sum
  have hBz1 : 1 ≤ Bz := le_max_left _ _
  have hBz_nn : 0 ≤ Bz := by linarith
  have hφ_le : ∀ (k : Fin 18) {z : ℝ}, z ∈ Icc (0 : ℝ) 1 → |φlist k z| ≤ Bz := fun k {z} hz ↦
    (Finset.single_le_sum (f := fun j : Fin 18 ↦ |φlist j z|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k)).trans <| (le_abs_self _).trans <| (hBsum z hz).trans (le_max_right _ _)
  let BL : ℝ := 1 + G.Zf * Bz + G.Zs
  have hBL_nn : 0 ≤ BL := by have := G.hZf_pos; have := G.hZs_pos; positivity
  have hU_bd : ∀ z ∈ Icc (0 : ℝ) 1, ∀ (w : Fin 8 → ℝ) (j : Fin 8),
      |(G.LMatrix z *ᵥ w) j| ≤ BL * l1NormW w := fun z hz w j ↦ by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := G.LMatrix_mulVec_apply z w
    have hZf := G.hZf_pos; have hZs := G.hZs_pos; have hWnn := l1W_nn w
    have hw_pm : ∀ a b : Fin 8, |w a - w b| ≤ 2 * l1NormW w ∧ |w a + w b| ≤ 2 * l1NormW w :=
      fun a b ↦ ⟨(abs_sub _ _).trans (by linarith [abs_le_l1W w a, abs_le_l1W w b]),
        (abs_add_le _ _).trans (by linarith [abs_le_l1W w a, abs_le_l1W w b])⟩
    have hZ_term : ∀ {A : ℝ} (a b : Fin 8), 0 < A → 1 / A ≤ Bz →
        |G.Zf / (2 * A) * (w a - w b)| ≤ BL * l1NormW w := fun {A} a b hA hiA ↦ by
      rw [abs_mul, abs_of_pos (div_pos hZf (mul_pos two_pos hA)),
        show G.Zf / (2 * A) = G.Zf * (1 / A) / 2 by ring]
      have h1 : G.Zf * (1 / A) ≤ BL := by
        have := mul_le_mul_of_nonneg_left hiA hZf.le; dsimp only [BL]; linarith
      have h2 : |w a - w b| / 2 ≤ l1NormW w := by linarith [(hw_pm a b).1]
      exact (show G.Zf * (1 / A) / 2 * |w a - w b| = (G.Zf * (1 / A)) * (|w a - w b| / 2) by
        ring) ▸ mul_le_mul h1 h2 (by positivity) hBL_nn
    have havg : ∀ (a b : Fin 8), |(w a + w b) / 2| ≤ BL * l1NormW w := fun a b ↦ by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h1 : 1 ≤ BL := by dsimp only [BL]; linarith [mul_nonneg hZf.le hBz_nn]
      have h2 : |w a + w b| / 2 ≤ l1NormW w := by linarith [(hw_pm a b).2]
      exact le_trans h2 (le_mul_of_one_le_left hWnn h1)
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact h0 ▸ hZ_term 0 4 (G.hAp_pos hz) ((le_abs_self _).trans (hφ_le 0 hz))
    | 1 => exact h1 ▸ havg 0 4
    | 2 => exact h2 ▸ hZ_term 1 5 (G.hAa_pos z hz) ((le_abs_self _).trans (hφ_le 1 hz))
    | 3 => exact h3 ▸ havg 1 5
    | 4 => exact h4 ▸ hZ_term 2 6 (G.hAb_pos z hz) ((le_abs_self _).trans (hφ_le 2 hz))
    | 5 => exact h5 ▸ havg 2 6
    | 6 =>
      rw [show (⟨6, hj⟩ : Fin 8) = 6 from rfl, h6, abs_mul,
        abs_of_pos (div_pos hZs (two_pos : (0 : ℝ) < 2))]
      have h1 : G.Zs ≤ BL := by dsimp only [BL]; linarith [mul_nonneg hZf.le hBz_nn]
      have h2 : |w 7 - w 3| / 2 ≤ l1NormW w := by linarith [(hw_pm 7 3).1]
      exact (show G.Zs / 2 * |w 7 - w 3| = G.Zs * (|w 7 - w 3| / 2) by ring) ▸
        mul_le_mul h1 h2 (by positivity) hBL_nn
    | 7 => exact h7 ▸ havg 3 7
  let invR : ℝ := 1 / G.ρ + 1 / G.ρs + 1 / G.Ls + 1 / G.Lb + 1 / (G.ρs * G.Ls)
  have hinvR_nn : 0 ≤ invR := by
    have := G.hρ; have := G.hρs; have := G.hLs; have := G.hLb; positivity
  have hsc_nn : 0 ≤ sc := Real.sqrt_nonneg _
  obtain ⟨hM1, hM_iBL, hM_iSc⟩ := mul_three_bounds hinvR_nn hsc_nn hBL_nn
  let M_fac : ℝ := (1 + invR) * (1 + sc) * (1 + BL)
  have hMB_nn : 0 ≤ M_fac * Bz ^ 5 := mul_nonneg (zero_le_one.trans hM1) (pow_nonneg hBz_nn 5)
  let L_row : ℝ := 10 * M_fac * Bz ^ 5
  have h8L_nn : 0 ≤ 8 * L_row := by dsimp only [L_row]; linarith
  have hlip_row : ∀ z ∈ Icc (0 : ℝ) 1, ∀ (X₁ : FrBDIdx n₁ n₂ → ℝ) (w₁ : Fin 8 → ℝ)
      (X₂ : FrBDIdx n₁ n₂ → ℝ) (w₂ : Fin 8 → ℝ) (r : Fin 4),
      |G.pdeRiemannSource Dp Da Db X₁ w₁ z ⟨r.1, by omega⟩ -
        G.pdeRiemannSource Dp Da Db X₂ w₂ z ⟨r.1, by omega⟩| ≤
        L_row * l1NormState (X₁ - X₂) (w₁ - w₂) := fun z hz X₁ w₁ X₂ w₂ r ↦ by
    let dX := X₁ - X₂; let dw := w₁ - w₂; let du := G.LMatrix z *ᵥ dw; let S := l1NormState dX dw
    have hdu_j : ∀ j : Fin 8, (G.LMatrix z *ᵥ w₁) j - (G.LMatrix z *ᵥ w₂) j = du j := fun j ↦
      congrFun (Matrix.mulVec_sub _ _ _).symm j
    have hS_nn : 0 ≤ S := l1S_nn dX dw
    have hdu_le : ∀ j, |du j| ≤ BL * S := fun j ↦
      (hU_bd z hz dw j).trans (mul_le_mul_of_nonneg_left (l1W_le_S dX dw) hBL_nn)
    have hρp := G.hρ; have hρsp := G.hρs; have hLsp := G.hLs; have hLbp := G.hLb
    have hAp0 := G.hAp_pos hz; have hAa0 := G.hAa_pos z hz
    have hAb0 := G.hAb_pos z hz; have hAs0 := G.hAs_pos hz
    have d1 : 0 ≤ 1 / G.ρ := by positivity
    have d2 : 0 ≤ 1 / G.ρs := by positivity
    have d3 : 0 ≤ 1 / G.Ls := by positivity
    have d4 : 0 ≤ 1 / G.Lb := by positivity
    have d5 : 0 ≤ 1 / (G.ρs * G.Ls) := by positivity
    have hiρ : 1 / G.ρ ≤ invR := by dsimp only [invR]; linarith
    have hiρs : 1 / G.ρs ≤ invR := by dsimp only [invR]; linarith
    have hiLs : 1 / G.Ls ≤ invR := by dsimp only [invR]; linarith
    have hiLb : 1 / G.Lb ≤ invR := by dsimp only [invR]; linarith
    have hiρsLs : 1 / (G.ρs * G.Ls) ≤ invR := by dsimp only [invR]; linarith
    have hpow : ∀ k ≤ 5, Bz ^ k ≤ Bz ^ 5 := fun k hk ↦ pow_le_pow_right₀ hBz1 hk
    have hlift : ∀ {c : ℝ} {k : ℕ}, 0 ≤ c → c ≤ M_fac → k ≤ 5 → c * Bz ^ k ≤ M_fac * Bz ^ 5 :=
      fun {c k} hc hcm hk ↦ mul_le_mul hcm (hpow k hk) (by positivity) (zero_le_one.trans hM1)
    have hdragP : |cp z * (du 1 / G.Ap z - du 7)| ≤ 2 * Bz ^ 2 * BL * S := by
      rw [abs_mul]
      have hq := (abs_div_le_mul hAp0 ((le_abs_self _).trans (hφ_le 0 hz))).trans
        (mul_le_mul_of_nonneg_left (hdu_le 1) hBz_nn)
      have h1 : |du 1 / G.Ap z - du 7| ≤ 2 * Bz * (BL * S) := (abs_sub _ _).trans <|
        (add_le_add hq ((hdu_le 7).trans (le_mul_of_one_le_left (mul_nonneg hBL_nn hS_nn) hBz1)))
          |>.trans_eq (by ring)
      exact (mul_le_mul (hφ_le 8 hz) h1 (abs_nonneg _) hBz_nn).trans_eq (by ring)
    have hdragA : |ca z * (du 3 / G.Aa z - G.annulusClingingFactor z * du 7)| ≤
        2 * Bz ^ 2 * BL * S := by
      rw [abs_mul]
      have hq := (abs_div_le_mul hAa0 ((le_abs_self _).trans (hφ_le 1 hz))).trans
        (mul_le_mul_of_nonneg_left (hdu_le 3) hBz_nn)
      have hc : |G.annulusClingingFactor z * du 7| ≤ Bz * (BL * S) := by
        rw [abs_mul]; exact mul_le_mul (hφ_le 7 hz) (hdu_le 7) (abs_nonneg _) hBz_nn
      have h1 : |du 3 / G.Aa z - G.annulusClingingFactor z * du 7| ≤ 2 * Bz * (BL * S) :=
        (abs_sub _ _).trans ((add_le_add hq hc).trans_eq (by ring))
      exact (mul_le_mul (hφ_le 9 hz) h1 (abs_nonneg _) hBz_nn).trans_eq (by ring)
    have hgeom : ∀ (a b : Fin 8) (A L dA : ℝ), 0 < A → 0 < L → 1 / A ≤ Bz → 1 / L ≤ invR →
        |dA| ≤ Bz → |(dw a - dw b) / (2 * A * L) * sc * dA| ≤ invR * sc * Bz ^ 2 * S :=
      fun a b A L dA hA hL hiA hiL hdA ↦ by
        rw [show (dw a - dw b) / (2 * A * L) * sc * dA =
            ((dw a - dw b) / 2) * (1 / L) * sc * ((1 / A) * dA) by field_simp [hA.ne', hL.ne']]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_pos (div_pos one_pos hL), abs_of_nonneg hsc_nn, abs_of_pos (div_pos one_pos hA)]
        have h1 : |dw a - dw b| / 2 ≤ S := by
          have hab := abs_sub (dw a) (dw b)
          linarith [abs_le_l1W dw a, abs_le_l1W dw b, l1W_le_S dX dw]
        have h2 : 1 / A * |dA| ≤ Bz ^ 2 := by
          rw [sq]; exact mul_le_mul hiA hdA (abs_nonneg _) hBz_nn
        have h3 : (|dw a - dw b| / 2) * (1 / L) * sc ≤ S * invR * sc :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 hiL (by positivity) hS_nn) hsc_nn
        exact (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq (by ring)
    rcases r with ⟨r, hr⟩
    match r with
    | 0 =>
      rw [show (⟨0, by omega⟩ : Fin 8) = 0 from rfl, hrow0 X₁ w₁ z, hrow0 X₂ w₂ z,
        show (_ - G.Ap z / G.ρ * (cp z * ((G.LMatrix z *ᵥ w₁) 1 / G.Ap z -
            (G.LMatrix z *ᵥ w₁) 7)) + _) - (_ - G.Ap z / G.ρ * (cp z *
            ((G.LMatrix z *ᵥ w₂) 1 / G.Ap z - (G.LMatrix z *ᵥ w₂) 7)) + _) =
            -(G.Ap z * (1 / G.ρ) * (cp z * (du 1 / G.Ap z - du 7))) +
            (dw 0 - dw 4) / (2 * G.Ap z * G.Ls) * sc * derivWithin G.Ap (Icc 0 1) z by
          rw [← hdu_j 1, ← hdu_j 7]; simp only [dw, Pi.sub_apply]; ring]
      have ht1 : |-(G.Ap z * (1 / G.ρ) * (cp z * (du 1 / G.Ap z - du 7)))| ≤
          2 * (invR * BL) * Bz ^ 3 * S := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hAp0, abs_of_pos (div_pos one_pos hρp)]
        exact (mul_le_mul (mul_le_mul ((le_abs_self _).trans (hφ_le 4 hz)) hiρ (by positivity)
          hBz_nn) hdragP (abs_nonneg _) (mul_nonneg hBz_nn hinvR_nn)).trans_eq (by ring)
      have ht2 := hgeom 0 4 (G.Ap z) G.Ls _ hAp0 hLsp ((le_abs_self _).trans (hφ_le 0 hz)) hiLs
        (hφ_le 13 hz)
      have hc : 2 * (invR * BL) * Bz ^ 3 + invR * sc * Bz ^ 2 ≤ L_row := by
        have p1 := hlift (mul_nonneg hinvR_nn hBL_nn) hM_iBL (k := 3) (by omega)
        have p2 := hlift (mul_nonneg hinvR_nn hsc_nn) hM_iSc (k := 2) (by omega)
        dsimp only [L_row]; linarith
      exact (abs_add_le _ _).trans <| (add_le_add ht1 ht2).trans <| by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc hS_nn
    | 1 =>
      rw [show (⟨1, by omega⟩ : Fin 8) = 1 from rfl, hrow1 X₁ w₁ hz, hrow1 X₂ w₂ hz,
        show (_ - G.Aa z / G.ρ * (ca z * ((G.LMatrix z *ᵥ w₁) 3 / G.Aa z -
            G.annulusClingingFactor z * (G.LMatrix z *ᵥ w₁) 7)) + _) -
            (_ - G.Aa z / G.ρ * (ca z * ((G.LMatrix z *ᵥ w₂) 3 / G.Aa z -
            G.annulusClingingFactor z * (G.LMatrix z *ᵥ w₂) 7)) + _) =
            -(G.Aa z * (1 / G.ρ) * (ca z * (du 3 / G.Aa z - G.annulusClingingFactor z * du 7))) +
            (dw 1 - dw 5) / (2 * G.Aa z * G.Ls) * sc * derivWithin G.Aa (Icc 0 1) z by
          rw [← hdu_j 3, ← hdu_j 7]; simp only [dw, Pi.sub_apply]; ring]
      have ht1 : |-(G.Aa z * (1 / G.ρ) * (ca z * (du 3 / G.Aa z -
          G.annulusClingingFactor z * du 7)))| ≤ 2 * (invR * BL) * Bz ^ 3 * S := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hAa0, abs_of_pos (div_pos one_pos hρp)]
        exact (mul_le_mul (mul_le_mul ((le_abs_self _).trans (hφ_le 5 hz)) hiρ (by positivity)
          hBz_nn) hdragA (abs_nonneg _) (mul_nonneg hBz_nn hinvR_nn)).trans_eq (by ring)
      have ht2 := hgeom 1 5 (G.Aa z) G.Ls _ hAa0 hLsp ((le_abs_self _).trans (hφ_le 1 hz)) hiLs
        (hφ_le 16 hz)
      have hc : 2 * (invR * BL) * Bz ^ 3 + invR * sc * Bz ^ 2 ≤ L_row := by
        have p1 := hlift (mul_nonneg hinvR_nn hBL_nn) hM_iBL (k := 3) (by omega)
        have p2 := hlift (mul_nonneg hinvR_nn hsc_nn) hM_iSc (k := 2) (by omega)
        dsimp only [L_row]; linarith
      exact (abs_add_le _ _).trans <| (add_le_add ht1 ht2).trans <| by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc hS_nn
    | 2 =>
      rw [show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, hrow2 X₁ w₁ z, hrow2 X₂ w₂ z,
        show (_ - G.Ab z / G.ρ * (cb z * ((G.LMatrix z *ᵥ w₁) 5 / G.Ab z)) + _) -
            (_ - G.Ab z / G.ρ * (cb z * ((G.LMatrix z *ᵥ w₂) 5 / G.Ab z)) + _) =
            -(1 / G.ρ * (cb z * du 5)) +
            (dw 2 - dw 6) / (2 * G.Ab z * G.Lb) * sc * derivWithin G.Ab (Icc 0 1) z by
          rw [← hdu_j 5]; simp only [dw, Pi.sub_apply]; field_simp [hAb0.ne']; ring]
      have ht1 : |-(1 / G.ρ * (cb z * du 5))| ≤ (invR * BL) * Bz * S := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (div_pos one_pos hρp)]
        exact (mul_le_mul hiρ (mul_le_mul (hφ_le 10 hz) (hdu_le 5) (abs_nonneg _) hBz_nn)
          (by positivity) hinvR_nn).trans_eq (by ring)
      have ht2 := hgeom 2 6 (G.Ab z) G.Lb _ hAb0 hLbp ((le_abs_self _).trans (hφ_le 2 hz)) hiLb
        (hφ_le 17 hz)
      have hc : invR * BL * Bz + invR * sc * Bz ^ 2 ≤ L_row := by
        have p1 : invR * BL * Bz ≤ M_fac * Bz ^ 5 := by
          simpa using hlift (mul_nonneg hinvR_nn hBL_nn) hM_iBL (k := 1) (by omega)
        have p2 := hlift (mul_nonneg hinvR_nn hsc_nn) hM_iSc (k := 2) (by omega)
        dsimp only [L_row]; linarith
      exact (abs_add_le _ _).trans <| (add_le_add ht1 ht2).trans <| by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc hS_nn
    | 3 =>
      rw [show (⟨3, by omega⟩ : Fin 8) = 3 from rfl, hrow3 X₁ w₁ hz, hrow3 X₂ w₂ hz,
        show (_ + cX z * X₁ (.inl ()) + G.grav * Real.cos (G.θp z) + _ + _) -
            (_ + cX z * X₂ (.inl ()) + G.grav * Real.cos (G.θp z) + _ + _) =
            cX z * dX (.inl ()) +
            ((1 / (G.ρs * G.Ls)) * (1 / G.As z) * (du 6 * derivWithin G.As (Icc 0 1) z +
              du 2 * derivWithin G.Ai (Icc 0 1) z - du 0 * derivWithin G.Ap (Icc 0 1) z) +
            (1 / G.ρs) * (1 / G.As z) * (G.Ap z * (cp z * (du 1 / G.Ap z - du 7)) +
              G.Aa z * (aiw z * (ca z * (du 3 / G.Aa z - G.annulusClingingFactor z * du 7))))) by
          rw [← hdu_j 0, ← hdu_j 1, ← hdu_j 2, ← hdu_j 3, ← hdu_j 6, ← hdu_j 7]
          simp only [dX, Pi.sub_apply]; field_simp [hρsp.ne', hAs0.ne', hLsp.ne']; ring]
      have ht1 : |cX z * dX (.inl ())| ≤ Bz * S := by
        rw [abs_mul]; exact mul_le_mul (hφ_le 12 hz) ((abs_le_l1X dX _).trans (l1X_le_S _ _))
          (abs_nonneg _) hBz_nn
      have hpr : ∀ (j : Fin 8) (k : Fin 18), |du j * φlist k z| ≤ BL * Bz * S := fun j k ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hdu_le j) (hφ_le k hz) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      have h3p : |du 6 * derivWithin G.As (Icc 0 1) z + du 2 * derivWithin G.Ai (Icc 0 1) z -
          du 0 * derivWithin G.Ap (Icc 0 1) z| ≤ 3 * BL * Bz * S := by
        have htri := abs_add_le (du 6 * derivWithin G.As (Icc 0 1) z)
          (du 2 * derivWithin G.Ai (Icc 0 1) z)
        have p15 : |du 6 * derivWithin G.As (Icc 0 1) z| ≤ BL * Bz * S := hpr 6 15
        have p14 : |du 2 * derivWithin G.Ai (Icc 0 1) z| ≤ BL * Bz * S := hpr 2 14
        have p13 : |du 0 * derivWithin G.Ap (Icc 0 1) z| ≤ BL * Bz * S := hpr 0 13
        exact (abs_sub _ _).trans (by linarith)
      have ht2 : |(1 / (G.ρs * G.Ls)) * (1 / G.As z) * (du 6 * derivWithin G.As (Icc 0 1) z +
          du 2 * derivWithin G.Ai (Icc 0 1) z - du 0 * derivWithin G.Ap (Icc 0 1) z)| ≤
          3 * (invR * BL) * Bz ^ 2 * S := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (mul_pos hρsp hLsp)),
          abs_of_pos (div_pos one_pos hAs0)]
        exact (mul_le_mul (mul_le_mul hiρsLs ((le_abs_self _).trans (hφ_le 3 hz))
          (div_pos one_pos hAs0).le hinvR_nn) h3p (abs_nonneg _)
          (mul_nonneg hinvR_nn hBz_nn)).trans_eq (by ring)
      have hdg : |G.Ap z * (cp z * (du 1 / G.Ap z - du 7)) + G.Aa z * (aiw z *
          (ca z * (du 3 / G.Aa z - G.annulusClingingFactor z * du 7)))| ≤
          (2 * Bz ^ 3 + 2 * Bz ^ 4) * BL * S := by
        have q1 : |G.Ap z * (cp z * (du 1 / G.Ap z - du 7))| ≤ 2 * Bz ^ 3 * BL * S := by
          rw [abs_mul, abs_of_pos hAp0]
          exact (mul_le_mul ((le_abs_self _).trans (hφ_le 4 hz)) hdragP (abs_nonneg _)
            hBz_nn).trans_eq (by ring)
        have q2 : |G.Aa z * (aiw z * (ca z * (du 3 / G.Aa z - G.annulusClingingFactor z * du 7)))|
            ≤ 2 * Bz ^ 4 * BL * S := by
          have haiw_z : |aiw z| ≤ Bz := hφ_le 11 hz
          rw [abs_mul, abs_mul, abs_of_pos hAa0, ← mul_assoc]
          exact (mul_le_mul (mul_le_mul ((le_abs_self _).trans (hφ_le 5 hz)) haiw_z
            (abs_nonneg _) hBz_nn) hdragA (abs_nonneg _) (mul_nonneg hBz_nn hBz_nn)).trans_eq
              (by ring)
        exact (abs_add_le _ _).trans (by linarith)
      have ht3 : |(1 / G.ρs) * (1 / G.As z) * (G.Ap z * (cp z * (du 1 / G.Ap z - du 7)) +
          G.Aa z * (aiw z * (ca z * (du 3 / G.Aa z - G.annulusClingingFactor z * du 7))))| ≤
          (2 * (invR * BL) * Bz ^ 4 + 2 * (invR * BL) * Bz ^ 5) * S := by
        rw [abs_mul, abs_mul,
          abs_of_pos (div_pos one_pos hρsp), abs_of_pos (div_pos one_pos hAs0)]
        exact (mul_le_mul (mul_le_mul hiρs ((le_abs_self _).trans (hφ_le 3 hz))
          (div_pos one_pos hAs0).le hinvR_nn) hdg (abs_nonneg _)
          (mul_nonneg hinvR_nn hBz_nn)).trans_eq (by ring)
      have hc : Bz + 3 * (invR * BL) * Bz ^ 2 +
          (2 * (invR * BL) * Bz ^ 4 + 2 * (invR * BL) * Bz ^ 5) ≤ L_row := by
        have p0 : Bz ≤ M_fac * Bz ^ 5 := by simpa using hlift zero_le_one hM1 (k := 1) (by omega)
        have p2 := hlift (mul_nonneg hinvR_nn hBL_nn) hM_iBL (k := 2) (by omega)
        have p4 := hlift (mul_nonneg hinvR_nn hBL_nn) hM_iBL (k := 4) (by omega)
        have p5 := hlift (mul_nonneg hinvR_nn hBL_nn) hM_iBL (k := 5) le_rfl
        dsimp only [L_row]; linarith
      refine ((abs_add_le _ _).trans (add_le_add ht1 ((abs_add_le _ _).trans
        (add_le_add ht2 ht3)))).trans ?_
      rw [← add_mul, ← add_mul, ← add_assoc]; exact mul_le_mul_of_nonneg_right hc hS_nn
  have hlip : ∀ z ∈ Icc (0 : ℝ) 1, ∀ (X₁ : FrBDIdx n₁ n₂ → ℝ) (w₁ : Fin 8 → ℝ)
      (X₂ : FrBDIdx n₁ n₂ → ℝ) (w₂ : Fin 8 → ℝ),
      l1NormW (G.pdeRiemannSource Dp Da Db X₁ w₁ z - G.pdeRiemannSource Dp Da Db X₂ w₂ z) ≤
        8 * L_row * l1NormState (X₁ - X₂) (w₁ - w₂) := fun z hz X₁ w₁ X₂ w₂ ↦
    (l1NormW_le_eight_mul (C := L_row * l1NormState (X₁ - X₂) (w₁ - w₂)) fun m ↦ by
      rw [Pi.sub_apply, hsym m X₁ w₁ z, hsym m X₂ w₂ z]
      exact hlip_row z hz X₁ w₁ X₂ w₂ ⟨m.1 % 4, by omega⟩).trans_eq (by ring)
  let Xz : FrBDIdx n₁ n₂ → ℝ := 0
  obtain ⟨M₀, hM₀_nn, hM₀b⟩ := exists_nonneg_bound_on_Icc <| cont_l1W.comp_continuousOn <|
    hjoint.comp ((continuous_const (y := Xz)).prodMk
      ((continuous_const (y := (0 : Fin 8 → ℝ))).prodMk continuous_id)).continuousOn
      fun _ hz ↦ ⟨trivial, trivial, hz⟩
  refine ⟨hjoint, ⟨8 * L_row, h8L_nn, hlip⟩, M₀, hM₀_nn, 8 * L_row, h8L_nn,
    fun z hz X w ↦ ?_⟩
  let G0 := G.pdeRiemannSource Dp Da Db Xz 0 z
  have htri := l1W_add_le (G.pdeRiemannSource Dp Da Db X w z - G0) G0
  rw [sub_add_cancel] at htri
  have h0 : l1NormW G0 ≤ M₀ := (le_abs_self _).trans (hM₀b z hz)
  have h1 : l1NormW (G.pdeRiemannSource Dp Da Db X w z - G0) ≤
      8 * L_row * l1NormState X w := by simpa [G0, Xz] using hlip z hz X w Xz 0
  linarith

/-- Concrete global well-posedness of the offshore drilling PDE-ODE interconnection with
constant pipe inclination (`θ_p'(z) = 0`), laminar viscous drags, locally Lipschitz
Coulomb-Stribeck law `μ`, and any affine boundary map `linearBoundaryMap Hmat Bmat` (including
both `G.openPipeBoundaryMap` and `G.closedPipeBoundaryMap`). -/
theorem global_wellPosedness_of_straight_laminar (G : WellboreGeometry)
    {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂) (kFricP kFricA kFricB : ℝ)
    (Hmat : Matrix (Fin 8) (Fin 8) ℝ) (Bmat : Matrix (Fin 8) (Fin 3) ℝ)
    (hθp_flat : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {U : ℝ → Fin 3 → ℝ} (hU_cont : ContinuousOn U (Ici 0))
    (hU_bd : ∃ MU ≥ 0, ∀ t ≥ 0, ∀ j : Fin 3, |U t j| ≤ MU)
    {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1)) (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible (linearBoundaryMap Hmat Bmat) w₀ (U 0)) :
    let Dp := laminarViscousDrag G.Ap G.dHydP kFricP
    let Da := laminarViscousDrag G.Aa G.dHydA kFricA
    let Db := laminarViscousDrag G.Ab G.dHydB kFricB
    ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R)
        (G.pdeRiemannSource Dp Da Db) (linearBoundaryMap Hmat Bmat) U X₀ w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource R)
          (G.pdeRiemannSource Dp Da Db) (linearBoundaryMap Hmat Bmat) U X₀ w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) := by
  intro Dp Da Db
  obtain ⟨hF_cont, hF_lip⟩ := frbdRiemannSource_locallyLipschitz R hμ_lip
  obtain ⟨hG_cont, ⟨L_G, hLG_nn, hGL⟩, hG_lin⟩ :=
    G.pdeRiemannSource_linearGrowth_of_straight_laminar n₁ n₂ kFricP kFricA kFricB hθp_flat
  obtain ⟨MU, hMU_nn, hU_le⟩ := hU_bd
  have hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (linearBoundaryMap Hmat Bmat a₁ b₁ u - linearBoundaryMap Hmat Bmat a₂ b₂ u) ≤
        L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|) :=
    ⟨linearBoundaryLipConst Hmat, linearBoundaryLipConst_nonneg Hmat, fun a₁ b₁ a₂ b₂ u ↦ by
      rw [l1NormW_eq_norm_toLp]
      refine (norm_linearBoundaryMap_sub_le Hmat Bmat a₁ a₂ b₁ b₂ u).trans_eq ?_
      rw [norm_toLp_one_packBoundaryVec]
      simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]⟩
  have hH_bd : ∃ M_H ≥ 0, ∀ t ≥ 0, l1NormW (linearBoundaryMap Hmat Bmat 0 0 (U t)) ≤ M_H :=
    ⟨(∑ r : Fin 8, ∑ j : Fin 3, |Bmat r j|) * MU,
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMU_nn,
      fun t ht ↦ by
        rw [l1NormW_eq_norm_toLp]
        exact norm_linearBoundaryMap_zero_le Hmat Bmat (fun s hs j ↦ hU_le s hs j) ht⟩
  exact thm_global_wellPosedness R G.waveSpeed_pos hF_cont hF_lip hG_cont
    (fun _ _ ↦ ⟨L_G, hLG_nn, fun z hz X₁ w₁ X₂ w₂ _ _ ↦ hGL z hz X₁ w₁ X₂ w₂⟩) hG_lin
    (continuous_linearBoundaryMap Hmat Bmat) hH_lip hU_cont hH_bd hX₀_cont hw₀_cont hcompat

end WellboreGeometry

end Papers.arxiv_2610_22189
