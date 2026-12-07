module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, Dick den Hertog,
   Ilker Birbil, "Linear Model Extraction via Factual and Counterfactual Queries",
   arXiv:2602.09748 (v1), https://arxiv.org/abs/2602.09748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09748.RobustRegions

import Mathlib.Tactic.FinCases

/-!
# Perspective Cone Vertex Bounds and Equal-Norm Touching Points

Formalization of Lemma 16, Corollary 17(i)–(iii), and the Appendix A.3 perspective-point proofs
from Section 5.2 of Daan Otto, Jannis Kurtz, Dick den Hertog, and Ilker Birbil, *Linear Model
Extraction via Factual and Counterfactual Queries* (`arXiv:2602.09748v2`), verified under
standard Lean axioms:

1. **General norm-ratio perspective cone vertex lemma (`Lemma 16`)**: proves the exact signed
   margin identity `rcf_perspective_point_margin_eq`, the sharp closed-halfspace sign bound
   `rcf_perspective_point` for `ρ * C ≤ d`, exact factual-query agreement under strict inequality
   `rcf_perspective_point_strict` (`ρ * C < d`), and exact factual-query agreement at `ρ * C ≤ d`
   when `factualQuery a b xF = 1` (`rcf_perspective_point_of_pos`).
2. **`ℓ_q` comparison specializations (`Corollary 17(i)–(ii)`)**: proves the sharp bounds
   `rcf_perspective_point_l1_lq*` (`N₁ = ℓ₁`, `N₂ = ℓ_q`, `1 ≤ q < ∞`, threshold
   `ρ * p ^ (1 - 1 / q)`), `rcf_perspective_point_l1_linf*` (`N₁ = ℓ₁`, `N₂ = ℓ_∞`, threshold
   `ρ * p`), and `rcf_perspective_point_linf_lq*` (`N₁ = ℓ_∞`, `N₂ = ℓ_q`, `1 ≤ q ≤ ∞`,
   threshold `ρ`).
3. **Equal-norm touching point (`Corollary 17(iii)`) and boundary counterexamples**: proves
   `rcf_touching_point_on_hyperplane` (`⟪a, xS⟫_ℝ - b = 0`, `N₁ (xS - xRCF) = ρ`, and
   `xS ∈ N₂.closedBall xRCF ρ` when `N₁ = N₂`), together with the planar boundary-equality
   counterexamples `counterexample_rcf_perspective_boundary`.

## Main declarations

* `Papers.arxiv_2602_09748.rcf_perspective_point_margin_eq`,
  `Papers.arxiv_2602_09748.rcf_perspective_point`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_strict`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_of_pos`.
* `Papers.arxiv_2602_09748.rcf_perspective_point_l1_lq`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_l1_lq_strict`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_l1_lq_of_pos`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_l1_linf`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_l1_linf_strict`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_l1_linf_of_pos`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_linf_lq`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_linf_lq_strict`,
  `Papers.arxiv_2602_09748.rcf_perspective_point_linf_lq_of_pos`.
* `Papers.arxiv_2602_09748.rcf_touching_point_on_hyperplane`,
  `Papers.arxiv_2602_09748.counterexample_rcf_perspective_boundary`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Lemma 16 (`\label{lem:perspective_point}`, `preprint_version.tex:643-645, 1000-1018`) and
Corollary 17(i)–(iii) (`\label{cor:N1N2}`, `preprint_version.tex:647-654, 1020-1022`).

## Formalization Notes

* **Boundary equality in Lemma 16 & Corollary 17(i)–(ii) (`preprint_version.tex:643-654, 1017`)**:
  Lemma 16 and Corollary 17(i)–(ii) claim that `xBar = xRCF - d • v` has the same classification
  as `xF` whenever `d ≥ ρ C` (respectively `d ≥ ρ p^{1 - 1/q}` and `d ≥ ρ`). Because the proof
  only yields `a^T xBar ≤ b` when `q_F(xF) = -1`, equality `d = ρ C` (or `d = ρ p^{1 - 1/q}`,
  `d = ρ`) allows `xBar` to land on the boundary `⟪a, xBar⟫_ℝ = b`, where
  `linearClassifier a b xBar = 1 ≠ -1 = linearClassifier a b xF`
  (`counterexample_rcf_perspective_boundary`). Exact classification equality holds under strict
  inequality (`*_strict`) or positive factual label (`*_of_pos`), while non-strict `≤ d` yields
  the sharp closed-halfspace sign bound (`rcf_perspective_point`, `rcf_perspective_point_l1_lq`,
  `rcf_perspective_point_l1_linf`, `rcf_perspective_point_linf_lq`).
-/

public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09748

variable {p : ℕ}

private lemma sq_factualQuery_persp (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : factualQuery a b x * factualQuery a b x = 1 := by simp

private lemma factualQuery_ne_zero_persp (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : factualQuery a b x ≠ 0 := by simp

private lemma lpSeminorm_top_fin2_persp (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.lpSeminorm (Fin 2) ∞ v = max |v.ofLp 0| |v.ofLp 1| := by
  apply le_antisymm
  · rw [EuclideanSpace.lpSeminorm_top_apply]
    refine ciSup_le fun i ↦ ?_; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_ <;>
      simpa [EuclideanSpace.lpSeminorm_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ v.ofLp) _

/-! ### 1. Perspective Cone Vertex Point (`Lemma 16`) -/

/-- Exact signed-margin identity along the normalized reverse-edit ray `xRCF - d • v`:
`factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) = d * N₁.dualInner a - ρ * N₂.dualInner a`. -/
theorem rcf_perspective_point_margin_eq {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) (d : ℝ) :
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) =
      d * N₁.dualInner a - ρ * N₂.dualInner a := by
  intro v
  let s : ℝ := factualQuery a b xF
  have hs2 : s * s = 1 := sq_factualQuery_persp a b xF
  have hne : xRCF - xF ≠ 0 := sub_ne_zero.mpr (hRCF.ne_self ha hN₂ hρ)
  have hnorm_ne : N₁ (xRCF - xF) ≠ 0 := hN₁.ne_zero_of_ne_zero hne
  have hd1_ne : N₁.dualInner a ≠ 0 := hN₁.dualInner_isNorm.ne_zero_of_ne_zero ha
  have hb := (optimality_conditions_rcf ha hN₁ hN₂ hρ hRCF).1
  have hstep := rcfStepSize_eq_neg_factualQuery_mul_norm ha hN₁ hN₂ hρ hRCF
  have hinner_diff : ⟪a, xRCF - xF⟫_ℝ = (-s) * N₁ (xRCF - xF) * N₁.dualInner a := by
    have hmul : rcfStepSize a b N₁ N₂ ρ xF * N₁.dualInner a =
        b - ⟪a, xF⟫_ℝ - s * ρ * N₂.dualInner a := by
      rw [rcfStepSize_apply, div_mul_cancel₀ _ hd1_ne]
    rw [hstep] at hmul; rw [inner_sub_right]; dsimp only [s] at hmul ⊢; linarith
  have hv_inner : ⟪a, v⟫_ℝ = -s * N₁.dualInner a := by
    dsimp only [v]; rw [real_inner_smul_right, hinner_diff]; field_simp [hnorm_ne]
  rw [inner_sub_right, real_inner_smul_right, hv_inner]
  change s * (⟪a, xRCF⟫_ℝ - d * (-s * N₁.dualInner a) - b) =
    d * N₁.dualInner a - ρ * N₂.dualInner a
  dsimp only [s]
  linear_combination -factualQuery a b xF * hb +
    (d * N₁.dualInner a - ρ * N₂.dualInner a) * hs2

/-- Perspective cone vertex lemma (closed-halfspace sign): if `N₂.dualInner w ≤ C * N₁.dualInner w`
for all `w` and `ρ * C ≤ d`, then `xRCF - d • ((N₁ (xRCF - xF))⁻¹ • (xRCF - xF))` lies in the
closed halfspace of `xF`. (At equality `d = ρ * C` with `q_F(xF) = -1`, the point can lie on the
boundary `⟪a, xBar⟫_ℝ = b`, where `factualQuery = 1 ≠ -1`; see
`counterexample_rcf_perspective_boundary`.) -/
theorem rcf_perspective_point {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ C d : ℝ} (hρ : 0 < ρ)
    (hC : ∀ w : EuclideanSpace ℝ (Fin p), N₂.dualInner w ≤ C * N₁.dualInner w)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) (hd : ρ * C ≤ d) :
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) ≥ 0 := by
  intro v
  have heq := rcf_perspective_point_margin_eq ha hN₁ hN₂ hρ hRCF d
  dsimp only at heq; rw [heq]
  nlinarith [hC a, hN₁.dualInner_isNorm.pos_of_ne_zero ha]

/-- Strict classification recovery along the reverse-edit ray: when `ρ * C < d`,
`factualQuery a b (xRCF - d • v) = factualQuery a b xF`. -/
theorem rcf_perspective_point_strict {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ C d : ℝ} (hρ : 0 < ρ)
    (hC : ∀ w : EuclideanSpace ℝ (Fin p), N₂.dualInner w ≤ C * N₁.dualInner w)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) (hd : ρ * C < d) :
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF := by
  intro v
  have heq := rcf_perspective_point_margin_eq ha hN₁ hN₂ hρ hRCF d
  dsimp only at heq
  have hstrict : 0 < factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) := by
    rw [heq]; nlinarith [hC a, hN₁.dualInner_isNorm.pos_of_ne_zero ha]
  simp only [factualQuery_apply] at hstrict ⊢
  rcases linearClassifier_eq_one_or_neg_one a b xF with hxF | hxF <;> rw [hxF] at hstrict ⊢
  · exact linearClassifier_eq_one_iff.mpr (by linarith)
  · exact linearClassifier_eq_neg_one_iff.mpr (by linarith)

/-- When `factualQuery a b xF = 1`, `factualQuery a b (xRCF - d • v) = factualQuery a b xF` holds
even at the boundary threshold `ρ * C ≤ d`. -/
theorem rcf_perspective_point_of_pos {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ C d : ℝ} (hρ : 0 < ρ)
    (hC : ∀ w : EuclideanSpace ℝ (Fin p), N₂.dualInner w ≤ C * N₁.dualInner w)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF)
    (hqF : factualQuery a b xF = 1) (hd : ρ * C ≤ d) :
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF := by
  intro v
  have hge := rcf_perspective_point ha hN₁ hN₂ hρ hC hRCF hd
  dsimp only at hge; rw [hqF, one_mul] at hge
  rw [hqF, factualQuery_apply, linearClassifier_eq_one_iff]; linarith

/-! ### 2. `ℓ_q` and `N₁ = N₂` Corollaries (`Corollary 17(i)–(iii)`) -/

/-- Perspective cone vertex bound for `N₁ = lpSeminorm (Fin p) 1` and
`N₂ = lpSeminorm (Fin p) (ENNReal.ofReal q)` (`1 ≤ q < ∞`): valid for all
`d ≥ ρ * (p : ℝ) ^ (1 - 1 / q)`. -/
theorem rcf_perspective_point_l1_lq {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] {ρ d : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) 1)
      ((EuclideanSpace.lpSeminorm (Fin p) (ENNReal.ofReal q)).closedBall 0 ρ) xF xRCF)
    (hd : ρ * (p : ℝ) ^ (1 - 1 / q) ≤ d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) 1 (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) ≥ 0 :=
  rcf_perspective_point ha (EuclideanSpace.isNorm_lpSeminorm 1)
    (EuclideanSpace.isNorm_lpSeminorm (ENNReal.ofReal q)) hρ
    (fun w ↦ by
      simpa using EuclideanSpace.dualInner_lpSeminorm_le_card_rpow_mul_dualInner_one hq w)
    hRCF hd

/-- Strict factual-query agreement for `N₁ = lpSeminorm (Fin p) 1` and
`N₂ = lpSeminorm (Fin p) (ENNReal.ofReal q)` (`1 ≤ q < ∞`) whenever
`ρ * (p : ℝ) ^ (1 - 1 / q) < d`. -/
theorem rcf_perspective_point_l1_lq_strict {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] {ρ d : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) 1)
      ((EuclideanSpace.lpSeminorm (Fin p) (ENNReal.ofReal q)).closedBall 0 ρ) xF xRCF)
    (hd : ρ * (p : ℝ) ^ (1 - 1 / q) < d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) 1 (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF :=
  rcf_perspective_point_strict ha (EuclideanSpace.isNorm_lpSeminorm 1)
    (EuclideanSpace.isNorm_lpSeminorm (ENNReal.ofReal q)) hρ
    (fun w ↦ by
      simpa using EuclideanSpace.dualInner_lpSeminorm_le_card_rpow_mul_dualInner_one hq w)
    hRCF hd

/-- Exact factual-query agreement for `N₁ = lpSeminorm (Fin p) 1` and
`N₂ = lpSeminorm (Fin p) (ENNReal.ofReal q)` (`1 ≤ q < ∞`) at `ρ * (p : ℝ) ^ (1 - 1 / q) ≤ d`
when `factualQuery a b xF = 1`. -/
theorem rcf_perspective_point_l1_lq_of_pos {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] {ρ d : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) 1)
      ((EuclideanSpace.lpSeminorm (Fin p) (ENNReal.ofReal q)).closedBall 0 ρ) xF xRCF)
    (hqF : factualQuery a b xF = 1) (hd : ρ * (p : ℝ) ^ (1 - 1 / q) ≤ d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) 1 (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF :=
  rcf_perspective_point_of_pos ha (EuclideanSpace.isNorm_lpSeminorm 1)
    (EuclideanSpace.isNorm_lpSeminorm (ENNReal.ofReal q)) hρ
    (fun w ↦ by
      simpa using EuclideanSpace.dualInner_lpSeminorm_le_card_rpow_mul_dualInner_one hq w)
    hRCF hqF hd

/-- Endpoint `q = ∞` perspective cone vertex bound for `N₁ = lpSeminorm (Fin p) 1` and
`N₂ = lpSeminorm (Fin p) ∞`: valid for all `d ≥ ρ * p`. -/
theorem rcf_perspective_point_l1_linf {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {ρ d : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) 1)
      ((EuclideanSpace.lpSeminorm (Fin p) ∞).closedBall 0 ρ) xF xRCF)
    (hd : ρ * (p : ℝ) ≤ d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) 1 (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) ≥ 0 :=
  rcf_perspective_point ha (EuclideanSpace.isNorm_lpSeminorm 1)
    (EuclideanSpace.isNorm_lpSeminorm ∞) hρ
    (fun w ↦ by simpa using EuclideanSpace.dualInner_lpSeminorm_top_le_card_mul_dualInner_one w)
    hRCF hd

/-- Endpoint `q = ∞` strict factual-query agreement for `N₁ = lpSeminorm (Fin p) 1` and
`N₂ = lpSeminorm (Fin p) ∞` whenever `ρ * p < d`. -/
theorem rcf_perspective_point_l1_linf_strict {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {ρ d : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) 1)
      ((EuclideanSpace.lpSeminorm (Fin p) ∞).closedBall 0 ρ) xF xRCF)
    (hd : ρ * (p : ℝ) < d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) 1 (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF :=
  rcf_perspective_point_strict ha (EuclideanSpace.isNorm_lpSeminorm 1)
    (EuclideanSpace.isNorm_lpSeminorm ∞) hρ
    (fun w ↦ by simpa using EuclideanSpace.dualInner_lpSeminorm_top_le_card_mul_dualInner_one w)
    hRCF hd

/-- Endpoint `q = ∞` exact factual-query agreement for `N₁ = lpSeminorm (Fin p) 1` and
`N₂ = lpSeminorm (Fin p) ∞` at `ρ * p ≤ d` when `factualQuery a b xF = 1`. -/
theorem rcf_perspective_point_l1_linf_of_pos {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {ρ d : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) 1)
      ((EuclideanSpace.lpSeminorm (Fin p) ∞).closedBall 0 ρ) xF xRCF)
    (hqF : factualQuery a b xF = 1) (hd : ρ * (p : ℝ) ≤ d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) 1 (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF :=
  rcf_perspective_point_of_pos ha (EuclideanSpace.isNorm_lpSeminorm 1)
    (EuclideanSpace.isNorm_lpSeminorm ∞) hρ
    (fun w ↦ by simpa using EuclideanSpace.dualInner_lpSeminorm_top_le_card_mul_dualInner_one w)
    hRCF hqF hd

/-- Perspective cone vertex bound for `N₁ = lpSeminorm (Fin p) ∞` and `N₂ = lpSeminorm (Fin p) q`
(`1 ≤ q ≤ ∞`): valid for all `d ≥ ρ`. -/
theorem rcf_perspective_point_linf_lq {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {ρ d : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) ∞)
      ((EuclideanSpace.lpSeminorm (Fin p) q).closedBall 0 ρ) xF xRCF)
    (hd : ρ ≤ d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) ∞ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b xF * (⟪a, xRCF - d • v⟫_ℝ - b) ≥ 0 :=
  rcf_perspective_point ha (EuclideanSpace.isNorm_lpSeminorm ∞)
    (EuclideanSpace.isNorm_lpSeminorm q) hρ (C := 1)
    (fun w ↦ by simpa using EuclideanSpace.dualInner_lpSeminorm_le_dualInner_top q w)
    hRCF (by linarith)

/-- Strict factual-query agreement for `N₁ = lpSeminorm (Fin p) ∞` and `N₂ = lpSeminorm (Fin p) q`
(`1 ≤ q ≤ ∞`) whenever `ρ < d`. -/
theorem rcf_perspective_point_linf_lq_strict {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {ρ d : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) ∞)
      ((EuclideanSpace.lpSeminorm (Fin p) q).closedBall 0 ρ) xF xRCF)
    (hd : ρ < d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) ∞ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF :=
  rcf_perspective_point_strict ha (EuclideanSpace.isNorm_lpSeminorm ∞)
    (EuclideanSpace.isNorm_lpSeminorm q) hρ (C := 1)
    (fun w ↦ by simpa using EuclideanSpace.dualInner_lpSeminorm_le_dualInner_top q w)
    hRCF (by linarith)

/-- Exact factual-query agreement for `N₁ = lpSeminorm (Fin p) ∞` and `N₂ = lpSeminorm (Fin p) q`
(`1 ≤ q ≤ ∞`) at `ρ ≤ d` when `factualQuery a b xF = 1`. -/
theorem rcf_perspective_point_linf_lq_of_pos {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {ρ d : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b (EuclideanSpace.lpSeminorm (Fin p) ∞)
      ((EuclideanSpace.lpSeminorm (Fin p) q).closedBall 0 ρ) xF xRCF)
    (hqF : factualQuery a b xF = 1) (hd : ρ ≤ d) :
    let v := (EuclideanSpace.lpSeminorm (Fin p) ∞ (xRCF - xF))⁻¹ • (xRCF - xF)
    factualQuery a b (xRCF - d • v) = factualQuery a b xF :=
  rcf_perspective_point_of_pos ha (EuclideanSpace.isNorm_lpSeminorm ∞)
    (EuclideanSpace.isNorm_lpSeminorm q) hρ (C := 1)
    (fun w ↦ by simpa using EuclideanSpace.dualInner_lpSeminorm_le_dualInner_top q w)
    hRCF hqF (by linarith)

/-- Exact hyperplane-touching point when `N₁ = N₂`: the boundary point
`xS = rcfTouchingPoint N₁ ρ xF xRCF` of `N₂.closedBall xRCF ρ` lies on the decision hyperplane
`⟪a, xS⟫_ℝ - b = 0` at `N₁`-distance `ρ` from `xRCF`. -/
theorem rcf_touching_point_on_hyperplane {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₁₂ : N₁ = N₂)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    let xS := rcfTouchingPoint N₁ ρ xF xRCF
    ⟪a, xS⟫_ℝ - b = 0 ∧ N₁ (xS - xRCF) = ρ ∧ xS ∈ N₂.closedBall xRCF ρ := by
  subst hN₁₂; intro xS
  have heq := rcf_perspective_point_margin_eq ha hN₁ hN₁ hρ hRCF ρ
  dsimp only at heq; rw [sub_self] at heq
  have hzero : ⟪a, xS⟫_ℝ - b = 0 := by
    dsimp only [xS]; rw [rcfTouchingPoint_apply]
    exact (mul_eq_zero.mp heq).resolve_left (factualQuery_ne_zero_persp a b xF)
  have hpos : 0 < N₁ (xRCF - xF) :=
    hN₁.pos_of_ne_zero (sub_ne_zero.mpr (hRCF.ne_self ha hN₁ hρ))
  have hdist : N₁ (xS - xRCF) = ρ := by
    have hsub : xS - xRCF = -(ρ • ((N₁ (xRCF - xF))⁻¹ • (xRCF - xF))) := by
      dsimp only [xS]; rw [rcfTouchingPoint_apply]; abel
    rw [hsub, map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hρ,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', mul_one]
  exact ⟨hzero, hdist, N₁.mem_closedBall.mpr hdist.le⟩

/-! ### 3. Boundary-Equality Counterexamples (`Lemma 16` & `Corollary 17(i)–(ii)`) -/

/-- Planar (`Fin 2`) boundary-equality counterexamples showing that equality `d = ρ * C`
(respectively `d = ρ * p^{1 - 1/q}`, `d = ρ`) in Lemma 16 and Corollary 17(i)–(ii)
(`preprint_version.tex:643-654`) need not preserve `factualQuery` when `q_F(xF) = -1`:
1. Lemma 16 & Corollary 17(i) (`q = ∞`): `a = !₂[1, 1]`, `b = 0`, `N₁ = ℓ₁`, `N₂ = ℓ_∞`,
   `ρ = 1`, `xF = !₂[-1, 0]`, `xRCF = !₂[2, 0]`, `d = 2 = ρ * 2` gives `xBar = 0` with
   `⟪a, xBar⟫_ℝ = 0 = b`, so `factualQuery a b xBar = 1 ≠ -1 = factualQuery a b xF`.
2. Corollary 17(i) for general `1 ≤ q < ∞`: `a = !₂[1, 1]`, `b = 0`, `N₁ = ℓ₁`, `N₂ = ℓ_q`,
   `ρ = 1`, `xF = !₂[-1, 0]`, `d = 2 ^ (1 - 1 / q)`, `xRCF = !₂[d, 0]` gives `xBar = 0`,
   `⟪a, xBar⟫_ℝ = b`, and `factualQuery a b xBar = 1 ≠ -1 = factualQuery a b xF`.
3. Corollary 17(ii) for all `1 ≤ q ≤ ∞`: `a = !₂[1, 0]`, `b = 0`, `N₁ = ℓ_∞`, `N₂ = ℓ_q`, `ρ = 1`,
   `xF = !₂[-1, 0]`, `xRCF = !₂[1, 0]`, `d = 1 = ρ` gives `xBar = 0`, `⟪a, xBar⟫_ℝ = b`, and
   `factualQuery a b xBar = 1 ≠ -1 = factualQuery a b xF`. -/
theorem counterexample_rcf_perspective_boundary :
    (let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
     let b : ℝ := 0
     let N₁ := EuclideanSpace.lpSeminorm (Fin 2) 1
     let N₂ := EuclideanSpace.lpSeminorm (Fin 2) ∞
     let ρ : ℝ := 1
     let xF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
     let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
     let d : ℝ := 2
     let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
     a ≠ 0 ∧ IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF ∧
       (∀ w, N₂.dualInner w ≤ (2 : ℝ) * N₁.dualInner w) ∧ d = ρ * 2 ∧
       xRCF - d • v = 0 ∧ ⟪a, xRCF - d • v⟫_ℝ = b ∧
       factualQuery a b xF = -1 ∧ factualQuery a b (xRCF - d • v) = 1 ∧
       factualQuery a b (xRCF - d • v) ≠ factualQuery a b xF) ∧
    (∀ (q : ℝ), 1 ≤ q → [Fact (1 ≤ ENNReal.ofReal q)] →
     let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
     let b : ℝ := 0
     let N₁ := EuclideanSpace.lpSeminorm (Fin 2) 1
     let N₂ := EuclideanSpace.lpSeminorm (Fin 2) (ENNReal.ofReal q)
     let ρ : ℝ := 1
     let xF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
     let d : ℝ := ρ * (2 : ℝ) ^ (1 - 1 / q)
     let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[d, 0]
     let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
     a ≠ 0 ∧ IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF ∧
       xRCF - d • v = 0 ∧ ⟪a, xRCF - d • v⟫_ℝ = b ∧
       factualQuery a b xF = -1 ∧ factualQuery a b (xRCF - d • v) = 1 ∧
       factualQuery a b (xRCF - d • v) ≠ factualQuery a b xF) ∧
    (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
     let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
     let b : ℝ := 0
     let N₁ := EuclideanSpace.lpSeminorm (Fin 2) ∞
     let N₂ := EuclideanSpace.lpSeminorm (Fin 2) q
     let ρ : ℝ := 1
     let xF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
     let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
     let d : ℝ := 1
     let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
     a ≠ 0 ∧ IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF ∧ d = ρ ∧
       xRCF - d • v = 0 ∧ ⟪a, xRCF - d • v⟫_ℝ = b ∧
       factualQuery a b xF = -1 ∧ factualQuery a b (xRCF - d • v) = 1 ∧
       factualQuery a b (xRCF - d • v) ≠ factualQuery a b xF) := by
  refine ⟨?_, ?_, ?_⟩
  · let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) 1
    let N₂ := EuclideanSpace.lpSeminorm (Fin 2) ∞
    let xF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    have ha : a ≠ 0 := fun h0 ↦ by
      have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
    have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
    have hN₂ : N₂.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
    have hd1_a : N₁.dualInner a = 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_one, lpSeminorm_top_fin2_persp]
      norm_num [a]
    have hd2_a : N₂.dualInner a = 2 := by
      dsimp only [N₂]; rw [EuclideanSpace.dualInner_lpSeminorm_top,
        EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [a]
    have hqF : factualQuery a 0 xF = -1 := by
      rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, xF]
    let e0 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    have hx_eq : xRCF = xF + rcfStepSize a 0 N₁ N₂ 1 xF • e0 := by
      have hstep : rcfStepSize a 0 N₁ N₂ 1 xF = 3 := by
        rw [rcfStepSize_apply, hqF, hd1_a, hd2_a, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [a, xF]
      rw [hstep]; ext i; fin_cases i <;> norm_num [xRCF, xF, e0]
    have hRCF : IsOptimalRCF a 0 N₁ (N₂.closedBall 0 1) xF xRCF := by
      refine hx_eq ▸ (rcf_direction_iff ha hN₁ hN₂ one_pos).mpr ⟨?_, ?_⟩
      · dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [e0]
      · rw [hd1_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, e0]
    have hnorm_diff : N₁ (xRCF - xF) = 3 := by
      dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]
      norm_num [xRCF, xF]
    have hxBar : xRCF - (2 : ℝ) • v = 0 := by
      dsimp only [v]; rw [hnorm_diff]; ext i; fin_cases i <;> norm_num [xRCF, xF]
    have hqBar : factualQuery a 0 (xRCF - (2 : ℝ) • v) = 1 := by
      rw [hxBar, factualQuery_apply, linearClassifier_eq_one_iff, inner_zero_right]
    refine ⟨ha, hRCF, fun w ↦ by
      simpa using EuclideanSpace.dualInner_lpSeminorm_top_le_card_mul_dualInner_one w,
      by norm_num, hxBar, by rw [hxBar, inner_zero_right], hqF, hqBar, by rw [hqF, hqBar]; norm_num⟩
  · intro q hq _
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) 1
    let N₂ := EuclideanSpace.lpSeminorm (Fin 2) (ENNReal.ofReal q)
    let xF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    let d : ℝ := 1 * (2 : ℝ) ^ (1 - 1 / q)
    let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[d, 0]
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    have ha : a ≠ 0 := fun h0 ↦ by
      have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
    have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
    have hN₂ : N₂.IsNorm := EuclideanSpace.isNorm_lpSeminorm (ENNReal.ofReal q)
    have hd1_a : N₁.dualInner a = 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_one, lpSeminorm_top_fin2_persp]
      norm_num [a]
    have hq_pos : 0 < q := zero_lt_one.trans_le hq
    have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    have hd_pos : 0 < d := by
      dsimp only [d]; rw [one_mul]; exact Real.rpow_pos_of_pos (by norm_num) _
    have hd2_a : N₂.dualInner a = d := by
      apply le_antisymm
      · have hle : N₂.dualInner a ≤
            ((Fintype.card (Fin 2) : ℝ) ^ (1 - 1 / q)) * N₁.dualInner a :=
          EuclideanSpace.dualInner_lpSeminorm_le_card_rpow_mul_dualInner_one hq a
        rw [Fintype.card_fin, hd1_a, mul_one] at hle
        dsimp only [d]; rw [one_mul]; exact hle
      · let u : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) ^ (-(1 / q)) • a
        have hN₂_a : N₂ a = (2 : ℝ) ^ (1 / q) := by
          dsimp only [N₂]; rw [EuclideanSpace.lpSeminorm_apply,
            PiLp.norm_eq_sum (by simpa [htoReal] using hq_pos)]
          simp only [htoReal, Fin.sum_univ_two, Real.norm_eq_abs]
          norm_num [a, Real.one_rpow]
        have hu_norm : N₂ u ≤ 1 := by
          dsimp only [u]; rw [map_smul_eq_mul, Real.norm_eq_abs, hN₂_a,
            abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
        have hu_inner : ⟪a, u⟫_ℝ = d := by
          dsimp only [u, d]; rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
          have h2 : (1 : ℝ) * 1 + 1 * 1 = (2 : ℝ) ^ (1 : ℝ) := by norm_num
          simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Real.inner_apply]
          rw [h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), one_mul]; ring_nf
        exact hu_inner ▸ hN₂.inner_le_dualInner_of_mem_closedBall a hu_norm
    have hqF : factualQuery a 0 xF = -1 := by
      rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, xF]
    let e0 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    have hx_eq : xRCF = xF + rcfStepSize a 0 N₁ N₂ 1 xF • e0 := by
      have hstep : rcfStepSize a 0 N₁ N₂ 1 xF = d + 1 := by
        rw [rcfStepSize_apply, hqF, hd1_a, hd2_a, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [a, xF]; ring
      rw [hstep]; ext i; fin_cases i <;> simp [xRCF, xF, e0]
    have hRCF : IsOptimalRCF a 0 N₁ (N₂.closedBall 0 1) xF xRCF := by
      refine hx_eq ▸ (rcf_direction_iff ha hN₁ hN₂ one_pos).mpr ⟨?_, ?_⟩
      · dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [e0]
      · rw [hd1_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, e0]
    have hnorm_diff : N₁ (xRCF - xF) = d + 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]
      change |d - -1| + |(0 : ℝ) - 0| = d + 1
      rw [sub_zero, abs_zero, add_zero, sub_neg_eq_add, abs_of_pos (by linarith)]
    have hxBar : xRCF - d • v = 0 := by
      dsimp only [v]; rw [hnorm_diff]; ext i; fin_cases i
      · change d - d * ((d + 1)⁻¹ * (d - -1)) = 0
        have hne : d + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      · simp [xRCF, xF]
    have hqBar : factualQuery a 0 (xRCF - d • v) = 1 := by
      rw [hxBar, factualQuery_apply, linearClassifier_eq_one_iff, inner_zero_right]
    exact ⟨ha, hRCF, hxBar, by rw [hxBar, inner_zero_right], hqF, hqBar,
      by rw [hqF, hqBar]; norm_num⟩
  · intro q _
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) ∞
    let N₂ := EuclideanSpace.lpSeminorm (Fin 2) q
    let xF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let v := (N₁ (xRCF - xF))⁻¹ • (xRCF - xF)
    have ha : a ≠ 0 := fun h0 ↦ by
      have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
    have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
    have hN₂ : N₂.IsNorm := EuclideanSpace.isNorm_lpSeminorm q
    have hd1_a : N₁.dualInner a = 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_top,
        EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [a]
    have hd2_a : N₂.dualInner a = 1 := by
      apply le_antisymm
      · have hle := EuclideanSpace.dualInner_lpSeminorm_le_dualInner_top q a
        have htop_a : (EuclideanSpace.lpSeminorm (Fin 2) ∞).dualInner a = 1 := by
          rw [EuclideanSpace.dualInner_lpSeminorm_top, EuclideanSpace.lpSeminorm_one_apply,
            Fin.sum_univ_two]; norm_num [a]
        exact hle.trans htop_a.le
      · have ha_norm : N₂ a ≤ 1 := by
          have hle := EuclideanSpace.lpSeminorm_le_lpSeminorm_one q a
          have h1 : EuclideanSpace.lpSeminorm (Fin 2) 1 a = 1 := by
            rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [a]
          exact hle.trans h1.le
        have hinner : ⟪a, a⟫_ℝ = 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
        exact hinner ▸ hN₂.inner_le_dualInner_of_mem_closedBall a ha_norm
    have hqF : factualQuery a 0 xF = -1 := by
      rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, xF]
    have hx_eq : xRCF = xF + rcfStepSize a 0 N₁ N₂ 1 xF • a := by
      have hstep : rcfStepSize a 0 N₁ N₂ 1 xF = 2 := by
        rw [rcfStepSize_apply, hqF, hd1_a, hd2_a, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [a, xF]
      rw [hstep]; ext i; fin_cases i <;> norm_num [xRCF, xF, a]
    have hRCF : IsOptimalRCF a 0 N₁ (N₂.closedBall 0 1) xF xRCF := by
      refine hx_eq ▸ (rcf_direction_iff ha hN₁ hN₂ one_pos).mpr ⟨?_, ?_⟩
      · dsimp only [N₁]; rw [lpSeminorm_top_fin2_persp]; norm_num [a]
      · rw [hd1_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
    have hnorm_diff : N₁ (xRCF - xF) = 2 := by
      dsimp only [N₁]; rw [lpSeminorm_top_fin2_persp]; norm_num [xRCF, xF]
    have hxBar : xRCF - (1 : ℝ) • v = 0 := by
      dsimp only [v]; rw [hnorm_diff]; ext i; fin_cases i <;> norm_num [xRCF, xF]
    have hqBar : factualQuery a 0 (xRCF - (1 : ℝ) • v) = 1 := by
      rw [hxBar, factualQuery_apply, linearClassifier_eq_one_iff, inner_zero_right]
    exact ⟨ha, hRCF, rfl, hxBar, by rw [hxBar, inner_zero_right], hqF, hqBar,
      by rw [hqF, hqBar]; norm_num⟩

end Papers.arxiv_2602_09748
