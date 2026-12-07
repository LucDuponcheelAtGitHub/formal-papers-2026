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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2602_09748.Regions
public import Papers.arxiv_2602_09748.RobustCounterfactuals

/-!
# Robust Counterfactual Uncertainty Sets, Classification Regions, and Touching Points

Formalization of Section 5.2 (Classification Regions under Robust Counterfactual Queries: relaxed
and strict RCF uncertainty sets, induced regions, and the `N₁ = N₂` touching-point reformulation)
of Daan Otto, Jannis Kurtz, Dick den Hertog, and Ilker Birbil, *Linear Model Extraction via Factual
and Counterfactual Queries* (`arXiv:2602.09748v2`), verified under standard Lean axioms (see
`Papers.arxiv_2602_09748.PerspectiveBounds` for Lemma 16 and Corollary 17):

1. **Relaxed and strict RCF uncertainty sets**: defines `rcfUncertaintySet` and
   `rcfStrictUncertaintySet` with signed subgradient multipliers `0 < lam` on `J₀` and `lam < 0`
   on `J₁`, proves negation-swap duality, convexity of `rcfUncertaintySet`, soundness
   (`mem_rcfStrictUncertaintySet_true_params`), and the unscaled-subgradient counterexample
   (`counterexample_rcf_unscaled_subgradient`).
2. **RCF-induced classification regions**: defines `rcfNoRegion`, `rcfYesRegion`,
   `rcfStrictNoRegion`, and `rcfStrictYesRegion`, proving swap duality, convexity, closedness,
   soundness, and monotonicity (`factualNoRegion ⊆ rcfNoRegion ⊆ rcfStrictNoRegion` and `'Yes'`
   counterparts).
3. **Equal-norm touching-point reformulation (`N₁ = N₂`)**: defines `rcfTouchingPoint`,
   `rcfTouchingUncertaintySet`, `rcfTouchingNoRegion`, and `rcfTouchingYesRegion`, proving
   exact equality `rcfTouchingUncertaintySet = rcfStrictUncertaintySet` (and corresponding region
   equalities) when `N₁ = N₂` and `xRCF j ≠ xData j` on `J₀ ∪ J₁`.

## Main declarations

* `Papers.arxiv_2602_09748.rcfUncertaintySet`,
  `Papers.arxiv_2602_09748.rcfStrictUncertaintySet`,
  `Papers.arxiv_2602_09748.rcfStrictUncertaintySet_subset_rcfUncertaintySet`,
  `Papers.arxiv_2602_09748.mem_rcfStrictUncertaintySet_true_params`,
  `Papers.arxiv_2602_09748.counterexample_rcf_unscaled_subgradient`.
* `Papers.arxiv_2602_09748.rcfNoRegion`, `Papers.arxiv_2602_09748.rcfYesRegion`,
  `Papers.arxiv_2602_09748.rcfStrictNoRegion`, `Papers.arxiv_2602_09748.rcfStrictYesRegion`,
  `Papers.arxiv_2602_09748.factualNoRegion_subset_rcfNoRegion`,
  `Papers.arxiv_2602_09748.rcfNoRegion_subset_rcfStrictNoRegion`.
* `Papers.arxiv_2602_09748.rcfTouchingPoint`,
  `Papers.arxiv_2602_09748.rcfTouchingUncertaintySet`,
  `Papers.arxiv_2602_09748.rcfTouchingUncertaintySet_eq_rcfStrictUncertaintySet`,
  `Papers.arxiv_2602_09748.rcfTouchingNoRegion`,
  `Papers.arxiv_2602_09748.rcfTouchingYesRegion`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Section 5.2 (`preprint_version.tex:592-635, 656`), uncertainty sets and regions
(`\label{eq:RCF_J0}`–`\label{eq:RCF_sg}`, `preprint_version.tex:596-635`), and the `N₁ = N₂`
touching-point reformulation (`preprint_version.tex:656`).

## Formalization Notes

* **Unscaled subgradient constraint (`\label{eq:RCF_sg}`, `preprint_version.tex:602, 611, 626`)**:
  the printed definitions of `\mathcal{U}^{RCF}` and `\overline{\mathcal{U}}^{RCF}` write
  `a ∈ ∂ f(x_{RCF}^{(j)} - x^{(j)})` without a scalar multiplier `λ`. By
  `Seminorm.IsNorm.mem_subdifferential_innerₗ_iff`, every subgradient of `N₁` has
  `N₁.dualInner ≤ 1`, so true parameters `(a, b)` with `N₁.dualInner a > 1` fail unscaled
  subgradient membership (`counterexample_rcf_unscaled_subgradient`). Consistent with Lemma 10
  (`optimality_conditions_rcf_signed`), `rcfUncertaintySet`, `rcfStrictUncertaintySet`, and
  `rcfTouchingUncertaintySet` use `∃ lam > 0` (`J₀`) and `∃ lam < 0` (`J₁`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2602_09748

variable {p : ℕ}

/-! ### 1. Relaxed and Strict RCF Parameter Uncertainty Sets -/

/-- Relaxed RCF parameter uncertainty set combining factual halfspace constraints, robustness-ball
separation inequalities on `N₂.closedBall (xRCF j) ρ`, and cone-consistent subgradient membership
in `∂ N₁ (xRCF j - xData j)`. -/
def rcfUncertaintySet {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p) × ℝ) :=
  {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
    (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
    (∀ j ∈ J₀, (∀ z ∈ N₂.closedBall (xRCF j) ρ, 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
      ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
    (∀ j ∈ J₁, (∀ z ∈ N₂.closedBall (xRCF j) ρ, ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
      ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j))}

theorem rcfUncertaintySet_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, (∀ z ∈ N₂.closedBall (xRCF j) ρ, 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
          ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
        (∀ j ∈ J₁, (∀ z ∈ N₂.closedBall (xRCF j) ρ, ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
          ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal))
            (xRCF j - xData j))} := by
  rfl

@[simp, grind =]
theorem mem_rcfUncertaintySet_iff {ι : Type*} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι} {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, (∀ z ∈ N₂.closedBall (xRCF j) ρ, 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
          ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
        (∀ j ∈ J₁, (∀ z ∈ N₂.closedBall (xRCF j) ρ, ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
          ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) := by
  rfl

/-- Negating `(a, b)` swaps `(I₀, J₀)` and `(I₁, J₁)` in `rcfUncertaintySet`. -/
theorem neg_mem_rcfUncertaintySet_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    -ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ab ∈ rcfUncertaintySet N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF := by
  rw [mem_rcfUncertaintySet_iff, mem_rcfUncertaintySet_iff]
  constructor
  · rintro ⟨hI₀, hI₁, hJ₀, hJ₁⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hI₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2 at h
      rw [inner_neg_left] at h; linarith
    · have h := hI₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0 at h
      rw [inner_neg_left] at h; linarith
    · rcases hJ₁ j hj with ⟨hb, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, -lam, by linarith, ?_⟩
      · have h := hb z hz; change ⟪-ab.1, z⟫_ℝ - -ab.2 ≤ 0 at h
        rw [inner_neg_left] at h; linarith
      · simpa [neg_smul, smul_neg] using hsub
    · rcases hJ₀ j hj with ⟨hb, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, -lam, by linarith, ?_⟩
      · have h := hb z hz; change 0 ≤ ⟪-ab.1, z⟫_ℝ - -ab.2 at h
        rw [inner_neg_left] at h; linarith
      · simpa [neg_smul, smul_neg] using hsub
  · rintro ⟨hI₁, hI₀, hJ₁, hJ₀⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hI₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0; rw [inner_neg_left]; linarith
    · have h := hI₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2; rw [inner_neg_left]; linarith
    · rcases hJ₀ j hj with ⟨hb, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, -lam, by linarith, ?_⟩
      · have h := hb z hz; change 0 ≤ ⟪-ab.1, z⟫_ℝ - -ab.2; rw [inner_neg_left]; linarith
      · simpa [neg_smul, smul_neg] using hsub
    · rcases hJ₁ j hj with ⟨hb, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, -lam, by linarith, ?_⟩
      · have h := hb z hz; change ⟪-ab.1, z⟫_ℝ - -ab.2 ≤ 0; rw [inner_neg_left]; linarith
      · simpa [neg_smul, smul_neg] using hsub

/-- `rcfUncertaintySet` is convex in `(a, b)`. -/
theorem convex_rcfUncertaintySet {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  intro ab₁ hab₁ ab₂ hab₂ c₁ c₂ hc₁ hc₂ hsum
  rcases mem_rcfUncertaintySet_iff.mp hab₁ with ⟨hI₀₁, hI₁₁, hJ₀₁, hJ₁₁⟩
  rcases mem_rcfUncertaintySet_iff.mp hab₂ with ⟨hI₀₂, hI₁₂, hJ₀₂, hJ₁₂⟩
  refine mem_rcfUncertaintySet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · change ⟪c₁ • ab₁.1 + c₂ • ab₂.1, xData i⟫_ℝ - (c₁ * ab₁.2 + c₂ * ab₂.2) ≤ 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hI₀₁ i hi, hI₀₂ i hi]
  · change 0 ≤ ⟪c₁ • ab₁.1 + c₂ • ab₂.1, xData i⟫_ℝ - (c₁ * ab₁.2 + c₂ * ab₂.2)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hI₁₁ i hi, hI₁₂ i hi]
  · rcases hJ₀₁ j hj with ⟨hb₁, lam₁, hlam₁, hsub₁⟩
    rcases hJ₀₂ j hj with ⟨hb₂, lam₂, hlam₂, hsub₂⟩
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · change 0 ≤ ⟪c₁ • ab₁.1 + c₂ • ab₂.1, z⟫_ℝ - (c₁ * ab₁.2 + c₂ * ab₂.2)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [hb₁ z hz, hb₂ z hz]
    · by_cases hc₁0 : c₁ = 0
      · have hc₂1 : c₂ = 1 := by linarith
        refine ⟨lam₂, hlam₂, ?_⟩
        change lam₂ • (c₁ • ab₁.1 + c₂ • ab₂.1) ∈ _
        simpa [hc₁0, hc₂1] using hsub₂
      · by_cases hc₂0 : c₂ = 0
        · have hc₁1 : c₁ = 1 := by linarith
          refine ⟨lam₁, hlam₁, ?_⟩
          change lam₁ • (c₁ • ab₁.1 + c₂ • ab₂.1) ∈ _
          simpa [hc₁1, hc₂0] using hsub₁
        · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
          have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc₂0)
          have hden_pos : 0 < c₁ / lam₁ + c₂ / lam₂ :=
            add_pos (div_pos hc₁_pos hlam₁) (div_pos hc₂_pos hlam₂)
          let mu : ℝ := (c₁ / lam₁ + c₂ / lam₂)⁻¹
          let w₁ : ℝ := mu * (c₁ / lam₁)
          let w₂ : ℝ := mu * (c₂ / lam₂)
          have hmu_pos : 0 < mu := inv_pos.mpr hden_pos
          have hw₁ : 0 ≤ w₁ := mul_nonneg hmu_pos.le (div_pos hc₁_pos hlam₁).le
          have hw₂ : 0 ≤ w₂ := mul_nonneg hmu_pos.le (div_pos hc₂_pos hlam₂).le
          have hw_sum : w₁ + w₂ = 1 := by
            dsimp only [w₁, w₂, mu]; rw [← mul_add, inv_mul_cancel₀ hden_pos.ne']
          have hcomb : mu • (c₁ • ab₁ + c₂ • ab₂).1 =
              w₁ • (lam₁ • ab₁.1) + w₂ • (lam₂ • ab₂.1) := by
            change mu • (c₁ • ab₁.1 + c₂ • ab₂.1) = _
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            congr 2
            · dsimp only [w₁]; field_simp [hlam₁.ne']
            · dsimp only [w₂]; field_simp [hlam₂.ne']
          refine ⟨mu, hmu_pos, ?_⟩
          rw [hcomb]
          exact (TauCeti.convex_subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal))
            (xRCF j - xData j)) hsub₁ hsub₂ hw₁ hw₂ hw_sum
  · rcases hJ₁₁ j hj with ⟨hb₁, lam₁, hlam₁, hsub₁⟩
    rcases hJ₁₂ j hj with ⟨hb₂, lam₂, hlam₂, hsub₂⟩
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · change ⟪c₁ • ab₁.1 + c₂ • ab₂.1, z⟫_ℝ - (c₁ * ab₁.2 + c₂ * ab₂.2) ≤ 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [hb₁ z hz, hb₂ z hz]
    · by_cases hc₁0 : c₁ = 0
      · have hc₂1 : c₂ = 1 := by linarith
        refine ⟨lam₂, hlam₂, ?_⟩
        change lam₂ • (c₁ • ab₁.1 + c₂ • ab₂.1) ∈ _
        simpa [hc₁0, hc₂1] using hsub₂
      · by_cases hc₂0 : c₂ = 0
        · have hc₁1 : c₁ = 1 := by linarith
          refine ⟨lam₁, hlam₁, ?_⟩
          change lam₁ • (c₁ • ab₁.1 + c₂ • ab₂.1) ∈ _
          simpa [hc₁1, hc₂0] using hsub₁
        · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
          have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc₂0)
          have hden_neg : c₁ / lam₁ + c₂ / lam₂ < 0 :=
            add_neg (div_neg_of_pos_of_neg hc₁_pos hlam₁) (div_neg_of_pos_of_neg hc₂_pos hlam₂)
          let mu : ℝ := (c₁ / lam₁ + c₂ / lam₂)⁻¹
          let w₁ : ℝ := mu * (c₁ / lam₁)
          let w₂ : ℝ := mu * (c₂ / lam₂)
          have hmu_neg : mu < 0 := inv_lt_zero.mpr hden_neg
          have hw₁ : 0 ≤ w₁ :=
            mul_nonneg_of_nonpos_of_nonpos hmu_neg.le (div_neg_of_pos_of_neg hc₁_pos hlam₁).le
          have hw₂ : 0 ≤ w₂ :=
            mul_nonneg_of_nonpos_of_nonpos hmu_neg.le (div_neg_of_pos_of_neg hc₂_pos hlam₂).le
          have hw_sum : w₁ + w₂ = 1 := by
            dsimp only [w₁, w₂, mu]; rw [← mul_add, inv_mul_cancel₀ hden_neg.ne]
          have hcomb : mu • (c₁ • ab₁ + c₂ • ab₂).1 =
              w₁ • (lam₁ • ab₁.1) + w₂ • (lam₂ • ab₂.1) := by
            change mu • (c₁ • ab₁.1 + c₂ • ab₂.1) = _
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            congr 2
            · dsimp only [w₁]; field_simp [hlam₁.ne]
            · dsimp only [w₂]; field_simp [hlam₂.ne]
          refine ⟨mu, hmu_neg, ?_⟩
          rw [hcomb]
          exact (TauCeti.convex_subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal))
            (xRCF j - xData j)) hsub₁ hsub₂ hw₁ hw₂ hw_sum

/-- `rcfUncertaintySet` refines `factualUncertaintySet`. -/
theorem rcfUncertaintySet_subset_factualUncertaintySet {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ : Finset ι)
    (J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfUncertaintySet N₁ N₂ ρ (I₀ : Set ι) (I₁ : Set ι) J₀ J₁ xData xRCF ⊆
      factualUncertaintySet xData I₀ I₁ := by
  intro _ hab
  rw [mem_rcfUncertaintySet_iff] at hab
  exact mem_factualUncertaintySet_iff.mpr ⟨hab.1, hab.2.1⟩

/-- Strict RCF parameter uncertainty set replacing the robustness-ball inequalities by the exact
boundary-touching dual-norm equalities `⟪a', xRCF j⟫_ℝ - b' ∓ ρ * N₂.dualInner a' = 0`. -/
def rcfStrictUncertaintySet {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p) × ℝ) :=
  {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
    (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
    (∀ j ∈ J₀, ⟪ab.1, xRCF j⟫_ℝ - ab.2 - ρ * N₂.dualInner ab.1 = 0 ∧
      ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
    (∀ j ∈ J₁, ⟪ab.1, xRCF j⟫_ℝ - ab.2 + ρ * N₂.dualInner ab.1 = 0 ∧
      ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j))}

theorem rcfStrictUncertaintySet_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, ⟪ab.1, xRCF j⟫_ℝ - ab.2 - ρ * N₂.dualInner ab.1 = 0 ∧
          ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
        (∀ j ∈ J₁, ⟪ab.1, xRCF j⟫_ℝ - ab.2 + ρ * N₂.dualInner ab.1 = 0 ∧
          ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal))
            (xRCF j - xData j))} := by
  rfl

@[simp, grind =]
theorem mem_rcfStrictUncertaintySet_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, ⟪ab.1, xRCF j⟫_ℝ - ab.2 - ρ * N₂.dualInner ab.1 = 0 ∧
          ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
        (∀ j ∈ J₁, ⟪ab.1, xRCF j⟫_ℝ - ab.2 + ρ * N₂.dualInner ab.1 = 0 ∧
          ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) := by
  rfl

/-- Negating `(a, b)` swaps `(I₀, J₀)` and `(I₁, J₁)` in `rcfStrictUncertaintySet`. -/
theorem neg_mem_rcfStrictUncertaintySet_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    -ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF := by
  rw [mem_rcfStrictUncertaintySet_iff, mem_rcfStrictUncertaintySet_iff]
  constructor
  · rintro ⟨hI₀, hI₁, hJ₀, hJ₁⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hI₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2 at h
      rw [inner_neg_left] at h; linarith
    · have h := hI₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0 at h
      rw [inner_neg_left] at h; linarith
    · rcases hJ₁ j hj with ⟨heq, lam, hlam, hsub⟩
      refine ⟨?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      change ⟪-ab.1, xRCF j⟫_ℝ - -ab.2 + ρ * N₂.dualInner (-ab.1) = 0 at heq
      rw [inner_neg_left, map_neg_eq_map] at heq; linarith
    · rcases hJ₀ j hj with ⟨heq, lam, hlam, hsub⟩
      refine ⟨?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      change ⟪-ab.1, xRCF j⟫_ℝ - -ab.2 - ρ * N₂.dualInner (-ab.1) = 0 at heq
      rw [inner_neg_left, map_neg_eq_map] at heq; linarith
  · rintro ⟨hI₁, hI₀, hJ₁, hJ₀⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hI₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0; rw [inner_neg_left]; linarith
    · have h := hI₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2; rw [inner_neg_left]; linarith
    · rcases hJ₀ j hj with ⟨heq, lam, hlam, hsub⟩
      refine ⟨?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      change ⟪-ab.1, xRCF j⟫_ℝ - -ab.2 - ρ * N₂.dualInner (-ab.1) = 0
      rw [inner_neg_left, map_neg_eq_map]; linarith
    · rcases hJ₁ j hj with ⟨heq, lam, hlam, hsub⟩
      refine ⟨?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      change ⟪-ab.1, xRCF j⟫_ℝ - -ab.2 + ρ * N₂.dualInner (-ab.1) = 0
      rw [inner_neg_left, map_neg_eq_map]; linarith

/-- Every parameter pair in `rcfStrictUncertaintySet` also belongs to `rcfUncertaintySet`. -/
theorem rcfStrictUncertaintySet_subset_rcfUncertaintySet {ι : Type*}
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) {N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₂ : N₂.IsNorm) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ⊆
      rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  intro ab hab
  rcases mem_rcfStrictUncertaintySet_iff.mp hab with ⟨hI₀, hI₁, hJ₀, hJ₁⟩
  refine mem_rcfUncertaintySet_iff.mpr ⟨hI₀, hI₁, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨heq, hsub⟩ := hJ₀ j hj
    refine ⟨fun z hz ↦ ?_, hsub⟩
    have hdist : N₂ (xRCF j - z) ≤ ρ := by
      rw [← neg_sub, map_neg_eq_map]; exact N₂.mem_closedBall.mp hz
    have hcs := (hN₂.inner_le_dualInner_mul ab.1 (xRCF j - z)).trans
      (mul_le_mul_of_nonneg_left hdist (apply_nonneg N₂.dualInner ab.1))
    rw [inner_sub_right] at hcs; linarith
  · obtain ⟨heq, hsub⟩ := hJ₁ j hj
    refine ⟨fun z hz ↦ ?_, hsub⟩
    have hdist : N₂ (z - xRCF j) ≤ ρ := N₂.mem_closedBall.mp hz
    have hcs := (hN₂.inner_le_dualInner_mul ab.1 (z - xRCF j)).trans
      (mul_le_mul_of_nonneg_left hdist (apply_nonneg N₂.dualInner ab.1))
    rw [inner_sub_right] at hcs; linarith

/-- Soundness of `rcfStrictUncertaintySet`: the true hyperplane parameters `(a, b)` satisfy all
constraints of `rcfStrictUncertaintySet` (and hence `rcfUncertaintySet`). -/
theorem mem_rcfStrictUncertaintySet_true_params {ι : Type*} {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) (b : ℝ) {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ) {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    (hI₀ : ∀ i ∈ I₀, factualQuery a b (xData i) = -1)
    (hI₁ : ∀ i ∈ I₁, factualQuery a b (xData i) = 1)
    (hJ₀ : ∀ j ∈ J₀, factualQuery a b (xData j) = -1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xData j) (xRCF j))
    (hJ₁ : ∀ j ∈ J₁, factualQuery a b (xData j) = 1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xData j) (xRCF j)) :
    (a, b) ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  refine mem_rcfStrictUncertaintySet_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlt := linearClassifier_eq_neg_one_iff.mp
      ((factualQuery_apply a b _).symm.trans (hI₀ i hi))
    linarith
  · intro i hi
    have hle := linearClassifier_eq_one_iff.mp
      ((factualQuery_apply a b _).symm.trans (hI₁ i hi))
    linarith
  · intro j hj
    obtain ⟨hqj, hRCFj⟩ := hJ₀ j hj
    obtain ⟨hbj, lam, hsign, hsub⟩ := optimality_conditions_rcf_signed ha hN₁ hN₂ hρ hRCFj
    rw [hqj] at hbj hsign; exact ⟨by linarith, lam, by linarith, hsub⟩
  · intro j hj
    obtain ⟨hqj, hRCFj⟩ := hJ₁ j hj
    obtain ⟨hbj, lam, hsign, hsub⟩ := optimality_conditions_rcf_signed ha hN₁ hN₂ hρ hRCFj
    rw [hqj] at hbj hsign; exact ⟨by linarith, lam, by linarith, hsub⟩

/-- Counterexample showing that the unscaled subgradient condition
`a ∈ ∂ N₁ (xRCF - xF)` in `preprint_version.tex:602, 611, 626` fails for true parameters with
`N₁.dualInner a > 1`: on `EuclideanSpace ℝ (Fin 2)` with Euclidean norms `N₁ = N₂`, `a = !₂[2, 0]`,
`b = 2`, `ρ = 1`, `xF = 0`, and `xRCF = !₂[2, 0]`, `xRCF` is an optimal robust counterfactual, yet
`a ∉ ∂ N₁ (xRCF - xF)`, whereas `(a, b) ∈ rcfStrictUncertaintySet` with scalar `lam = 1 / 2`. -/
theorem counterexample_rcf_unscaled_subgradient :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let b : ℝ := 2
    let ρ : ℝ := 1
    let N₁ := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let N₂ := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let xF : EuclideanSpace ℝ (Fin 2) := 0
    let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    a ≠ 0 ∧ 0 < ρ ∧ N₁.IsNorm ∧ N₂.IsNorm ∧
      factualQuery a b xF = -1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF ∧
      a ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (N₁ x : EReal)) (xRCF - xF) ∧
      (a, b) ∈ rcfStrictUncertaintySet N₁ N₂ ρ ∅ ∅ {()} ∅
        (fun _ : Unit ↦ xF) (fun _ : Unit ↦ xRCF) := by
  intro a b ρ N₁ N₂ xF xRCF
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := Seminorm.isNorm_normSeminorm
  have hnorm_a : ‖a‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hdual_a : N₁.dualInner a = 2 := by
    dsimp only [N₁]; rw [Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_a]
  have hqF : factualQuery a b xF = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, xF]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hnorm_v : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v]
  have hv_le : N₁ v ≤ 1 := by dsimp only [N₁]; rw [coe_normSeminorm, hnorm_v]
  have hv_inner : ⟪a, v⟫_ℝ = N₁.dualInner a := by
    rw [hdual_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, v]
  have hxRCF_eq : xRCF = xF + rcfStepSize a b N₁ N₂ ρ xF • v := by
    have hstep : rcfStepSize a b N₁ N₂ ρ xF = 2 := by
      rw [rcfStepSize_apply, hqF, hdual_a, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, xF]
    rw [hstep]; ext i; fin_cases i <;> norm_num [xRCF, xF, v]
  have hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF :=
    hxRCF_eq ▸ (rcf_direction_iff ha hN₁ hN₁ (by norm_num [ρ])).mpr ⟨hv_le, hv_inner⟩
  have hnot_sub : a ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (N₁ x : EReal)) (xRCF - xF) := fun hmem ↦ by
    have hle := ((hN₁.mem_subdifferential_innerₗ_iff (xRCF - xF) a).mp hmem).2
    linarith [hdual_a]
  have hmem_strict : (a, b) ∈ rcfStrictUncertaintySet N₁ N₂ ρ ∅ ∅ {()} ∅
      (fun _ : Unit ↦ xF) (fun _ : Unit ↦ xRCF) :=
    mem_rcfStrictUncertaintySet_true_params ha b hN₁ hN₁ (by norm_num [ρ])
      (fun _ h ↦ absurd h (Set.notMem_empty _)) (fun _ h ↦ absurd h (Set.notMem_empty _))
      (fun _ _ ↦ ⟨hqF, hRCF⟩) (fun _ h ↦ absurd h (Set.notMem_empty _))
  exact ⟨ha, by norm_num [ρ], hN₁, hN₁, hqF, hRCF, hnot_sub, hmem_strict⟩

/-! ### 2. RCF Classification Regions, Duality, Soundness, and Monotonicity -/

/-- Guaranteed `'No'` region under relaxed RCF uncertainty set `rcfUncertaintySet`. -/
def rcfNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0}

theorem rcfNoRegion_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {x | ∀ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_rcfNoRegion_iff {ι : Type*} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι} {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ∀ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0 := by
  rfl

/-- Guaranteed `'Yes'` region under relaxed RCF uncertainty set `rcfUncertaintySet`. -/
def rcfYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2}

theorem rcfYesRegion_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {x | ∀ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2} := by
  rfl

@[simp, grind =]
theorem mem_rcfYesRegion_iff {ι : Type*} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι} {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ∀ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2 := by
  rfl

/-- Label-swapping duality `rcfYesRegion ... I₀ I₁ J₀ J₁ = rcfNoRegion ... I₁ I₀ J₁ J₀`. -/
theorem rcfYesRegion_eq_rcfNoRegion_swap {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      rcfNoRegion N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF := by
  ext x; rw [mem_rcfYesRegion_iff, mem_rcfNoRegion_iff]
  constructor
  · intro hx ab hab
    have h := hx (-ab) (neg_mem_rcfUncertaintySet_iff.mpr hab)
    change 0 ≤ ⟪-ab.1, x⟫_ℝ - -ab.2 at h; rw [inner_neg_left] at h; linarith
  · intro hx ab hab
    have h := hx (-ab) (neg_mem_rcfUncertaintySet_iff.mp (by simpa using hab))
    change ⟪-ab.1, x⟫_ℝ - -ab.2 ≤ 0 at h; rw [inner_neg_left] at h; linarith

/-- `rcfNoRegion` is convex in `EuclideanSpace ℝ (Fin p)`. -/
theorem convex_rcfNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum ab hab
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb : ab.2 = (c₁ + c₂) * ab.2 := by rw [hsum, one_mul]
  rw [hb]; nlinarith [hx₁ ab hab, hx₂ ab hab]

/-- `rcfYesRegion` is convex in `EuclideanSpace ℝ (Fin p)`. -/
theorem convex_rcfYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  rw [rcfYesRegion_eq_rcfNoRegion_swap]; exact convex_rcfNoRegion N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF

/-- `rcfNoRegion` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_rcfNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    IsClosed (rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  have heq : rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      ⋂ ab ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        {x : EuclideanSpace ℝ (Fin p) | ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by
    ext x; simp [mem_rcfNoRegion_iff]
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_le
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).sub continuous_const)
    continuous_const

/-- `rcfYesRegion` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_rcfYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    IsClosed (rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  rw [rcfYesRegion_eq_rcfNoRegion_swap]; exact isClosed_rcfNoRegion N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF

/-- Soundness of `rcfNoRegion`: any `(a, b) ∈ rcfUncertaintySet` assigns `⟪a, x⟫_ℝ - b ≤ 0` on
`rcfNoRegion`. -/
theorem margin_nonpos_of_mem_rcfNoRegion {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) :
    ⟪a, x⟫_ℝ - b ≤ 0 :=
  hx (a, b) hab

/-- Soundness of `rcfYesRegion`: any `(a, b) ∈ rcfUncertaintySet` assigns `0 ≤ ⟪a, x⟫_ℝ - b` on
`rcfYesRegion`. -/
theorem margin_nonneg_of_mem_rcfYesRegion {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) :
    0 ≤ ⟪a, x⟫_ℝ - b :=
  hx (a, b) hab

/-- Every `x ∈ rcfYesRegion` has `factualQuery a b x = 1` for every `(a, b) ∈ rcfUncertaintySet`. -/
theorem factualQuery_eq_one_of_mem_rcfYesRegion {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) :
    factualQuery a b x = 1 := by
  rw [factualQuery_apply, linearClassifier_eq_one_iff]
  linarith [margin_nonneg_of_mem_rcfYesRegion hab hx]

/-- Every off-boundary `x ∈ rcfNoRegion` has `factualQuery a b x = -1` for every
`(a, b) ∈ rcfUncertaintySet`. -/
theorem factualQuery_eq_neg_one_of_mem_rcfNoRegion {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF)
    (hbdy : ⟪a, x⟫_ℝ ≠ b) :
    factualQuery a b x = -1 := by
  rw [factualQuery_apply, linearClassifier_eq_neg_one_iff]
  exact lt_of_le_of_ne (sub_nonpos.mp (margin_nonpos_of_mem_rcfNoRegion hab hx)) hbdy

/-- Guaranteed `'No'` region under the strict RCF uncertainty set `rcfStrictUncertaintySet`. -/
def rcfStrictNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0}

theorem rcfStrictNoRegion_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {x | ∀ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_rcfStrictNoRegion_iff {ι : Type*} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι} {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ∀ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0 := by rfl

/-- Guaranteed `'Yes'` region under the strict RCF uncertainty set `rcfStrictUncertaintySet`. -/
def rcfStrictYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2}

theorem rcfStrictYesRegion_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {x | ∀ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        0 ≤ ⟪ab.1, x⟫_ℝ - ab.2} := by rfl

@[simp, grind =]
theorem mem_rcfStrictYesRegion_iff {ι : Type*} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι} {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ∀ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        0 ≤ ⟪ab.1, x⟫_ℝ - ab.2 := by rfl

/-- Label-swapping duality
`rcfStrictYesRegion ... I₀ I₁ J₀ J₁ = rcfStrictNoRegion ... I₁ I₀ J₁ J₀`. -/
theorem rcfStrictYesRegion_eq_rcfStrictNoRegion_swap {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      rcfStrictNoRegion N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF := by
  ext x; rw [mem_rcfStrictYesRegion_iff, mem_rcfStrictNoRegion_iff]
  constructor
  · intro hx ab hab
    have h := hx (-ab) (neg_mem_rcfStrictUncertaintySet_iff.mpr hab)
    change 0 ≤ ⟪-ab.1, x⟫_ℝ - -ab.2 at h; rw [inner_neg_left] at h; linarith
  · intro hx ab hab
    have h := hx (-ab) (neg_mem_rcfStrictUncertaintySet_iff.mp (by simpa using hab))
    change ⟪-ab.1, x⟫_ℝ - -ab.2 ≤ 0 at h; rw [inner_neg_left] at h; linarith

/-- `rcfStrictNoRegion` is convex. -/
theorem convex_rcfStrictNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum ab hab
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb : ab.2 = (c₁ + c₂) * ab.2 := by rw [hsum, one_mul]
  rw [hb]; nlinarith [hx₁ ab hab, hx₂ ab hab]

/-- `rcfStrictYesRegion` is convex. -/
theorem convex_rcfStrictYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  rw [rcfStrictYesRegion_eq_rcfStrictNoRegion_swap]
  exact convex_rcfStrictNoRegion N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF

/-- `rcfStrictNoRegion` is closed. -/
theorem isClosed_rcfStrictNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    IsClosed (rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  have heq : rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      ⋂ ab ∈ rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        {x : EuclideanSpace ℝ (Fin p) | ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by
    ext x; simp [mem_rcfStrictNoRegion_iff]
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_le
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).sub continuous_const)
    continuous_const

/-- `rcfStrictYesRegion` is closed. -/
theorem isClosed_rcfStrictYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    IsClosed (rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF) := by
  rw [rcfStrictYesRegion_eq_rcfStrictNoRegion_swap]
  exact isClosed_rcfStrictNoRegion N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF

/-- Monotonicity: adding robust counterfactual observations enlarges the guaranteed `'No'` region
beyond `factualNoRegion`. -/
theorem factualNoRegion_subset_rcfNoRegion {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ : Finset ι)
    (J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    factualNoRegion xData I₀ I₁ ⊆
      rcfNoRegion N₁ N₂ ρ (I₀ : Set ι) (I₁ : Set ι) J₀ J₁ xData xRCF := by
  intro _ hx
  exact mem_rcfNoRegion_iff.mpr fun ab hab ↦ mem_factualNoRegion_iff.mp hx ab
    (rcfUncertaintySet_subset_factualUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF hab)

/-- Monotonicity: adding robust counterfactual observations enlarges the guaranteed `'Yes'` region
beyond `factualYesRegion`. -/
theorem factualYesRegion_subset_rcfYesRegion {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ : Finset ι)
    (J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    factualYesRegion xData I₀ I₁ ⊆
      rcfYesRegion N₁ N₂ ρ (I₀ : Set ι) (I₁ : Set ι) J₀ J₁ xData xRCF := by
  intro _ hx
  exact mem_rcfYesRegion_iff.mpr fun ab hab ↦ mem_factualYesRegion_iff.mp hx ab
    (rcfUncertaintySet_subset_factualUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF hab)

/-- Tightening from `rcfUncertaintySet` to `rcfStrictUncertaintySet` enlarges the guaranteed `'No'`
region. -/
theorem rcfNoRegion_subset_rcfStrictNoRegion {ι : Type*}
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) {N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₂ : N₂.IsNorm) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ⊆
      rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF :=
  fun _ hx ab hab ↦ hx ab (rcfStrictUncertaintySet_subset_rcfUncertaintySet N₁ hN₂ ρ I₀ I₁ J₀ J₁
    xData xRCF hab)

/-- Tightening from `rcfUncertaintySet` to `rcfStrictUncertaintySet` enlarges the guaranteed `'Yes'`
region. -/
theorem rcfYesRegion_subset_rcfStrictYesRegion {ι : Type*}
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) {N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₂ : N₂.IsNorm) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ⊆
      rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF :=
  fun _ hx ab hab ↦ hx ab (rcfStrictUncertaintySet_subset_rcfUncertaintySet N₁ hN₂ ρ I₀ I₁ J₀ J₁
    xData xRCF hab)

/-- Soundness for `rcfStrictNoRegion` / `rcfStrictYesRegion` against the true classifier `(a, b)`:
every `x ∈ rcfStrictNoRegion` satisfies `⟪a, x⟫_ℝ - b ≤ 0` and every `x ∈ rcfStrictYesRegion`
satisfies `0 ≤ ⟪a, x⟫_ℝ - b` (hence `factualQuery a b x = 1`). -/
theorem margin_bounds_of_mem_rcfStrictRegions {ι : Type*} {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) (b : ℝ) {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ) {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    (hI₀ : ∀ i ∈ I₀, factualQuery a b (xData i) = -1)
    (hI₁ : ∀ i ∈ I₁, factualQuery a b (xData i) = 1)
    (hJ₀ : ∀ j ∈ J₀, factualQuery a b (xData j) = -1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xData j) (xRCF j))
    (hJ₁ : ∀ j ∈ J₁, factualQuery a b (xData j) = 1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xData j) (xRCF j)) :
    (∀ x ∈ rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF, ⟪a, x⟫_ℝ - b ≤ 0) ∧
      (∀ x ∈ rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        0 ≤ ⟪a, x⟫_ℝ - b ∧ factualQuery a b x = 1) := by
  have hab := mem_rcfStrictUncertaintySet_true_params ha b hN₁ hN₂ hρ hI₀ hI₁ hJ₀ hJ₁
  refine ⟨fun x hx ↦ hx (a, b) hab, fun x hx ↦ ⟨hx (a, b) hab, ?_⟩⟩
  rw [factualQuery_apply, linearClassifier_eq_one_iff]; linarith [hx (a, b) hab]

/-! ### 3. Equal-Norm Touching-Point Reformulation (`N₁ = N₂`) -/

/-- Explicit boundary-touching point `xRCF - ρ • ((N₁ (xRCF - xF))⁻¹ • (xRCF - xF))` where the
robustness ball `N₂.closedBall xRCF ρ` meets the separating hyperplane when `N₁ = N₂`. -/
noncomputable def rcfTouchingPoint (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (xF xRCF : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  xRCF - ρ • ((N₁ (xRCF - xF))⁻¹ • (xRCF - xF))

theorem rcfTouchingPoint_def (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (xF xRCF : EuclideanSpace ℝ (Fin p)) :
    rcfTouchingPoint N₁ ρ xF xRCF =
      xRCF - ρ • ((N₁ (xRCF - xF))⁻¹ • (xRCF - xF)) := by rfl

@[simp, grind =]
theorem rcfTouchingPoint_apply (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (xF xRCF : EuclideanSpace ℝ (Fin p)) :
    rcfTouchingPoint N₁ ρ xF xRCF =
      xRCF - ρ • ((N₁ (xRCF - xF))⁻¹ • (xRCF - xF)) := by rfl

/-- Touching-point uncertainty set for `N₁ = N₂` (`preprint_version.tex:656`): replaces the
nonlinear `dualInner` equalities in `rcfStrictUncertaintySet` with linear halfspace inequalities on
`N₂.closedBall (xRCF j) ρ` paired with
`⟪a', rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - b' = 0`. -/
def rcfTouchingUncertaintySet {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p) × ℝ) :=
  {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
    (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
    (∀ j ∈ J₀, (∀ z ∈ N₂.closedBall (xRCF j) ρ, 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
      ⟪ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - ab.2 = 0 ∧
      ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
    (∀ j ∈ J₁, (∀ z ∈ N₂.closedBall (xRCF j) ρ, ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
      ⟪ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - ab.2 = 0 ∧
      ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j))}

theorem rcfTouchingUncertaintySet_def {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, (∀ z ∈ N₂.closedBall (xRCF j) ρ, 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
          ⟪ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - ab.2 = 0 ∧
          ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
        (∀ j ∈ J₁, (∀ z ∈ N₂.closedBall (xRCF j) ρ, ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
          ⟪ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - ab.2 = 0 ∧
          ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal))
            (xRCF j - xData j))} := by rfl

@[simp, grind =]
theorem mem_rcfTouchingUncertaintySet_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, (∀ z ∈ N₂.closedBall (xRCF j) ρ, 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
          ⟪ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - ab.2 = 0 ∧
          ∃ lam : ℝ, 0 < lam ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal)) (xRCF j - xData j)) ∧
        (∀ j ∈ J₁, (∀ z ∈ N₂.closedBall (xRCF j) ρ, ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
          ⟪ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - ab.2 = 0 ∧
          ∃ lam : ℝ, lam < 0 ∧ lam • ab.1 ∈ TauCeti.subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin p))) (fun x ↦ (N₁ x : EReal))
            (xRCF j - xData j)) := by rfl

/-- Negating `(a, b)` swaps `(I₀, J₀)` and `(I₁, J₁)` in `rcfTouchingUncertaintySet`. -/
theorem neg_mem_rcfTouchingUncertaintySet_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    -ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₁ I₀ J₁ J₀ xData xRCF := by
  rw [mem_rcfTouchingUncertaintySet_iff, mem_rcfTouchingUncertaintySet_iff]
  constructor
  · rintro ⟨hI₀, hI₁, hJ₀, hJ₁⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hI₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2 at h
      rw [inner_neg_left] at h; linarith
    · have h := hI₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0 at h
      rw [inner_neg_left] at h; linarith
    · rcases hJ₁ j hj with ⟨hb, htp, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, ?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      · have h := hb z hz; change ⟪-ab.1, z⟫_ℝ - -ab.2 ≤ 0 at h
        rw [inner_neg_left] at h; linarith
      · change ⟪-ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - -ab.2 = 0 at htp
        rw [inner_neg_left] at htp; linarith
    · rcases hJ₀ j hj with ⟨hb, htp, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, ?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      · have h := hb z hz; change 0 ≤ ⟪-ab.1, z⟫_ℝ - -ab.2 at h
        rw [inner_neg_left] at h; linarith
      · change ⟪-ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - -ab.2 = 0 at htp
        rw [inner_neg_left] at htp; linarith
  · rintro ⟨hI₁, hI₀, hJ₁, hJ₀⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hI₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0; rw [inner_neg_left]; linarith
    · have h := hI₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2; rw [inner_neg_left]; linarith
    · rcases hJ₀ j hj with ⟨hb, htp, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, ?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      · have h := hb z hz; change 0 ≤ ⟪-ab.1, z⟫_ℝ - -ab.2; rw [inner_neg_left]; linarith
      · change ⟪-ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - -ab.2 = 0
        rw [inner_neg_left]; linarith
    · rcases hJ₁ j hj with ⟨hb, htp, lam, hlam, hsub⟩
      refine ⟨fun z hz ↦ ?_, ?_, -lam, by linarith, by simpa [neg_smul, smul_neg] using hsub⟩
      · have h := hb z hz; change ⟪-ab.1, z⟫_ℝ - -ab.2 ≤ 0; rw [inner_neg_left]; linarith
      · change ⟪-ab.1, rcfTouchingPoint N₁ ρ (xData j) (xRCF j)⟫_ℝ - -ab.2 = 0
        rw [inner_neg_left]; linarith

/-- Every parameter pair in `rcfTouchingUncertaintySet` belongs to `rcfUncertaintySet`. -/
theorem rcfTouchingUncertaintySet_subset_rcfUncertaintySet {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ⊆
      rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  intro ab hab
  rcases mem_rcfTouchingUncertaintySet_iff.mp hab with ⟨hI₀, hI₁, hJ₀, hJ₁⟩
  exact mem_rcfUncertaintySet_iff.mpr
    ⟨hI₀, hI₁, fun j hj ↦ ⟨(hJ₀ j hj).1, (hJ₀ j hj).2.2⟩,
      fun j hj ↦ ⟨(hJ₁ j hj).1, (hJ₁ j hj).2.2⟩⟩

private lemma dualInner_eq_inner_touching_unit {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₁ : N₁.IsNorm) {a' d : EuclideanSpace ℝ (Fin p)} (hd : d ≠ 0) {lam : ℝ} (hlam : lam ≠ 0)
    (hsub : lam • a' ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
      (fun x ↦ (N₁ x : EReal)) d) :
    (if 0 < lam then N₁.dualInner a' else -N₁.dualInner a') =
      ⟪a', (N₁ d)⁻¹ • d⟫_ℝ := by
  obtain ⟨hinner, hdual_le⟩ := (hN₁.mem_subdifferential_innerₗ_iff d (lam • a')).mp hsub
  have hd_pos : 0 < N₁ d := hN₁.pos_of_ne_zero hd
  have hcs := hN₁.inner_le_dualInner_mul (lam • a') d
  rw [hinner] at hcs
  have hdual_ge : 1 ≤ N₁.dualInner (lam • a') := by nlinarith
  have hdual_eq : N₁.dualInner (lam • a') = 1 := le_antisymm hdual_le hdual_ge
  rw [map_smul_eq_mul, Real.norm_eq_abs] at hdual_eq
  rw [real_inner_smul_left] at hinner
  rw [real_inner_smul_right]
  split_ifs with hpos
  · rw [abs_of_pos hpos] at hdual_eq
    have hd_a' : N₁.dualInner a' = lam⁻¹ := by
      apply mul_left_cancel₀ hpos.ne'; rw [hdual_eq, mul_inv_cancel₀ hpos.ne']
    have hinner_a' : ⟪a', d⟫_ℝ = lam⁻¹ * N₁ d := by
      apply mul_left_cancel₀ hpos.ne'; rw [hinner]; field_simp [hpos.ne']
    rw [hd_a', hinner_a']; field_simp [hd_pos.ne']
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
    rw [abs_of_neg hneg] at hdual_eq
    have hd_a' : -N₁.dualInner a' = lam⁻¹ := by
      apply mul_left_cancel₀ hneg.ne
      calc
        lam * -N₁.dualInner a' = -lam * N₁.dualInner a' := by ring
        _ = 1 := hdual_eq
        _ = lam * lam⁻¹ := (mul_inv_cancel₀ hneg.ne).symm
    have hinner_a' : ⟪a', d⟫_ℝ = lam⁻¹ * N₁ d := by
      apply mul_left_cancel₀ hneg.ne; rw [hinner]; field_simp [hneg.ne]
    rw [hd_a', hinner_a']; field_simp [hd_pos.ne']

/-- Exact equivalence `rcfTouchingUncertaintySet = rcfStrictUncertaintySet` when `N₁ = N₂` and
`xRCF j ≠ xData j` for all `j ∈ J₀ ∪ J₁` (`preprint_version.tex:656`). -/
theorem rcfTouchingUncertaintySet_eq_rcfStrictUncertaintySet {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₁₂ : N₁ = N₂) (ρ : ℝ)
    {I₀ I₁ J₀ J₁ : Set ι} {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    (hne : ∀ j ∈ J₀ ∪ J₁, xRCF j ≠ xData j) :
    rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      rcfStrictUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  subst hN₁₂; ext ab
  rw [mem_rcfTouchingUncertaintySet_iff, mem_rcfStrictUncertaintySet_iff]
  constructor
  · rintro ⟨hI₀, hI₁, hJ₀, hJ₁⟩
    refine ⟨hI₀, hI₁, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases hJ₀ j hj with ⟨_, htp, lam, hlam, hsub⟩
      have hunit := dualInner_eq_inner_touching_unit hN₁ (sub_ne_zero.mpr (hne j (Or.inl hj)))
        hlam.ne' hsub
      simp only [hlam, ↓reduceIte] at hunit
      rw [rcfTouchingPoint_apply, inner_sub_right, real_inner_smul_right, ← hunit] at htp
      exact ⟨by linarith, lam, hlam, hsub⟩
    · rcases hJ₁ j hj with ⟨_, htp, lam, hlam, hsub⟩
      have hunit := dualInner_eq_inner_touching_unit hN₁ (sub_ne_zero.mpr (hne j (Or.inr hj)))
        hlam.ne hsub
      simp only [not_lt.mpr hlam.le, ↓reduceIte] at hunit
      rw [rcfTouchingPoint_apply, inner_sub_right, real_inner_smul_right, ← hunit] at htp
      exact ⟨by linarith, lam, hlam, hsub⟩
  · intro hab
    have hball := (rcfStrictUncertaintySet_subset_rcfUncertaintySet N₁ hN₁ ρ I₀ I₁ J₀ J₁ xData xRCF
      (mem_rcfStrictUncertaintySet_iff.mpr hab))
    rcases mem_rcfUncertaintySet_iff.mp hball with ⟨hI₀, hI₁, hJ₀_ball, hJ₁_ball⟩
    rcases hab with ⟨_, _, hJ₀, hJ₁⟩
    refine ⟨hI₀, hI₁, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases hJ₀ j hj with ⟨heq, lam, hlam, hsub⟩
      have hunit := dualInner_eq_inner_touching_unit hN₁ (sub_ne_zero.mpr (hne j (Or.inl hj)))
        hlam.ne' hsub
      simp only [hlam, ↓reduceIte] at hunit
      refine ⟨(hJ₀_ball j hj).1, ?_, lam, hlam, hsub⟩
      rw [rcfTouchingPoint_apply, inner_sub_right, real_inner_smul_right, ← hunit]; linarith
    · rcases hJ₁ j hj with ⟨heq, lam, hlam, hsub⟩
      have hunit := dualInner_eq_inner_touching_unit hN₁ (sub_ne_zero.mpr (hne j (Or.inr hj)))
        hlam.ne hsub
      simp only [not_lt.mpr hlam.le, ↓reduceIte] at hunit
      refine ⟨(hJ₁_ball j hj).1, ?_, lam, hlam, hsub⟩
      rw [rcfTouchingPoint_apply, inner_sub_right, real_inner_smul_right, ← hunit]; linarith

/-- Soundness of `rcfTouchingUncertaintySet` when `N₁ = N₂` and `0 < ρ`. -/
theorem mem_rcfTouchingUncertaintySet_true_params {ι : Type*} {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) (b : ℝ) {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    (hN₁₂ : N₁ = N₂) {ρ : ℝ} (hρ : 0 < ρ) {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)}
    (hI₀ : ∀ i ∈ I₀, factualQuery a b (xData i) = -1)
    (hI₁ : ∀ i ∈ I₁, factualQuery a b (xData i) = 1)
    (hJ₀ : ∀ j ∈ J₀, factualQuery a b (xData j) = -1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xData j) (xRCF j))
    (hJ₁ : ∀ j ∈ J₁, factualQuery a b (xData j) = 1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xData j) (xRCF j)) :
    (a, b) ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  subst hN₁₂
  have hne : ∀ j ∈ J₀ ∪ J₁, xRCF j ≠ xData j := by
    rintro j (hj | hj)
    · exact (hJ₀ j hj).2.ne_self ha hN₁ hρ
    · exact (hJ₁ j hj).2.ne_self ha hN₁ hρ
  rw [rcfTouchingUncertaintySet_eq_rcfStrictUncertaintySet hN₁ rfl ρ hne]
  exact mem_rcfStrictUncertaintySet_true_params ha b hN₁ hN₁ hρ hI₀ hI₁ hJ₀ hJ₁

/-- Guaranteed `'No'` region under `rcfTouchingUncertaintySet`. -/
def rcfTouchingNoRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
    ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0}

theorem rcfTouchingNoRegion_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfTouchingNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {x | ∀ ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_rcfTouchingNoRegion_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ rcfTouchingNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ∀ ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0 := by rfl

/-- Guaranteed `'Yes'` region under `rcfTouchingUncertaintySet`. -/
def rcfTouchingYesRegion {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
    0 ≤ ⟪ab.1, x⟫_ℝ - ab.2}

theorem rcfTouchingYesRegion_def {ι : Type*} (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfTouchingYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      {x | ∀ ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        0 ≤ ⟪ab.1, x⟫_ℝ - ab.2} := by rfl

@[simp, grind =]
theorem mem_rcfTouchingYesRegion_iff {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {ρ : ℝ} {I₀ I₁ J₀ J₁ : Set ι}
    {xData xRCF : ι → EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ rcfTouchingYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ↔
      ∀ ab ∈ rcfTouchingUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF,
        0 ≤ ⟪ab.1, x⟫_ℝ - ab.2 := by rfl

/-- `rcfNoRegion ⊆ rcfTouchingNoRegion`. -/
theorem rcfNoRegion_subset_rcfTouchingNoRegion {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ⊆
      rcfTouchingNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF :=
  fun _ hx ab hab ↦ hx ab (rcfTouchingUncertaintySet_subset_rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁
    xData xRCF hab)

/-- `rcfYesRegion ⊆ rcfTouchingYesRegion`. -/
theorem rcfYesRegion_subset_rcfTouchingYesRegion {ι : Type*}
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) (I₀ I₁ J₀ J₁ : Set ι)
    (xData xRCF : ι → EuclideanSpace ℝ (Fin p)) :
    rcfYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF ⊆
      rcfTouchingYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF :=
  fun _ hx ab hab ↦ hx ab (rcfTouchingUncertaintySet_subset_rcfUncertaintySet N₁ N₂ ρ I₀ I₁ J₀ J₁
    xData xRCF hab)

/-- When `N₁ = N₂` and `xRCF j ≠ xData j` on `J₀ ∪ J₁`,
`rcfTouchingNoRegion = rcfStrictNoRegion`. -/
theorem rcfTouchingNoRegion_eq_rcfStrictNoRegion {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₁₂ : N₁ = N₂) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p))
    (hne : ∀ j ∈ J₀ ∪ J₁, xRCF j ≠ xData j) :
    rcfTouchingNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      rcfStrictNoRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  ext x; simp only [mem_rcfTouchingNoRegion_iff, mem_rcfStrictNoRegion_iff]
  rw [rcfTouchingUncertaintySet_eq_rcfStrictUncertaintySet hN₁ hN₁₂ ρ hne]

/-- When `N₁ = N₂` and `xRCF j ≠ xData j` on `J₀ ∪ J₁`,
`rcfTouchingYesRegion = rcfStrictYesRegion`. -/
theorem rcfTouchingYesRegion_eq_rcfStrictYesRegion {ι : Type*}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₁₂ : N₁ = N₂) (ρ : ℝ)
    (I₀ I₁ J₀ J₁ : Set ι) (xData xRCF : ι → EuclideanSpace ℝ (Fin p))
    (hne : ∀ j ∈ J₀ ∪ J₁, xRCF j ≠ xData j) :
    rcfTouchingYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF =
      rcfStrictYesRegion N₁ N₂ ρ I₀ I₁ J₀ J₁ xData xRCF := by
  ext x; simp only [mem_rcfTouchingYesRegion_iff, mem_rcfStrictYesRegion_iff]
  rw [rcfTouchingUncertaintySet_eq_rcfStrictUncertaintySet hN₁ hN₁₂ ρ hne]

end Papers.arxiv_2602_09748
