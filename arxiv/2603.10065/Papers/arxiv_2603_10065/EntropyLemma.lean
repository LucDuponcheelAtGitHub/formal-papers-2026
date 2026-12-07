module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_10065.Setup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Possibilistic Entropy as Ignorance Functional (Lemma 3.1 and Remark 3.2)

Formalizes Section 3.1 (Lemma 3.1 and Remark 3.2, lines 302–329 of
`ESPF_Optimality_v5.tex`, `arXiv:2603.10065v2`) on top of the
genuine MVEE functionals `mveeDet` / `mveeVolume` from `Papers.arxiv_2603_10065.Setup`, under
standard Lean axioms.

## Source correspondence (`ESPF_Optimality_v5.tex`)

- Lemma 3.1(i) (Uniform reduction): `espfSupportEntropy`,
  `espfSupportEntropy_eq_half_log_det_add_kappa`, `possibilisticEntropy_uniform_reduction`,
  `possibilisticEntropy_uniform_ne_log_vol_add_kappa`.
- Lemma 3.1(ii) (Monotonicity in concentration): `antitoneOn_log_espfAlphaCutVolume`,
  `intervalIntegrable_log_espfAlphaCutVolume`, `possibilisticEntropy_mono_dist`,
  `exists_strictly_concentrated_same_possibilisticEntropy`,
  `possibilisticEntropy_strict_mono_of_mveeDet_lt`.
- Lemma 3.1(iii) & Remark 3.2 (Ignorance decomposition and gradient entropy):
  `espfGradientEntropy`, `possibilisticEntropy_decomposition`, `espfGradientEntropy_nonpos`,
  `espfGradientEntropy_uniform`, `exists_nonuniform_zero_gradientEntropy`,
  `espfGradientEntropy_neg_iff`, `possibilisticEntropy_le_uniform_same_support`,
  `possibilisticEntropy_lt_uniform_of_gradient_neg`.
- Lemma 3.1(iv) (Extremes, singleton collapse, and VFI finiteness bounds):
  `espfAlphaCutVolume_singleton_eq_zero`, `tendsto_log_scaledEllipsoidVolume_atBot`,
  `exists_admissible_fullSupportVFI_innerCollapse`,
  `exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower`,
  `possibilisticEntropy_le_vfiUpper`, `possibilisticEntropy_uniform_vfi_bounds`,
  `possibilisticEntropy_vfi_bounds`.

## Formalization Notes

- Lemma 3.1(i) / Remark 2.3: uniform possibilistic entropy equals `log V` (not `log V + κ_n`,
  which double-counts `κ_n`; `possibilisticEntropy_uniform_ne_log_vol_add_kappa`).
- Lemma 3.1(ii) (line 307): literal strict inequality $H_{\pi'} < H_\pi$ whenever $\pi' \le \pi$
  with strict inequality at one point fails when the lowered point lies strictly in the interior
  of the MVEE (`exists_strictly_concentrated_same_possibilisticEntropy`); the sharp condition is
  existence of a level $\alpha_0 \in (0, 1]$ with strictly smaller MVEE determinant
  (`possibilisticEntropy_strict_mono_of_mveeDet_lt`).
- Lemma 3.1(iii) (line 312): likewise, non-uniformity alone does not force $H_{\mathrm{grad}} < 0$
  (`exists_nonuniform_zero_gradientEntropy`); exact characterization is
  `espfGradientEntropy_neg_iff`.
- Lemma 3.1(iv) (line 313) vs. Definition 2.7(iii) (line 238): Definition 2.7(iii) imposes VFI
  spectral bounds $\varepsilon \le \lambda_{\min}(\Pi_k) \le \lambda_{\max}(\Pi_k) \le \Lambda$
  solely on the full-support MVEE shape matrix $\Pi_k$, which does not prevent inner $\alpha$-cut
  collapse to singletons of zero volume on a positive-measure interval
  (`exists_admissible_fullSupportVFI_innerCollapse`), nor does it imply the lower bound
  $\frac{n}{2} \log \varepsilon + \kappa_n \le H_\pi$ even when every $\alpha$-cut on $(0, 1]$ is
  non-degenerate (`exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower`). Full-support VFI
  alone yields the upper bound (`possibilisticEntropy_le_vfiUpper`) and two-sided bounds for the
  uniform distribution (`possibilisticEntropy_uniform_vfi_bounds`); the two-sided bound for
  general non-uniform distributions additionally requires non-degeneracy and VFI spectral bounds
  on the $1$-cut MVEE (`possibilisticEntropy_vfi_bounds`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2603_10065

/-! ### 1. Support entropy, gradient entropy, and integrability helpers -/

section EntropyDefsAndIntegrability

/-- Support entropy $H_{\mathrm{supp}} = \log V(\mathrm{univ})$ of a finite support cloud
$\chi : \mathrm{Fin}\ M \to \mathbb{R}^n$, defined from the genuine full-support MVEE volume. -/
def espfSupportEntropy {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) : ℝ :=
  Real.log (mveeVolume χ Finset.univ)

/-- Definitional unfolding of `espfSupportEntropy`. -/
theorem espfSupportEntropy_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) :
    espfSupportEntropy χ = Real.log (mveeVolume χ Finset.univ) := by
  rw [espfSupportEntropy]

/-- Log-determinant expansion $H_{\mathrm{supp}} = \frac{1}{2} \log \det \Pi_{\mathrm{univ}} +
\kappa_n$ when the full-support MVEE determinant is positive. -/
theorem espfSupportEntropy_eq_half_log_det_add_kappa {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (hdet : 0 < mveeDet χ Finset.univ) :
    espfSupportEntropy χ = (1 / 2 : ℝ) * Real.log (mveeDet χ Finset.univ) + espfKappaConst n := by
  rw [espfSupportEntropy_def, log_mveeVolume_eq hdet]

/-- Gradient entropy $H_{\mathrm{grad}} = \int_0^1 \log (V_\alpha / V(\mathrm{univ})) \, d\alpha$
measuring epistemic concentration relative to the uniform support. -/
def espfGradientEntropy {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ p α / mveeVolume χ Finset.univ)

/-- Definitional unfolding of `espfGradientEntropy`. -/
theorem espfGradientEntropy_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) :
    espfGradientEntropy χ p =
      ∫ α in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ p α / mveeVolume χ Finset.univ) := by
  rw [espfGradientEntropy]

private lemma espfAlphaCutVolume_pos_of_le_one {n M : ℕ}
    {χ : Fin M → (Fin n → ℝ)} {p : Fin M → ℝ}
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1)) {α : ℝ} (hα : α ≤ 1) :
    0 < espfAlphaCutVolume χ p α := by
  have hsub : espfAlphaCut p 1 ⊆ espfAlphaCut p α := espfAlphaCut_subset_of_le p hα
  exact espfAlphaCutVolume_pos_of_det_pos χ p (hcard.trans (Finset.card_le_card hsub))
    (hdet.trans_le (mveeDet_mono χ hsub))

/-- When the $1$-cut is non-degenerate with positive MVEE determinant,
$\alpha \mapsto \log V_\alpha$ is antitone on $[0, 1]$. -/
theorem antitoneOn_log_espfAlphaCutVolume {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1)) :
    AntitoneOn (fun α ↦ Real.log (espfAlphaCutVolume χ p α)) (Icc (0 : ℝ) 1) := by
  intro α _ β hβ hαβ
  exact Real.log_le_log (espfAlphaCutVolume_pos_of_le_one hcard hdet hβ.2)
    (espfAlphaCutVolume_anti χ p hαβ)

/-- When the $1$-cut is non-degenerate with positive MVEE determinant,
$\alpha \mapsto \log V_\alpha$ is interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_log_espfAlphaCutVolume {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1)) :
    IntervalIntegrable (fun α ↦ Real.log (espfAlphaCutVolume χ p α)) volume 0 1 := by
  have hanti : AntitoneOn (fun α ↦ Real.log (espfAlphaCutVolume χ p α)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact antitoneOn_log_espfAlphaCutVolume χ p hcard hdet
  exact hanti.intervalIntegrable

end EntropyDefsAndIntegrability

/-! ### 2. Uniform reduction and monotonicity in concentration -/

section UniformAndMonotonicity

/-- Uniform reduction: for $\pi^{(i)} = 1$ with $M \ge 2n + 1$, the possibilistic entropy reduces
to the support entropy $H_\pi = \log V(\mathrm{univ})$. -/
theorem possibilisticEntropy_uniform_reduction {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (hM : espfMinSurvivors n ≤ M) :
    possibilisticEntropy χ (uniformFinitePossibilityDist M) = espfSupportEntropy χ := by
  rw [possibilisticEntropy_uniformFinitePossibilityDist χ hM, espfSupportEntropy_def]

/-- Refutation of adding an extra $\kappa_1$ term to $\log V(\mathrm{univ})$ in the uniform
reduction: in dimension $1$, $H_\pi \ne H_{\mathrm{supp}} + \kappa_1$. -/
theorem possibilisticEntropy_uniform_ne_log_vol_add_kappa {M : ℕ} [NeZero M]
    (χ : Fin M → (Fin 1 → ℝ)) (hM : espfMinSurvivors 1 ≤ M) :
    possibilisticEntropy χ (uniformFinitePossibilityDist M) ≠
      espfSupportEntropy χ + espfKappaConst 1 := by
  rw [possibilisticEntropy_uniform_reduction χ hM]
  intro heq
  exact espfKappaConst_one_ne_zero (by linarith)

/-- Weak monotonicity in concentration: if $\pi' \le \pi$ pointwise and the $1$-cut of $\pi'$ is
non-degenerate with positive MVEE determinant, then $H_{\pi'} \le H_\pi$. -/
theorem possibilisticEntropy_mono_dist {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) {p' p : Fin M → ℝ}
    (hp : ∀ i, p' i ≤ p i)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p' 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p' 1)) :
    possibilisticEntropy χ p' ≤ possibilisticEntropy χ p := by
  have hsub1 : espfAlphaCut p' 1 ⊆ espfAlphaCut p 1 := espfAlphaCut_mono_dist hp 1
  have hcard_p : espfMinSurvivors n ≤ (espfAlphaCut p 1).card :=
    hcard.trans (Finset.card_le_card hsub1)
  have hdet_p : 0 < mveeDet χ (espfAlphaCut p 1) := hdet.trans_le (mveeDet_mono χ hsub1)
  rw [possibilisticEntropy_def, possibilisticEntropy_def]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_log_espfAlphaCutVolume χ p' hcard hdet)
    (intervalIntegrable_log_espfAlphaCutVolume χ p hcard_p hdet_p) fun α hα ↦ ?_
  exact Real.log_le_log (espfAlphaCutVolume_pos_of_le_one hcard hdet hα.2)
    (espfAlphaCutVolume_mono_dist χ hp α)

private def fivePointCloud : Fin 5 → (Fin 1 → ℝ) :=
  ![fun _ ↦ (-1 : ℝ), fun _ ↦ -1 / 2, fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 1]

private def fivePointNonUniformDist : FinitePossibilityDist 5 where
  val := ![(1 : ℝ), 1, 1 / 2, 1, 1]
  val_pos := fun i ↦ by fin_cases i <;> norm_num
  val_le_one := fun i ↦ by fin_cases i <;> norm_num
  exists_val_eq_one := ⟨0, by norm_num⟩

private lemma fivePointCloud_injective : Function.Injective fivePointCloud := by
  intro i j hij
  have h0 := congrFun hij 0
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [fivePointCloud] at h0

private lemma fivePoint_alphaCut_card {α : ℝ} (hα : α ≤ 1) :
    espfMinSurvivors 1 ≤ (espfAlphaCut fivePointNonUniformDist α).card := by
  have hsub : ({0, 1, 3, 4} : Finset (Fin 5)) ⊆ espfAlphaCut fivePointNonUniformDist α := by
    intro i hi
    rw [mem_espfAlphaCut_iff]
    fin_cases i <;> simp [fivePointNonUniformDist] at hi ⊢ <;> linarith
  have hcard4 : ({0, 1, 3, 4} : Finset (Fin 5)).card = 4 := by decide
  rw [espfMinSurvivors_def]
  have := Finset.card_le_card hsub
  omega

private lemma fivePoint_isMVEE_alphaCut {α : ℝ} (hα : α ≤ 1) :
    IsMVEE fivePointCloud (espfAlphaCut fivePointNonUniformDist α)
      (fun _ ↦ ((-1 : ℝ) + 1) / 2)
      ((((1 - (-1 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine isMVEE_oneDim_interval (by norm_num) (fun i _ ↦ ?_)
    ⟨0, mem_espfAlphaCut_iff.mpr (by simpa [fivePointNonUniformDist] using hα),
      by simp [fivePointCloud]⟩
    ⟨4, mem_espfAlphaCut_iff.mpr (by simpa [fivePointNonUniformDist] using hα),
      by simp [fivePointCloud]⟩
  fin_cases i <;> norm_num [fivePointCloud]

private lemma fivePoint_isMVEE_univ :
    IsMVEE fivePointCloud Finset.univ
      (fun _ ↦ ((-1 : ℝ) + 1) / 2)
      ((((1 - (-1 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine isMVEE_oneDim_interval (by norm_num) (fun i _ ↦ ?_)
    ⟨0, Finset.mem_univ _, by simp [fivePointCloud]⟩
    ⟨4, Finset.mem_univ _, by simp [fivePointCloud]⟩
  fin_cases i <;> norm_num [fivePointCloud]

private lemma fivePoint_possibilisticEntropy_eq_uniform :
    possibilisticEntropy fivePointCloud fivePointNonUniformDist =
      possibilisticEntropy fivePointCloud (uniformFinitePossibilityDist 5) := by
  have hM : espfMinSurvivors 1 ≤ 5 := by rw [espfMinSurvivors_def]; norm_num
  rw [possibilisticEntropy_uniformFinitePossibilityDist fivePointCloud hM,
    possibilisticEntropy_def]
  have hcongr :
      ∫ α in (0 : ℝ)..1,
          Real.log (espfAlphaCutVolume fivePointCloud fivePointNonUniformDist α) =
        ∫ _ in (0 : ℝ)..1, Real.log (mveeVolume fivePointCloud Finset.univ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hα
    rw [espfAlphaCutVolume_of_minSurvivors_le _ _ (fivePoint_alphaCut_card hα.2),
      (fivePoint_isMVEE_alphaCut hα.2).mveeVolume_eq, fivePoint_isMVEE_univ.mveeVolume_eq]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Counterexample to literal strict concentration monotonicity: lowering the possibility of an
interior support point ($0 \in [-1, 1]$) preserves every $\alpha$-cut MVEE and leaves
$H_{\pi'} = H_\pi$. -/
theorem exists_strictly_concentrated_same_possibilisticEntropy :
    ∃ (χ : Fin 5 → (Fin 1 → ℝ)) (p' p : FinitePossibilityDist 5),
      Function.Injective χ ∧
      (∀ i, p' i ≤ p i) ∧
      p' 2 < p 2 ∧
      espfMinSurvivors 1 ≤ (espfAlphaCut p' 1).card ∧
      0 < mveeDet χ (espfAlphaCut p' 1) ∧
      possibilisticEntropy χ p' = possibilisticEntropy χ p := by
  refine ⟨fivePointCloud, fivePointNonUniformDist, uniformFinitePossibilityDist 5,
    fivePointCloud_injective,
    fun i ↦ by rw [uniformFinitePossibilityDist_apply]; exact fivePointNonUniformDist.val_le_one i,
    by norm_num [fivePointNonUniformDist, uniformFinitePossibilityDist_apply],
    fivePoint_alphaCut_card le_rfl, (fivePoint_isMVEE_alphaCut le_rfl).mveeDet_pos,
    fivePoint_possibilisticEntropy_eq_uniform⟩

/-- Sharp strict concentration monotonicity: if $\pi' \le \pi$ pointwise, the $1$-cut of $\pi'$
is non-degenerate with positive MVEE determinant, and there exists a cut level $\alpha_0 \in
(0, 1]$ with strictly smaller MVEE determinant $\det \Pi_{\alpha_0}(\pi') < \det
\Pi_{\alpha_0}(\pi)$, then $H_{\pi'} < H_\pi$. -/
theorem possibilisticEntropy_strict_mono_of_mveeDet_lt {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) {p' p : Fin M → ℝ}
    (hp : ∀ i, p' i ≤ p i)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p' 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p' 1))
    (hstrict : ∃ α₀ ∈ Ioc (0 : ℝ) 1,
      mveeDet χ (espfAlphaCut p' α₀) < mveeDet χ (espfAlphaCut p α₀)) :
    possibilisticEntropy χ p' < possibilisticEntropy χ p := by
  rcases hstrict with ⟨α₀, hα₀, hdet_lt⟩
  have hsub1 : espfAlphaCut p' 1 ⊆ espfAlphaCut p 1 := espfAlphaCut_mono_dist hp 1
  have hcard_p : espfMinSurvivors n ≤ (espfAlphaCut p 1).card :=
    hcard.trans (Finset.card_le_card hsub1)
  have hdet_p : 0 < mveeDet χ (espfAlphaCut p 1) := hdet.trans_le (mveeDet_mono χ hsub1)
  let S : Finset (Fin M) := Finset.univ.filter fun i ↦ p' i < α₀
  let β : ℝ := if hS : S.Nonempty then max 0 (S.sup' hS p') else 0
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    split_ifs with hS
    · exact le_max_left _ _
    · exact le_rfl
  have hβ_lt : β < α₀ := by
    dsimp [β]
    split_ifs with hS
    · refine max_lt hα₀.1 ?_
      rw [Finset.sup'_lt_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    · exact hα₀.1
  have hcut_eq : ∀ α ∈ Ioc β α₀, espfAlphaCut p' α = espfAlphaCut p' α₀ := by
    intro α hα
    refine Finset.Subset.antisymm (fun i hi ↦ ?_) (espfAlphaCut_subset_of_le p' hα.2)
    rw [mem_espfAlphaCut_iff] at hi ⊢
    by_contra hlt
    push Not at hlt
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have hS : S.Nonempty := ⟨i, hiS⟩
    have hle_β : p' i ≤ β := by
      dsimp [β]
      split_ifs
      exact (Finset.le_sup' p' hiS).trans (le_max_right _ _)
    linarith [hα.1]
  have hcard_α₀ : espfMinSurvivors n ≤ (espfAlphaCut p' α₀).card :=
    hcard.trans (Finset.card_le_card (espfAlphaCut_subset_of_le p' hα₀.2))
  have hdet_α₀_pos : 0 < mveeDet χ (espfAlphaCut p' α₀) :=
    hdet.trans_le (mveeDet_mono χ (espfAlphaCut_subset_of_le p' hα₀.2))
  let c₁ : ℝ := Real.log (mveeVolume χ (espfAlphaCut p' α₀))
  let c₂ : ℝ := Real.log (mveeVolume χ (espfAlphaCut p α₀))
  have hc_lt : c₁ < c₂ := by
    refine Real.log_lt_log (mveeVolume_pos_of_det_pos hdet_α₀_pos) ?_
    rw [mveeVolume_def, mveeVolume_def]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hdet_α₀_pos.le hdet_lt)
      (espfUnitBallVolumeConst_pos n)
  let f' : ℝ → ℝ := fun α ↦ Real.log (espfAlphaCutVolume χ p' α)
  let f : ℝ → ℝ := fun α ↦ Real.log (espfAlphaCutVolume χ p α)
  have hf'_int := intervalIntegrable_log_espfAlphaCutVolume χ p' hcard hdet
  have hf_int := intervalIntegrable_log_espfAlphaCutVolume χ p hcard_p hdet_p
  have hle_pt : ∀ α ∈ Icc (0 : ℝ) 1, f' α ≤ f α := fun α hα ↦
    Real.log_le_log (espfAlphaCutVolume_pos_of_le_one hcard hdet hα.2)
      (espfAlphaCutVolume_mono_dist χ hp α)
  have hβ_mem : β ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact ⟨hβ_nonneg, hβ_lt.le.trans hα₀.2⟩
  have hα₀_mem : α₀ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact ⟨hα₀.1.le, hα₀.2⟩
  have hsub_int : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 1 →
      IntervalIntegrable g volume 0 β ∧ IntervalIntegrable g volume β α₀ ∧
        IntervalIntegrable g volume α₀ 1 := fun hg ↦
    ⟨hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hβ_mem),
     hg.mono_set (uIcc_subset_uIcc hβ_mem hα₀_mem),
     hg.mono_set (uIcc_subset_uIcc hα₀_mem right_mem_uIcc)⟩
  rcases hsub_int hf'_int with ⟨hf'1, hf'2, hf'3⟩
  rcases hsub_int hf_int with ⟨hf1, hf2, hf3⟩
  have hsplit' : ∫ α in (0 : ℝ)..1, f' α =
      (∫ α in (0 : ℝ)..β, f' α) + (∫ α in β..α₀, f' α) + (∫ α in α₀..1, f' α) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hf'1 hf'2,
      intervalIntegral.integral_add_adjacent_intervals (hf'1.trans hf'2) hf'3]
  have hsplit : ∫ α in (0 : ℝ)..1, f α =
      (∫ α in (0 : ℝ)..β, f α) + (∫ α in β..α₀, f α) + (∫ α in α₀..1, f α) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
      intervalIntegral.integral_add_adjacent_intervals (hf1.trans hf2) hf3]
  have hle1 : ∫ α in (0 : ℝ)..β, f' α ≤ ∫ α in (0 : ℝ)..β, f α :=
    intervalIntegral.integral_mono_on hβ_nonneg hf'1 hf1 fun α hα ↦
      hle_pt α ⟨hα.1, hα.2.trans (hβ_lt.le.trans hα₀.2)⟩
  have hle3 : ∫ α in α₀..1, f' α ≤ ∫ α in α₀..1, f α :=
    intervalIntegral.integral_mono_on hα₀.2 hf'3 hf3 fun α hα ↦
      hle_pt α ⟨hα₀.1.le.trans hα.1, hα.2⟩
  have hmid' : ∫ α in β..α₀, f' α = (α₀ - β) * c₁ := by
    have hcongr : ∫ α in β..α₀, f' α = ∫ _ in β..α₀, c₁ := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
      rw [uIoc_of_le hβ_lt.le] at hα
      dsimp [f', c₁]
      have hcard_α : espfMinSurvivors n ≤ (espfAlphaCut p' α).card := by
        rw [hcut_eq α hα]
        exact hcard_α₀
      rw [espfAlphaCutVolume_of_minSurvivors_le χ p' hcard_α, hcut_eq α hα]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hmid : (α₀ - β) * c₂ ≤ ∫ α in β..α₀, f α := by
    have hconst : (α₀ - β) * c₂ = ∫ _ in β..α₀, c₂ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hβ_lt.le intervalIntegrable_const hf2 fun α hα ↦ ?_
    have hsub_α : espfAlphaCut p α₀ ⊆ espfAlphaCut p α := espfAlphaCut_subset_of_le p hα.2
    have hcard_pα : espfMinSurvivors n ≤ (espfAlphaCut p α).card :=
      hcard_α₀.trans (Finset.card_le_card ((espfAlphaCut_mono_dist hp α₀).trans hsub_α))
    dsimp [f, c₂]
    rw [espfAlphaCutVolume_of_minSurvivors_le χ p hcard_pα]
    exact Real.log_le_log (mveeVolume_pos_of_det_pos (hdet_α₀_pos.trans hdet_lt))
      (mveeVolume_mono χ hsub_α)
  have hmid_lt : (α₀ - β) * c₁ < (α₀ - β) * c₂ :=
    mul_lt_mul_of_pos_left hc_lt (sub_pos.mpr hβ_lt)
  rw [possibilisticEntropy_def, possibilisticEntropy_def]
  change (∫ α in (0 : ℝ)..1, f' α) < ∫ α in (0 : ℝ)..1, f α
  rw [hsplit', hsplit]
  linarith

end UniformAndMonotonicity

/-! ### 3. Ignorance decomposition, gradient entropy, and uniform flattening -/

section DecompositionAndGradient

/-- Ignorance decomposition: when the $1$-cut is non-degenerate with positive MVEE determinant,
$H_\pi = H_{\mathrm{supp}} + H_{\mathrm{grad}}$. -/
theorem possibilisticEntropy_decomposition {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1)) :
    possibilisticEntropy χ p = espfSupportEntropy χ + espfGradientEntropy χ p := by
  have hvol_pos : 0 < mveeVolume χ Finset.univ :=
    mveeVolume_pos_of_det_pos (hdet.trans_le (mveeDet_mono χ (Finset.subset_univ _)))
  have hcongr :
      espfGradientEntropy χ p =
        ∫ α in (0 : ℝ)..1,
          (Real.log (espfAlphaCutVolume χ p α) - Real.log (mveeVolume χ Finset.univ)) := by
    rw [espfGradientEntropy_def]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hα
    exact Real.log_div (espfAlphaCutVolume_pos_of_le_one hcard hdet hα.2).ne' hvol_pos.ne'
  rw [hcongr,
    intervalIntegral.integral_sub (intervalIntegrable_log_espfAlphaCutVolume χ p hcard hdet)
      intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul, ← possibilisticEntropy_def,
    ← espfSupportEntropy_def]
  ring

/-- Non-positivity of the gradient entropy: $H_{\mathrm{grad}}(\pi) \le 0$. -/
theorem espfGradientEntropy_nonpos {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1)) :
    espfGradientEntropy χ p ≤ 0 := by
  have hdecomp := possibilisticEntropy_decomposition χ p hcard hdet
  have hle : possibilisticEntropy χ p ≤ espfSupportEntropy χ := by
    rw [possibilisticEntropy_def, espfSupportEntropy_def]
    have hconst : Real.log (mveeVolume χ Finset.univ) =
        ∫ _ in (0 : ℝ)..1, Real.log (mveeVolume χ Finset.univ) := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_log_espfAlphaCutVolume χ p hcard hdet)
      intervalIntegrable_const fun α hα ↦ ?_
    exact Real.log_le_log (espfAlphaCutVolume_pos_of_le_one hcard hdet hα.2)
      (espfAlphaCutVolume_le_fullVolume χ p α)
  linarith

/-- For the uniform distribution with $M \ge 2n + 1$ and positive full-support MVEE determinant,
the gradient entropy vanishes ($H_{\mathrm{grad}} = 0$). -/
theorem espfGradientEntropy_uniform {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (hM : espfMinSurvivors n ≤ M)
    (hdet : 0 < mveeDet χ Finset.univ) :
    espfGradientEntropy χ (uniformFinitePossibilityDist M) = 0 := by
  have hcard : espfMinSurvivors n ≤ (espfAlphaCut (uniformFinitePossibilityDist M) 1).card := by
    simpa [espfAlphaCut_uniformFinitePossibilityDist M le_rfl] using hM
  have hdet1 : 0 < mveeDet χ (espfAlphaCut (uniformFinitePossibilityDist M) 1) := by
    simpa [espfAlphaCut_uniformFinitePossibilityDist M le_rfl] using hdet
  have hdecomp := possibilisticEntropy_decomposition χ (uniformFinitePossibilityDist M) hcard hdet1
  rw [possibilisticEntropy_uniform_reduction χ hM] at hdecomp
  linarith

/-- Counterexample showing a non-uniform finite possibility distribution can still have zero
gradient entropy ($H_{\mathrm{grad}} = 0$) when only an interior support point is down-weighted. -/
theorem exists_nonuniform_zero_gradientEntropy :
    ∃ (χ : Fin 5 → (Fin 1 → ℝ)) (p : FinitePossibilityDist 5),
      Function.Injective χ ∧
      (∃ i : Fin 5, p i < 1) ∧
      espfMinSurvivors 1 ≤ (espfAlphaCut p 1).card ∧
      0 < mveeDet χ (espfAlphaCut p 1) ∧
      espfGradientEntropy χ p = 0 := by
  have hcard := fivePoint_alphaCut_card le_rfl
  have hdet := (fivePoint_isMVEE_alphaCut le_rfl).mveeDet_pos
  have hM : espfMinSurvivors 1 ≤ 5 := by rw [espfMinSurvivors_def]; norm_num
  have hdecomp := possibilisticEntropy_decomposition fivePointCloud fivePointNonUniformDist
    hcard hdet
  rw [fivePoint_possibilisticEntropy_eq_uniform,
    possibilisticEntropy_uniform_reduction fivePointCloud hM] at hdecomp
  exact ⟨fivePointCloud, fivePointNonUniformDist, fivePointCloud_injective,
    ⟨2, by norm_num [fivePointNonUniformDist]⟩, hcard, hdet, by linarith⟩

/-- Sharp characterization of strictly negative gradient entropy: $H_{\mathrm{grad}}(\pi) < 0$
if and only if some $\alpha$-cut on $(0, 1]$ has strictly smaller MVEE determinant than the full
support. -/
theorem espfGradientEntropy_neg_iff {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1))
    (hp1 : ∀ i, p i ≤ 1) :
    espfGradientEntropy χ p < 0 ↔
      ∃ α₀ ∈ Ioc (0 : ℝ) 1, mveeDet χ (espfAlphaCut p α₀) < mveeDet χ Finset.univ := by
  have hM_ge : espfMinSurvivors n ≤ M := by
    calc
      espfMinSurvivors n ≤ (espfAlphaCut p 1).card := hcard
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = M := Fintype.card_fin M
  have hM_pos : 0 < M := (espfMinSurvivors_pos n).trans_le hM_ge
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hdecomp := possibilisticEntropy_decomposition χ p hcard hdet
  constructor
  · intro hneg
    by_contra hno
    push Not at hno
    have hvol_pos : 0 < mveeVolume χ Finset.univ :=
      mveeVolume_pos_of_det_pos (hdet.trans_le (mveeDet_mono χ (Finset.subset_univ _)))
    have hzero : espfGradientEntropy χ p = 0 := by
      rw [espfGradientEntropy_def]
      have hcongr :
          ∫ α in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ p α / mveeVolume χ Finset.univ) =
            ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
        rw [uIoc_of_le zero_le_one] at hα
        have hsub := espfAlphaCut_subset_of_le p hα.2
        have hdet_eq : mveeDet χ (espfAlphaCut p α) = mveeDet χ Finset.univ :=
          le_antisymm (mveeDet_mono χ (Finset.subset_univ _)) (hno α hα)
        rw [espfAlphaCutVolume_of_minSurvivors_le χ p (hcard.trans (Finset.card_le_card hsub)),
          mveeVolume_def, mveeVolume_def, hdet_eq, ← mveeVolume_def,
          div_self hvol_pos.ne', Real.log_one]
      rw [hcongr, intervalIntegral.integral_zero]
    linarith
  · rintro ⟨α₀, hα₀, hdet_lt⟩
    have hlt := possibilisticEntropy_strict_mono_of_mveeDet_lt χ
      (p' := p) (p := uniformFinitePossibilityDist M)
      (fun i ↦ by rw [uniformFinitePossibilityDist_apply]; exact hp1 i)
      hcard hdet
      ⟨α₀, hα₀, by simpa [espfAlphaCut_uniformFinitePossibilityDist M hα₀.2] using hdet_lt⟩
    rw [possibilisticEntropy_uniform_reduction χ hM_ge] at hlt
    linarith

/-- Any distribution $\pi \le 1$ on the same support has possibilistic entropy at most that of the
uniform distribution. -/
theorem possibilisticEntropy_le_uniform_same_support {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1))
    (hp1 : ∀ i, p i ≤ 1) :
    possibilisticEntropy χ p ≤ possibilisticEntropy χ (uniformFinitePossibilityDist M) :=
  possibilisticEntropy_mono_dist χ
    (fun i ↦ by rw [uniformFinitePossibilityDist_apply]; exact hp1 i) hcard hdet

/-- Flattening a distribution with strictly negative gradient entropy to the uniform distribution on
the same support strictly increases possibilistic entropy. -/
theorem possibilisticEntropy_lt_uniform_of_gradient_neg {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1))
    (hgrad : espfGradientEntropy χ p < 0) :
    possibilisticEntropy χ p < possibilisticEntropy χ (uniformFinitePossibilityDist M) := by
  have hM : espfMinSurvivors n ≤ M := by
    calc
      espfMinSurvivors n ≤ (espfAlphaCut p 1).card := hcard
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = M := Fintype.card_fin M
  have hdecomp := possibilisticEntropy_decomposition χ p hcard hdet
  rw [possibilisticEntropy_uniform_reduction χ hM]
  linarith

end DecompositionAndGradient

/-! ### 4. Extremes, singleton collapse, and VFI finiteness bounds -/

section ExtremesAndVFI

/-- Singleton (or empty) $\alpha$-cuts have zero volume in every dimension $n \ge 1$. -/
theorem espfAlphaCutVolume_singleton_eq_zero {n M : ℕ} (hn : 1 ≤ n)
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) (α : ℝ)
    (hcard : (espfAlphaCut p α).card ≤ 1) :
    espfAlphaCutVolume χ p α = 0 := by
  apply espfAlphaCutVolume_of_lt_minSurvivors
  rw [espfMinSurvivors_def]
  omega

/-- As the ellipsoid radius $r \to 0^+$ in dimension $n \ge 1$, the log-volume
$\log(c_n r^n \sqrt{\det P})$ diverges to $-\infty$. -/
theorem tendsto_log_scaledEllipsoidVolume_atBot {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    Tendsto (fun r : ℝ ↦ Real.log (espfUnitBallVolumeConst n * r ^ n * Real.sqrt P.det))
      (𝓝[>] 0) atBot := by
  have hconst : 0 < espfUnitBallVolumeConst n * Real.sqrt P.det :=
    mul_pos (espfUnitBallVolumeConst_pos n) (Real.sqrt_pos.mpr hP.det_pos)
  have hpow : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
      have hc : Continuous (fun r : ℝ ↦ r ^ n) := continuous_pow n
      simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact pow_pos hr n
  have hmul : Tendsto (fun r : ℝ ↦ espfUnitBallVolumeConst n * r ^ n * Real.sqrt P.det)
      (𝓝[>] 0) (𝓝[>] 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (espfUnitBallVolumeConst n * Real.sqrt P.det) * r ^ n)
        (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hmul0 :
            Tendsto (fun r : ℝ ↦ (espfUnitBallVolumeConst n * Real.sqrt P.det) * r ^ n)
              (𝓝[>] 0) (𝓝 ((espfUnitBallVolumeConst n * Real.sqrt P.det) * (0 : ℝ))) :=
          (hpow.mono_right nhdsWithin_le_nhds).const_mul
            (espfUnitBallVolumeConst n * Real.sqrt P.det)
        simpa [mul_zero] using hmul0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hconst (pow_pos hr n)
    exact h1.congr fun r ↦ by ring
  exact Real.tendsto_log_nhdsGT_zero.comp hmul

/-- Counterexample showing that full-support VFI alone does not prevent inner $\alpha$-cut
collapse: an injective 6-point 2D epistemically admissible filter step satisfying `IsMVEE` and
`HasVFISpectralBounds` on the full support has singleton $\alpha$-cuts of zero volume across the
positive-measure interval $(e^{-1}, 1]$. -/
theorem exists_admissible_fullSupportVFI_innerCollapse :
    ∃ (F : IsEpistemicallyAdmissibleStep 2 6) (a : ℝ),
      Function.Injective F.support ∧
      0 < a ∧ a < 1 ∧
      ∀ α ∈ Ioc a 1,
        (espfAlphaCut F.postDist α).card = 1 ∧
        (espfAlphaCut F.postDist α).card < espfMinSurvivors 2 ∧
        espfAlphaCutVolume F.support F.postDist α = 0 := by
  let χ : Fin 6 → (Fin 2 → ℝ) :=
    ![![(1 / 2 : ℝ), 0], ![(-1 / 2 : ℝ), 0], ![0, (1 / 2 : ℝ)],
      ![0, (-1 / 2 : ℝ)], ![0, 0], ![(1 / 4 : ℝ), 0]]
  let prior : FinitePossibilityDist 6 := uniformFinitePossibilityDist 6
  let q : Fin 6 → ℝ := ![0, 2, 2, 2, 2, 2]
  have hmvee : IsMVEE χ Finset.univ 0
      (((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine isMVEE_crossPolytope (by norm_num) (fun i _ ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · fin_cases i <;> norm_num [χ, dotProduct, Fin.sum_univ_two]
    · fin_cases k
      · refine ⟨0, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]
      · refine ⟨2, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]
    · fin_cases k
      · refine ⟨1, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]; norm_num
      · refine ⟨3, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]; norm_num
  let F : IsEpistemicallyAdmissibleStep 2 6 :=
    { support := χ
      priorDist := prior
      unnormalizedPost := espfConjunctiveUpdate prior q
      postDist := espfNormalizedDist prior q
      mveeCenter := 0
      mveeShape := ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      vfiLower := 1 / 8
      vfiUpper := 1 / 2
      commitmentPoint := χ 0
      selectSurvivors := fun q' ↦
        Finset.univ.filter fun i ↦ q' i ≤ Finset.univ.inf' Finset.univ_nonempty q'
      isMVEE_full := hmvee
      conjunctive_le := fun i ↦ espfConjunctiveUpdate_le_prior prior q i
      unnormalizedPost_pos := fun i ↦ espfConjunctiveUpdate_pos prior.val_pos q i
      vfi_bounds := hasVFISpectralBounds_scalar (by norm_num) (by norm_num) (by norm_num)
      commitment_mem_support := ⟨0, rfl⟩
      postDist_eq_normalized := fun _ i ↦ by
        rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, espfMaxConjunctive_def]
      selectSurvivors_nonempty := fun q' ↦ by
        obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q'
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hmin.ge⟩⟩
      selectSurvivors_order_closed := fun q' _ _ hij hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hj).2⟩ }
  have hconj0 : espfConjunctiveUpdate prior q 0 = 1 := by
    rw [espfConjunctiveUpdate_def]
    simp [prior, q]
  have hconj_ne : ∀ i : Fin 6, i ≠ 0 → espfConjunctiveUpdate prior q i = Real.exp (-1) := by
    intro i hi
    have hq2 : q i = 2 := by fin_cases i <;> simp [q] at hi ⊢
    rw [espfConjunctiveUpdate_def, hq2, espfCompatibility_def]
    have harg : -(1 / 2 : ℝ) * 2 = -1 := by norm_num
    rw [harg, uniformFinitePossibilityDist_apply]
    exact min_eq_right (Real.exp_le_one_iff.mpr (by norm_num))
  have hmax : espfMaxConjunctive prior q = 1 := by
    refine le_antisymm ?_ (hconj0 ▸ espfConjunctiveUpdate_le_max prior q 0)
    rw [espfMaxConjunctive_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact (espfConjunctiveUpdate_le_prior prior q i).trans (prior.val_le_one i)
  have hpost0 : F.postDist 0 = 1 := by
    change espfNormalizedDist prior q 0 = 1
    rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, hconj0, hmax, div_one]
  have hpost_ne : ∀ i : Fin 6, i ≠ 0 → F.postDist i = Real.exp (-1) := by
    intro i hi
    change espfNormalizedDist prior q i = Real.exp (-1)
    rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, hconj_ne i hi, hmax, div_one]
  refine ⟨F, Real.exp (-1), ?_, Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  · intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;>
      first | rfl | (norm_num [F, χ] at h0; done) | norm_num [F, χ] at h1
  · intro α hα
    have hcut : espfAlphaCut F.postDist α = {0} := by
      ext i
      rw [mem_espfAlphaCut_iff, Finset.mem_singleton]
      by_cases hi : i = 0
      · subst hi
        simp [hpost0, hα.2]
      · simp [hi, hpost_ne i hi, not_le.mpr hα.1]
    have hcard1 : (espfAlphaCut F.postDist α).card = 1 := by rw [hcut]; simp
    have hcard_lt : (espfAlphaCut F.postDist α).card < espfMinSurvivors 2 := by
      rw [hcard1, espfMinSurvivors_def]
      norm_num
    exact ⟨hcard1, hcard_lt, espfAlphaCutVolume_of_lt_minSurvivors F.support F.postDist hcard_lt⟩

/-- Counterexample showing that even when every $\alpha$-cut on $(0, 1]$ is non-degenerate with
positive MVEE determinant, full-support VFI (`IsMVEE χ Finset.univ c P` and
`HasVFISpectralBounds P ε Λ`) does not imply the lower bound
$\frac{n}{2} \log \varepsilon + \kappa_n \le H_\pi$. -/
theorem exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower :
    ∃ (χ : Fin 5 → (Fin 1 → ℝ)) (p : FinitePossibilityDist 5)
      (c : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (ε Λ : ℝ),
      Function.Injective χ ∧
      IsMVEE χ Finset.univ c P ∧
      HasVFISpectralBounds P ε Λ ∧
      espfMinSurvivors 1 ≤ (espfAlphaCut p 1).card ∧
      0 < mveeDet χ (espfAlphaCut p 1) ∧
      possibilisticEntropy χ p < ((1 : ℝ) / 2) * Real.log ε + espfKappaConst 1 := by
  let χ : Fin 5 → (Fin 1 → ℝ) :=
    ![fun _ ↦ (-1 : ℝ), fun _ ↦ -1 / 10, fun _ ↦ 0, fun _ ↦ 1 / 10, fun _ ↦ 1]
  let p : FinitePossibilityDist 5 :=
    { val := ![(1 / 4 : ℝ), 1, 1, 1, 1 / 4]
      val_pos := fun i ↦ by fin_cases i <;> norm_num
      val_le_one := fun i ↦ by fin_cases i <;> norm_num
      exists_val_eq_one := ⟨2, by norm_num⟩ }
  let c : Fin 1 → ℝ := fun _ ↦ ((-1 : ℝ) + 1) / 2
  let P : Matrix (Fin 1) (Fin 1) ℝ := (((1 - (-1 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hinj : Function.Injective χ := by
    intro i j hij
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [χ] at h0
  have hmvee_univ : IsMVEE χ Finset.univ c P := by
    refine isMVEE_oneDim_interval (by norm_num) (fun i _ ↦ ?_)
      ⟨0, Finset.mem_univ _, by simp [χ]⟩ ⟨4, Finset.mem_univ _, by simp [χ]⟩
    fin_cases i <;> norm_num [χ]
  have hP1 : P = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by norm_num [P]
  have hvfi : HasVFISpectralBounds P 1 1 := by
    rw [hP1]
    exact hasVFISpectralBounds_scalar zero_lt_one le_rfl le_rfl
  have hcut1 : espfAlphaCut p 1 = {1, 2, 3} := by
    ext i
    rw [mem_espfAlphaCut_iff]
    fin_cases i <;> norm_num [p]
  have hcard1 : espfMinSurvivors 1 ≤ (espfAlphaCut p 1).card := by
    rw [hcut1, espfMinSurvivors_def]
    decide
  have hmvee1 : IsMVEE χ (espfAlphaCut p 1)
      (fun _ ↦ ((-1 / 10 : ℝ) + 1 / 10) / 2)
      ((((1 / 10 - (-1 / 10 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    refine isMVEE_oneDim_interval (by norm_num) (fun i hi ↦ ?_)
      ⟨1, by rw [hcut1]; decide, by simp [χ]⟩ ⟨3, by rw [hcut1]; decide, by simp [χ]⟩
    rw [hcut1] at hi
    fin_cases i <;> simp [χ] at hi ⊢ <;> norm_num
  have hdet1_pos : 0 < mveeDet χ (espfAlphaCut p 1) := hmvee1.mveeDet_pos
  have hdet_lt :
      mveeDet χ (espfAlphaCut p 1) <
        mveeDet χ (espfAlphaCut (uniformFinitePossibilityDist 5) 1) := by
    rw [espfAlphaCut_uniformFinitePossibilityDist 5 le_rfl, hmvee1.mveeDet_eq,
      hmvee_univ.mveeDet_eq]
    norm_num [P, Matrix.det_smul, Matrix.det_one]
  have hlt :
      possibilisticEntropy χ p < possibilisticEntropy χ (uniformFinitePossibilityDist 5) :=
    possibilisticEntropy_strict_mono_of_mveeDet_lt χ
      (fun i ↦ by rw [uniformFinitePossibilityDist_apply]; exact p.val_le_one i)
      hcard1 hdet1_pos ⟨1, ⟨zero_lt_one, le_rfl⟩, hdet_lt⟩
  have hM : espfMinSurvivors 1 ≤ 5 := by rw [espfMinSurvivors_def]; norm_num
  rw [possibilisticEntropy_uniform_eq_half_log_det_add_kappa χ hM hmvee_univ.mveeDet_pos,
    hmvee_univ.mveeDet_eq] at hlt
  have hdetP : P.det = 1 := by norm_num [P, Matrix.det_smul, Matrix.det_one]
  rw [hdetP] at hlt
  exact ⟨χ, p, c, P, 1, 1, hinj, hmvee_univ, hvfi, hcard1, hdet1_pos, hlt⟩

/-- Full-support VFI upper bound on possibilistic entropy: under full-support VFI alone
(`IsMVEE χ Finset.univ c P` and `HasVFISpectralBounds P ε Λ`), any distribution whose $1$-cut is
non-degenerate with positive MVEE determinant satisfies
$H_\pi \le \frac{n}{2} \log \Lambda + \kappa_n$. -/
theorem possibilisticEntropy_le_vfiUpper {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ}
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1))
    (hmvee : IsMVEE χ Finset.univ c P)
    (hvfi : HasVFISpectralBounds P ε Λ) :
    possibilisticEntropy χ p ≤ ((n : ℝ) / 2) * Real.log Λ + espfKappaConst n := by
  have hdecomp := possibilisticEntropy_decomposition χ p hcard hdet
  have hgrad := espfGradientEntropy_nonpos χ p hcard hdet
  have hdet_pos : 0 < mveeDet χ Finset.univ := hmvee.mveeDet_pos
  have hsupp := espfSupportEntropy_eq_half_log_det_add_kappa χ hdet_pos
  have hdet_high : mveeDet χ Finset.univ ≤ Λ ^ n := by
    rw [hmvee.mveeDet_eq]
    exact hvfi.det_mem_Icc.2
  have hlog := Real.log_le_log hdet_pos hdet_high
  rw [Real.log_pow] at hlog
  linarith

/-- Full-support VFI two-sided finiteness bounds for the uniform distribution: under full-support
VFI alone (`IsMVEE χ Finset.univ c P` and `HasVFISpectralBounds P ε Λ`) with $M \ge 2n + 1$, the
uniform possibilistic entropy satisfies
$\frac{n}{2} \log \varepsilon + \kappa_n \le H_\pi \le \frac{n}{2} \log \Lambda + \kappa_n$. -/
theorem possibilisticEntropy_uniform_vfi_bounds {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ))
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ}
    (hM : espfMinSurvivors n ≤ M)
    (hmvee : IsMVEE χ Finset.univ c P)
    (hvfi : HasVFISpectralBounds P ε Λ) :
    ((n : ℝ) / 2) * Real.log ε + espfKappaConst n ≤
        possibilisticEntropy χ (uniformFinitePossibilityDist M) ∧
      possibilisticEntropy χ (uniformFinitePossibilityDist M) ≤
        ((n : ℝ) / 2) * Real.log Λ + espfKappaConst n := by
  have hε : 0 < ε := (hasVFISpectralBounds_def P ε Λ ▸ hvfi).1
  have hdet_pos : 0 < mveeDet χ Finset.univ := hmvee.mveeDet_pos
  rw [possibilisticEntropy_uniform_eq_half_log_det_add_kappa χ hM hdet_pos, hmvee.mveeDet_eq]
  have hlow := Real.log_le_log (pow_pos hε n) hvfi.det_mem_Icc.1
  have hhigh := Real.log_le_log (hmvee.mveeDet_eq ▸ hdet_pos) hvfi.det_mem_Icc.2
  rw [Real.log_pow] at hlow hhigh
  constructor <;> linarith

/-- Strengthened VFI finiteness bounds for general non-uniform distributions: full-support VFI alone
is insufficient for the lower bound (see `exists_admissible_fullSupportVFI_innerCollapse` and
`exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower`), whereas imposing `HasVFISpectralBounds`
on both the $1$-cut MVEE and the full-support MVEE yields
$\frac{n}{2} \log \varepsilon + \kappa_n \le H_\pi \le \frac{n}{2} \log \Lambda + \kappa_n$. -/
theorem possibilisticEntropy_vfi_bounds {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    {c₁ c : Fin n → ℝ} {P₁ P : Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ}
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hmvee₁ : IsMVEE χ (espfAlphaCut p 1) c₁ P₁)
    (hvfi₁ : HasVFISpectralBounds P₁ ε Λ)
    (hmvee : IsMVEE χ Finset.univ c P)
    (hvfi : HasVFISpectralBounds P ε Λ) :
    ((n : ℝ) / 2) * Real.log ε + espfKappaConst n ≤ possibilisticEntropy χ p ∧
      possibilisticEntropy χ p ≤ ((n : ℝ) / 2) * Real.log Λ + espfKappaConst n := by
  have hdet₁_pos : 0 < mveeDet χ (espfAlphaCut p 1) := hmvee₁.mveeDet_pos
  have hε : 0 < ε := (hasVFISpectralBounds_def P₁ ε Λ ▸ hvfi₁).1
  have hΛ : 0 < Λ := hε.trans_le (hasVFISpectralBounds_def P₁ ε Λ ▸ hvfi₁).2.1
  have hdet_low : ε ^ n ≤ mveeDet χ (espfAlphaCut p 1) := by
    rw [hmvee₁.mveeDet_eq]
    exact hvfi₁.det_mem_Icc.1
  have hdet_high : mveeDet χ Finset.univ ≤ Λ ^ n := by
    rw [hmvee.mveeDet_eq]
    exact hvfi.det_mem_Icc.2
  have hint := intervalIntegrable_log_espfAlphaCutVolume χ p hcard hdet₁_pos
  have hlow_pt : ∀ α ∈ Icc (0 : ℝ) 1,
      ((n : ℝ) / 2) * Real.log ε + espfKappaConst n ≤ Real.log (espfAlphaCutVolume χ p α) := by
    intro α hα
    have hsub := espfAlphaCut_subset_of_le p hα.2
    have hdet_α_pos : 0 < mveeDet χ (espfAlphaCut p α) := hdet₁_pos.trans_le (mveeDet_mono χ hsub)
    have hle_det : ε ^ n ≤ mveeDet χ (espfAlphaCut p α) := hdet_low.trans (mveeDet_mono χ hsub)
    rw [espfAlphaCutVolume_of_minSurvivors_le χ p (hcard.trans (Finset.card_le_card hsub)),
      log_mveeVolume_eq hdet_α_pos]
    have hlog := Real.log_le_log (pow_pos hε n) hle_det
    rw [Real.log_pow] at hlog
    linarith
  have hhigh_pt : ∀ α ∈ Icc (0 : ℝ) 1,
      Real.log (espfAlphaCutVolume χ p α) ≤ ((n : ℝ) / 2) * Real.log Λ + espfKappaConst n := by
    intro α hα
    have hsub := espfAlphaCut_subset_of_le p hα.2
    have hdet_α_pos : 0 < mveeDet χ (espfAlphaCut p α) := hdet₁_pos.trans_le (mveeDet_mono χ hsub)
    have hle_det : mveeDet χ (espfAlphaCut p α) ≤ Λ ^ n :=
      (mveeDet_mono χ (Finset.subset_univ _)).trans hdet_high
    rw [espfAlphaCutVolume_of_minSurvivors_le χ p (hcard.trans (Finset.card_le_card hsub)),
      log_mveeVolume_eq hdet_α_pos]
    have hlog := Real.log_le_log hdet_α_pos hle_det
    rw [Real.log_pow] at hlog
    linarith
  rw [possibilisticEntropy_def]
  constructor
  · have hc : ((n : ℝ) / 2) * Real.log ε + espfKappaConst n =
        ∫ _ in (0 : ℝ)..1, (((n : ℝ) / 2) * Real.log ε + espfKappaConst n) := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hc]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hlow_pt
  · have hc : ((n : ℝ) / 2) * Real.log Λ + espfKappaConst n =
        ∫ _ in (0 : ℝ)..1, (((n : ℝ) / 2) * Real.log Λ + espfKappaConst n) := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hc]
    exact intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hhigh_pt

end ExtremesAndVFI

end Papers.arxiv_2603_10065
