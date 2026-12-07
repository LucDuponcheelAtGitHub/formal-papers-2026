module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney, "Learning to Discover Iterative
Spectral Algorithms", arXiv:2602.09530 (v1), https://arxiv.org/abs/2602.09530. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
public import Papers.arxiv_2602_09530.NeuralEngine
public import Papers.arxiv_2602_09530.SpectralTasks
public import Papers.arxiv_2602_09530.StateRecurrence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Minimax Optimality-Gap Criterion, Equioscillation, and End-to-End Synthesis

This module formalizes the Chebyshev minimax window verification theory, equioscillation and
minimal-norm optimality conditions, and cross-module synthesis connecting the three-term state
recurrence, scale normalization, and neural network engine to downstream spectral tasks in
`arXiv:2602.09530v2` (Sections 3.1, 3.2, 4.3, and 6, and Appendix G).

## Main declarations

- **Window verification & minimax optimality gap**:
  `Papers.arxiv_2602_09530.polyWindowShift`,
  `Papers.arxiv_2602_09530.natDegree_and_leadingCoeff_polyWindowShift`,
  `Papers.arxiv_2602_09530.chebyshevSignedWindowRatio`,
  `Papers.arxiv_2602_09530.chebyshevWindowRatio`,
  `Papers.arxiv_2602_09530.chebyshevOptimalityGap`,
  `Papers.arxiv_2602_09530.chebyshevWindowRatio_ge_minimax`,
  `Papers.arxiv_2602_09530.chebyshevOptimalityGap_nonneg`, and
  `Papers.arxiv_2602_09530.chebyshevOptimalityGap_eq_zero_iff`.
- **Testable Chebyshev conditions (Equioscillation & Minimal Norm Bound) and window recovery**:
  `Papers.arxiv_2602_09530.minimax_norm_le_polyWindowShift`,
  `Papers.arxiv_2602_09530.minimax_norm_le_on_Icc`,
  `Papers.arxiv_2602_09530.equioscillation_polyWindowShift_of_zero_gap`,
  `Papers.arxiv_2602_09530.equioscillation_on_window_of_zero_gap`,
  `Papers.arxiv_2602_09530.existsUnique_pos_window_zero_gap`, and
  `Papers.arxiv_2602_09530.deg_one_not_unique_pos_window_zero_gap`.
- **End-to-end recurrence, scale-normalization, and neural-engine bridges**:
  `Papers.arxiv_2602_09530.chebyshevWindowRatio_threeTermPoly`,
  `Papers.arxiv_2602_09530.normalizedThreeTermPoly`,
  `Papers.arxiv_2602_09530.normalizedStateIterate_downstream_invariance`, and
  `Papers.arxiv_2602_09530.anchoredEigenEngine_chebyshevBackboneLayer_endToEnd`.

## Source correspondence

- `polyWindowShift`, `chebyshevWindowRatio`, `chebyshevOptimalityGap`,
  `minimax_norm_le_polyWindowShift`, `minimax_norm_le_on_Icc`,
  `equioscillation_polyWindowShift_of_zero_gap`, `equioscillation_on_window_of_zero_gap`,
  `existsUnique_pos_window_zero_gap`, `chebyshevWindowRatio_threeTermPoly`:
  `sections/discussions.tex` (Section 6) and `sections/appendix.tex`
  (`\label{appendix:eval_properties}`, Appendix G, Eq. (26)).
- `normalizedThreeTermPoly`, `normalizedStateIterate_downstream_invariance`:
  `sections/problem_setup.tex` (Section 3.1) and `sections/methodology.tex`
  (`\label{sec:training}`, Section 4.3).
- `anchoredEigenEngine_chebyshevBackboneLayer_endToEnd`:
  `sections/problem_setup.tex` (Section 3.2), `sections/methodology.tex` (Sections 4.1–4.2), and
  `sections/appendix.tex`.

## Formalization Notes

In `sections/appendix.tex` (`\label{appendix:eval_properties}`, Eq. (26)), the ratio
$\max_{t \in [-1, 1]} |P(c_1 t + c_2)| / |A(c_1)|$ has theoretical minimum $2^{-(d-1)} > 0$ rather
than $0$ (`chebyshevWindowRatio_ge_minimax`); it is the minimax excess gap subtracting $2^{-(d-1)}$
(`chebyshevOptimalityGap`, described in Section 6) that vanishes at scaled Chebyshev polynomials,
and uniqueness of $(c_1^*, c_2^*)$ requires orientation $c_1 > 0$ and degree $d \ge 2$
(`existsUnique_pos_window_zero_gap`, `deg_one_not_unique_pos_window_zero_gap`). See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2602_09530

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

public section

/-! ### 1. Affine Window Transformation and Chebyshev Minimax Optimality Gap -/

/-- Affine window transformation `polyWindowShift P c₁ c₂` representing
$t \mapsto P(c_1 t + c_2)$. -/
noncomputable def polyWindowShift (P : ℝ[X]) (c₁ c₂ : ℝ) : ℝ[X] :=
  P.comp (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂)

/-- Definitional unfolding of `polyWindowShift`. -/
theorem polyWindowShift_def (P : ℝ[X]) (c₁ c₂ : ℝ) :
    polyWindowShift P c₁ c₂ = P.comp (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂) := by
  rfl

/-- Pointwise evaluation of `polyWindowShift P c₁ c₂` at `t` equals `P.eval (c₁ * t + c₂)`. -/
@[simp]
theorem eval_polyWindowShift (P : ℝ[X]) (c₁ c₂ t : ℝ) :
    (polyWindowShift P c₁ c₂).eval t = P.eval (c₁ * t + c₂) := by
  simp [polyWindowShift_def]

private lemma natDegree_and_leadingCoeff_linear {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).natDegree = 1 ∧
      (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).leadingCoeff = c₁ := by
  have hdeg1 : (Polynomial.C c₁ * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X c₁ hc₁
  have hlt : (Polynomial.C c₂).natDegree < (Polynomial.C c₁ * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, hdeg1]
    exact Nat.zero_lt_one
  have hnat : (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg1]
  refine ⟨hnat, ?_⟩
  rw [Polynomial.leadingCoeff, hnat, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]

/-- For `c₁ ≠ 0`, `polyWindowShift P c₁ c₂` preserves `natDegree` and scales `leadingCoeff` by
`c₁ ^ P.natDegree`. -/
theorem natDegree_and_leadingCoeff_polyWindowShift (P : ℝ[X]) {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    (polyWindowShift P c₁ c₂).natDegree = P.natDegree ∧
      (polyWindowShift P c₁ c₂).leadingCoeff = P.leadingCoeff * c₁ ^ P.natDegree := by
  obtain ⟨hq_deg, hq_lc⟩ := natDegree_and_leadingCoeff_linear hc₁ c₂
  refine ⟨?_, ?_⟩
  · rw [polyWindowShift_def, Polynomial.natDegree_comp, hq_deg, mul_one]
  · rw [polyWindowShift_def, Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact one_ne_zero),
      hq_lc]

/-- Signed window ratio $\max_{t \in [-1, 1]} |P(c_1 t + c_2)| / (a_d c_1^d)$. -/
noncomputable def chebyshevSignedWindowRatio (P : ℝ[X]) (c₁ c₂ : ℝ) : ℝ :=
  ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ /
    (P.leadingCoeff * c₁ ^ P.natDegree)

/-- Definitional unfolding of `chebyshevSignedWindowRatio`. -/
theorem chebyshevSignedWindowRatio_def (P : ℝ[X]) (c₁ c₂ : ℝ) :
    chebyshevSignedWindowRatio P c₁ c₂ =
      ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ /
        (P.leadingCoeff * c₁ ^ P.natDegree) := by
  rfl

/-- Magnitude-normalized window ratio $\max_{t \in [-1, 1]} |P(c_1 t + c_2)| / |a_d c_1^d|$
invariant under the sign of $a_d c_1^d$. -/
noncomputable def chebyshevWindowRatio (P : ℝ[X]) (c₁ c₂ : ℝ) : ℝ :=
  ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ /
    |P.leadingCoeff * c₁ ^ P.natDegree|

/-- Definitional unfolding of `chebyshevWindowRatio`. -/
theorem chebyshevWindowRatio_def (P : ℝ[X]) (c₁ c₂ : ℝ) :
    chebyshevWindowRatio P c₁ c₂ =
      ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ /
        |P.leadingCoeff * c₁ ^ P.natDegree| := by
  rfl

/-- When `0 < P.leadingCoeff * c₁ ^ P.natDegree`, `chebyshevSignedWindowRatio` and
`chebyshevWindowRatio` coincide. -/
theorem chebyshevSignedWindowRatio_eq_chebyshevWindowRatio (P : ℝ[X]) {c₁ : ℝ} (c₂ : ℝ)
    (hpos : 0 < P.leadingCoeff * c₁ ^ P.natDegree) :
    chebyshevSignedWindowRatio P c₁ c₂ = chebyshevWindowRatio P c₁ c₂ := by
  rw [chebyshevSignedWindowRatio_def, chebyshevWindowRatio_def, abs_of_pos hpos]

/-- Minimax optimality-gap objective comparing `chebyshevWindowRatio P c₁ c₂` against the
theoretical monic Chebyshev minimax bound `2^{-(d-1)}`. -/
noncomputable def chebyshevOptimalityGap (P : ℝ[X]) (c₁ c₂ : ℝ) : ℝ :=
  chebyshevWindowRatio P c₁ c₂ - (2 : ℝ)⁻¹ ^ (P.natDegree - 1)

/-- Definitional unfolding of `chebyshevOptimalityGap`. -/
theorem chebyshevOptimalityGap_def (P : ℝ[X]) (c₁ c₂ : ℝ) :
    chebyshevOptimalityGap P c₁ c₂ =
      chebyshevWindowRatio P c₁ c₂ - (2 : ℝ)⁻¹ ^ (P.natDegree - 1) := by
  rfl

/-- Reflection symmetry `c₁ ↦ -c₁` of `chebyshevWindowRatio` and `chebyshevOptimalityGap` on
`[-1, 1]`. -/
theorem chebyshevOptimalityGap_neg_window (P : ℝ[X]) (c₁ c₂ : ℝ) :
    chebyshevWindowRatio P (-c₁) c₂ = chebyshevWindowRatio P c₁ c₂ ∧
      chebyshevOptimalityGap P (-c₁) c₂ = chebyshevOptimalityGap P c₁ c₂ := by
  have hnorm_le : ∀ a : ℝ,
      ‖(polyWindowShift P (-a) c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
        ‖(polyWindowShift P a c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := fun a ↦ by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_
    have ht_neg : -t.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    let u : Set.Icc (-1 : ℝ) 1 := ⟨-t.1, ht_neg⟩
    have hval : ((polyWindowShift P (-a) c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
        ((polyWindowShift P a c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) u := by
      change (polyWindowShift P (-a) c₂).eval t.1 = (polyWindowShift P a c₂).eval (-t.1)
      simp only [eval_polyWindowShift]; ring_nf
    rw [hval]
    exact ContinuousMap.norm_coe_le_norm _ u
  have hnorm_eq : ‖(polyWindowShift P (-c₁) c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
      ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
    le_antisymm (hnorm_le c₁) (by simpa using hnorm_le (-c₁))
  have habs_eq : |P.leadingCoeff * (-c₁) ^ P.natDegree| = |P.leadingCoeff * c₁ ^ P.natDegree| := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
  have hrat : chebyshevWindowRatio P (-c₁) c₂ = chebyshevWindowRatio P c₁ c₂ := by
    rw [chebyshevWindowRatio_def, chebyshevWindowRatio_def, hnorm_eq, habs_eq]
  exact ⟨hrat, by rw [chebyshevOptimalityGap_def, chebyshevOptimalityGap_def, hrat]⟩

private lemma monic_rescaled_polyWindowShift {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    let A := P.leadingCoeff * c₁ ^ P.natDegree
    A ≠ 0 ∧
      (Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).Monic ∧
      (Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).natDegree = P.natDegree ∧
      ‖(Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
        chebyshevWindowRatio P c₁ c₂ := by
  intro A
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hd
  have hA : A ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) (pow_ne_zero _ hc₁)
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_polyWindowShift P hc₁ c₂
  have hmonic : (Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc,
      inv_mul_cancel₀ hA]
  have hqdeg : (Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hA), hdeg]
  have hmap : (Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      A⁻¹ • (polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    rw [← Polynomial.smul_eq_C_mul]
    exact map_smul (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1)) A⁻¹ _
  have hnorm :
      ‖(Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
        chebyshevWindowRatio P c₁ c₂ := by
    rw [hmap, norm_smul, Real.norm_eq_abs, abs_inv, chebyshevWindowRatio_def, div_eq_inv_mul]
  exact ⟨hA, hmonic, hqdeg, hnorm⟩

/-! ### 2. Minimal Norm Bound, Equioscillation, and Optimal Window Uniqueness -/

/-- **Minimal Norm Bound on `[-1, 1]`**: for any `P : ℝ[X]` with `1 ≤ P.natDegree` and `c₁ ≠ 0`,
`|P.leadingCoeff * c₁ ^ P.natDegree| * 2^{-(d-1)} ≤ max_{t ∈ [-1, 1]} |P(c₁ t + c₂)|`. -/
theorem minimax_norm_le_polyWindowShift {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    |P.leadingCoeff * c₁ ^ P.natDegree| * (2 : ℝ)⁻¹ ^ (P.natDegree - 1) ≤
      ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  obtain ⟨hA, hmonic, hqdeg, hnorm⟩ := monic_rescaled_polyWindowShift hd hc₁ c₂
  have hle := Polynomial.norm_monicChebyshevT_le_of_monic hd hmonic hqdeg
  rw [Polynomial.norm_monicChebyshevT_Icc, hnorm, chebyshevWindowRatio_def,
    le_div_iff₀ (abs_pos.mpr hA), mul_comm] at hle
  exact hle

/-- Uniform-norm equivalence between `polyWindowShift P ((b - a) / 2) ((a + b) / 2)` on `[-1, 1]`
and `P` on `[a, b]` (`a < b`). -/
theorem norm_polyWindowShift_half_width_eq (P : ℝ[X]) {a b : ℝ} (hab : a < b) :
    ‖(polyWindowShift P ((b - a) / 2) ((a + b) / 2)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
      ‖P.toContinuousMapOn (Set.Icc a b)‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
  · have hx : (b - a) / 2 * t.1 + (a + b) / 2 ∈ Set.Icc a b :=
      ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    let u : Set.Icc a b := ⟨(b - a) / 2 * t.1 + (a + b) / 2, hx⟩
    have heval : ((polyWindowShift P ((b - a) / 2) ((a + b) / 2)).toContinuousMapOn
        (Set.Icc (-1 : ℝ) 1)) t = (P.toContinuousMapOn (Set.Icc a b)) u := by
      change (polyWindowShift P ((b - a) / 2) ((a + b) / 2)).eval t.1 = P.eval u.1
      exact eval_polyWindowShift P _ _ t.1
    rw [heval]
    exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc a b)) u
  · let t₀ : ℝ := (2 * x.1 - (a + b)) / (b - a)
    have ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hba]; linarith [x.2.1]
      · rw [div_le_iff₀ hba]; linarith [x.2.2]
    let u : Set.Icc (-1 : ℝ) 1 := ⟨t₀, ht₀⟩
    have hinv : (b - a) / 2 * t₀ + (a + b) / 2 = x.1 := by
      dsimp [t₀]; field_simp [hba.ne']; ring
    have heval : (P.toContinuousMapOn (Set.Icc a b)) x =
        ((polyWindowShift P ((b - a) / 2) ((a + b) / 2)).toContinuousMapOn
          (Set.Icc (-1 : ℝ) 1)) u := by
      change P.eval x.1 = (polyWindowShift P ((b - a) / 2) ((a + b) / 2)).eval t₀
      rw [eval_polyWindowShift, hinv]
    rw [heval]
    exact ContinuousMap.norm_coe_le_norm _ u

/-- **Interval Minimal Norm Bound**: on any interval `[a, b]` (`a < b`), every polynomial `P` of
degree `d ≥ 1` satisfies `|a_d| * ((b - a) / 2)^d * 2^{-(d-1)} ≤ max_{x ∈ [a, b]} |P(x)|`. -/
theorem minimax_norm_le_on_Icc {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {a b : ℝ} (hab : a < b) :
    |P.leadingCoeff| * ((b - a) / 2) ^ P.natDegree * (2 : ℝ)⁻¹ ^ (P.natDegree - 1) ≤
      ‖P.toContinuousMapOn (Set.Icc a b)‖ := by
  have hc₁ : (b - a) / 2 > 0 := by linarith
  rw [← norm_polyWindowShift_half_width_eq P hab]
  have hle := minimax_norm_le_polyWindowShift hd hc₁.ne' ((a + b) / 2)
  rwa [abs_mul, abs_of_pos (pow_pos hc₁ _)] at hle

/-- Lower bound `2^{-(d-1)} ≤ chebyshevWindowRatio P c₁ c₂` and strict positivity for
`1 ≤ P.natDegree` and `c₁ ≠ 0`. -/
theorem chebyshevWindowRatio_ge_minimax {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    (2 : ℝ)⁻¹ ^ (P.natDegree - 1) ≤ chebyshevWindowRatio P c₁ c₂ ∧
      0 < chebyshevWindowRatio P c₁ c₂ := by
  obtain ⟨_, hmonic, hqdeg, hnorm⟩ := monic_rescaled_polyWindowShift hd hc₁ c₂
  have hle := Polynomial.norm_monicChebyshevT_le_of_monic hd hmonic hqdeg
  rw [Polynomial.norm_monicChebyshevT_Icc, hnorm] at hle
  exact ⟨hle, (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (P.natDegree - 1)).trans_le hle⟩

/-- Nonnegativity of `chebyshevOptimalityGap P c₁ c₂` for `1 ≤ P.natDegree` and `c₁ ≠ 0`. -/
theorem chebyshevOptimalityGap_nonneg {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    0 ≤ chebyshevOptimalityGap P c₁ c₂ :=
  sub_nonneg.mpr (chebyshevWindowRatio_ge_minimax hd hc₁ c₂).1

/-- **Exact Zero-Gap Characterization**: for `1 ≤ P.natDegree` and `c₁ ≠ 0`,
`chebyshevOptimalityGap P c₁ c₂ = 0` if and only if `polyWindowShift P c₁ c₂` equals the
scaled monic Chebyshev polynomial `C (P.leadingCoeff * c₁ ^ P.natDegree) * monicChebyshevT d`. -/
theorem chebyshevOptimalityGap_eq_zero_iff {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    chebyshevOptimalityGap P c₁ c₂ = 0 ↔
      polyWindowShift P c₁ c₂ =
        Polynomial.C (P.leadingCoeff * c₁ ^ P.natDegree) *
          Polynomial.monicChebyshevT P.natDegree := by
  obtain ⟨hA, hmonic, hqdeg, hnorm⟩ := monic_rescaled_polyWindowShift hd hc₁ c₂
  set A := P.leadingCoeff * c₁ ^ P.natDegree
  rw [chebyshevOptimalityGap_def, sub_eq_zero, ← hnorm,
    Polynomial.norm_eq_norm_monicChebyshevT_iff hd hmonic hqdeg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc polyWindowShift P c₁ c₂
        = Polynomial.C A * (Polynomial.C A⁻¹ * polyWindowShift P c₁ c₂) := by
          rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hA, Polynomial.C_1, one_mul]
      _ = Polynomial.C A * Polynomial.monicChebyshevT P.natDegree := by rw [h]
  · rw [h, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hA, Polynomial.C_1, one_mul]

/-- **Equioscillation on `[-1, 1]` at Zero Optimality Gap**: whenever `1 ≤ P.natDegree`, `c₁ ≠ 0`,
and `chebyshevOptimalityGap P c₁ c₂ = 0`, `polyWindowShift P c₁ c₂` oscillates between
`± ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖` with alternating signs at
`P.natDegree + 1` strictly increasing points in `[-1, 1]`. -/
theorem equioscillation_polyWindowShift_of_zero_gap {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₂ : ℝ) (hgap : chebyshevOptimalityGap P c₁ c₂ = 0) :
    ∃ (t : Fin (P.natDegree + 1) → ℝ) (σ : ℝ),
      StrictMono t ∧
        (∀ k, t k ∈ Set.Icc (-1 : ℝ) 1) ∧
        (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin (P.natDegree + 1),
          (polyWindowShift P c₁ c₂).eval (t k) =
            σ * (-1 : ℝ) ^ (k : ℕ) *
              ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  set d := P.natDegree
  set A := P.leadingCoeff * c₁ ^ d
  have hshift := (chebyshevOptimalityGap_eq_zero_iff hd hc₁ c₂).mp hgap
  have hmap :
      (polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
        A • (Polynomial.monicChebyshevT d).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    rw [hshift, ← Polynomial.smul_eq_C_mul]
    exact map_smul (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1)) A _
  have hnorm :
      ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
        |A| * (2 : ℝ)⁻¹ ^ (d - 1) := by
    rw [hmap, norm_smul, Real.norm_eq_abs, Polynomial.norm_monicChebyshevT_Icc]
  let t : Fin (d + 1) → ℝ := fun k ↦ Polynomial.Chebyshev.node d (d - k.1)
  have ht_mono : StrictMono t := fun i j hij ↦
    Polynomial.Chebyshev.node_lt (Nat.sub_le d i.1) (by omega)
  have ht_mem : ∀ k : Fin (d + 1), t k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦
    Polynomial.Chebyshev.node_mem_Icc
  let sgnA : ℝ := if 0 ≤ A then 1 else -1
  have hsgnA_or : sgnA = 1 ∨ sgnA = -1 := by
    dsimp [sgnA]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsgnA_mul : sgnA * |A| = A := by
    dsimp [sgnA]
    split_ifs with hA0
    · rw [one_mul, abs_of_nonneg hA0]
    · push Not at hA0
      rw [abs_of_neg hA0]; ring
  let σ : ℝ := sgnA * (-1 : ℝ) ^ d
  have hσ_or : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    rcases hsgnA_or with h1 | h1 <;> rcases neg_one_pow_eq_or ℝ d with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  refine ⟨t, σ, ht_mono, ht_mem, hσ_or, fun k ↦ ?_⟩
  have heval_T := Polynomial.Chebyshev.eval_T_real_node
    (Finset.mem_Iic.mpr (Nat.sub_le d k.1) : d - k.1 ∈ Finset.Iic d)
  have hpow_eq : (-1 : ℝ) ^ (d - k.1) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ (k : ℕ) := by
    rw [← pow_add, show d + (k : ℕ) = 2 * (k : ℕ) + (d - k.1) by omega, pow_add, pow_mul]
    norm_num
  calc (polyWindowShift P c₁ c₂).eval (t k)
      = A * ((2 : ℝ)⁻¹ ^ (d - 1) * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (k : ℕ))) := by
        rw [hshift, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_monicChebyshevT,
          heval_T, hpow_eq]
    _ = (sgnA * |A|) * ((2 : ℝ)⁻¹ ^ (d - 1) * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (k : ℕ))) := by
        rw [hsgnA_mul]
    _ = σ * (-1 : ℝ) ^ (k : ℕ) * (|A| * (2 : ℝ)⁻¹ ^ (d - 1)) := by
        dsimp [σ]; ring
    _ = σ * (-1 : ℝ) ^ (k : ℕ) *
          ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
        rw [hnorm]

/-- **Equioscillation on the Candidate Interval `[c₂ - c₁, c₂ + c₁]`**: when `1 ≤ P.natDegree`,
`0 < c₁`, and `chebyshevOptimalityGap P c₁ c₂ = 0`, `P` oscillates between
`± ‖P.toContinuousMapOn (Set.Icc (c₂ - c₁) (c₂ + c₁))‖` with alternating signs at `P.natDegree + 1`
strictly increasing points in `[c₂ - c₁, c₂ + c₁]`. -/
theorem equioscillation_on_window_of_zero_gap {P : ℝ[X]} (hd : 1 ≤ P.natDegree) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (c₂ : ℝ) (hgap : chebyshevOptimalityGap P c₁ c₂ = 0) :
    ∃ (x : Fin (P.natDegree + 1) → ℝ) (σ : ℝ),
      StrictMono x ∧
        (∀ k, x k ∈ Set.Icc (c₂ - c₁) (c₂ + c₁)) ∧
        (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin (P.natDegree + 1),
          P.eval (x k) =
            σ * (-1 : ℝ) ^ (k : ℕ) *
              ‖P.toContinuousMapOn (Set.Icc (c₂ - c₁) (c₂ + c₁))‖ := by
  obtain ⟨t, σ, ht_mono, ht_mem, hσ, halt⟩ :=
    equioscillation_polyWindowShift_of_zero_gap hd hc₁.ne' c₂ hgap
  have hab : c₂ - c₁ < c₂ + c₁ := by linarith
  have hw1 : (c₂ + c₁ - (c₂ - c₁)) / 2 = c₁ := by ring
  have hw2 : (c₂ - c₁ + (c₂ + c₁)) / 2 = c₂ := by ring
  have hnorm_eq :
      ‖(polyWindowShift P c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
        ‖P.toContinuousMapOn (Set.Icc (c₂ - c₁) (c₂ + c₁))‖ := by
    simpa only [hw1, hw2] using norm_polyWindowShift_half_width_eq P hab
  let x : Fin (P.natDegree + 1) → ℝ := fun k ↦ c₁ * t k + c₂
  have hx_mono : StrictMono x := fun i j hij ↦ by
    dsimp [x]; nlinarith [ht_mono hij]
  have hx_mem : ∀ k, x k ∈ Set.Icc (c₂ - c₁) (c₂ + c₁) := fun k ↦ by
    dsimp [x]
    exact ⟨by nlinarith [(ht_mem k).1], by nlinarith [(ht_mem k).2]⟩
  refine ⟨x, σ, hx_mono, hx_mem, hσ, fun k ↦ ?_⟩
  have hk := halt k
  rwa [eval_polyWindowShift, hnorm_eq] at hk

private lemma affine_self_sim_monicChebyshevT {d : ℕ} (hd : 2 ≤ d) {u v : ℝ} (hu : 0 < u)
    (heq : (Polynomial.monicChebyshevT d).comp (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (u ^ d) * Polynomial.monicChebyshevT d) :
    u = 1 ∧ v = 0 := by
  let S : Finset ℝ :=
    (Finset.range d).image (fun k : ℕ ↦ Real.cos ((2 * k + 1) * Real.pi / (2 * d)))
  have hT_ne : Polynomial.Chebyshev.T ℝ d ≠ 0 := by
    intro h0
    have hdeg := Polynomial.Chebyshev.natDegree_T ℝ d
    rw [h0, Polynomial.natDegree_zero, Int.natAbs_natCast] at hdeg
    omega
  have hmem_S : ∀ x : ℝ, x ∈ S ↔ (Polynomial.Chebyshev.T ℝ d).eval x = 0 := fun x ↦ by
    have hroots := Polynomial.Chebyshev.roots_T_real d
    have hm : x ∈ S ↔ x ∈ (Polynomial.Chebyshev.T ℝ d).roots := by
      rw [hroots, ← Finset.mem_val]
    rw [hm, Polynomial.mem_roots hT_ne, Polynomial.IsRoot]
  have hcard : S.card = d := by
    rw [Finset.card_image_of_injOn
      ((Finset.range d).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_T_real_nodup d)),
      Finset.card_range]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let φ : ℝ → ℝ := fun x ↦ u * x + v
  have hφ_mono : StrictMono φ := fun x y hxy ↦ by dsimp [φ]; nlinarith
  have hφ_maps : ∀ x ∈ S, φ x ∈ S := fun x hx ↦ by
    rw [hmem_S] at hx ⊢
    have hpt := congr_arg (fun q : ℝ[X] ↦ q.eval x) heq
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_monicChebyshevT] at hpt
    have hc_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (d - 1) := by positivity
    have h0 : (2 : ℝ)⁻¹ ^ (d - 1) * (Polynomial.Chebyshev.T ℝ d).eval (φ x) = 0 := by
      dsimp [φ]; rw [hpt, hx, mul_zero, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
  have himg_sub : S.image φ ⊆ S := Finset.image_subset_iff.mpr hφ_maps
  have himg_eq : S.image φ = S :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective S hφ_mono.injective])
  let rmin := S.min' hne
  let rmax := S.max' hne
  have hlt_minmax : rmin < rmax := by
    obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact (Finset.min'_le S x hx).trans_lt (hlt.trans_le (Finset.le_max' S y hy))
    · exact (Finset.min'_le S y hy).trans_lt (hgt.trans_le (Finset.le_max' S x hx))
  have hfix_min : φ rmin = rmin := by
    have hmem : rmin ∈ S.image φ := by rw [himg_eq]; exact Finset.min'_mem S hne
    obtain ⟨x, hx, hφx⟩ := Finset.mem_image.mp hmem
    have hle1 : φ rmin ≤ rmin := (hφ_mono.monotone (Finset.min'_le S x hx)).trans_eq hφx
    exact le_antisymm hle1 (Finset.min'_le S (φ rmin) (hφ_maps rmin (Finset.min'_mem S hne)))
  have hfix_max : φ rmax = rmax := by
    have hmem : rmax ∈ S.image φ := by rw [himg_eq]; exact Finset.max'_mem S hne
    obtain ⟨x, hx, hφx⟩ := Finset.mem_image.mp hmem
    have hge1 : rmax ≤ φ rmax := hφx.symm.trans_le (hφ_mono.monotone (Finset.le_max' S x hx))
    exact le_antisymm (Finset.le_max' S (φ rmax) (hφ_maps rmax (Finset.max'_mem S hne))) hge1
  dsimp [φ] at hfix_min hfix_max
  have hu1 : u = 1 := by
    have hdiff : (u - 1) * (rmax - rmin) = 0 := by linarith
    have hrm : rmax - rmin ≠ 0 := sub_ne_zero.mpr hlt_minmax.ne'
    linarith [(mul_eq_zero.mp hdiff).resolve_right hrm]
  rw [hu1, one_mul] at hfix_min
  exact ⟨hu1, by linarith⟩

/-- **Existence and Uniqueness of the Positive Optimal Window**: for any nonzero scaled and
shifted Chebyshev polynomial `P = C K * chebyshevEigenFilter d a b` (`K ≠ 0`, `a < b`) of degree
`d ≥ 2`, there exists a unique window pair `w = (c₁, c₂)` with `0 < c₁` attaining
`chebyshevOptimalityGap P c₁ c₂ = 0`, namely `((b - a) / 2, (a + b) / 2)`. -/
theorem existsUnique_pos_window_zero_gap {d : ℕ} (hd : 2 ≤ d) {a b K : ℝ} (hab : a < b)
    (hK : K ≠ 0) :
    let P := Polynomial.C K * chebyshevEigenFilter d a b
    (∃! w : ℝ × ℝ, 0 < w.1 ∧ chebyshevOptimalityGap P w.1 w.2 = 0) ∧
      ∀ c₁ c₂ : ℝ, (0 < c₁ ∧ chebyshevOptimalityGap P c₁ c₂ = 0) ↔
        (c₁ = (b - a) / 2 ∧ c₂ = (a + b) / 2) := by
  intro P
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc₁_star : 0 < (b - a) / 2 := half_pos hba
  have hlin_eq : Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a)) =
      Polynomial.C (2 / (b - a)) * Polynomial.X + Polynomial.C (-((a + b) / (b - a))) := by
    rw [Polynomial.C_neg]; ring
  obtain ⟨hl_deg, hl_lc⟩ :=
    natDegree_and_leadingCoeff_linear (div_ne_zero two_ne_zero hba.ne') (-((a + b) / (b - a)))
  have hfilter_deg : (chebyshevEigenFilter d a b).natDegree = d := by
    rw [chebyshevEigenFilter_def, hlin_eq, Polynomial.natDegree_comp,
      Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast, hl_deg, mul_one]
  have hfilter_lc : (chebyshevEigenFilter d a b).leadingCoeff =
      (2 : ℝ) ^ (d - 1) * (2 / (b - a)) ^ d := by
    rw [chebyshevEigenFilter_def, hlin_eq,
      Polynomial.leadingCoeff_comp (by rw [hl_deg]; exact one_ne_zero),
      Polynomial.Chebyshev.leadingCoeff_T, Polynomial.Chebyshev.natDegree_T,
      Int.natAbs_natCast, hl_lc]
  have hP_deg : P.natDegree = d := by
    dsimp [P]
    rw [Polynomial.natDegree_C_mul hK, hfilter_deg]
  have hP_lc : P.leadingCoeff = K * (2 : ℝ) ^ (d - 1) * (2 / (b - a)) ^ d := by
    dsimp [P]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hfilter_lc, mul_assoc]
  have hshift_eq : ∀ c₁ c₂ : ℝ, polyWindowShift P c₁ c₂ =
      Polynomial.C (K * (2 : ℝ) ^ (d - 1)) *
        (Polynomial.monicChebyshevT d).comp
          (Polynomial.C (c₁ / ((b - a) / 2)) * Polynomial.X +
            Polynomial.C ((c₂ - (a + b) / 2) / ((b - a) / 2))) := fun c₁ c₂ ↦ by
    have hT_eq : Polynomial.Chebyshev.T ℝ d =
        Polynomial.C ((2 : ℝ) ^ (d - 1)) * Polynomial.monicChebyshevT d := by
      rw [Polynomial.monicChebyshevT_def, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow]
      norm_num
    have hlin_comp :
        (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))).comp
          (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂) =
        Polynomial.C (c₁ / ((b - a) / 2)) * Polynomial.X +
          Polynomial.C ((c₂ - (a + b) / 2) / ((b - a) / 2)) := by
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.C_comp, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
        add_sub_assoc, ← Polynomial.C_sub]
      have hc1 : 2 / (b - a) * c₁ = c₁ / ((b - a) / 2) := by field_simp [hba.ne']
      have hc2 : 2 / (b - a) * c₂ - (a + b) / (b - a) =
          (c₂ - (a + b) / 2) / ((b - a) / 2) := by field_simp [hba.ne']
      rw [hc1, hc2]
    dsimp [P]
    rw [polyWindowShift_def, chebyshevEigenFilter_def, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.comp_assoc, hlin_comp, hT_eq, Polynomial.mul_comp, Polynomial.C_comp,
      ← mul_assoc, ← Polynomial.C_mul]
  have hA_eq : ∀ c₁ : ℝ, P.leadingCoeff * c₁ ^ P.natDegree =
      K * (2 : ℝ) ^ (d - 1) * (c₁ / ((b - a) / 2)) ^ d := fun c₁ ↦ by
    rw [hP_deg, hP_lc, mul_assoc (K * (2 : ℝ) ^ (d - 1)), ← mul_pow]
    congr 2
    field_simp [hba.ne']
  have hd_pos : 1 ≤ P.natDegree := by rw [hP_deg]; omega
  have hstar_zero : chebyshevOptimalityGap P ((b - a) / 2) ((a + b) / 2) = 0 := by
    rw [chebyshevOptimalityGap_eq_zero_iff hd_pos hc₁_star.ne', hshift_eq, hA_eq, hP_deg]
    rw [div_self hc₁_star.ne', sub_self, zero_div, one_pow, mul_one, Polynomial.C_1,
      Polynomial.C_0, one_mul, add_zero, Polynomial.comp_X]
  have hiff : ∀ c₁ c₂ : ℝ, (0 < c₁ ∧ chebyshevOptimalityGap P c₁ c₂ = 0) ↔
      (c₁ = (b - a) / 2 ∧ c₂ = (a + b) / 2) := by
    intro c₁ c₂
    refine ⟨fun ⟨hc₁, hgap⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact ⟨hc₁_star, hstar_zero⟩⟩
    rw [chebyshevOptimalityGap_eq_zero_iff hd_pos hc₁.ne', hshift_eq, hA_eq, hP_deg] at hgap
    set u := c₁ / ((b - a) / 2)
    set v := (c₂ - (a + b) / 2) / ((b - a) / 2)
    have hu_pos : 0 < u := div_pos hc₁ hc₁_star
    have hK2_ne : K * (2 : ℝ) ^ (d - 1) ≠ 0 := mul_ne_zero hK (by positivity)
    have hmonic_eq :
        (Polynomial.monicChebyshevT d).comp (Polynomial.C u * Polynomial.X + Polynomial.C v) =
          Polynomial.C (u ^ d) * Polynomial.monicChebyshevT d := by
      have hmul : Polynomial.C (K * (2 : ℝ) ^ (d - 1)) *
          (Polynomial.monicChebyshevT d).comp (Polynomial.C u * Polynomial.X + Polynomial.C v) =
          Polynomial.C (K * (2 : ℝ) ^ (d - 1)) *
            (Polynomial.C (u ^ d) * Polynomial.monicChebyshevT d) := by
        rwa [← mul_assoc, ← Polynomial.C_mul]
      calc (Polynomial.monicChebyshevT d).comp (Polynomial.C u * Polynomial.X + Polynomial.C v)
          = Polynomial.C (K * (2 : ℝ) ^ (d - 1))⁻¹ *
              (Polynomial.C (K * (2 : ℝ) ^ (d - 1)) *
                (Polynomial.monicChebyshevT d).comp
                  (Polynomial.C u * Polynomial.X + Polynomial.C v)) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hK2_ne, Polynomial.C_1, one_mul]
        _ = Polynomial.C (u ^ d) * Polynomial.monicChebyshevT d := by
            rw [hmul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hK2_ne,
              Polynomial.C_1, one_mul]
    obtain ⟨hu1, hv0⟩ := affine_self_sim_monicChebyshevT hd hu_pos hmonic_eq
    have hc₁_eq : c₁ = (b - a) / 2 := (div_eq_one_iff_eq hc₁_star.ne').mp hu1
    have hc₂_eq : c₂ = (a + b) / 2 := by
      have hsub0 : c₂ - (a + b) / 2 = 0 := (div_eq_zero_iff.mp hv0).resolve_right hc₁_star.ne'
      linarith
    exact ⟨hc₁_eq, hc₂_eq⟩
  refine ⟨⟨((b - a) / 2, (a + b) / 2), ⟨hc₁_star, hstar_zero⟩, fun w hw ↦ ?_⟩, hiff⟩
  obtain ⟨hc₁_eq, hc₂_eq⟩ := (hiff w.1 w.2).mp hw
  exact Prod.ext hc₁_eq hc₂_eq

/-- Sharpness of `2 ≤ d` in `existsUnique_pos_window_zero_gap`: at degree `d = 1` (`P = X`),
every nonzero scale `c₁ ≠ 0` gives `chebyshevOptimalityGap X c₁ 0 = 0`. -/
theorem deg_one_not_unique_pos_window_zero_gap :
    (∀ c₁ : ℝ, c₁ ≠ 0 → chebyshevOptimalityGap Polynomial.X c₁ 0 = 0) ∧
      ∃ c₁ c₁' : ℝ, 0 < c₁ ∧ 0 < c₁' ∧ c₁ ≠ c₁' ∧
        chebyshevOptimalityGap Polynomial.X c₁ 0 = 0 ∧
        chebyshevOptimalityGap Polynomial.X c₁' 0 = 0 := by
  have hall : ∀ c₁ : ℝ, c₁ ≠ 0 → chebyshevOptimalityGap Polynomial.X c₁ 0 = 0 :=
    fun c₁ hc₁ ↦ by
      have hd : 1 ≤ (Polynomial.X : ℝ[X]).natDegree := by simp
      rw [chebyshevOptimalityGap_eq_zero_iff hd hc₁ 0]
      simp [polyWindowShift_def, Polynomial.monicChebyshevT_def]
  exact ⟨hall, 1, 2, zero_lt_one, zero_lt_two, (by norm_num : (1 : ℝ) ≠ 2),
    hall 1 one_ne_zero, hall 2 two_ne_zero⟩

/-! ### 3. Cross-Module Synthesis: Recurrence, Scale Normalization, and Neural Engine -/

/-- For a three-term recurrence with `1 ≤ d` and nonvanishing step scalars `β_j ≠ 0` (`1 ≤ j ≤ d`),
`chebyshevWindowRatio (threeTermPoly c d) c₁ c₂` normalizes the shifted peak norm on `[-1, 1]` by
the product `|(∏_{j=1}^d β_j) * c₁ ^ (d + 1)|`. -/
theorem chebyshevWindowRatio_threeTermPoly (c : ThreeTermCoeffs ℝ) {d : ℕ} (hd : 1 ≤ d)
    (hβ : ∀ j, 1 ≤ j → j ≤ d → c.β j ≠ 0) (c₁ c₂ : ℝ) :
    chebyshevWindowRatio (threeTermPoly c d) c₁ c₂ =
      ‖(polyWindowShift (threeTermPoly c d) c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ /
        |(∏ j ∈ Finset.Icc 1 d, c.β j) * c₁ ^ (d + 1)| ∧
      chebyshevOptimalityGap (threeTermPoly c d) c₁ c₂ =
        ‖(polyWindowShift (threeTermPoly c d) c₁ c₂).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ /
          |(∏ j ∈ Finset.Icc 1 d, c.β j) * c₁ ^ (d + 1)| - (2 : ℝ)⁻¹ ^ d := by
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_threeTermPoly_of_ne_zero c hd hβ
  refine ⟨?_, ?_⟩
  · rw [chebyshevWindowRatio_def, hdeg, hlc]
  · rw [chebyshevOptimalityGap_def, chebyshevWindowRatio_def, hdeg, hlc, Nat.add_sub_cancel]

/-- Rescaled polynomial `(∏_{j=1}^{d-1} s_j)⁻¹ * threeTermPoly c d` realized by applying the
terminal readout `M_d` to the scale-normalized state `normalizedStateIterate c s X d`. -/
noncomputable def normalizedThreeTermPoly (c : ThreeTermCoeffs ℝ) (s : ℕ → ℝ) (d : ℕ) : ℝ[X] :=
  Polynomial.C (∏ j ∈ Finset.Ico 1 d, s j)⁻¹ * threeTermPoly c d

/-- Definitional unfolding of `normalizedThreeTermPoly`. -/
theorem normalizedThreeTermPoly_def (c : ThreeTermCoeffs ℝ) (s : ℕ → ℝ) (d : ℕ) :
    normalizedThreeTermPoly c s d =
      Polynomial.C (∏ j ∈ Finset.Ico 1 d, s j)⁻¹ * threeTermPoly c d := by
  rfl

/-- **End-to-End Downstream Scale-Invariance of State Normalization**: when intermediate state
norms `s_j > 0` (`1 ≤ j < d`, `1 ≤ d`) rescale `normalizedStateIterate c s X d`, the terminal
readout `M_d \tilde{V}_d` equals `aeval X (normalizedThreeTermPoly c s d)` and produces the exact
same `eigenSeparationMetric`, `linsolveNormalizedResidual`, and `spectralCondRatio` as the
unnormalized recurrence `threeTermPoly c d`. -/
theorem normalizedStateIterate_downstream_invariance {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m)
    (c : ThreeTermCoeffs ℝ) (s : ℕ → ℝ) (X : Matrix n n ℝ)
    {d : ℕ} (hd : 1 ≤ d) (hs : ∀ j, 1 ≤ j → j < d → 0 < s j) :
    readoutTransitionBlock c d X * normalizedStateIterate c s X d =
        aeval X (normalizedThreeTermPoly c s d) ∧
      eigenSeparationMetric lam k l hk hkm hl hlm (normalizedThreeTermPoly c s d) =
        eigenSeparationMetric lam k l hk hkm hl hlm (threeTermPoly c d) ∧
      linsolveNormalizedResidual X (normalizedThreeTermPoly c s d) =
        linsolveNormalizedResidual X (threeTermPoly c d) ∧
      spectralCondRatio hm (normalizedThreeTermPoly c s d) lam =
        spectralCondRatio hm (threeTermPoly c d) lam := by
  have hs_ne : ∀ j, 1 ≤ j → j < d → s j ≠ 0 := fun j hj1 hjd ↦ (hs j hj1 hjd).ne'
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico 1 d, s j :=
    Finset.prod_pos fun j hj ↦ hs j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  have hinv_pos : 0 < (∏ j ∈ Finset.Ico 1 d, s j)⁻¹ := inv_pos.mpr hprod_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readoutTransitionBlock_mul_normalizedStateIterate c s X hd hs_ne,
      threeTermMatrixOutput_eq_aeval c d X, normalizedThreeTermPoly_def,
      ← Polynomial.smul_eq_C_mul, map_smul]
  · rw [normalizedThreeTermPoly_def]
    exact eigenSeparationMetric_C_mul lam k l hk hkm hl hlm (threeTermPoly c d) hinv_pos.ne'
  · rw [normalizedThreeTermPoly_def]
    exact linsolveNormalizedResidual_C_mul X (threeTermPoly c d) hinv_pos
  · rw [normalizedThreeTermPoly_def]
    exact spectralCondRatio_C_mul hm hinv_pos.ne' (threeTermPoly c d) lam

/-- **End-to-End Chebyshev Neural Engine Synthesis**: for any spectral probe `pr`, boundary-anchored
eigenvalue embedding `embed`, and horizon `d ≥ 1`, pairing `anchoredEigenEngineCoeffs` with
`chebyshevBackboneLayer 5` generates `Polynomial.Chebyshev.T ℝ (d + 1) =
chebyshevEigenFilter (d + 1) (-1) 1`, evaluates on any matrix `X` to
`aeval X (Polynomial.Chebyshev.T ℝ (d + 1))`, and attains exact zero minimax optimality gap
`chebyshevOptimalityGap ... 1 0 = 0` on `[-1, 1]`. -/
theorem anchoredEigenEngine_chebyshevBackboneLayer_endToEnd {n : Type*} [Fintype n] [DecidableEq n]
    {k₀ l₀ m k' l' : ℕ} (hk₀ : 0 < k₀) (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m)
    (embed : EigenEmbeddingLayer k₀ l₀) (pr : SpectralProbe m) {d : ℕ} (hd : 1 ≤ d)
    (X : Matrix n n ℝ) :
    let c := anchoredEigenEngineCoeffs hk₀ hk' hl' hm embed (fun _ ↦ chebyshevBackboneLayer 5) pr
    threeTermPoly c d = Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ) ∧
      threeTermPoly c d = chebyshevEigenFilter (d + 1) (-1) 1 ∧
      threeTermMatrixOutput c d X = aeval X (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)) ∧
      chebyshevOptimalityGap (threeTermPoly c d) 1 0 = 0 := by
  intro c
  have hc : ∀ k, 1 ≤ k → k ≤ d →
      c.ρ k = 0 ∧ c.γ k = 0 ∧ c.η k = -1 ∧ c.α k = 0 ∧ c.β k = 2 := fun k _ _ ↦
    chebyshevBackboneLayer_anchoredEigenEngine_spec hk₀ hk' hl' hm embed pr k
  have hpoly : threeTermPoly c d = Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using threeTermPoly_chebyshev c hd hc
  have hfilter : chebyshevEigenFilter (d + 1) (-1) 1 =
      Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ) := by
    rw [chebyshevEigenFilter_def]
    have hlin : Polynomial.C (2 / (1 - (-1 : ℝ))) * Polynomial.X -
        Polynomial.C ((-1 + 1 : ℝ) / (1 - (-1))) = Polynomial.X := by
      norm_num
    rw [hlin, Polynomial.comp_X]
  have hmat : threeTermMatrixOutput c d X =
      aeval X (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)) := by
    rw [threeTermMatrixOutput_eq_aeval c d X, hpoly]
  have hgap :
      chebyshevOptimalityGap (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)) 1 0 = 0 := by
    have hdeg_T : (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).natDegree = d + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hd1 : 1 ≤ (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).natDegree := by
      rw [hdeg_T]; omega
    rw [chebyshevOptimalityGap_eq_zero_iff hd1 one_ne_zero 0, polyWindowShift_def,
      Polynomial.C_1, Polynomial.C_0, one_mul, add_zero, Polynomial.comp_X, hdeg_T,
      Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel, one_pow,
      mul_one, Polynomial.monicChebyshevT_def, Nat.add_sub_cancel, ← mul_assoc,
      ← Polynomial.C_mul, ← mul_pow]
    norm_num
  exact ⟨hpoly, hpoly.trans hfilter.symm, hmat, hpoly ▸ hgap⟩

end

end Papers.arxiv_2602_09530
