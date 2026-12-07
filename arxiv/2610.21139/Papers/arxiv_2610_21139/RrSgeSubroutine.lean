module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.BiasedSge
public import Papers.arxiv_2610_21139.BudgetedBlocks
public import Papers.arxiv_2610_21139.RecursiveRegularization

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Recursive Regularization with Biased SGE (Algorithm 4 and Theorem 2)

Formalization of Algorithm 4, Theorem 2 (`Eq. (5.16)`, `Eq. (5.17)`,
`Eq. (5.18)`), the admissibility compatibility observation
(`Eq. (5.19)`), and the instantiation of Definition 2
(`IsPGReductionSubroutine`) from Swati Gupta and Tianjiao Li, *When is a better LLM worth paying
for? Stochastic Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

- Universal constants, target suboptimality gaps, and bias admissibility: `rrTargetConst`,
  `rrBiasConst`, `rrTargetGap`, `rrSgeBiasAdm`, `rrSgeBiasAdm_imp_sgeBiasAdm`,
  `rrSgeBiasAdm_mono`, `isBlockAdmissible_of_terminal_rrSgeBiasAdm`.
- Per-level iteration counts and oracle complexity: `rrSgeIter1`, `rrSgeIterStep`,
  `rrSgeLevelIter`, `rrSgeTotalEvals`, `rrSgeTotalEvals_eq_sum`,
  `rrSgeTotalEvals_le_complexity`, `rrSgeTotalEvals_le_sgeComplexity`.
- Algorithm 4 trajectory on `ℕ → (ℕ → Ξ)`: `rrSgeHistory`, `rrSgeIterate`, `rrSgeSubroutine`,
  `rrSgeHistory_eq_of_le`, `rrSgeHistory_congr_lt`, `rrSgeIterate_congr_lt`,
  `rrSgeSubroutine_eq_of_eq_lt`, `rrSgeIterate_mem`, `measurable_rrSgeIterate_uncurry`,
  `prod_infinitePi_map_Iio_eval`.
- Theorem 2 and Definition 2 instantiation: `rrSge_level_accuracy`, `rrSge_pg_reduction`,
  `rrSge_isPGReductionSubroutine`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

universe u

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

/-! ### 1. Universal constants, target gaps, and bias admissibility -/

section ConstantsAndAdmissibility

/-- Universal target-gap constant `a = 1 / 4608` (`√a = √2 / 96`, `6 √a = √2 / 16`). -/
noncomputable def rrTargetConst : ℝ := 1 / 4608

/-- Definitional unfolding of `rrTargetConst`. -/
theorem rrTargetConst_def : rrTargetConst = 1 / 4608 := by rfl

/-- Positivity of `rrTargetConst`. -/
theorem rrTargetConst_pos : 0 < rrTargetConst := by rw [rrTargetConst_def]; norm_num

/-- Exact square root identity `√rrTargetConst = √2 / 96`. -/
theorem sqrt_rrTargetConst : Real.sqrt rrTargetConst = Real.sqrt 2 / 96 := by
  rw [rrTargetConst_def, show (1 / 4608 : ℝ) = 2 / 96 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Universal bias-admissibility constant `c₀ = 1 / 2500` in `Eq. (5.16)`. -/
noncomputable def rrBiasConst : ℝ := 1 / 2500

/-- Definitional unfolding of `rrBiasConst`. -/
theorem rrBiasConst_def : rrBiasConst = 1 / 2500 := by rfl

/-- Positivity of `rrBiasConst`. -/
theorem rrBiasConst_pos : 0 < rrBiasConst := by rw [rrBiasConst_def]; norm_num

/-- Compatibility inequality `rrBiasConst ≤ √3 / 72` (`Eq. (5.19)`). -/
theorem rrBiasConst_le_sgeConst : rrBiasConst ≤ Real.sqrt 3 / 72 := by
  rw [rrBiasConst_def]
  have hsq : (1 / 2500 : ℝ) ^ 2 ≤ (Real.sqrt 3 / 72) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq

/-- Bias-floor absorption inequality `216 * rrBiasConst ^ 2 ≤ rrTargetConst / 6`. -/
theorem rrBiasConst_sq_absorb : 216 * rrBiasConst ^ 2 ≤ rrTargetConst / 6 := by
  rw [rrBiasConst_def, rrTargetConst_def]; norm_num

/-- Target suboptimality gap `δ_j = a μ² R² / (S² ρ_j)` (`Eq. (5.22)`). -/
noncomputable def rrTargetGap (μ L R : ℝ) (j : ℕ) : ℝ :=
  rrTargetConst * μ ^ 2 * R ^ 2 / ((rrLevelCount μ L : ℝ) ^ 2 * rrRho μ j)

/-- Definitional unfolding of `rrTargetGap`. -/
theorem rrTargetGap_def (μ L R : ℝ) (j : ℕ) :
    rrTargetGap μ L R j =
      rrTargetConst * μ ^ 2 * R ^ 2 / ((rrLevelCount μ L : ℝ) ^ 2 * rrRho μ j) := by rfl

/-- Positivity of `rrTargetGap μ L R j` for `0 < μ` and `0 < R`. -/
theorem rrTargetGap_pos {μ L R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) :
    0 < rrTargetGap μ L R j := by
  rw [rrTargetGap_def]
  have hS : (0 : ℝ) < (rrLevelCount μ L : ℝ) := by have := one_le_rrLevelCount μ L; positivity
  have := rrRho_pos hμ j; have := rrTargetConst_pos; positivity

/-- Nonnegativity of `rrTargetGap μ L R j` for `0 < μ`. -/
theorem rrTargetGap_nonneg {μ L R : ℝ} (hμ : 0 < μ) (j : ℕ) :
    0 ≤ rrTargetGap μ L R j := by
  rw [rrTargetGap_def]; have := rrRho_pos hμ j; have := rrTargetConst_pos; positivity

/-- Product identity `ρ_j * δ_j = a μ² R² / S²` for `0 < μ`. -/
theorem rrRho_mul_rrTargetGap {μ L R : ℝ} (hμ : 0 < μ) (j : ℕ) :
    rrRho μ j * rrTargetGap μ L R j =
      rrTargetConst * μ ^ 2 * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2 := by
  rw [rrTargetGap_def]; field_simp [(rrRho_pos hμ j).ne']

/-- Doubling relation `δ_j = 2 * δ_{j + 1}` for `1 ≤ j` and `0 < μ`. -/
theorem rrTargetGap_eq_two_mul_succ {μ L R : ℝ} (hμ : 0 < μ) {j : ℕ} (hj : 1 ≤ j) :
    rrTargetGap μ L R j = 2 * rrTargetGap μ L R (j + 1) := by
  rw [rrTargetGap_def, rrTargetGap_def, rrRho_two_mul μ hj]
  have hS : (rrLevelCount μ L : ℝ) ≠ 0 := by have := one_le_rrLevelCount μ L; positivity
  field_simp [(rrRho_pos hμ j).ne', hS]

private lemma sum_half_pow_Icc (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (i - 1) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        Nat.add_sub_cancel, pow_succ]; ring

/-- Geometric sum bound `∑_{i=1}^m δ_i ≤ 2 a μ R² / S²`
(Section 5.2, effective residual variance bound). -/
theorem sum_rrTargetGap_le {μ L R : ℝ} (hμ : 0 < μ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, rrTargetGap μ L R i ≤
      2 * rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2 := by
  have hS_ne : (rrLevelCount μ L : ℝ) ≠ 0 := by have := one_le_rrLevelCount μ L; positivity
  have hterm : ∀ i ∈ Finset.Icc 1 m, rrTargetGap μ L R i =
      (rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (i - 1) := by
    intro i _; rw [rrTargetGap_def, rrRho_def, one_div_pow]
    have h2 : (2 : ℝ) ^ (i - 1) ≠ 0 := by positivity
    field_simp [hμ.ne', hS_ne, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_half_pow_Icc]
  have hfac : 0 ≤ rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2 := by
    have := rrTargetConst_pos; positivity
  have h1 : 2 * (1 - (1 / 2 : ℝ) ^ m) ≤ 2 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_left h1 hfac).trans_eq (by ring)

/-- Bias-admissibility condition `Adm_PG^{RR+SGE}(R, B)` (`Eq. (5.16)`):
`B ≤ rrBiasConst * μ * R / rrLevelCount μ L`. -/
def rrSgeBiasAdm (μ L R B : ℝ) : Prop :=
  B ≤ rrBiasConst * μ * R / (rrLevelCount μ L : ℝ)

/-- Unfolding equivalence for `rrSgeBiasAdm`. -/
@[simp, grind =]
theorem rrSgeBiasAdm_iff {μ L R B : ℝ} :
    rrSgeBiasAdm μ L R B ↔ B ≤ rrBiasConst * μ * R / (rrLevelCount μ L : ℝ) := Iff.rfl

/-- Admissibility compatibility (`Eq. (5.19)`):
`rrSgeBiasAdm μ L R B → sgeBiasAdm μ R B` for `0 < μ` and `0 ≤ R`. -/
theorem rrSgeBiasAdm_imp_sgeBiasAdm {μ L R B : ℝ} (hμ : 0 < μ) (hR : 0 ≤ R)
    (h : rrSgeBiasAdm μ L R B) : sgeBiasAdm μ R B := by
  rw [rrSgeBiasAdm_iff] at h; rw [sgeBiasAdm_iff]
  have hS : (1 : ℝ) ≤ (rrLevelCount μ L : ℝ) := Nat.one_le_cast.mpr (one_le_rrLevelCount μ L)
  have hdiv := div_le_self (by have := rrBiasConst_pos; positivity : 0 ≤ rrBiasConst * μ * R) hS
  have hmul := mul_le_mul_of_nonneg_right rrBiasConst_le_sgeConst (mul_nonneg hμ.le hR)
  linarith [show rrBiasConst * (μ * R) = rrBiasConst * μ * R by ring,
    show Real.sqrt 3 / 72 * (μ * R) = Real.sqrt 3 * μ * R / 72 by ring]

/-- Monotonicity of `rrSgeBiasAdm` in the target radius `R`. -/
theorem rrSgeBiasAdm_mono {μ L R₁ R₂ B : ℝ} (hμ : 0 < μ) (hR : R₁ ≤ R₂)
    (h : rrSgeBiasAdm μ L R₁ B) : rrSgeBiasAdm μ L R₂ B := by
  rw [rrSgeBiasAdm_iff] at h ⊢
  have hS : (0 : ℝ) < (rrLevelCount μ L : ℝ) := by have := one_le_rrLevelCount μ L; positivity
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (mul_nonneg rrBiasConst_pos.le hμ.le)) hS.le)

/-- Terminal RR+SGE PG-admissibility at `t - 1` implies full homogeneous-block admissibility
for the SGE contraction / RR+SGE PG-reduction pair (`Eq. (5.19)`). -/
theorem isBlockAdmissible_of_terminal_rrSgeBiasAdm {μ L R₀ : ℝ} (hμ : 0 < μ) (hR₀ : 0 < R₀)
    {s t : ℕ} {b : ℝ} (hterm : rrSgeBiasAdm μ L (stageRadius R₀ (t - 1)) b) :
    IsBlockAdmissible (sgeBiasAdm μ) (rrSgeBiasAdm μ L) R₀ s t b :=
  isBlockAdmissible_of_terminal_admPG hR₀
    (fun _ _ hR h ↦ rrSgeBiasAdm_imp_sgeBiasAdm hμ hR.le h)
    (fun _ _ _ _ hle h ↦ by
      rw [sgeBiasAdm_iff] at h ⊢
      exact h.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.sqrt_nonneg 3) hμ.le)) (by norm_num)))
    hterm

end ConstantsAndAdmissibility

/-! ### 2. Per-level iteration counts, complexity bounds, and rate algebra -/

section ComplexityAndRates

/-- First-level (`j = 1`) deterministic SGE iteration count (`Eq. (5.23)`). -/
noncomputable def rrSgeIter1 (μ L cL sigmaSq R : ℝ) : ℕ :=
  max 1 (Nat.ceil (3350 * (rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ) +
    4423680 * (rrLevelCount μ L : ℝ) ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2)))

/-- Definitional unfolding of `rrSgeIter1`. -/
theorem rrSgeIter1_def (μ L cL sigmaSq R : ℝ) :
    rrSgeIter1 μ L cL sigmaSq R =
      max 1 (Nat.ceil (3350 * (rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ) +
        4423680 * (rrLevelCount μ L : ℝ) ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2))) := by rfl

/-- `rrSgeIter1` is always at least `1`. -/
theorem one_le_rrSgeIter1 (μ L cL sigmaSq R : ℝ) : 1 ≤ rrSgeIter1 μ L cL sigmaSq R :=
  rrSgeIter1_def μ L cL sigmaSq R ▸ le_max_left _ _

/-- Subsequent-level (`j ≥ 2`) deterministic SGE iteration count
(`Eq. (5.25)`). -/
noncomputable def rrSgeIterStep (μ L cL sigmaSq R : ℝ) : ℕ :=
  max 2 (Nat.ceil (72 * Real.sqrt (L / μ) + 4608 * (cL / μ) +
    10616832 * (rrLevelCount μ L : ℝ) ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2)))

/-- Definitional unfolding of `rrSgeIterStep`. -/
theorem rrSgeIterStep_def (μ L cL sigmaSq R : ℝ) :
    rrSgeIterStep μ L cL sigmaSq R =
      max 2 (Nat.ceil (72 * Real.sqrt (L / μ) + 4608 * (cL / μ) +
        10616832 * (rrLevelCount μ L : ℝ) ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2))) := by rfl

/-- `rrSgeIterStep` is always at least `2`. -/
theorem two_le_rrSgeIterStep (μ L cL sigmaSq R : ℝ) : 2 ≤ rrSgeIterStep μ L cL sigmaSq R :=
  rrSgeIterStep_def μ L cL sigmaSq R ▸ le_max_left _ _

/-- Per-level SGE iteration count `k_j` for level `j` of Algorithm 4. -/
noncomputable def rrSgeLevelIter (μ L cL sigmaSq R : ℝ) (j : ℕ) : ℕ :=
  if j ≤ 1 then rrSgeIter1 μ L cL sigmaSq R else rrSgeIterStep μ L cL sigmaSq R

/-- Definitional unfolding of `rrSgeLevelIter`. -/
theorem rrSgeLevelIter_def (μ L cL sigmaSq R : ℝ) (j : ℕ) :
    rrSgeLevelIter μ L cL sigmaSq R j =
      if j ≤ 1 then rrSgeIter1 μ L cL sigmaSq R else rrSgeIterStep μ L cL sigmaSq R := by rfl

/-- At level `1`, `rrSgeLevelIter` equals `rrSgeIter1`. -/
@[simp] theorem rrSgeLevelIter_one (μ L cL sigmaSq R : ℝ) :
    rrSgeLevelIter μ L cL sigmaSq R 1 = rrSgeIter1 μ L cL sigmaSq R := by
  rw [rrSgeLevelIter_def]; simp

/-- For `2 ≤ j`, `rrSgeLevelIter` equals `rrSgeIterStep`. -/
theorem rrSgeLevelIter_of_two_le (μ L cL sigmaSq R : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    rrSgeLevelIter μ L cL sigmaSq R j = rrSgeIterStep μ L cL sigmaSq R := by
  rw [rrSgeLevelIter_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Every per-level iteration count `rrSgeLevelIter ... j` is at least `1`. -/
theorem one_le_rrSgeLevelIter (μ L cL sigmaSq R : ℝ) (j : ℕ) :
    1 ≤ rrSgeLevelIter μ L cL sigmaSq R j := by
  rw [rrSgeLevelIter_def]; split_ifs
  · exact one_le_rrSgeIter1 μ L cL sigmaSq R
  · exact le_trans (by decide : 1 ≤ 2) (two_le_rrSgeIterStep μ L cL sigmaSq R)

/-- Total stochastic-gradient evaluations across all `S = rrLevelCount μ L` levels of
Algorithm 4 (`Eq. (5.18)`). -/
noncomputable def rrSgeTotalEvals (μ L cL sigmaSq R : ℝ) : ℕ :=
  rrSgeIter1 μ L cL sigmaSq R + (rrLevelCount μ L - 1) * rrSgeIterStep μ L cL sigmaSq R

/-- Definitional unfolding of `rrSgeTotalEvals`. -/
theorem rrSgeTotalEvals_def (μ L cL sigmaSq R : ℝ) :
    rrSgeTotalEvals μ L cL sigmaSq R =
      rrSgeIter1 μ L cL sigmaSq R + (rrLevelCount μ L - 1) * rrSgeIterStep μ L cL sigmaSq R := by
  rfl

/-- Exact sum decomposition of `rrSgeTotalEvals` over levels `j ∈ Icc 1 (rrLevelCount μ L)`. -/
theorem rrSgeTotalEvals_eq_sum (μ L cL sigmaSq R : ℝ) :
    rrSgeTotalEvals μ L cL sigmaSq R =
      ∑ j ∈ Finset.Icc 1 (rrLevelCount μ L), rrSgeLevelIter μ L cL sigmaSq R j := by
  set S := rrLevelCount μ L
  have hS : 1 ≤ S := one_le_rrLevelCount μ L
  have hsplit : Finset.Icc 1 S = insert 1 (Finset.Icc 2 S) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [rrSgeTotalEvals_def, hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    rrSgeLevelIter_one]
  congr 1
  rw [Finset.sum_congr rfl fun j hj ↦
      rrSgeLevelIter_of_two_le μ L cL sigmaSq R (Finset.mem_Icc.mp hj).1,
    Finset.sum_const, Nat.card_Icc, smul_eq_mul,
    show S + 1 - 2 = rrLevelCount μ L - 1 by dsimp only [S]; omega]

private lemma rrSgeTotalEvals_sharp_le {μ L cL sigmaSq R : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcL : 0 ≤ cL) (hσ : 0 ≤ sigmaSq) (hR : 0 < R) :
    (rrSgeTotalEvals μ L cL sigmaSq R : ℝ) ≤
      7960 * (rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ) +
        10616832 * (rrLevelCount μ L : ℝ) ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2) := by
  set S : ℝ := (rrLevelCount μ L : ℝ)
  set r : ℝ := Real.sqrt (L / μ); set c : ℝ := cL / μ; set v : ℝ := sigmaSq / (μ ^ 2 * R ^ 2)
  have hS1 : 1 ≤ S := Nat.one_le_cast.mpr (one_le_rrLevelCount μ L)
  have hr1 : 1 ≤ r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμL)
  have hc0 : 0 ≤ c := div_nonneg hcL hμ.le
  have hv0 : 0 ≤ v := div_nonneg hσ (by positivity)
  have h1_le : (rrSgeIter1 μ L cL sigmaSq R : ℝ) ≤
      3351 * S * (r + c) + 4423680 * S ^ 2 * v := by
    rw [rrSgeIter1_def, Nat.cast_max, Nat.cast_one,
      show 4423680 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) = 4423680 * S ^ 2 * v by ring]
    have hceil := Nat.ceil_lt_add_one
      (by nlinarith : 0 ≤ 3350 * S * (r + c) + 4423680 * S ^ 2 * v)
    exact max_le (by nlinarith) (by nlinarith)
  have h2_le : (rrSgeIterStep μ L cL sigmaSq R : ℝ) ≤
      4609 * (r + c) + 10616832 * S ^ 2 * v := by
    rw [rrSgeIterStep_def, Nat.cast_max, Nat.cast_ofNat,
      show 10616832 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) = 10616832 * S ^ 2 * v by ring]
    have hceil := Nat.ceil_lt_add_one
      (by nlinarith : 0 ≤ 72 * r + 4608 * c + 10616832 * S ^ 2 * v)
    exact max_le (by nlinarith) (by nlinarith)
  rw [rrSgeTotalEvals_def, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (one_le_rrLevelCount μ L), Nat.cast_one,
    show 10616832 * S ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2) = 10616832 * S ^ 3 * v by ring]
  have hprod := mul_le_mul_of_nonneg_left h2_le (by linarith : 0 ≤ S - 1)
  nlinarith [mul_nonneg (show 0 ≤ r + c by linarith) (show 0 ≤ S by linarith),
    mul_nonneg hv0 (sq_nonneg S)]

/-- Total oracle-evaluation complexity bound for Algorithm 4
(`Eq. (5.18)`). -/
theorem rrSgeTotalEvals_le_complexity {μ L cL sigmaSq R : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcL : 0 ≤ cL) (hσ : 0 ≤ sigmaSq) (hR : 0 < R) :
    (rrSgeTotalEvals μ L cL sigmaSq R : ℝ) ≤
      10616835 * ((rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ) +
        (rrLevelCount μ L : ℝ) ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2)) := by
  have h := rrSgeTotalEvals_sharp_le hμ hμL hcL hσ hR
  have h1 : 0 ≤ (rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ) := by positivity
  have h2 : 0 ≤ (rrLevelCount μ L : ℝ) ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2) := by positivity
  linarith [show 7960 * (rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ) =
    7960 * ((rrLevelCount μ L : ℝ) * (Real.sqrt (L / μ) + cL / μ)) by ring,
    show 10616832 * (rrLevelCount μ L : ℝ) ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2) =
    10616832 * ((rrLevelCount μ L : ℝ) ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2)) by ring]

/-- Polylogarithmic overhead comparison `\widetilde{T}^{RR+SGE}(R, λ) ≤ O(S^3) * T^{SGE}(R, λ)`
(Theorem 2). -/
theorem rrSgeTotalEvals_le_sgeComplexity {μ L cL sigmaSq R : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcL : 0 ≤ cL) (hσ : 0 ≤ sigmaSq) (hR : 0 < R) :
    (rrSgeTotalEvals μ L cL sigmaSq R : ℝ) ≤
      3616 * (rrLevelCount μ L : ℝ) ^ 3 * sgeComplexity μ L cL sigmaSq R := by
  set T := sgeComplexity μ L cL sigmaSq R; set S : ℝ := (rrLevelCount μ L : ℝ)
  have hS1 : 1 ≤ S := Nat.one_le_cast.mpr (one_le_rrLevelCount μ L)
  have hT_nn : 0 ≤ T := (sgeCoarseCost_nonneg μ L cL).trans (le_max_left _ _)
  have hsqrt : 98 * Real.sqrt (L / μ) ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hcL_le : 102 * cL / μ ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsig : 3072 * sigmaSq / (μ ^ 2 * R ^ 2) ≤ T := by
    have h : sgeFineCoeff μ sigmaSq / R ^ 2 ≤ T := le_max_right _ _
    rwa [sgeFineCoeff_def, div_div] at h
  have hrc : Real.sqrt (L / μ) + cL / μ ≤ (1 / 98 + 1 / 102) * T := by
    linarith [show 102 * (cL / μ) = 102 * cL / μ by ring]
  have hv : sigmaSq / (μ ^ 2 * R ^ 2) ≤ T / 3072 := by
    linarith [show 3072 * (sigmaSq / (μ ^ 2 * R ^ 2)) = 3072 * sigmaSq / (μ ^ 2 * R ^ 2) by ring]
  have hS_le : S ≤ S ^ 3 := le_self_pow₀ hS1 (by decide)
  have hsharp := rrSgeTotalEvals_sharp_le hμ hμL hcL hσ hR
  have hpart1 : 7960 * S * (Real.sqrt (L / μ) + cL / μ) ≤
      7960 * S ^ 3 * ((1 / 98 + 1 / 102) * T) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hrc (by positivity))
  have hpart2 : 10616832 * S ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2) ≤ 10616832 * S ^ 3 * (T / 3072) := by
    rw [show 10616832 * S ^ 3 * sigmaSq / (μ ^ 2 * R ^ 2) =
      10616832 * S ^ 3 * (sigmaSq / (μ ^ 2 * R ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hfin := mul_le_mul_of_nonneg_right
    (by norm_num : (7960 * (1 / 98 + 1 / 102) + 10616832 / 3072 : ℝ) ≤ 3616)
    (mul_nonneg (by positivity : 0 ≤ S ^ 3) hT_nn)
  linarith [show 7960 * S ^ 3 * ((1 / 98 + 1 / 102) * T) + 10616832 * S ^ 3 * (T / 3072) =
      (7960 * (1 / 98 + 1 / 102) + 10616832 / 3072) * (S ^ 3 * T) by ring,
    show (3616 : ℝ) * (S ^ 3 * T) = 3616 * S ^ 3 * T by ring]

private lemma rrSge_bias_term_le {μ L R B : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hB_nn : 0 ≤ B)
    (hadm : rrSgeBiasAdm μ L R B) (j : ℕ) :
    216 * B ^ 2 / rrRho μ j ≤ rrTargetGap μ L R j / 6 := by
  have hS : (0 : ℝ) < (rrLevelCount μ L : ℝ) := by have := one_le_rrLevelCount μ L; positivity
  have hρ : 0 < rrRho μ j := rrRho_pos hμ j
  have hBsq := (sq_le_sq₀ hB_nn (by have := rrBiasConst_pos; positivity)).mpr
    (rrSgeBiasAdm_iff.mp hadm)
  rw [rrTargetGap_def]
  have h1 : 216 * B ^ 2 / rrRho μ j ≤
      (216 * rrBiasConst ^ 2) * (μ ^ 2 * R ^ 2 / ((rrLevelCount μ L : ℝ) ^ 2 * rrRho μ j)) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBsq (by norm_num : (0 : ℝ) ≤ 216)) hρ.le).trans_eq
      (by field_simp [hS.ne', hρ.ne'])
  have h2 := mul_le_mul_of_nonneg_right rrBiasConst_sq_absorb
    (show 0 ≤ μ ^ 2 * R ^ 2 / ((rrLevelCount μ L : ℝ) ^ 2 * rrRho μ j) by positivity)
  linarith [show rrTargetConst / 6 * (μ ^ 2 * R ^ 2 / ((rrLevelCount μ L : ℝ) ^ 2 * rrRho μ j)) =
    rrTargetConst * μ ^ 2 * R ^ 2 / ((rrLevelCount μ L : ℝ) ^ 2 * rrRho μ j) / 6 by ring]

private lemma rrSge_level1_rate_le {μ L cL sigmaSq B R : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcL : 0 ≤ cL) (hσ : 0 ≤ sigmaSq) (hB : 0 ≤ B) (hR : 0 < R) (hadm : rrSgeBiasAdm μ L R B) :
    let k : ℝ := (rrSgeIter1 μ L cL sigmaSq R : ℝ)
    (73 * L / (k * (k + 2)) + 162 * cL / (k * (k + 2)) + 486 * cL ^ 2 / (μ * k * (k + 2))) *
        R ^ 2 + (192 * sigmaSq) / (μ * (k + 2)) + 216 * B ^ 2 / μ ≤
      rrTargetGap μ L R 1 := by
  intro k; set S : ℝ := (rrLevelCount μ L : ℝ); set δ := rrTargetGap μ L R 1
  have hS1 : 1 ≤ S := Nat.one_le_cast.mpr (one_le_rrLevelCount μ L)
  have hS_pos : 0 < S := by linarith
  have hk1 : 1 ≤ k := Nat.one_le_cast.mpr (one_le_rrSgeIter1 μ L cL sigmaSq R)
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k + 2 := by linarith
  have hk_ge : 3350 * S * (Real.sqrt (L / μ) + cL / μ) +
      4423680 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hδ_eq : δ = rrTargetConst * μ * R ^ 2 / S ^ 2 := by
    dsimp only [δ, S]; rw [rrTargetGap_def, rrRho_one]; field_simp [hμ.ne', hS_pos.ne']
  have hδ_nn : 0 ≤ δ := rrTargetGap_nonneg hμ 1
  have hterm1 : (73 * L / (k * (k + 2)) + 162 * cL / (k * (k + 2)) +
      486 * cL ^ 2 / (μ * k * (k + 2))) * R ^ 2 ≤ δ / 5 := by
    set u : ℝ := Real.sqrt (L / μ) + cL / μ
    have hr1 : 1 ≤ Real.sqrt (L / μ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμL)
    have hu_pos : 0 < u := by positivity
    have hnum_le : 73 * L + 162 * cL + 486 * cL ^ 2 / μ ≤ 486 * μ * u ^ 2 := by
      have hu2 : u ^ 2 = L / μ + 2 * Real.sqrt (L / μ) * (cL / μ) + (cL / μ) ^ 2 := by
        dsimp only [u]; rw [add_sq, Real.sq_sqrt (div_nonneg (lt_of_lt_of_le hμ hμL).le hμ.le)]
      have hmul : μ * u ^ 2 = L + 2 * Real.sqrt (L / μ) * cL + cL ^ 2 / μ := by
        rw [hu2]; field_simp [hμ.ne']
      have h2c : cL ≤ Real.sqrt (L / μ) * cL := by nlinarith
      linarith [show 486 * μ * u ^ 2 = 486 * (L + 2 * Real.sqrt (L / μ) * cL + cL ^ 2 / μ) by
        rw [← hmul]; ring, show 486 * cL ^ 2 / μ = 486 * (cL ^ 2 / μ) by ring,
        lt_of_lt_of_le hμ hμL, div_nonneg (sq_nonneg cL) hμ.le]
    have hk_u : 3350 * S * u ≤ k := by
      have : 0 ≤ 4423680 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) := by positivity
      linarith
    have hk_sq : (3350 * S * u) ^ 2 ≤ k * (k + 2) :=
      ((sq_le_sq₀ (by positivity) hk_pos.le).mpr hk_u).trans (by nlinarith)
    rw [show (73 * L / (k * (k + 2)) + 162 * cL / (k * (k + 2)) +
        486 * cL ^ 2 / (μ * k * (k + 2))) * R ^ 2 =
        (73 * L + 162 * cL + 486 * cL ^ 2 / μ) * R ^ 2 / (k * (k + 2)) by
      field_simp [hμ.ne', hk_pos.ne', hk2_pos.ne'], hδ_eq, rrTargetConst_def]
    calc (73 * L + 162 * cL + 486 * cL ^ 2 / μ) * R ^ 2 / (k * (k + 2))
        ≤ (486 * μ * u ^ 2) * R ^ 2 / (3350 * S * u) ^ 2 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le (sq_nonneg R))
            (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hk_sq)
      _ = (486 / 3350 ^ 2) * (μ * R ^ 2 / S ^ 2) := by field_simp [hS_pos.ne', hu_pos.ne']
      _ ≤ (1 / 4608) * μ * R ^ 2 / S ^ 2 / 5 := by
          rw [show (1 / 4608 : ℝ) * μ * R ^ 2 / S ^ 2 / 5 =
            (1 / 23040) * (μ * R ^ 2 / S ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hterm2 : (192 * sigmaSq) / (μ * (k + 2)) ≤ δ / 5 := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simp only [mul_zero, zero_div]; linarith
    · have hk_sig : 4423680 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) ≤ k + 2 := by
        have : 0 ≤ 3350 * S * (Real.sqrt (L / μ) + cL / μ) := by positivity
        linarith
      have hmul := (div_le_iff₀ (by positivity)).mp hk_sig
      rw [hδ_eq, rrTargetConst_def, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hterm3 : 216 * B ^ 2 / μ ≤ δ / 6 := by
    simpa only [rrRho_one] using rrSge_bias_term_le hμ hR hB hadm 1
  linarith

private lemma rrSge_levelStep_rate_le {μ L cL sigmaSq B R : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcL : 0 ≤ cL) (hσ : 0 ≤ sigmaSq) (hB : 0 ≤ B) (hR : 0 < R) (hadm : rrSgeBiasAdm μ L R B)
    {m : ℕ} (hm : 1 ≤ m) :
    let k : ℝ := (rrSgeIterStep μ L cL sigmaSq R : ℝ)
    let ρ : ℝ := rrRho μ (m + 1)
    let δm : ℝ := rrTargetGap μ L R m
    let δn : ℝ := rrTargetGap μ L R (m + 1)
    (72 * (3 * L) / (k * (k + 2)) + 162 * cL / (k * (k + 2)) +
        486 * cL ^ 2 / (ρ * k * (k + 2))) * (δm / rrRho μ m) +
      (2 / (9 * k * (k + 2))) * δm +
      (192 * (sigmaSq + cL * (2 * rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2))) /
        (ρ * (k + 2)) +
      216 * B ^ 2 / ρ ≤ δn := by
  intro k ρ δm δn; set S : ℝ := (rrLevelCount μ L : ℝ)
  have hS_pos : 0 < S := by have := one_le_rrLevelCount μ L; positivity
  have hρ_pos : 0 < ρ := rrRho_pos hμ (m + 1)
  have hρ_ge : μ ≤ ρ := by
    dsimp only [ρ]; rw [rrRho_succ]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have hk2 : 2 ≤ k := by dsimp only [k]; exact_mod_cast two_le_rrSgeIterStep μ L cL sigmaSq R
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k + 2 := by linarith
  have hk_ge : 72 * Real.sqrt (L / μ) + 4608 * (cL / μ) +
      10616832 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hδn_nn : 0 ≤ δn := rrTargetGap_nonneg hμ (m + 1)
  have hδm_eq : δm = 2 * δn := rrTargetGap_eq_two_mul_succ hμ hm
  have hdist_eq : δm / rrRho μ m = 4 * δn / ρ := by
    rw [hδm_eq, show ρ = 2 * rrRho μ m from rrRho_two_mul μ hm]
    field_simp [(rrRho_pos hμ m).ne']; ring
  have hk_c_le : 4608 * cL ≤ μ * k := by
    have hk_c : 4608 * (cL / μ) ≤ k := by
      have : 0 ≤ 72 * Real.sqrt (L / μ) + 10616832 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) := by
        positivity
      linarith
    linarith [mul_le_mul_of_nonneg_left hk_c hμ.le,
      show μ * (4608 * (cL / μ)) = 4608 * cL by field_simp [hμ.ne']]
  have hA : (72 * (3 * L) / (k * (k + 2))) * (4 * δn / ρ) ≤ δn / 6 := by
    have hk_r : 72 * Real.sqrt (L / μ) ≤ k := by
      have : 0 ≤ 4608 * (cL / μ) + 10616832 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) := by positivity
      linarith
    have hsq := ((sq_le_sq₀ (by positivity) hk_pos.le).mpr hk_r).trans
      (by nlinarith : k ^ 2 ≤ k * (k + 2))
    rw [mul_pow, Real.sq_sqrt (div_nonneg (lt_of_lt_of_le hμ hμL).le hμ.le)] at hsq
    have hmul : 5184 * L ≤ ρ * (k * (k + 2)) :=
      (by linarith [mul_le_mul_of_nonneg_left hsq hμ.le,
        show μ * ((72 : ℝ) ^ 2 * (L / μ)) = 5184 * L by field_simp [hμ.ne']; ring] :
        5184 * L ≤ μ * (k * (k + 2))).trans (mul_le_mul_of_nonneg_right hρ_ge (by positivity))
    rw [show (72 * (3 * L) / (k * (k + 2))) * (4 * δn / ρ) =
        (864 * L / (ρ * (k * (k + 2)))) * δn by
          field_simp [hk_pos.ne', hk2_pos.ne', hρ_pos.ne']; ring,
      show δn / 6 = (1 / 6) * δn by ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) hδn_nn
  have hB_t : (162 * cL / (k * (k + 2))) * (4 * δn / ρ) ≤ δn / 12 := by
    have hmul : 4 * 4608 * cL ≤ ρ * (k * (k + 2)) := by
      have h2 : 4608 * cL ≤ ρ * k := hk_c_le.trans (mul_le_mul_of_nonneg_right hρ_ge hk_pos.le)
      nlinarith [show (4 : ℝ) ≤ k + 2 by linarith]
    rw [show (162 * cL / (k * (k + 2))) * (4 * δn / ρ) =
        (648 * cL / (ρ * (k * (k + 2)))) * δn by
          field_simp [hk_pos.ne', hk2_pos.ne', hρ_pos.ne']; ring,
      show δn / 12 = (1 / 12) * δn by ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) hδn_nn
  have hC : (486 * cL ^ 2 / (ρ * k * (k + 2))) * (4 * δn / ρ) ≤ δn / 12 := by
    have h1 : 4608 * cL ≤ ρ * k := hk_c_le.trans (mul_le_mul_of_nonneg_right hρ_ge hk_pos.le)
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr h1
    have hmul : 4608 ^ 2 * cL ^ 2 ≤ ρ ^ 2 * (k * (k + 2)) := by
      rw [mul_pow, mul_pow] at hsq; nlinarith [sq_nonneg ρ, hk_pos]
    rw [show (486 * cL ^ 2 / (ρ * k * (k + 2))) * (4 * δn / ρ) =
        (1944 * cL ^ 2 / (ρ ^ 2 * (k * (k + 2)))) * δn by
          field_simp [hk_pos.ne', hk2_pos.ne', hρ_pos.ne']; ring,
      show δn / 12 = (1 / 12) * δn by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by have : (1944 * 12 : ℝ) ≤ 4608 ^ 2 := by norm_num
          nlinarith [sq_nonneg cL])) hδn_nn
  have hD : (2 / (9 * k * (k + 2))) * δm ≤ δn / 12 := by
    rw [hδm_eq, show (2 / (9 * k * (k + 2))) * (2 * δn) = (4 / (9 * k * (k + 2))) * δn by ring,
      show δn / 12 = (1 / 12) * δn by ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)) hδn_nn
  have hE1 : (192 * sigmaSq) / (ρ * (k + 2)) ≤ δn / 12 := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simp only [mul_zero, zero_div]; linarith
    · have hk_sig : 10616832 * S ^ 2 * sigmaSq / (μ ^ 2 * R ^ 2) ≤ k + 2 := by
        have : 0 ≤ 72 * Real.sqrt (L / μ) + 4608 * (cL / μ) := by positivity
        linarith
      have hmul := (div_le_iff₀ (by positivity)).mp hk_sig
      dsimp only [δn]; rw [rrTargetGap_def, rrTargetConst_def, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hE2 : (192 * (cL * (2 * rrTargetConst * μ * R ^ 2 / S ^ 2))) / (ρ * (k + 2)) ≤
      δn / 12 := by
    have hmul : 4608 * cL ≤ μ * (k + 2) := by nlinarith
    have hid : (192 * (cL * (2 * rrTargetConst * μ * R ^ 2 / S ^ 2))) / (ρ * (k + 2)) =
        (384 * cL / (μ * (k + 2))) * δn := by
      dsimp only [δn, ρ, S]; rw [rrTargetGap_def]
      field_simp [hμ.ne', hS_pos.ne', hρ_pos.ne', hk2_pos.ne']; ring
    rw [hid, show δn / 12 = (1 / 12) * δn by ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) hδn_nn
  have hF : 216 * B ^ 2 / ρ ≤ δn / 6 := rrSge_bias_term_le hμ hR hB hadm (m + 1)
  rw [hdist_eq]
  linarith [show (72 * (3 * L) / (k * (k + 2)) + 162 * cL / (k * (k + 2)) +
      486 * cL ^ 2 / (ρ * k * (k + 2))) * (4 * δn / ρ) =
    (72 * (3 * L) / (k * (k + 2))) * (4 * δn / ρ) + (162 * cL / (k * (k + 2))) * (4 * δn / ρ) +
      (486 * cL ^ 2 / (ρ * k * (k + 2))) * (4 * δn / ρ) by ring,
    show (192 * (sigmaSq + cL * (2 * rrTargetConst * μ * R ^ 2 / S ^ 2))) / (ρ * (k + 2)) =
      (192 * sigmaSq) / (ρ * (k + 2)) +
        (192 * (cL * (2 * rrTargetConst * μ * R ^ 2 / S ^ 2))) / (ρ * (k + 2)) by ring]

end ComplexityAndRates

/-! ### 3. Algorithm 4 stochastic trajectory and coordinate-independence Fubini -/

section Algorithm4Trajectory

variable {d : ℕ} {Ξ : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X) (μ L : ℝ)

/-- Structurally recursive iterate history of Algorithm 4 on
`ℕ → (ℕ → Ξ)`. Level `j + 1` runs single-oracle biased SGE (`m = 1`) on the shifted oracle
`rrOracle` for `rrSgeLevelIter ... (j + 1)` iterations using seed stream `ω j`, without depending
on the unknown minimizer `x^*`. -/
noncomputable def rrSgeHistory (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin d))
  | 0 => fun _ ↦ x₀
  | j + 1 =>
      let hist := rrSgeHistory so R x₀ ω j
      let L_j := if j = 0 then L else 3 * L
      let η_j := sgeEtaMin (rrRho μ (j + 1)) L_j so.stateModulus 1
      let k_j := rrSgeLevelIter μ L so.stateModulus so.residualVarSq R (j + 1)
      let next := sgeSingleX X hXne hXclosed hXconv (rrRho μ (j + 1)) η_j
        (rrOracle so μ hist (fun _ ↦ 0) j) (hist j) k_j (ω j)
      fun i ↦ if i = j + 1 then next else hist i

/-- Base equation of `rrSgeHistory` at level `0`. -/
@[simp] theorem rrSgeHistory_zero (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) (i : ℕ) :
    rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω 0 i = x₀ := by rfl

/-- Step equation of `rrSgeHistory` at level `j + 1`. -/
theorem rrSgeHistory_succ (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) (j i : ℕ) :
    rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω (j + 1) i =
      if i = j + 1 then
        sgeSingleX X hXne hXclosed hXconv (rrRho μ (j + 1))
          (sgeEtaMin (rrRho μ (j + 1)) (if j = 0 then L else 3 * L) so.stateModulus 1)
          (rrOracle so μ (rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j) (fun _ ↦ 0) j)
          (rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j j)
          (rrSgeLevelIter μ L so.stateModulus so.residualVarSq R (j + 1)) (ω j)
      else rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j i := by rfl

/-- Level-`j` iterate `x̂_j` of Algorithm 4. -/
noncomputable def rrSgeIterate (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) (j : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j j

/-- Definitional unfolding of `rrSgeIterate`. -/
theorem rrSgeIterate_def (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) (j : ℕ) :
    rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω j =
      rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j j := by rfl

/-- At level `0`, `rrSgeIterate` equals the initial point `x₀`. -/
@[simp] theorem rrSgeIterate_zero (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) :
    rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω 0 = x₀ := by rfl

/-- RR+SGE projected-gradient reduction subroutine `PGReduce^{RR+SGE}(y, R; SO_λ)` (Algorithm 4):
returns the terminal iterate `x̂_S` at `S = rrLevelCount μ L`. -/
noncomputable def rrSgeSubroutine {ι : Type*} (so : ι → StochasticOracle d Ξ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : ℕ → (ℕ → Ξ)) : EuclideanSpace ℝ (Fin d) :=
  rrSgeIterate X hXne hXclosed hXconv μ L (so lam) R y ω (rrLevelCount μ L)

/-- Definitional unfolding of `rrSgeSubroutine`. -/
theorem rrSgeSubroutine_def {ι : Type*} (so : ι → StochasticOracle d Ξ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : ℕ → (ℕ → Ξ)) :
    rrSgeSubroutine X hXne hXclosed hXconv μ L so lam y R ω =
      rrSgeIterate X hXne hXclosed hXconv μ L (so lam) R y ω (rrLevelCount μ L) := by rfl

/-- History stability: for `i ≤ j`, `rrSgeHistory ... j i` coincides with `rrSgeIterate ... i`. -/
theorem rrSgeHistory_eq_of_le (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → (ℕ → Ξ)) {i j : ℕ} (hij : i ≤ j) :
    rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j i =
      rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω i := by
  induction j with
  | zero => cases Nat.le_zero.mp hij; rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · rw [rrSgeHistory_succ (so := so), ite_eq_right_iff.mpr fun h ↦ by omega]
        exact ih (Nat.le_of_lt_succ hlt)

/-- Causal dependence of `rrSgeHistory`: level `j` depends only on `ω i` for `i < j`. -/
theorem rrSgeHistory_congr_lt (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : ℕ → (ℕ → Ξ)} :
    ∀ (j : ℕ), (∀ i < j, ω₁ i = ω₂ i) →
      rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω₁ j =
        rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω₂ j
  | 0, _ => rfl
  | j + 1, hω => by
      have ih := rrSgeHistory_congr_lt so R x₀ j fun i hi ↦ hω i (Nat.lt_succ_of_lt hi)
      funext i; rw [rrSgeHistory_succ, rrSgeHistory_succ, ih, hω j (Nat.lt_succ_self j)]

/-- Causal dependence of `rrSgeIterate`: level `j` depends only on `ω i` for `i < j`. -/
theorem rrSgeIterate_congr_lt (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : ℕ → (ℕ → Ξ)} {j : ℕ}
    (hω : ∀ i < j, ω₁ i = ω₂ i) :
    rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω₁ j =
      rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω₂ j :=
  congrFun (rrSgeHistory_congr_lt X hXne hXclosed hXconv μ L so R x₀ j hω) j

private lemma rrSgeHistory_mem (so : StochasticOracle d Ξ) (R : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (ω : ℕ → (ℕ → Ξ)) :
    ∀ j i, rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j i ∈ X
  | 0, _ => hx₀
  | j + 1, i => by
      rw [rrSgeHistory_succ]; by_cases hi : i = j + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        exact sgeSingleX_mem X hXne hXclosed hXconv _ _ _
          (rrSgeHistory_mem so R hx₀ ω j j) _ _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact rrSgeHistory_mem so R hx₀ ω j i

/-- Feasibility preservation of `rrSgeIterate`: `x₀ ∈ X → rrSgeIterate ... x₀ ω j ∈ X`. -/
theorem rrSgeIterate_mem (so : StochasticOracle d Ξ) (R : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (ω : ℕ → (ℕ → Ξ)) (j : ℕ) :
    rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω j ∈ X :=
  rrSgeHistory_mem X hXne hXclosed hXconv μ L so R hx₀ ω j j

/-- Feasibility preservation of `rrSgeSubroutine`. -/
theorem rrSgeSubroutine_mem {ι : Type*} (so : ι → StochasticOracle d Ξ) (lam : ι)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ X) (R : ℝ) (ω : ℕ → (ℕ → Ξ)) :
    rrSgeSubroutine X hXne hXclosed hXconv μ L so lam y R ω ∈ X :=
  rrSgeIterate_mem X hXne hXclosed hXconv μ L (so lam) R hy ω (rrLevelCount μ L)

private lemma rrSgeHistory_eq_of_eq_lt (so : StochasticOracle d Ξ) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : ℕ → (ℕ → Ξ)} :
    ∀ (n : ℕ),
      (∀ j ∈ Finset.Icc 1 n,
        ∀ t < rrSgeLevelIter μ L so.stateModulus so.residualVarSq R j,
          ω₁ (j - 1) t = ω₂ (j - 1) t) →
      rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω₁ n =
        rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω₂ n
  | 0, _ => rfl
  | n + 1, hω => by
      have ih := rrSgeHistory_eq_of_eq_lt so R x₀ n fun j hj t ht ↦
        hω j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩) t ht
      funext i
      rw [rrSgeHistory_succ, rrSgeHistory_succ, ih]
      by_cases hi : i = n + 1
      · simp only [hi, ↓reduceIte]
        exact sgeSingleX_eq_of_eq_lt X hXne hXclosed hXconv (rrRho μ (n + 1)) _ _ _
          fun t ht ↦ hω (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) t ht
      · simp only [hi, ↓reduceIte]

/-- Operational oracle-query bound: `rrSgeSubroutine` inspects only the first
`rrSgeLevelIter μ L (so lam).stateModulus (so lam).residualVarSq R j` i.i.d. oracle draws at
each level `j ∈ Finset.Icc 1 (rrLevelCount μ L)` (on seed stream `ω (j - 1)`). -/
theorem rrSgeSubroutine_eq_of_eq_lt {ι : Type*} (so : ι → StochasticOracle d Ξ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) {ω₁ ω₂ : ℕ → (ℕ → Ξ)}
    (hω : ∀ j ∈ Finset.Icc 1 (rrLevelCount μ L),
      ∀ t < rrSgeLevelIter μ L (so lam).stateModulus (so lam).residualVarSq R j,
        ω₁ (j - 1) t = ω₂ (j - 1) t) :
    rrSgeSubroutine X hXne hXclosed hXconv μ L so lam y R ω₁ =
      rrSgeSubroutine X hXne hXclosed hXconv μ L so lam y R ω₂ := by
  rw [rrSgeSubroutine_def, rrSgeSubroutine_def, rrSgeIterate_def, rrSgeIterate_def]
  exact congrFun (rrSgeHistory_eq_of_eq_lt X hXne hXclosed hXconv μ L (so lam) R y
    (rrLevelCount μ L) hω) (rrLevelCount μ L)

private lemma measurable_rrSgeHistory_uncurry [MeasurableSpace Ξ]
    {so : StochasticOracle d Ξ} (hq : Measurable (Function.uncurry so.query)) (R : ℝ) :
    ∀ j i, Measurable (Function.uncurry fun x₀ (ω : ℕ → (ℕ → Ξ)) ↦
      rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j i)
  | 0, _ => measurable_fst
  | j + 1, i => by
      have ih := measurable_rrSgeHistory_uncurry hq R j
      by_cases hi : i = j + 1
      · subst hi
        have hstep : (Function.uncurry fun x₀ (ω : ℕ → (ℕ → Ξ)) ↦
            rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω (j + 1) (j + 1)) =
            fun p : EuclideanSpace ℝ (Fin d) × (ℕ → (ℕ → Ξ)) ↦
              (sgeState X hXne hXclosed hXconv (rrRho μ (j + 1)) sgeAlpha
                (sgeEta (rrRho μ (j + 1))
                  (sgeEtaMin (rrRho μ (j + 1)) (if j = 0 then L else 3 * L) so.stateModulus 1))
                sgeTau
                (fun s x ↦ so.query x (p.2 j s) +
                  ∑ r ∈ Finset.Icc 1 j, rrRho μ r •
                    (x - rrSgeHistory X hXne hXclosed hXconv μ L so R p.1 p.2 j r))
                (rrSgeHistory X hXne hXclosed hXconv μ L so R p.1 p.2 j j)
                (rrSgeLevelIter μ L so.stateModulus so.residualVarSq R (j + 1))).2.1 := by
          ext ⟨x₀, ω⟩
          simp only [Function.uncurry, rrSgeHistory_succ, ↓reduceIte, sgeSingleX_def,
            rrOracle_query, sgeX_def]
        rw [hstep]
        refine measurable_fst.comp (measurable_snd.comp
          (measurable_sgeState_general X hXne hXclosed hXconv _ _ _ _ (ih j) _ fun s _ ↦ ?_))
        have h1 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × (ℕ → (ℕ → Ξ))) ×
            EuclideanSpace ℝ (Fin d) ↦ so.query q.2 (q.1.2 j s) :=
          hq.comp (measurable_snd.prodMk ((measurable_pi_apply s).comp
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))))
        exact h1.add (Finset.measurable_sum (Finset.Icc 1 j) fun r _ ↦
          (measurable_snd.sub ((ih r).comp measurable_fst)).const_smul (rrRho μ r))
      · have heq : (Function.uncurry fun x₀ (ω : ℕ → (ℕ → Ξ)) ↦
            rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω (j + 1) i) =
            Function.uncurry fun x₀ (ω : ℕ → (ℕ → Ξ)) ↦
              rrSgeHistory X hXne hXclosed hXconv μ L so R x₀ ω j i := by
          ext ⟨x₀, ω⟩
          simp only [Function.uncurry, rrSgeHistory_succ,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        rw [heq]; exact ih i

/-- Joint Borel measurability of `rrSgeIterate` in `(x₀, ω)`. -/
theorem measurable_rrSgeIterate_uncurry [MeasurableSpace Ξ]
    {so : StochasticOracle d Ξ} (hq : Measurable (Function.uncurry so.query)) (R : ℝ) (j : ℕ) :
    Measurable (Function.uncurry fun x₀ (ω : ℕ → (ℕ → Ξ)) ↦
      rrSgeIterate X hXne hXclosed hXconv μ L so R x₀ ω j) :=
  measurable_rrSgeHistory_uncurry X hXne hXclosed hXconv μ L hq R j j

/-- Joint Borel measurability of `rrSgeSubroutine` in `(y, ω)`. -/
theorem measurable_rrSgeSubroutine_uncurry [MeasurableSpace Ξ] {ι : Type*}
    {so : ι → StochasticOracle d Ξ}
    (hq : ∀ lam, Measurable (Function.uncurry (so lam).query)) (lam : ι) (R : ℝ) :
    Measurable (Function.uncurry fun y (ω : ℕ → (ℕ → Ξ)) ↦
      rrSgeSubroutine X hXne hXclosed hXconv μ L so lam y R ω) :=
  measurable_rrSgeIterate_uncurry X hXne hXclosed hXconv μ L (hq lam) R (rrLevelCount μ L)

end Algorithm4Trajectory

section CoordinateFubini

/-- Coordinate-independence Fubini law on `P₀.prod (Measure.infinitePi fun _ : ℕ ↦ P_single)`:
for any level `j`, `((p.1, (Set.Iio j).domRestrict p.2), p.2 j)` is distributed as
`(P₀.prod (Measure.infinitePi fun _ : ↥(Set.Iio j) ↦ P_single)).prod P_single`. -/
theorem prod_infinitePi_map_Iio_eval {Ω₀ : Type*} {Ξ : Type u} [MeasurableSpace Ω₀]
    [MeasurableSpace Ξ] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (j : ℕ) :
    let P_single := Measure.infinitePi fun _ : ℕ ↦ ν
    let P_rr := Measure.infinitePi fun _ : ℕ ↦ P_single
    (P₀.prod P_rr).map (fun p : Ω₀ × (ℕ → (ℕ → Ξ)) ↦
        ((p.1, (Set.Iio j).domRestrict p.2), p.2 j)) =
      (P₀.prod (Measure.infinitePi fun _ : ↥(Set.Iio j) ↦ P_single)).prod P_single := by
  intro P_single P_rr
  have hdisj : Disjoint (Set.Iio j) ({j} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr (lt_irrefl j)
  have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ P_single) hdisj).comp measurable_id
    (measurable_pi_apply (⟨j, rfl⟩ : ({j} : Set ℕ)))
  have hmp_inner : MeasurePreserving (fun ω : ℕ → (ℕ → Ξ) ↦ ((Set.Iio j).domRestrict ω, ω j))
      P_rr ((Measure.infinitePi fun _ : ↥(Set.Iio j) ↦ P_single).prod P_single) :=
    ⟨(Set.measurable_restrict (Set.Iio j)).prodMk (measurable_pi_apply j), by
      have hmap := hind.map_prod_eq_prod_map_map
        (Set.measurable_restrict (Set.Iio j)).aemeasurable (measurable_pi_apply j).aemeasurable
      simpa only [Measure.infinitePi_map_restrict', Measure.infinitePi_map_eval] using hmap⟩
  exact ((measurePreserving_prodAssoc P₀
    (Measure.infinitePi fun _ : ↥(Set.Iio j) ↦ P_single) P_single).symm.comp
    ((MeasurePreserving.id P₀).prod hmp_inner)).map_eq

private lemma measurePreserving_update_infinitePi {Ωs : Type u} [MeasurableSpace Ωs]
    (νs : Measure Ωs) [IsProbabilityMeasure νs] (j : ℕ) :
    MeasurePreserving (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 j p.2)
      ((Measure.infinitePi fun _ : ℕ ↦ νs).prod νs) (Measure.infinitePi fun _ : ℕ ↦ νs) := by
  have hmeas : Measurable (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 j p.2) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    by_cases hr : r = j
    · subst hr; simpa using measurable_snd
    · convert (measurable_pi_apply r).comp measurable_fst using 1
      ext ⟨ω, a⟩; exact Function.update_of_ne hr a ω
  refine ⟨hmeas, Measure.eq_infinitePi (μ := fun _ : ℕ ↦ νs) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  by_cases hj : j ∈ s
  · have hpre : (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 j p.2) ⁻¹' Set.pi s t =
        (Set.pi (s.erase j) t) ×ˢ t j := by
      ext ⟨ω, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      refine ⟨fun h ↦ ⟨fun r ⟨hrj, hrs⟩ ↦ by simpa [Function.update_of_ne hrj] using h r hrs,
        by simpa using h j hj⟩, fun ⟨h1, h2⟩ r hr ↦ ?_⟩
      by_cases hrj : r = j
      · subst hrj; simpa using h2
      · simpa [Function.update_of_ne hrj] using h1 r ⟨hrj, hr⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ νs) (fun i _ ↦ ht i),
      ← Finset.prod_erase_mul s (fun i ↦ νs (t i)) hj]
  · have hpre : (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 j p.2) ⁻¹' Set.pi s t =
        (Set.pi s t) ×ˢ Set.univ := by
      ext ⟨ω, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine forall₂_congr fun r hr ↦ ?_
      rw [Function.update_of_ne (show r ≠ j from fun hrj ↦ hj (hrj ▸ hr))]
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ νs) (fun i _ ↦ ht i),
      measure_univ, mul_one]

private lemma measurePreserving_prod_update_infinitePi {Ω₀ : Type*} {Ωs : Type u}
    [MeasurableSpace Ω₀] [MeasurableSpace Ωs] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (νs : Measure Ωs) [IsProbabilityMeasure νs] (j : ℕ) :
    let P := P₀.prod (Measure.infinitePi fun _ : ℕ ↦ νs)
    MeasurePreserving (fun q : (Ω₀ × (ℕ → Ωs)) × Ωs ↦ (q.1.1, Function.update q.1.2 j q.2))
      (P.prod νs) P :=
  ((MeasurePreserving.id P₀).prod (measurePreserving_update_infinitePi νs j)).comp
    (measurePreserving_prodAssoc P₀ (Measure.infinitePi fun _ : ℕ ↦ νs) νs)

private lemma integrable_and_integral_le_of_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {Φ : Ω₁ × Ω₂ → Ω₁} (hmp : MeasurePreserving Φ (P₁.prod P₂) P₁)
    {g D : Ω₁ → ℝ} (hg_meas : Measurable g) (hD_int : Integrable D P₁)
    (hg_nn : ∀ p ξ, 0 ≤ g (Φ (p, ξ))) (hslice : ∀ p, Integrable (fun ξ ↦ g (Φ (p, ξ))) P₂)
    (hbound : ∀ p, ∫ ξ, g (Φ (p, ξ)) ∂P₂ ≤ D p) :
    Integrable g P₁ ∧ ∫ p, g p ∂P₁ ≤ ∫ p, D p ∂P₁ := by
  have hgΦ_meas : Measurable (g ∘ Φ) := hg_meas.comp hmp.measurable
  have hgΦ_int : Integrable (g ∘ Φ) (P₁.prod P₂) :=
    (integrable_prod_iff hgΦ_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hslice,
        hD_int.mono' hgΦ_meas.aestronglyMeasurable.norm.integral_prod_right'
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
              show (fun ξ ↦ ‖(g ∘ Φ) (p, ξ)‖) = fun ξ ↦ g (Φ (p, ξ)) from
                funext fun ξ ↦ Real.norm_of_nonneg (hg_nn p ξ)]
            exact hbound p)⟩
  have hg_int : Integrable g P₁ := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure (by rw [hmp.map_eq]; exact hg_meas.aestronglyMeasurable)
      hmp.measurable.aemeasurable).mpr hgΦ_int
  refine ⟨hg_int, ?_⟩
  have hmap_int : ∫ p, g p ∂P₁ = ∫ q, (g ∘ Φ) q ∂(P₁.prod P₂) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_meas.aestronglyMeasurable)
  rw [hmap_int, MeasureTheory.integral_prod (g ∘ Φ) hgΦ_int]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun p ↦ integral_nonneg fun ξ ↦ hg_nn p ξ)
    hD_int (Filter.Eventually.of_forall hbound)

end CoordinateFubini

/-! ### 4. Theorem 2 (`thm:rr-sge-subroutine`) and Definition 2 instantiation -/

section Theorem2AndSubroutine

variable {d : ℕ} {Ξ : Type u}

private lemma rrObj_congr {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {xHat xHat' : ℕ → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 j, xHat i = xHat' i) :
    rrObj f μ xHat j = rrObj f μ xHat' j := funext fun x ↦ by
  rw [rrObj_eq_add_sum, rrObj_eq_add_sum]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

private lemma rrOptVal_congr {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {xHat xHat' : ℕ → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 j, xHat i = xHat' i) :
    rrOptVal X f μ xHat j = rrOptVal X f μ xHat' j := by
  rw [rrOptVal_def, rrOptVal_def, rrObj_congr h]

private lemma sgeSingleX_rrOracle_congr (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (μ η₀ μ_or : ℝ) (so : StochasticOracle d Ξ)
    {xHat xHat' xStar₁ xStar₂ : ℕ → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 j, xHat i = xHat' i)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : ℕ → Ξ) :
    sgeSingleX X hXne hXclosed hXconv μ η₀ (rrOracle so μ_or xHat xStar₁ j) x₀ k ω =
      sgeSingleX X hXne hXclosed hXconv μ η₀ (rrOracle so μ_or xHat' xStar₂ j) x₀ k ω := by
  rw [sgeSingleX_def, sgeSingleX_def]
  exact sgeX_congr_lt X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau x₀ fun s _ ↦
    funext fun x ↦ by
      simp only [rrOracle_query]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

private lemma sgeSingleX_rrOracle_zero (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (μ η₀ μ_or : ℝ) (so : StochasticOracle d Ξ)
    (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : ℕ → Ξ) :
    sgeSingleX X hXne hXclosed hXconv μ η₀ (rrOracle so μ_or xHat xStar 0) x₀ k ω =
      sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ k ω := by
  rw [sgeSingleX_def, sgeSingleX_def]
  exact sgeX_congr_lt X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau x₀ fun s _ ↦
    funext fun x ↦ by simp [rrOracle_query]

variable [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {so : StochasticOracle d Ξ}

private lemma memLp_of_gap_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hf : IsSmoothStronglyConvex μ L f)
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (hx_mem : ∀ ω, xHat (j + 1) ω ∈ X) (hx_meas : Measurable (xHat (j + 1)))
    (hopt_meas : Measurable fun ω ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) j)
    (hopt_lp : MemLp (fun ω ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) j) 2 P)
    (hgap_int : Integrable (fun ω ↦ rrObj f μ (fun i ↦ xHat i ω) j (xHat (j + 1) ω) -
      rrOptVal X f μ (fun i ↦ xHat i ω) j) P) :
    MemLp (xHat (j + 1)) 2 P := by
  let opt := fun ω ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) j
  have hρ : 0 < rrRho μ (j + 1) := rrRho_pos hf.mu_pos (j + 1)
  have hsub_meas : Measurable fun ω ↦ xHat (j + 1) ω - opt ω := hx_meas.sub hopt_meas
  have hsq_int : Integrable (fun ω ↦ ‖xHat (j + 1) ω - opt ω‖ ^ 2) P :=
    (hgap_int.const_mul (2 / rrRho μ (j + 1))).mono'
      (hsub_meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hq := half_rrRho_norm_sub_prev_sq_le hXne hXclosed hXconv hf
          (fun i ↦ xHat i ω) (j := j + 1) (Nat.succ_pos j) (hx_mem ω)
        rw [Nat.add_sub_cancel] at hq
        have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 / rrRho μ (j + 1) by positivity)
        rwa [← mul_assoc, show (2 / rrRho μ (j + 1)) * (rrRho μ (j + 1) / 2) = 1 by
          field_simp [hρ.ne'], one_mul] at hmul)
  have hsub_lp : MemLp (fun ω ↦ xHat (j + 1) ω - opt ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm hsub_meas.aestronglyMeasurable).mpr hsq_int
  rw [show xHat (j + 1) = fun ω ↦ (xHat (j + 1) ω - opt ω) + opt ω from
    funext fun ω ↦ by rw [sub_add_cancel]]
  exact hsub_lp.add hopt_lp

private lemma rrSge_level_accuracy_aux {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {R : ℝ} (hR : 0 < R)
    (hadm : rrSgeBiasAdm μ L R so.bias) {Y : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_mem : ∀ ω₀, Y ω₀ ∈ X) (hY_lp : MemLp Y 2 P₀)
    (hY_sq : ∫ ω₀, ‖Y ω₀ - xStar‖ ^ 2 ∂P₀ ≤ R ^ 2) :
    let P_rr := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ ν
    let xHat : ℕ → Ω₀ × (ℕ → (ℕ → Ξ)) → EuclideanSpace ℝ (Fin d) :=
      fun j p ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 j
    ∀ m ≤ rrLevelCount μ L, ∀ j ∈ Finset.Icc 1 m,
      MemLp (xHat j) 2 (P₀.prod P_rr) ∧
        Integrable (fun p ↦ rrObj f μ (fun i ↦ xHat i p) (j - 1) (xHat j p) -
          rrOptVal X f μ (fun i ↦ xHat i p) (j - 1)) (P₀.prod P_rr) ∧
        ∫ p, (rrObj f μ (fun i ↦ xHat i p) (j - 1) (xHat j p) -
          rrOptVal X f μ (fun i ↦ xHat i p) (j - 1)) ∂(P₀.prod P_rr) ≤ rrTargetGap μ L R j := by
  intro P_rr xHat
  let P_single := Measure.infinitePi fun _ : ℕ ↦ ν; let P := P₀.prod P_rr
  have hx_meas : ∀ j, Measurable (xHat j) := fun j ↦
    (measurable_rrSgeIterate_uncurry X hXne hXclosed hXconv μ L hso.measurable_uncurry_query R j
      ).comp ((hY_meas.comp measurable_fst).prodMk measurable_snd)
  have hx_mem : ∀ j p, xHat j p ∈ X := fun j p ↦
    rrSgeIterate_mem X hXne hXclosed hXconv μ L so R (hY_mem p.1) p.2 j
  have hgap_meas : ∀ j, Measurable (fun p ↦ rrObj f μ (fun i ↦ xHat i p) j (xHat (j + 1) p) -
      rrOptVal X f μ (fun i ↦ xHat i p) j) := fun j ↦ by
    have hobj_m : Measurable (fun p ↦ rrObj f μ (fun i ↦ xHat i p) j (xHat (j + 1) p)) := by
      simp_rw [rrObj_eq_add_sum]
      exact (hf.differentiable.continuous.measurable.comp (hx_meas (j + 1))).add
        (Finset.measurable_sum (Finset.Icc 1 j) fun i _ ↦
          (((hx_meas (j + 1)).sub (hx_meas i)).norm.pow_const 2).const_mul (rrRho μ i / 2))
    exact hobj_m.sub (measurable_rrOptVal X hXne hXclosed hXconv hf fun i _ ↦ hx_meas i)
  have hso_opt : IsMixedFidelityOracle ν X f (optVal X f) so := by
    rwa [optVal_eq_of_isMinOn hxStar hmin]
  intro m
  induction m with
  | zero => intro _ j hj; simp at hj
  | succ m ih =>
      intro hmS
      have hprev := ih (Nat.le_of_succ_le hmS)
      have hm_lt : m < rrLevelCount μ L := Nat.lt_of_succ_le hmS
      suffices hnext : MemLp (xHat (m + 1)) 2 P ∧
          Integrable (fun p ↦ rrObj f μ (fun i ↦ xHat i p) m (xHat (m + 1) p) -
            rrOptVal X f μ (fun i ↦ xHat i p) m) P ∧
          ∫ p, (rrObj f μ (fun i ↦ xHat i p) m (xHat (m + 1) p) -
            rrOptVal X f μ (fun i ↦ xHat i p) m) ∂P ≤ rrTargetGap μ L R (m + 1) by
        intro j hj
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hlt
        · simpa only [Nat.add_sub_cancel] using hnext
        · exact hprev j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_of_lt_succ hlt⟩)
      let Φ : (Ω₀ × (ℕ → (ℕ → Ξ))) × (ℕ → Ξ) → Ω₀ × (ℕ → (ℕ → Ξ)) :=
        fun q ↦ (q.1.1, Function.update q.1.2 m q.2)
      have hmp : MeasurePreserving Φ (P.prod P_single) P :=
        measurePreserving_prod_update_infinitePi P₀ P_single m
      have hx_Φ_le : ∀ i ≤ m, ∀ p ξ, xHat i (Φ (p, ξ)) = xHat i p := fun i hi p ξ ↦
        rrSgeIterate_congr_lt X hXne hXclosed hXconv μ L so R (Y p.1) fun r hr ↦
          Function.update_of_ne (by omega) ξ p.2
      have hobj_Φ : ∀ p ξ, rrObj f μ (fun i ↦ xHat i (Φ (p, ξ))) m =
          rrObj f μ (fun i ↦ xHat i p) m := fun p ξ ↦
        rrObj_congr fun i hi ↦ hx_Φ_le i (Finset.mem_Icc.mp hi).2 p ξ
      have hoptV_Φ : ∀ p ξ, rrOptVal X f μ (fun i ↦ xHat i (Φ (p, ξ))) m =
          rrOptVal X f μ (fun i ↦ xHat i p) m := fun p ξ ↦
        rrOptVal_congr fun i hi ↦ hx_Φ_le i (Finset.mem_Icc.mp hi).2 p ξ
      let L_m := if m = 0 then L else 3 * L
      let η_m := sgeEtaMin (rrRho μ (m + 1)) L_m so.stateModulus 1
      let k_m := rrSgeLevelIter μ L so.stateModulus so.residualVarSq R (m + 1)
      have hx_Φ_next : ∀ p ξ, xHat (m + 1) (Φ (p, ξ)) =
          sgeSingleX X hXne hXclosed hXconv (rrRho μ (m + 1)) η_m
            (rrOracle so μ (fun i ↦ xHat i p)
              (rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i p)) m)
            (xHat m p) k_m ξ := fun p ξ ↦ by
        dsimp only [xHat, Φ, rrSgeIterate]
        rw [rrSgeHistory_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Function.update_self,
          rrSgeHistory_congr_lt X hXne hXclosed hXconv μ L so R (Y p.1) m fun r hr ↦
            Function.update_of_ne (by omega) ξ p.2]
        exact sgeSingleX_rrOracle_congr X hXne hXclosed hXconv (rrRho μ (m + 1)) η_m μ so
          (fun i hi ↦ rrSgeHistory_eq_of_le X hXne hXclosed hXconv μ L so R (Y p.1) p.2
            (Finset.mem_Icc.mp hi).2) _ _ _
      let gapM : Ω₀ × (ℕ → (ℕ → Ξ)) → ℝ := fun p ↦
        rrObj f μ (fun i ↦ xHat i p) m (xHat (m + 1) p) - rrOptVal X f μ (fun i ↦ xHat i p) m
      have hgap_Φ_nn : ∀ p ξ, 0 ≤ gapM (Φ (p, ξ)) := fun p ξ ↦ by
        dsimp only [gapM]; rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf]
        exact sub_nonneg.mpr (rrOptPoint_isMinOn X hXne hXclosed hXconv hf _ m (hx_mem (m + 1) _))
      cases m with
      | zero =>
          have hY_sq_P : Integrable (fun p : Ω₀ × (ℕ → (ℕ → Ξ)) ↦ ‖Y p.1 - xStar‖ ^ 2) P ∧
              ∫ p : Ω₀ × (ℕ → (ℕ → Ξ)), ‖Y p.1 - xStar‖ ^ 2 ∂P =
                ∫ ω₀, ‖Y ω₀ - xStar‖ ^ 2 ∂P₀ := by
            have h0 : Integrable (fun ω₀ ↦ ‖Y ω₀ - xStar‖ ^ 2) P₀ :=
              (hY_lp.sub (memLp_const xStar)).integrable_norm_pow (by decide)
            have hfst : MeasurePreserving Prod.fst P P₀ := measurePreserving_fst
            have h1 : Integrable (fun p : Ω₀ × (ℕ → (ℕ → Ξ)) ↦ ‖Y p.1 - xStar‖ ^ 2) P :=
              (integrable_map_measure (g := fun ω₀ ↦ ‖Y ω₀ - xStar‖ ^ 2)
                (by rw [hfst.map_eq]; exact h0.aestronglyMeasurable)
                hfst.measurable.aemeasurable).mp (by rwa [hfst.map_eq])
            refine ⟨h1, ?_⟩
            rw [MeasureTheory.integral_prod _ h1]
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          set k₁ : ℝ := (rrSgeIter1 μ L so.stateModulus so.residualVarSq R : ℝ)
          let c0 : ℝ := 73 * L / (k₁ * (k₁ + 2)) + 162 * so.stateModulus / (k₁ * (k₁ + 2)) +
            486 * so.stateModulus ^ 2 / (μ * k₁ * (k₁ + 2))
          let c1 : ℝ := (192 * so.residualVarSq) / (μ * (k₁ + 2)) + 216 * so.bias ^ 2 / μ
          let D : Ω₀ × (ℕ → (ℕ → Ξ)) → ℝ := fun p ↦ c0 * ‖Y p.1 - xStar‖ ^ 2 + c1
          have hD_int : Integrable D P :=
            integrable_add_fun (hY_sq_P.1.const_mul c0) (integrable_const c1)
          have hgap_Φ_eq : ∀ p ξ, gapM (Φ (p, ξ)) =
              f (sgeSingleX X hXne hXclosed hXconv μ (sgeEtaMin μ L so.stateModulus 1) so
                (Y p.1) (rrSgeIter1 μ L so.stateModulus so.residualVarSq R) ξ) - f xStar := by
            intro p ξ; dsimp only [gapM]
            rw [hobj_Φ, hoptV_Φ, hx_Φ_next, rrObj_zero, rrOptVal_zero,
              optVal_eq_of_isMinOn hxStar hmin]
            dsimp only [L_m, η_m, k_m]
            simp only [Nat.zero_add, rrRho_one, ↓reduceIte, rrSgeLevelIter_one, xHat,
              rrSgeIterate_zero]
            rw [sgeSingleX_rrOracle_zero]
          obtain ⟨hgi, hgle⟩ := integrable_and_integral_le_of_mp (g := gapM) hmp (hgap_meas 0)
            hD_int hgap_Φ_nn
            (fun p ↦ by
              simp_rw [hgap_Φ_eq p]
              exact integrable_sgeSingleX_objGap hXne hXclosed hXconv hf hxStar hmin hso
                (hY_mem p.1) _)
            (fun p ↦ by
              simp_rw [hgap_Φ_eq p]
              have hr := sgeSingle_rate_of_grad_eq_zero hXne hXclosed hXconv hf hxStar hmin hgrad
                hso le_rfl (sgeEtaMin_le_sgeEtaSum hf.mu_pos hf.L_pos.le
                  hso.stateModulus_nonneg 1) (hY_mem p.1)
                (one_le_rrSgeIter1 μ L so.stateModulus so.residualVarSq R)
              dsimp only at hr; dsimp only [P_single, D, c0, c1, k₁]; linarith)
          have hD_le : ∫ p, D p ∂P ≤ rrTargetGap μ L R 1 := by
            dsimp only [D]
            rw [integral_add (hY_sq_P.1.const_mul c0) (integrable_const c1), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul, hY_sq_P.2]
            have hk1_ge : 1 ≤ k₁ := Nat.one_le_cast.mpr (one_le_rrSgeIter1 μ L _ _ R)
            have hc0_nn : 0 ≤ c0 := by
              have := hf.mu_pos; have := hf.L_pos; have := hso.stateModulus_nonneg
              dsimp only [c0]; positivity
            have hrate := rrSge_level1_rate_le hf.mu_pos hf.mu_le_L hso.stateModulus_nonneg
              hso.residualVarSq_nonneg hso.bias_nonneg hR hadm
            dsimp only [c0, c1, k₁] at hrate ⊢
            linarith [mul_le_mul_of_nonneg_left hY_sq hc0_nn]
          refine ⟨memLp_of_gap_integrable hXne hXclosed hXconv hf (hx_mem 1) (hx_meas 1)
            (measurable_rrOptPoint X hXne hXclosed hXconv hf fun i hi ↦ by simp at hi)
            (memLp_rrOptPoint X hXne hXclosed hXconv hf fun i hi ↦ by simp at hi) hgi,
            hgi, hgle.trans hD_le⟩
      | succ m' =>
          set m := m' + 1; have hm1 : 1 ≤ m := Nat.succ_pos m'
          have hρ_pos : 0 < rrRho μ (m + 1) := rrRho_pos hf.mu_pos (m + 1)
          set k_s : ℝ := (rrSgeIterStep μ L so.stateModulus so.residualVarSq R : ℝ)
          let c_d : ℝ := 72 * (3 * L) / (k_s * (k_s + 2)) +
            162 * so.stateModulus / (k_s * (k_s + 2)) +
            486 * so.stateModulus ^ 2 / (rrRho μ (m + 1) * k_s * (k_s + 2))
          let c_g : ℝ := 2 / (9 * k_s * (k_s + 2))
          let c_v : ℝ := 192 / (rrRho μ (m + 1) * (k_s + 2))
          let c_b : ℝ := 216 * so.bias ^ 2 / rrRho μ (m + 1)
          let opt := fun p j ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i p) j
          let D : Ω₀ × (ℕ → (ℕ → Ξ)) → ℝ := fun p ↦
            c_d * ‖xHat m p - opt p m‖ ^ 2 +
              c_g * (rrObj f μ (fun i ↦ xHat i p) m (xHat m p) -
                rrOptVal X f μ (fun i ↦ xHat i p) m) +
              c_v * rrEffVarSq so μ (fun i ↦ xHat i p) (opt p) m + c_b
          have hopt_lp : ∀ r ≤ m, MemLp (fun p ↦ opt p r) 2 P := fun r hr ↦
            memLp_rrOptPoint X hXne hXclosed hXconv hf fun i hi ↦
              (hprev i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
                (Finset.mem_Icc.mp hi).2.trans hr⟩)).1
          have hdist_int : Integrable (fun p ↦ ‖xHat m p - opt p m‖ ^ 2) P :=
            ((hprev m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)).1.sub (hopt_lp m le_rfl)
              ).integrable_norm_pow (by decide)
          have hgapM_curr_meas : Measurable (fun p ↦
              rrObj f μ (fun i ↦ xHat i p) m (xHat m p) -
                rrOptVal X f μ (fun i ↦ xHat i p) m) := by
            have hobj_m : Measurable (fun p ↦ rrObj f μ (fun i ↦ xHat i p) m (xHat m p)) := by
              simp_rw [rrObj_eq_add_sum]
              exact (hf.differentiable.continuous.measurable.comp (hx_meas m)).add
                (Finset.measurable_sum (Finset.Icc 1 m) fun i _ ↦
                  (((hx_meas m).sub (hx_meas i)).norm.pow_const 2).const_mul (rrRho μ i / 2))
            exact hobj_m.sub (measurable_rrOptVal X hXne hXclosed hXconv hf fun i _ ↦ hx_meas i)
          have hgapM_prev_int := (hprev m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)).2.1
          have hgapM_curr_int : Integrable (fun p ↦
              rrObj f μ (fun i ↦ xHat i p) m (xHat m p) -
                rrOptVal X f μ (fun i ↦ xHat i p) m) P :=
            hgapM_prev_int.mono' hgapM_curr_meas.aestronglyMeasurable
              (Filter.Eventually.of_forall fun p ↦ by
                rw [Real.norm_of_nonneg (by
                  rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf]
                  exact sub_nonneg.mpr (rrOptPoint_isMinOn X hXne hXclosed hXconv hf _ m
                    (hx_mem m p)))]
                simpa only [m, Nat.add_sub_cancel] using
                  rrObj_gap_succ_le X hXne hXclosed hXconv hf (fun i ↦ xHat i p) m')
          have hvar_int : Integrable (fun p ↦
              rrEffVarSq so μ (fun i ↦ xHat i p) (opt p) m) P := by
            simp_rw [rrEffVarSq_def]
            refine integrable_add_fun (integrable_const so.residualVarSq)
              ((integrable_finsetSum (Finset.Icc 1 m) fun i hi ↦ ?_).const_mul so.stateModulus)
            have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
            exact (((hopt_lp (i - 1) (by omega)).sub
              (hprev i hi).1).integrable_norm_pow (by decide)).const_mul (rrRho μ i / 2)
          have h12_int := integrable_add_fun (hdist_int.const_mul c_d)
            (hgapM_curr_int.const_mul c_g)
          have h123_int := integrable_add_fun h12_int (hvar_int.const_mul c_v)
          have hD_int : Integrable D P := integrable_add_fun h123_int (integrable_const c_b)
          have hL_m : L_m = 3 * L := ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m')
          have hk_m : k_m = rrSgeIterStep μ L so.stateModulus so.residualVarSq R :=
            rrSgeLevelIter_of_two_le μ L _ _ R (by omega)
          have hslice_and_bound : ∀ p,
              Integrable (fun ξ ↦ gapM (Φ (p, ξ))) P_single ∧
                ∫ ξ, gapM (Φ (p, ξ)) ∂P_single ≤ D p := fun p ↦ by
            have hϕ := rrObj_isSmoothStronglyConvex_of_lt_levelCount hf (fun i ↦ xHat i p) hm_lt
            have hso_p : IsMixedFidelityOracle ν X (rrObj f μ (fun i ↦ xHat i p) m)
                (rrObj f μ (fun i ↦ xHat i p) m (opt p m))
                (rrOracle so μ (fun i ↦ xHat i p) (opt p) m) := by
              rw [← rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i p) m]
              exact rrOracle_isMixedFidelityOracle (fun i ↦ xHat i p) m ν hXne hXclosed hXconv hf
                hso_opt
            have hpt : (fun ξ ↦ gapM (Φ (p, ξ))) = fun ξ ↦
                rrObj f μ (fun i ↦ xHat i p) m
                  (sgeSingleX X hXne hXclosed hXconv (rrRho μ (m + 1)) η_m
                    (rrOracle so μ (fun i ↦ xHat i p) (opt p) m) (xHat m p) k_m ξ) -
                rrObj f μ (fun i ↦ xHat i p) m (opt p m) := funext fun ξ ↦ by
              dsimp only [gapM]
              rw [hobj_Φ, hoptV_Φ, hx_Φ_next,
                rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf]
            rw [hpt]
            refine ⟨integrable_sgeSingleX_objGap hXne hXclosed hXconv hϕ
              (rrOptPoint_mem X hXne hXclosed hXconv hf _ m)
              (rrOptPoint_isMinOn X hXne hXclosed hXconv hf _ m) hso_p (hx_mem m p) k_m, ?_⟩
            have hη_lo : sgeEtaMin (rrRho μ (m + 1)) (3 * L)
                (rrOracle so μ (fun i ↦ xHat i p) (opt p) m).stateModulus 1 ≤ η_m := by
              rw [rrOracle_stateModulus]; dsimp only [η_m]; rw [hL_m]
            have hη_hi : η_m ≤ sgeEtaSum (rrRho μ (m + 1)) (3 * L)
                (rrOracle so μ (fun i ↦ xHat i p) (opt p) m).stateModulus 1 := by
              rw [rrOracle_stateModulus]; dsimp only [η_m]; rw [hL_m]
              exact sgeEtaMin_le_sgeEtaSum hρ_pos (by have := hf.L_pos; positivity)
                hso.stateModulus_nonneg 1
            have hr := sgeSingle_rate hXne hXclosed hXconv hϕ
              (rrOptPoint_mem X hXne hXclosed hXconv hf _ m)
              (rrOptPoint_isMinOn X hXne hXclosed hXconv hf _ m) hso_p hη_lo hη_hi (hx_mem m p)
              (show 1 ≤ k_m from one_le_rrSgeLevelIter μ L so.stateModulus so.residualVarSq R
                (m + 1))
            have hk_cast : (k_m : ℝ) = k_s := congrArg Nat.cast hk_m
            rw [rrOracle_stateModulus, rrOracle_residualVarSq, rrOracle_bias, hk_cast] at hr
            dsimp only at hr
            dsimp only [P_single, D, c_d, c_g, c_v, c_b]
            rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf]
            linarith [show 192 * rrEffVarSq so μ (fun i ↦ xHat i p) (opt p) m /
                (rrRho μ (m + 1) * (k_s + 2)) =
              192 / (rrRho μ (m + 1) * (k_s + 2)) *
                rrEffVarSq so μ (fun i ↦ xHat i p) (opt p) m by ring]
          obtain ⟨hgi, hgle⟩ := integrable_and_integral_le_of_mp (g := gapM) hmp (hgap_meas m)
            hD_int hgap_Φ_nn (fun p ↦ (hslice_and_bound p).1) (fun p ↦ (hslice_and_bound p).2)
          have hdist_le : ∫ p, ‖xHat m p - opt p m‖ ^ 2 ∂P ≤ rrTargetGap μ L R m / rrRho μ m :=
            integral_norm_sub_curr_sq_le hXne hXclosed hXconv hf hm1 (hx_mem m)
              (fun i _ ↦ hx_meas i) hgapM_prev_int
              (hprev m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)).2.2
          have hgapM_curr_le : ∫ p, (rrObj f μ (fun i ↦ xHat i p) m (xHat m p) -
              rrOptVal X f μ (fun i ↦ xHat i p) m) ∂P ≤ rrTargetGap μ L R m :=
            (integral_mono hgapM_curr_int hgapM_prev_int fun p ↦ by
              simpa only [m, Nat.add_sub_cancel] using
                rrObj_gap_succ_le X hXne hXclosed hXconv hf (fun i ↦ xHat i p) m').trans
              (hprev m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)).2.2
          have hvar_le : ∫ p, rrEffVarSq so μ (fun i ↦ xHat i p) (opt p) m ∂P ≤
              so.residualVarSq + so.stateModulus *
                (2 * rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2) :=
            (rrEffVarSq_expectation_le hXne hXclosed hXconv hf hso.stateModulus_nonneg
              (fun i _ ↦ hx_mem i) (fun i _ ↦ hx_meas i) (fun i hi ↦ (hprev i hi).2.1)
              (fun i hi ↦ (hprev i hi).2.2)).trans (add_le_add_right
              (mul_le_mul_of_nonneg_left (sum_rrTargetGap_le hf.mu_pos m)
                hso.stateModulus_nonneg) _)
          have hD_le : ∫ p, D p ∂P ≤ rrTargetGap μ L R (m + 1) := by
            dsimp only [D]
            rw [integral_add h123_int (integrable_const c_b),
              integral_add h12_int (hvar_int.const_mul c_v),
              integral_add (hdist_int.const_mul c_d) (hgapM_curr_int.const_mul c_g),
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
              probReal_univ, smul_eq_mul, one_mul]
            have hks_pos : 0 < k_s := by
              have : (2 : ℝ) ≤ k_s := by
                dsimp only [k_s]; exact_mod_cast two_le_rrSgeIterStep μ L _ _ R
              linarith
            have hcd_nn : 0 ≤ c_d := by
              have := hf.L_pos; have := hso.stateModulus_nonneg; dsimp only [c_d]; positivity
            have hcg_nn : 0 ≤ c_g := by dsimp only [c_g]; positivity
            have hcv_nn : 0 ≤ c_v := by dsimp only [c_v]; positivity
            have hrate := rrSge_levelStep_rate_le hf.mu_pos hf.mu_le_L hso.stateModulus_nonneg
              hso.residualVarSq_nonneg hso.bias_nonneg hR hadm hm1
            dsimp only [c_d, c_g, c_v, c_b, k_s] at hrate ⊢
            linarith [mul_le_mul_of_nonneg_left hdist_le hcd_nn,
              mul_le_mul_of_nonneg_left hgapM_curr_le hcg_nn,
              mul_le_mul_of_nonneg_left hvar_le hcv_nn,
              show 192 / (rrRho μ (m + 1) * (k_s + 2)) *
                  (so.residualVarSq + so.stateModulus *
                    (2 * rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2)) =
                (192 * (so.residualVarSq + so.stateModulus *
                  (2 * rrTargetConst * μ * R ^ 2 / (rrLevelCount μ L : ℝ) ^ 2))) /
                  (rrRho μ (m + 1) * (k_s + 2)) by ring]
          refine ⟨memLp_of_gap_integrable hXne hXclosed hXconv hf (hx_mem (m + 1))
            (hx_meas (m + 1))
            (measurable_rrOptPoint X hXne hXclosed hXconv hf fun i _ ↦ hx_meas i)
            (hopt_lp m le_rfl) hgi, hgi, hgle.trans hD_le⟩

/-- Inductive per-level accuracy of Algorithm 4 (proof of Theorem 2): for every
`j ∈ Finset.Icc 1 (rrLevelCount μ L)`, the iterate `x̂_j` is `L²`-integrable and achieves
expected suboptimality gap `E[ϕ_{j-1}(x̂_j) - ϕ_{j-1}^*] ≤ rrTargetGap μ L R j`. -/
theorem rrSge_level_accuracy {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {R : ℝ} (hR : 0 < R)
    (hadm : rrSgeBiasAdm μ L R so.bias) {Y : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_mem : ∀ ω₀, Y ω₀ ∈ X) (hY_lp : MemLp Y 2 P₀)
    (hY_sq : ∫ ω₀, ‖Y ω₀ - xStar‖ ^ 2 ∂P₀ ≤ R ^ 2) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (rrLevelCount μ L)) :
    let P_rr := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ ν
    MemLp (fun p : Ω₀ × (ℕ → (ℕ → Ξ)) ↦
        rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 j) 2 (P₀.prod P_rr) ∧
      Integrable (fun p : Ω₀ × (ℕ → (ℕ → Ξ)) ↦
        rrObj f μ (fun i ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 i) (j - 1)
            (rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 j) -
          rrOptVal X f μ (fun i ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 i)
            (j - 1)) (P₀.prod P_rr) ∧
      ∫ p : Ω₀ × (ℕ → (ℕ → Ξ)),
          (rrObj f μ (fun i ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 i) (j - 1)
              (rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 j) -
            rrOptVal X f μ (fun i ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 i)
              (j - 1)) ∂(P₀.prod P_rr) ≤ rrTargetGap μ L R j :=
  rrSge_level_accuracy_aux hXne hXclosed hXconv hf hxStar hmin hgrad hso hR hadm hY_meas hY_mem
    hY_lp hY_sq (rrLevelCount μ L) le_rfl j hj

private lemma norm_projGradMapCanonical_le (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hgrad : gradient f xStar = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projGradMapCanonical X hXne hXclosed hXconv L f x‖ ≤ 5 * L * ‖x - xStar‖ := by
  have hL : 0 < L := hf.L_pos
  rw [projGradMapCanonical_def, projGradMap_def, projGradStep_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  set γ : ℝ := 1 / (2 * L); have hγ : 0 < γ := by positivity
  have h1 : ‖x - euclidProj X hXne hXclosed hXconv (x - γ • gradient f x)‖ ≤
      ‖x - xStar‖ + ‖euclidProj X hXne hXclosed hXconv xStar -
        euclidProj X hXne hXclosed hXconv (x - γ • gradient f x)‖ := by
    rw [euclidProj_eq_self hXne hXclosed hXconv hxStar]
    simpa only [sub_add_sub_cancel] using
      norm_add_le (x - xStar) (xStar - euclidProj X hXne hXclosed hXconv (x - γ • gradient f x))
  have h2 : ‖euclidProj X hXne hXclosed hXconv xStar -
      euclidProj X hXne hXclosed hXconv (x - γ • gradient f x)‖ ≤
      ‖x - xStar‖ + γ * (L * ‖x - xStar‖) := by
    refine (norm_euclidProj_sub_le hXne hXclosed hXconv xStar (x - γ • gradient f x)).trans ?_
    rw [show xStar - (x - γ • gradient f x) = (xStar - x) + γ • gradient f x by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hγ.le]
    have hgl : ‖gradient f x‖ ≤ L * ‖x - xStar‖ := by
      simpa only [hgrad, sub_zero] using hf.hasLipschitzGrad.lipschitz x xStar
    linarith [mul_le_mul_of_nonneg_left hgl hγ.le]
  have hcoef : (1 / γ) * (2 + γ * L) = 5 * L := by dsimp only [γ]; field_simp [hL.ne']; ring
  calc 1 / γ * ‖x - euclidProj X hXne hXclosed hXconv (x - γ • gradient f x)‖
      ≤ 1 / γ * ((2 + γ * L) * ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 5 * L * ‖x - xStar‖ := by rw [← mul_assoc, hcoef]

/-- Theorem 2 (`Eq. (5.17)`): under
`rrSgeBiasAdm μ L R so.bias` and `E‖Y - x^*‖² ≤ R²`, Algorithm 4 outputs `x̂_S ∈ X` with
`E‖PG_X(x̂_S)‖ ≤ √2 * μ * R / 16` and `P(‖PG_X(x̂_S)‖ ≤ √2 * μ * R / 4) ≥ 3 / 4`. -/
theorem rrSge_pg_reduction {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hgrad : gradient f xStar = 0)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {R : ℝ} (hR : 0 < R)
    (hadm : rrSgeBiasAdm μ L R so.bias) {Y : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_mem : ∀ ω₀, Y ω₀ ∈ X) (hY_lp : MemLp Y 2 P₀)
    (hY_sq : ∫ ω₀, ‖Y ω₀ - xStar‖ ^ 2 ∂P₀ ≤ R ^ 2) :
    let P_rr := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ ν
    let yHat : Ω₀ × (ℕ → (ℕ → Ξ)) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 (rrLevelCount μ L)
    Integrable (fun p ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L f (yHat p)‖)
        (P₀.prod P_rr) ∧
      ∫ p, ‖projGradMapCanonical X hXne hXclosed hXconv L f (yHat p)‖ ∂(P₀.prod P_rr) ≤
        Real.sqrt 2 * μ * R / 16 ∧
      (3 / 4 : ℝ) ≤ ((P₀.prod P_rr)
        {p | ‖projGradMapCanonical X hXne hXclosed hXconv L f (yHat p)‖ ≤
          Real.sqrt 2 * μ * R / 4}).toReal := by
  intro P_rr yHat; let P := P₀.prod P_rr; set S := rrLevelCount μ L
  have hS1 : 1 ≤ S := one_le_rrLevelCount μ L
  have hS_mem : S ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨hS1, le_rfl⟩
  have hacc : ∀ j ∈ Finset.Icc 1 S, _ := fun j hj ↦
    rrSge_level_accuracy hXne hXclosed hXconv hf hxStar hmin hgrad hso hR hadm hY_meas hY_mem
      hY_lp hY_sq hj
  have hx_meas : ∀ j, Measurable (fun p : Ω₀ × (ℕ → (ℕ → Ξ)) ↦
      rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 j) := fun j ↦
    (measurable_rrSgeIterate_uncurry X hXne hXclosed hXconv μ L hso.measurable_uncurry_query R j
      ).comp ((hY_meas.comp measurable_fst).prodMk measurable_snd)
  let g : Ω₀ × (ℕ → (ℕ → Ξ)) → ℝ :=
    fun p ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L f (yHat p)‖
  have hg_meas : Measurable g :=
    ((measurable_projGradMap X hXne hXclosed hXconv hf (1 / (2 * L))).comp (hx_meas S)).norm
  have hg_int : Integrable g P :=
    ((((hacc S hS_mem).1.sub (memLp_const xStar)).norm.integrable one_le_two).const_mul (5 * L)
      ).mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_projGradMapCanonical_le hXne hXclosed hXconv hf hxStar hgrad (yHat p))
  have hred := rr_pg_reduction (P := P) hXne hXclosed hXconv hf
    (xHat := fun j p ↦ rrSgeIterate X hXne hXclosed hXconv μ L so R (Y p.1) p.2 j)
    (δ := rrTargetGap μ L R)
    (fun i _ p ↦ rrSgeIterate_mem X hXne hXclosed hXconv μ L so R (hY_mem p.1) p.2 i)
    (fun i _ ↦ hx_meas i) (fun i hi ↦ (hacc i hi).2.1) (fun i hi ↦ (hacc i hi).2.2)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hS_ge : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS1
  have hsqrt_term : ∀ j, Real.sqrt (rrRho μ j * rrTargetGap μ L R j) =
      Real.sqrt 2 * μ * R / (96 * (S : ℝ)) := fun j ↦ by
    rw [rrRho_mul_rrTargetGap hf.mu_pos j,
      Real.sqrt_div (by have := rrTargetConst_pos; positivity),
      Real.sqrt_mul (by have := rrTargetConst_pos; positivity),
      Real.sqrt_mul (by have := rrTargetConst_pos; positivity),
      sqrt_rrTargetConst, Real.sqrt_sq hf.mu_pos.le, Real.sqrt_sq hR.le,
      Real.sqrt_sq hS_pos.le]; ring
  have hrhs_le : (2 + Real.sqrt 2) * ∑ j ∈ Finset.Icc 1 (S - 1),
      Real.sqrt (rrRho μ j * rrTargetGap μ L R j) +
      6 * Real.sqrt (rrRho μ S * rrTargetGap μ L R S) ≤ Real.sqrt 2 * μ * R / 16 := by
    simp_rw [hsqrt_term, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show ((S - 1 + 1 - 1 : ℕ) : ℝ) = (S : ℝ) - 1 by
      rw [Nat.sub_add_cancel hS1, Nat.cast_sub hS1, Nat.cast_one]]
    have hsq2 : Real.sqrt 2 ≤ 4 := by
      have : Real.sqrt 2 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hfac : (2 + Real.sqrt 2) * ((S : ℝ) - 1) + 6 ≤ 6 * (S : ℝ) := by nlinarith
    calc (2 + Real.sqrt 2) * (((S : ℝ) - 1) * (Real.sqrt 2 * μ * R / (96 * (S : ℝ)))) +
          6 * (Real.sqrt 2 * μ * R / (96 * (S : ℝ)))
        = ((2 + Real.sqrt 2) * ((S : ℝ) - 1) + 6) * (Real.sqrt 2 * μ * R / (96 * (S : ℝ))) := by
          ring
      _ ≤ (6 * (S : ℝ)) * (Real.sqrt 2 * μ * R / (96 * (S : ℝ))) :=
          mul_le_mul_of_nonneg_right hfac (by have := hf.mu_pos; positivity)
      _ = Real.sqrt 2 * μ * R / 16 := by field_simp [hS_pos.ne']; ring
  have hint_le : ∫ p, g p ∂P ≤ Real.sqrt 2 * μ * R / 16 := hred.trans hrhs_le
  refine ⟨hg_int, hint_le, ?_⟩
  set c : ℝ := Real.sqrt 2 * μ * R / 4
  have hc_pos : 0 < c := by have := hf.mu_pos; positivity
  let A : Set (Ω₀ × (ℕ → (ℕ → Ξ))) := {p | g p ≤ c}
  have hA_meas : MeasurableSet A := measurableSet_le hg_meas measurable_const
  have hmarkov : P.real Aᶜ * c ≤ ∫ p, g p ∂P := by
    have hind_le := integral_mono ((integrable_const c).indicator hA_meas.compl) hg_int fun p ↦ by
      by_cases hp : p ∈ Aᶜ
      · rw [Set.indicator_of_mem hp]; exact le_of_lt (not_le.mp hp)
      · rw [Set.indicator_of_notMem hp]; exact norm_nonneg _
    rwa [integral_indicator_const c hA_meas.compl, smul_eq_mul] at hind_le
  have hcompl_le : P.real Aᶜ ≤ 1 / 4 :=
    le_of_mul_le_mul_right (by linarith [show Real.sqrt 2 * μ * R / 16 = (1 / 4) * c by ring])
      hc_pos
  have hadd : P.real A + P.real Aᶜ = 1 := by
    rw [Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ),
      measure_add_measure_compl hA_meas, measure_univ, ENNReal.toReal_one]
  change 3 / 4 ≤ P.real A; linarith

/-- Theorem 2 instantiation of Definition 2:
`rrSgeSubroutine` is a valid projected-gradient reduction subroutine with bias admissibility
`rrSgeBiasAdm μ L` (`Eq. (5.16)`) and total oracle complexity
`rrSgeTotalEvals` (`Eq. (5.18)`). -/
theorem rrSge_isPGReductionSubroutine {ι : Type*}
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hgrad : gradient f xStar = 0) (so : ι → StochasticOracle d Ξ)
    (hso : ∀ lam, IsMixedFidelityOracle ν X f (f xStar) (so lam)) :
    IsPGReductionSubroutine (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ ν)
      X hXne hXclosed hXconv μ L f xStar (fun lam ↦ (so lam).bias) (rrSgeBiasAdm μ L)
      (fun R lam ↦ (rrSgeTotalEvals μ L (so lam).stateModulus (so lam).residualVarSq R : ℝ))
      (rrSgeSubroutine X hXne hXclosed hXconv μ L so) where
  complexity_nonneg := fun _ _ _ ↦ Nat.cast_nonneg _
  measurable_uncurry := fun lam R ↦
    measurable_rrSgeSubroutine_uncurry X hXne hXclosed hXconv μ L
      (fun i ↦ (hso i).measurable_uncurry_query) lam R
  mem_X := fun lam _ R ω hy ↦ rrSgeSubroutine_mem X hXne hXclosed hXconv μ L so lam hy R ω
  pg_bound := fun lam R hR hadm Ωin _ μin _ Y hY_meas hY_mem hY_sq_int hY_sq ↦ by
    have hY_lp : MemLp Y 2 μin := by
      have hsub_lp : MemLp (fun ω ↦ Y ω - xStar) 2 μin :=
        (memLp_two_iff_integrable_sq_norm
          (hY_meas.sub measurable_const).aestronglyMeasurable).mpr hY_sq_int
      rw [show Y = fun ω ↦ (Y ω - xStar) + xStar from funext fun ω ↦ by rw [sub_add_cancel]]
      exact hsub_lp.add (memLp_const xStar)
    have hred := rrSge_pg_reduction hXne hXclosed hXconv hf hxStar hmin hgrad (hso lam) hR hadm
      hY_meas hY_mem hY_lp hY_sq
    exact ⟨hred.1, hred.2.1⟩

end Theorem2AndSubroutine

end Papers.arxiv_2610_21139
