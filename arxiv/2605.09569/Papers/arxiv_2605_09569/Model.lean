module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Submatrix Detection Model, Matrix Normal Statistics, Rates, and Technical Lemmas

Foundational objects for non-asymptotic submatrix detection (`arXiv:2605.09569v2`): observation
model, alternative classes, binary tests, minimax risk/rate, matrix-normal entry/row/column/total/
submatrix linear laws, detection rate functions, and Appendix C inequalities.

## Main declarations

- Model & risk: `obsLaw`, `submatrixClassOn`, `submatrixClass`, `constSubmatrix`, `IsBinaryTest`,
  `testRisk`, `minimaxRisk`, `minimaxSep` (in `Papers.arxiv_2605_09569`).
- Matrix normal laws: `iIndepFun_apply_obsLaw`, `hasLaw_submatrixColMean`,
  `iIndepFun_submatrixColMean`, `hasLaw_submatrixRowMean`, `iIndepFun_submatrixRowMean`,
  `hasLaw_totalMeanStat`, `hasLaw_submatrixLinearStat`.
- Rates & Appendix C: `psi`, `phi`, `beta`, `mainRate`, `ubRate`, `psiAsymp`, `betaAsymp`,
  `phiCutoff`, `pow_div_le_choose`, `choose_le_exp_mul_div_pow`, `lem_two_six`,
  `prob_binomial_eq_le`, `prob_eq_le_of_hasLaw_binomial`, `antitoneOn_div_log_one_add`,
  `le_mul_log_of_div_log_le`, `mul_log_le_of_le_div_log`,
  `mul_log_one_add_le_log_one_add_mul`, `log_one_add_mul_le_mul_log_one_add`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 1
(`\eqref{eq_model}`–`\eqref{eq_minimax_rate}`), Sections 2–3 (`\eqref{eq_def_psi}`–
`\eqref{eq_def_beta}`), Appendix A.3.1, and Appendix C.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory
open scoped Matrix

private lemma measurable_transpose {d₁ d₂ : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin d₂) (Fin d₁) ℝ) := by
  fun_prop

/-! ### Observation Model, Parameter Space, Binary Tests, and Risk -/
section Model

section ObsAndTests
variable {d₁ d₂ : ℕ}

/-- Observation law $\mathbb{P}_X$ of $Y = X + E$ with i.i.d. $\mathcal{N}(0, 1)$ entries. -/
noncomputable def obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ) : Measure (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  TauCeti.Probability.matrixNormalMeasure X 1 1
lemma obsLaw_def (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    obsLaw X = TauCeti.Probability.matrixNormalMeasure X 1 1 := (rfl)
/-- Every observation law `obsLaw X` is a probability measure. -/
instance isProbabilityMeasure_obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    IsProbabilityMeasure (obsLaw X) :=
  TauCeti.Probability.isProbabilityMeasure_matrixNormalMeasure X 1 1
@[simp] lemma map_transpose_obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (obsLaw X).map Matrix.transpose = obsLaw Xᵀ := by simp [obsLaw_def]

/-- Fixed-support submatrix class $\Theta(S_1, S_2, \mu)$ of matrices at least $\mu$ on
$S_1 \times S_2$ and $0$ elsewhere. -/
def submatrixClassOn (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) (μ : ℝ) :
    Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  {M | (∀ i ∈ S₁, ∀ j ∈ S₂, μ ≤ M i j) ∧ (∀ i j, ¬(i ∈ S₁ ∧ j ∈ S₂) → M i j = 0)}
lemma submatrixClassOn_def (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) (μ : ℝ) :
    submatrixClassOn S₁ S₂ μ =
      {M | (∀ i ∈ S₁, ∀ j ∈ S₂, μ ≤ M i j) ∧ (∀ i j, ¬(i ∈ S₁ ∧ j ∈ S₂) → M i j = 0)} := (rfl)
@[simp, grind =] lemma mem_submatrixClassOn_iff {S₁ : Finset (Fin d₁)} {S₂ : Finset (Fin d₂)}
    {μ : ℝ} {M : Matrix (Fin d₁) (Fin d₂) ℝ} : M ∈ submatrixClassOn S₁ S₂ μ ↔
      (∀ i ∈ S₁, ∀ j ∈ S₂, μ ≤ M i j) ∧ (∀ i j, ¬(i ∈ S₁ ∧ j ∈ S₂) → M i j = 0) := (Iff.rfl)

/-- Constant-signal planted submatrix taking value $\mu$ on $S_1 \times S_2$ and $0$ elsewhere. -/
def constSubmatrix (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) (μ : ℝ) :
    Matrix (Fin d₁) (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ if i ∈ S₁ ∧ j ∈ S₂ then μ else 0
lemma constSubmatrix_def (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) (μ : ℝ) :
    constSubmatrix S₁ S₂ μ = Matrix.of fun i j ↦ if i ∈ S₁ ∧ j ∈ S₂ then μ else 0 := (rfl)
@[simp, grind =] lemma constSubmatrix_apply (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂))
    (μ : ℝ) (i : Fin d₁) (j : Fin d₂) :
    constSubmatrix S₁ S₂ μ i j = if i ∈ S₁ ∧ j ∈ S₂ then μ else 0 := (rfl)
lemma constSubmatrix_mem_submatrixClassOn (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) (μ : ℝ) :
    constSubmatrix S₁ S₂ μ ∈ submatrixClassOn S₁ S₂ μ :=
  ⟨fun i hi j hj ↦ by simp [hi, hj], fun i j hij ↦ by simp [hij]⟩

/-- A binary hypothesis test on $d_1 \times d_2$ matrices is a measurable $\{0, 1\}$-valued
function. -/
def IsBinaryTest (Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) : Prop :=
  Measurable Δ ∧ ∀ Y, Δ Y = 0 ∨ Δ Y = 1
lemma isBinaryTest_def (Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) :
    IsBinaryTest Δ = (Measurable Δ ∧ ∀ Y, Δ Y = 0 ∨ Δ Y = 1) := (rfl)
@[simp, grind =] lemma isBinaryTest_iff {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} :
    IsBinaryTest Δ ↔ Measurable Δ ∧ ∀ Y, Δ Y = 0 ∨ Δ Y = 1 := (Iff.rfl)
lemma IsBinaryTest.measurable {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (hΔ : IsBinaryTest Δ) :
    Measurable Δ := hΔ.1
lemma IsBinaryTest.isRandomizedTest {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (hΔ : IsBinaryTest Δ) :
    IsRandomizedTest Δ :=
  isRandomizedTest_iff.mpr ⟨hΔ.1, fun Y ↦ by rcases hΔ.2 Y with h | h <;> simp [h]⟩
lemma isBinaryTest_const_zero : IsBinaryTest (fun _ : Matrix (Fin d₁) (Fin d₂) ℝ ↦ (0 : ℝ)) :=
  ⟨measurable_const, fun _ ↦ Or.inl rfl⟩
lemma isBinaryTest_const_one : IsBinaryTest (fun _ : Matrix (Fin d₁) (Fin d₂) ℝ ↦ (1 : ℝ)) :=
  ⟨measurable_const, fun _ ↦ Or.inr rfl⟩
lemma isBinaryTest_indicator_one {s : Set (Matrix (Fin d₁) (Fin d₂) ℝ)} (hs : MeasurableSet s) :
    IsBinaryTest (s.indicator (1 : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ)) := by
  classical exact ⟨measurable_const.indicator hs, fun Y ↦ by by_cases hY : Y ∈ s <;> simp [hY]⟩
lemma isBinaryTest_max {Δ₁ Δ₂ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (h₁ : IsBinaryTest Δ₁)
    (h₂ : IsBinaryTest Δ₂) : IsBinaryTest (fun Y ↦ max (Δ₁ Y) (Δ₂ Y)) := ⟨h₁.1.max h₂.1,
  fun Y ↦ by rcases h₁.2 Y with h1 | h1 <;> rcases h₂.2 Y with h2 | h2 <;> simp [h1, h2]⟩
lemma isBinaryTest_comp_transpose {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (hΔ : IsBinaryTest Δ) :
    IsBinaryTest (fun Y : Matrix (Fin d₂) (Fin d₁) ℝ ↦ Δ Yᵀ) :=
  ⟨hΔ.1.comp (by fun_prop), fun Y ↦ hΔ.2 Yᵀ⟩
lemma testPower_indicator_eq_measureReal {s : Set (Matrix (Fin d₁) (Fin d₂) ℝ)}
    (hs : MeasurableSet s) (P : Measure (Matrix (Fin d₁) (Fin d₂) ℝ)) :
    testPower (s.indicator 1) P = P.real s := testPower_indicator_one hs P
lemma measureReal_eq_one_of_isBinaryTest {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    (hΔ : IsBinaryTest Δ) (P : Measure (Matrix (Fin d₁) (Fin d₂) ℝ)) :
    P.real {Y | Δ Y = 1} = testPower Δ P := by
  have hs : MeasurableSet {Y | Δ Y = (1 : ℝ)} := hΔ.1 (measurableSet_singleton 1)
  have hind : Δ = {Y | Δ Y = (1 : ℝ)}.indicator 1 :=
    funext fun Y ↦ by rcases hΔ.2 Y with h | h <;> simp [h]
  conv_rhs => rw [hind, testPower_indicator_eq_measureReal hs P]
lemma measureReal_eq_zero_of_isBinaryTest {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    (hΔ : IsBinaryTest Δ) (P : Measure (Matrix (Fin d₁) (Fin d₂) ℝ)) [IsProbabilityMeasure P] :
    P.real {Y | Δ Y = 0} = 1 - testPower Δ P := by
  have hs : MeasurableSet {Y | Δ Y = (1 : ℝ)} := hΔ.1 (measurableSet_singleton 1)
  have hcompl : {Y | Δ Y = (0 : ℝ)} = {Y | Δ Y = (1 : ℝ)}ᶜ := by
    ext Y; rcases hΔ.2 Y with h | h <;> simp [h]
  rw [hcompl, probReal_compl_eq_one_sub hs, measureReal_eq_one_of_isBinaryTest hΔ P]
private lemma bddAbove_obsLaw_real (s E : Set (Matrix (Fin d₁) (Fin d₂) ℝ)) :
    BddAbove (Set.range fun X : s ↦ (obsLaw X.1).real E) :=
  ⟨1, Set.forall_mem_range.mpr fun _ ↦ measureReal_le_one⟩
private lemma obsLaw_transpose_real (X : Matrix (Fin d₂) (Fin d₁) ℝ)
    {E : Set (Matrix (Fin d₁) (Fin d₂) ℝ)} (hE : MeasurableSet E) :
    (obsLaw X).real (Matrix.transpose ⁻¹' E) = (obsLaw Xᵀ).real E := by
  rw [← map_measureReal_apply measurable_transpose hE, map_transpose_obsLaw]
end ObsAndTests

/-- Submatrix alternative class $\Theta(s_1, s_2, d_1, d_2, \mu)$ of matrices admitting an
$s_1 \times s_2$ submatrix with entries at least $\mu$ and zero elsewhere. -/
def submatrixClass (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) : Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  {M | ∃ S₁ : Finset (Fin d₁), ∃ S₂ : Finset (Fin d₂),
    S₁.card = s₁ ∧ S₂.card = s₂ ∧ M ∈ submatrixClassOn S₁ S₂ μ}
lemma submatrixClass_def (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) : submatrixClass s₁ s₂ d₁ d₂ μ =
    {M | ∃ S₁ : Finset (Fin d₁), ∃ S₂ : Finset (Fin d₂),
      S₁.card = s₁ ∧ S₂.card = s₂ ∧ M ∈ submatrixClassOn S₁ S₂ μ} := (rfl)
@[simp, grind =] lemma mem_submatrixClass_iff {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ}
    {M : Matrix (Fin d₁) (Fin d₂) ℝ} :
    M ∈ submatrixClass s₁ s₂ d₁ d₂ μ ↔ ∃ S₁ : Finset (Fin d₁), ∃ S₂ : Finset (Fin d₂),
      S₁.card = s₁ ∧ S₂.card = s₂ ∧ M ∈ submatrixClassOn S₁ S₂ μ := (Iff.rfl)
lemma submatrixClassOn_subset_submatrixClass {s₁ s₂ d₁ d₂ : ℕ} {S₁ : Finset (Fin d₁)}
    {S₂ : Finset (Fin d₂)} (h₁ : S₁.card = s₁) (h₂ : S₂.card = s₂) (μ : ℝ) :
    submatrixClassOn S₁ S₂ μ ⊆ submatrixClass s₁ s₂ d₁ d₂ μ := fun _ hM ↦ ⟨S₁, S₂, h₁, h₂, hM⟩
lemma constSubmatrix_mem_submatrixClass {d₁ d₂ s₁ s₂ : ℕ} {S₁ : Finset (Fin d₁)}
    {S₂ : Finset (Fin d₂)} (h₁ : S₁.card = s₁) (h₂ : S₂.card = s₂) (μ : ℝ) :
    constSubmatrix S₁ S₂ μ ∈ submatrixClass s₁ s₂ d₁ d₂ μ :=
  ⟨S₁, S₂, h₁, h₂, constSubmatrix_mem_submatrixClassOn S₁ S₂ μ⟩
lemma submatrixClass_nonempty {s₁ s₂ d₁ d₂ : ℕ} (h₁ : s₁ ≤ d₁) (h₂ : s₂ ≤ d₂) (μ : ℝ) :
    (submatrixClass s₁ s₂ d₁ d₂ μ).Nonempty := by
  obtain ⟨S₁, -, hS₁⟩ := @Finset.exists_subset_card_eq (Fin d₁) Finset.univ s₁ (by simpa)
  obtain ⟨S₂, -, hS₂⟩ := @Finset.exists_subset_card_eq (Fin d₂) Finset.univ s₂ (by simpa)
  exact ⟨constSubmatrix S₁ S₂ μ, constSubmatrix_mem_submatrixClass hS₁ hS₂ μ⟩
lemma mem_submatrixClass_transpose_iff {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ}
    {M : Matrix (Fin d₁) (Fin d₂) ℝ} :
    Mᵀ ∈ submatrixClass s₂ s₁ d₂ d₁ μ ↔ M ∈ submatrixClass s₁ s₂ d₁ d₂ μ := by
  have imp {a b c d : ℕ} {N : Matrix (Fin c) (Fin d) ℝ}
      (hN : N ∈ submatrixClass a b c d μ) : Nᵀ ∈ submatrixClass b a d c μ := by
    obtain ⟨S₁, S₂, h₁, h₂, hOn⟩ := hN; rw [mem_submatrixClassOn_iff] at hOn
    exact ⟨S₂, S₁, h₂, h₁, mem_submatrixClassOn_iff.mpr
      ⟨fun j hj i hi ↦ by simpa using hOn.1 i hi j hj,
        fun j i hji ↦ by simpa using hOn.2 i j fun hij ↦ hji ⟨hij.2, hij.1⟩⟩⟩
  exact ⟨fun h ↦ by simpa using imp h, imp⟩

/-- Worst-case testing risk $\mathcal{R}(\Delta, \mu) = \mathbb{P}_0(\Delta = 1) +
\sup_{X \in \Theta(s_1, s_2, d_1, d_2, \mu)} \mathbb{P}_X(\Delta = 0)$. -/
noncomputable def testRisk (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) (Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) : ℝ :=
  (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} +
    ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real {Y | Δ Y = 0}
lemma testRisk_def (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) (Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) :
    testRisk s₁ s₂ d₁ d₂ μ Δ = (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} +
      ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real {Y | Δ Y = 0} := (rfl)
lemma testRisk_nonneg (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) (Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) :
    0 ≤ testRisk s₁ s₂ d₁ d₂ μ Δ :=
  add_nonneg measureReal_nonneg (Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
lemma testRisk_le_of_forall {s₁ s₂ d₁ d₂ : ℕ} {μ b : ℝ} {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    (hb : 0 ≤ b) (h : ∀ X ∈ submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X).real {Y | Δ Y = 0} ≤ b) :
    testRisk s₁ s₂ d₁ d₂ μ Δ ≤ (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} + b :=
  add_le_add_right (Real.iSup_le (fun X : submatrixClass s₁ s₂ d₁ d₂ μ ↦ h X.1 X.2) hb) _
lemma le_testRisk_of_mem {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ} {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} +
      (obsLaw X).real {Y | Δ Y = 0} ≤ testRisk s₁ s₂ d₁ d₂ μ Δ :=
  add_le_add_right (le_ciSup (bddAbove_obsLaw_real _ _) ⟨X, hX⟩) _
lemma testRisk_le_of_sum_le {s₁ s₂ d₁ d₂ : ℕ} {μ r : ℝ} {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    (h₁ : s₁ ≤ d₁) (h₂ : s₂ ≤ d₂) (h : ∀ X ∈ submatrixClass s₁ s₂ d₁ d₂ μ,
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} +
        (obsLaw X).real {Y | Δ Y = 0} ≤ r) : testRisk s₁ s₂ d₁ d₂ μ Δ ≤ r := by
  have := Set.Nonempty.to_subtype (submatrixClass_nonempty h₁ h₂ μ); rw [testRisk_def]
  linarith [ciSup_le fun X : submatrixClass s₁ s₂ d₁ d₂ μ ↦ le_sub_iff_add_le'.mpr (h X.1 X.2)]
lemma testRisk_indicator_one {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ} {s : Set (Matrix (Fin d₁) (Fin d₂) ℝ)} :
    testRisk s₁ s₂ d₁ d₂ μ (s.indicator (1 : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ)) =
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real s +
        ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real sᶜ := by
  classical rw [testRisk_def]; congr 2
  · ext Y; by_cases hY : Y ∈ s <;> simp [hY]
  · ext X; congr 1; ext Y; by_cases hY : Y ∈ s <;> simp [hY]
lemma testRisk_comp_transpose {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ}
    (Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) (hΔ : Measurable Δ) :
    testRisk s₂ s₁ d₂ d₁ μ (fun Y : Matrix (Fin d₂) (Fin d₁) ℝ ↦ Δ Yᵀ) =
      testRisk s₁ s₂ d₁ d₂ μ Δ := by
  have hs1 : MeasurableSet {Y | Δ Y = (1 : ℝ)} := hΔ (measurableSet_singleton 1)
  have hs0 : MeasurableSet {Y | Δ Y = (0 : ℝ)} := hΔ (measurableSet_singleton 0)
  have hpre (k : ℝ) : {Y : Matrix (Fin d₂) (Fin d₁) ℝ | Δ Yᵀ = k} =
      Matrix.transpose ⁻¹' {Y | Δ Y = k} := rfl
  rw [testRisk_def, testRisk_def, hpre 1, obsLaw_transpose_real 0 hs1, Matrix.transpose_zero]
  congr 1; refine le_antisymm ?_ ?_ <;>
    refine Real.iSup_le (fun X ↦ ?_) (Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
  · rw [hpre 0, obsLaw_transpose_real X.1 hs0]
    exact le_ciSup (bddAbove_obsLaw_real _ _)
      ⟨X.1ᵀ, mem_submatrixClass_transpose_iff.mp (by simp)⟩
  · have hle : (obsLaw X.1ᵀ).real {Y | Δ Yᵀ = 0} ≤ _ :=
      le_ciSup (bddAbove_obsLaw_real _ _) ⟨X.1ᵀ, mem_submatrixClass_transpose_iff.mpr X.2⟩
    rwa [hpre 0, obsLaw_transpose_real X.1ᵀ hs0, Matrix.transpose_transpose] at hle

/-- Minimax testing risk $\mathcal{R}^*(s_1, s_2, d_1, d_2, \mu) = \inf_{\Delta}
\mathcal{R}(\Delta, \mu)$ over all binary tests $\Delta$. -/
noncomputable def minimaxRisk (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) : ℝ :=
  sInf ((testRisk s₁ s₂ d₁ d₂ μ) '' {Δ | IsBinaryTest Δ})
lemma minimaxRisk_def (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) :
    minimaxRisk s₁ s₂ d₁ d₂ μ = sInf ((testRisk s₁ s₂ d₁ d₂ μ) '' {Δ | IsBinaryTest Δ}) := (rfl)
lemma minimaxRisk_nonneg (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) : 0 ≤ minimaxRisk s₁ s₂ d₁ d₂ μ :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ testRisk_nonneg s₁ s₂ d₁ d₂ μ _
lemma minimaxRisk_le_testRisk {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ} {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    (hΔ : IsBinaryTest Δ) : minimaxRisk s₁ s₂ d₁ d₂ μ ≤ testRisk s₁ s₂ d₁ d₂ μ Δ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ testRisk_nonneg s₁ s₂ d₁ d₂ μ _⟩ ⟨Δ, hΔ, rfl⟩
lemma le_minimaxRisk_of_forall {s₁ s₂ d₁ d₂ : ℕ} {μ r : ℝ}
    (h : ∀ Δ, IsBinaryTest Δ → r ≤ testRisk s₁ s₂ d₁ d₂ μ Δ) : r ≤ minimaxRisk s₁ s₂ d₁ d₂ μ :=
  le_csInf ⟨_, ⟨_, isBinaryTest_const_zero, rfl⟩⟩ fun _ ⟨Δ, hΔ, hr⟩ ↦ hr ▸ h Δ hΔ
lemma minimaxRisk_swap (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) :
    minimaxRisk s₂ s₁ d₂ d₁ μ = minimaxRisk s₁ s₂ d₁ d₂ μ := by
  refine le_antisymm ?_ ?_ <;> refine le_minimaxRisk_of_forall fun Δ hΔ ↦ ?_ <;>
    rw [← testRisk_comp_transpose Δ hΔ.1] <;>
    exact minimaxRisk_le_testRisk (isBinaryTest_comp_transpose hΔ)

/-- Minimax separation rate $\mu^*(s_1, s_2, d_1, d_2) = \inf \{\mu > 0 :
\mathcal{R}^*(s_1, s_2, d_1, d_2, \mu) < \eta\}$ at risk level $\eta$. -/
noncomputable def minimaxSep (η : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  sInf {μ : ℝ | 0 < μ ∧ minimaxRisk s₁ s₂ d₁ d₂ μ < η}
lemma minimaxSep_def (η : ℝ) (s₁ s₂ d₁ d₂ : ℕ) :
    minimaxSep η s₁ s₂ d₁ d₂ = sInf {μ : ℝ | 0 < μ ∧ minimaxRisk s₁ s₂ d₁ d₂ μ < η} := (rfl)
lemma minimaxSep_nonneg (η : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : 0 ≤ minimaxSep η s₁ s₂ d₁ d₂ :=
  Real.sInf_nonneg fun _ hμ ↦ hμ.1.le
lemma minimaxSep_le_of_lt {η μ : ℝ} {s₁ s₂ d₁ d₂ : ℕ} (hμ : 0 < μ)
    (hη : minimaxRisk s₁ s₂ d₁ d₂ μ < η) : minimaxSep η s₁ s₂ d₁ d₂ ≤ μ :=
  csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨hμ, hη⟩
lemma minimaxSep_le_of_forall_gt {η c : ℝ} {s₁ s₂ d₁ d₂ : ℕ} (hc : 0 ≤ c)
    (h : ∀ μ : ℝ, c < μ → minimaxRisk s₁ s₂ d₁ d₂ μ < η) : minimaxSep η s₁ s₂ d₁ d₂ ≤ c :=
  le_of_forall_pos_lt_add fun ε _ ↦ by
    linarith [minimaxSep_le_of_lt (by linarith) (h (c + ε / 2) (by linarith))]
lemma le_minimaxSep_of_forall {η c : ℝ} {s₁ s₂ d₁ d₂ : ℕ}
    (hne : ({μ : ℝ | 0 < μ ∧ minimaxRisk s₁ s₂ d₁ d₂ μ < η}).Nonempty)
    (h : ∀ μ : ℝ, 0 < μ → minimaxRisk s₁ s₂ d₁ d₂ μ < η → c ≤ μ) : c ≤ minimaxSep η s₁ s₂ d₁ d₂ :=
  le_csInf hne fun μ hμ ↦ h μ hμ.1 hμ.2
lemma le_minimaxSep_of_le_minimaxRisk {η c : ℝ} {s₁ s₂ d₁ d₂ : ℕ}
    (hne : ({μ : ℝ | 0 < μ ∧ minimaxRisk s₁ s₂ d₁ d₂ μ < η}).Nonempty)
    (h : ∀ μ : ℝ, 0 < μ → μ < c → η ≤ minimaxRisk s₁ s₂ d₁ d₂ μ) : c ≤ minimaxSep η s₁ s₂ d₁ d₂ :=
  le_minimaxSep_of_forall hne fun μ hμ hlt ↦
    by_contra fun hlt_c ↦ absurd hlt (not_lt.mpr (h μ hμ (lt_of_not_ge hlt_c)))
lemma minimaxSep_swap (η : ℝ) (s₁ s₂ d₁ d₂ : ℕ) :
    minimaxSep η s₂ s₁ d₂ d₁ = minimaxSep η s₁ s₂ d₁ d₂ := by
  simp only [minimaxSep_def, minimaxRisk_swap]

end Model

/-! ### Distributional Matrix Normal Properties for Tests -/
section MatrixNormal
variable {d₁ d₂ : ℕ}

private lemma hasGaussianLaw_map_obsLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (X : Matrix (Fin d₁) (Fin d₂) ℝ)
    (f : Matrix (Fin d₁) (Fin d₂) ℝ → E) (L : EuclideanSpace ℝ (Fin d₂ × Fin d₁) →L[ℝ] E)
    (hL : ∀ x, f ((TauCeti.matrixVecMeasurableEquiv 2).symm x) = L x) :
    HasGaussianLaw f (obsLaw X) := by
  have hm : Measurable f := (show f = L ∘ TauCeti.matrixVecMeasurableEquiv 2 from funext fun Y ↦
    by rw [Function.comp_apply, ← hL, MeasurableEquiv.symm_apply_apply]) ▸
    L.continuous.measurable.comp (MeasurableEquiv.measurable _)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [obsLaw_def, TauCeti.Probability.matrixNormalMeasure_of_posSemidef X Matrix.PosSemidef.one
    Matrix.PosSemidef.one, Measure.map_map hm (MeasurableEquiv.measurable _),
    show f ∘ (TauCeti.matrixVecMeasurableEquiv 2).symm = L from funext hL]; infer_instance

lemma hasLaw_apply_obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ) (i : Fin d₁) (j : Fin d₂) :
    HasLaw (fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦ Y i j) (gaussianReal (X i j) 1) (obsLaw X) := by
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  simpa [obsLaw_def] using TauCeti.Probability.map_apply_matrixNormalMeasure X
    Matrix.PosSemidef.one Matrix.PosSemidef.one i j

/-- All entries `(Y i j)` of `Y ~ obsLaw X` are mutually independent. -/
theorem iIndepFun_apply_obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    iIndepFun (fun p : Fin d₁ × Fin d₂ ↦ fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦ Y p.1 p.2)
      (obsLaw X) := by
  have hG : HasGaussianLaw (fun (Y : Matrix (Fin d₁) (Fin d₂) ℝ) (p : Fin d₁ × Fin d₂) ↦
      Y p.1 p.2) (obsLaw X) := hasGaussianLaw_map_obsLaw X _
    ⟨⟨⟨fun x p ↦ x.ofLp (p.2, p.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      continuous_pi fun p ↦ PiLp.continuous_apply 2 _ (p.2, p.1)⟩
    fun x ↦ by funext p; rw [TauCeti.matrixVecMeasurableEquiv_symm_apply]; rfl
  refine hG.iIndepFun_of_covariance_eq_zero fun p q hpq ↦ ?_
  rw [obsLaw_def, TauCeti.Probability.covariance_matrixNormalMeasure X
    Matrix.PosSemidef.one Matrix.PosSemidef.one p.1 q.1 p.2 q.2]
  by_cases h1 : p.1 = q.1
  · simp [Matrix.one_apply_ne (fun h2 ↦ hpq (Prod.ext h1 h2) : p.2 ≠ q.2)]
  · simp [Matrix.one_apply_ne h1]

/-- The columns of `Y ~ obsLaw X` are mutually independent random vectors. -/
theorem iIndepFun_cols_obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    iIndepFun (fun j : Fin d₂ ↦ fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦ fun i : Fin d₁ ↦ Y i j)
      (obsLaw X) := by
  have hG : HasGaussianLaw (fun (Y : Matrix (Fin d₁) (Fin d₂) ℝ) j i ↦ Y i j) (obsLaw X) :=
    hasGaussianLaw_map_obsLaw X _
      ⟨⟨⟨fun x j i ↦ x.ofLp (j, i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        continuous_pi fun j ↦ continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (j, i)⟩
      fun x ↦ by funext j i; rw [TauCeti.matrixVecMeasurableEquiv_symm_apply]; rfl
  refine hG.iIndepFun_of_covariance_eval fun j₁ j₂ hj i₁ i₂ ↦ ?_
  rw [obsLaw_def, TauCeti.Probability.covariance_matrixNormalMeasure X
    Matrix.PosSemidef.one Matrix.PosSemidef.one i₁ i₂ j₁ j₂]
  simp [Matrix.one_apply_ne hj]

private noncomputable def rowIndVec {d : ℕ} (J : Finset (Fin d)) : Matrix (Fin 1) (Fin d) ℝ := by
  classical exact Matrix.of fun _ i ↦ if i ∈ J then (Real.sqrt (J.card : ℝ))⁻¹ else 0
private lemma rowIndVec_mul_transpose {d : ℕ} (J : Finset (Fin d)) (hJ : J.Nonempty) :
    rowIndVec J * (rowIndVec J)ᵀ = 1 := by
  classical
  ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
  have hsq (i : Fin d) : (if i ∈ J then (Real.sqrt (J.card : ℝ))⁻¹ else 0) ^ 2 =
      if i ∈ J then (J.card : ℝ)⁻¹ else 0 := by
    by_cases hi : i ∈ J <;> simp [hi, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowIndVec, Matrix.of_apply,
    Matrix.one_apply_eq, ← sq]
  simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ.card_pos.ne')
private lemma hasLaw_bilinear_obsLaw (X : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin 1) (Fin d₁) ℝ) (B : Matrix (Fin d₂) (Fin 1) ℝ)
    (hA : A * Aᵀ = 1) (hB : Bᵀ * B = 1) :
    HasLaw (fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦ (A * Y * B) 0 0)
      (gaussianReal ((A * X * B) 0 0) 1) (obsLaw X) := by
  have hm : Measurable (fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦ A * Y * B + 0) := by fun_prop
  have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure X
    Matrix.PosSemidef.one Matrix.PosSemidef.one A B 0
  rw [Matrix.mul_one, Matrix.mul_one, hA, hB, add_zero, ← obsLaw_def, ← obsLaw_def] at hmap
  simpa [Function.comp_def] using
    (hasLaw_apply_obsLaw (A * X * B) 0 0).comp ⟨hm.aemeasurable, hmap⟩

/-- Normalized column mean $\bar{Y}_{J_1, j} = |J_1|^{-1/2} \sum_{i \in J_1} Y_{ij}$. -/
noncomputable def submatrixColMean (J₁ : Finset (Fin d₁)) (j : Fin d₂)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ := (Real.sqrt (J₁.card : ℝ))⁻¹ * ∑ i ∈ J₁, Y i j
lemma submatrixColMean_def (J₁ : Finset (Fin d₁)) (j : Fin d₂) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixColMean J₁ j Y = (Real.sqrt (J₁.card : ℝ))⁻¹ * ∑ i ∈ J₁, Y i j := (rfl)
@[simp, grind =] lemma submatrixColMean_apply (J₁ : Finset (Fin d₁)) (j : Fin d₂)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixColMean J₁ j Y = (Real.sqrt (J₁.card : ℝ))⁻¹ * ∑ i ∈ J₁, Y i j := (rfl)
@[fun_prop] lemma measurable_submatrixColMean (J₁ : Finset (Fin d₁)) (j : Fin d₂) :
    Measurable (submatrixColMean J₁ j) :=
  (Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).const_mul _
lemma submatrixColMean_zero (J₁ : Finset (Fin d₁)) (j : Fin d₂) :
    submatrixColMean J₁ j (0 : Matrix (Fin d₁) (Fin d₂) ℝ) = 0 := by simp

/-- For nonempty $J_1$, $\bar{Y}_{J_1, j}$ has law $\mathcal{N}(\bar{X}_{J_1, j}, 1)$ under
`obsLaw X`. -/
theorem hasLaw_submatrixColMean (X : Matrix (Fin d₁) (Fin d₂) ℝ) {J₁ : Finset (Fin d₁)}
    (hJ₁ : J₁.Nonempty) (j : Fin d₂) :
    HasLaw (submatrixColMean J₁ j) (gaussianReal (submatrixColMean J₁ j X) 1) (obsLaw X) := by
  classical
  let B : Matrix (Fin d₂) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = j then 1 else 0
  have hB : Bᵀ * B = 1 := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [Matrix.mul_apply, B]
  have heval (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
      (rowIndVec J₁ * Y * B) 0 0 = submatrixColMean J₁ j Y := by
    simp [Matrix.mul_apply, rowIndVec, B, Finset.mul_sum, Finset.sum_ite_mem]
  simpa only [heval] using
    hasLaw_bilinear_obsLaw X (rowIndVec J₁) B (rowIndVec_mul_transpose J₁ hJ₁) hB

/-- For any fixed row subset $J_1$, the column statistics $(\bar{Y}_{J_1, j})_{j \in [d_2]}$ are
mutually independent under `obsLaw X`. -/
theorem iIndepFun_submatrixColMean (X : Matrix (Fin d₁) (Fin d₂) ℝ) (J₁ : Finset (Fin d₁)) :
    iIndepFun (fun j : Fin d₂ ↦ submatrixColMean J₁ j) (obsLaw X) :=
  (iIndepFun_cols_obsLaw X).comp (fun _ col ↦ (Real.sqrt (J₁.card : ℝ))⁻¹ * ∑ i ∈ J₁, col i)
    fun _ ↦ (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul _

/-- Normalized row mean along a column subset $J_2 \subseteq [d_2]$. -/
noncomputable def submatrixRowMean (i : Fin d₁) (J₂ : Finset (Fin d₂))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ := (Real.sqrt (J₂.card : ℝ))⁻¹ * ∑ j ∈ J₂, Y i j
lemma submatrixRowMean_def (i : Fin d₁) (J₂ : Finset (Fin d₂)) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixRowMean i J₂ Y = (Real.sqrt (J₂.card : ℝ))⁻¹ * ∑ j ∈ J₂, Y i j := (rfl)
@[simp, grind =] lemma submatrixRowMean_apply (i : Fin d₁) (J₂ : Finset (Fin d₂))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixRowMean i J₂ Y = (Real.sqrt (J₂.card : ℝ))⁻¹ * ∑ j ∈ J₂, Y i j := (rfl)
@[fun_prop] lemma measurable_submatrixRowMean (i : Fin d₁) (J₂ : Finset (Fin d₂)) :
    Measurable (submatrixRowMean i J₂) :=
  (Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).const_mul _
lemma submatrixRowMean_eq_submatrixColMean_transpose (i : Fin d₁) (J₂ : Finset (Fin d₂))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : submatrixRowMean i J₂ Y = submatrixColMean J₂ i Yᵀ := by simp

/-- For nonempty $J_2$, the row mean along $J_2$ is $\mathcal{N}(\text{mean}, 1)$ under
`obsLaw X`. -/
theorem hasLaw_submatrixRowMean (X : Matrix (Fin d₁) (Fin d₂) ℝ) (i : Fin d₁)
    {J₂ : Finset (Fin d₂)} (hJ₂ : J₂.Nonempty) :
    HasLaw (submatrixRowMean i J₂) (gaussianReal (submatrixRowMean i J₂ X) 1) (obsLaw X) :=
  (hasLaw_submatrixColMean Xᵀ hJ₂ i).comp
    ⟨measurable_transpose.aemeasurable, map_transpose_obsLaw X⟩

/-- For any fixed column subset $J_2$, the row statistics are mutually independent under
`obsLaw X`. -/
theorem iIndepFun_submatrixRowMean (X : Matrix (Fin d₁) (Fin d₂) ℝ) (J₂ : Finset (Fin d₂)) :
    iIndepFun (fun i : Fin d₁ ↦ submatrixRowMean i J₂) (obsLaw X) := by
  have hm : ∀ i : Fin d₁, Measurable (submatrixColMean J₂ i) := measurable_submatrixColMean J₂
  have hpi := (iIndepFun_submatrixColMean Xᵀ J₂).map_fun_eq_pi_map fun i ↦ (hm i).aemeasurable
  rw [← map_transpose_obsLaw, Measure.map_map (measurable_pi_iff.mpr hm) measurable_transpose]
    at hpi
  have hcomp : (fun ω : Matrix (Fin d₁) (Fin d₂) ℝ ↦ fun i ↦ submatrixColMean J₂ i ωᵀ) =
      fun ω i ↦ submatrixRowMean i J₂ ω := rfl
  have hmarg (i : Fin d₁) : ((obsLaw X).map Matrix.transpose).map (submatrixColMean J₂ i) =
      (obsLaw X).map (submatrixRowMean i J₂) := by
    rw [Measure.map_map (hm i) measurable_transpose]; rfl
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_submatrixRowMean i J₂).aemeasurable]
  simpa only [Function.comp_def, hcomp, hmarg] using hpi

/-- Normalized total sum statistic $t_{\mathrm{lin}}(Y) = (d_1 d_2)^{-1/2} \sum_{i,j} Y_{ij}$. -/
noncomputable def totalMeanStat (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  (Real.sqrt ((d₁ : ℝ) * d₂))⁻¹ * ∑ i, ∑ j, Y i j
lemma totalMeanStat_def (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    totalMeanStat Y = (Real.sqrt ((d₁ : ℝ) * d₂))⁻¹ * ∑ i, ∑ j, Y i j := (rfl)
@[simp, grind =] lemma totalMeanStat_apply (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    totalMeanStat Y = (Real.sqrt ((d₁ : ℝ) * d₂))⁻¹ * ∑ i, ∑ j, Y i j := (rfl)
lemma totalMeanStat_zero : totalMeanStat (0 : Matrix (Fin d₁) (Fin d₂) ℝ) = 0 := by simp
lemma totalMeanStat_transpose (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    totalMeanStat Yᵀ = totalMeanStat Y := by
  simp only [totalMeanStat_apply, Matrix.transpose_apply, mul_comm (d₂ : ℝ) (d₁ : ℝ)]; congr 1
  exact Finset.sum_comm

/-- Normalized submatrix linear statistic
$t_{\mathrm{lin}}(J_1; Y) = (|J_1| d_2)^{-1/2} \sum_{i \in J_1} \sum_j Y_{ij}$. -/
noncomputable def submatrixLinearStat (J₁ : Finset (Fin d₁)) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  (Real.sqrt ((J₁.card : ℝ) * d₂))⁻¹ * ∑ i ∈ J₁, ∑ j, Y i j
lemma submatrixLinearStat_def (J₁ : Finset (Fin d₁)) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixLinearStat J₁ Y = (Real.sqrt ((J₁.card : ℝ) * d₂))⁻¹ * ∑ i ∈ J₁, ∑ j, Y i j := (rfl)
@[simp, grind =] lemma submatrixLinearStat_apply (J₁ : Finset (Fin d₁))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixLinearStat J₁ Y = (Real.sqrt ((J₁.card : ℝ) * d₂))⁻¹ * ∑ i ∈ J₁, ∑ j, Y i j := (rfl)
lemma submatrixLinearStat_zero (J₁ : Finset (Fin d₁)) :
    submatrixLinearStat J₁ (0 : Matrix (Fin d₁) (Fin d₂) ℝ) = 0 := by simp
lemma submatrixLinearStat_univ (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixLinearStat Finset.univ Y = totalMeanStat Y := by simp
lemma submatrixLinearStat_eq_sum_submatrixColMean (J₁ : Finset (Fin d₁))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixLinearStat J₁ Y = (Real.sqrt (d₂ : ℝ))⁻¹ * ∑ j, submatrixColMean J₁ j Y := by
  simp only [submatrixLinearStat_apply, submatrixColMean_apply]
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
    Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev]

/-- For nonempty $J_1$ and $d_2 \ge 1$, `submatrixLinearStat J₁` is $\mathcal{N}(\text{mean}, 1)$
under `obsLaw X`. -/
theorem hasLaw_submatrixLinearStat (X : Matrix (Fin d₁) (Fin d₂) ℝ) {J₁ : Finset (Fin d₁)}
    (hJ₁ : J₁.Nonempty) (hd₂ : 1 ≤ d₂) :
    HasLaw (submatrixLinearStat J₁) (gaussianReal (submatrixLinearStat J₁ X) 1) (obsLaw X) := by
  classical
  let B : Matrix (Fin d₂) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt (d₂ : ℝ))⁻¹
  have hB : Bᵀ * B = 1 := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    simp [Matrix.mul_apply, B, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d₂),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : d₂ ≠ 0) : (d₂ : ℝ) ≠ 0)]
  have heval (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
      (rowIndVec J₁ * Y * B) 0 0 = submatrixLinearStat J₁ Y := by
    simp only [Matrix.mul_apply, rowIndVec, Matrix.of_apply, B, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← Finset.sum_mul,
      submatrixLinearStat_apply]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev, Finset.sum_comm]; ring
  simpa only [heval] using
    hasLaw_bilinear_obsLaw X (rowIndVec J₁) B (rowIndVec_mul_transpose J₁ hJ₁) hB

/-- For $d_1, d_2 \ge 1$, `totalMeanStat` has law $\mathcal{N}(\text{mean}, 1)$ under `obsLaw X`.
-/
theorem hasLaw_totalMeanStat (X : Matrix (Fin d₁) (Fin d₂) ℝ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    HasLaw totalMeanStat (gaussianReal (totalMeanStat X) 1) (obsLaw X) := by
  simpa [funext submatrixLinearStat_univ] using hasLaw_submatrixLinearStat X
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd₁)) hd₂

end MatrixNormal

/-! ### Appendix C Combinatorial, Binomial, and Logarithmic Inequalities -/
section CombinatoricsAndLogs

/-- Lower bound $(d / s)^s \le \binom{d}{s}$ for $s \le d$. -/
theorem pow_div_le_choose {d s : ℕ} (hsd : s ≤ d) : ((d : ℝ) / s) ^ s ≤ (d.choose s : ℝ) := by
  have h1 : (d.descFactorial s : ℝ) = s.factorial * d.choose s := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose d s
  have h2 : (d.descFactorial s : ℝ) = ∏ k ∈ Finset.range s, ((d - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_prod_range d s
  have h3 : (s.factorial : ℝ) = ∏ k ∈ Finset.range s, ((s - k : ℕ) : ℝ) := by
    rw [← Nat.descFactorial_self s]; exact_mod_cast Nat.descFactorial_eq_prod_range s s
  rw [show (d.choose s : ℝ) = ∏ k ∈ Finset.range s, ((d - k : ℕ) : ℝ) / ((s - k : ℕ) : ℝ) by
      rw [Finset.prod_div_distrib, ← h2, ← h3,
        eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos s).ne')]; linarith,
    show ((d : ℝ) / s) ^ s = ∏ _ ∈ Finset.range s, ((d : ℝ) / s) by
      rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk))
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)), Nat.cast_sub (hk.le.trans hsd), Nat.cast_sub hk.le]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsd : (s : ℝ) ≤ d) (Nat.cast_nonneg k)]

/-- Upper bound $\binom{d}{s} \le (e d / s)^s$. -/
theorem choose_le_exp_mul_div_pow (d s : ℕ) : (d.choose s : ℝ) ≤ (Real.exp 1 * d / s) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs; · simp
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1 : (d.choose s : ℝ) ≤ (d : ℝ) ^ s / (Nat.factorial s : ℝ) := Nat.choose_le_pow_div s d
  have h2 : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ (Real.exp 1) ^ s := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
  calc (d.choose s : ℝ) ≤ ((d : ℝ) / s) ^ s * ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) :=
      h1.trans_eq (by rw [div_pow]; field_simp [hs0.ne'])
    _ ≤ ((d : ℝ) / s) ^ s * (Real.exp 1) ^ s := by gcongr
    _ = (Real.exp 1 * d / s) ^ s := by rw [← mul_pow]; congr 1; ring

lemma mul_log_div_le_log_choose {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    (s : ℝ) * Real.log ((d : ℝ) / s) ≤ Real.log (d.choose s : ℝ) := by
  have : (0 : ℝ) < s := Nat.cast_pos.mpr hs; have : (0 : ℝ) < d := Nat.cast_pos.mpr (hs.trans hsd)
  simpa [Real.log_pow] using Real.log_le_log (by positivity) (pow_div_le_choose hsd)
lemma log_choose_le_mul_log_exp_mul_div {d s : ℕ} (hsd : s ≤ d) :
    Real.log (d.choose s : ℝ) ≤ (s : ℝ) * Real.log (Real.exp 1 * d / s) := by
  simpa [Real.log_pow] using
    Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hsd)) (choose_le_exp_mul_div_pow d s)
lemma one_add_mul_log_div_le_log_exp_mul_choose {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    1 + (s : ℝ) * Real.log ((d : ℝ) / s) ≤ Real.log (Real.exp 1 * (d.choose s : ℝ)) := by
  rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (Nat.choose_pos hsd)).ne', Real.log_exp]
  linarith [mul_log_div_le_log_choose hs hsd]
lemma log_exp_mul_choose_le {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    Real.log (Real.exp 1 * (d.choose s : ℝ)) ≤ 1 + (s : ℝ) * (1 + Real.log ((d : ℝ) / s)) := by
  have : (0 : ℝ) < s := Nat.cast_pos.mpr hs; have : (0 : ℝ) < d := Nat.cast_pos.mpr (hs.trans hsd)
  rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (Nat.choose_pos hsd)).ne', Real.log_exp]
  have h1 := log_choose_le_mul_log_exp_mul_div hsd
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1
  linarith
lemma exp_one_mul_log_le {x : ℝ} (hx : 0 < x) : Real.exp 1 * Real.log x ≤ x := by
  have he := Real.exp_pos 1; have h := Real.log_le_sub_one_of_pos (div_pos hx he)
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at h; exact (le_div_iff₀' he).mp (by linarith)

/-- For all $x, y > 1$, either $e \log y \le x$ or $e \log x \le y$. -/
theorem lem_two_six (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    Real.exp 1 * Real.log y ≤ x ∨ Real.exp 1 * Real.log x ≤ y := by
  rcases le_total x y with hxy | hyx
  · exact Or.inr ((exp_one_mul_log_le (zero_lt_one.trans hx)).trans hxy)
  · exact Or.inl ((exp_one_mul_log_le (zero_lt_one.trans hy)).trans hyx)

/-- Pointwise upper bound on $\mathbb{P}(X = k)$ for $X \sim \mathrm{Bin}(n, p)$ when
$p \le 1/2$ and $1 \le k \le n$. -/
theorem prob_binomial_eq_le {n k : ℕ} {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : (binomial n p).real {k} ≤
      (2 * Real.exp 1 * n * p / k) ^ k * Real.exp (-(n : ℝ) * p) := by
  rw [binomial_real_singleton]
  have hp0 : (0 : ℝ) ≤ p := p.2.1; have h1p0 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hpow : 1 ≤ 2 ^ k * (1 - (p : ℝ)) ^ k := by
    simpa [← mul_pow] using one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (1 - p))
  have h1pk : (1 - (p : ℝ)) ^ (n - k) ≤ 2 ^ k * (1 - (p : ℝ)) ^ n := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hpow (pow_nonneg h1p0 (n - k))).trans_eq
      (by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hkn])
  have h1pn : (1 - (p : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) * p) := by
    simpa [← Real.exp_nat_mul, mul_neg] using
      pow_le_pow_left₀ h1p0 (Real.one_sub_le_exp_neg (p : ℝ)) n
  have hchoose := choose_le_exp_mul_div_pow n k; have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  calc (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
      ≤ (Real.exp 1 * n / k) ^ k * (p : ℝ) ^ k * (2 ^ k * Real.exp (-(n : ℝ) * p)) := by
        gcongr; exact h1pk.trans (mul_le_mul_of_nonneg_left h1pn (by positivity))
    _ = (2 * Real.exp 1 * n * p / k) ^ k * Real.exp (-(n : ℝ) * p) := by
        rw [mul_assoc ((Real.exp 1 * n / k) ^ k), ← mul_assoc ((p : ℝ) ^ k), ← mul_pow,
          ← mul_assoc, ← mul_pow]
        congr 2; field_simp [hk0.ne']

lemma prob_eq_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n k : ℕ} {p : unitInterval} (hX : HasLaw X (binomial n p) P)
    (hp : (p : ℝ) ≤ 1 / 2) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P.real {ω | X ω = k} ≤ (2 * Real.exp 1 * n * p / k) ^ k * Real.exp (-(n : ℝ) * p) := by
  rw [hX.measureReal_eq (measurableSet_singleton k)]; exact prob_binomial_eq_le hp hk1 hkn

/-- If $x \mapsto x^{-1} \log f(x)$ is antitone on $S \subseteq (0, \infty)$ for a positive
function $f$, then $x \mapsto x^{-1} \log(1 + f(x))$ is also antitone on $S$. -/
theorem antitoneOn_div_log_one_add {f : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    (hf : ∀ x ∈ S, 0 < f x) (hant : AntitoneOn (fun x ↦ Real.log (f x) / x) S) :
    AntitoneOn (fun x ↦ Real.log (1 + f x) / x) S := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hS hx; have hy0 : 0 < y := hS hy
  have hfx : 0 < f x := hf x hx; have hfy : 0 < f y := hf y hy
  have h1fx : 0 < 1 + f x := by linarith
  have hr : 1 ≤ y / x := (one_le_div hx0).mpr hxy
  have hfy_le : f y ≤ f x ^ (y / x) := by
    have hm := mul_le_mul_of_nonneg_left (hant hx hy hxy) hy0.le
    rw [mul_div_cancel₀ _ hy0.ne'] at hm
    have hlog : Real.log (f y) ≤ (y / x) * Real.log (f x) := by
      simpa [div_mul_eq_mul_div, mul_div_assoc] using hm
    rw [← Real.log_rpow hfx] at hlog
    exact (Real.log_le_log_iff hfy (Real.rpow_pos_of_pos hfx _)).mp hlog
  have hrpow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 + f x) :
      (u / (1 + f x)) ^ (y / x) ≤ u / (1 + f x) :=
    Real.rpow_le_self_of_le_one (by positivity) (div_le_one_of_le₀ hu1 h1fx.le) hr
  have hsum : (1 + f x ^ (y / x)) / (1 + f x) ^ (y / x) ≤ 1 := by
    rw [add_div, ← Real.div_rpow hfx.le h1fx.le, show (1 : ℝ) / (1 + f x) ^ (y / x) =
      (1 / (1 + f x)) ^ (y / x) by rw [Real.div_rpow zero_le_one h1fx.le, Real.one_rpow]]
    linarith [hrpow zero_le_one (by linarith), hrpow hfx.le (by linarith),
      show 1 / (1 + f x) + f x / (1 + f x) = 1 by rw [← add_div, div_self h1fx.ne']]
  have hlog_le : Real.log (1 + f y) ≤ (y / x) * Real.log (1 + f x) := by
    rw [← Real.log_rpow h1fx]
    exact Real.log_le_log (by linarith) ((by linarith : 1 + f y ≤ 1 + f x ^ (y / x)).trans
      ((div_le_one (Real.rpow_pos_of_pos h1fx _)).mp hsum))
  have hmul := mul_le_mul_of_nonneg_right hlog_le hx0.le
  rw [mul_right_comm (y / x), div_mul_cancel₀ _ hx0.ne', mul_comm y] at hmul
  rwa [div_le_div_iff₀ hy0 hx0]

/-- If $x \mapsto x^{-1} \log f(x)$ is strictly decreasing on $S \subseteq (0, \infty)$ for a
positive function $f$, then $x \mapsto x^{-1} \log(1 + f(x))$ is also strictly decreasing on $S$. -/
theorem strictAntiOn_div_log_one_add {f : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    (hf : ∀ x ∈ S, 0 < f x) (hant : StrictAntiOn (fun x ↦ Real.log (f x) / x) S) :
    StrictAntiOn (fun x ↦ Real.log (1 + f x) / x) S := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hS hx; have hy0 : 0 < y := hS hy
  have hfx : 0 < f x := hf x hx; have hfy : 0 < f y := hf y hy
  have h1fx : 0 < 1 + f x := by linarith
  have hr : 1 < y / x := (one_lt_div hx0).mpr hxy
  have hfy_lt : f y < f x ^ (y / x) := by
    have hm := mul_lt_mul_of_pos_left (hant hx hy hxy) hy0
    rw [mul_div_cancel₀ _ hy0.ne'] at hm
    have hlog : Real.log (f y) < (y / x) * Real.log (f x) := by
      simpa [div_mul_eq_mul_div, mul_div_assoc] using hm
    rw [← Real.log_rpow hfx] at hlog
    exact (Real.log_lt_log_iff hfy (Real.rpow_pos_of_pos hfx _)).mp hlog
  have hrpow {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 + f x) :
      (u / (1 + f x)) ^ (y / x) < u / (1 + f x) :=
    Real.rpow_lt_self_of_lt_one (div_pos hu0 h1fx) ((div_lt_one h1fx).mpr hu1) hr
  have hsum : (1 + f x ^ (y / x)) / (1 + f x) ^ (y / x) < 1 := by
    rw [add_div, ← Real.div_rpow hfx.le h1fx.le, show (1 : ℝ) / (1 + f x) ^ (y / x) =
      (1 / (1 + f x)) ^ (y / x) by rw [Real.div_rpow zero_le_one h1fx.le, Real.one_rpow]]
    linarith [hrpow zero_lt_one (by linarith), hrpow hfx (by linarith),
      show 1 / (1 + f x) + f x / (1 + f x) = 1 by rw [← add_div, div_self h1fx.ne']]
  have hlog_lt : Real.log (1 + f y) < (y / x) * Real.log (1 + f x) := by
    rw [← Real.log_rpow h1fx]
    exact Real.log_lt_log (by linarith) ((by linarith : 1 + f y < 1 + f x ^ (y / x)).trans
      ((div_lt_one (Real.rpow_pos_of_pos h1fx _)).mp hsum))
  have hmul := mul_lt_mul_of_pos_right hlog_lt hx0
  rw [mul_right_comm (y / x), div_mul_cancel₀ _ hx0.ne', mul_comm y] at hmul
  rwa [div_lt_div_iff₀ hy0 hx0]

private lemma div_log_strictMonoOn_Ici :
    StrictMonoOn (fun t : ℝ ↦ t / Real.log t) (Set.Ici (Real.exp 1)) := by
  intro a ha b hb hab
  have ha0 := (Real.exp_pos 1).trans_le ha; have hb0 := (Real.exp_pos 1).trans_le hb
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlb : 1 < Real.log b := by simpa using Real.log_lt_log (Real.exp_pos 1) (ha.trans_lt hab)
  have hr1 : 1 < b / a := (one_lt_div ha0).mpr hab; have hr0 : 0 < b / a := div_pos hb0 ha0
  have hlogr := Real.log_lt_sub_one_of_pos hr0 hr1.ne'
  have hstep : Real.log b < (b / a) * Real.log a := by
    conv_lhs => rw [← mul_div_cancel₀ b ha0.ne', Real.log_mul ha0.ne' hr0.ne']
    linarith [le_mul_of_one_le_right (sub_nonneg.mpr hr1.le) hla]
  rw [div_lt_div_iff₀ (zero_lt_one.trans_le hla) (zero_lt_one.trans hlb)]
  have hm := mul_lt_mul_of_pos_left hstep ha0; rwa [← mul_assoc, mul_div_cancel₀ b ha0.ne'] at hm

private lemma mul_log_gt_exp {y : ℝ} (hy : Real.exp 1 < y) :
    0 < y ∧ 1 < Real.log y ∧ Real.exp 1 < y * Real.log y ∧
      Real.log (y * Real.log y) = Real.log y + Real.log (Real.log y) := by
  have hly : 1 < Real.log y := by simpa using Real.log_lt_log (Real.exp_pos 1) hy
  have hy0 : 0 < y := lt_trans (Real.exp_pos 1) hy
  exact ⟨hy0, hly, lt_of_lt_of_le hy (le_mul_of_one_le_right hy0.le hly.le),
    Real.log_mul hy0.ne' (zero_lt_one.trans hly).ne'⟩

/-- If $x, y > e$ satisfy $x / \log x \le y / 2$, then $x \le y \log y$. -/
theorem le_mul_log_of_div_log_le {x y : ℝ} (hx : Real.exp 1 < x) (hy : Real.exp 1 < y)
    (h : x / Real.log x ≤ y / 2) : x ≤ y * Real.log y := by
  by_contra hlt; push Not at hlt; obtain ⟨hy0, hly, hyly, hlog_eq⟩ := mul_log_gt_exp hy
  have hmono := div_log_strictMonoOn_Ici hyly.le hx.le hlt
  have hlog_ly : Real.log (Real.log y) < Real.log y :=
    (Real.log_lt_sub_one_of_pos (zero_lt_one.trans hly) hly.ne').trans (by linarith)
  have hmid : y / 2 < y * Real.log y / Real.log (y * Real.log y) := by
    rw [hlog_eq, div_lt_div_iff₀ (by norm_num) (by linarith [Real.log_pos hly])]; nlinarith
  linarith

/-- If $x, y > e$ satisfy $y \le x / \log x$, then $y \log y \le x$. -/
theorem mul_log_le_of_le_div_log {x y : ℝ} (hx : Real.exp 1 < x) (hy : Real.exp 1 < y)
    (h : y ≤ x / Real.log x) : y * Real.log y ≤ x := by
  by_contra hlt; push Not at hlt; obtain ⟨hy0, hly, hyly, hlog_eq⟩ := mul_log_gt_exp hy
  have hmono := div_log_strictMonoOn_Ici hx.le hyly.le hlt
  have hlly : 0 < Real.log (Real.log y) := Real.log_pos hly
  have hmid : y * Real.log y / Real.log (y * Real.log y) < y := by
    rw [hlog_eq, div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- Concavity bound $c \log(1 + x) \le \log(1 + c x)$ for $x \ge 0$ and $c \in [0, 1]$. -/
theorem mul_log_one_add_le_log_one_add_mul {x c : ℝ} (hx : 0 ≤ x)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : c * Real.log (1 + x) ≤ Real.log (1 + c * x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + x)) (sub_nonneg.mpr hc1) hc0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  rwa [show (1 - c) * 1 + c * (1 + x) = 1 + c * x by ring] at h

/-- Sublinear scaling bound $\log(1 + C x) \le C \log(1 + x)$ for $x \ge 0$ and $C \ge 1$. -/
theorem log_one_add_mul_le_mul_log_one_add {x C : ℝ} (hx : 0 ≤ x) (hC : 1 ≤ C) :
    Real.log (1 + C * x) ≤ C * Real.log (1 + x) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := mul_log_one_add_le_log_one_add_mul (x := C * x) (c := C⁻¹)
    (mul_nonneg hC0.le hx) (inv_nonneg.mpr hC0.le) (inv_le_one_of_one_le₀ hC)
  rw [← mul_assoc, inv_mul_cancel₀ hC0.ne', one_mul] at h
  simpa [← mul_assoc, mul_inv_cancel₀ hC0.ne'] using mul_le_mul_of_nonneg_left h hC0.le

end CombinatoricsAndLogs

/-! ### Detection Boundary Rate Definitions and Relations -/
section Rates

/-- Bonferroni truncated $\chi^2$ rate component $\psi(s_1, s_2, d_1, d_2)$. -/
noncomputable def psi (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁))
lemma psi_def (s₁ s₂ d₁ d₂ : ℕ) : psi s₁ s₂ d₁ d₂ = (s₁ : ℝ)⁻¹ *
    Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)) := (rfl)
/-- Dense linear / truncated $\chi^2$ rate component $\phi(s_1, s_2, d_1, d_2)$. -/
noncomputable def phi (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
lemma phi_def (s₁ s₂ d₁ d₂ : ℕ) : phi s₁ s₂ d₁ d₂ =
    (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := (rfl)
/-- Bonferroni linear correction $\beta(s_1, s_2, d_1, d_2)$ in upper-bound test selection. -/
noncomputable def beta (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  if 1 < (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) then
    ((s₁ : ℝ) * s₂)⁻¹ * Real.log (d₂.choose s₂) else 0
lemma beta_def (s₁ s₂ d₁ d₂ : ℕ) : beta s₁ s₂ d₁ d₂ =
    if 1 < (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) then
      ((s₁ : ℝ) * s₂)⁻¹ * Real.log (d₂.choose s₂) else 0 := (rfl)
/-- Sharp minimax squared separation rate $(\psi_{12} + \psi_{21}) \land \phi_{12} \land
\phi_{21}$. -/
noncomputable def mainRate (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁))
lemma mainRate_def (s₁ s₂ d₁ d₂ : ℕ) : mainRate s₁ s₂ d₁ d₂ =
    min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) := (rfl)
/-- Upper-bound rate $(\psi_{12} + \beta_{21}) \land (\psi_{21} + \beta_{12}) \land \phi_{12}
\land \phi_{21}$. -/
noncomputable def ubRate (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  min (min (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂))
    (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁))
lemma ubRate_def (s₁ s₂ d₁ d₂ : ℕ) : ubRate s₁ s₂ d₁ d₂ =
    min (min (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂))
      (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) := (rfl)
/-- Asymptotic simplification $\tilde{\psi}(s_1, s_2, d_1, d_2)$. -/
noncomputable def psiAsymp (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  (s₁ : ℝ)⁻¹ * Real.log (1 + ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) * Real.log ((d₁ : ℝ) / s₁))
lemma psiAsymp_def (s₁ s₂ d₁ d₂ : ℕ) : psiAsymp s₁ s₂ d₁ d₂ = (s₁ : ℝ)⁻¹ *
    Real.log (1 + ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) * Real.log ((d₁ : ℝ) / s₁)) := (rfl)
/-- Asymptotic simplification $\tilde{\beta}(s_1, s_2, d_1, d_2)$. -/
noncomputable def betaAsymp (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  if 1 < ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂) then
    (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) else 0
lemma betaAsymp_def (s₁ s₂ d₁ d₂ : ℕ) : betaAsymp s₁ s₂ d₁ d₂ =
    if 1 < ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂) then
      (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) else 0 := (rfl)
/-- Cutoff variant of $\phi$ taking value $\top$ when $d_1 / s_1^2 > C$. -/
noncomputable def phiCutoff (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : WithTop ℝ :=
  if (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ C then ↑(phi s₁ s₂ d₁ d₂) else ⊤
lemma phiCutoff_def (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : phiCutoff C s₁ s₂ d₁ d₂ =
    if (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ C then ↑(phi s₁ s₂ d₁ d₂) else ⊤ := (rfl)

lemma mainRate_swap (s₁ s₂ d₁ d₂ : ℕ) : mainRate s₂ s₁ d₂ d₁ = mainRate s₁ s₂ d₁ d₂ := by
  simp only [mainRate_def, add_comm (psi s₂ s₁ d₂ d₁), min_comm (phi s₂ s₁ d₂ d₁)]
lemma ubRate_swap (s₁ s₂ d₁ d₂ : ℕ) : ubRate s₂ s₁ d₂ d₁ = ubRate s₁ s₂ d₁ d₂ := by
  simp only [ubRate_def, min_comm (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂), min_comm (phi s₂ s₁ d₂ d₁)]

private lemma log_choose_nonneg (d s : ℕ) : 0 ≤ Real.log (d.choose s : ℝ) := by
  rcases eq_or_ne (d.choose s) 0 with h0 | hne; · simp [h0]
  exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hne)
private lemma log_exp_mul_choose_nonneg (d s : ℕ) : 0 ≤ Real.log (Real.exp 1 * d.choose s) := by
  rcases eq_or_ne (d.choose s) 0 with h0 | hne; · simp [h0]
  exact (Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) (le_mul_of_one_le_right
    (Real.exp_pos 1).le (by exact_mod_cast Nat.pos_of_ne_zero hne)))).le
lemma psi_nonneg (s₁ s₂ d₁ d₂ : ℕ) : 0 ≤ psi s₁ s₂ d₁ d₂ := by
  rw [psi_def]; refine mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right ?_))
  exact mul_nonneg (by positivity) (log_exp_mul_choose_nonneg d₁ s₁)
lemma phi_nonneg (s₁ s₂ d₁ d₂ : ℕ) : 0 ≤ phi s₁ s₂ d₁ d₂ :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
lemma beta_nonneg (s₁ s₂ d₁ d₂ : ℕ) : 0 ≤ beta s₁ s₂ d₁ d₂ := by
  rw [beta_def]; split_ifs; exacts [mul_nonneg (by positivity) (log_choose_nonneg d₂ s₂), le_rfl]
lemma mainRate_nonneg (s₁ s₂ d₁ d₂ : ℕ) : 0 ≤ mainRate s₁ s₂ d₁ d₂ :=
  le_min (add_nonneg (psi_nonneg _ _ _ _) (psi_nonneg _ _ _ _))
    (le_min (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _))
lemma ubRate_nonneg (s₁ s₂ d₁ d₂ : ℕ) : 0 ≤ ubRate s₁ s₂ d₁ d₂ :=
  le_min (le_min (add_nonneg (psi_nonneg _ _ _ _) (beta_nonneg _ _ _ _))
    (add_nonneg (psi_nonneg _ _ _ _) (beta_nonneg _ _ _ _)))
    (le_min (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _))
lemma psiAsymp_nonneg {s₁ s₂ d₁ d₂ : ℕ} (hsd : s₁ ≤ d₁) : 0 ≤ psiAsymp s₁ s₂ d₁ d₂ := by
  rw [psiAsymp_def]; rcases Nat.eq_zero_or_pos s₁ with rfl | hs; · simp
  have hlog := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr hsd))
  exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
lemma betaAsymp_nonneg {s₁ s₂ d₁ d₂ : ℕ} (hsd : s₂ ≤ d₂) : 0 ≤ betaAsymp s₁ s₂ d₁ d₂ := by
  rw [betaAsymp_def]; split_ifs
  · rcases Nat.eq_zero_or_pos s₂ with rfl | hs; · simp
    exact mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr hsd)))
  · exact le_rfl

lemma psi_mono_d₁ {s₁ s₂ d₁ d₁' d₂ : ℕ} (h : d₁ ≤ d₁') : psi s₁ s₂ d₁ d₂ ≤ psi s₁ s₂ d₁' d₂ := by
  have hlog0 := log_exp_mul_choose_nonneg d₁ s₁
  have hlog : Real.log (Real.exp 1 * d₁.choose s₁) ≤ Real.log (Real.exp 1 * d₁'.choose s₁) := by
    rcases eq_or_ne (d₁.choose s₁) 0 with h0 | hne
    · simpa [h0] using log_exp_mul_choose_nonneg d₁' s₁
    · exact Real.log_le_log (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose s₁ h))
          (Real.exp_pos 1).le)
  rw [psi_def, psi_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) (by positivity)
lemma psi_mono_d₂ {s₁ s₂ d₁ d₂ d₂' : ℕ} (h : d₂ ≤ d₂') : psi s₁ s₂ d₁ d₂ ≤ psi s₁ s₂ d₁ d₂' := by
  have hlog := log_exp_mul_choose_nonneg d₁ s₁
  rw [psi_def, psi_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) (by positivity)
lemma phi_mono_d₁ {s₁ s₂ d₁ d₁' d₂ : ℕ} (h : d₁ ≤ d₁') : phi s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁' d₂ := by
  have hlog : 0 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [phi_def, phi_def]; gcongr
lemma phi_mono_d₂ {s₁ s₂ d₁ d₂ d₂' : ℕ} (h : d₂ ≤ d₂') : phi s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂' := by
  have h1 : 0 < 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  rw [phi_def, phi_def]; gcongr
lemma beta_mono_d₁ {s₁ s₂ d₁ d₁' d₂ : ℕ} (h : d₁ ≤ d₁') :
    beta s₁ s₂ d₁ d₂ ≤ beta s₁ s₂ d₁' d₂ := by
  rw [beta_def, beta_def]; split_ifs with ha hb hb
  · exact le_rfl
  · exfalso; apply hb; exact lt_of_lt_of_le ha (by
      have := log_exp_mul_choose_nonneg d₂ s₂; gcongr)
  · exact mul_nonneg (by positivity) (log_choose_nonneg d₂ s₂)
  · exact le_rfl
lemma div_log_one_add_le_psi {s₁ s₂ d₁ d₂ : ℕ} (hsd : s₁ ≤ d₁) :
    (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ psi s₁ s₂ d₁ d₂ := by
  have hlog : 1 ≤ Real.log (Real.exp 1 * (d₁.choose s₁ : ℝ)) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le
      (by exact_mod_cast Nat.choose_pos hsd))
  rw [psi_def]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hlog (div_nonneg (Nat.cast_nonneg d₂) (sq_nonneg (s₂ : ℝ)))]

/-- Lower bound $\tilde{\psi}(s_1, s_2, d_1, d_2) \le \psi(s_1, s_2, d_1, d_2)$ for
$1 \le s_1 \le d_1$. -/
theorem psiAsymp_le_psi {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hsd : s₁ ≤ d₁) :
    psiAsymp s₁ s₂ d₁ d₂ ≤ psi s₁ s₂ d₁ d₂ := by
  rw [psiAsymp_def, psi_def]
  have hlog := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hs₁)).mpr (Nat.cast_le.mpr hsd))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
  have h0 : 0 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left (one_add_mul_log_div_le_log_exp_mul_choose hs₁ hsd) h0
  nlinarith [show (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁)) =
    (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) by ring]

private lemma exp_mul_le_nat_cast {s d : ℕ} (hs : 1 ≤ s) (he : Real.exp 1 * s ≤ d) :
    (0 : ℝ) < s ∧ s ≤ d ∧ 1 ≤ Real.log ((d : ℝ) / s) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsd : s ≤ d := by
    exact_mod_cast (by nlinarith [Real.one_lt_exp_iff.mpr one_pos] : (s : ℝ) < d).le
  exact ⟨hs0, hsd, by simpa using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hs0).mpr he)⟩

/-- Upper equivalence $\psi(s_1, s_2, d_1, d_2) \le 3 \tilde{\psi}(s_1, s_2, d_1, d_2)$ when
$1 \le s_1$ and $e s_1 \le d_1$. -/
theorem psi_le_three_mul_psiAsymp {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (he : Real.exp 1 * s₁ ≤ d₁) :
    psi s₁ s₂ d₁ d₂ ≤ 3 * psiAsymp s₁ s₂ d₁ d₂ := by
  obtain ⟨hs₁0, hsd, hlog1⟩ := exp_mul_le_nat_cast hs₁ he
  have hs₁1 : (1 : ℝ) ≤ s₁ := by exact_mod_cast hs₁
  have hbd : Real.log (Real.exp 1 * d₁.choose s₁) ≤
      3 * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁)) := by nlinarith [log_exp_mul_choose_le hs₁ hsd]
  have hlog := log_exp_mul_choose_nonneg d₁ s₁
  have hm := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
  have heq : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * (3 * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁))) =
      3 * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by ring
  have hle := mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
    (by linarith : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) ≤
      1 + 3 * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)))).trans
    (log_one_add_mul_le_mul_log_one_add (C := 3) (mul_nonneg (by positivity) (by linarith))
      (by norm_num))) (inv_nonneg.mpr hs₁0.le)
  rw [psi_def, psiAsymp_def]; linarith

/-- Lower bound $\tilde{\beta}(s_1, s_2, d_1, d_2) \le \beta(s_1, s_2, d_1, d_2)$ for
$1 \le s_2 \le d_2$. -/
theorem betaAsymp_le_beta {s₁ s₂ d₁ d₂ : ℕ} (hs₂ : 1 ≤ s₂) (hsd : s₂ ≤ d₂) :
    betaAsymp s₁ s₂ d₁ d₂ ≤ beta s₁ s₂ d₁ d₂ := by
  rw [betaAsymp_def, beta_def]; have hs₂0 : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  split_ifs with ha hb hb
  · rw [show (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) = ((s₁ : ℝ) * s₂)⁻¹ *
      ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) by rw [mul_inv]; field_simp [hs₂0.ne']]
    exact mul_le_mul_of_nonneg_left (mul_log_div_le_log_choose hs₂ hsd) (by positivity)
  · exfalso; have h0 : 0 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left (one_add_mul_log_div_le_log_exp_mul_choose hs₂ hsd) h0
    nlinarith [show (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) =
      (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) by ring]
  · exact (beta_nonneg s₁ s₂ d₁ d₂).trans_eq (by simp [beta_def, hb])
  · exact le_rfl

lemma beta_le_two_mul_inv_log {s₁ s₂ d₁ d₂ : ℕ} (hs₂ : 1 ≤ s₂) (he : Real.exp 1 * s₂ ≤ d₂) :
    beta s₁ s₂ d₁ d₂ ≤ 2 * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
  obtain ⟨hs₂0, hsd, hlog1⟩ := exp_mul_le_nat_cast hs₂ he
  rw [beta_def]; split_ifs
  · have h1 := log_choose_le_mul_log_exp_mul_div hsd
    have hd₂0 : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hsd)
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1
    have hm := mul_le_mul_of_nonneg_left (by nlinarith :
      Real.log (d₂.choose s₂ : ℝ) ≤ 2 * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)))
      (by positivity : 0 ≤ ((s₁ : ℝ) * s₂)⁻¹)
    refine hm.trans_eq ?_; rw [mul_inv]; field_simp [hs₂0.ne']
  · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))

lemma beta_le_two_mul_betaAsymp_of_lt {s₁ s₂ d₁ d₂ : ℕ} (hs₂ : 1 ≤ s₂) (he : Real.exp 1 * s₂ ≤ d₂)
    (hlt : 1 < ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂)) :
    beta s₁ s₂ d₁ d₂ ≤ 2 * betaAsymp s₁ s₂ d₁ d₂ := by
  have h := beta_le_two_mul_inv_log (s₁ := s₁) (d₁ := d₁) hs₂ he
  rwa [betaAsymp_def, ite_eq_left hlt]

end Rates

end Papers.arxiv_2605_09569
