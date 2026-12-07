module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.BernoulliDesign

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Basic

/-!
# Experimental Design under Network Interference and Canonical Graph Examples

Formalizes network-interference exposure mappings, stacked `2n`-dimensional exposure indicators and
potential outcomes, marginal exposure probability and pairwise covariance matrices, the design
regularity structure `IsNetInterferenceDesign`, and the SUTVA and circle-network neighborhood
interference examples from Section 3.1 of Jinglong Zhao, *"Optimal Control Variates for Survey
Sampling and Causal Inference"* (`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- Section 3.1 design & assumptions: `netFirstIdx`, `netSecondIdx`, `unitOfNetIdx`,
  `HasKnownExposureMapping`, `HasExposureOutcomes`, `netObs`, `netATE`, `netYVec`, `netExpBool`,
  `netD`, `netProb₁`, `netProb₁_def`, `netProb₀`, `netProb₀_def`, `netPi₁`, `netPi₀`,
  `inv_netPi₁`, `inv_netPi₀`, `netPiMatrix`, `netOmega`, `IsNetInterferenceDesign`.
- Examples 4 & 5: `sutvaExposure`,
  `netOmega_sutvaExposure_blocks`, `isNetInterferenceDesign_sutva_bernoulliHalf`, `circleDist`,
  `circleAdj`, `circleExposure`, `circleDepNbhd`, `circleNetwork_bernoulliHalf_properties`,
  `exists_hasKnownExposureMapping_sutva_witness`, `exists_hasKnownExposureMapping_circle_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Section 3.1 (`main.tex:789–975`), Assumption 4 (`main.tex:812`),
  Assumption `1†` (`main.tex:862`), Example 4 (`main.tex:883`), and Example 5 (`main.tex:927`;
  Figure 1, `main.tex:904`).

## Formalization notes

- Assumption `1†` invokes Definition 1, formalized with reflexive symmetric neighborhoods and
  pairwise complement independence in `HasDependencyNeighborhoods`; see
  `Papers/arxiv_2608_15333/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2608_15333

/-! ### 1. Experimental Design under Network Interference (Section 3.1, Assumptions 4 & 1†) -/

/-- Embedding of unit `i : Fin n` into the first half `{0, ..., n - 1}` of `Fin (2 * n)`. -/
def netFirstIdx {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.1, by omega⟩

/-- Embedding of unit `i : Fin n` into the second half `{n, ..., 2n - 1}` of `Fin (2 * n)`. -/
def netSecondIdx {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨n + i.1, by omega⟩

/-- Underlying unit index in `Fin n` associated with a block index `k : Fin (2 * n)`. -/
def unitOfNetIdx {n : ℕ} (k : Fin (2 * n)) : Fin n :=
  if h : k.1 < n then ⟨k.1, h⟩ else ⟨k.1 - n, by omega⟩

@[simp, grind =] theorem val_netFirstIdx {n : ℕ} (i : Fin n) : (netFirstIdx i).1 = i.1 := by rfl
@[simp, grind =] theorem val_netSecondIdx {n : ℕ} (i : Fin n) : (netSecondIdx i).1 = n + i.1 := by
  rfl
theorem netFirstIdx_lt {n : ℕ} (i : Fin n) : (netFirstIdx i).1 < n := by exact i.2
theorem not_netSecondIdx_lt {n : ℕ} (i : Fin n) : ¬ (netSecondIdx i).1 < n := by
  simp only [val_netSecondIdx]; omega
@[simp] theorem netFirstIdx_inj {n : ℕ} {i j : Fin n} : netFirstIdx i = netFirstIdx j ↔ i = j := by
  exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), congrArg netFirstIdx⟩
@[simp] theorem netSecondIdx_inj {n : ℕ} {i j : Fin n} :
    netSecondIdx i = netSecondIdx j ↔ i = j := by
  exact ⟨fun h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; simp only [val_netSecondIdx] at hv; omega),
    congrArg netSecondIdx⟩
@[simp] theorem netFirstIdx_ne_netSecondIdx {n : ℕ} (i j : Fin n) :
    netFirstIdx i ≠ netSecondIdx j := by
  intro h; have hv := congrArg Fin.val h; simp only [val_netFirstIdx, val_netSecondIdx] at hv; omega
@[simp] theorem netSecondIdx_ne_netFirstIdx {n : ℕ} (i j : Fin n) :
    netSecondIdx i ≠ netFirstIdx j := by
  exact (netFirstIdx_ne_netSecondIdx j i).symm
@[simp] theorem unitOfNetIdx_netFirstIdx {n : ℕ} (i : Fin n) : unitOfNetIdx (netFirstIdx i) = i :=
  by simp [unitOfNetIdx]
@[simp] theorem unitOfNetIdx_netSecondIdx {n : ℕ} (i : Fin n) :
    unitOfNetIdx (netSecondIdx i) = i := by
  rw [unitOfNetIdx, dite_eq_right (not_netSecondIdx_lt i)]; ext; simp

/-- Every index in `Fin (2 * n)` lies in either the first `n`-block or the second `n`-block. -/
theorem fin_two_mul_cases {n : ℕ} (k : Fin (2 * n)) :
    (∃ i : Fin n, k = netFirstIdx i) ∨ (∃ i : Fin n, k = netSecondIdx i) := by
  by_cases h : k.1 < n
  · exact Or.inl ⟨⟨k.1, h⟩, rfl⟩
  · exact Or.inr ⟨⟨k.1 - n, by omega⟩, Fin.ext (by simp only [val_netSecondIdx]; omega)⟩

/-- Splitting a finite sum over `Fin (2 * n)` into sums over `netFirstIdx` and `netSecondIdx`. -/
theorem sum_fin_two_mul {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (2 * n) → M) :
    ∑ k : Fin (2 * n), g k =
      (∑ i : Fin n, g (netFirstIdx i)) + (∑ i : Fin n, g (netSecondIdx i)) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim netFirstIdx netSecondIdx
      invFun := fun k ↦ if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
      left_inv := by
        rintro (i | i)
        · simp
        · dsimp only [Sum.elim_inr]; rw [dite_eq_right (not_netSecondIdx_lt i)]; congr 1; ext; simp
      right_inv := fun k ↦ by
        by_cases h : k.1 < n
        · simp [h, netFirstIdx]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; simp only [val_netSecondIdx]; omega }
  exact (Fintype.sum_equiv e (fun x ↦ g (e x)) g fun _ ↦ rfl).symm.trans
    (Fintype.sum_sum_type fun x ↦ g (e x))

/-- Block decomposition of `dotProduct` on `Fin (2 * n)`. -/
theorem dotProduct_fin_two_mul {n : ℕ} (u v : Fin (2 * n) → ℝ) :
    dotProduct u v =
      dotProduct (fun i ↦ u (netFirstIdx i)) (fun i ↦ v (netFirstIdx i)) +
        dotProduct (fun i ↦ u (netSecondIdx i)) (fun i ↦ v (netSecondIdx i)) := by
  exact sum_fin_two_mul fun k ↦ u k * v k

section ExposureDesign

variable {n : ℕ} {Δ : Fin n → Type*}

/-- Known exposure mapping condition: `Yfull i w` depends on `w` only through `f i w`. -/
def HasKnownExposureMapping (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) : Prop :=
  ∀ (i : Fin n) (w w' : Fin n → Bool), f i w = f i w' → Yfull i w = Yfull i w'
theorem hasKnownExposureMapping_def (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) :
    HasKnownExposureMapping f Yfull =
      (∀ (i : Fin n) (w w' : Fin n → Bool), f i w = f i w' → Yfull i w = Yfull i w') := by rfl
@[simp] theorem hasKnownExposureMapping_iff (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) :
    HasKnownExposureMapping f Yfull ↔
      ∀ (i : Fin n) (w w' : Fin n → Bool), f i w = f i w' → Yfull i w = Yfull i w' := by
  exact Iff.rfl

/-- Consistency of `Yfull` with reduced potential outcomes `Y₁, Y₀` at target exposures `d₁, d₀`. -/
def HasExposureOutcomes (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (d₁ d₀ : ∀ i, Δ i) (Y₁ Y₀ : Fin n → ℝ) : Prop :=
  (∀ (i : Fin n) (w : Fin n → Bool), f i w = d₁ i → Yfull i w = Y₁ i) ∧
    (∀ (i : Fin n) (w : Fin n → Bool), f i w = d₀ i → Yfull i w = Y₀ i)
theorem hasExposureOutcomes_iff (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (d₁ d₀ : ∀ i, Δ i) (Y₁ Y₀ : Fin n → ℝ) :
    HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀ ↔
      (∀ (i : Fin n) (w : Fin n → Bool), f i w = d₁ i → Yfull i w = Y₁ i) ∧
        (∀ (i : Fin n) (w : Fin n → Bool), f i w = d₀ i → Yfull i w = Y₀ i) := by
  exact Iff.rfl

/-- Under `HasKnownExposureMapping f Yfull`, attainable exposures determine `HasExposureOutcomes`.
-/
theorem HasKnownExposureMapping.hasExposureOutcomes {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {Yfull : Fin n → (Fin n → Bool) → ℝ} (hexp : HasKnownExposureMapping f Yfull)
    {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ} {w₁ w₀ : Fin n → Fin n → Bool}
    (hw₁ : ∀ i, f i (w₁ i) = d₁ i) (hw₀ : ∀ i, f i (w₀ i) = d₀ i)
    (hY₁ : ∀ i, Y₁ i = Yfull i (w₁ i)) (hY₀ : ∀ i, Y₀ i = Yfull i (w₀ i)) :
    HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀ := by
  exact ⟨fun i w hw ↦ (hexp i w (w₁ i) (hw.trans (hw₁ i).symm)).trans (hY₁ i).symm,
    fun i w hw ↦ (hexp i w (w₀ i) (hw.trans (hw₀ i).symm)).trans (hY₀ i).symm⟩

/-- Observed outcome `Y_i(W(ω))` of unit `i` under random treatment assignment `W`. -/
def netObs {Ω : Type*} (W : Fin n → Ω → Bool) (Yfull : Fin n → (Fin n → Bool) → ℝ)
    (i : Fin n) (ω : Ω) : ℝ := Yfull i (fun j ↦ W j ω)
@[simp, grind =] theorem netObs_apply {Ω : Type*} (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (i : Fin n) (ω : Ω) :
    netObs W Yfull i ω = Yfull i (fun j ↦ W j ω) := by rfl

/-- Observed-outcome factorization under `HasKnownExposureMapping`. -/
theorem netObs_eq_of_hasKnownExposureMapping {Ω : Type*} {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {Yfull : Fin n → (Fin n → Bool) → ℝ}
    (hexp : HasKnownExposureMapping f Yfull) {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    {w₁ w₀ : Fin n → Fin n → Bool} (hw₁ : ∀ i, f i (w₁ i) = d₁ i) (hw₀ : ∀ i, f i (w₀ i) = d₀ i)
    (hY₁ : ∀ i, Y₁ i = Yfull i (w₁ i)) (hY₀ : ∀ i, Y₀ i = Yfull i (w₀ i)) (i : Fin n) (ω : Ω) :
    (f i (fun j ↦ W j ω) = d₁ i → netObs W Yfull i ω = Y₁ i) ∧
      (f i (fun j ↦ W j ω) = d₀ i → netObs W Yfull i ω = Y₀ i) := by
  let hout := hexp.hasExposureOutcomes hw₁ hw₀ hY₁ hY₀
  exact ⟨hout.1 i (fun j ↦ W j ω), hout.2 i (fun j ↦ W j ω)⟩

/-- Finite-population average treatment effect $\tau(\delta_1, \delta_0)$. -/
noncomputable def netATE (Y₁ Y₀ : Fin n → ℝ) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (Y₁ i - Y₀ i)
theorem netATE_def (Y₁ Y₀ : Fin n → ℝ) :
    netATE Y₁ Y₀ = (1 / (n : ℝ)) * ∑ i : Fin n, (Y₁ i - Y₀ i) := by rfl

/-- Stacked `2n`-dimensional potential outcome vector `(Y(δ₁)ᵀ, -Y(δ₀)ᵀ)ᵀ`. -/
def netYVec (Y₁ Y₀ : Fin n → ℝ) (k : Fin (2 * n)) : ℝ :=
  if h : k.1 < n then Y₁ ⟨k.1, h⟩ else -Y₀ ⟨k.1 - n, by omega⟩
@[simp, grind =] theorem netYVec_netFirstIdx (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) :
    netYVec Y₁ Y₀ (netFirstIdx i) = Y₁ i := by simp [netYVec]
@[simp, grind =] theorem netYVec_netSecondIdx (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) :
    netYVec Y₁ Y₀ (netSecondIdx i) = -Y₀ i := by
  rw [netYVec, dite_eq_right (not_netSecondIdx_lt i)]
  exact congrArg (fun m ↦ -Y₀ m) (Fin.ext (by simp))

/-- Boolean indicator of the exposure event `{f_i(W(ω)) = d_i}` for unit `i`. -/
def netExpBool {Ω : Type*} [∀ i, DecidableEq (Δ i)] (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d : ∀ i, Δ i) (i : Fin n) (ω : Ω) : Bool :=
  decide (f i (fun j ↦ W j ω) = d i)
@[simp, grind =] theorem netExpBool_apply {Ω : Type*} [∀ i, DecidableEq (Δ i)]
    (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d : ∀ i, Δ i) (i : Fin n) (ω : Ω) :
    netExpBool W f d i ω = decide (f i (fun j ↦ W j ω) = d i) := by rfl

/-- Stacked `2n`-dimensional real `{0, 1}`-exposure indicator family `D`. -/
def netD {Ω : Type*} [∀ i, DecidableEq (Δ i)] (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (k : Fin (2 * n)) (ω : Ω) : ℝ :=
  if h : k.1 < n then boolIndicator (netExpBool W f d₁) ⟨k.1, h⟩ ω
  else boolIndicator (netExpBool W f d₀) ⟨k.1 - n, by omega⟩ ω
@[simp, grind =] theorem netD_netFirstIdx {Ω : Type*} [∀ i, DecidableEq (Δ i)]
    (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (i : Fin n) (ω : Ω) :
    netD W f d₁ d₀ (netFirstIdx i) ω = boolIndicator (netExpBool W f d₁) i ω := by simp [netD]
@[simp, grind =] theorem netD_netSecondIdx {Ω : Type*} [∀ i, DecidableEq (Δ i)]
    (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (i : Fin n) (ω : Ω) :
    netD W f d₁ d₀ (netSecondIdx i) ω = boolIndicator (netExpBool W f d₀) i ω := by
  rw [netD, dite_eq_right (not_netSecondIdx_lt i)]
  exact congrArg (fun m ↦ boolIndicator (netExpBool W f d₀) m ω) (Fin.ext (by simp))

/-- Every coordinate of `netD W f d₁ d₀` takes values in `[0, 1]`. -/
theorem netD_mem_Icc {Ω : Type*} [∀ i, DecidableEq (Δ i)] (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) (k : Fin (2 * n)) (ω : Ω) :
    netD W f d₁ d₀ k ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [netD]; split_ifs <;> exact boolIndicator_mem_Icc _ _ ω

section MeasurableDesign
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
  (d₁ d₀ : ∀ i, Δ i)

/-- Marginal probability $\Pr_P(f_i(W) = d_{1,i})$ of exposure condition `d₁`. -/
noncomputable def netProb₁ (i : Fin n) : ℝ := P.real {ω | f i (fun j ↦ W j ω) = d₁ i}
theorem netProb₁_def (i : Fin n) :
    netProb₁ P W f d₁ i = P.real {ω | f i (fun j ↦ W j ω) = d₁ i} := by rfl
/-- Marginal probability $\Pr_P(f_i(W) = d_{0,i})$ of exposure condition `d₀`. -/
noncomputable def netProb₀ (i : Fin n) : ℝ := P.real {ω | f i (fun j ↦ W j ω) = d₀ i}
theorem netProb₀_def (i : Fin n) :
    netProb₀ P W f d₀ i = P.real {ω | f i (fun j ↦ W j ω) = d₀ i} := by rfl
/-- Diagonal `n × n` matrix $\Pi(1) = \mathrm{diag}(\Pr_P(\mathcal{E}_i(1)))$. -/
noncomputable def netPi₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (netProb₁ P W f d₁)
@[simp, grind =] theorem netPi₁_apply (i j : Fin n) :
    netPi₁ P W f d₁ i j = Matrix.diagonal (netProb₁ P W f d₁) i j := by rfl
/-- Diagonal `n × n` matrix $\Pi(0) = \mathrm{diag}(\Pr_P(\mathcal{E}_i(0)))$. -/
noncomputable def netPi₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (netProb₀ P W f d₀)
@[simp, grind =] theorem netPi₀_apply (i j : Fin n) :
    netPi₀ P W f d₀ i j = Matrix.diagonal (netProb₀ P W f d₀) i j := by rfl
/-- Diagonal `2n × 2n` marginal exposure probability matrix $\Pi = \mathrm{diag}(\Pi(1), \Pi(0))$.
-/
noncomputable def netPiMatrix : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.diagonal fun k ↦
    if h : k.1 < n then netProb₁ P W f d₁ ⟨k.1, h⟩ else netProb₀ P W f d₀ ⟨k.1 - n, by omega⟩
theorem netPiMatrix_def :
    netPiMatrix P W f d₁ d₀ = Matrix.diagonal fun k ↦
      if h : k.1 < n then netProb₁ P W f d₁ ⟨k.1, h⟩
      else netProb₀ P W f d₀ ⟨k.1 - n, by omega⟩ := by rfl
/-- Pairwise `2n × 2n` covariance matrix $\Omega = \mathrm{Cov}_P(D)$ of `netD`. -/
noncomputable def netOmega [∀ i, DecidableEq (Δ i)] : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  covMatrixOfRV P (netD W f d₁ d₀)
theorem netOmega_def [∀ i, DecidableEq (Δ i)] :
    netOmega P W f d₁ d₀ = covMatrixOfRV P (netD W f d₁ d₀) := by rfl
@[simp, grind =] theorem netOmega_apply [∀ i, DecidableEq (Δ i)] (k l : Fin (2 * n)) :
    netOmega P W f d₁ d₀ k l = covariance (netD W f d₁ d₀ k) (netD W f d₁ d₀ l) P := by
  rw [netOmega_def, covMatrixOfRV_apply]

@[simp, grind =] theorem netPiMatrix_netFirstIdx (i : Fin n) :
    netPiMatrix P W f d₁ d₀ (netFirstIdx i) (netFirstIdx i) = netProb₁ P W f d₁ i := by
  simp [netPiMatrix]
@[simp, grind =] theorem netPiMatrix_netSecondIdx (i : Fin n) :
    netPiMatrix P W f d₁ d₀ (netSecondIdx i) (netSecondIdx i) = netProb₀ P W f d₀ i := by
  rw [netPiMatrix, Matrix.diagonal_apply_eq, dite_eq_right (not_netSecondIdx_lt i)]
  exact congrArg (netProb₀ P W f d₀) (Fin.ext (by simp))

private lemma diagonal_inv_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hd i)

/-- Explicit diagonal inverse of `netPi₁`, `netPi₀`, and `netPiMatrix` under nonzero entries. -/
theorem inv_netPi₁ {P : Measure Ω} {W : Fin n → Ω → Bool} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ : ∀ i, Δ i} (h₁ : ∀ i, netProb₁ P W f d₁ i ≠ 0) :
    (netPi₁ P W f d₁)⁻¹ = Matrix.diagonal (fun i ↦ (netProb₁ P W f d₁ i)⁻¹) := by
  exact diagonal_inv_of_ne_zero h₁
theorem inv_netPi₀ {P : Measure Ω} {W : Fin n → Ω → Bool} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₀ : ∀ i, Δ i} (h₀ : ∀ i, netProb₀ P W f d₀ i ≠ 0) :
    (netPi₀ P W f d₀)⁻¹ = Matrix.diagonal (fun i ↦ (netProb₀ P W f d₀ i)⁻¹) := by
  exact diagonal_inv_of_ne_zero h₀
theorem inv_netPiMatrix {P : Measure Ω} {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    (h₁ : ∀ i, netProb₁ P W f d₁ i ≠ 0) (h₀ : ∀ i, netProb₀ P W f d₀ i ≠ 0) :
    (netPiMatrix P W f d₁ d₀)⁻¹ = Matrix.diagonal (fun k ↦ (netPiMatrix P W f d₁ d₀ k k)⁻¹) := by
  dsimp only [netPiMatrix]
  refine (diagonal_inv_of_ne_zero fun k ↦ ?_).trans ?_
  · split_ifs with hk
    · exact h₁ ⟨k.1, hk⟩
    · exact h₀ ⟨k.1 - n, by omega⟩
  · ext k l; by_cases hkl : k = l <;> simp [hkl]

/-- Measurability of `netExpBool`, `netObs`, and `netD`. -/
theorem measurable_netExpBool [∀ i, DecidableEq (Δ i)] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d : ∀ i, Δ i) (i : Fin n) : Measurable (netExpBool W f d i) := by
  exact (Measurable.of_discrete (f := fun w : Fin n → Bool ↦ decide (f i w = d i))).comp
    (measurable_pi_iff.mpr hW)
theorem measurable_netObs {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j))
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (i : Fin n) : Measurable (netObs W Yfull i) := by
  exact (Measurable.of_discrete (f := Yfull i)).comp (measurable_pi_iff.mpr hW)
theorem measurable_netD [∀ i, DecidableEq (Δ i)] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (k : Fin (2 * n)) : Measurable (netD W f d₁ d₀ k) := by
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show netD W f d₁ d₀ (netFirstIdx i) = boolIndicator (netExpBool W f d₁) i from
      funext (netD_netFirstIdx W f d₁ d₀ i)]
    exact measurable_boolIndicator (measurable_netExpBool hW f d₁) i
  · rw [show netD W f d₁ d₀ (netSecondIdx i) = boolIndicator (netExpBool W f d₀) i from
      funext (netD_netSecondIdx W f d₁ d₀ i)]
    exact measurable_boolIndicator (measurable_netExpBool hW f d₀) i

theorem memLp_two_netD [∀ i, DecidableEq (Δ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j))
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) (k : Fin (2 * n)) :
    MemLp (netD W f d₁ d₀ k) 2 P := by
  exact memLp_two_of_mem_Icc (measurable_netD hW f d₁ d₀ k) (netD_mem_Icc W f d₁ d₀ k)

theorem integral_netD_eq [∀ i, DecidableEq (Δ i)] {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (k : Fin (2 * n)) :
    ∫ ω, netD W f d₁ d₀ k ω ∂P = netPiMatrix P W f d₁ d₀ k k := by
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [netD_netFirstIdx, netPiMatrix_netFirstIdx]
    rw [integral_boolIndicator_eq_measureReal (measurable_netExpBool hW f d₁) i]; simp [netProb₁]
  · simp only [netD_netSecondIdx, netPiMatrix_netSecondIdx]
    rw [integral_boolIndicator_eq_measureReal (measurable_netExpBool hW f d₀) i]; simp [netProb₀]

theorem isSymm_netOmega [∀ i, DecidableEq (Δ i)] : (netOmega P W f d₁ d₀).IsSymm := by
  exact isSymm_covMatrixOfRV P (netD W f d₁ d₀)
theorem posSemidef_netOmega [∀ i, DecidableEq (Δ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j))
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) :
    (netOmega P W f d₁ d₀).PosSemidef := by
  exact posSemidef_covMatrixOfRV (memLp_two_netD hW f d₁ d₀)

/-- Experimental design regularity under network interference: slow-decay marginal positivity of
both exposure conditions and bounded-degree dependency neighborhoods for `netD`. -/
structure IsNetInterferenceDesign [∀ i, DecidableEq (Δ i)]
    (N : Fin (2 * n) → Finset (Fin (2 * n))) (π_lo d_bar α β : ℝ) : Prop where
  /-- Strictly positive baseline constant `π_lo > 0`. -/
  π_lo_pos : 0 < π_lo
  /-- Nonnegative exposure-probability decay exponent `0 ≤ β`. -/
  β_nonneg : 0 ≤ β
  /-- Sublinear exposure-probability decay exponent `β < 1`. -/
  β_lt_one : β < 1
  /-- Marginal positivity lower bound `π_lo * n^(-β) ≤ netProb₁ P W f d₁ i`. -/
  positivity₁ : ∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤ netProb₁ P W f d₁ i
  /-- Marginal positivity lower bound `π_lo * n^(-β) ≤ netProb₀ P W f d₀ i`. -/
  positivity₀ : ∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤ netProb₀ P W f d₀ i
  /-- Strictly positive baseline constant `d_bar > 0`. -/
  d_bar_pos : 0 < d_bar
  /-- Nonnegative dependency-degree growth exponent `0 ≤ α`. -/
  α_nonneg : 0 ≤ α
  /-- Sublinear dependency-degree growth exponent `α < 1`. -/
  α_lt_one : α < 1
  /-- Coordinatewise measurability of `W`. -/
  measurable_W : ∀ i : Fin n, Measurable (W i)
  /-- Dependency neighborhood structure for the `2n` exposure indicators `netD`. -/
  dep : HasDependencyNeighborhoods P (netD W f d₁ d₀) N
  /-- Upper bound `|N_k| ≤ d_bar * n^α` on every dependency neighborhood size. -/
  card_le : ∀ k : Fin (2 * n), ((N k).card : ℝ) ≤ d_bar * (n : ℝ) ^ α

theorem IsNetInterferenceDesign.netProb₁_pos [∀ i, DecidableEq (Δ i)] {P : Measure Ω}
    {W : Fin n → Ω → Bool} {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    {N : Fin (2 * n) → Finset (Fin (2 * n))} {π_lo d_bar α β : ℝ}
    (h : IsNetInterferenceDesign P W f d₁ d₀ N π_lo d_bar α β) (hn : 0 < n) (i : Fin n) :
    0 < netProb₁ P W f d₁ i := by
  exact (mul_pos h.π_lo_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-β))).trans_le
    (h.positivity₁ i)
theorem IsNetInterferenceDesign.netProb₀_pos [∀ i, DecidableEq (Δ i)] {P : Measure Ω}
    {W : Fin n → Ω → Bool} {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    {N : Fin (2 * n) → Finset (Fin (2 * n))} {π_lo d_bar α β : ℝ}
    (h : IsNetInterferenceDesign P W f d₁ d₀ N π_lo d_bar α β) (hn : 0 < n) (i : Fin n) :
    0 < netProb₀ P W f d₀ i := by
  exact (mul_pos h.π_lo_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-β))).trans_le
    (h.positivity₀ i)
end MeasurableDesign
end ExposureDesign

/-! ### 2. SUTVA and Circle-Network Interference Examples (Examples 4 & 5, Figure 1) -/

section Examples

private def finsetBoolExt {n : ℕ} (S : Finset (Fin n)) (g : S → Bool) (m : Fin n) : Bool :=
  if hm : m ∈ S then g ⟨m, hm⟩ else false

private lemma measurable_finsetBoolExt {n : ℕ} (S : Finset (Fin n)) :
    Measurable (finsetBoolExt S) :=
  measurable_pi_iff.mpr fun m ↦ by
    dsimp only [finsetBoolExt]; split_ifs with hm
    · exact measurable_pi_apply (⟨m, hm⟩ : S)
    · exact measurable_const

private lemma hasDependencyNeighborhoods_netD_of_local_bernoulli {n : ℕ} {Δ : Fin n → Type*}
    [∀ i, DecidableEq (Δ i)] (pvec : Fin n → unitInterval)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) (A : Fin n → Finset (Fin n))
    (hloc : ∀ (i : Fin n) (w w' : Fin n → Bool), (∀ m ∈ A i, w m = w' m) → f i w = f i w')
    (N : Fin (2 * n) → Finset (Fin (2 * n))) (hself : ∀ k, k ∈ N k)
    (hsymm : ∀ k l, l ∈ N k ↔ k ∈ N l)
    (hdisj : ∀ k l, l ∉ N k → Disjoint (A (unitOfNetIdx k)) (A (unitOfNetIdx l))) :
    HasDependencyNeighborhoods (bernoulliDesignMeasure pvec) (netD bernoulliCoord f d₁ d₀) N := by
  have hber : (bernoulliCoord : Fin n → (Fin n → Bool) → Bool) = fun j ω ↦ ω j :=
    funext fun j ↦ funext fun ω ↦ bernoulliCoord_apply j ω
  have hfactor (k : Fin (2 * n)) (S : Finset (Fin n)) (hsub : A (unitOfNetIdx k) ⊆ S)
      (ω : Fin n → Bool) : netD bernoulliCoord f d₁ d₀ k ω =
        netD bernoulliCoord f d₁ d₀ k (finsetBoolExt S (fun m : S ↦ ω m.1)) := by
    have hfeq (i : Fin n) (hi : A i ⊆ S) : f i ω = f i (finsetBoolExt S (fun m : S ↦ ω m.1)) :=
      hloc i ω _ fun m hm ↦ by simp [finsetBoolExt, hi hm]
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [unitOfNetIdx_netFirstIdx] at hsub
      have h1 : netExpBool bernoulliCoord f d₁ i ω =
          netExpBool bernoulliCoord f d₁ i (finsetBoolExt S fun m : S ↦ ω m.1) := by
        simp only [netExpBool_apply, bernoulliCoord_apply]
        exact congrArg (fun x ↦ decide (x = d₁ i)) (hfeq i hsub)
      simp only [netD_netFirstIdx, boolIndicator_apply, h1]
    · rw [unitOfNetIdx_netSecondIdx] at hsub
      have h0 : netExpBool bernoulliCoord f d₀ i ω =
          netExpBool bernoulliCoord f d₀ i (finsetBoolExt S fun m : S ↦ ω m.1) := by
        simp only [netExpBool_apply, bernoulliCoord_apply]
        exact congrArg (fun x ↦ decide (x = d₀ i)) (hfeq i hsub)
      simp only [netD_netSecondIdx, boolIndicator_apply, h0]
  refine ⟨measurable_netD measurable_bernoulliCoord f d₁ d₀, hself, hsymm, fun k ↦ ?_,
    fun k₁ k₂ ↦ ?_⟩
  · let S := A (unitOfNetIdx k)
    let T := (Finset.univ.filter fun l : Fin (2 * n) ↦ l ∉ N k).biUnion fun l ↦ A (unitOfNetIdx l)
    have hST : Disjoint (S : Set (Fin n)) (T : Set (Fin n)) :=
      Finset.disjoint_coe.mpr <| Finset.disjoint_left.mpr fun m hmS hmT ↦ by
        rcases Finset.mem_biUnion.mp hmT with ⟨l, hl, hmA⟩
        exact Finset.disjoint_left.mp (hdisj k l (Finset.mem_filter.mp hl).2) hmS hmA
    refine (((iIndepFun_bernoulliCoord pvec).indepFun_set _ _ hST measurable_bernoulliCoord).comp
      ((measurable_netD measurable_pi_apply f d₁ d₀ k).comp (measurable_finsetBoolExt S))
      (measurable_pi_iff.mpr fun (l : {l : Fin (2 * n) // l ∉ N k}) ↦
        (measurable_netD measurable_pi_apply f d₁ d₀ l.1).comp (measurable_finsetBoolExt T))).congr
      (Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, bernoulliCoord_apply, ← hber]
        exact (hfactor k S Finset.Subset.rfl ω).symm)
      (Eventually.of_forall fun ω ↦ funext fun l ↦ by
        simp only [Function.comp_apply, bernoulliCoord_apply, ← hber]
        exact (hfactor l.1 T (Finset.subset_biUnion_of_mem
          (fun m ↦ A (unitOfNetIdx m)) (Finset.mem_filter.mpr ⟨Finset.mem_univ l.1, l.2⟩)) ω).symm)
  · let S := A (unitOfNetIdx k₁) ∪ A (unitOfNetIdx k₂)
    let T := (Finset.univ.filter fun l : Fin (2 * n) ↦ l ∉ N k₁ ∪ N k₂).biUnion
      fun l ↦ A (unitOfNetIdx l)
    have hST : Disjoint (S : Set (Fin n)) (T : Set (Fin n)) :=
      Finset.disjoint_coe.mpr <| Finset.disjoint_left.mpr fun m hmS hmT ↦ by
        rcases Finset.mem_biUnion.mp hmT with ⟨l, hl, hmA⟩
        have hnot := (Finset.mem_filter.mp hl).2; rw [Finset.mem_union, not_or] at hnot
        rcases Finset.mem_union.mp hmS with hm1 | hm2
        · exact Finset.disjoint_left.mp (hdisj k₁ l hnot.1) hm1 hmA
        · exact Finset.disjoint_left.mp (hdisj k₂ l hnot.2) hm2 hmA
    refine (((iIndepFun_bernoulliCoord pvec).indepFun_set _ _ hST measurable_bernoulliCoord).comp
      (((measurable_netD measurable_pi_apply f d₁ d₀ k₁).comp (measurable_finsetBoolExt S)).prodMk
        ((measurable_netD measurable_pi_apply f d₁ d₀ k₂).comp (measurable_finsetBoolExt S)))
      (measurable_pi_iff.mpr fun (l : {l : Fin (2 * n) // l ∉ N k₁ ∪ N k₂}) ↦
        (measurable_netD measurable_pi_apply f d₁ d₀ l.1).comp (measurable_finsetBoolExt T))).congr
      (Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, bernoulliCoord_apply, ← hber]
        exact Prod.ext (hfactor k₁ S Finset.subset_union_left ω).symm
          (hfactor k₂ S Finset.subset_union_right ω).symm)
      (Eventually.of_forall fun ω ↦ funext fun l ↦ by
        simp only [Function.comp_apply, bernoulliCoord_apply, ← hber]
        exact (hfactor l.1 T (Finset.subset_biUnion_of_mem
          (fun m ↦ A (unitOfNetIdx m)) (Finset.mem_filter.mpr ⟨Finset.mem_univ l.1, l.2⟩)) ω).symm)

/-- Direct unit-level exposure mapping `f_i(w) = w_i` representing no interference (SUTVA). -/
def sutvaExposure {n : ℕ} (i : Fin n) (w : Fin n → Bool) : Bool := w i
@[simp, grind =] theorem sutvaExposure_apply {n : ℕ} (i : Fin n) (w : Fin n → Bool) :
    sutvaExposure i w = w i := by rfl
theorem netExpBool_sutvaExposure_true {Ω : Type*} {n : ℕ} (W : Fin n → Ω → Bool)
    (i : Fin n) (ω : Ω) : netExpBool W sutvaExposure (fun _ ↦ true) i ω = W i ω := by
  simp only [netExpBool_apply, sutvaExposure_apply]; by_cases h : W i ω = true <;> simp [h]
theorem boolIndicator_netExpBool_sutvaExposure_false {Ω : Type*} {n : ℕ}
    (W : Fin n → Ω → Bool) (i : Fin n) (ω : Ω) :
    boolIndicator (netExpBool W sutvaExposure (fun _ ↦ false)) i ω = boolNegIndicator W i ω := by
  simp only [boolIndicator_apply, boolNegIndicator_apply, netExpBool_apply, sutvaExposure_apply]
  by_cases h : W i ω = true <;> simp [h]
theorem netD_sutvaExposure_netFirstIdx {Ω : Type*} {n : ℕ} (W : Fin n → Ω → Bool)
    (i : Fin n) (ω : Ω) :
    netD W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) (netFirstIdx i) ω =
      boolIndicator W i ω := by
  simp only [netD_netFirstIdx, boolIndicator_apply, netExpBool_sutvaExposure_true]
theorem netD_sutvaExposure_netSecondIdx {Ω : Type*} {n : ℕ} (W : Fin n → Ω → Bool)
    (i : Fin n) (ω : Ω) :
    netD W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) (netSecondIdx i) ω =
      boolNegIndicator W i ω := by
  simp only [netD_netSecondIdx, boolIndicator_netExpBool_sutvaExposure_false]

/-- Under `sutvaExposure`, `netOmega` has the exact `2 × 2` block structure `[[Σ, -Σ], [-Σ, Σ]]`.
-/
theorem netOmega_sutvaExposure_blocks {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i j : Fin n) :
    netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
        (netFirstIdx i) (netFirstIdx j) = covMatrixOfRV P (boolIndicator W) i j ∧
      netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
        (netFirstIdx i) (netSecondIdx j) = -covMatrixOfRV P (boolIndicator W) i j ∧
      netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
        (netSecondIdx i) (netFirstIdx j) = -covMatrixOfRV P (boolIndicator W) i j ∧
      netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
        (netSecondIdx i) (netSecondIdx j) = covMatrixOfRV P (boolIndicator W) i j := by
  have hd1 (m : Fin n) : netD W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) (netFirstIdx m) =
      boolIndicator W m := funext (netD_sutvaExposure_netFirstIdx W m)
  have hd0 (m : Fin n) : netD W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) (netSecondIdx m) =
      boolNegIndicator W m := funext (netD_sutvaExposure_netSecondIdx W m)
  refine ⟨by simp [netOmega, hd1], ?_, ?_, ?_⟩
  · simp only [netOmega, covMatrixOfRV_apply, hd1, hd0]
    exact covariance_boolIndicator_boolNegIndicator hW i j
  · simp only [netOmega, covMatrixOfRV_apply, hd1, hd0]
    rw [covariance_comm, covariance_boolIndicator_boolNegIndicator hW j i, covariance_comm]
  · simp only [netOmega, covMatrixOfRV_apply, hd0]
    exact covariance_boolNegIndicator_self_eq hW i j

/-- Pair dependency neighborhood `{netFirstIdx (unitOfNetIdx k), netSecondIdx (unitOfNetIdx k)}`
for the `2n` SUTVA exposure indicators under independent Bernoulli assignment. -/
def sutvaDepNbhd {n : ℕ} (k : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  {netFirstIdx (unitOfNetIdx k), netSecondIdx (unitOfNetIdx k)}
@[simp] theorem card_sutvaDepNbhd {n : ℕ} (k : Fin (2 * n)) : (sutvaDepNbhd k).card = 2 := by
  exact Finset.card_pair (netFirstIdx_ne_netSecondIdx _ _)

/-- Under symmetric Bernoulli(`1/2`) assignment, SUTVA satisfies `netProb₁ = 1/2`, `netProb₀ = 1/2`,
and `IsNetInterferenceDesign` with dependency neighborhoods of cardinality `2`. -/
theorem isNetInterferenceDesign_sutva_bernoulliHalf (n : ℕ) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    (∀ i : Fin n, netProb₁ (bernoulliDesignMeasure πHalf) bernoulliCoord sutvaExposure
      (fun _ ↦ true) i = 1 / 2) ∧
    (∀ i : Fin n, netProb₀ (bernoulliDesignMeasure πHalf) bernoulliCoord sutvaExposure
      (fun _ ↦ false) i = 1 / 2) ∧
    IsNetInterferenceDesign (bernoulliDesignMeasure πHalf) bernoulliCoord sutvaExposure
      (fun _ ↦ true) (fun _ ↦ false) sutvaDepNbhd (1 / 2) 2 0 0 := by
  intro πHalf
  have hp1 : ∀ i : Fin n, netProb₁ (bernoulliDesignMeasure πHalf) bernoulliCoord sutvaExposure
      (fun _ ↦ true) i = 1 / 2 := fun i ↦ by
    simp only [netProb₁, sutvaExposure_apply, bernoulliCoord_apply]
    rw [bernoulliDesignMeasure_real_coord_true]
  have hp0 : ∀ i : Fin n, netProb₀ (bernoulliDesignMeasure πHalf) bernoulliCoord sutvaExposure
      (fun _ ↦ false) i = 1 / 2 := fun i ↦ by
    simp only [netProb₀, sutvaExposure_apply, bernoulliCoord_apply]
    rw [bernoulliDesignMeasure_real_coord_false]
    norm_num [πHalf]
  refine ⟨hp1, hp0, ⟨by norm_num, le_rfl, zero_lt_one, fun i ↦ by rw [hp1 i]; norm_num,
    fun i ↦ by rw [hp0 i]; norm_num, by norm_num, le_rfl, zero_lt_one, measurable_bernoulliCoord,
    hasDependencyNeighborhoods_netD_of_local_bernoulli πHalf sutvaExposure (fun _ ↦ true)
      (fun _ ↦ false) (fun i ↦ {i}) (fun i _ _ h ↦ h i (Finset.mem_singleton_self i)) sutvaDepNbhd
      (fun k ↦ by rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [sutvaDepNbhd])
      (fun k l ↦ by
        rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
          rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [sutvaDepNbhd, eq_comm])
      (fun k l hnot ↦ by
        rw [Finset.disjoint_singleton]; intro heq; apply hnot
        rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [unitOfNetIdx_netFirstIdx] at heq; rw [← heq]; simp [sutvaDepNbhd]
        · rw [unitOfNetIdx_netSecondIdx] at heq; rw [← heq]; simp [sutvaDepNbhd]),
    fun k ↦ by rw [card_sutvaDepNbhd]; norm_num⟩⟩

/-- Geodesic distance between units `i` and `j` on the `n`-cycle graph. -/
def circleDist {n : ℕ} (i j : Fin n) : ℕ := min ((i.1 + n - j.1) % n) ((j.1 + n - i.1) % n)
theorem circleDist_def {n : ℕ} (i j : Fin n) :
    circleDist i j = min ((i.1 + n - j.1) % n) ((j.1 + n - i.1) % n) := by rfl

private lemma mod_add_sub_fin {n : ℕ} (a b : Fin n) :
    (a.1 + n - b.1) % n = if b.1 ≤ a.1 then a.1 - b.1 else a.1 + n - b.1 := by
  split_ifs with h
  · rw [show a.1 + n - b.1 = (a.1 - b.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
private lemma circleDist_eq_ite {n : ℕ} (i j : Fin n) :
    circleDist i j = min (if j.1 ≤ i.1 then i.1 - j.1 else i.1 + n - j.1)
      (if i.1 ≤ j.1 then j.1 - i.1 else j.1 + n - i.1) := by
  rw [circleDist, mod_add_sub_fin, mod_add_sub_fin]

@[simp] theorem circleDist_self {n : ℕ} (i : Fin n) : circleDist i i = 0 := by
  simp [circleDist_eq_ite]
theorem circleDist_comm {n : ℕ} (i j : Fin n) : circleDist i j = circleDist j i := by
  exact Nat.min_comm _ _
theorem circleDist_triangle {n : ℕ} (i j k : Fin n) :
    circleDist i k ≤ circleDist i j + circleDist j k := by
  simp only [circleDist_eq_ite]; split_ifs <;> omega

/-- Predecessor `(i - 1) mod n` on the `n`-cycle (`n ≥ 5`). -/
def circlePrev {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
theorem circlePrev_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    circlePrev hn i = ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩ := by rfl
/-- Successor `(i + 1) mod n` on the `n`-cycle (`n ≥ 5`). -/
def circleNext {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
theorem circleNext_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    circleNext hn i = ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by rfl

private lemma val_circlePrev {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (circlePrev hn i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  dsimp only [circlePrev]; split_ifs with h0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma val_circleNext {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (circleNext hn i).1 = if i.1 + 1 = n then 0 else i.1 + 1 := by
  dsimp only [circleNext]; split_ifs with hlast
  · rw [hlast, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Closed circle-network neighborhood $\mathcal{A}_i = \{i - 1, i, i + 1\} \pmod n$ (`n ≥ 5`). -/
def circleAdj {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : Finset (Fin n) :=
  {circlePrev hn i, i, circleNext hn i}
theorem circleAdj_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    circleAdj hn i = {circlePrev hn i, i, circleNext hn i} := by rfl

/-- Membership in `circleAdj hn i` is equivalent to `circleDist i j ≤ 1`. -/
theorem mem_circleAdj_iff {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    j ∈ circleAdj hn i ↔ circleDist i j ≤ 1 := by
  simp only [circleAdj, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, val_circlePrev hn,
    val_circleNext hn, circleDist_eq_ite]; split_ifs <;> omega

@[simp] theorem card_circleAdj {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : (circleAdj hn i).card = 3 := by
  have hne : ∀ a b : Fin n, a.1 ≠ b.1 → a ≠ b := fun _ _ h heq ↦ h (congrArg Fin.val heq)
  have h12 : circlePrev hn i ≠ i := hne _ _ (by rw [val_circlePrev hn]; split_ifs <;> omega)
  have h13 : circlePrev hn i ≠ circleNext hn i :=
    hne _ _ (by rw [val_circlePrev hn, val_circleNext hn]; split_ifs <;> omega)
  have h23 : i ≠ circleNext hn i := hne _ _ (by rw [val_circleNext hn]; split_ifs <;> omega)
  simp [circleAdj, h12, h13, h23]

/-- Neighborhood exposure mapping $f_i(w) = w_{\mathcal{A}_i}$ on the `n`-cycle (`n ≥ 5`). -/
def circleExposure {n : ℕ} (hn : 5 ≤ n) (i : Fin n) (w : Fin n → Bool) :
    circleAdj hn i → Bool := fun j ↦ w j.1
theorem circleExposure_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) (w : Fin n → Bool) :
    circleExposure hn i w = fun j ↦ w j.1 := by rfl
/-- All-treated neighborhood exposure profile $\mathbf{1}_{\mathcal{A}_i}$. -/
def circleAllTreated {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : circleAdj hn i → Bool := fun _ ↦ true
theorem circleAllTreated_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    circleAllTreated hn i = fun _ ↦ true := by rfl
/-- All-control neighborhood exposure profile $\mathbf{0}_{\mathcal{A}_i}$. -/
def circleAllControl {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : circleAdj hn i → Bool := fun _ ↦ false
theorem circleAllControl_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    circleAllControl hn i = fun _ ↦ false := by rfl
/-- Dependency neighborhood `{l | circleDist (unitOfNetIdx k) (unitOfNetIdx l) ≤ 2}` (`n ≥ 5`). -/
def circleDepNbhd {n : ℕ} (_hn : 5 ≤ n) (k : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun l ↦ circleDist (unitOfNetIdx k) (unitOfNetIdx l) ≤ 2
theorem circleDepNbhd_def {n : ℕ} (hn : 5 ≤ n) (k : Fin (2 * n)) :
    circleDepNbhd hn k =
      Finset.univ.filter fun l ↦ circleDist (unitOfNetIdx k) (unitOfNetIdx l) ≤ 2 := by rfl

private lemma circleShift_mod {n : ℕ} (hn : 5 ≤ n) (i : Fin n) {x : ℕ} (hx : x < 5) :
    (i.1 + n + x - 2) % n = if i.1 + x < 2 then i.1 + n + x - 2
      else if i.1 + x < n + 2 then i.1 + x - 2 else i.1 + x - n - 2 := by
  split_ifs with h1 h2
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.1 + n + x - 2 = (i.1 + x - 2) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show i.1 + n + x - 2 = (i.1 + x - n - 2) + 2 * n by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma card_filter_circleDist_le_two {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ circleDist i j ≤ 2).card = 5 := by
  let g : Fin 5 → Fin n := fun a ↦ ⟨(i.1 + n + a.1 - 2) % n, Nat.mod_lt _ (by omega)⟩
  have hginj : Function.Injective g := fun a b hab ↦ by
    have hv : (i.1 + n + a.1 - 2) % n = (i.1 + n + b.1 - 2) % n := congrArg Fin.val hab
    rw [circleShift_mod hn i a.2, circleShift_mod hn i b.2] at hv; ext; split_ifs at hv <;> omega
  have hset : (Finset.univ.filter fun j : Fin n ↦ circleDist i j ≤ 2) =
      Finset.univ.map ⟨g, hginj⟩ := by
    ext j; rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Fin.ext_iff,
      circleDist_eq_ite, g]
    refine ⟨fun hd ↦ ?_, fun ⟨x, hx⟩ ↦ by
      rw [circleShift_mod hn i x.2] at hx; split_ifs at hx ⊢ <;> omega⟩
    have hcase : ∃ x : ℕ, x < 5 ∧ (i.1 + n + x - 2) % n = j.1 := by
      split_ifs at hd with h1 h2
      · by_cases h0 : i.1 - j.1 ≤ 2
        · exact ⟨2 - (i.1 - j.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
        · exact ⟨2 + (j.1 + n - i.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
      · by_cases h0 : i.1 - j.1 ≤ 2
        · exact ⟨2 - (i.1 - j.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
        · exact ⟨2 + (j.1 + n - i.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
      · by_cases h0 : j.1 - i.1 ≤ 2
        · exact ⟨2 + (j.1 - i.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
        · exact ⟨2 - (i.1 + n - j.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
      · by_cases h0 : i.1 + n - j.1 ≤ 2
        · exact ⟨2 - (i.1 + n - j.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
        · exact ⟨2 + (j.1 - i.1), by omega,
            by rw [circleShift_mod hn i (by omega)]; split_ifs <;> omega⟩
    rcases hcase with ⟨x, hx, heq⟩; exact ⟨⟨x, hx⟩, heq⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

@[simp] theorem card_circleDepNbhd {n : ℕ} (hn : 5 ≤ n) (k : Fin (2 * n)) :
    (circleDepNbhd hn k).card = 10 := by
  let S := Finset.univ.filter fun j : Fin n ↦ circleDist (unitOfNetIdx k) j ≤ 2
  let e₁ : Fin n ↪ Fin (2 * n) := ⟨netFirstIdx, fun _ _ h ↦ netFirstIdx_inj.mp h⟩
  let e₂ : Fin n ↪ Fin (2 * n) := ⟨netSecondIdx, fun _ _ h ↦ netSecondIdx_inj.mp h⟩
  have he₁ (a : Fin n) : e₁ a = netFirstIdx a := rfl
  have he₂ (a : Fin n) : e₂ a = netSecondIdx a := rfl
  have heq : circleDepNbhd hn k = S.map e₁ ∪ S.map e₂ := by
    ext l
    rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
      simp [circleDepNbhd, S, he₁, he₂]
    · rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
      simp [circleDepNbhd, S, he₁, he₂]
  have hdisj : Disjoint (S.map e₁) (S.map e₂) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases Finset.mem_map.mp hx₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨b, _, h⟩
      exact netFirstIdx_ne_netSecondIdx a b h.symm
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    card_filter_circleDist_le_two hn]

private lemma card_inter_circleAdj {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    (circleAdj hn i ∩ circleAdj hn j).card =
      if circleDist i j = 0 then 3 else if circleDist i j = 1 then 2
      else if circleDist i j = 2 then 1 else 0 := by
  split_ifs with h0 h1 h2
  · have hij : i = j := Fin.ext (by simp only [circleDist_eq_ite] at h0; split_ifs at h0 <;> omega)
    subst hij; simp [card_circleAdj hn]
  · have hinter : circleAdj hn i ∩ circleAdj hn j = {i, j} := by
      ext m; simp only [Finset.mem_inter, mem_circleAdj_iff hn, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, circleDist_eq_ite]
      simp only [circleDist_eq_ite] at h1; split_ifs at h1 ⊢ <;> omega
    have hij : i ≠ j := fun h ↦ h0 (h ▸ circleDist_self i)
    rw [hinter, Finset.card_pair hij]
  · obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin n, circleAdj hn i ∩ circleAdj hn j = {m₀} := by
      by_cases hcase : (j.1 + n - i.1) % n = 2
      · refine ⟨circleNext hn i, ?_⟩
        ext m; simp only [Finset.mem_inter, mem_circleAdj_iff hn, Finset.mem_singleton,
          Fin.ext_iff, circleDist_eq_ite, val_circleNext hn]
        rw [mod_add_sub_fin] at hcase; split_ifs at hcase ⊢ <;> omega
      · refine ⟨circlePrev hn i, ?_⟩
        ext m; simp only [Finset.mem_inter, mem_circleAdj_iff hn, Finset.mem_singleton,
          Fin.ext_iff, circleDist_eq_ite, val_circlePrev hn]
        rw [mod_add_sub_fin] at hcase; simp only [circleDist_eq_ite] at h2
        split_ifs at hcase h2 ⊢ <;> omega
    rw [hm₀, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm; rw [Finset.mem_inter, mem_circleAdj_iff hn, mem_circleAdj_iff hn] at hm
    have htri := circleDist_triangle i m j; rw [circleDist_comm m j] at htri; omega

private lemma circleExposure_eq_iff {n : ℕ} (hn : 5 ≤ n) (i : Fin n) (w : Fin n → Bool) (b : Bool) :
    (circleExposure hn i w = fun _ ↦ b) ↔ ∀ m ∈ circleAdj hn i, w m = b := by
  exact ⟨fun h m hm ↦ congrFun h ⟨m, hm⟩, fun h ↦ funext fun m ↦ h m.1 m.2⟩

/-- Exact marginal probabilities (`1 / 8`), block covariance entries (`Ω^{(1)}` and `Ω^{(2)}`), and
`IsNetInterferenceDesign` verification (neighborhood size `10`) for circle-network neighborhood
interference (`n ≥ 5`) under symmetric Bernoulli(`1/2`) assignment. -/
theorem circleNetwork_bernoulliHalf_properties {n : ℕ} (hn : 5 ≤ n) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let P := bernoulliDesignMeasure πHalf
    let Ω := netOmega P bernoulliCoord (circleExposure hn) (circleAllTreated hn)
      (circleAllControl hn)
    let ω₁ : ℕ → ℝ := fun d ↦
      if d = 0 then 7 / 64 else if d = 1 then 3 / 64 else if d = 2 then 1 / 64 else 0
    let ω₂ : ℕ → ℝ := fun d ↦ if d ≤ 2 then -1 / 64 else 0
    (∀ i : Fin n, netProb₁ P bernoulliCoord (circleExposure hn) (circleAllTreated hn) i = 1 / 8) ∧
    (∀ i : Fin n, netProb₀ P bernoulliCoord (circleExposure hn) (circleAllControl hn) i = 1 / 8) ∧
    (∀ i j : Fin n,
      Ω (netFirstIdx i) (netFirstIdx j) = ω₁ (circleDist i j) ∧
      Ω (netSecondIdx i) (netSecondIdx j) = ω₁ (circleDist i j) ∧
      Ω (netFirstIdx i) (netSecondIdx j) = ω₂ (circleDist i j) ∧
      Ω (netSecondIdx i) (netFirstIdx j) = ω₂ (circleDist i j)) ∧
    IsNetInterferenceDesign P bernoulliCoord (circleExposure hn) (circleAllTreated hn)
      (circleAllControl hn) (circleDepNbhd hn) (1 / 8) 10 0 0 := by
  intro πHalf P Ω ω₁ ω₂
  have hcyl (S : Finset (Fin n)) (b : Bool) :
      P.real {ω : Fin n → Bool | ∀ m ∈ S, ω m = b} = (1 / 2 : ℝ) ^ S.card := by
    rw [bernoulliDesignMeasure_real_finset_eq πHalf S b]
    calc ∏ m ∈ S, (if b = true then (πHalf m : ℝ) else 1 - (πHalf m : ℝ))
        = ∏ _m ∈ S, (1 / 2 : ℝ) :=
          Finset.prod_congr rfl fun _ _ ↦ by cases b <;> norm_num [πHalf]
      _ = (1 / 2 : ℝ) ^ S.card := Finset.prod_const _
  have hprob (b : Bool) (i : Fin n) :
      P.real {ω : Fin n → Bool | circleExposure hn i ω = fun _ ↦ b} = 1 / 8 := by
    rw [show {ω : Fin n → Bool | circleExposure hn i ω = fun _ ↦ b} =
        {ω : Fin n → Bool | ∀ m ∈ circleAdj hn i, ω m = b} from
          Set.ext fun ω ↦ circleExposure_eq_iff hn i ω b, hcyl, card_circleAdj hn i]; norm_num
  have hexp_iff (b : Bool) (m : Fin n) (ω : Fin n → Bool) :
      netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ b) m ω = true ↔
        circleExposure hn m ω = fun _ ↦ b := by
    simp only [netExpBool_apply, bernoulliCoord_apply, decide_eq_true_eq]
  have hexp_set (b : Bool) (i : Fin n) :
      {ω : Fin n → Bool |
          netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ b) i ω = true} =
        {ω : Fin n → Bool | circleExposure hn i ω = fun _ ↦ b} :=
    Set.ext (hexp_iff b i)
  have hsame (b : Bool) (i j : Fin n) :
      covariance (boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ b)) i)
        (boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ b)) j) P =
        ω₁ (circleDist i j) := by
    rw [covariance_boolIndicator_eq
      (measurable_netExpBool measurable_bernoulliCoord (circleExposure hn) (fun _ _ ↦ b)) i j,
      hexp_set b i, hexp_set b j, hprob b i, hprob b j]
    have hjoint : {ω : Fin n → Bool |
        netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ b) i ω = true ∧
          netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ b) j ω = true} =
        {ω : Fin n → Bool | ∀ m ∈ circleAdj hn i ∪ circleAdj hn j, ω m = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hexp_iff, circleExposure_eq_iff hn, Finset.mem_union]
      exact ⟨fun h m hm ↦ hm.elim (h.1 m) (h.2 m),
        fun h ↦ ⟨fun m hm ↦ h m (Or.inl hm), fun m hm ↦ h m (Or.inr hm)⟩⟩
    have hcard : (circleAdj hn i ∪ circleAdj hn j).card = 6 - (circleAdj hn i ∩ circleAdj hn j).card
        := by
      have hc := Finset.card_union_add_card_inter (circleAdj hn i) (circleAdj hn j)
      rw [card_circleAdj hn i, card_circleAdj hn j] at hc; omega
    rw [hjoint, hcyl, hcard, card_inter_circleAdj hn i j]; dsimp only [ω₁]; split_ifs <;> norm_num
  have hdep : HasDependencyNeighborhoods P
      (netD bernoulliCoord (circleExposure hn) (circleAllTreated hn) (circleAllControl hn))
      (circleDepNbhd hn) :=
    hasDependencyNeighborhoods_netD_of_local_bernoulli πHalf (circleExposure hn)
      (circleAllTreated hn) (circleAllControl hn) (circleAdj hn)
      (fun i _ _ h ↦ funext fun m ↦ h m.1 m.2) (circleDepNbhd hn)
      (fun k ↦ by simp [circleDepNbhd]) (fun k l ↦ by simp [circleDepNbhd, circleDist_comm])
      (fun k l hnot ↦ by
        simp only [circleDepNbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, card_inter_circleAdj hn]
        split_ifs <;> omega)
  have hd1 (m : Fin n) : netD bernoulliCoord (circleExposure hn) (circleAllTreated hn)
      (circleAllControl hn) (netFirstIdx m) =
      boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ true)) m :=
    funext (netD_netFirstIdx _ _ _ _ m)
  have hd0 (m : Fin n) : netD bernoulliCoord (circleExposure hn) (circleAllTreated hn)
      (circleAllControl hn) (netSecondIdx m) =
      boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ false)) m :=
    funext (netD_netSecondIdx _ _ _ _ m)
  have hcross (i j : Fin n) :
      covariance (boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ true)) i)
        (boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ false)) j) P =
        ω₂ (circleDist i j) := by
    dsimp only [ω₂]; split_ifs with hle
    · rw [covariance_eq_sub
        (memLp_two_boolIndicator (measurable_netExpBool measurable_bernoulliCoord
          (circleExposure hn) (fun _ _ ↦ true)) i)
        (memLp_two_boolIndicator (measurable_netExpBool measurable_bernoulliCoord
          (circleExposure hn) (fun _ _ ↦ false)) j),
        integral_boolIndicator_eq_measureReal (measurable_netExpBool measurable_bernoulliCoord
          (circleExposure hn) (fun _ _ ↦ true)) i,
        integral_boolIndicator_eq_measureReal (measurable_netExpBool measurable_bernoulliCoord
          (circleExposure hn) (fun _ _ ↦ false)) j,
        hexp_set true i, hexp_set false j, hprob true i, hprob false j]
      obtain ⟨m₀, hm₀⟩ : (circleAdj hn i ∩ circleAdj hn j).Nonempty := by
        rw [← Finset.card_pos, card_inter_circleAdj hn i j]; split_ifs <;> omega
      rw [Finset.mem_inter] at hm₀
      have hzero (ω : Fin n → Bool) :
          (boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ true)) i *
            boolIndicator (netExpBool bernoulliCoord (circleExposure hn) (fun _ _ ↦ false)) j) ω =
            0 := by
        simp only [Pi.mul_apply, boolIndicator_apply, netExpBool_apply, bernoulliCoord_apply]
        by_cases htr : circleExposure hn i ω = fun _ ↦ true
        · have hnc : ¬ circleExposure hn j ω = fun _ ↦ false := fun hc ↦ by
            have hmt := (circleExposure_eq_iff hn i ω true).mp htr m₀ hm₀.1
            have hmf := (circleExposure_eq_iff hn j ω false).mp hc m₀ hm₀.2
            rw [hmt] at hmf; exact Bool.noConfusion hmf
          simp [htr, hnc]
        · simp [htr]
      simp_rw [hzero]; rw [integral_zero]; norm_num
    · have hnot : netSecondIdx j ∉ circleDepNbhd hn (netFirstIdx i) := by
        simp [circleDepNbhd, hle]
      simpa [covMatrixOfRV_apply, hd1, hd0] using covMatrixOfRV_eq_zero_of_not_mem hdep
        (netD_mem_Icc bernoulliCoord (circleExposure hn) (circleAllTreated hn)
          (circleAllControl hn)) hnot
  have hp1 (i : Fin n) : netProb₁ P bernoulliCoord (circleExposure hn) (circleAllTreated hn) i =
      1 / 8 := by
    simp only [netProb₁_def, bernoulliCoord_apply, circleAllTreated_def]
    exact hprob true i
  have hp0 (i : Fin n) : netProb₀ P bernoulliCoord (circleExposure hn) (circleAllControl hn) i =
      1 / 8 := by
    simp only [netProb₀_def, bernoulliCoord_apply, circleAllControl_def]
    exact hprob false i
  refine ⟨hp1, hp0, fun i j ↦ ?_,
    ⟨by norm_num, le_rfl, zero_lt_one, fun i ↦ by rw [hp1 i]; norm_num,
      fun i ↦ by rw [hp0 i]; norm_num,
      by norm_num, le_rfl, zero_lt_one, measurable_bernoulliCoord, hdep,
      fun k ↦ by rw [card_circleDepNbhd hn k]; norm_num⟩⟩
  refine ⟨by simpa only [Ω, netOmega, covMatrixOfRV_apply, hd1] using hsame true i j,
    by simpa only [Ω, netOmega, covMatrixOfRV_apply, hd0] using hsame false i j,
    by simpa only [Ω, netOmega, covMatrixOfRV_apply, hd1, hd0] using hcross i j, by
      simp only [Ω, netOmega, covMatrixOfRV_apply, hd1, hd0]
      rw [covariance_comm, hcross j i, circleDist_comm]⟩

/-- Concrete non-trivial potential-outcome witness for `sutvaExposure` (`n > 0`):
`Yfull i w` depends strictly on `w i`, satisfies `HasKnownExposureMapping` and
`HasExposureOutcomes`, and yields distinct potential outcomes `Y₁ ≠ Y₀` (`∀ i, Y₁ i ≠ Y₀ i`). -/
theorem exists_hasKnownExposureMapping_sutva_witness {n : ℕ} (hn : 0 < n) :
    ∃ (Yfull : Fin n → (Fin n → Bool) → ℝ) (Y₁ Y₀ : Fin n → ℝ),
      HasKnownExposureMapping sutvaExposure Yfull ∧
      HasExposureOutcomes sutvaExposure Yfull (fun _ ↦ true) (fun _ ↦ false) Y₁ Y₀ ∧
      (∀ i : Fin n, Y₁ i ≠ Y₀ i) ∧
      Y₁ ≠ Y₀ := by
  let Y₁ : Fin n → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else -1
  let Y₀ : Fin n → ℝ := fun _ ↦ 0
  let Yfull : Fin n → (Fin n → Bool) → ℝ := fun i w ↦ if sutvaExposure i w then Y₁ i else Y₀ i
  refine ⟨Yfull, Y₁, Y₀, fun i w w' hw ↦ by simp only [Yfull, hw],
    ⟨fun i w hw ↦ by dsimp only [Yfull]; rw [hw]; simp,
     fun i w hw ↦ by dsimp only [Yfull]; rw [hw]; simp⟩,
    fun i ↦ by dsimp only [Y₁, Y₀]; split_ifs <;> norm_num, fun h ↦ ?_⟩
  have h0 := congrFun h ⟨0, hn⟩
  dsimp only [Y₁, Y₀] at h0
  norm_num at h0

/-- Concrete non-trivial potential-outcome witness for `circleExposure` (`n ≥ 5`):
`Yfull i w` averages the three closed-neighborhood indicators on `circleAdj hn i` with alternating
unit weights (exhibiting strict neighbor spillover), satisfies `HasKnownExposureMapping` and
`HasExposureOutcomes` at `(circleAllTreated hn, circleAllControl hn)`, and yields distinct
potential outcomes `Y₁ ≠ Y₀` (`∀ i, Y₁ i ≠ Y₀ i`). -/
theorem exists_hasKnownExposureMapping_circle_witness {n : ℕ} (hn : 5 ≤ n) :
    ∃ (Yfull : Fin n → (Fin n → Bool) → ℝ) (Y₁ Y₀ : Fin n → ℝ),
      HasKnownExposureMapping (circleExposure hn) Yfull ∧
      HasExposureOutcomes (circleExposure hn) Yfull
        (circleAllTreated hn) (circleAllControl hn) Y₁ Y₀ ∧
      (∀ i : Fin n, Y₁ i ≠ Y₀ i) ∧
      Y₁ ≠ Y₀ ∧
      (∃ i w, w i = false ∧ Yfull i w ≠ Y₀ i) := by
  let Y₁ : Fin n → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else -1
  let Y₀ : Fin n → ℝ := fun _ ↦ 0
  let Yfull : Fin n → (Fin n → Bool) → ℝ := fun i w ↦
    Y₁ i * ((∑ j : circleAdj hn i, if circleExposure hn i w j then (1 : ℝ) else 0) / 3)
  refine ⟨Yfull, Y₁, Y₀, fun i w w' hw ↦ by simp only [Yfull, hw],
    ⟨fun i w hw ↦ ?_, fun i w hw ↦ ?_⟩,
    fun i ↦ by dsimp only [Y₁, Y₀]; split_ifs <;> norm_num,
    fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; dsimp only [Y₁, Y₀] at h0; norm_num at h0, ?_⟩
  · simp only [Yfull, hw, circleAllTreated, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, card_circleAdj hn i, nsmul_eq_mul, mul_one]
    ring
  · simp only [Yfull, hw, circleAllControl, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
      zero_div, mul_zero, Y₀]
  · let i₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := circleNext hn i₀
    let w₀ : Fin n → Bool := fun j ↦ decide (j = j₁)
    have hne : i₀ ≠ j₁ := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [i₀, j₁, val_circleNext hn] at hv
      split_ifs at hv; omega
    have hw₀_i : w₀ i₀ = false := by simp [w₀, hne]
    have hj₁_mem : j₁ ∈ circleAdj hn i₀ := by simp [circleAdj, j₁]
    have hsum_ge : (1 : ℝ) ≤
        ∑ j : circleAdj hn i₀, if circleExposure hn i₀ w₀ j then (1 : ℝ) else 0 := by
      have hterm : (if circleExposure hn i₀ w₀ ⟨j₁, hj₁_mem⟩ then (1 : ℝ) else 0) = 1 := by
        simp [circleExposure, w₀]
      calc (1 : ℝ) = if circleExposure hn i₀ w₀ ⟨j₁, hj₁_mem⟩ then 1 else 0 := hterm.symm
        _ ≤ ∑ j : circleAdj hn i₀, if circleExposure hn i₀ w₀ j then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun j : circleAdj hn i₀ ↦ if circleExposure hn i₀ w₀ j then (1 : ℝ) else 0)
            (fun j _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_univ (⟨j₁, hj₁_mem⟩ : circleAdj hn i₀))
    refine ⟨i₀, w₀, hw₀_i, ?_⟩
    have hy1 : Y₁ i₀ = 1 := by simp [Y₁, i₀]
    have hpos : (1 : ℝ) / 3 ≤ Yfull i₀ w₀ := by
      rw [show Yfull i₀ w₀ = (∑ j : circleAdj hn i₀,
          if circleExposure hn i₀ w₀ j then (1 : ℝ) else 0) / 3 by simp [Yfull, hy1]]
      linarith
    have hne0 : Yfull i₀ w₀ ≠ 0 := by linarith
    simpa [Y₀] using hne0

end Examples


end Papers.arxiv_2608_15333
