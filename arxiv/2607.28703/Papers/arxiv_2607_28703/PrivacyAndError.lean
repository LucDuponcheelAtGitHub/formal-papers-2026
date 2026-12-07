module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Mahmudul Hasan, "Costs of
   Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting", arXiv:2607.28703 (v2),
   https://arxiv.org/abs/2607.28703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2607_28703.Prelims

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Stream Differential Privacy and Squared-Error Formulas for Matrix Mechanisms

This module formalizes unit-$\ell_1$ stream adjacency, pure $\varepsilon$-differential privacy on
$\mathbb{R}^n$, the $\ell_1$-sensitivity characterization $\|R\|_{1 \to 1}$, the Laplace matrix
mechanism $\mathcal{M}_{L, R}(x) = L(Rx + Z)$, its pure $\varepsilon$-differential privacy
guarantee, exact coordinatewise, worst-case ($\mathrm{MaxSE}$), and mean ($\mathrm{MeanSE}$)
squared-error formulas, and the resulting infimum error characterizations in terms of $\ctwo(T_n)$
and $\cfrob(T_n)$, all under standard Lean axioms.

## Main declarations

- `AdjacentStreams`, `IsPureStreamDP`, `isPureStreamDP_iff_isApproxIndistinguishable`:
  unit-$\ell_1$ stream adjacency and pure $\varepsilon$-differential privacy on $\mathbb{R}^n$.
- `vecL1Norm_mulVec_le_normOneToOne`, `l1Sensitivity_eq_normOneToOne`: $\ell_1$-sensitivity of a
  linear query matrix $R \in \mathbb{R}^{r \times n}$.
- `laplaceMatrixMechanism`, `isProbabilityMeasure_laplaceMatrixMechanism`,
  `isPureStreamDP_laplaceMatrixMechanism`: the Laplace matrix mechanism for factorizations
  $L R = T_n$ ($n \ge 1$, $\varepsilon > 0$) and its pure $\varepsilon$-DP guarantee.
- `coordMSE`, `maxSE`, `meanSE`, `coordMSE_laplaceMatrixMechanism`,
  `maxSE_laplaceMatrixMechanism`, `meanSE_laplaceMatrixMechanism`,
  `inf_maxSE_laplaceMatrixMechanism`, `inf_meanSE_laplaceMatrixMechanism`: measure-theoretic
  squared-error criteria, exact fixed-factorization formulas, and optimized error infima.
- `laplaceMatrixMechanism_two_witness`: concrete non-vacuity witness at $n = 2$, $\varepsilon = 1$.

## Source correspondence

- `Paper.tex`:
  - Definition `3.1` (`\label{def:dp}`, Eq. `\label{eq:dp}`): `AdjacentStreams`,
    `IsPureStreamDP`.
  - Lemma `3.2` (`\label{lem:sensitivity}`, Eq. `\label{eq:sensitivity}`):
    `vecL1Norm_mulVec_le_normOneToOne`, `l1Sensitivity_eq_normOneToOne`.
  - Eq. `(3.5)` (`\label{eq:mechanism}`) and Proposition `3.3` (`\label{prop:privacy}`):
    `laplaceMatrixMechanism`, `isProbabilityMeasure_laplaceMatrixMechanism`,
    `isPureStreamDP_laplaceMatrixMechanism`.
  - Eqs. `(3.6)`--`(3.7)` (`\label{eq:maxse-def}`, `\label{eq:meanse-def}`): `coordMSE`, `maxSE`,
    `meanSE`.
  - Proposition `3.5` (`\label{prop:error}`, Eqs. `\label{eq:maxse-fixed}`,
    `\label{eq:meanse-fixed}`, `\label{eq:optimized-errors}`):
    `coordMSE_laplaceMatrixMechanism`, `maxSE_laplaceMatrixMechanism`,
    `meanSE_laplaceMatrixMechanism`, `inf_maxSE_laplaceMatrixMechanism`,
    `inf_meanSE_laplaceMatrixMechanism`.
  - Remark `3.6` (`\label{rem:two-step-errors}`): `laplaceMatrixMechanism_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

noncomputable section

/-! ### 1. Stream Adjacency and Pure Differential Privacy -/

section StreamPrivacy

/-- Two real streams $x, x' \in \mathbb{R}^n$ are adjacent when $\|x - x'\|_1 \le 1$. -/
def AdjacentStreams {n : ℕ} (x x' : Fin n → ℝ) : Prop :=
  vecL1Norm (x - x') ≤ 1

/-- Definitional expansion of `AdjacentStreams`. -/
theorem adjacentStreams_def {n : ℕ} (x x' : Fin n → ℝ) :
    AdjacentStreams x x' = (vecL1Norm (x - x') ≤ 1) := rfl

/-- Characterization of `AdjacentStreams` by the $\ell_1$ norm of the difference. -/
@[simp, grind =] theorem adjacentStreams_iff {n : ℕ} (x x' : Fin n → ℝ) :
    AdjacentStreams x x' ↔ vecL1Norm (x - x') ≤ 1 := Iff.rfl

/-- Every stream is adjacent to itself. -/
theorem adjacentStreams_refl {n : ℕ} (x : Fin n → ℝ) : AdjacentStreams x x := by
  rw [adjacentStreams_iff, sub_self, vecL1Norm_def]
  simp

/-- Stream adjacency is symmetric: if $x \sim x'$, then $x' \sim x$. -/
theorem adjacentStreams_symm {n : ℕ} {x x' : Fin n → ℝ} (h : AdjacentStreams x x') :
    AdjacentStreams x' x := by
  rw [adjacentStreams_iff] at h ⊢
  have hcomm : vecL1Norm (x' - x) = vecL1Norm (x - x') := by
    rw [vecL1Norm_def, vecL1Norm_def]
    simp only [Pi.sub_apply, abs_sub_comm]
  exact hcomm ▸ h

alias AdjacentStreams.symm := adjacentStreams_symm

/-- A randomized mechanism $\mathcal{M} : \mathbb{R}^n \to \mathrm{Measure}(\mathbb{R}^n)$ is
pure $\varepsilon$-differentially private if $\mathcal{M}(x)(S) \le e^\varepsilon
\mathcal{M}(x')(S)$ for all adjacent streams $x \sim x'$ and all measurable sets
$S \subseteq \mathbb{R}^n$. -/
def IsPureStreamDP {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) (ε : ℝ) : Prop :=
  ∀ ⦃x x' : Fin n → ℝ⦄, AdjacentStreams x x' →
    ∀ S : Set (Fin n → ℝ), MeasurableSet S → (M x).real S ≤ Real.exp ε * (M x').real S

/-- Definitional expansion of `IsPureStreamDP`. -/
theorem isPureStreamDP_def {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) (ε : ℝ) :
    IsPureStreamDP M ε =
      (∀ ⦃x x' : Fin n → ℝ⦄, AdjacentStreams x x' →
        ∀ S : Set (Fin n → ℝ), MeasurableSet S →
          (M x).real S ≤ Real.exp ε * (M x').real S) := rfl

/-- Characterization of `IsPureStreamDP`. -/
theorem isPureStreamDP_iff {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) (ε : ℝ) :
    IsPureStreamDP M ε ↔
      ∀ ⦃x x' : Fin n → ℝ⦄, AdjacentStreams x x' →
        ∀ S : Set (Fin n → ℝ), MeasurableSet S →
          (M x).real S ≤ Real.exp ε * (M x').real S := Iff.rfl

/-- For probability-measure-valued mechanisms, pure $\varepsilon$-differential privacy is
equivalent to $(\varepsilon, 0)$-approximate indistinguishability on every pair of adjacent
streams. -/
theorem isPureStreamDP_iff_isApproxIndistinguishable {n : ℕ}
    (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) (ε : ℝ)
    (hProb : ∀ x : Fin n → ℝ, IsProbabilityMeasure (M x)) :
    IsPureStreamDP M ε ↔
      ∀ x x' : Fin n → ℝ, AdjacentStreams x x' →
        InformationTheory.IsApproxIndistinguishable ε 0 (M x) (M x') := by
  refine ⟨fun hDP x x' hAdj ↦ ?_, fun hInd x x' hAdj S hS ↦ ?_⟩
  · have _ : IsProbabilityMeasure (M x) := hProb x
    have _ : IsProbabilityMeasure (M x') := hProb x'
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨hDP hAdj S hS, hDP (adjacentStreams_symm hAdj) S hS⟩
  · have hReal := (hInd x x' hAdj).approxIndistinguishableReal hS
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero] at hReal
    exact hReal.1

end StreamPrivacy

/-! ### 2. L1 Sensitivity of a Matrix Factor -/

section Sensitivity

/-- Submultiplicativity of the $\ell_1$ vector norm under matrix multiplication:
$\|R d\|_1 \le \|R\|_{1 \to 1} \|d\|_1$. -/
theorem vecL1Norm_mulVec_le_normOneToOne {r n : ℕ}
    (R : Matrix (Fin r) (Fin n) ℝ) (d : Fin n → ℝ) :
    vecL1Norm (R *ᵥ d) ≤ normOneToOne R * vecL1Norm d := by
  rw [vecL1Norm_def, vecL1Norm_def]
  calc ∑ i : Fin r, |(R *ᵥ d) i|
      = ∑ i : Fin r, |∑ j : Fin n, R i j * d j| := by
        simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin r, ∑ j : Fin n, |R i j * d j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin r, ∑ j : Fin n, |R i j| * |d j| :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ = ∑ j : Fin n, ∑ i : Fin r, |R i j| * |d j| := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin r, |R i j|) * |d j| :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin n, normOneToOne R * |d j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (sum_abs_col_le_normOneToOne R j) (abs_nonneg (d j))
    _ = normOneToOne R * ∑ j : Fin n, |d j| := (Finset.mul_sum _ _ _).symm

/-- The unit-$\ell_1$ sensitivity $\sup_{\|d\|_1 \le 1} \|R d\|_1$ of a matrix
$R \in \mathbb{R}^{r \times n}$ equals $\|R\|_{1 \to 1}$. -/
theorem l1Sensitivity_eq_normOneToOne {r n : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) :
    sSup { s : ℝ | ∃ d : Fin n → ℝ,
      vecL1Norm d ≤ 1 ∧ s = vecL1Norm (R *ᵥ d) } = normOneToOne R := by
  let S : Set ℝ := { s : ℝ | ∃ d : Fin n → ℝ,
    vecL1Norm d ≤ 1 ∧ s = vecL1Norm (R *ᵥ d) }
  have hS_ne : S.Nonempty := ⟨vecL1Norm (R *ᵥ 0), 0, by
    rw [vecL1Norm_def]; simp, rfl⟩
  have hS_ub : ∀ s ∈ S, s ≤ normOneToOne R := by
    rintro _ ⟨d, hd, rfl⟩
    calc vecL1Norm (R *ᵥ d)
        ≤ normOneToOne R * vecL1Norm d := vecL1Norm_mulVec_le_normOneToOne R d
      _ ≤ normOneToOne R * 1 := mul_le_mul_of_nonneg_left hd (normOneToOne_nonneg R)
      _ = normOneToOne R := mul_one _
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle0 : normOneToOne R ≤ 0 :=
      (normOneToOne_le_iff R le_rfl).mpr fun j ↦ j.elim0
    exact hle0.trans (Real.sSup_nonneg fun _ ⟨d, _, hs⟩ ↦ hs ▸ vecL1Norm_nonneg _)
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j₀, hj₀⟩ := exists_col_sum_abs_eq_normOneToOne R
    let d : Fin n → ℝ := Pi.single j₀ 1
    have hd_norm : vecL1Norm d ≤ 1 := by
      rw [vecL1Norm_def, Finset.sum_eq_single j₀]
      · simp [d]
      · intro j _ hj; simp [d, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hmul : vecL1Norm (R *ᵥ d) = normOneToOne R := by
      rw [vecL1Norm_def, ← hj₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcol : (R *ᵥ d) i = R i j₀ := by
        simp only [Matrix.mulVec, dotProduct, d]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hcol]
    exact le_csSup ⟨normOneToOne R, hS_ub⟩ ⟨d, hd_norm, hmul.symm⟩

end Sensitivity

/-! ### 3. The Laplace Matrix Mechanism and Pure Differential Privacy -/

section LaplaceMatrixMechanism

/-- The additive Laplace matrix mechanism $\mathcal{M}_{L, R}(x) = L(Rx + Z)$ for a
factorization $L R = T_n$, where the coordinates of $Z \in \mathbb{R}^r$ are independent
centered Laplace random variables of scale $\|R\|_{1 \to 1} / \varepsilon$. -/
def laplaceMatrixMechanism {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) (ε : ℝ) (x : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (InformationTheory.laplacePiMeasure (R *ᵥ x) (normOneToOne R / ε)).map (fun z ↦ L *ᵥ z)

/-- Definitional expansion of `laplaceMatrixMechanism`. -/
theorem laplaceMatrixMechanism_def {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    laplaceMatrixMechanism L R ε x =
      (InformationTheory.laplacePiMeasure (R *ᵥ x) (normOneToOne R / ε)).map
        (fun z ↦ L *ᵥ z) := rfl

private lemma measurable_mulVec {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ) :
    Measurable (fun z : Fin r → ℝ ↦ L *ᵥ z) := by
  refine Measurable.of_eval fun i ↦ Continuous.measurable ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma normOneToOne_pos_of_mul_eq_prefixMatrix {n r : ℕ}
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hn : 1 ≤ n) (hLR : L * R = prefixMatrix n) : 0 < normOneToOne R := by
  have hR : R ≠ 0 := by
    intro h0
    have hmul : L * R = 0 := by rw [h0, Matrix.mul_zero]
    exact prefixMatrix_ne_zero hn (hLR.symm.trans hmul)
  by_contra! hle
  apply hR
  ext q j
  exact abs_eq_zero.mp (le_antisymm ((abs_apply_le_normOneToOne R q j).trans hle) (abs_nonneg _))

/-- For $n \ge 1$, $\varepsilon > 0$, and any factorization $L R = T_n$,
`laplaceMatrixMechanism L R ε x` is a probability measure for every stream $x \in \mathbb{R}^n$. -/
theorem isProbabilityMeasure_laplaceMatrixMechanism {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hLR : L * R = prefixMatrix n)
    (x : Fin n → ℝ) :
    IsProbabilityMeasure (laplaceMatrixMechanism L R ε x) := by
  have hb : 0 < normOneToOne R / ε :=
    div_pos (normOneToOne_pos_of_mul_eq_prefixMatrix hn hLR) hε
  have _ : IsProbabilityMeasure
      (InformationTheory.laplacePiMeasure (R *ᵥ x) (normOneToOne R / ε)) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb (R *ᵥ x)
  rw [laplaceMatrixMechanism_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_mulVec L).aemeasurable).mpr inferInstance

/-- For every $\varepsilon > 0$, $n \ge 1$, and every real factorization $L R = T_n$, the Laplace
matrix mechanism $\mathcal{M}_{L, R}$ is pure $\varepsilon$-differentially private. -/
theorem isPureStreamDP_laplaceMatrixMechanism {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hLR : L * R = prefixMatrix n) :
    IsPureStreamDP (laplaceMatrixMechanism L R ε) ε := by
  rw [isPureStreamDP_iff_isApproxIndistinguishable _ ε
    (isProbabilityMeasure_laplaceMatrixMechanism L R hn hε hLR)]
  intro x x' hAdj
  have hR_pos : 0 < normOneToOne R := normOneToOne_pos_of_mul_eq_prefixMatrix hn hLR
  have hb : 0 < normOneToOne R / ε := div_pos hR_pos hε
  have hsens : (∑ q : Fin r, |(R *ᵥ x) q - (R *ᵥ x') q|) / (normOneToOne R / ε) ≤ ε := by
    have hsum : ∑ q : Fin r, |(R *ᵥ x) q - (R *ᵥ x') q| ≤ normOneToOne R := by
      have hsub : ∀ q : Fin r, (R *ᵥ x) q - (R *ᵥ x') q = (R *ᵥ (x - x')) q :=
        fun q ↦ by simp [Matrix.mulVec_sub]
      calc ∑ q : Fin r, |(R *ᵥ x) q - (R *ᵥ x') q|
          = ∑ q : Fin r, |(R *ᵥ (x - x')) q| := Finset.sum_congr rfl fun q _ ↦ by rw [hsub q]
        _ = vecL1Norm (R *ᵥ (x - x')) := (vecL1Norm_def (R *ᵥ (x - x'))).symm
        _ ≤ normOneToOne R * vecL1Norm (x - x') :=
            vecL1Norm_mulVec_le_normOneToOne R (x - x')
        _ ≤ normOneToOne R * 1 :=
            mul_le_mul_of_nonneg_left ((adjacentStreams_iff x x').mp hAdj) hR_pos.le
        _ = normOneToOne R := mul_one _
    calc (∑ q : Fin r, |(R *ᵥ x) q - (R *ᵥ x') q|) / (normOneToOne R / ε)
        ≤ normOneToOne R / (normOneToOne R / ε) := div_le_div_of_nonneg_right hsum hb.le
      _ = ε := by field_simp [hR_pos.ne', hε.ne']
  have hpi :=
    (InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb (R *ᵥ x) (R *ᵥ x')).mono
      hsens le_rfl
  rw [laplaceMatrixMechanism_def, laplaceMatrixMechanism_def]
  exact hpi.map (measurable_mulVec L)

end LaplaceMatrixMechanism

/-! ### 4. Coordinate, Worst-Case, and Mean Squared Errors -/

section SquaredError

/-- Per-coordinate mean squared error $\mathbb{E}[(\mathcal{M}(x)_i - (T_n x)_i)^2]$ of a
randomized mechanism $\mathcal{M}$ on stream $x \in \mathbb{R}^n$ at coordinate $i$. -/
def coordMSE {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ y : Fin n → ℝ, (y i - (prefixMatrix n *ᵥ x) i) ^ 2 ∂(M x)

/-- Definitional expansion of `coordMSE`. -/
theorem coordMSE_def {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) :
    coordMSE M x i = ∫ y : Fin n → ℝ, (y i - (prefixMatrix n *ᵥ x) i) ^ 2 ∂(M x) := rfl

/-- Nonnegativity of `coordMSE`. -/
theorem coordMSE_nonneg {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) : 0 ≤ coordMSE M x i :=
  MeasureTheory.integral_nonneg fun y ↦ sq_nonneg (y i - (prefixMatrix n *ᵥ x) i)

/-- Worst-case per-coordinate squared error
$\mathrm{MaxSE}(\mathcal{M}, n) = \sup_{x \in \mathbb{R}^n} \max_{i}
\mathbb{E}[(\mathcal{M}(x)_i - (T_n x)_i)^2]$. -/
def maxSE {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) : ℝ :=
  sSup { s : ℝ | ∃ x : Fin n → ℝ,
    s = ↑(Finset.univ.sup fun i : Fin n ↦ Real.toNNReal (coordMSE M x i)) }

/-- Definitional expansion of `maxSE`. -/
theorem maxSE_def {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) :
    maxSE M = sSup { s : ℝ | ∃ x : Fin n → ℝ,
      s = ↑(Finset.univ.sup fun i : Fin n ↦ Real.toNNReal (coordMSE M x i)) } := rfl

/-- Nonnegativity of `maxSE`. -/
theorem maxSE_nonneg {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) : 0 ≤ maxSE M :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ NNReal.coe_nonneg _

/-- Mean per-coordinate squared error
$\mathrm{MeanSE}(\mathcal{M}, n) = \sup_{x \in \mathbb{R}^n} \frac{1}{n}
\mathbb{E}[\|\mathcal{M}(x) - T_n x\|_2^2]$. -/
def meanSE {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) : ℝ :=
  sSup { s : ℝ | ∃ x : Fin n → ℝ,
    s = (1 / (n : ℝ)) * ∫ y : Fin n → ℝ, ∑ i : Fin n,
      (y i - (prefixMatrix n *ᵥ x) i) ^ 2 ∂(M x) }

/-- Definitional expansion of `meanSE`. -/
theorem meanSE_def {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) :
    meanSE M = sSup { s : ℝ | ∃ x : Fin n → ℝ,
      s = (1 / (n : ℝ)) * ∫ y : Fin n → ℝ, ∑ i : Fin n,
        (y i - (prefixMatrix n *ᵥ x) i) ^ 2 ∂(M x) } := rfl

/-- Nonnegativity of `meanSE`. -/
theorem meanSE_nonneg {n : ℕ} (M : (Fin n → ℝ) → Measure (Fin n → ℝ)) : 0 ≤ meanSE M :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦
    hx ▸ mul_nonneg (by positivity)
      (MeasureTheory.integral_nonneg fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

private lemma laplaceMatrixMechanism_eq_map_centered {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hLR : L * R = prefixMatrix n) (ε : ℝ) (x : Fin n → ℝ) :
    laplaceMatrixMechanism L R ε x =
      (InformationTheory.laplacePiMeasure 0 (normOneToOne R / ε)).map
        (fun w ↦ L *ᵥ w + prefixMatrix n *ᵥ x) := by
  rw [laplaceMatrixMechanism_def]
  have hadd : InformationTheory.laplacePiMeasure (R *ᵥ x) (normOneToOne R / ε) =
      (InformationTheory.laplacePiMeasure 0 (normOneToOne R / ε)).map (fun w ↦ w + R *ᵥ x) := by
    rw [InformationTheory.laplacePiMeasure_map_add_const, zero_add]
  have hshift : Measurable (fun w : Fin r → ℝ ↦ w + R *ᵥ x) :=
    (continuous_id.add continuous_const).measurable
  rw [hadd, Measure.map_map (measurable_mulVec L) hshift]
  congr 1
  ext w
  dsimp only [Function.comp_apply]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLR]

private lemma integrable_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_and_integral_mulVec_sq_laplacePiMeasure {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) {b : ℝ} (hb : 0 < b) (i : Fin n) :
    Integrable (fun w : Fin r → ℝ ↦ (L *ᵥ w) i ^ 2)
        (InformationTheory.laplacePiMeasure 0 b) ∧
      ∫ w : Fin r → ℝ, (L *ᵥ w) i ^ 2 ∂(InformationTheory.laplacePiMeasure 0 b) =
        2 * b ^ 2 * ∑ q : Fin r, L i q ^ 2 := by
  let μ₀ : Measure (Fin r → ℝ) := InformationTheory.laplacePiMeasure 0 b
  have _ : ∀ q : Fin r,
      IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure ((0 : Fin r → ℝ) q) b) :=
    fun q ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  have hIndep : ProbabilityTheory.iIndepFun (fun q (w : Fin r → ℝ) ↦ w q) μ₀ := by
    dsimp only [μ₀]
    rw [InformationTheory.laplacePiMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) fun _ ↦ measurable_id.aemeasurable
  have hcoord : ∀ q : Fin r, Integrable (fun w : Fin r → ℝ ↦ w q) μ₀ :=
    integrable_pi_iff.mp (InformationTheory.integrable_id_laplacePiMeasure 0 b)
  have hmean : ∀ q : Fin r, ∫ w : Fin r → ℝ, w q ∂μ₀ = 0 := by
    intro q
    rw [← eval_integral hcoord q, InformationTheory.integral_id_laplacePiMeasure hb 0]
    simp
  have hdiag_int : ∀ q : Fin r, Integrable (fun w : Fin r → ℝ ↦ w q * w q) μ₀ := by
    intro q
    have h2 : Integrable (fun y : ℝ ↦ (y - (0 : Fin r → ℝ) q) ^ 2)
        (TauCeti.Probability.laplaceMeasure ((0 : Fin r → ℝ) q) b) := by
      simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2
    rw [← InformationTheory.laplacePiMeasure_map_eval hb (0 : Fin r → ℝ) q] at h2
    have hsq := (integrable_map_measure h2.aestronglyMeasurable
      (measurable_pi_apply q).aemeasurable).mp h2
    refine hsq.congr (ae_of_all _ fun w ↦ ?_)
    simp [sq]
  have hprod_int : ∀ q q' : Fin r, Integrable (fun w : Fin r → ℝ ↦ w q * w q') μ₀ := by
    intro q q'
    by_cases hqq' : q = q'
    · subst hqq'; exact hdiag_int q
    · exact (hIndep.indepFun hqq').integrable_mul (hcoord q) (hcoord q')
  have hprod_val : ∀ q q' : Fin r,
      ∫ w : Fin r → ℝ, w q * w q' ∂μ₀ = if q = q' then 2 * b ^ 2 else 0 := by
    intro q q'
    split_ifs with hqq'
    · subst hqq'
      have hsq : (fun w : Fin r → ℝ ↦ w q * w q) =
          fun w ↦ (w q - (0 : Fin r → ℝ) q) ^ 2 := by
        ext w; simp [sq]
      rw [hsq, InformationTheory.integral_sq_sub_laplacePiMeasure hb 0 q]
    · have hind := hIndep.indepFun hqq'
      rw [hind.integral_fun_mul_eq_mul_integral
        (continuous_apply q).aestronglyMeasurable
        (continuous_apply q').aestronglyMeasurable, hmean q, hmean q', mul_zero]
  have hexpand : (fun w : Fin r → ℝ ↦ (L *ᵥ w) i ^ 2) =
      fun w ↦ ∑ q : Fin r, ∑ q' : Fin r, (L i q * L i q') * (w q * w q') := by
    ext w
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    ring
  have hterm_int : ∀ q q' : Fin r,
      Integrable (fun w : Fin r → ℝ ↦ (L i q * L i q') * (w q * w q')) μ₀ :=
    fun q q' ↦ (hprod_int q q').const_mul (L i q * L i q')
  refine ⟨?_, ?_⟩
  · rw [hexpand]
    exact integrable_sum_of_forall Finset.univ _ fun q _ ↦
      integrable_sum_of_forall Finset.univ _ fun q' _ ↦ hterm_int q q'
  · rw [hexpand, integral_finsetSum Finset.univ fun q _ ↦
      integrable_sum_of_forall Finset.univ _ fun q' _ ↦ hterm_int q q']
    calc ∑ q : Fin r, ∫ w : Fin r → ℝ, ∑ q' : Fin r, (L i q * L i q') * (w q * w q') ∂μ₀
        = ∑ q : Fin r, ∑ q' : Fin r,
            ∫ w : Fin r → ℝ, (L i q * L i q') * (w q * w q') ∂μ₀ :=
          Finset.sum_congr rfl fun q _ ↦
            integral_finsetSum Finset.univ fun q' _ ↦ hterm_int q q'
      _ = ∑ q : Fin r, ∑ q' : Fin r,
            (L i q * L i q') * ∫ w : Fin r → ℝ, w q * w q' ∂μ₀ :=
          Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun q' _ ↦ integral_const_mul _ _
      _ = ∑ q : Fin r, (L i q * L i q) * (2 * b ^ 2) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_eq_single q]
          · simp [hprod_val]
          · intro q' _ hne; simp [hprod_val, hne.symm]
          · intro h; exact absurd (Finset.mem_univ q) h
      _ = 2 * b ^ 2 * ∑ q : Fin r, L i q ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma integrable_coordMSE_laplaceMatrixMechanism {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hLR : L * R = prefixMatrix n)
    (x : Fin n → ℝ) (i : Fin n) :
    Integrable (fun y : Fin n → ℝ ↦ (y i - (prefixMatrix n *ᵥ x) i) ^ 2)
      (laplaceMatrixMechanism L R ε x) := by
  have hb : 0 < normOneToOne R / ε :=
    div_pos (normOneToOne_pos_of_mul_eq_prefixMatrix hn hLR) hε
  rw [laplaceMatrixMechanism_eq_map_centered L R hLR ε x]
  have hm : AEMeasurable (fun w : Fin r → ℝ ↦ L *ᵥ w + prefixMatrix n *ᵥ x)
      (InformationTheory.laplacePiMeasure 0 (normOneToOne R / ε)) :=
    ((measurable_mulVec L).add_const (prefixMatrix n *ᵥ x)).aemeasurable
  have hf : Continuous fun y : Fin n → ℝ ↦ (y i - (prefixMatrix n *ᵥ x) i) ^ 2 := by fun_prop
  refine (integrable_map_measure hf.aestronglyMeasurable hm).mpr ?_
  have hint := (integrable_and_integral_mulVec_sq_laplacePiMeasure L hb i).1
  refine hint.congr (ae_of_all _ fun w ↦ ?_)
  simp

/-- Exact per-coordinate mean squared error of the Laplace matrix mechanism: for $n \ge 1$,
$\varepsilon > 0$, and $L R = T_n$,
$\mathbb{E}[(\mathcal{M}_{L, R}(x)_i - (T_n x)_i)^2] =
\frac{2}{\varepsilon^2} \|L_{i, \cdot}\|_2^2 \|R\|_{1 \to 1}^2$. -/
theorem coordMSE_laplaceMatrixMechanism {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hLR : L * R = prefixMatrix n)
    (x : Fin n → ℝ) (i : Fin n) :
    coordMSE (laplaceMatrixMechanism L R ε) x i =
      (2 / ε ^ 2) * (∑ q : Fin r, L i q ^ 2) * (normOneToOne R) ^ 2 := by
  have hb : 0 < normOneToOne R / ε :=
    div_pos (normOneToOne_pos_of_mul_eq_prefixMatrix hn hLR) hε
  rw [coordMSE_def, laplaceMatrixMechanism_eq_map_centered L R hLR ε x]
  have hm : AEMeasurable (fun w : Fin r → ℝ ↦ L *ᵥ w + prefixMatrix n *ᵥ x)
      (InformationTheory.laplacePiMeasure 0 (normOneToOne R / ε)) :=
    ((measurable_mulVec L).add_const (prefixMatrix n *ᵥ x)).aemeasurable
  have hf : Continuous fun y : Fin n → ℝ ↦ (y i - (prefixMatrix n *ᵥ x) i) ^ 2 := by fun_prop
  rw [integral_map hm hf.aestronglyMeasurable]
  simp only [Pi.add_apply, add_sub_cancel_right]
  rw [(integrable_and_integral_mulVec_sq_laplacePiMeasure L hb i).2]
  ring

/-- Exact worst-case per-coordinate squared error of the Laplace matrix mechanism: for $n \ge 1$,
$\varepsilon > 0$, and $L R = T_n$,
$\mathrm{MaxSE}(\mathcal{M}_{L, R}, n) =
\frac{2}{\varepsilon^2} \|L\|_{2 \to \infty}^2 \|R\|_{1 \to 1}^2$. -/
theorem maxSE_laplaceMatrixMechanism {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hLR : L * R = prefixMatrix n) :
    maxSE (laplaceMatrixMechanism L R ε) =
      (2 / ε ^ 2) * (normTwoToInfty L) ^ 2 * (normOneToOne R) ^ 2 := by
  let C : ℝ := (2 / ε ^ 2) * (normOneToOne R) ^ 2
  have hC : 0 ≤ C := by positivity
  have hconst : ∀ (x : Fin n → ℝ) (i : Fin n),
      coordMSE (laplaceMatrixMechanism L R ε) x i = C * ∑ q : Fin r, L i q ^ 2 := by
    intro x i
    rw [coordMSE_laplaceMatrixMechanism L R hn hε hLR x i]
    dsimp [C]
    ring
  rw [maxSE_def]
  have hset : { s : ℝ | ∃ x : Fin n → ℝ,
      s = ↑(Finset.univ.sup fun i : Fin n ↦
        Real.toNNReal (coordMSE (laplaceMatrixMechanism L R ε) x i)) } =
      { C * (normTwoToInfty L) ^ 2 } := by
    have hsup : ↑(Finset.univ.sup fun i : Fin n ↦
        Real.toNNReal (C * ∑ q : Fin r, L i q ^ 2)) = C * (normTwoToInfty L) ^ 2 := by
      refine le_antisymm ?_ ?_
      · rw [← Real.coe_toNNReal (C * (normTwoToInfty L) ^ 2) (by positivity), NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ ↦ ?_
        exact Real.toNNReal_le_toNNReal
          (mul_le_mul_of_nonneg_left (sum_sq_row_le_normTwoToInfty_sq L i) hC)
      · let i₀ : Fin n := ⟨0, hn⟩
        obtain ⟨iMax, -, hiMax⟩ := Finset.exists_mem_eq_sup Finset.univ
          ⟨i₀, Finset.mem_univ i₀⟩
          (fun i : Fin n ↦ Real.toNNReal (C * ∑ q : Fin r, L i q ^ 2))
        have hrow_le : ∀ i : Fin n, Real.sqrt (∑ q : Fin r, L i q ^ 2) ≤
            Real.sqrt (∑ q : Fin r, L iMax q ^ 2) := by
          intro i
          refine Real.sqrt_le_sqrt ?_
          rcases eq_or_lt_of_le hC with hC0 | hCpos
          · have hR0 : normOneToOne R = 0 := by
              have hC0' : (2 / ε ^ 2) * (normOneToOne R) ^ 2 = 0 := hC0.symm
              rcases mul_eq_zero.mp hC0' with h2 | hRsq
              · exact absurd h2 (by positivity)
              · exact sq_eq_zero_iff.mp hRsq
            exact absurd hR0 (normOneToOne_pos_of_mul_eq_prefixMatrix hn hLR).ne'
          · have hle_nn := Finset.le_sup (f := fun j : Fin n ↦
              Real.toNNReal (C * ∑ q : Fin r, L j q ^ 2)) (Finset.mem_univ i)
            rw [hiMax] at hle_nn
            have hle_real := NNReal.coe_le_coe.mpr hle_nn
            rw [Real.coe_toNNReal _ (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
              Real.coe_toNNReal _ (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
              at hle_real
            exact le_of_mul_le_mul_left hle_real hCpos
        have hnorm_le : normTwoToInfty L ≤ Real.sqrt (∑ q : Fin r, L iMax q ^ 2) :=
          (normTwoToInfty_le_iff L (Real.sqrt_nonneg _)).mpr hrow_le
        have hsq_le : (normTwoToInfty L) ^ 2 ≤ ∑ q : Fin r, L iMax q ^ 2 := by
          calc (normTwoToInfty L) ^ 2
              ≤ (Real.sqrt (∑ q : Fin r, L iMax q ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (normTwoToInfty_nonneg L) hnorm_le 2
            _ = ∑ q : Fin r, L iMax q ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc C * (normTwoToInfty L) ^ 2
            ≤ C * ∑ q : Fin r, L iMax q ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC
          _ = ↑(Real.toNNReal (C * ∑ q : Fin r, L iMax q ^ 2)) :=
              (Real.coe_toNNReal _ (mul_nonneg hC
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).symm
          _ = ↑(Finset.univ.sup fun i : Fin n ↦
                Real.toNNReal (C * ∑ q : Fin r, L i q ^ 2)) := by rw [← hiMax]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, by simp_rw [hconst]; rw [hsup, h]⟩⟩
    rintro ⟨x, rfl⟩
    simp_rw [hconst]
    exact hsup
  rw [hset, csSup_singleton]
  dsimp [C]
  ring

/-- Exact mean per-coordinate squared error of the Laplace matrix mechanism: for $n \ge 1$,
$\varepsilon > 0$, and $L R = T_n$,
$\mathrm{MeanSE}(\mathcal{M}_{L, R}, n) =
\frac{2}{n \varepsilon^2} \|L\|_{\mathrm{F}}^2 \|R\|_{1 \to 1}^2$. -/
theorem meanSE_laplaceMatrixMechanism {n r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hLR : L * R = prefixMatrix n) :
    meanSE (laplaceMatrixMechanism L R ε) =
      (2 / ((n : ℝ) * ε ^ 2)) * (frobeniusNorm L) ^ 2 * (normOneToOne R) ^ 2 := by
  rw [meanSE_def]
  have hint_eq : ∀ x : Fin n → ℝ,
      (∫ y : Fin n → ℝ, ∑ i : Fin n, (y i - (prefixMatrix n *ᵥ x) i) ^ 2
        ∂(laplaceMatrixMechanism L R ε x)) =
        (2 / ε ^ 2) * (frobeniusNorm L) ^ 2 * (normOneToOne R) ^ 2 := by
    intro x
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_coordMSE_laplaceMatrixMechanism L R hn hε hLR x i]
    simp_rw [← coordMSE_def, coordMSE_laplaceMatrixMechanism L R hn hε hLR x]
    rw [frobeniusNorm_sq_eq_sum_sq, ← Finset.sum_mul, ← Finset.mul_sum]
  have hset : { s : ℝ | ∃ x : Fin n → ℝ,
      s = (1 / (n : ℝ)) * ∫ y : Fin n → ℝ, ∑ i : Fin n,
        (y i - (prefixMatrix n *ᵥ x) i) ^ 2 ∂(laplaceMatrixMechanism L R ε x) } =
      { (2 / ((n : ℝ) * ε ^ 2)) * (frobeniusNorm L) ^ 2 * (normOneToOne R) ^ 2 } := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, by rw [hint_eq 0, h]; ring⟩⟩
    rintro ⟨x, rfl⟩
    rw [hint_eq x]
    ring
  rw [hset, csSup_singleton]

private lemma sInf_mul_sq_eq {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS_nonneg : ∀ x ∈ S, 0 ≤ x) {c : ℝ} (hc : 0 < c) :
    sInf { e : ℝ | ∃ x ∈ S, e = c * x ^ 2 } = c * (sInf S) ^ 2 := by
  let T : Set ℝ := { e : ℝ | ∃ x ∈ S, e = c * x ^ 2 }
  obtain ⟨x₀, hx₀⟩ := id hS_ne
  have hT_ne : T.Nonempty := ⟨c * x₀ ^ 2, x₀, hx₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, hS_nonneg⟩
  have hT_bdd : BddBelow T := ⟨0, by
    rintro _ ⟨x, _, rfl⟩
    exact mul_nonneg hc.le (sq_nonneg x)⟩
  have hinf_nonneg : 0 ≤ sInf S := Real.sInf_nonneg hS_nonneg
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    let δ : ℝ := min 1 ((sInf T - c * (sInf S) ^ 2) / (2 * c * (sInf S + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ (sInf T - c * (sInf S) ^ 2) / (2 * c * (sInf S + 1)) :=
      min_le_right _ _
    obtain ⟨x, hx, hx_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hδ_pos)
    have hx_nonneg : 0 ≤ x := hS_nonneg x hx
    have hsq_lt : c * x ^ 2 < sInf T := by
      have h1 : x ^ 2 < (sInf S + δ) ^ 2 :=
        pow_lt_pow_left₀ hx_lt hx_nonneg two_ne_zero
      have h2 : (sInf S + δ) ^ 2 ≤ (sInf S) ^ 2 + 2 * (sInf S + 1) * δ := by
        nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_right hδ_le1 hδ_pos.le]
      have h3 : 2 * c * (sInf S + 1) * δ ≤ sInf T - c * (sInf S) ^ 2 :=
        (le_div_iff₀' (by positivity)).mp hδ_le2
      calc c * x ^ 2
          < c * (sInf S + δ) ^ 2 := mul_lt_mul_of_pos_left h1 hc
        _ ≤ c * ((sInf S) ^ 2 + 2 * (sInf S + 1) * δ) := mul_le_mul_of_nonneg_left h2 hc.le
        _ = c * (sInf S) ^ 2 + 2 * c * (sInf S + 1) * δ := by ring
        _ ≤ c * (sInf S) ^ 2 + (sInf T - c * (sInf S) ^ 2) := add_le_add_right h3 _
        _ = sInf T := by ring
    exact absurd (csInf_le hT_bdd ⟨x, hx, rfl⟩) (not_le_of_gt hsq_lt)
  · refine le_csInf hT_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinf_nonneg (csInf_le hS_bdd hx) 2) hc.le

/-- Within the pure-$\varepsilon$-DP Laplace matrix-mechanism class over arbitrary finite real
factorizations $L R = T_n$ ($n \ge 1$, $\varepsilon > 0$), the infimum of $\mathrm{MaxSE}$ equals
$2 \ctwo(T_n)^2 / \varepsilon^2$. -/
theorem inf_maxSE_laplaceMatrixMechanism {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = prefixMatrix n ∧ e = maxSE (laplaceMatrixMechanism L R ε) } =
      2 * (ctwo (prefixMatrix n)) ^ 2 / ε ^ 2 := by
  let S : Set ℝ := { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ), L * R = prefixMatrix n ∧
      x = normTwoToInfty L * normOneToOne R }
  have hS_ne : S.Nonempty := ⟨_, n, prefixMatrix n, 1, Matrix.mul_one _, rfl⟩
  have hS_nonneg : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨_, L, R, _, rfl⟩
    exact mul_nonneg (normTwoToInfty_nonneg L) (normOneToOne_nonneg R)
  have hset : { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = prefixMatrix n ∧ e = maxSE (laplaceMatrixMechanism L R ε) } =
      { e : ℝ | ∃ x ∈ S, e = (2 / ε ^ 2) * x ^ 2 } := by
    ext e
    simp only [Set.mem_ofPred_eq, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, L, R, hLR, rfl⟩
      refine ⟨normTwoToInfty L * normOneToOne R, ⟨r, L, R, hLR, rfl⟩, ?_⟩
      rw [maxSE_laplaceMatrixMechanism L R hn hε hLR]
      ring
    · rintro ⟨x, ⟨r, L, R, hLR, rfl⟩, rfl⟩
      refine ⟨r, L, R, hLR, ?_⟩
      rw [maxSE_laplaceMatrixMechanism L R hn hε hLR]
      ring
  rw [hset, sInf_mul_sq_eq hS_ne hS_nonneg (by positivity), ← ctwo_def]
  ring

/-- Within the pure-$\varepsilon$-DP Laplace matrix-mechanism class over arbitrary finite real
factorizations $L R = T_n$ ($n \ge 1$, $\varepsilon > 0$), the infimum of $\mathrm{MeanSE}$ equals
$2 \cfrob(T_n)^2 / \varepsilon^2$. -/
theorem inf_meanSE_laplaceMatrixMechanism {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = prefixMatrix n ∧ e = meanSE (laplaceMatrixMechanism L R ε) } =
      2 * (cfrob (prefixMatrix n)) ^ 2 / ε ^ 2 := by
  let S : Set ℝ := { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ), L * R = prefixMatrix n ∧
      x = (frobeniusNorm L / Real.sqrt n) * normOneToOne R }
  have hS_ne : S.Nonempty := ⟨_, n, prefixMatrix n, 1, Matrix.mul_one _, rfl⟩
  have hS_nonneg : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨_, L, R, _, rfl⟩
    exact mul_nonneg (div_nonneg (frobeniusNorm_nonneg L) (Real.sqrt_nonneg n))
      (normOneToOne_nonneg R)
  have hsqrt_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hset : { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = prefixMatrix n ∧ e = meanSE (laplaceMatrixMechanism L R ε) } =
      { e : ℝ | ∃ x ∈ S, e = (2 / ε ^ 2) * x ^ 2 } := by
    ext e
    simp only [Set.mem_ofPred_eq, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, L, R, hLR, rfl⟩
      refine ⟨(frobeniusNorm L / Real.sqrt n) * normOneToOne R, ⟨r, L, R, hLR, rfl⟩, ?_⟩
      rw [meanSE_laplaceMatrixMechanism L R hn hε hLR, mul_pow, div_pow, hsqrt_sq]
      ring
    · rintro ⟨x, ⟨r, L, R, hLR, rfl⟩, rfl⟩
      refine ⟨r, L, R, hLR, ?_⟩
      rw [meanSE_laplaceMatrixMechanism L R hn hε hLR, mul_pow, div_pow, hsqrt_sq]
      ring
  rw [hset, sInf_mul_sq_eq hS_ne hS_nonneg (by positivity), ← cfrob_def]
  ring

end SquaredError

/-! ### 5. Non-Vacuity Witness on $n = 2$, $\varepsilon = 1$ -/

section NonVacuityWitness

/-- Non-vacuity witness at horizon $n = 2$ and privacy budget $\varepsilon = 1$ using the trivial
factorization $T_2 = T_2 I_2$: `laplaceMatrixMechanism (prefixMatrix 2) 1 1` is a pure $1$-DP
probability-measure mechanism with $\mathrm{MaxSE} = 4$ and $\mathrm{MeanSE} = 3$, and the
optimized infima are strictly positive and bounded above by $4$ and $3$. -/
theorem laplaceMatrixMechanism_two_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := prefixMatrix 2
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M := laplaceMatrixMechanism L R 1
    (∀ x : Fin 2 → ℝ, IsProbabilityMeasure (M x)) ∧
      IsPureStreamDP M 1 ∧
      maxSE M = 4 ∧
      meanSE M = 3 ∧
      0 < sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 2) (Fin r) ℝ)
        (R' : Matrix (Fin r) (Fin 2) ℝ),
        L' * R' = prefixMatrix 2 ∧ e = maxSE (laplaceMatrixMechanism L' R' 1) } ∧
      sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 2) (Fin r) ℝ)
        (R' : Matrix (Fin r) (Fin 2) ℝ),
        L' * R' = prefixMatrix 2 ∧ e = maxSE (laplaceMatrixMechanism L' R' 1) } ≤ 4 ∧
      0 < sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 2) (Fin r) ℝ)
        (R' : Matrix (Fin r) (Fin 2) ℝ),
        L' * R' = prefixMatrix 2 ∧ e = meanSE (laplaceMatrixMechanism L' R' 1) } ∧
      sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 2) (Fin r) ℝ)
        (R' : Matrix (Fin r) (Fin 2) ℝ),
        L' * R' = prefixMatrix 2 ∧ e = meanSE (laplaceMatrixMechanism L' R' 1) } ≤ 3 := by
  intro L R M
  have hn : 1 ≤ 2 := by norm_num
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have hLR : L * R = prefixMatrix 2 := Matrix.mul_one (prefixMatrix 2)
  have hProb : ∀ x : Fin 2 → ℝ, IsProbabilityMeasure (M x) :=
    isProbabilityMeasure_laplaceMatrixMechanism L R hn hε hLR
  have hDP : IsPureStreamDP M 1 :=
    isPureStreamDP_laplaceMatrixMechanism L R hn hε hLR
  have hMax : maxSE M = 4 := by
    rw [maxSE_laplaceMatrixMechanism L R hn hε hLR]
    simp only [L, R, normTwoToInfty_prefixMatrix_two, normOneToOne_one_two]
    norm_num
  have hMean : meanSE M = 3 := by
    rw [meanSE_laplaceMatrixMechanism L R hn hε hLR]
    simp only [L, R, frobeniusNorm_prefixMatrix_two, normOneToOne_one_two]
    norm_num
  have hInfMax_eq : sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 2) (Fin r) ℝ)
      (R' : Matrix (Fin r) (Fin 2) ℝ),
      L' * R' = prefixMatrix 2 ∧ e = maxSE (laplaceMatrixMechanism L' R' 1) } =
      2 * (ctwo (prefixMatrix 2)) ^ 2 := by
    simpa using inf_maxSE_laplaceMatrixMechanism hn hε
  have hInfMean_eq : sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 2) (Fin r) ℝ)
      (R' : Matrix (Fin r) (Fin 2) ℝ),
      L' * R' = prefixMatrix 2 ∧ e = meanSE (laplaceMatrixMechanism L' R' 1) } =
      2 * (cfrob (prefixMatrix 2)) ^ 2 := by
    simpa using inf_meanSE_laplaceMatrixMechanism hn hε
  have hInfMax_pos : 0 < 2 * (ctwo (prefixMatrix 2)) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos ctwo_prefixMatrix_two_pos)
  have hInfMax_le : 2 * (ctwo (prefixMatrix 2)) ^ 2 ≤ 4 := by
    have h1 := pow_le_pow_left₀ (ctwo_nonneg (prefixMatrix 2)) ctwo_prefixMatrix_two_le 2
    rw [Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hInfMean_pos : 0 < 2 * (cfrob (prefixMatrix 2)) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos cfrob_prefixMatrix_two_pos)
  have hInfMean_le : 2 * (cfrob (prefixMatrix 2)) ^ 2 ≤ 3 := by
    have h1 := pow_le_pow_left₀ (cfrob_nonneg (prefixMatrix 2)) cfrob_prefixMatrix_two_le 2
    rw [Real.sq_sqrt (by norm_num)] at h1
    linarith
  exact ⟨hProb, hDP, hMax, hMean, hInfMax_eq ▸ hInfMax_pos, hInfMax_eq ▸ hInfMax_le,
    hInfMean_eq ▸ hInfMean_pos, hInfMean_eq ▸ hInfMean_le⟩

end NonVacuityWitness

end

end Papers.arxiv_2607_28703
