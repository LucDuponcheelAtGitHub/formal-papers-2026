module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2601_08610.DyadicModel

/-!
# Invariant Permutation Testing under Dyadic Regression

This module formalizes the invariant permutation test (IPT) via orthonormal partialling-out
projections and minorized test statistics, finite-sample validity and confidence-region coverage,
the bridge to `ProbabilityTheory.randomizationPValue` on permutation subgroups, and the cyclic block
permutation construction with fixed-point and trace bounds from Guo, Toulis, and Wang (2026),
*Finite-sample Valid Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `IsPartiallingOutMatrix`, `exists_isPartiallingOutMatrix`, `choosePartiallingOutMatrix`,
  `isPartiallingOutMatrix_choosePartiallingOutMatrix`: Partialling-out matrices and choice API.
* `partiallingStat`, `minorizedStat`, `iptPValue`, `iptPValueAt`, `iptConfidenceRegion`,
  `infeasibleMinorizedPValue`, `infeasibleMinorizedPValue_le_iptPValue`: Test statistics, $p$-value,
  confidence region, and minorization dominance inequality.
* `card_orbit_rank_le_of_indexPerm`, `measureReal_indexGroupPValue_le`,
  `isGroupInvariantLaw_domMulAct_subgroup`, `randomizationPValue_domMulAct_subgroup`,
  `measureReal_randomizationPValue_domMulAct_subgroup_le`, `card_orbit_rank_le`,
  `measureReal_groupInvariantPValue_le`: Orbit rank validity and `DomMulAct ↥H` bridge.
* `iptPValue_valid_of_indexPerm`, `iptConfidenceRegion_coverage_of_indexPerm`, `iptPValue_valid`,
  `iptConfidenceRegion_coverage`: Finite-sample validity and $(1 - \alpha)$ confidence coverage.
* `cyclicIndexShiftPerm`, `cyclicBlockIdx`, `cyclicBlockPerm`, `algConstructPerm`,
  `algConstructPerm_cyclicIndexShiftPerm`, `algConstructPerm_comp`, `injective_algConstructPerm`,
  `card_fixedPoints_algConstructPerm_le`, `abs_trace_dyadicPermMat_algConstructPerm_le`,
  `algConstructPerm_ne_self_of_dvd`, `trace_dyadicPermMat_algConstructPerm_eq_zero`,
  `iptPValue_algConstructPerm_valid`, `iptConfidenceRegion_algConstructPerm_coverage`: Cyclic block
  subgroup, general fixed-point and trace bounds, and unconditional validity.
* `nonvacuity_dyadic_ipt_n2_K1`: Non-degenerate Rademacher random-effects witness ($n = 2, K = 1$).

## Source correspondence

* Section 2: Eq. (3) and Eq. (5).
* Section 3: Eq. (9), Procedure 1, Theorem 1, Algorithm 1.
* Appendix F: Eq. (18), Proposition 2.
* Appendix G.1 (line 1494): Fixed-point and trace bounds for $P_k$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open MeasureTheory Matrix ProbabilityTheory
open scoped Finset Matrix ProbabilityTheory

/-! ### 1. Partialling-Out Matrices, Minorized Test Statistics, and Confidence Regions -/

/-- Orthonormal partialling-out matrix $V \in \mathbb{R}^{N \times r}$ satisfying $V^\top V = I_r$,
$V^\top X = 0$, and $V^\top X_{\mathrm{perm}} = 0$. -/
structure IsPartiallingOutMatrix {N p r : ℕ}
    (X X_perm : Matrix (Fin N) (Fin p) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) : Prop where
  /-- Column orthonormality $V^\top V = I_r$. -/
  transpose_mul_self : Vᵀ * V = 1
  /-- Orthogonality $V^\top X = 0$ to the unpermuted design matrix. -/
  transpose_mul_left : Vᵀ * X = 0
  /-- Orthogonality $V^\top X_{\mathrm{perm}} = 0$ to the permuted design matrix. -/
  transpose_mul_right : Vᵀ * X_perm = 0

/-- Characterization of `IsPartiallingOutMatrix X X_perm V` by its three matrix identities. -/
theorem isPartiallingOutMatrix_iff {N p r : ℕ}
    (X X_perm : Matrix (Fin N) (Fin p) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) :
    IsPartiallingOutMatrix X X_perm V ↔ Vᵀ * V = 1 ∧ Vᵀ * X = 0 ∧ Vᵀ * X_perm = 0 :=
  ⟨fun h ↦ ⟨h.transpose_mul_self, h.transpose_mul_left, h.transpose_mul_right⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Symmetry $(V V^\top)^\top = V V^\top$ of the outer-product matrix $V V^\top$. -/
theorem IsPartiallingOutMatrix.proj_transpose {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ) :
    (V * Vᵀ)ᵀ = V * Vᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Idempotence $(V V^\top)(V V^\top) = V V^\top$ of the partialling-out projection matrix. -/
theorem IsPartiallingOutMatrix.proj_mul_self {N p r : ℕ} {X X_perm : Matrix (Fin N) (Fin p) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} (h : IsPartiallingOutMatrix X X_perm V) :
    (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, h.transpose_mul_self, Matrix.one_mul]

/-- Positive semidefiniteness of the orthogonal projection matrix $V V^\top$. -/
theorem IsPartiallingOutMatrix.posSemidef_proj {N p r : ℕ} {X X_perm : Matrix (Fin N) (Fin p) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} (h : IsPartiallingOutMatrix X X_perm V) :
    (V * Vᵀ).PosSemidef := by
  have hidem : (V * Vᵀ)ᴴ * (V * Vᵀ) = V * Vᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, proj_transpose, h.proj_mul_self]
  rw [← hidem]; exact Matrix.posSemidef_conjTranspose_mul_self (V * Vᵀ)

/-- The trace of the orthogonal projection matrix $V V^\top$ equals $r$. -/
theorem IsPartiallingOutMatrix.trace_proj {N p r : ℕ} {X X_perm : Matrix (Fin N) (Fin p) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} (h : IsPartiallingOutMatrix X X_perm V) :
    (V * Vᵀ).trace = (r : ℝ) := by
  rw [Matrix.trace_mul_comm, h.transpose_mul_self, Matrix.trace_one, Fintype.card_fin]

/-- Orthogonal projection $V V^\top$ contracts the squared Euclidean norm on $\mathbb{R}^N$. -/
theorem IsPartiallingOutMatrix.sum_mulVec_proj_sq_le {N p r : ℕ}
    {X X_perm : Matrix (Fin N) (Fin p) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (h : IsPartiallingOutMatrix X X_perm V) (w : Fin N → ℝ) :
    ∑ i : Fin N, ((V * Vᵀ).mulVec w i) ^ 2 ≤ ∑ i : Fin N, (w i) ^ 2 := by
  let u := (V * Vᵀ).mulVec w; let z := w - u
  have horth : dotProduct u z = 0 := by
    have hu : dotProduct u u = dotProduct u w := by
      dsimp [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, proj_transpose,
        Matrix.mulVec_mulVec, h.proj_mul_self]
    simp only [z, dotProduct_sub, hu, sub_self]
  have hpyth : (∑ i : Fin N, (w i) ^ 2) = (∑ i : Fin N, (u i) ^ 2) + (∑ i : Fin N, (z i) ^ 2) := by
    simp_rw [show ∀ i : Fin N, (w i) ^ 2 = (u i) ^ 2 + 2 * (u i * z i) + (z i) ^ 2 from
      fun i ↦ by simp only [z, Pi.sub_apply]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ + 2 * dotProduct u z + _ = _; rw [horth, mul_zero, add_zero]
  rw [hpyth]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))

/-- Projecting $X\gamma + \varepsilon$ by $V^\top$ eliminates the nuisance component $X\gamma$. -/
theorem IsPartiallingOutMatrix.transpose_mulVec_null {N p r : ℕ}
    {X X_perm : Matrix (Fin N) (Fin p) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (h : IsPartiallingOutMatrix X X_perm V) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    Vᵀ.mulVec (X.mulVec γ + ε) = Vᵀ.mulVec ε := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h.transpose_mul_left, Matrix.zero_mulVec, zero_add]

/-- Projecting $P(X\gamma + \varepsilon)$ by $V^\top$ eliminates $P X\gamma$ when $V^\top(PX)=0$. -/
theorem IsPartiallingOutMatrix.transpose_mulVec_perm_null {N p r : ℕ}
    {X : Matrix (Fin N) (Fin p) ℝ} {P : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (h : IsPartiallingOutMatrix X (P * X) V) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    Vᵀ.mulVec (P.mulVec (X.mulVec γ + ε)) = Vᵀ.mulVec (P.mulVec ε) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, h.transpose_mul_right, Matrix.zero_mulVec, zero_add]

/-- Existence of an orthonormal partialling-out matrix $V \in \mathbb{R}^{N \times r}$ orthogonal
to the column spaces of both $X$ and $X_{\mathrm{perm}}$ whenever $r + 2p \le N$. -/
theorem exists_isPartiallingOutMatrix {N p r : ℕ}
    (X X_perm : Matrix (Fin N) (Fin p) ℝ) (hr : r + 2 * p ≤ N) :
    ∃ V : Matrix (Fin N) (Fin r) ℝ, IsPartiallingOutMatrix X X_perm V := by
  let xCol : Fin p → EuclideanSpace ℝ (Fin N) := fun l ↦ (WithLp.equiv 2 _).symm fun i ↦ X i l
  let xPermCol : Fin p → EuclideanSpace ℝ (Fin N) :=
    fun l ↦ (WithLp.equiv 2 _).symm fun i ↦ X_perm i l
  let cols : Fin p ⊕ Fin p → EuclideanSpace ℝ (Fin N) := Sum.elim xCol xPermCol
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range cols)
  have hW_le : Module.finrank ℝ W ≤ 2 * p := by
    have h1 := finrank_range_le_card (R := ℝ) cols; rw [Set.finrank] at h1
    simpa [W, Fintype.card_sum, Fintype.card_fin, two_mul] using h1
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = N := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  have hr_orth : r ≤ Module.finrank ℝ Wᗮ := by omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let v : Fin r → EuclideanSpace ℝ (Fin N) := fun j ↦ b (Fin.castLE hr_orth j)
  refine ⟨Matrix.of fun i j ↦ (v j).ofLp i, ?_, ?_, ?_⟩
  · ext j₁ j₂; simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply]
    have hinner : (∑ i : Fin N, (v j₁).ofLp i * (v j₂).ofLp i) =
        @inner ℝ Wᗮ _ (b (Fin.castLE hr_orth j₁)) (b (Fin.castLE hr_orth j₂)) := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, show Fin.castLE hr_orth j₁ ≠ Fin.castLE hr_orth j₂ from fun hc ↦
        hj (Fin.ext (by simpa using congrArg Fin.val hc))]
  · ext j l; simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.zero_apply]
    change @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (xCol l) (v j) = 0
    exact (b (Fin.castLE hr_orth j)).2 (xCol l) (Submodule.subset_span ⟨Sum.inl l, rfl⟩)
  · ext j l; simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.zero_apply]
    change @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (xPermCol l) (v j) = 0
    exact (b (Fin.castLE hr_orth j)).2 (xPermCol l) (Submodule.subset_span ⟨Sum.inr l, rfl⟩)

/-- Canonical partialling-out matrix $V \in \mathbb{R}^{N \times r}$ when $r + 2p \le N$. -/
noncomputable def choosePartiallingOutMatrix {N p r : ℕ}
    (X X_perm : Matrix (Fin N) (Fin p) ℝ) (hr : r + 2 * p ≤ N) : Matrix (Fin N) (Fin r) ℝ :=
  (exists_isPartiallingOutMatrix X X_perm hr).choose

/-- `choosePartiallingOutMatrix X X_perm hr` satisfies `IsPartiallingOutMatrix X X_perm`. -/
theorem isPartiallingOutMatrix_choosePartiallingOutMatrix {N p r : ℕ}
    (X X_perm : Matrix (Fin N) (Fin p) ℝ) (hr : r + 2 * p ≤ N) :
    IsPartiallingOutMatrix X X_perm (choosePartiallingOutMatrix X X_perm hr) :=
  (exists_isPartiallingOutMatrix X X_perm hr).choose_spec

/-- Partialling-out test statistic $s(y, V) = \|D^\top V V^\top y\|_2$ on $\mathbb{R}^N$. -/
noncomputable def partiallingStat {N d r : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ m : Fin d, ((Dᵀ * V * Vᵀ).mulVec y m) ^ 2)
theorem partiallingStat_def {N d r : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    partiallingStat D V y = Real.sqrt (∑ m : Fin d, ((Dᵀ * V * Vᵀ).mulVec y m) ^ 2) := by rfl

/-- `partiallingStat D V y` is nonnegative. -/
theorem partiallingStat_nonneg {N d r : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : 0 ≤ partiallingStat D V y :=
  Real.sqrt_nonneg _

/-- `partiallingStat D V y` depends on $y$ only through $V^\top y$. -/
theorem partiallingStat_eq_of_transpose_mulVec_eq {N d r : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) {y₁ y₂ : Fin N → ℝ} (h : Vᵀ.mulVec y₁ = Vᵀ.mulVec y₂) :
    partiallingStat D V y₁ = partiallingStat D V y₂ := by
  simp only [partiallingStat_def, ← Matrix.mulVec_mulVec, h]

/-- For $d = 1$, `partiallingStat D V y` reduces to $|\langle V^\top D, V^\top y\rangle|$. -/
theorem partiallingStat_fin_one {N r : ℕ} (D : Matrix (Fin N) (Fin 1) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    partiallingStat D V y = |dotProduct (Vᵀ.mulVec fun i ↦ D i 0) (Vᵀ.mulVec y)| := by
  rw [partiallingStat_def, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, ← Matrix.mulVec_mulVec]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Minorized test statistic $s^*(y) = \min_{j \in \mathrm{Fin}\,K} s(y, V_j)$. -/
noncomputable def minorizedStat {N d r K : ℕ} [NeZero K]
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ partiallingStat D (V j) y)
theorem minorizedStat_def {N d r K : ℕ} [NeZero K]
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    minorizedStat D V y =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ partiallingStat D (V j) y) := by rfl

/-- `minorizedStat D V y` is bounded above by each individual `partiallingStat D (V k) y`. -/
theorem minorizedStat_le_partiallingStat {N d r K : ℕ} [NeZero K]
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ)
    (k : Fin K) : minorizedStat D V y ≤ partiallingStat D (V k) y :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Randomization $p$-value of the invariant permutation test with minorized test statistic. -/
noncomputable def iptPValue {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : ℝ :=
  (1 + ((Finset.univ.filter fun k : Fin K ↦
    minorizedStat D V y ≤ partiallingStat D (V k) ((P k).mulVec y)).card : ℝ)) / ((K + 1 : ℕ) : ℝ)
theorem iptPValue_def {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : iptPValue D V P y = (1 + ((Finset.univ.filter fun k : Fin K ↦
      minorizedStat D V y ≤ partiallingStat D (V k) ((P k).mulVec y)).card : ℝ)) /
      ((K + 1 : ℕ) : ℝ) := by rfl

/-- Shifted randomization $p$-value $\mathrm{pval}(b)$ for testing $\beta = b$ on $y - D b$. -/
noncomputable def iptPValueAt {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (b : Fin d → ℝ) : ℝ := iptPValue D V P (y - D.mulVec b)
theorem iptPValueAt_def {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (b : Fin d → ℝ) : iptPValueAt D V P y b = iptPValue D V P (y - D.mulVec b) := by
  rfl
@[simp, grind =] theorem iptPValueAt_zero {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    iptPValueAt D V P y 0 = iptPValue D V P y := by simp [iptPValueAt_def]

/-- Test-inversion $(1 - \alpha)$ confidence region $\{b : \mathrm{pval}(b) > \alpha\}$. -/
def iptConfidenceRegion {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (α : ℝ) : Set (Fin d → ℝ) := {b | α < iptPValueAt D V P y b}
theorem iptConfidenceRegion_def {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (α : ℝ) : iptConfidenceRegion D V P y α = {b | α < iptPValueAt D V P y b} := by
  rfl
@[simp, grind =] theorem mem_iptConfidenceRegion_iff {N d r K : ℕ} [NeZero K]
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (α : ℝ) (b : Fin d → ℝ) :
    b ∈ iptConfidenceRegion D V P y α ↔ α < iptPValueAt D V P y b := Iff.rfl

/-! ### 2. Minorization Dominance, Orbit Rank Bounds, and Permutation Subgroup Bridge -/

/-- Infeasible minorized randomization $p$-value evaluated directly on $\varepsilon$. -/
noncomputable def infeasibleMinorizedPValue {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (ε : Fin N → ℝ) : ℝ :=
  (1 + ((Finset.univ.filter fun k : Fin K ↦
    minorizedStat D V ε ≤ minorizedStat D V ((P k).mulVec ε)).card : ℝ)) / ((K + 1 : ℕ) : ℝ)
theorem infeasibleMinorizedPValue_def {N d r K : ℕ} [NeZero K] (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (ε : Fin N → ℝ) : infeasibleMinorizedPValue D V P ε = (1 + ((Finset.univ.filter fun k : Fin K ↦
      minorizedStat D V ε ≤ minorizedStat D V ((P k).mulVec ε)).card : ℝ)) /
      ((K + 1 : ℕ) : ℝ) := by rfl

/-- Nuisance invariance of `partiallingStat D V` on $X\gamma + \varepsilon$. -/
theorem partiallingStat_null_eq {N p d r : ℕ} {X X_perm : Matrix (Fin N) (Fin p) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : IsPartiallingOutMatrix X X_perm V)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    partiallingStat D V (X.mulVec γ + ε) = partiallingStat D V ε :=
  partiallingStat_eq_of_transpose_mulVec_eq D V (hV.transpose_mulVec_null γ ε)

/-- Nuisance invariance of `partiallingStat D V` on $P(X\gamma + \varepsilon)$. -/
theorem partiallingStat_perm_null_eq {N p d r : ℕ} {X : Matrix (Fin N) (Fin p) ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : IsPartiallingOutMatrix X (P * X) V)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    partiallingStat D V (P.mulVec (X.mulVec γ + ε)) = partiallingStat D V (P.mulVec ε) :=
  partiallingStat_eq_of_transpose_mulVec_eq D V (hV.transpose_mulVec_perm_null γ ε)

/-- Nuisance invariance of `minorizedStat D V` on $X\gamma + \varepsilon$. -/
theorem minorizedStat_null_eq {N p d r K : ℕ} [NeZero K] {X : Matrix (Fin N) (Fin p) ℝ}
    {P : Fin K → Matrix (Fin N) (Fin N) ℝ} {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (P k * X) (V k))
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    minorizedStat D V (X.mulVec γ + ε) = minorizedStat D V ε := by
  simp only [minorizedStat_def, fun k ↦ partiallingStat_null_eq (hV k) D γ ε]

/-- Minorization dominance inequality: on $y = X\gamma + \varepsilon$, `iptPValue` dominates
`infeasibleMinorizedPValue`. -/
theorem infeasibleMinorizedPValue_le_iptPValue {N p d r K : ℕ} [NeZero K]
    {X : Matrix (Fin N) (Fin p) ℝ} {P : Fin K → Matrix (Fin N) (Fin N) ℝ}
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (P k * X) (V k))
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    infeasibleMinorizedPValue D V P ε ≤ iptPValue D V P (X.mulVec γ + ε) := by
  rw [infeasibleMinorizedPValue_def, iptPValue_def, minorizedStat_null_eq hV D γ ε]
  have hcard : (Finset.univ.filter fun k : Fin K ↦
      minorizedStat D V ε ≤ minorizedStat D V ((P k).mulVec ε)).card ≤
      (Finset.univ.filter fun k : Fin K ↦
        minorizedStat D V ε ≤ partiallingStat D (V k) ((P k).mulVec (X.mulVec γ + ε))).card :=
    Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [partiallingStat_perm_null_eq (hV k) D γ ε]
      exact hk.trans (minorizedStat_le_partiallingStat D V ((P k).mulVec ε) k)
  gcongr

/-- Deterministic orbit-rank bound for any indexed family `g : Fin (K + 1) → Equiv.Perm (Fin N)`
admitting index-level equivalences `τ` with `g (τ r s) i = g r (g s i)` (without injectivity). -/
theorem card_orbit_rank_le_of_indexPerm {N K : ℕ}
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), ∀ i : Fin N, g (τ r s) i = g r (g s i))
    (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun r : Fin (K + 1) ↦ ((Finset.univ.filter fun s : Fin (K + 1) ↦
      f (fun i ↦ v (g r i)) ≤ f (fun i ↦ v (g r (g s i)))).card : ℝ) /
      ((K + 1 : ℕ) : ℝ) ≤ α).card : ℝ) ≤ α * ((K + 1 : ℕ) : ℝ) := by
  let R : (Fin N → ℝ) → ℕ := fun w ↦
    (Finset.univ.filter fun s : Fin (K + 1) ↦ f w ≤ f (fun i ↦ w (g s i))).card
  have hR : ∀ r : Fin (K + 1), R (fun i ↦ v (g r i)) = (Finset.univ.filter fun k : Fin (K + 1) ↦
      f (fun i ↦ v (g r i)) ≤ f (fun i ↦ v (g k i))).card := fun r ↦ by
    simp only [R, Finset.card_filter]; rw [← Equiv.sum_comp (τ r)
      (fun k : Fin (K + 1) ↦ if f (fun i ↦ v (g r i)) ≤ f (fun i ↦ v (g k i)) then 1 else 0)]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [show (fun i ↦ v (g (τ r s) i)) = (fun i ↦ v (g r (g s i))) from
        funext fun i ↦ congrArg v (h_mul r s i)]
  let S := Finset.univ.filter fun r : Fin (K + 1) ↦
    (R (fun i ↦ v (g r i)) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ α
  change (S.card : ℝ) ≤ α * ((K + 1 : ℕ) : ℝ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := S.exists_min_image (fun r ↦ f (fun i ↦ v (g r i))) hS
    have hsub : S ⊆ Finset.univ.filter fun k : Fin (K + 1) ↦
        f (fun i ↦ v (g r₀ i)) ≤ f (fun i ↦ v (g k i)) := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr₀_min k hk
    have hcard_le : S.card ≤ R (fun i ↦ v (g r₀ i)) := hR r₀ ▸ Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard_le).trans ((div_le_iff₀
      (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))).mp (Finset.mem_filter.mp hr₀_mem).2)

/-- Super-uniformity of the permutation $p$-value over any indexed family `g : Fin (K + 1) →
Equiv.Perm (Fin N)` admitting index-level equivalences `τ` with `g (τ r s) i = g r (g s i)`. -/
theorem measureReal_indexGroupPValue_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N K : ℕ}
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), ∀ i : Fin N, g (τ r s) i = g r (g s i))
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ k : Fin (K + 1), Measure.map (fun ω i ↦ ε ω (g k i)) μ = Measure.map ε μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | ((Finset.univ.filter fun k : Fin (K + 1) ↦
      f (ε ω) ≤ f (fun i ↦ ε ω (g k i))).card : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ α} ≤ α := by
  let pvalFn : (Fin N → ℝ) → ℝ := fun v ↦ ((Finset.univ.filter fun k : Fin (K + 1) ↦
    f v ≤ f (fun i ↦ v (g k i))).card : ℝ) / ((K + 1 : ℕ) : ℝ)
  have hact : ∀ k : Fin (K + 1), Measurable (fun v : Fin N → ℝ ↦ fun i ↦ v (g k i)) :=
    fun k ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (g k i)
  have hpval_meas : Measurable pvalFn := by
    rw [show pvalFn = fun v ↦ (∑ k : Fin (K + 1),
        if f v ≤ f (fun i ↦ v (g k i)) then (1 : ℝ) else 0) / ((K + 1 : ℕ) : ℝ) by
      ext v; simp only [pvalFn, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (measurableSet_le hf (hf.comp (hact k))) measurable_const measurable_const).div_const _
  let E : Set (Fin N → ℝ) := {v | pvalFn v ≤ α}
  have hE : MeasurableSet E := hpval_meas measurableSet_Iic
  have h_each : ∀ r : Fin (K + 1),
      μ.real {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} = μ.real {ω | pvalFn (ε ω) ≤ α} := fun r ↦ by
    have hεr : Measurable (fun ω i ↦ ε ω (g r i)) := (hact r).comp hε
    have hmap := congrArg (fun ν : Measure (Fin N → ℝ) ↦ (ν E).toReal) (h_inv r)
    rwa [Measure.map_apply hεr hE, Measure.map_apply hε hE] at hmap
  have hmr : ∀ r : Fin (K + 1), MeasurableSet {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} :=
    fun r ↦ (hpval_meas.comp ((hact r).comp hε)) measurableSet_Iic
  have hint : ∀ r : Fin (K + 1),
      Integrable (Set.indicator {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} (1 : Ω → ℝ)) μ :=
    fun r ↦ (integrable_const (1 : ℝ)).indicator (hmr r)
  have h_sum_int : ((K + 1 : ℕ) : ℝ) * μ.real {ω | pvalFn (ε ω) ≤ α} = ∫ ω, (∑ r : Fin (K + 1),
      Set.indicator {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} (1 : Ω → ℝ) ω) ∂μ := by
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint r]
    simp [fun r ↦ (integral_indicator_one (hmr r)).trans (h_each r)]
  have h_int_le : ∫ ω, (∑ r : Fin (K + 1),
      Set.indicator {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} (1 : Ω → ℝ) ω) ∂μ ≤
      ∫ _ : Ω, (α * ((K + 1 : ℕ) : ℝ)) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_nonneg fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (integrable_const _) (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, pvalFn, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      card_orbit_rank_le_of_indexPerm h_mul f (ε ω) hα
  rw [integral_const, probReal_univ, one_smul, ← h_sum_int] at h_int_le
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))

/-- Subgroup-invariance of $\varepsilon$ under $H \le S_N$ yields
`ProbabilityTheory.IsGroupInvariantLaw (DomMulAct ↥H) (Measure.map ε μ)`. -/
theorem isGroupInvariantLaw_domMulAct_subgroup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin N))) {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ h : ↥H, Measure.map (fun ω i ↦ ε ω (h.1 i)) μ = Measure.map ε μ) :
    IsGroupInvariantLaw (DomMulAct ↥H) (Measure.map ε μ) := by
  rw [isGroupInvariantLaw_iff]
  intro g; rw [Measure.map_map (measurable_const_smul g) hε]; exact h_inv (DomMulAct.mk.symm g)

/-- Identification of `ProbabilityTheory.randomizationPValue (DomMulAct ↥H) f v` with the normalized
rank count over a permutation subgroup $H \le S_N$. -/
theorem randomizationPValue_domMulAct_subgroup {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N)))
    [Fintype ↥H] (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) :
    randomizationPValue (DomMulAct ↥H) f v = ((by classical exact (Finset.univ.filter fun h : ↥H ↦
      f v ≤ f (fun i ↦ v (h.1 i))).card : ℕ) : ℝ) / (Fintype.card ↥H : ℝ) := by
  classical
  rw [randomizationPValue_def, orbitGeCount_def]
  have hcard_f : (Finset.univ.filter fun g : DomMulAct ↥H ↦ f v ≤ f (g • v)).card =
      (Finset.univ.filter fun h : ↥H ↦ f v ≤ f (fun i ↦ v (h.1 i))).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp DomMulAct.mk (fun g : DomMulAct ↥H ↦ if f v ≤ f (g • v) then 1 else 0)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    change (if f v ≤ f (fun i ↦ v (h.1 i)) then 1 else 0) = _; congr
  rw [Fintype.card_congr DomMulAct.mk.symm, hcard_f]

/-- Direct super-uniformity bridge from `ProbabilityTheory.measureReal_randomizationPValue_le` to
any subgroup-invariant error vector $\varepsilon : \Omega \to \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem measureReal_randomizationPValue_domMulAct_subgroup_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin N))) [Fintype ↥H] {f : (Fin N → ℝ) → ℝ} (hf : Measurable f)
    {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ h : ↥H, Measure.map (fun ω i ↦ ε ω (h.1 i)) μ = Measure.map ε μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | randomizationPValue (DomMulAct ↥H) f (ε ω) ≤ α} ≤ α := by
  have : IsProbabilityMeasure (Measure.map ε μ) :=
    ⟨by rw [Measure.map_apply hε MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas : MeasurableSet {v : Fin N → ℝ | randomizationPValue (DomMulAct ↥H) f v ≤ α} :=
    measurableSet_le (measurable_randomizationPValue (DomMulAct ↥H) hf) measurable_const
  have hmap : μ.real {ω | randomizationPValue (DomMulAct ↥H) f (ε ω) ≤ α} =
      (Measure.map ε μ).real {v | randomizationPValue (DomMulAct ↥H) f v ≤ α} := by
    rw [Measure.real, Measure.real, Measure.map_apply hε hmeas]; rfl
  rw [hmap]; exact measureReal_randomizationPValue_le (DomMulAct ↥H)
    (isGroupInvariantLaw_domMulAct_subgroup H hε h_inv) hf hα

/-- Translation equivalence on `Fin (K + 1)` induced by an injective composition-closed family. -/
noncomputable def groupIndexMulEquiv {N K : ℕ} {g : Fin (K + 1) → Equiv.Perm (Fin N)}
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1), ∀ i : Fin N, g k i = g r (g s i))
    (h_inj : Function.Injective g) (r : Fin (K + 1)) : Equiv.Perm (Fin (K + 1)) :=
  Equiv.ofBijective (fun s ↦ (h_closed r s).choose) (Finite.injective_iff_bijective.mp
    fun s₁ s₂ hs ↦ by
      have h1 := (h_closed r s₁).choose_spec; have h2 := (h_closed r s₂).choose_spec
      exact h_inj (Equiv.ext fun i ↦ (g r).injective (by rw [← h1 i, ← h2 i, hs])))

/-- Defining action property `g (groupIndexMulEquiv h_closed h_inj r s) i = g r (g s i)`. -/
theorem groupIndexMulEquiv_spec {N K : ℕ} {g : Fin (K + 1) → Equiv.Perm (Fin N)}
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1), ∀ i : Fin N, g k i = g r (g s i))
    (h_inj : Function.Injective g) (r s : Fin (K + 1)) (i : Fin N) :
    g (groupIndexMulEquiv h_closed h_inj r s) i = g r (g s i) := (h_closed r s).choose_spec i

/-- Deterministic orbit-rank bound for an injective composition-closed family of permutations. -/
theorem card_orbit_rank_le {N K : ℕ} {g : Fin (K + 1) → Equiv.Perm (Fin N)}
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1), ∀ i : Fin N, g k i = g r (g s i))
    (h_inj : Function.Injective g) (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun r : Fin (K + 1) ↦ ((Finset.univ.filter fun s : Fin (K + 1) ↦
      f (fun i ↦ v (g r i)) ≤ f (fun i ↦ v (g r (g s i)))).card : ℝ) /
      ((K + 1 : ℕ) : ℝ) ≤ α).card : ℝ) ≤ α * ((K + 1 : ℕ) : ℝ) :=
  card_orbit_rank_le_of_indexPerm (groupIndexMulEquiv_spec h_closed h_inj) f v hα

/-- Super-uniformity of the permutation $p$-value for an injective composition-closed family. -/
theorem measureReal_groupInvariantPValue_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N K : ℕ}
    {g : Fin (K + 1) → Equiv.Perm (Fin N)}
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1), ∀ i : Fin N, g k i = g r (g s i))
    (h_inj : Function.Injective g) {f : (Fin N → ℝ) → ℝ} (hf : Measurable f)
    {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ k : Fin (K + 1), Measure.map (fun ω i ↦ ε ω (g k i)) μ = Measure.map ε μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | ((Finset.univ.filter fun k : Fin (K + 1) ↦
      f (ε ω) ≤ f (fun i ↦ ε ω (g k i))).card : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ α} ≤ α :=
  measureReal_indexGroupPValue_le μ (groupIndexMulEquiv_spec h_closed h_inj) hf hε h_inv hα

/-- Measurability of `partiallingStat D V`. -/
theorem measurable_partiallingStat {N d r : ℕ}
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) :
    Measurable (partiallingStat D V) := by
  unfold partiallingStat
  refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
  refine (continuous_pow 2).measurable.comp ?_; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

/-- Pointwise finite infimum `Finset.inf'` of measurable real-valued functions is measurable. -/
theorem measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] {s : Finset ι} (hs : s.Nonempty)
    {g : ι → α → ℝ} (hg : ∀ j ∈ s, Measurable (g j)) :
    Measurable fun y ↦ s.inf' hs fun j ↦ g j y := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hg j (Finset.mem_singleton_self j)
  | cons j t hjt hne ih =>
    have h1 := hg j (Finset.mem_cons_self j t)
    have h2 := ih fun k hk ↦ hg k (Finset.mem_cons_of_mem hk)
    simp only [Finset.inf'_cons hne, min_def]; exact Measurable.ite (measurableSet_le h1 h2) h1 h2

/-- Measurability of `minorizedStat D V`. -/
theorem measurable_minorizedStat {N d r K : ℕ} [NeZero K]
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ) :
    Measurable (minorizedStat D V) :=
  measurable_finset_inf' Finset.univ_nonempty fun j _ ↦ measurable_partiallingStat D (V j)

/-- Rewriting `infeasibleMinorizedPValue` over `Fin K` as the full rank fraction over `Fin (K + 1)`
when `(π 0, σ 0) = (1, 1)`. -/
theorem infeasibleMinorizedPValue_eq_fullGroupRank {n d r K : ℕ} [NeZero K]
    (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ) (V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    {π σ : Fin (K + 1) → Equiv.Perm (Fin n)} (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1) (ε : Fin (n ^ 2) → ℝ) :
    infeasibleMinorizedPValue D V (fun k : Fin K ↦ dyadicPermMat (π k.succ) (σ k.succ)) ε =
      ((Finset.univ.filter fun k : Fin (K + 1) ↦ minorizedStat D V ε ≤
        minorizedStat D V (fun i ↦ ε (dyadicIndexPerm (π k) (σ k) i))).card : ℝ) /
        ((K + 1 : ℕ) : ℝ) := by
  rw [infeasibleMinorizedPValue_def]
  congr 1; simp only [Finset.card_filter, Nat.cast_sum]; rw [Fin.sum_univ_succ]; congr 1
  · have h0 : (fun i ↦ ε (dyadicIndexPerm (π 0) (σ 0) i)) = ε := by ext i; simp [hπ0, hσ0]
    simp [h0]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [dyadicPermMat_mulVec, dyadicPermVec_def]

/-! ### 3. Finite-Sample Validity and Confidence Coverage under Dyadic Regression -/

/-- Finite-sample validity of the dyadic invariant permutation test for any indexed family of
two-way permutations `(π, σ)` with `(π 0, σ 0) = (1, 1)` admitting index-level equivalences `τ`. -/
theorem iptPValue_valid_of_indexPerm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n p d r K : ℕ}
    [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeableStacked μ ε) {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
    (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1) {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), π (τ r s) = (π s).trans (π r) ∧ σ (τ r s) = (σ s).trans (σ r))
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α := by
  let g : Fin (K + 1) → Equiv.Perm (Fin (n ^ 2)) := fun k ↦ dyadicIndexPerm (π k) (σ k)
  have hg_mul : ∀ r s : Fin (K + 1), ∀ i : Fin (n ^ 2), g (τ r s) i = g r (g s i) := fun r s i ↦ by
    obtain ⟨hπ, hσ⟩ := h_mul r s; simp only [g, hπ, hσ, ← dyadicIndexPerm_trans, Equiv.trans_apply]
  have hV' : ∀ k : Fin K,
      IsPartiallingOutMatrix X (dyadicPermMat (π k.succ) (σ k.succ) * X) (V k) :=
    fun k ↦ by simpa [dyadicPermMat_mul] using hV k
  have hsub : {ω | iptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ⊆ {ω | ((Finset.univ.filter fun k : Fin (K + 1) ↦
        minorizedStat D V (ε ω) ≤ minorizedStat D V (fun i ↦ ε ω (g k i))).card : ℝ) /
        ((K + 1 : ℕ) : ℝ) ≤ α} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, dyadicOutcomeVec_zero_beta] at hω ⊢
    rw [← infeasibleMinorizedPValue_eq_fullGroupRank D V hπ0 hσ0 (ε ω)]
    exact (infeasibleMinorizedPValue_le_iptPValue hV' D γ (ε ω)).trans hω
  have h_inv : ∀ k : Fin (K + 1), Measure.map (fun ω i ↦ ε ω (g k i)) μ = Measure.map ε μ :=
    fun k ↦ by
      simpa only [g, dyadicPermVec_def] using (isDoublyExchangeableStacked_iff μ ε).mp hε_ex _ _
  exact (measureReal_mono hsub).trans
    (measureReal_indexGroupPValue_le μ hg_mul (measurable_minorizedStat D V) hε_meas h_inv hα.1)

/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` for any indexed family of
two-way permutations admitting index-level translation equivalences `τ`. -/
theorem iptConfidenceRegion_coverage_of_indexPerm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n p d r K : ℕ}
    [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeableStacked μ ε) {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
    (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1) {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), π (τ r s) = (π s).trans (π r) ∧ σ (τ r s) = (σ s).trans (σ r))
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} := by
  let P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ :=
    fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)
  have hy0 : Measurable (fun ω : Ω ↦ dyadicOutcomeVec X D γ 0 (ε ω)) := by
    simp only [dyadicOutcomeVec_zero_beta]; exact measurable_const.add hε_meas
  have hpval_meas : Measurable (fun ω : Ω ↦ iptPValue D V P (dyadicOutcomeVec X D γ 0 (ε ω))) := by
    rw [show (fun ω : Ω ↦ iptPValue D V P (dyadicOutcomeVec X D γ 0 (ε ω))) = fun ω ↦
        (1 + ∑ k : Fin K, if minorizedStat D V (dyadicOutcomeVec X D γ 0 (ε ω)) ≤
          partiallingStat D (V k) ((P k).mulVec (dyadicOutcomeVec X D γ 0 (ε ω)))
          then (1 : ℝ) else 0) / ((K + 1 : ℕ) : ℝ) by
      ext ω; simp only [iptPValue_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]]
    refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).div_const _
    have hPk : Measurable (fun v : Fin (n ^ 2) → ℝ ↦ (P k).mulVec v) := by
      simp only [P, dyadicPermMat_mulVec]; exact measurable_dyadicPermVec _ _
    exact Measurable.ite (measurableSet_le ((measurable_minorizedStat D V).comp hy0)
      (((measurable_partiallingStat D (V k)).comp hPk).comp hy0))
      measurable_const measurable_const
  let A : Set Ω := {ω | iptPValue D V P (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α}
  have hA : MeasurableSet A := hpval_meas measurableSet_Iic
  have hcompl : {ω | β ∈ iptConfidenceRegion D V P (dyadicOutcomeVec X D γ β (ε ω)) α} = Aᶜ := by
    ext ω; simp [A, mem_iptConfidenceRegion_iff, iptPValueAt_def, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hA]
  linarith [iptPValue_valid_of_indexPerm μ X D γ hε_meas hε_ex hπ0 hσ0 h_mul hV hα]

private noncomputable def pairIndexMulEquiv {n K : ℕ} {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1),
      π k = (π s).trans (π r) ∧ σ k = (σ s).trans (σ r))
    (h_inj : Function.Injective (fun k : Fin (K + 1) ↦ (π k, σ k))) (r : Fin (K + 1)) :
    Equiv.Perm (Fin (K + 1)) :=
  Equiv.ofBijective (fun s ↦ (h_closed r s).choose) (Finite.injective_iff_bijective.mp
    fun s₁ s₂ hs ↦ by
      obtain ⟨hπ₁, hσ₁⟩ := (h_closed r s₁).choose_spec
      obtain ⟨hπ₂, hσ₂⟩ := (h_closed r s₂).choose_spec
      refine h_inj (Prod.ext (Equiv.ext fun i ↦ (π r).injective ?_)
        (Equiv.ext fun j ↦ (σ r).injective ?_))
      · simpa using Equiv.congr_fun (hπ₁.symm.trans ((congrArg π hs).trans hπ₂)) i
      · simpa using Equiv.congr_fun (hσ₁.symm.trans ((congrArg σ hs).trans hσ₂)) j)

/-- Finite-sample validity of the dyadic invariant permutation test for an injective
composition-closed family of two-way permutations under doubly exchangeable errors and $\beta=0$. -/
theorem iptPValue_valid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n p d r K : ℕ}
    [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeableStacked μ ε) {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
    (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1)
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1),
      π k = (π s).trans (π r) ∧ σ k = (σ s).trans (σ r))
    (h_inj : Function.Injective (fun k : Fin (K + 1) ↦ (π k, σ k)))
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α :=
  iptPValue_valid_of_indexPerm μ X D γ hε_meas hε_ex hπ0 hσ0
    (τ := pairIndexMulEquiv h_closed h_inj) (fun r s ↦ (h_closed r s).choose_spec) hV hα

/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` for an injective
composition-closed family of two-way permutations under doubly exchangeable errors. -/
theorem iptConfidenceRegion_coverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n p d r K : ℕ}
    [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeableStacked μ ε) {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
    (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1)
    (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1),
      π k = (π s).trans (π r) ∧ σ k = (σ s).trans (σ r))
    (h_inj : Function.Injective (fun k : Fin (K + 1) ↦ (π k, σ k)))
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  iptConfidenceRegion_coverage_of_indexPerm μ X D γ β hε_meas hε_ex hπ0 hσ0
    (τ := pairIndexMulEquiv h_closed h_inj) (fun r s ↦ (h_closed r s).choose_spec) hV hα

/-! ### 4. Cyclic Block Permutation Subgroup, Trace Bounds, and Unconditional Validity -/

/-- Cyclic shift permutation `s ↦ (r + s) mod (K + 1)` on `Fin (K + 1)`. -/
def cyclicIndexShiftPerm (K : ℕ) (r : Fin (K + 1)) : Equiv.Perm (Fin (K + 1)) where
  toFun s := ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  invFun s := ⟨(s.val + (K + 1 - r.val)) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  left_inv s := by
    ext; dsimp only; rw [Nat.mod_add_mod,
      show r.val + s.val + (K + 1 - r.val) = s.val + (K + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt s.isLt]
  right_inv s := by
    ext; dsimp only; rw [Nat.add_mod_mod,
      show r.val + (s.val + (K + 1 - r.val)) = s.val + (K + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt s.isLt]
@[simp, grind =] theorem coe_cyclicIndexShiftPerm (K : ℕ) (r s : Fin (K + 1)) :
    (cyclicIndexShiftPerm K r s : ℕ) = (r.val + s.val) % (K + 1) := by rfl

/-- Compatibility of `cyclicIndexShiftPerm K` with addition in `ZMod (K + 1)`. -/
theorem natCast_zmod_cyclicIndexShiftPerm (K : ℕ) (r s : Fin (K + 1)) :
    ((cyclicIndexShiftPerm K r s : ℕ) : ZMod (K + 1)) = (r.val : ZMod (K + 1)) + s.val := by
  rw [coe_cyclicIndexShiftPerm, ZMod.natCast_mod, Nat.cast_add]

/-- Zero-indexed cyclic block shift on $\{0, \dots, n - 1\}$ with block size $K + 1$. -/
def cyclicBlockIdx (n K k i : ℕ) : ℕ :=
  if i < (K + 1) * (n / (K + 1)) then (i / (K + 1)) * (K + 1) + (i % (K + 1) + k) % (K + 1) else i
theorem cyclicBlockIdx_def (n K k i : ℕ) : cyclicBlockIdx n K k i =
    if i < (K + 1) * (n / (K + 1)) then (i / (K + 1)) * (K + 1) + (i % (K + 1) + k) % (K + 1)
    else i := by rfl

private lemma cyclicBlockIdx_lt_prefix {n K k i : ℕ} (hi : i < (K + 1) * (n / (K + 1))) :
    cyclicBlockIdx n K k i < (K + 1) * (n / (K + 1)) := by
  rw [cyclicBlockIdx_def, ite_eq_left hi]
  have hle : i / (K + 1) + 1 ≤ n / (K + 1) := Nat.div_lt_of_lt_mul hi
  calc (i / (K + 1)) * (K + 1) + (i % (K + 1) + k) % (K + 1)
      < (i / (K + 1)) * (K + 1) + (K + 1) := Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos K)) _
    _ = (i / (K + 1) + 1) * (K + 1) := by ring
    _ ≤ (K + 1) * (n / (K + 1)) := mul_comm (n / (K + 1)) (K + 1) ▸ Nat.mul_le_mul_right _ hle
private lemma cyclicBlockIdx_lt {n K k i : ℕ} (hi : i < n) : cyclicBlockIdx n K k i < n := by
  by_cases h : i < (K + 1) * (n / (K + 1))
  · exact (cyclicBlockIdx_lt_prefix h).trans_le (Nat.mul_div_le n (K + 1))
  · rw [cyclicBlockIdx_def, ite_eq_right h]; exact hi
private lemma cyclicBlockIdx_div_of_lt {n K k i : ℕ} (hi : i < (K + 1) * (n / (K + 1))) :
    cyclicBlockIdx n K k i / (K + 1) = i / (K + 1) := by
  rw [cyclicBlockIdx_def, ite_eq_left hi, mul_comm (i / (K + 1)) (K + 1),
    Nat.mul_add_div (Nat.succ_pos K),
    Nat.div_eq_zero_iff.mpr (Or.inr (Nat.mod_lt _ (Nat.succ_pos K))), add_zero]
private lemma cyclicBlockIdx_mod_of_lt {n K k i : ℕ} (hi : i < (K + 1) * (n / (K + 1))) :
    cyclicBlockIdx n K k i % (K + 1) = (i % (K + 1) + k) % (K + 1) := by
  rw [cyclicBlockIdx_def, ite_eq_left hi, mul_comm (i / (K + 1)) (K + 1), Nat.mul_add_mod,
    Nat.mod_mod]
private lemma cyclicBlockIdx_mod_eq (n K k i : ℕ) :
    cyclicBlockIdx n K (k % (K + 1)) i = cyclicBlockIdx n K k i := by
  by_cases hi : i < (K + 1) * (n / (K + 1)) <;> simp [cyclicBlockIdx_def, hi]
private lemma cyclicBlockIdx_zero_of_dvd {n K k i : ℕ} (hk : (K + 1) ∣ k) :
    cyclicBlockIdx n K k i = i := by
  rw [← cyclicBlockIdx_mod_eq, Nat.mod_eq_zero_of_dvd hk]
  by_cases hi : i < (K + 1) * (n / (K + 1))
  · rw [cyclicBlockIdx_def, ite_eq_left hi, add_zero, Nat.mod_mod_of_dvd i (dvd_refl (K + 1)),
      mul_comm (i / (K + 1)) (K + 1), Nat.div_add_mod]
  · rw [cyclicBlockIdx_def, ite_eq_right hi]
private lemma cyclicBlockIdx_comp (n K r s i : ℕ) :
    cyclicBlockIdx n K r (cyclicBlockIdx n K s i) = cyclicBlockIdx n K (r + s) i := by
  by_cases hi : i < (K + 1) * (n / (K + 1))
  · rw [cyclicBlockIdx_def, ite_eq_left (cyclicBlockIdx_lt_prefix hi), cyclicBlockIdx_div_of_lt hi,
      cyclicBlockIdx_mod_of_lt hi, cyclicBlockIdx_def, ite_eq_left hi]
    congr 1; rw [Nat.mod_add_mod, add_assoc, add_comm s r]
  · simp [cyclicBlockIdx_def, ite_eq_right hi]

/-- Un-conjugated cyclic block permutation $\tilde{\psi}_k \in S_n$ shifting each contiguous block
of size $K + 1$ in $\{0, \dots, (K + 1)\lfloor n / (K + 1)\rfloor - 1\}$ cyclically by $k$. -/
def cyclicBlockPerm (n K k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨cyclicBlockIdx n K k i.val, cyclicBlockIdx_lt i.isLt⟩
  invFun i := ⟨cyclicBlockIdx n K ((K + 1) - k % (K + 1)) i.val, cyclicBlockIdx_lt i.isLt⟩
  left_inv i := by
    ext; dsimp only; rw [← cyclicBlockIdx_mod_eq n K k i.val, cyclicBlockIdx_comp,
      Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k (Nat.succ_pos K)))]
    exact cyclicBlockIdx_zero_of_dvd (dvd_refl (K + 1))
  right_inv i := by
    ext; dsimp only; rw [← cyclicBlockIdx_mod_eq n K k, cyclicBlockIdx_comp,
      Nat.add_sub_of_le (le_of_lt (Nat.mod_lt k (Nat.succ_pos K)))]
    exact cyclicBlockIdx_zero_of_dvd (dvd_refl (K + 1))
@[simp, grind =] theorem coe_cyclicBlockPerm (n K k : ℕ) (i : Fin n) :
    (cyclicBlockPerm n K k i : ℕ) = cyclicBlockIdx n K k i.val := by rfl

/-- Explicit piecewise shift formula for `cyclicBlockPerm n K k i` on active prefix indices. -/
theorem coe_cyclicBlockPerm_eq_ite {n K k : ℕ} (hk : k ≤ K) (i : Fin n)
    (hi : i.val < (K + 1) * (n / (K + 1))) :
    (cyclicBlockPerm n K k i : ℕ) =
      if i.val % (K + 1) + 1 ≤ K + 1 - k then i.val + k else i.val - (K + 1 - k) := by
  rw [coe_cyclicBlockPerm, cyclicBlockIdx_def, ite_eq_left hi]
  have hdiv_mod : (i.val / (K + 1)) * (K + 1) + i.val % (K + 1) = i.val := by
    rw [mul_comm, Nat.div_add_mod]
  have hrem_lt : i.val % (K + 1) < K + 1 := Nat.mod_lt _ (Nat.succ_pos K)
  by_cases hle : i.val % (K + 1) + 1 ≤ K + 1 - k
  · rw [ite_eq_left hle, Nat.mod_eq_of_lt (by omega : i.val % (K + 1) + k < K + 1)]; omega
  · rw [ite_eq_right hle, Nat.mod_eq_sub_mod (by omega : K + 1 ≤ i.val % (K + 1) + k),
      Nat.mod_eq_of_lt (by omega : i.val % (K + 1) + k - (K + 1) < K + 1)]; omega

@[simp, grind =] theorem cyclicBlockPerm_zero (n K : ℕ) : cyclicBlockPerm n K 0 = 1 := by
  refine Equiv.ext fun i ↦ Fin.ext ?_; simp [cyclicBlockIdx_zero_of_dvd (dvd_zero (K + 1))]

/-- Composition law `(cyclicBlockPerm n K s).trans (cyclicBlockPerm n K r) =
cyclicBlockPerm n K ((r + s) % (K + 1))`. -/
theorem cyclicBlockPerm_trans (n K r s : ℕ) :
    (cyclicBlockPerm n K s).trans (cyclicBlockPerm n K r) =
      cyclicBlockPerm n K ((r + s) % (K + 1)) := by
  refine Equiv.ext fun i ↦ Fin.ext ?_; simp [cyclicBlockIdx_comp, cyclicBlockIdx_mod_eq]

/-- Conjugated cyclic block permutation $\psi_k = \pi^{-1} \circ \tilde{\psi}_k \circ \pi$. -/
def algConstructPerm {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin (K + 1)) :
    Equiv.Perm (Fin n) := π.symm.trans ((cyclicBlockPerm n K k.val).trans π)
theorem algConstructPerm_def {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin (K + 1)) :
    algConstructPerm K π k = π.symm.trans ((cyclicBlockPerm n K k.val).trans π) := by rfl
@[simp, grind =] theorem algConstructPerm_apply {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n))
    (k : Fin (K + 1)) (i : Fin n) :
    algConstructPerm K π k i = π (cyclicBlockPerm n K k.val (π.symm i)) := by rfl
@[simp, grind =] theorem algConstructPerm_zero {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n)) :
    algConstructPerm K π 0 = 1 := by refine Equiv.ext fun i ↦ ?_; simp [algConstructPerm_def]

/-- Exact cyclic composition law for `algConstructPerm`: composing shifts `s` and `r` yields shift
`(r + s) mod (K + 1)`. -/
theorem algConstructPerm_trans {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n)) (r s : Fin (K + 1)) :
    (algConstructPerm K π s).trans (algConstructPerm K π r) =
      algConstructPerm K π ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  refine Equiv.ext fun i ↦ ?_
  simp only [Equiv.trans_apply, algConstructPerm_apply, Equiv.symm_apply_apply]
  exact congrArg π (Equiv.congr_fun (cyclicBlockPerm_trans n K r.val s.val) (π.symm i))

/-- Compatibility of `algConstructPerm K π` with `cyclicIndexShiftPerm K`. -/
theorem algConstructPerm_cyclicIndexShiftPerm {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n))
    (r s : Fin (K + 1)) : algConstructPerm K π (cyclicIndexShiftPerm K r s) =
      (algConstructPerm K π s).trans (algConstructPerm K π r) :=
  (algConstructPerm_trans K π r s).symm

/-- Existential group-closure form for `algConstructPerm` over `Fin (K + 1)`. -/
theorem algConstructPerm_comp {n : ℕ} (K : ℕ) (π : Equiv.Perm (Fin n)) (r s : Fin (K + 1)) :
    ∃ k : Fin (K + 1),
      algConstructPerm K π k = (algConstructPerm K π s).trans (algConstructPerm K π r) :=
  ⟨cyclicIndexShiftPerm K r s, algConstructPerm_cyclicIndexShiftPerm K π r s⟩

/-- When $K + 1 \le n$, the $K + 1$ permutations `algConstructPerm K π k` are pairwise distinct. -/
theorem injective_algConstructPerm {n K : ℕ} (hKn : K + 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (algConstructPerm K π) := by
  intro k₁ k₂ hk
  have h1 := Equiv.congr_fun hk (π ⟨0, lt_of_lt_of_le (Nat.succ_pos K) hKn⟩)
  simp only [algConstructPerm_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at h1
  have h2 := congrArg Fin.val h1
  have hprefix : 0 < (K + 1) * (n / (K + 1)) :=
    Nat.mul_pos (Nat.succ_pos K) (Nat.div_pos hKn (Nat.succ_pos K))
  simp only [coe_cyclicBlockPerm, cyclicBlockIdx_def, ite_eq_left hprefix,
    Nat.zero_div, zero_mul, Nat.zero_mod, zero_add] at h2
  rw [Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at h2; exact Fin.ext h2

private lemma algConstructPerm_ne_self_of_lt_prefix {n K : ℕ} (π : Equiv.Perm (Fin n))
    {k : Fin (K + 1)} (hk : k ≠ 0) {i : Fin n}
    (hprefix : (π.symm i).val < (K + 1) * (n / (K + 1))) : algConstructPerm K π k i ≠ i := by
  intro hfix
  have h1 : cyclicBlockPerm n K k.val (π.symm i) = π.symm i := by
    simpa [algConstructPerm_apply] using congrArg π.symm hfix
  have h2 := congrArg (fun x : Fin n ↦ x.val % (K + 1)) h1
  rw [coe_cyclicBlockPerm, cyclicBlockIdx_mod_of_lt hprefix] at h2
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
  have hk_lt : k.val < K + 1 := k.isLt
  have hrem_lt : (π.symm i).val % (K + 1) < K + 1 := Nat.mod_lt _ (Nat.succ_pos K)
  by_cases hsum : (π.symm i).val % (K + 1) + k.val < K + 1
  · rw [Nat.mod_eq_of_lt hsum] at h2; omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt hsum),
      Nat.mod_eq_of_lt (by omega : (π.symm i).val % (K + 1) + k.val - (K + 1) < K + 1)] at h2; omega

/-- Every non-identity cyclic block permutation `algConstructPerm K π k.succ` has at most $K$ fixed
points, corresponding at most to the $n \bmod (K + 1) \le K$ trailing remainder indices. -/
theorem card_fixedPoints_algConstructPerm_le {n K : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin K) :
    #(Finset.univ.filter fun i : Fin n ↦ algConstructPerm K π k.succ i = i) ≤ K := by
  let m := (K + 1) * (n / (K + 1))
  let S := Finset.univ.filter fun i : Fin n ↦ algConstructPerm K π k.succ i = i
  have hge : ∀ i ∈ S, m ≤ (π.symm i).val := fun i hi ↦ le_of_not_gt fun hlt ↦
    algConstructPerm_ne_self_of_lt_prefix π (Fin.succ_ne_zero k) hlt (Finset.mem_filter.mp hi).2
  have hmaps : Set.MapsTo (fun i : Fin n ↦ (π.symm i).val - m) S (Finset.range (n % (K + 1))) := by
    intro i hi; rw [Finset.mem_coe, Finset.mem_range]
    have hdiv := Nat.div_add_mod n (K + 1); have hlt := (π.symm i).isLt; have hmi := hge i hi
    dsimp only [m] at *; omega
  have hinj : Set.InjOn (fun i : Fin n ↦ (π.symm i).val - m) S := by
    intro i₁ hi₁ i₂ hi₂ heq; have hm₁ := hge i₁ hi₁; have hm₂ := hge i₂ hi₂
    dsimp only [m] at *; exact π.symm.injective (Fin.ext (by omega))
  have hcard : #S ≤ #(Finset.range (n % (K + 1))) := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  exact hcard.trans (Nat.lt_succ_iff.mp (Nat.mod_lt n (Nat.succ_pos K)))

/-- General trace bound $|\mathrm{tr}(P_k)| \le K^2$ for every non-identity two-way cyclic block
permutation matrix $P_k$, without requiring $(K + 1) \mid n$. -/
theorem abs_trace_dyadicPermMat_algConstructPerm_le {n K : ℕ}
    (π_row π_col : Equiv.Perm (Fin n)) (k : Fin K) :
    |(dyadicPermMat (algConstructPerm K π_row k.succ)
      (algConstructPerm K π_col k.succ)).trace| ≤ (K : ℝ) ^ 2 := by
  rw [trace_dyadicPermMat, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), sq]
  exact mul_le_mul (by exact_mod_cast card_fixedPoints_algConstructPerm_le π_row k)
    (by exact_mod_cast card_fixedPoints_algConstructPerm_le π_col k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When $(K + 1) \mid n$, every non-identity `algConstructPerm K π k` is fixed-point-free. -/
theorem algConstructPerm_ne_self_of_dvd {n K : ℕ} (hdvd : (K + 1) ∣ n)
    (π : Equiv.Perm (Fin n)) {k : Fin (K + 1)} (hk : k ≠ 0) (i : Fin n) :
    algConstructPerm K π k i ≠ i :=
  algConstructPerm_ne_self_of_lt_prefix π hk
    (by rw [Nat.mul_div_cancel' hdvd]; exact (π.symm i).isLt)

/-- When $(K + 1) \mid n$, every non-identity two-way cyclic block matrix $P_k$ has trace zero. -/
theorem trace_dyadicPermMat_algConstructPerm_eq_zero {n K : ℕ} (hdvd : (K + 1) ∣ n)
    (π_row π_col : Equiv.Perm (Fin n)) (k : Fin K) :
    (dyadicPermMat (algConstructPerm K π_row k.succ) (algConstructPerm K π_col k.succ)).trace = 0 :=
  trace_dyadicPermMat_eq_zero_of_row_derangement
    (algConstructPerm_ne_self_of_dvd hdvd π_row (Fin.succ_ne_zero k))

/-- Unconditional finite-sample validity of the dyadic invariant permutation test using
`algConstructPerm K π_row` and `algConstructPerm K π_col` for arbitrary $n, p, d, r, K$. -/
theorem iptPValue_algConstructPerm_valid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n p d r K : ℕ}
    [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeableStacked μ ε) (π_row π_col : Equiv.Perm (Fin n))
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : ∀ k : Fin K, IsPartiallingOutMatrix X
      (dyadicPermMatrix (algConstructPerm K π_row k.succ)
        (algConstructPerm K π_col k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V
      (fun k ↦ dyadicPermMat (algConstructPerm K π_row k.succ) (algConstructPerm K π_col k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α :=
  iptPValue_valid_of_indexPerm μ X D γ hε_meas hε_ex (algConstructPerm_zero K π_row)
    (algConstructPerm_zero K π_col) (τ := cyclicIndexShiftPerm K)
    (fun r s ↦ ⟨algConstructPerm_cyclicIndexShiftPerm K π_row r s,
      algConstructPerm_cyclicIndexShiftPerm K π_col r s⟩) hV hα

/-- Unconditional finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` using
`algConstructPerm K π_row` and `algConstructPerm K π_col` for arbitrary $n, p, d, r, K$. -/
theorem iptConfidenceRegion_algConstructPerm_coverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n p d r K : ℕ}
    [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeableStacked μ ε) (π_row π_col : Equiv.Perm (Fin n))
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : ∀ k : Fin K, IsPartiallingOutMatrix X
      (dyadicPermMatrix (algConstructPerm K π_row k.succ)
        (algConstructPerm K π_col k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ dyadicPermMat (algConstructPerm K π_row k.succ) (algConstructPerm K π_col k.succ))
      (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  iptConfidenceRegion_coverage_of_indexPerm μ X D γ β hε_meas hε_ex (algConstructPerm_zero K π_row)
    (algConstructPerm_zero K π_col) (τ := cyclicIndexShiftPerm K)
    (fun r s ↦ ⟨algConstructPerm_cyclicIndexShiftPerm K π_row r s,
      algConstructPerm_cyclicIndexShiftPerm K π_col r s⟩) hV hα

/-! ### 5. Non-Degenerate Rademacher Non-Vacuity Witness ($n = 2, K = 1, p = 1, d = 1$) -/

/-- Concrete non-vacuity witness for finite-sample validity of the dyadic invariant permutation
test on a $2 \times 2$ dyadic array ($N = 4, K = 1, p = 1, d = 1, 2p = 2 < 4$) with cyclic block
permutations and non-degenerate i.i.d. Rademacher row, column, and cell random effects. -/
theorem nonvacuity_dyadic_ipt_n2_K1
    (X : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ) (D : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ) (γ : Fin 1 → ℝ) :
    ∃ (V : Fin 1 → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2 - 2 * 1)) ℝ),
      (∀ k : Fin 1, IsPartiallingOutMatrix X
        (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) X) (V k)) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        (randomEffectsMeasure (n := 2) TauCeti.Probability.rademacherMeasure
          TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure).real
          {ω | iptPValue D V
            (fun k ↦ dyadicPermMat (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ))
            (dyadicOutcomeVec X D γ 0 (dyadicStackVec (randomEffectsError 2 ω))) ≤ α} ≤ α) := by
  let V : Fin 1 → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2 - 2 * 1)) ℝ := fun k ↦
    choosePartiallingOutMatrix X
      (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) X) (by decide)
  have hV : ∀ k : Fin 1, IsPartiallingOutMatrix X
      (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) X) (V k) :=
    fun k ↦ isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ (by decide)
  refine ⟨V, hV, fun α hα ↦ ?_⟩
  have hε_meas : Measurable (fun ω : RandomEffectsSpace 2 ↦
      dyadicStackVec (randomEffectsError 2 ω)) :=
    (measurable_dyadicStackVec 2).comp (measurable_randomEffectsError 2)
  have hε_ex := (isDoublyExchangeableStacked_dyadicStackVec_iff
    (randomEffectsMeasure (n := 2) TauCeti.Probability.rademacherMeasure
      TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure)
    (measurable_randomEffectsError 2)).mpr (isDoublyExchangeable_randomEffectsError _ _ _)
  exact iptPValue_algConstructPerm_valid _ X D γ hε_meas hε_ex 1 1 hV hα

end Papers.arxiv_2601_08610
