module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou, "Binary Cyclic Gradient Coding: Exact
Recovery and Robustness to Compression", arXiv:2610.20087 (v2),
https://arxiv.org/abs/2610.20087v2. Original paper copyright (c) 2026 Hassan Ou-azzou, Imad
Kissami, and El Houcine Bergou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-!
# Gradient Coding Framework, Binary Schemes, and Fractional Repetition Codes

Formalization of Section 2 of Hassan Ou-azzou,
Imad Kissami, and El Houcine Bergou, *Binary Cyclic Gradient Coding: Exact Recovery and Robustness
to Compression* (`arXiv:2610.20087v2`, `main.tex`).

## Main declarations

- **Empirical risk, gradients, and recovery threshold**:
  `Papers.arxiv_2610_20087.empiricalLoss`, `Papers.arxiv_2610_20087.gdStep`,
  `Papers.arxiv_2610_20087.partialGrad`, `Papers.arxiv_2610_20087.fullGrad`,
  `Papers.arxiv_2610_20087.hasFDerivAt_empiricalLoss`,
  `Papers.arxiv_2610_20087.hasFDerivAt_empiricalLoss_biUnion`,
  `Papers.arxiv_2610_20087.onesVec`, `Papers.arxiv_2610_20087.suppVec`,
  `Papers.arxiv_2610_20087.encodedGrad`, `Papers.arxiv_2610_20087.IsDecodingVector`,
  `Papers.arxiv_2610_20087.decodedGrad`, `Papers.arxiv_2610_20087.decodedGrad_eq_fullGrad`,
  `Papers.arxiv_2610_20087.CanRecoverAtSize`,
  `Papers.arxiv_2610_20087.IsExactRecoveryThreshold`,
  `Papers.arxiv_2610_20087.SatisfiesBSpan`,
  `Papers.arxiv_2610_20087.satisfiesBSpan_iff_exists_isDecodingVector`.
- **Binary gradient coding**:
  `Papers.arxiv_2610_20087.IsBinaryMatrix`, `Papers.arxiv_2610_20087.IsBinaryVec`,
  `Papers.arxiv_2610_20087.indicatorVec`,
  `Papers.arxiv_2610_20087.encodedGrad_of_isBinaryMatrix`,
  `Papers.arxiv_2610_20087.IsFinsetPartition`,
  `Papers.arxiv_2610_20087.exists_class_subset_and_indicatorVec_vecMul_of_isFinsetPartition`.
- **Fractional Repetition Codes via Kronecker products**:
  `Papers.arxiv_2610_20087.frcBlockMatrix`,
  `Papers.arxiv_2610_20087.frcBlockMatrix_eq_kronecker`,
  `Papers.arxiv_2610_20087.frcMatrix`, `Papers.arxiv_2610_20087.frcMatrix_eq_kronecker`,
  `Papers.arxiv_2610_20087.frcClassBlock`,
  `Papers.arxiv_2610_20087.sum_frcClassBlock_frcMatrix_eq_onesVec`,
  `Papers.arxiv_2610_20087.frcPermMatrix`,
  `Papers.arxiv_2610_20087.frcPermMatrix_eq_kronecker`,
  `Papers.arxiv_2610_20087.IsPermEquivalent`,
  `Papers.arxiv_2610_20087.isPermEquivalent_frcMatrix_frcPermMatrix`.

## Source correspondence

- Section 2.1: `\label{eq:erm}`, recovery threshold,
  Definition 2.1.
- Section 2.2: Proposition 2.3, `\label{eq:BFRCprime}`.

## Formalization Notes

None.
-/

public section

open scoped Finset Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2610_20087

/-! ### Section 2.1: Empirical Risk, Partial Gradients, and Recovery Threshold -/

section EmpiricalRisk

variable {α β ι V : Type*}

/-- Empirical risk objective $L(\mathcal{D}, \theta) = \sum_{x \in \mathcal{D}} \phi(x; \theta)$
over a finite dataset $\mathcal{D}$. -/
def empiricalLoss (φ : α → β → ℝ) (D : Finset α) (θ : β) : ℝ := ∑ x ∈ D, φ x θ

theorem empiricalLoss_def (φ : α → β → ℝ) (D : Finset α) (θ : β) :
    empiricalLoss φ D θ = ∑ x ∈ D, φ x θ := by rfl

@[simp, grind =]
theorem empiricalLoss_empty (φ : α → β → ℝ) (θ : β) : empiricalLoss φ ∅ θ = 0 :=
  Finset.sum_empty

/-- Empirical loss decomposes additively over a pairwise-disjoint family of dataset chunks. -/
theorem empiricalLoss_biUnion_eq_sum_of_pairwiseDisjoint [DecidableEq α]
    (φ : α → β → ℝ) (J : Finset ι) (D : ι → Finset α)
    (hD : (J : Set ι).PairwiseDisjoint D) (θ : β) :
    empiricalLoss φ (J.biUnion D) θ = ∑ j ∈ J, empiricalLoss φ (D j) θ :=
  Finset.sum_biUnion hD

/-- One gradient descent step $\theta_{t+1} = \theta_t - \gamma g$. -/
def gdStep [AddCommGroup V] [Module ℝ V] (γ : ℝ) (θ g : V) : V := θ - γ • g

theorem gdStep_def [AddCommGroup V] [Module ℝ V] (γ : ℝ) (θ g : V) :
    gdStep γ θ g = θ - γ • g := by rfl

@[simp, grind =]
theorem gdStep_zero_right [AddCommGroup V] [Module ℝ V] (γ : ℝ) (θ : V) :
    gdStep γ θ 0 = θ := by simp [gdStep]

@[simp, grind =]
theorem gdStep_zero_left [AddCommGroup V] [Module ℝ V] (θ g : V) :
    gdStep 0 θ g = θ := by simp [gdStep]

/-- Partial gradient $\mathbf{g}_j = \sum_{x \in \mathcal{D}_j} \nabla \phi(x; \theta)$ over a
dataset chunk $\mathcal{D}_j$. -/
def partialGrad [AddCommMonoid V] (gSample : α → β → V) (D : Finset α) (θ : β) : V :=
  ∑ x ∈ D, gSample x θ

theorem partialGrad_def [AddCommMonoid V] (gSample : α → β → V) (D : Finset α) (θ : β) :
    partialGrad gSample D θ = ∑ x ∈ D, gSample x θ := by rfl

@[simp, grind =]
theorem partialGrad_empty [AddCommMonoid V] (gSample : α → β → V) (θ : β) :
    partialGrad gSample ∅ θ = 0 := Finset.sum_empty

/-- Full gradient $\mathbf{g} = \sum_{j=0}^{k-1} \mathbf{g}_j$. -/
def fullGrad [AddCommMonoid V] {k : ℕ} (g : Fin k → V) : V := ∑ j : Fin k, g j

theorem fullGrad_def [AddCommMonoid V] {k : ℕ} (g : Fin k → V) :
    fullGrad g = ∑ j : Fin k, g j := by rfl

/-- Full gradient decomposition over a pairwise-disjoint dataset
partition $\mathcal{D}_0, \ldots, \mathcal{D}_{k-1}$. -/
theorem fullGrad_partialGrad_eq_partialGrad_biUnion [DecidableEq α] [AddCommMonoid V] {k : ℕ}
    (gSample : α → β → V) (D : Fin k → Finset α)
    (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) (θ : β) :
    fullGrad (fun j ↦ partialGrad gSample (D j) θ) =
      partialGrad gSample (Finset.univ.biUnion D) θ := by
  have hD' : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint D := by simpa using hD
  simpa [fullGrad, partialGrad] using (Finset.sum_biUnion hD').symm

/-- Fréchet derivative of `empiricalLoss φ D` in a real inner product space equals `innerSL ℝ` of
`partialGrad gradSample D`. -/
theorem hasFDerivAt_empiricalLoss [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : α → V → ℝ} {gradSample : α → V → V} {D : Finset α} {θ : V}
    (hDiff : ∀ x ∈ D, HasFDerivAt (φ x) (innerSL ℝ (gradSample x θ)) θ) :
    HasFDerivAt (empiricalLoss φ D) (innerSL ℝ (partialGrad gradSample D θ)) θ := by
  classical
  have hsum :
      HasFDerivAt (fun w ↦ ∑ x ∈ D, φ x w) (∑ x ∈ D, innerSL ℝ (gradSample x θ)) θ :=
    HasFDerivAt.fun_sum hDiff
  have hfun : (fun w ↦ ∑ x ∈ D, φ x w) = empiricalLoss φ D := by
    funext w; exact (empiricalLoss_def φ D w).symm
  rw [hfun] at hsum
  simpa only [partialGrad_def, map_sum] using hsum

/-- Over a pairwise-disjoint partition `(D j)_{j ∈ [k]}`, the gradient of the total empirical loss
equals `fullGrad` of the chunk gradients. -/
theorem hasFDerivAt_empiricalLoss_biUnion [DecidableEq α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {k : ℕ} {φ : α → V → ℝ} {gradSample : α → V → V}
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) {θ : V}
    (hDiff : ∀ x ∈ Finset.univ.biUnion D, HasFDerivAt (φ x) (innerSL ℝ (gradSample x θ)) θ) :
    HasFDerivAt (empiricalLoss φ (Finset.univ.biUnion D))
      (innerSL ℝ (fullGrad (fun j ↦ partialGrad gradSample (D j) θ))) θ := by
  rw [fullGrad_partialGrad_eq_partialGrad_biUnion gradSample D hD θ]
  exact hasFDerivAt_empiricalLoss hDiff

end EmpiricalRisk

section EncodingAndBSpan

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- The all-ones vector $\mathbf{1}_{1 \times k} \in \mathbb{R}^k$. -/
def onesVec (k : ℕ) : Fin k → ℝ := fun _ ↦ 1

theorem onesVec_def (k : ℕ) : onesVec k = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply {k : ℕ} (j : Fin k) : onesVec k j = 1 := by rfl

/-- The support $\mathrm{supp}(x) = \{i \in [m] \mid x_i \neq 0\}$ of $x \in \mathbb{R}^m$. -/
noncomputable def suppVec {m : ℕ} (x : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ x i ≠ 0)

theorem suppVec_def {m : ℕ} (x : Fin m → ℝ) :
    suppVec x = Finset.univ.filter (fun i ↦ x i ≠ 0) := by rfl

@[simp, grind =]
theorem mem_suppVec_iff {m : ℕ} {x : Fin m → ℝ} {i : Fin m} :
    i ∈ suppVec x ↔ x i ≠ 0 := by simp [suppVec]

/-- An index lies outside `suppVec x` if and only if the entry `x i` vanishes. -/
theorem notMem_suppVec_iff {m : ℕ} {x : Fin m → ℝ} {i : Fin m} :
    i ∉ suppVec x ↔ x i = 0 := by simp [suppVec]

@[simp]
theorem suppVec_zero (m : ℕ) : suppVec (0 : Fin m → ℝ) = ∅ := by ext i; simp

@[simp]
theorem suppVec_onesVec (k : ℕ) : suppVec (onesVec k) = Finset.univ := by ext i; simp

/-- Encoded gradient message $\widehat{\mathbf{g}}_i = \sum_{j=0}^{k-1} b_{i,j} \mathbf{g}_j$. -/
def encodedGrad {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → V) (i : Fin n) : V :=
  ∑ j : Fin k, B i j • g j

theorem encodedGrad_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → V) (i : Fin n) :
    encodedGrad B g i = ∑ j : Fin k, B i j • g j := by rfl

/-- Worker $i$'s encoded gradient message restricts to $\mathrm{supp}(\mathbf{b}_i)$. -/
theorem encodedGrad_eq_sum_suppVec {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → V)
    (i : Fin n) :
    encodedGrad B g i = ∑ j ∈ suppVec (B i), B i j • g j := by
  rw [encodedGrad]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [notMem_suppVec_iff] at hj; simp [hj]

/-- A vector $\mathbf{a} \in \mathbb{R}^n$ is a decoding vector for encoding matrix
$\mathbf{B} \in \mathbb{R}^{n \times k}$ on responding set $I \subseteq [n]$ if
$\mathrm{supp}(\mathbf{a}) \subseteq I$ and $\mathbf{a}\mathbf{B} = \mathbf{1}_{1 \times k}$. -/
def IsDecodingVector {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (I : Finset (Fin n)) (a : Fin n → ℝ) : Prop :=
  suppVec a ⊆ I ∧ Matrix.vecMul a B = onesVec k

theorem isDecodingVector_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (I : Finset (Fin n)) (a : Fin n → ℝ) :
    IsDecodingVector B I a = (suppVec a ⊆ I ∧ Matrix.vecMul a B = onesVec k) := by rfl

@[simp, grind =]
theorem isDecodingVector_iff {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {I : Finset (Fin n)} {a : Fin n → ℝ} :
    IsDecodingVector B I a ↔ suppVec a ⊆ I ∧ Matrix.vecMul a B = onesVec k := by rfl

theorem IsDecodingVector.suppVec_subset {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {I : Finset (Fin n)} {a : Fin n → ℝ} (h : IsDecodingVector B I a) : suppVec a ⊆ I := h.1

theorem IsDecodingVector.vecMul_eq_onesVec {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {I : Finset (Fin n)} {a : Fin n → ℝ} (h : IsDecodingVector B I a) :
    Matrix.vecMul a B = onesVec k := h.2

theorem IsDecodingVector.eq_zero_of_notMem {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {I : Finset (Fin n)} {a : Fin n → ℝ} (h : IsDecodingVector B I a) {i : Fin n} (hi : i ∉ I) :
    a i = 0 := by
  by_contra hne; exact hi (h.1 (mem_suppVec_iff.mpr hne))

theorem IsDecodingVector.mono {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {I J : Finset (Fin n)} {a : Fin n → ℝ} (h : IsDecodingVector B I a) (hIJ : I ⊆ J) :
    IsDecodingVector B J a := ⟨h.1.trans hIJ, h.2⟩

/-- Master's decoded gradient $\sum_{i \in I} a_i \widehat{\mathbf{g}}_i$ assembled from responding
workers $I \subseteq [n]$. -/
def decodedGrad {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → V)
    (I : Finset (Fin n)) (a : Fin n → ℝ) : V :=
  ∑ i ∈ I, a i • encodedGrad B g i

theorem decodedGrad_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → V)
    (I : Finset (Fin n)) (a : Fin n → ℝ) :
    decodedGrad B g I a = ∑ i ∈ I, a i • encodedGrad B g i := by rfl

theorem sum_smul_encodedGrad_eq_sum_vecMul {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin k → V) (a : Fin n → ℝ) :
    ∑ i : Fin n, a i • encodedGrad B g i = ∑ j : Fin k, Matrix.vecMul a B j • g j := by
  simp_rw [encodedGrad, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem decodedGrad_eq_sum_univ_of_suppVec_subset {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin k → V) {I : Finset (Fin n)} {a : Fin n → ℝ} (ha : suppVec a ⊆ I) :
    decodedGrad B g I a = ∑ i : Fin n, a i • encodedGrad B g i := by
  rw [decodedGrad]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiI ↦ ?_
  have hai : a i = 0 := by by_contra hne; exact hiI (ha (mem_suppVec_iff.mpr hne))
  simp [hai]

theorem sum_smul_encodedGrad_eq_fullGrad {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    (g : Fin k → V) {a : Fin n → ℝ} (ha : Matrix.vecMul a B = onesVec k) :
    ∑ i : Fin n, a i • encodedGrad B g i = fullGrad g := by
  rw [sum_smul_encodedGrad_eq_sum_vecMul, ha, fullGrad]; simp

/-- Exact gradient recovery: if $\mathbf{a}$ is a decoding vector for
$\mathbf{B}$ on $I$, then $\sum_{i \in I} a_i \widehat{\mathbf{g}}_i = \mathbf{g}$. -/
theorem decodedGrad_eq_fullGrad {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    (g : Fin k → V) {I : Finset (Fin n)} {a : Fin n → ℝ} (ha : IsDecodingVector B I a) :
    decodedGrad B g I a = fullGrad g := by
  rw [decodedGrad_eq_sum_univ_of_suppVec_subset B g ha.1,
    sum_smul_encodedGrad_eq_fullGrad g ha.2]

end EncodingAndBSpan

section RecoveryThreshold

/-- Exact recovery predicate at response cardinality `K` (Section 2.1, line 139): from any `K ≤ n`
responses `I`, some (possibly nonlinear) decoder recovers `fullGrad g` for all `g : Fin k → V`. -/
def CanRecoverAtSize (V : Type*) [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (K : ℕ) : Prop :=
  K ≤ n ∧ ∀ I : Finset (Fin n), #I = K →
    ∃ dec : (I → V) → V, ∀ g : Fin k → V, dec (fun i : I ↦ encodedGrad B g i.1) = fullGrad g

theorem canRecoverAtSize_def (V : Type*) [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (K : ℕ) :
    CanRecoverAtSize V B K =
      (K ≤ n ∧ ∀ I : Finset (Fin n), #I = K →
        ∃ dec : (I → V) → V, ∀ g : Fin k → V,
          dec (fun i : I ↦ encodedGrad B g i.1) = fullGrad g) := by rfl

@[simp, grind =]
theorem canRecoverAtSize_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} {K : ℕ} :
    CanRecoverAtSize V B K ↔
      K ≤ n ∧ ∀ I : Finset (Fin n), #I = K →
        ∃ dec : (I → V) → V, ∀ g : Fin k → V,
          dec (fun i : I ↦ encodedGrad B g i.1) = fullGrad g := by rfl

/-- `K` is the exact recovery threshold of `B` over `V` (Section 2.1, line 139): `K` is the least
response cardinality enabling exact recovery from any `K` responses by some decoder. -/
def IsExactRecoveryThreshold (V : Type*) [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (K : ℕ) : Prop :=
  IsLeast {m : ℕ | CanRecoverAtSize V B m} K

theorem isExactRecoveryThreshold_def (V : Type*) [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (K : ℕ) :
    IsExactRecoveryThreshold V B K = IsLeast {m : ℕ | CanRecoverAtSize V B m} K := by rfl

@[simp, grind =]
theorem isExactRecoveryThreshold_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} {K : ℕ} :
    IsExactRecoveryThreshold V B K ↔ IsLeast {m : ℕ | CanRecoverAtSize V B m} K := by rfl

/-- Definition 2.1: $\mathbf{B}$ satisfies the $\mathbf{B}$-span condition
for $s$ stragglers if $\mathbf{1}_{1 \times k} \in \mathrm{span}\{\mathbf{b}_i \mid i \in I\}$
for all $|I| = n - s$. -/
def SatisfiesBSpan {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (s : ℕ) : Prop :=
  ∀ I : Finset (Fin n), #I = n - s → onesVec k ∈ Submodule.span ℝ (B '' (I : Set (Fin n)))

theorem satisfiesBSpan_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (s : ℕ) :
    SatisfiesBSpan B s =
      (∀ I : Finset (Fin n), #I = n - s →
        onesVec k ∈ Submodule.span ℝ (B '' (I : Set (Fin n)))) := by
  rfl

@[simp, grind =]
theorem satisfiesBSpan_iff {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} {s : ℕ} :
    SatisfiesBSpan B s ↔
      ∀ I : Finset (Fin n), #I = n - s →
        onesVec k ∈ Submodule.span ℝ (B '' (I : Set (Fin n))) := by
  rfl

theorem mem_span_image_iff_exists_vecMul {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (I : Finset (Fin n)) (v : Fin k → ℝ) :
    v ∈ Submodule.span ℝ (B '' (I : Set (Fin n))) ↔
      ∃ a : Fin n → ℝ, suppVec a ⊆ I ∧ Matrix.vecMul a B = v := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun i' ↦ if i' = i then 1 else 0, fun i' hi' ↦ ?_,
        by ext j; simp [Matrix.vecMul, dotProduct]⟩
      rw [mem_suppVec_iff] at hi'
      by_cases h : i' = i
      · exact h ▸ hi
      · simp [h] at hi'
    · exact ⟨0, by simp, by ext j; simp [Matrix.vecMul, dotProduct]⟩
    · rintro x y _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
      refine ⟨a₁ + a₂, fun i hi ↦ ?_, by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]⟩
      rw [mem_suppVec_iff, Pi.add_apply] at hi
      by_cases h1 : a₁ i = 0
      · exact ha₂ (mem_suppVec_iff.mpr fun h2 ↦ hi (by simp [h1, h2]))
      · exact ha₁ (mem_suppVec_iff.mpr h1)
    · rintro c x _ ⟨a, ha, rfl⟩
      refine ⟨c • a, fun i hi ↦ ?_, by
        ext j; simp [Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum]⟩
      rw [mem_suppVec_iff, Pi.smul_apply, smul_eq_mul] at hi
      exact ha (mem_suppVec_iff.mpr (right_ne_zero_of_mul hi))
  · rintro ⟨a, ha, rfl⟩
    have hEq : Matrix.vecMul a B = ∑ i ∈ I, a i • B i := by
      rw [Finset.sum_fn]
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hiI ↦ ?_).symm
      have hai : a i = 0 := by by_contra hne; exact hiI (ha (mem_suppVec_iff.mpr hne))
      simp [hai]
    rw [hEq]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem onesVec_mem_span_image_iff_exists_isDecodingVector {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) (I : Finset (Fin n)) :
    onesVec k ∈ Submodule.span ℝ (B '' (I : Set (Fin n))) ↔
      ∃ a : Fin n → ℝ, IsDecodingVector B I a :=
  mem_span_image_iff_exists_vecMul B I (onesVec k)

/-- Definition 2.1: Equivalence with existence of decoding vectors. -/
theorem satisfiesBSpan_iff_exists_isDecodingVector {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) (s : ℕ) :
    SatisfiesBSpan B s ↔
      ∀ I : Finset (Fin n), #I = n - s → ∃ a : Fin n → ℝ, IsDecodingVector B I a := by
  simp_rw [SatisfiesBSpan, onesVec_mem_span_image_iff_exists_isDecodingVector]

theorem SatisfiesBSpan.exists_isDecodingVector_of_le {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} {s : ℕ} (hB : SatisfiesBSpan B s)
    {I : Finset (Fin n)} (hI : n - s ≤ #I) :
    ∃ a : Fin n → ℝ, IsDecodingVector B I a := by
  obtain ⟨I₀, hI₀I, hcard⟩ := Finset.exists_subset_card_eq hI
  obtain ⟨a, ha⟩ := (satisfiesBSpan_iff_exists_isDecodingVector B s).mp hB I₀ hcard
  exact ⟨a, ha.mono hI₀I⟩

end RecoveryThreshold

/-! ### Section 2.2: Binary Gradient Coding and Partition-Sum Criterion -/

section BinaryGradientCoding

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- A real matrix $\mathbf{B} \in \mathbb{R}^{m \times n}$ is binary if every entry lies in
$\{0, 1\}$. -/
def IsBinaryMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, B i j = 0 ∨ B i j = 1

theorem isBinaryMatrix_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMatrix B = (∀ i j, B i j = 0 ∨ B i j = 1) := by rfl

@[simp, grind =]
theorem isBinaryMatrix_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} :
    IsBinaryMatrix B ↔ ∀ i j, B i j = 0 ∨ B i j = 1 := by rfl

/-- A real vector $\mathbf{a} \in \mathbb{R}^n$ is binary if every entry lies in $\{0, 1\}$. -/
def IsBinaryVec {n : ℕ} (a : Fin n → ℝ) : Prop := ∀ i, a i = 0 ∨ a i = 1

theorem isBinaryVec_def {n : ℕ} (a : Fin n → ℝ) :
    IsBinaryVec a = (∀ i, a i = 0 ∨ a i = 1) := by rfl

@[simp, grind =]
theorem isBinaryVec_iff {n : ℕ} {a : Fin n → ℝ} :
    IsBinaryVec a ↔ ∀ i, a i = 0 ∨ a i = 1 := by rfl

theorem IsBinaryMatrix.row {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) (i : Fin m) : IsBinaryVec (B i) := hB i

theorem IsBinaryMatrix.eq_one_of_mem_suppVec {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) {i : Fin m} {j : Fin n} (hj : j ∈ suppVec (B i)) :
    B i j = 1 := by
  rw [mem_suppVec_iff] at hj
  rcases hB i j with h0 | h1
  · exact (hj h0).elim
  · exact h1

theorem IsBinaryMatrix.mem_suppVec_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) {i : Fin m} {j : Fin n} :
    j ∈ suppVec (B i) ↔ B i j = 1 := by
  refine ⟨hB.eq_one_of_mem_suppVec, fun h1 ↦ ?_⟩
  simp [h1]

/-- For $\mathbf{B} \in \{0, 1\}^{n \times k}$, each encoded gradient is the unweighted sum
$\widehat{\mathbf{g}}_i = \sum_{j \in \mathrm{supp}(\mathbf{b}_i)} \mathbf{g}_j$. -/
theorem encodedGrad_of_isBinaryMatrix {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    (hB : IsBinaryMatrix B) (g : Fin k → V) (i : Fin n) :
    encodedGrad B g i = ∑ j ∈ suppVec (B i), g j := by
  rw [encodedGrad_eq_sum_suppVec]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hB.eq_one_of_mem_suppVec hj, one_smul]

/-- The indicator vector $\mathbf{1}_K \in \{0, 1\}^n$ of a subset $K \subseteq [n]$. -/
def indicatorVec {n : ℕ} (K : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ K then 1 else 0

theorem indicatorVec_def {n : ℕ} (K : Finset (Fin n)) :
    indicatorVec K = fun i ↦ if i ∈ K then 1 else 0 := by rfl

@[simp, grind =]
theorem indicatorVec_apply {n : ℕ} (K : Finset (Fin n)) (i : Fin n) :
    indicatorVec K i = if i ∈ K then 1 else 0 := by rfl

@[simp]
theorem suppVec_indicatorVec {n : ℕ} (K : Finset (Fin n)) :
    suppVec (indicatorVec K) = K := by ext i; simp [indicatorVec]

/-- Every indicator vector has entries in $\{0, 1\}$. -/
theorem isBinaryVec_indicatorVec {n : ℕ} (K : Finset (Fin n)) :
    IsBinaryVec (indicatorVec K) := fun i ↦ by
  by_cases hi : i ∈ K <;> simp [indicatorVec, hi]

@[simp]
theorem indicatorVec_vecMul {n k : ℕ} (K : Finset (Fin n)) (B : Matrix (Fin n) (Fin k) ℝ) :
    Matrix.vecMul (indicatorVec K) B = ∑ i ∈ K, B i := by
  rw [Finset.sum_fn K (fun i ↦ B i)]
  ext j; simp [Matrix.vecMul, dotProduct, indicatorVec]

@[simp]
theorem decodedGrad_indicatorVec_of_subset {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin k → V) {K I : Finset (Fin n)} (hKI : K ⊆ I) :
    decodedGrad B g I (indicatorVec K) = ∑ i ∈ K, encodedGrad B g i := by
  rw [decodedGrad]
  have hsub : ∑ i ∈ I, indicatorVec K i • encodedGrad B g i =
      ∑ i ∈ K, indicatorVec K i • encodedGrad B g i :=
    (Finset.sum_subset hKI fun i _ hiK ↦ by simp [indicatorVec, hiK]).symm
  rw [hsub]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [indicatorVec, hi]

/-- Finite partition predicate: $(K_j)_{j \in J}$ consists of nonempty pairwise-disjoint blocks
with $\bigcup_{j \in J} K_j = U$. -/
def IsFinsetPartition {α ι : Type*} [DecidableEq α]
    (U : Finset α) (J : Finset ι) (K : ι → Finset α) : Prop :=
  (∀ j ∈ J, (K j).Nonempty) ∧ (J : Set ι).PairwiseDisjoint K ∧ J.biUnion K = U

theorem isFinsetPartition_def {α ι : Type*} [DecidableEq α]
    (U : Finset α) (J : Finset ι) (K : ι → Finset α) :
    IsFinsetPartition U J K =
      ((∀ j ∈ J, (K j).Nonempty) ∧ (J : Set ι).PairwiseDisjoint K ∧ J.biUnion K = U) := by rfl

@[simp, grind =]
theorem isFinsetPartition_iff {α ι : Type*} [DecidableEq α]
    {U : Finset α} {J : Finset ι} {K : ι → Finset α} :
    IsFinsetPartition U J K ↔
      (∀ j ∈ J, (K j).Nonempty) ∧ (J : Set ι).PairwiseDisjoint K ∧ J.biUnion K = U := by rfl

theorem sum_indicatorVec_eq_onesVec_iff_pairwiseDisjoint_and_biUnion
    {n k : ℕ} (R : Finset (Fin n)) (S : Fin n → Finset (Fin k)) :
    ∑ i ∈ R, indicatorVec (S i) = onesVec k ↔
      (R : Set (Fin n)).PairwiseDisjoint S ∧ R.biUnion S = Finset.univ := by
  have hpoint : ∀ l : Fin k,
      (∑ i ∈ R, indicatorVec (S i) l) = (#(R.filter (fun i ↦ l ∈ S i)) : ℝ) :=
    fun l ↦ by simp [indicatorVec]
  have hsum_iff : ∑ i ∈ R, indicatorVec (S i) = onesVec k ↔
      ∀ l : Fin k, #(R.filter (fun i ↦ l ∈ S i)) = 1 := by
    rw [Finset.sum_fn, funext_iff]
    refine forall_congr' fun l ↦ ?_
    rw [hpoint l, onesVec_apply, ← Nat.cast_one (R := ℝ), Nat.cast_inj]
  rw [hsum_iff]
  constructor
  · intro hcard
    refine ⟨fun i₁ hi₁ i₂ hi₂ hne ↦ ?_, ?_⟩
    · rw [Function.onFun, Finset.disjoint_left]
      intro l hl₁ hl₂
      have hm₁ : i₁ ∈ R.filter (fun i ↦ l ∈ S i) := Finset.mem_filter.mpr ⟨hi₁, hl₁⟩
      have hm₂ : i₂ ∈ R.filter (fun i ↦ l ∈ S i) := Finset.mem_filter.mpr ⟨hi₂, hl₂⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard l)
      rw [ha, Finset.mem_singleton] at hm₁ hm₂
      exact hne (hm₁.trans hm₂.symm)
    · ext l
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard l)
      have hm : a ∈ R.filter (fun i ↦ l ∈ S i) := by rw [ha]; exact Finset.mem_singleton_self a
      exact ⟨a, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  · rintro ⟨hDisj, hUnion⟩ l
    have hmem : l ∈ R.biUnion S := hUnion.symm ▸ Finset.mem_univ l
    rcases Finset.mem_biUnion.mp hmem with ⟨i₀, hi₀R, hli₀⟩
    rw [Finset.card_eq_one]
    refine ⟨i₀, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hiR, hli⟩ ↦ by_contra fun hne ↦
      Finset.disjoint_left.mp (hDisj hiR hi₀R hne) hli hli₀, fun hEq ↦ hEq ▸ ⟨hi₀R, hli₀⟩⟩

theorem sum_indicatorVec_eq_onesVec_iff_isFinsetPartition
    {n k : ℕ} {R : Finset (Fin n)} {S : Fin n → Finset (Fin k)}
    (hNonempty : ∀ i ∈ R, (S i).Nonempty) :
    ∑ i ∈ R, indicatorVec (S i) = onesVec k ↔ IsFinsetPartition Finset.univ R S := by
  rw [sum_indicatorVec_eq_onesVec_iff_pairwiseDisjoint_and_biUnion, isFinsetPartition_iff]
  exact ⟨fun h ↦ ⟨hNonempty, h⟩, fun h ↦ h.2⟩

/-- Pigeonhole principle for pairwise-disjoint worker classes: any $I \subseteq [n]$ with
$|I| \ge n - s$ contains at least one of the $s + 1$ classes. -/
theorem exists_subset_of_pairwiseDisjoint_of_card_ge {n s : ℕ}
    {K : Fin (s + 1) → Finset (Fin n)}
    (hDisj : (Set.univ : Set (Fin (s + 1))).PairwiseDisjoint K)
    {I : Finset (Fin n)} (hI : n - s ≤ #I) :
    ∃ j : Fin (s + 1), K j ⊆ I := by
  by_contra! hnot
  have hpos : ∀ j : Fin (s + 1), 1 ≤ #(K j \ I) := fun j ↦ by
    obtain ⟨x, hxK, hxI⟩ := Finset.not_subset.mp (hnot j)
    exact Finset.one_le_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hxI⟩⟩
  have hDisjSdiff :
      ((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint
        (fun j ↦ K j \ I) := fun j₁ _ j₂ _ hne ↦
    (hDisj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
      Finset.sdiff_subset Finset.sdiff_subset
  have hsub : Finset.univ.biUnion (fun j ↦ K j \ I) ⊆ Iᶜ := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hxj).2
  have hsum : s + 1 ≤ #(Iᶜ) := by
    calc
      s + 1 = ∑ _j : Fin (s + 1), 1 := by simp
      _ ≤ ∑ j : Fin (s + 1), #(K j \ I) := Finset.sum_le_sum fun j _ ↦ hpos j
      _ = #(Finset.univ.biUnion (fun j ↦ K j \ I)) := (Finset.card_biUnion hDisjSdiff).symm
      _ ≤ #(Iᶜ) := Finset.card_le_card hsub
  have hcompl : #(Iᶜ) = n - #I := by rw [Finset.card_compl, Fintype.card_fin]
  omega

theorem exists_isDecodingVector_indicatorVec_of_pairwiseDisjoint_of_sum_eq_onesVec
    {n k s : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {K : Fin (s + 1) → Finset (Fin n)}
    (hDisj : (Set.univ : Set (Fin (s + 1))).PairwiseDisjoint K)
    (hSum : ∀ j : Fin (s + 1), ∑ i ∈ K j, B i = onesVec k)
    {I : Finset (Fin n)} (hI : n - s ≤ #I) :
    ∃ j : Fin (s + 1), K j ⊆ I ∧ IsDecodingVector B I (indicatorVec (K j)) := by
  obtain ⟨j, hjI⟩ := exists_subset_of_pairwiseDisjoint_of_card_ge hDisj hI
  refine ⟨j, hjI, ?_⟩
  rw [isDecodingVector_iff, suppVec_indicatorVec, indicatorVec_vecMul]
  exact ⟨hjI, hSum j⟩

/-- Proposition 2.3: For binary
$\mathbf{B} \in \{0, 1\}^{n \times k}$ and a partition $(K_j)_{j=0}^s$ of $[n]$ satisfying
$\sum_{i \in K_j} \mathbf{b}_i = \mathbf{1}_{1 \times k}$, every $I \subseteq [n]$ with
$|I| = n - s$ contains a class $K_j$ whose binary indicator $\mathbf{1}_{K_j}$ is a decoding
vector and recovers $\mathbf{g} = \sum_{i \in K_j} \sum_{l \in \mathrm{supp}(\mathbf{b}_i)}
\mathbf{g}_l$ without scalar multiplications. -/
theorem exists_class_subset_and_indicatorVec_vecMul_of_isFinsetPartition
    {n k s : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    {K : Fin (s + 1) → Finset (Fin n)}
    (hPart : IsFinsetPartition Finset.univ Finset.univ K)
    (hSum : ∀ j : Fin (s + 1), ∑ i ∈ K j, B i = onesVec k)
    {I : Finset (Fin n)} (hI : #I = n - s) :
    ∃ j : Fin (s + 1),
      K j ⊆ I ∧
      IsBinaryVec (indicatorVec (K j)) ∧
      IsDecodingVector B I (indicatorVec (K j)) ∧
      ∀ (W : Type*) [AddCommMonoid W] [Module ℝ W] (g : Fin k → W),
        ∑ i ∈ K j, (∑ l ∈ suppVec (B i), g l) = fullGrad g := by
  have hDisj : (Set.univ : Set (Fin (s + 1))).PairwiseDisjoint K := by simpa using hPart.2.1
  obtain ⟨j, hjI, hDec⟩ :=
    exists_isDecodingVector_indicatorVec_of_pairwiseDisjoint_of_sum_eq_onesVec
      hDisj hSum hI.ge
  refine ⟨j, hjI, isBinaryVec_indicatorVec (K j), hDec, fun W _ _ g ↦ ?_⟩
  have hEnc : ∀ i ∈ K j, (∑ l ∈ suppVec (B i), g l) = encodedGrad B g i :=
    fun i _ ↦ (encodedGrad_of_isBinaryMatrix hB g i).symm
  rw [Finset.sum_congr rfl hEnc, ← decodedGrad_indicatorVec_of_subset B g hjI,
    decodedGrad_eq_fullGrad g hDec]

theorem satisfiesBSpan_of_pairwiseDisjoint_of_sum_eq_onesVec
    {n k s : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {K : Fin (s + 1) → Finset (Fin n)}
    (hDisj : (Set.univ : Set (Fin (s + 1))).PairwiseDisjoint K)
    (hSum : ∀ j : Fin (s + 1), ∑ i ∈ K j, B i = onesVec k) :
    SatisfiesBSpan B s := by
  rw [satisfiesBSpan_iff_exists_isDecodingVector]
  intro I hI
  obtain ⟨j, _, hDec⟩ :=
    exists_isDecodingVector_indicatorVec_of_pairwiseDisjoint_of_sum_eq_onesVec hDisj hSum hI.ge
  exact ⟨indicatorVec (K j), hDec⟩

end BinaryGradientCoding

/-! ### Section 2.2: Fractional Repetition Code (FRC) Matrices via Kronecker Products -/

section FRCMatrices

/-- Single-class block matrix $\mathbf{B}_{\mathrm{block}} = I_\ell \otimes
\mathbf{1}_{1 \times (s+1)} \in \{0, 1\}^{\ell \times n}$. -/
def frcBlockMatrix (n s : ℕ) : Matrix (Fin (n / (s + 1))) (Fin n) ℝ :=
  fun q l ↦ if l.1 / (s + 1) = q.1 then 1 else 0

theorem frcBlockMatrix_def (n s : ℕ) :
    frcBlockMatrix n s = fun q l ↦ if l.1 / (s + 1) = q.1 then 1 else 0 := by rfl

@[simp, grind =]
theorem frcBlockMatrix_apply (n s : ℕ) (q : Fin (n / (s + 1))) (l : Fin n) :
    frcBlockMatrix n s q l = if l.1 / (s + 1) = q.1 then 1 else 0 := by rfl

theorem isBinaryMatrix_frcBlockMatrix (n s : ℕ) :
    IsBinaryMatrix (frcBlockMatrix n s) := fun q l ↦ by
  by_cases h : l.1 / (s + 1) = q.1 <;> simp [frcBlockMatrix, h]

/-- Eq. `\eqref{eq:Bblock}`: In the divisible case $(s + 1) \mid n$, `frcBlockMatrix n s` is the
Kronecker product $I_\ell \otimes \mathbf{1}_{1 \times (s+1)}$. -/
theorem frcBlockMatrix_eq_kronecker {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    frcBlockMatrix n s =
      Matrix.reindex
        (((Equiv.refl (Fin (n / (s + 1)))).prodCongr (Equiv.ofUnique (Fin 1) Unit)).trans
          (Equiv.prodPUnit (Fin (n / (s + 1)))))
        (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hdvd)))
        ((1 : Matrix (Fin (n / (s + 1))) (Fin (n / (s + 1))) ℝ) ⊗ₖ
          Matrix.of (fun (_ : Fin 1) (_ : Fin (s + 1)) ↦ (1 : ℝ))) := by
  ext q l
  simp only [frcBlockMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply, Equiv.prodPUnit_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
  change (if l.1 / (s + 1) = q.1 then (1 : ℝ) else 0) =
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (n / (s + 1))) (Fin (n / (s + 1))) ℝ)
      (Matrix.of (fun (_ : Fin 1) (_ : Fin (s + 1)) ↦ (1 : ℝ)))
      (q, (Equiv.ofUnique (Fin 1) Unit).symm ())
      (finProdFinEquiv.symm ((finCongr (Nat.div_mul_cancel hdvd)).symm l))
  rw [Matrix.kroneckerMap_apply, Matrix.of_apply, mul_one, Matrix.one_apply]
  have hdiv : ((finProdFinEquiv.symm ((finCongr (Nat.div_mul_cancel hdvd)).symm l)).1).1 =
      l.1 / (s + 1) := rfl
  simp only [Fin.ext_iff, hdiv, eq_comm]

/-- Fractional Repetition Code matrix
$\mathbf{B}_{\mathrm{FRC}} = \mathbf{1}_{(s+1) \times 1} \otimes \mathbf{B}_{\mathrm{block}}
\in \{0, 1\}^{n \times n}$. -/
def frcMatrix (n s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l ↦ if l.1 / (s + 1) = i.1 % (n / (s + 1)) then 1 else 0

theorem frcMatrix_def (n s : ℕ) :
    frcMatrix n s = fun i l ↦ if l.1 / (s + 1) = i.1 % (n / (s + 1)) then 1 else 0 := by rfl

@[simp, grind =]
theorem frcMatrix_apply (n s : ℕ) (i l : Fin n) :
    frcMatrix n s i l = if l.1 / (s + 1) = i.1 % (n / (s + 1)) then 1 else 0 := by rfl

theorem isBinaryMatrix_frcMatrix (n s : ℕ) : IsBinaryMatrix (frcMatrix n s) := fun i l ↦ by
  by_cases h : l.1 / (s + 1) = i.1 % (n / (s + 1)) <;> simp [frcMatrix, h]

/-- Eq. `\eqref{eq:Bfrac}`: In the divisible case $(s + 1) \mid n$, `frcMatrix n s` is the
Kronecker product $\mathbf{1}_{(s+1) \times 1} \otimes \mathbf{B}_{\mathrm{block}}$. -/
theorem frcMatrix_eq_kronecker {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    frcMatrix n s =
      Matrix.reindex
        (finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hdvd)))
        (((Equiv.ofUnique (Fin 1) Unit).prodCongr (Equiv.refl (Fin n))).trans
          (Equiv.punitProd (Fin n)))
        (Matrix.of (fun (_ : Fin (s + 1)) (_ : Fin 1) ↦ (1 : ℝ)) ⊗ₖ frcBlockMatrix n s) := by
  ext i l
  simp only [frcMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply, Equiv.punitProd_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
  change (if l.1 / (s + 1) = i.1 % (n / (s + 1)) then (1 : ℝ) else 0) =
    Matrix.kroneckerMap (· * ·) (Matrix.of (fun (_ : Fin (s + 1)) (_ : Fin 1) ↦ (1 : ℝ)))
      (frcBlockMatrix n s)
      (finProdFinEquiv.symm ((finCongr (Nat.mul_div_cancel' hdvd)).symm i))
      ((Equiv.ofUnique (Fin 1) Unit).symm (), l)
  rw [Matrix.kroneckerMap_apply, Matrix.of_apply, one_mul, frcBlockMatrix_apply]
  have hmod : ((finProdFinEquiv.symm ((finCongr (Nat.mul_div_cancel' hdvd)).symm i)).2).1 =
      i.1 % (n / (s + 1)) := rfl
  rw [hmod]

/-- The $j$-th consecutive row block $\{i \in [n] \mid \lfloor i / \ell \rfloor = j\}$ in
$\mathbf{B}_{\mathrm{FRC}}$. -/
def frcClassBlock (n s : ℕ) (j : Fin (s + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 / (n / (s + 1)) = j.1)

theorem frcClassBlock_def (n s : ℕ) (j : Fin (s + 1)) :
    frcClassBlock n s j =
      Finset.univ.filter (fun i : Fin n ↦ i.1 / (n / (s + 1)) = j.1) := by rfl

@[simp, grind =]
theorem mem_frcClassBlock_iff {n s : ℕ} {j : Fin (s + 1)} {i : Fin n} :
    i ∈ frcClassBlock n s j ↔ i.1 / (n / (s + 1)) = j.1 := by simp [frcClassBlock]

theorem pairwiseDisjoint_frcClassBlock (n s : ℕ) :
    (Set.univ : Set (Fin (s + 1))).PairwiseDisjoint (frcClassBlock n s) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_frcClassBlock_iff] at hi₁ hi₂
  exact hne (Fin.ext (hi₁.symm.trans hi₂))

theorem sum_frcClassBlock_frcMatrix_eq_onesVec {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (j : Fin (s + 1)) :
    ∑ i ∈ frcClassBlock n s j, frcMatrix n s i = onesVec n := by
  rw [Finset.sum_fn (frcClassBlock n s j) (fun i ↦ frcMatrix n s i)]
  ext l
  simp only [frcMatrix_apply, onesVec_apply]
  have hl_lt := l.isLt
  have hs_pos : 0 < s + 1 := Nat.succ_pos s
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hℓ_pos : 0 < n / (s + 1) := by
    by_contra h0
    have h0' : n / (s + 1) = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    rw [h0', zero_mul] at hℓ_mul; omega
  have hql : l.1 / (s + 1) < n / (s + 1) := by
    rw [Nat.div_lt_iff_lt_mul hs_pos, hℓ_mul]; exact hl_lt
  have hi₀_lt : j.1 * (n / (s + 1)) + l.1 / (s + 1) < n := by
    have hmul : (j.1 + 1) * (n / (s + 1)) ≤ (s + 1) * (n / (s + 1)) :=
      Nat.mul_le_mul_right _ j.2
    nlinarith
  let i₀ : Fin n := ⟨j.1 * (n / (s + 1)) + l.1 / (s + 1), hi₀_lt⟩
  have hi₀_div : i₀.1 / (n / (s + 1)) = j.1 := by
    dsimp [i₀]
    rw [mul_comm j.1, Nat.mul_add_div hℓ_pos, Nat.div_eq_zero_iff.mpr (Or.inr hql), add_zero]
  have hi₀_mod : i₀.1 % (n / (s + 1)) = l.1 / (s + 1) := by
    dsimp [i₀]; rw [mul_comm j.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hql]
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀_mod]
  · intro i hi hne
    rw [mem_frcClassBlock_iff] at hi
    rw [ite_eq_right_iff]
    intro hmod
    exfalso; apply hne; ext
    have hdivmod := (Nat.div_add_mod i.1 (n / (s + 1))).symm
    dsimp [i₀]; nlinarith
  · intro hi₀_notMem
    exact (hi₀_notMem (mem_frcClassBlock_iff.mpr hi₀_div)).elim

theorem satisfiesBSpan_frcMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    SatisfiesBSpan (frcMatrix n s) s :=
  satisfiesBSpan_of_pairwiseDisjoint_of_sum_eq_onesVec
    (pairwiseDisjoint_frcClassBlock n s) (sum_frcClassBlock_frcMatrix_eq_onesVec hdvd)

/-- Block-diagonal permutation-equivalent FRC matrix
$\mathbf{B}'_{\mathrm{FRC}} = I_\ell \otimes \mathbf{1}_{(s+1) \times (s+1)}
\in \{0, 1\}^{n \times n}$. -/
def frcPermMatrix (n s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l ↦ if i.1 / (s + 1) = l.1 / (s + 1) then 1 else 0

theorem frcPermMatrix_def (n s : ℕ) :
    frcPermMatrix n s = fun i l ↦ if i.1 / (s + 1) = l.1 / (s + 1) then 1 else 0 := by rfl

@[simp, grind =]
theorem frcPermMatrix_apply (n s : ℕ) (i l : Fin n) :
    frcPermMatrix n s i l = if i.1 / (s + 1) = l.1 / (s + 1) then 1 else 0 := by rfl

theorem isBinaryMatrix_frcPermMatrix (n s : ℕ) : IsBinaryMatrix (frcPermMatrix n s) := fun i l ↦ by
  by_cases h : i.1 / (s + 1) = l.1 / (s + 1) <;> simp [frcPermMatrix, h]

/-- Eq. `\eqref{eq:BFRCprime}`: In the divisible case $(s + 1) \mid n$, `frcPermMatrix n s` is the
Kronecker product $I_\ell \otimes \mathbf{1}_{(s+1) \times (s+1)}$. -/
theorem frcPermMatrix_eq_kronecker {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    frcPermMatrix n s =
      Matrix.reindex
        (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hdvd)))
        (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hdvd)))
        ((1 : Matrix (Fin (n / (s + 1))) (Fin (n / (s + 1))) ℝ) ⊗ₖ
          Matrix.of (fun (_ _ : Fin (s + 1)) ↦ (1 : ℝ))) := by
  ext i l
  simp only [frcPermMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply]
  change (if i.1 / (s + 1) = l.1 / (s + 1) then (1 : ℝ) else 0) =
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (n / (s + 1))) (Fin (n / (s + 1))) ℝ)
      (Matrix.of (fun (_ _ : Fin (s + 1)) ↦ (1 : ℝ)))
      (finProdFinEquiv.symm ((finCongr (Nat.div_mul_cancel hdvd)).symm i))
      (finProdFinEquiv.symm ((finCongr (Nat.div_mul_cancel hdvd)).symm l))
  rw [Matrix.kroneckerMap_apply, Matrix.of_apply, mul_one, Matrix.one_apply]
  have hi : ((finProdFinEquiv.symm ((finCongr (Nat.div_mul_cancel hdvd)).symm i)).1).1 =
      i.1 / (s + 1) := rfl
  have hl : ((finProdFinEquiv.symm ((finCongr (Nat.div_mul_cancel hdvd)).symm l)).1).1 =
      l.1 / (s + 1) := rfl
  simp only [Fin.ext_iff, hi, hl]

/-- Two matrices $\mathbf{A}, \mathbf{B} \in \mathbb{R}^{m \times n}$ are permutation-equivalent if
one is obtained from the other by row and column permutations (Section 3.2). -/
def IsPermEquivalent {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)), ∀ i j, A i j = B (σ i) (τ j)

theorem isPermEquivalent_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    IsPermEquivalent A B =
      (∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)), ∀ i j, A i j = B (σ i) (τ j)) := by
  rfl

@[simp, grind =]
theorem isPermEquivalent_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} :
    IsPermEquivalent A B ↔
      ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)), ∀ i j, A i j = B (σ i) (τ j) := by
  rfl

@[refl]
theorem IsPermEquivalent.refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPermEquivalent A A := ⟨Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩

@[symm]
theorem IsPermEquivalent.symm {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPermEquivalent A B) : IsPermEquivalent B A := by
  rcases h with ⟨σ, τ, hστ⟩
  exact ⟨σ.symm, τ.symm, fun i j ↦ by simpa using (hστ (σ.symm i) (τ.symm j)).symm⟩

@[trans]
theorem IsPermEquivalent.trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℝ}
    (hAB : IsPermEquivalent A B) (hBC : IsPermEquivalent B C) :
    IsPermEquivalent A C := by
  rcases hAB with ⟨σ₁, τ₁, h₁⟩
  rcases hBC with ⟨σ₂, τ₂, h₂⟩
  exact ⟨σ₁.trans σ₂, τ₁.trans τ₂, fun i j ↦ (h₁ i j).trans (h₂ (σ₁ i) (τ₁ j))⟩

/-- Permutation-equivalent matrices have the same rank over $\mathbb{R}$. -/
theorem IsPermEquivalent.rank_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPermEquivalent A B) : A.rank = B.rank := by
  rcases h with ⟨σ, τ, hστ⟩
  have hsub : A = B.submatrix σ τ := Matrix.ext hστ
  rw [hsub, Matrix.rank_submatrix]

/-- In the divisible case $(s + 1) \mid n$, $\mathbf{B}_{\mathrm{FRC}}$ and
$\mathbf{B}'_{\mathrm{FRC}}$ are permutation-equivalent. -/
theorem isPermEquivalent_frcMatrix_frcPermMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    IsPermEquivalent (frcMatrix n s) (frcPermMatrix n s) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Equiv.refl _, Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  · have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
    have hℓ_pos : 0 < n / (s + 1) := by
      by_contra h0
      have h0' : n / (s + 1) = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
      rw [h0', zero_mul] at hℓ_mul; omega
    have hf_lt : ∀ i : Fin n, (i.1 % (n / (s + 1))) * (s + 1) + i.1 / (n / (s + 1)) < n := by
      intro i
      have hmod : i.1 % (n / (s + 1)) + 1 ≤ n / (s + 1) := Nat.mod_lt i.1 hℓ_pos
      have hdiv : i.1 / (n / (s + 1)) < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul hℓ_pos, mul_comm, hℓ_mul]; exact i.2
      have hmul := Nat.mul_le_mul_right (s + 1) hmod
      nlinarith
    have hg_lt : ∀ i : Fin n, (i.1 % (s + 1)) * (n / (s + 1)) + i.1 / (s + 1) < n := by
      intro i
      have hmod : i.1 % (s + 1) + 1 ≤ s + 1 := Nat.mod_lt i.1 (Nat.succ_pos s)
      have hdiv : i.1 / (s + 1) < n / (s + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by omega), hℓ_mul]; exact i.2
      have hmul := Nat.mul_le_mul_right (n / (s + 1)) hmod
      nlinarith
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ ⟨(i.1 % (n / (s + 1))) * (s + 1) + i.1 / (n / (s + 1)), hf_lt i⟩
        invFun := fun i ↦ ⟨(i.1 % (s + 1)) * (n / (s + 1)) + i.1 / (s + 1), hg_lt i⟩
        left_inv := fun i ↦ by
          ext; dsimp
          have hdiv : i.1 / (n / (s + 1)) < s + 1 := by
            rw [Nat.div_lt_iff_lt_mul hℓ_pos, mul_comm, hℓ_mul]; exact i.2
          rw [mul_comm _ (s + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv,
            Nat.mul_add_div (Nat.succ_pos s), Nat.div_eq_zero_iff.mpr (Or.inr hdiv), add_zero,
            mul_comm, Nat.div_add_mod]
        right_inv := fun i ↦ by
          ext; dsimp
          have hdiv : i.1 / (s + 1) < n / (s + 1) := by
            rw [Nat.div_lt_iff_lt_mul (by omega), hℓ_mul]; exact i.2
          rw [mul_comm _ (n / (s + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv,
            Nat.mul_add_div hℓ_pos, Nat.div_eq_zero_iff.mpr (Or.inr hdiv), add_zero,
            mul_comm, Nat.div_add_mod] }
    refine ⟨σ, Equiv.refl _, fun i l ↦ ?_⟩
    simp only [frcMatrix_apply, frcPermMatrix_apply, Equiv.refl_apply]
    have hdiv : i.1 / (n / (s + 1)) < s + 1 := by
      rw [Nat.div_lt_iff_lt_mul hℓ_pos, mul_comm, hℓ_mul]; exact i.2
    have hσ : (σ i).1 / (s + 1) = i.1 % (n / (s + 1)) := by
      dsimp [σ]
      rw [mul_comm _ (s + 1), Nat.mul_add_div (Nat.succ_pos s),
        Nat.div_eq_zero_iff.mpr (Or.inr hdiv), add_zero]
    rw [hσ]; split_ifs <;> first | rfl | omega

end FRCMatrices

end Papers.arxiv_2610_20087
