module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# System Architecture, Softmax Attention Objective, and Projected Spherical SGA

Formalizes the sparse-signal softmax-attention data model, attention weights, pooled output,
population energy objective, empirical stochastic gradient, projected spherical drift field,
projected spherical stochastic gradient ascent recursion, and asymptotic equilibrium set from
Sections 3 and 5 of Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention
Models* (`arXiv:2606.22406v2`).

## Main declarations

* `Papers.arxiv_2606_22406.IsPartitionIndicator`, `informativeSet`, `noiseSet`: deterministic
  binary token partition into informative (`v i = 1`) and noise (`v i = 0`) index subsets.
* `Papers.arxiv_2606_22406.IsStdGaussianVec`, `IsTokenNoise`, `tokenVec`, `tokenMatrix`:
  isotropic Gaussian noise `z_i ~ N(0, I_d)` on `EuclideanSpace ℝ (Fin d)` and mixture tokens
  `x_i = v_i θ_d ξ_d + z_i`.
* `Papers.arxiv_2606_22406.attentionWeight`, `attentionNormSq`, `pooledOutput`: softmax
  attention weights `a_i(q, X)` at inverse temperature `β` and pooled representation `f_q(X)`.
* `Papers.arxiv_2606_22406.populationObjective`: population objective `J_d(q) = E[‖f_q(X)‖²]`.
* `Papers.arxiv_2606_22406.empiricalGradient`, `tangentProj`, `driftField`: empirical gradient
  `g(q, X) = ∇_q ‖f_q(X)‖²` and projected spherical drift `H_d(q) = (I_d - q qᵀ) ∇_q J_d(q)`.
* `Papers.arxiv_2606_22406.sphereProj`, `sgaStep`, `sgaIterate`: projected spherical SGA
  iteration `q_{k+1} = Proj_{S^{d-1}}(q_k + η_k g_k)`.
* `Papers.arxiv_2606_22406.asymptoticEquilibriumSet`: equilibrium set
  `Λ = {q ∈ S^{d-1} : H_d(q) = 0}`.
* Deterministic API and bounds: `sum_attentionWeight_eq_one`, `norm_pooledOutput_le`,
  `norm_empiricalGradient_le`, `hasGradientAt_norm_sq_pooledOutput`,
  `attentionWeight_map_isometry`, `pooledOutput_map_isometry`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 3 (`x_i = v_i θ_d ξ_d + z_i`, `a_i(q, X)`, `f_q(X)`, `J_d(q)`, `g_k`, `q_{k+1}`).
  - Section 5 (Definition 1, `AttentionLearningv6.tex:366-371`): `asymptoticEquilibriumSet`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace

namespace Papers.arxiv_2606_22406

/-! ### 1. Token Partition and Mixture Model -/

section TokenModel

variable {d L : ℕ}

/-- A deterministic binary partition assignment `v : Fin L → ℝ` taking values in `{0, 1}`. -/
@[expose] def IsPartitionIndicator (v : Fin L → ℝ) : Prop :=
  ∀ i : Fin L, v i = 0 ∨ v i = 1

lemma isPartitionIndicator_iff {v : Fin L → ℝ} :
    IsPartitionIndicator v ↔ ∀ i : Fin L, v i = 0 ∨ v i = 1 := Iff.rfl

/-- The subset `ℐ = {i : v_i = 1}` of informative token indices. -/
@[expose] noncomputable def informativeSet (v : Fin L → ℝ) : Finset (Fin L) :=
  by classical exact Finset.univ.filter (fun i ↦ v i = 1)

/-- The subset `𝒩_o = {j : v_j = 0}` of background noise token indices. -/
@[expose] noncomputable def noiseSet (v : Fin L → ℝ) : Finset (Fin L) :=
  by classical exact Finset.univ.filter (fun j ↦ v j = 0)

@[simp]
lemma mem_informativeSet_iff {v : Fin L → ℝ} {i : Fin L} :
    i ∈ informativeSet v ↔ v i = 1 := by
  classical simp [informativeSet]

@[simp]
lemma mem_noiseSet_iff {v : Fin L → ℝ} {j : Fin L} :
    j ∈ noiseSet v ↔ v j = 0 := by
  classical simp [noiseSet]

lemma disjoint_informativeSet_noiseSet (v : Fin L → ℝ) :
    Disjoint (informativeSet v) (noiseSet v) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi1 hi0
  rw [mem_informativeSet_iff] at hi1
  rw [mem_noiseSet_iff] at hi0
  linarith

lemma informativeSet_union_noiseSet {v : Fin L → ℝ} (hv : IsPartitionIndicator v) :
    informativeSet v ∪ noiseSet v = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_union, mem_informativeSet_iff, mem_noiseSet_iff, Finset.mem_univ, iff_true]
  exact (hv i).symm

lemma sum_informative_noise {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (f : Fin L → ℝ) :
    (∑ i ∈ informativeSet v, f i) + (∑ j ∈ noiseSet v, f j) = ∑ i : Fin L, f i := by
  rw [← Finset.sum_union (disjoint_informativeSet_noiseSet v), informativeSet_union_noiseSet hv]

lemma card_informative_add_noise {v : Fin L → ℝ} (hv : IsPartitionIndicator v) :
    (informativeSet v).card + (noiseSet v).card = L := by
  rw [← Finset.card_union_of_disjoint (disjoint_informativeSet_noiseSet v),
    informativeSet_union_noiseSet hv, Finset.card_univ, Fintype.card_fin]

/-- Individual token vector `x_i = v_i θ_d ξ_d + z_i` in `ℝ^d`. -/
@[expose] def tokenVec (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) : EuclideanSpace ℝ (Fin d) :=
  (v i * θ) • ξ + z i

lemma tokenVec_def (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    tokenVec v θ ξ z i = (v i * θ) • ξ + z i := rfl

/-- Token data matrix `X = [x_1, …, x_L]^⊤` represented as a function `Fin L → ℝ^d`. -/
@[expose] def tokenMatrix (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) : Fin L → EuclideanSpace ℝ (Fin d) :=
  tokenVec v θ ξ z

@[simp]
lemma tokenMatrix_apply (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    tokenMatrix v θ ξ z i = (v i * θ) • ξ + z i := rfl

/-- Standard isotropic multivariate Gaussian law `z ~ 𝒩(0, I_d)` on `EuclideanSpace ℝ (Fin d)`:
independent standard normal coordinates `z_c ~ 𝒩(0, 1)`. -/
@[expose] def IsStdGaussianVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ c : Fin d, HasLaw (fun ω ↦ z ω c) (gaussianReal 0 1) P) ∧
    iIndepFun (fun c ω ↦ z ω c) P

lemma isStdGaussianVec_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin d)} :
    IsStdGaussianVec P z ↔
      (∀ c : Fin d, HasLaw (fun ω ↦ z ω c) (gaussianReal 0 1) P) ∧
        iIndepFun (fun c ω ↦ z ω c) P := Iff.rfl

/-- Independent and identically distributed standard Gaussian noise vectors
`z_1, …, z_L ~ 𝒩(0, I_d)`. -/
@[expose] def IsTokenNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Ω → Fin L → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin L, IsStdGaussianVec P (fun ω ↦ z ω i)) ∧
    iIndepFun (fun i ω ↦ z ω i) P

lemma isTokenNoise_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} :
    IsTokenNoise P z ↔
      (∀ i : Fin L, IsStdGaussianVec P (fun ω ↦ z ω i)) ∧
        iIndepFun (fun i ω ↦ z ω i) P := Iff.rfl

end TokenModel

/-! ### 2. Softmax Attention Weights, Pooled Output, and Population Objective -/

section SoftmaxAttention

variable {d L : ℕ}

/-- Softmax normalization denominator `∑_{j=1}^L exp(β ⟨x_j, q⟩)`. -/
@[expose] noncomputable def softmaxDenom (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin L, Real.exp (β * inner ℝ (X j) q)

lemma softmaxDenom_def (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    softmaxDenom β q X = ∑ j : Fin L, Real.exp (β * inner ℝ (X j) q) := rfl

/-- Softmax attention coefficient `a_i(q, X) = exp(β ⟨x_i, q⟩) / ∑_j exp(β ⟨x_j, q⟩)`. -/
@[expose] noncomputable def attentionWeight (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) : ℝ :=
  Real.exp (β * inner ℝ (X i) q) / softmaxDenom β q X

lemma attentionWeight_def (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    attentionWeight β q X i = Real.exp (β * inner ℝ (X i) q) / softmaxDenom β q X := rfl

/-- Squared Euclidean norm `‖a(q, X)‖² = ∑_{i=1}^L a_i(q, X)²` of the attention weight vector. -/
@[expose] noncomputable def attentionNormSq (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin L, (attentionWeight β q X i) ^ 2

lemma attentionNormSq_def (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    attentionNormSq β q X = ∑ i : Fin L, (attentionWeight β q X i) ^ 2 := rfl

/-- Total attention mass `∑_{i ∈ ℐ} a_i(q, X)` allocated to the informative token partition. -/
@[expose] noncomputable def informativeAttentionMass (β : ℝ) (v : Fin L → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ informativeSet v, attentionWeight β q X i

lemma informativeAttentionMass_def (β : ℝ) (v : Fin L → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    informativeAttentionMass β v q X = ∑ i ∈ informativeSet v, attentionWeight β q X i := rfl

/-- Total attention mass `∑_{j ∈ 𝒩_o} a_j(q, X)` allocated to the background noise partition. -/
@[expose] noncomputable def noiseAttentionMass (β : ℝ) (v : Fin L → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ noiseSet v, attentionWeight β q X j

lemma noiseAttentionMass_def (β : ℝ) (v : Fin L → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    noiseAttentionMass β v q X = ∑ j ∈ noiseSet v, attentionWeight β q X j := rfl

/-- Pooled attention output vector `f_q(X) = ∑_{i=1}^L a_i(q, X) x_i`. -/
@[expose] noncomputable def pooledOutput (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin L, attentionWeight β q X i • X i

lemma pooledOutput_def (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    pooledOutput β q X = ∑ i : Fin L, attentionWeight β q X i • X i := rfl

/-- Unsupervised population energy objective `J_d(q) = 𝔼[‖f_q(X)‖²]`. -/
@[expose] noncomputable def populationObjective {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ‖pooledOutput β q (X ω)‖ ^ 2 ∂P

lemma populationObjective_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    populationObjective P β X q = ∫ ω, ‖pooledOutput β q (X ω)‖ ^ 2 ∂P := rfl

lemma softmaxDenom_pos [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    0 < softmaxDenom β q X :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma attentionWeight_pos [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    0 < attentionWeight β q X i :=
  div_pos (Real.exp_pos _) (softmaxDenom_pos β q X)

lemma attentionWeight_nonneg (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    0 ≤ attentionWeight β q X i :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

@[simp]
lemma sum_attentionWeight_eq_one [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin L, attentionWeight β q X i = 1 := by
  simp only [attentionWeight, ← Finset.sum_div]
  exact div_self (softmaxDenom_pos β q X).ne'

lemma attentionWeight_le_one [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    attentionWeight β q X i ≤ 1 := by
  rw [← sum_attentionWeight_eq_one β q X]
  exact Finset.single_le_sum (fun j _ ↦ attentionWeight_nonneg β q X j) (Finset.mem_univ i)

lemma attentionWeight_lt_one (hL : 2 ≤ L) (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    attentionWeight β q X i < 1 := by
  have : NeZero L := ⟨by omega⟩
  let j : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hij : j ≠ i := by
    intro h
    have hval : (i.1 + 1) % L = i.1 := congrArg Fin.val h
    by_cases hlt : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have heq : i.1 + 1 = L := by omega
      rw [heq, Nat.mod_self] at hval
      omega
  have hpos := attentionWeight_pos β q X j
  have hle : attentionWeight β q X i + attentionWeight β q X j ≤
      ∑ k : Fin L, attentionWeight β q X k :=
    Finset.add_le_sum (fun k _ ↦ attentionWeight_nonneg β q X k)
      (Finset.mem_univ i) (Finset.mem_univ j) hij.symm
  linarith [sum_attentionWeight_eq_one β q X]

lemma attentionNormSq_nonneg (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    0 ≤ attentionNormSq β q X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma attentionNormSq_le_one [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    attentionNormSq β q X ≤ 1 := by
  calc ∑ i : Fin L, (attentionWeight β q X i) ^ 2
      ≤ ∑ i : Fin L, attentionWeight β q X i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0 := attentionWeight_nonneg β q X i
        have h1 := attentionWeight_le_one β q X i
        nlinarith
    _ = 1 := sum_attentionWeight_eq_one β q X

lemma informativeAttentionMass_add_noiseAttentionMass [NeZero L] {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    informativeAttentionMass β v q X + noiseAttentionMass β v q X = 1 := by
  rw [informativeAttentionMass, noiseAttentionMass, sum_informative_noise hv,
    sum_attentionWeight_eq_one]

/-- Maximum Euclidean norm `max_{1 ≤ j ≤ L} ‖x_j‖` across the `L` tokens. -/
@[expose] noncomputable def maxTokenNorm [NeZero L] (X : Fin L → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖X j‖)

lemma maxTokenNorm_def [NeZero L] (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    maxTokenNorm X = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖X j‖) := rfl

lemma norm_le_maxTokenNorm [NeZero L] (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    ‖X i‖ ≤ maxTokenNorm X :=
  Finset.le_sup' (fun j ↦ ‖X j‖) (Finset.mem_univ i)

lemma maxTokenNorm_nonneg [NeZero L] (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxTokenNorm X :=
  (norm_nonneg _).trans (norm_le_maxTokenNorm X 0)

/-- Because `f_q(X)` is a convex combination of `x_1, …, x_L`,
`‖f_q(X)‖ ≤ max_{1 ≤ j ≤ L} ‖x_j‖`. -/
lemma norm_pooledOutput_le [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ‖pooledOutput β q X‖ ≤ maxTokenNorm X := by
  calc ‖∑ i : Fin L, attentionWeight β q X i • X i‖
      ≤ ∑ i : Fin L, ‖attentionWeight β q X i • X i‖ := norm_sum_le _ _
    _ = ∑ i : Fin L, attentionWeight β q X i * ‖X i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (attentionWeight_nonneg β q X i)]
    _ ≤ ∑ i : Fin L, attentionWeight β q X i * maxTokenNorm X :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_maxTokenNorm X i) (attentionWeight_nonneg β q X i)
    _ = (∑ i : Fin L, attentionWeight β q X i) * maxTokenNorm X := (Finset.sum_mul _ _ _).symm
    _ = maxTokenNorm X := by rw [sum_attentionWeight_eq_one, one_mul]

end SoftmaxAttention

/-! ### 3. Empirical Gradient, Drift Field, and Projected Spherical SGA -/

section DynamicsDefs

variable {d L : ℕ}

/-- Exact empirical gradient
`g(q, X) = ∇_q ‖f_q(X)‖² = 2β ∑_i a_i(q, X) ⟨x_i, f_q(X)⟩ (x_i - f_q(X))`. -/
@[expose] noncomputable def empiricalGradient (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * β) • ∑ i : Fin L,
    (attentionWeight β q X i * inner ℝ (X i) (pooledOutput β q X)) •
      (X i - pooledOutput β q X)

lemma empiricalGradient_def (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    empiricalGradient β q X =
      (2 * β) • ∑ i : Fin L,
        (attentionWeight β q X i * inner ℝ (X i) (pooledOutput β q X)) •
          (X i - pooledOutput β q X) := rfl

/-- Uniform cubic norm bound `‖g(q, X)‖ ≤ 4 |β| (max_{1 ≤ j ≤ L} ‖x_j‖)³` (proof of Lemma 5). -/
lemma norm_empiricalGradient_le [NeZero L] (β : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ‖empiricalGradient β q X‖ ≤ 4 * |β| * (maxTokenNorm X) ^ 3 := by
  set M := maxTokenNorm X
  have hM : 0 ≤ M := maxTokenNorm_nonneg X
  have hf : ‖pooledOutput β q X‖ ≤ M := norm_pooledOutput_le β q X
  have hterm : ∀ i : Fin L,
      ‖(attentionWeight β q X i * inner ℝ (X i) (pooledOutput β q X)) •
        (X i - pooledOutput β q X)‖ ≤
      attentionWeight β q X i * (2 * M ^ 3) := fun i ↦ by
    have ha := attentionWeight_nonneg β q X i
    have hxi : ‖X i‖ ≤ M := norm_le_maxTokenNorm X i
    have hcs : |inner ℝ (X i) (pooledOutput β q X)| ≤ M * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hxi hf (norm_nonneg _) hM)
    have hdiff : ‖X i - pooledOutput β q X‖ ≤ 2 * M := by
      calc ‖X i - pooledOutput β q X‖ ≤ ‖X i‖ + ‖pooledOutput β q X‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add hxi hf
        _ = 2 * M := by ring
    rw [norm_smul, norm_mul, Real.norm_of_nonneg ha]
    calc attentionWeight β q X i * |inner ℝ (X i) (pooledOutput β q X)| *
          ‖X i - pooledOutput β q X‖
        ≤ attentionWeight β q X i * (M * M) * (2 * M) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcs ha) hdiff (norm_nonneg _) ?_
          exact mul_nonneg ha (mul_nonneg hM hM)
      _ = attentionWeight β q X i * (2 * M ^ 3) := by ring
  rw [empiricalGradient, norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |β| * ‖∑ i : Fin L, _‖
      ≤ 2 * |β| * ∑ i : Fin L, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ 2 * |β| * ∑ i : Fin L, attentionWeight β q X i * (2 * M ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = 2 * |β| * ((∑ i : Fin L, attentionWeight β q X i) * (2 * M ^ 3)) := by
        rw [Finset.sum_mul]
    _ = 4 * |β| * M ^ 3 := by rw [sum_attentionWeight_eq_one]; ring

/-- Orthogonal tangent projection `(I_d - q qᵀ) w = w - ⟨q, w⟩ q` onto `q^⊥`. -/
@[expose] noncomputable def tangentProj (q w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - inner ℝ q w • q

lemma tangentProj_def (q w : EuclideanSpace ℝ (Fin d)) :
    tangentProj q w = w - inner ℝ q w • q := rfl

@[simp]
lemma inner_self_tangentProj {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ q (tangentProj q w) = 0 := by
  rw [tangentProj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq]
  ring

lemma norm_sq_tangentProj {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖tangentProj q w‖ ^ 2 = ‖w‖ ^ 2 - (inner ℝ q w) ^ 2 := by
  rw [tangentProj, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hq, mul_one, sq_abs,
    inner_smul_right, real_inner_comm w q]
  ring

lemma norm_tangentProj_le {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖tangentProj q w‖ ≤ ‖w‖ := by
  have hsq : ‖tangentProj q w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_tangentProj hq w]
    nlinarith [sq_nonneg (inner ℝ q w)]
  nlinarith [norm_nonneg (tangentProj q w), norm_nonneg w]

lemma inner_tangentProj_self {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (tangentProj q w) = ‖tangentProj q w‖ ^ 2 := by
  rw [norm_sq_tangentProj hq w, tangentProj, inner_sub_right, inner_smul_right,
    real_inner_comm w q, real_inner_self_eq_norm_sq]
  ring

lemma tangentProj_eq_zero_iff {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ = 1) :
    tangentProj q ξ = 0 ↔ q = ξ ∨ q = -ξ := by
  constructor
  · intro h
    have hsq := norm_sq_tangentProj hq ξ
    rw [h, norm_zero, sq, zero_mul, hξ] at hsq
    have hρ : (inner ℝ q ξ) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hρ with h1 | hm1
    · left
      have hdiff : ‖q - ξ‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hq, hξ, h1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    · right
      have hsum : ‖q + ξ‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hq, hξ, hm1]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))
  · rintro (rfl | rfl)
    · simp [tangentProj, hq]
    · simp [tangentProj, inner_neg_left, hξ]

/-- Continuous projected drift vector field `H_d(q) = (I_d - q qᵀ) ∇_q J_d(q)`. -/
@[expose] noncomputable def driftField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  tangentProj q (gradient (populationObjective P β X) q)

lemma driftField_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    driftField P β X q = tangentProj q (gradient (populationObjective P β X) q) := rfl

/-- Radial projection onto the unit sphere `S^{d-1}`, preserving `q` if `u = 0`. -/
@[expose] noncomputable def sphereProj (q u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if u = 0 then q else (‖u‖)⁻¹ • u

lemma sphereProj_def (q u : EuclideanSpace ℝ (Fin d)) :
    sphereProj q u = if u = 0 then q else (‖u‖)⁻¹ • u := rfl

lemma sphereProj_eq_inv_smul (q : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) :
    sphereProj q u = (‖u‖)⁻¹ • u :=
  ite_eq_right hu

lemma sphereProj_mem_sphere {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    sphereProj q u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  by_cases hu : u = 0
  · simpa [sphereProj, hu] using hq
  · rw [sphereProj_eq_inv_smul q hu, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- Single projected spherical stochastic gradient ascent update
`Proj_{S^{d-1}}(q + η g(q, X))`. -/
@[expose] noncomputable def sgaStep (β η : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sphereProj q (q + η • empiricalGradient β q X)

lemma sgaStep_def (β η : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    sgaStep β η X q = sphereProj q (q + η • empiricalGradient β q X) := rfl

/-- Discrete projected spherical SGA trajectory `{q_k}_{k=0}^∞` driven by fresh token samples
`{X_{k+1}}_{k=0}^∞` from initial unit vector `q_0 ∈ S^{d-1}`. -/
@[expose] noncomputable def sgaIterate {Ω : Type*} (β : ℝ) (η : ℕ → ℝ)
    (Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => q₀
  | k + 1, ω => sgaStep β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω)

@[simp]
lemma sgaIterate_zero {Ω : Type*} (β : ℝ) (η : ℕ → ℝ)
    (Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sgaIterate β η Xseq q₀ 0 ω = q₀ := rfl

@[simp]
lemma sgaIterate_succ {Ω : Type*} (β : ℝ) (η : ℕ → ℝ)
    (Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    sgaIterate β η Xseq q₀ (k + 1) ω =
      sgaStep β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω) := rfl

lemma sgaIterate_mem_sphere {Ω : Type*} (β : ℝ) (η : ℕ → ℝ)
    (Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d))
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (k : ℕ) (ω : Ω) :
    sgaIterate β η Xseq q₀ k ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  induction k with
  | zero => exact hq₀
  | succ k ih => exact sphereProj_mem_sphere ih _

/-- Definition 1: the asymptotic equilibrium target set
`Λ = {q ∈ S^{d-1} : H_d(q) = 0}` of vanishing drift configurations on `S^{d-1}`. -/
@[expose] def asymptoticEquilibriumSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | driftField P β X q = 0}

lemma asymptoticEquilibriumSet_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d)) :
    asymptoticEquilibriumSet P β X =
      {q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | driftField P β X q = 0} := rfl

end DynamicsDefs

/-! ### 4. Orthogonal Equivariance and Smoothness of the Empirical Objective -/

section EquivarianceAndCalculus

variable {d L : ℕ}

lemma attentionWeight_map_isometry (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (β : ℝ) (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    attentionWeight β (U q) (fun j ↦ U (X j)) i = attentionWeight β q X i := by
  simp only [attentionWeight, softmaxDenom, LinearIsometryEquiv.inner_map_map]

lemma pooledOutput_map_isometry (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (β : ℝ) (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    pooledOutput β (U q) (fun j ↦ U (X j)) = U (pooledOutput β q X) := by
  simp only [pooledOutput, attentionWeight_map_isometry, map_sum, map_smul]

lemma norm_pooledOutput_map_isometry
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (β : ℝ) (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ‖pooledOutput β (U q) (fun j ↦ U (X j))‖ ^ 2 = ‖pooledOutput β q X‖ ^ 2 := by
  rw [pooledOutput_map_isometry, LinearIsometryEquiv.norm_map]

/-- Smoothness (`C^∞`) of each softmax attention weight `q ↦ a_i(q, X)` on `ℝ^d`. -/
lemma contDiff_attentionWeight [NeZero L] (β : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    (i : Fin L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ attentionWeight β q X i) := by
  have hlin : ∀ j : Fin L, ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) ↦
      β * inner ℝ (X j) q) := fun j ↦
    contDiff_const.mul ((innerSL ℝ (X j)).contDiff)
  have hexp : ∀ j : Fin L, ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (β * inner ℝ (X j) q)) := fun j ↦
    Real.contDiff_exp.comp (hlin j)
  exact (hexp i).div (ContDiff.sum fun j _ ↦ hexp j) fun q ↦ (softmaxDenom_pos β q X).ne'

/-- Smoothness (`C^∞`) of the pooled output `q ↦ f_q(X)` on `ℝ^d`. -/
lemma contDiff_pooledOutput [NeZero L] (β : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ pooledOutput β q X) :=
  ContDiff.sum fun i _ ↦ (contDiff_attentionWeight β X i).smul contDiff_const

/-- Smoothness (`C^∞`) of the squared output norm `q ↦ ‖f_q(X)‖²` on `ℝ^d`. -/
lemma contDiff_norm_sq_pooledOutput [NeZero L] (β : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ ‖pooledOutput β q X‖ ^ 2) := by
  have h : (fun q ↦ ‖pooledOutput β q X‖ ^ 2) =
      fun q ↦ inner ℝ (pooledOutput β q X) (pooledOutput β q X) := by
    ext q; exact (real_inner_self_eq_norm_sq _).symm
  rw [h]
  exact ContDiff.inner ℝ (contDiff_pooledOutput β X) (contDiff_pooledOutput β X)

/-- Fréchet derivative of `q ↦ a_i(q, X)` in direction `h`:
`D_q a_i(q, X)(h) = β a_i(q, X) ⟨x_i - f_q(X), h⟩`. -/
lemma hasFDerivAt_attentionWeight [NeZero L] (β : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    (i : Fin L) (q : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q' ↦ attentionWeight β q' X i)
      ((β * attentionWeight β q X i) • (innerSL ℝ (X i - pooledOutput β q X) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) q := by
  have hlin : ∀ j : Fin L, HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin d) ↦
      β * inner ℝ (X j) q') (β • (innerSL ℝ (X j) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) q :=
    fun j ↦ ((innerSL ℝ (X j)).hasFDerivAt).const_mul β
  have hexp : ∀ j : Fin L, HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (β * inner ℝ (X j) q'))
      (Real.exp (β * inner ℝ (X j) q) • (β • (innerSL ℝ (X j) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) q :=
    fun j ↦ (Real.hasDerivAt_exp _).comp_hasFDerivAt q (hlin j)
  have hden : HasFDerivAt (fun q' ↦ softmaxDenom β q' X)
      (∑ j : Fin L, Real.exp (β * inner ℝ (X j) q) •
        (β • (innerSL ℝ (X j) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) q := by
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hexp j
    convert hsum using 1
    ext q'
    simp [softmaxDenom]
  have hinv := (hasDerivAt_inv (softmaxDenom_pos β q X).ne').comp_hasFDerivAt q hden
  have hmul := (hexp i).mul hinv
  convert hmul using 1
  · ext q'
    simp [attentionWeight, div_eq_mul_inv]
  · ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sum_apply,
      add_apply, Function.comp_apply, attentionWeight, pooledOutput,
      inner_sub_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
    set D := softmaxDenom β q X
    have hD : D ≠ 0 := (softmaxDenom_pos β q X).ne'
    have hsum : (∑ j : Fin L, Real.exp (β * inner ℝ (X j) q) * (β * inner ℝ (X j) h)) =
        β * D * ∑ j : Fin L, (Real.exp (β * inner ℝ (X j) q) / D) * inner ℝ (X j) h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hD]
    rw [hsum]
    field_simp [hD]
    ring

/-- Exact gradient identity `∇_q ‖f_q(X)‖² = empiricalGradient β q X`. -/
lemma hasGradientAt_norm_sq_pooledOutput [NeZero L] (β : ℝ)
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun q' ↦ ‖pooledOutput β q' X‖ ^ 2) (empiricalGradient β q X) q := by
  have hf : HasFDerivAt (fun q' ↦ pooledOutput β q' X)
      (∑ i : Fin L, ((β * attentionWeight β q X i) •
        (innerSL ℝ (X i - pooledOutput β q X) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).smulRight (X i)) q := by
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      (hasFDerivAt_attentionWeight β X i q).smul_const (X i)
    convert hsum using 1
    ext q'
    simp [pooledOutput]
  have hsq : HasFDerivAt (fun q' ↦ inner ℝ (pooledOutput β q' X) (pooledOutput β q' X))
      ((2 : ℝ) • ((innerSL ℝ (pooledOutput β q X)).comp
        (∑ i : Fin L, ((β * attentionWeight β q X i) •
          (innerSL ℝ (X i - pooledOutput β q X) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).smulRight (X i)))) q := by
    convert HasFDerivAt.inner ℝ hf hf using 1
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, smul_eq_mul, real_inner_comm]
    ring
  have heq : (fun q' ↦ ‖pooledOutput β q' X‖ ^ 2) =
      fun q' ↦ inner ℝ (pooledOutput β q' X) (pooledOutput β q' X) := by
    ext q'; exact (real_inner_self_eq_norm_sq _).symm
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  convert hsq using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, empiricalGradient, inner_smul_left,
    starRingEnd_apply, star_trivial, sum_inner, inner_sum, inner_smul_right, smul_apply,
    ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (X i) (pooledOutput β q X)]
  ring

end EquivarianceAndCalculus

end Papers.arxiv_2606_22406
