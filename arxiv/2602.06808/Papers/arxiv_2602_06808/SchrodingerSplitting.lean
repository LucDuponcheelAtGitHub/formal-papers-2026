module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.SchrodingerProjectors
import Mathlib.Analysis.ODE.Gronwall

/-!
# Splitting Lemma and Coefficient Reductions for the Uncertain Schrödinger Equation

This module formalizes the forward and converse Lie–Trotter splitting lemma (`DLR.tex`, lines
239–310) and the precomputed coefficient matrices/tensors together with their separable-potential
factorizations (`DLR.tex`, lines 378–399 and 466–470) for `arXiv:2602.06808v2`. All statements are
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».schrodingerKStep_forward`,
  `Papers.«arxiv-2602.06808».schrodingerKStep_converse`: forward and converse $K$-step splitting
  characterizations.
* `Papers.«arxiv-2602.06808».schrodingerSStep_forward`,
  `Papers.«arxiv-2602.06808».schrodingerSStep_converse`: forward and converse $S$-step splitting
  characterizations.
* `Papers.«arxiv-2602.06808».schrodingerLStep_forward`,
  `Papers.«arxiv-2602.06808».schrodingerLStep_converse`: forward and converse $L$-step splitting
  characterizations.
* `Papers.«arxiv-2602.06808».schrodingerKCoeff` ($\mathcal{C}^{(1)}$),
  `Papers.«arxiv-2602.06808».schrodingerLaplacianCoeff` ($\mathcal{C}^{(21)}$),
  `Papers.«arxiv-2602.06808».schrodingerPotentialTensor` ($\mathcal{D}^{(22)}$),
  `Papers.«arxiv-2602.06808».schrodingerLCoeff` ($\mathcal{V}$): reduced coefficient
  matrices/tensors, reductions of `schrodingerRHS`, and separable-potential factorizations.

## Source correspondence

* `DLR.tex`, Section `\label{Sec: DLR_Schrodinger}`, lines
  239–310: `schrodingerKStep_forward`, `schrodingerKStep_converse`, `schrodingerSStep_forward`,
  `schrodingerSStep_converse`, `schrodingerLStep_forward`, `schrodingerLStep_converse`.
* `DLR.tex`, Section `\label{Sec: DLR_Schrodinger}`, lines
  378–399 and 466–470: `schrodingerKCoeff`, `schrodingerLaplacianCoeff`,
  `schrodingerPotentialTensor`, `schrodingerLCoeff`, `partialInnerXi_schrodingerRHS_eq`,
  `jointInner_schrodingerRHS_lowRankEval_eq`, `partialInnerX_schrodingerRHS_eq`,
  `schrodingerKCoeff_of_separable`, `schrodingerPotentialTensor_of_separable`,
  `schrodingerLCoeff_of_separable`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Papers.arxiv_2602_06808

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := fun t ht ↦ by
  have hdiff : ∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ f u - f a) 0 s := fun s hs ↦
    ((hf s hs).sub (hasDerivAt_const s (f a))).congr_deriv (sub_zero 0)
  have hcont : ContinuousOn (fun u ↦ f u - f a) (Set.Icc a b) :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hcont
    (fun s hs ↦ (hdiff s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) (sub_self (f a))
    (fun s _ ↦ by simp) t ht
  exact sub_eq_zero.mp hzero

private lemma laplacian_finset_sum {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, f i y) x :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [heq, hfa.laplacian_add hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma spatialInner_sum_mul_basis' {m r : ℕ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} (hX : IsSpatialOrthonormal X)
    (c : Fin r → ℂ) (i : Fin r) :
    spatialInner (fun x ↦ ∑ k : Fin r, c k * X k x) (X i) = c i := by
  rw [spatialInner_sum_left Finset.univ (fun k _ ↦ (hX.memLp k).const_mul (c k)) (hX.memLp i)]
  have hk : ∀ k : Fin r, spatialInner (fun x ↦ c k * X k x) (X i) =
      c k * (if k = i then 1 else 0) := fun k ↦ by
    change spatialInner (c k • X k) (X i) = _; rw [spatialInner_smul_left, hX.2 k i]
  simp_rw [hk]; simp

private lemma randomInner_sum_mul_basis' {n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hW : IsRandomOrthonormal π W) (c : Fin r → ℂ) (j : Fin r) :
    randomInner π (fun ξ ↦ ∑ k : Fin r, c k * W k ξ) (W j) = c j := by
  rw [randomInner_sum_left Finset.univ hπ
    (fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (c k)) (hW.memRandomL2 hπ j)]
  have hk : ∀ k : Fin r, randomInner π (fun ξ ↦ c k * W k ξ) (W j) =
      c k * (if k = j then 1 else 0) := fun k ↦ by
    change randomInner π (c k • W k) (W j) = _; rw [randomInner_smul_left, hW.2 k j]
  simp_rw [hk]; simp

/-! ### 1. Lie–Trotter projector-splitting substeps -/

section SplittingLemma
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Forward K-step splitting characterization**: along a differentiable factorized trajectory
`ψ₁(t) = ∑ᵢ ∑ⱼ X₁(t, i) S₁(t, i, j) W₁(t, j)` with orthonormal `(X₁, W₁)`, nonsingular `S₁`,
orthogonal gauge, and `∂_t ψ₁ = P_{V_{W₁}} F(t, ψ₁)` on `[t₀, t₁]`, `W₁` remains constant
(`W₁ t = W_n`) and `K_j(t, x) = ∑ᵢ X₁(t, i, x) S₁(t, i, j)` solves
`∂_t K_j(t, x) = ⟨F(t, ∑_l K_l(t) W_{n,l}), W_{n,j}⟩_ξ(x)`. -/
theorem schrodingerKStep_forward
    (F : ℝ → (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    {t₀ t₁ : ℝ} {W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {X₁ dX₁ : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S₁ dS₁ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    {W₁ dW₁ : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hW_init : W₁ t₀ = W_n)
    (hdX : ∀ t ∈ Set.Icc t₀ t₁, ∀ i x, HasDerivAt (fun s ↦ X₁ s i x) (dX₁ t i x) t)
    (hdS : ∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S₁ s i j) (dS₁ t i j) t)
    (hdW : ∀ t ∈ Set.Icc t₀ t₁, ∀ j ξ, HasDerivAt (fun s ↦ W₁ s j ξ) (dW₁ t j ξ) t)
    (hX_orth : ∀ t ∈ Set.Icc t₀ t₁, IsSpatialOrthonormal (X₁ t))
    (hW_orth : ∀ t ∈ Set.Icc t₀ t₁, IsRandomOrthonormal π (W₁ t))
    (hS_unit : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S₁ t))
    (hgauge : ∀ t ∈ Set.Icc t₀ t₁, IsOrthogonalGauge π (X₁ t) (W₁ t) (dX₁ t) (dW₁ t))
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
      HasDerivAt (fun s ↦ lowRankEval (X₁ s) (S₁ s) (W₁ s) x ξ)
        (projRandom π (W₁ t) (F t (lowRankEval (X₁ t) (S₁ t) (W₁ t))) x ξ) t) :
    (∀ t ∈ Set.Icc t₀ t₁, W₁ t = W_n) ∧
      let K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ :=
        fun t j x ↦ ∑ i : Fin r, X₁ t i x * S₁ t i j
      ∀ t ∈ Set.Icc t₀ t₁, ∀ j x,
        HasDerivAt (fun s ↦ K s j x)
          (partialInnerXi π (F t (fun y η ↦ ∑ l : Fin r, K t l y * W_n l η)) (W_n j) x) t := by
  let K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ :=
    fun t j x ↦ ∑ i : Fin r, X₁ t i x * S₁ t i j
  let dK : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ :=
    fun t j x ↦ ∑ i : Fin r, (dX₁ t i x * S₁ t i j + X₁ t i x * dS₁ t i j)
  have hdK : ∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x) (dK t j x) t :=
    fun t ht j x ↦ HasDerivAt.fun_sum fun i _ ↦ (hdX t ht i x).mul (hdS t ht i j)
  have htan : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
      ∑ j : Fin r, (dK t j x * W₁ t j ξ + K t j x * dW₁ t j ξ) =
        projRandom π (W₁ t) (F t (lowRankEval (X₁ t) (S₁ t) (W₁ t))) x ξ := by
    intro t ht x ξ
    have heq := (hasDerivAt_lowRankEval (fun i ↦ hdX t ht i x) (hdS t ht)
      (fun j ↦ hdW t ht j ξ)).unique (hODE t ht x ξ)
    rw [tangentEval_def] at heq
    refine Eq.trans ?_ heq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dK, K, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdK_eq : ∀ t ∈ Set.Icc t₀ t₁, ∀ k x,
      dK t k x = partialInnerXi π (F t (lowRankEval (X₁ t) (S₁ t) (W₁ t))) (W₁ t k) x := by
    intro t ht k x
    have hL : (fun ξ ↦ ∑ j : Fin r, (dK t j x * W₁ t j ξ + K t j x * dW₁ t j ξ)) =
        fun ξ ↦ ∑ j : Fin r, partialInnerXi π (F t (lowRankEval (X₁ t) (S₁ t) (W₁ t)))
          (W₁ t j) x * W₁ t j ξ := funext (htan t ht x)
    have hml : ∀ j : Fin r, MemRandomL2 π (fun ξ ↦ dK t j x * W₁ t j ξ + K t j x * dW₁ t j ξ) :=
      fun j ↦ (((hW_orth t ht).memRandomL2 hπ j).const_mul (dK t j x)).add
        (((hgauge t ht).2.1 j).const_mul (K t j x))
    have hri := congrArg (fun f ↦ randomInner π f (W₁ t k)) hL
    rw [randomInner_sum_left Finset.univ hπ (fun j _ ↦ hml j) ((hW_orth t ht).memRandomL2 hπ k)]
      at hri
    have hlterm : ∀ j : Fin r,
        randomInner π (fun ξ ↦ dK t j x * W₁ t j ξ + K t j x * dW₁ t j ξ) (W₁ t k) =
          dK t j x * (if j = k then 1 else 0) := fun j ↦ by
      change randomInner π (dK t j x • W₁ t j + K t j x • dW₁ t j) (W₁ t k) = _
      have hm1 : MemRandomL2 π (dK t j x • W₁ t j) :=
        ((hW_orth t ht).memRandomL2 hπ j).const_mul (dK t j x)
      have hm2 : MemRandomL2 π (K t j x • dW₁ t j) := ((hgauge t ht).2.1 j).const_mul (K t j x)
      rw [randomInner_add_left hπ hm1 hm2 ((hW_orth t ht).memRandomL2 hπ k),
        randomInner_smul_left, randomInner_smul_left, (hW_orth t ht).2 j k,
        (hgauge t ht).2.2.2 j k, mul_zero, add_zero]
    simp_rw [hlterm] at hri
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hri
    rw [hri]
    exact randomInner_sum_mul_basis' hπ (hW_orth t ht)
      (fun j ↦ partialInnerXi π (F t (lowRankEval (X₁ t) (S₁ t) (W₁ t))) (W₁ t j) x) k
  have hdW_zero : ∀ t ∈ Set.Icc t₀ t₁, ∀ j ξ, dW₁ t j ξ = 0 := by
    intro t ht j ξ
    have hrem : ∀ x, ∑ l : Fin r, K t l x * dW₁ t l ξ = 0 := fun x ↦ by
      have hsub := htan t ht x ξ
      simp_rw [Finset.sum_add_distrib, projRandom_def, ← hdK_eq t ht] at hsub
      exact add_eq_left.mp hsub
    have hvan : (fun x ↦ ∑ i : Fin r, (∑ l : Fin r, S₁ t i l * dW₁ t l ξ) * X₁ t i x) = 0 := by
      ext x
      have hre : ∑ i : Fin r, (∑ l : Fin r, S₁ t i l * dW₁ t l ξ) * X₁ t i x =
          ∑ l : Fin r, K t l x * dW₁ t l ξ := by
        simp only [K, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hre, hrem x]; rfl
    have hSdW : ∀ i : Fin r, ∑ l : Fin r, S₁ t i l * dW₁ t l ξ = 0 := fun i ↦ by
      have hi := congrArg (fun f ↦ spatialInner f (X₁ t i)) hvan
      rw [spatialInner_sum_mul_basis' (hX_orth t ht), spatialInner_zero_left] at hi
      exact hi
    have hSdet : IsUnit (S₁ t).det := (Matrix.isUnit_iff_isUnit_det (S₁ t)).mp (hS_unit t ht)
    have hinv : ∑ i : Fin r, (S₁ t)⁻¹ j i * ∑ l : Fin r, S₁ t i l * dW₁ t l ξ = 0 := by
      simp_rw [hSdW, mul_zero, Finset.sum_const_zero]
    simp_rw [Finset.mul_sum] at hinv
    rw [Finset.sum_comm] at hinv
    have hcoll : ∀ l : Fin r,
        (∑ i : Fin r, (S₁ t)⁻¹ j i * (S₁ t i l * dW₁ t l ξ)) =
          ((S₁ t)⁻¹ * S₁ t) j l * dW₁ t l ξ := fun l ↦ by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    simp_rw [hcoll, Matrix.nonsing_inv_mul (S₁ t) hSdet, Matrix.one_apply] at hinv
    simpa using hinv
  have hW_const : ∀ t ∈ Set.Icc t₀ t₁, W₁ t = W_n := fun t ht ↦ by
    ext j ξ
    have h0 := eq_const_of_hasDerivAt_zero
      (fun s hs ↦ hdW_zero s hs j ξ ▸ hdW s hs j ξ) t ht
    exact h0.trans (congrFun (congrFun hW_init j) ξ)
  refine ⟨hW_const, fun t ht j x ↦ ?_⟩
  have hpsi : lowRankEval (X₁ t) (S₁ t) (W₁ t) =
      fun y η ↦ ∑ l : Fin r, K t l y * W_n l η := by
    ext y η
    rw [lowRankEval_def, hW_const t ht, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [K, Finset.sum_mul]
  have hrhs : dK t j x =
      partialInnerXi π (F t (fun y η ↦ ∑ l : Fin r, K t l y * W_n l η)) (W_n j) x := by
    rw [hdK_eq t ht j x, hpsi, hW_const t ht]
  exact hrhs ▸ hdK t ht j x

/-- **Converse K-step splitting characterization**: any solution `K(t)` of the reduced K-step
equation with fixed `W_n` reconstructs `ψ₁(t, x, ξ) = ∑ⱼ K_j(t, x) W_{n,j}(ξ)` solving
`∂_t ψ₁ = P_{V_{W_n}} F(t, ψ₁)` with `⟨ψ₁(t), W_{n,j}⟩_ξ = K_j(t)`. -/
theorem schrodingerKStep_converse
    (F : ℝ → (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    {t₀ t₁ : ℝ} {X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S_n : Matrix (Fin r) (Fin r) ℂ} {W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W_n)
    (hK0 : ∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j)
    (hK : ∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
      (partialInnerXi π (F t (fun y η ↦ ∑ l : Fin r, K t l y * W_n l η)) (W_n j) x) t) :
    let ψ₁ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun t x ξ ↦ ∑ j : Fin r, K t j x * W_n j ξ
    ψ₁ t₀ = lowRankEval X_n S_n W_n ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
        HasDerivAt (fun s ↦ ψ₁ s x ξ) (projRandom π W_n (F t (ψ₁ t)) x ξ) t) ∧
      (∀ t j x, partialInnerXi π (ψ₁ t) (W_n j) x = K t j x) := by
  dsimp only
  refine ⟨?_, fun t ht x ξ ↦ ?_, fun t j x ↦ ?_⟩
  · ext x ξ; simp only [lowRankEval_def, hK0]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_mul]
  · simpa only [projRandom_def] using
      HasDerivAt.fun_sum fun j _ ↦ (hK t ht j x).mul_const (W_n j ξ)
  · rw [partialInnerXi_def]
    exact randomInner_sum_mul_basis' hπ hW (fun l ↦ K t l x) j

/-- **Forward S-step splitting characterization**: along a differentiable factorized trajectory
`ψ₂(t) = ∑ᵢ ∑ⱼ X₂(t, i) S₂(t, i, j) W₂(t, j)` with orthonormal `(X₂, W₂)`, nonsingular `S₂`,
orthogonal gauge, and `∂_t ψ₂ = -P_{V_{W₂}} P_{V_{X₂}} F(t, ψ₂)` on `[t₀, t₁]`, both `X₂` and
`W₂` remain constant and `S₂` solves
`∂_t S₂(t, i, j) = -⟨F(t, lowRankEval X_{n+1} (S₂ t) W_n), X_{n+1,i} W_{n,j}⟩_{x,ξ}`. -/
theorem schrodingerSStep_forward
    (F : ℝ → (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    {t₀ t₁ : ℝ} {X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {X₂ dX₂ : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S₂ dS₂ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    {W₂ dW₂ : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX_init : X₂ t₀ = X_n1) (hW_init : W₂ t₀ = W_n)
    (hdX : ∀ t ∈ Set.Icc t₀ t₁, ∀ i x, HasDerivAt (fun s ↦ X₂ s i x) (dX₂ t i x) t)
    (hdS : ∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S₂ s i j) (dS₂ t i j) t)
    (hdW : ∀ t ∈ Set.Icc t₀ t₁, ∀ j ξ, HasDerivAt (fun s ↦ W₂ s j ξ) (dW₂ t j ξ) t)
    (hX_orth : ∀ t ∈ Set.Icc t₀ t₁, IsSpatialOrthonormal (X₂ t))
    (hW_orth : ∀ t ∈ Set.Icc t₀ t₁, IsRandomOrthonormal π (W₂ t))
    (hS_unit : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S₂ t))
    (hgauge : ∀ t ∈ Set.Icc t₀ t₁, IsOrthogonalGauge π (X₂ t) (W₂ t) (dX₂ t) (dW₂ t))
    (hF : ∀ t ∈ Set.Icc t₀ t₁, MemJointL2 π (F t (lowRankEval (X₂ t) (S₂ t) (W₂ t))))
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
      HasDerivAt (fun s ↦ lowRankEval (X₂ s) (S₂ s) (W₂ s) x ξ)
        (-projRandom π (W₂ t) (projSpatial (X₂ t) (F t (lowRankEval (X₂ t) (S₂ t) (W₂ t)))) x ξ)
        t) :
    (∀ t ∈ Set.Icc t₀ t₁, X₂ t = X_n1 ∧ W₂ t = W_n) ∧
      ∀ t ∈ Set.Icc t₀ t₁, ∀ i j,
        HasDerivAt (fun s ↦ S₂ s i j)
          (-jointInner π (F t (lowRankEval X_n1 (S₂ t) W_n))
            (fun y η ↦ X_n1 i y * W_n j η)) t := by
  have htriple : ∀ t ∈ Set.Icc t₀ t₁, dX₂ t = 0 ∧
      dS₂ t = (Matrix.of fun i j ↦
        -jointInner π (F t (lowRankEval (X₂ t) (S₂ t) (W₂ t)))
          (fun y η ↦ X₂ t i y * W₂ t j η)) ∧ dW₂ t = 0 := by
    intro t ht
    let M : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦
      -jointInner π (F t (lowRankEval (X₂ t) (S₂ t) (W₂ t))) (fun y η ↦ X₂ t i y * W₂ t j η)
    have heq : tangentEval (X₂ t) (S₂ t) (W₂ t) (dX₂ t) (dS₂ t) (dW₂ t) =
        tangentEval (X₂ t) (S₂ t) (W₂ t) 0 M 0 := by
      ext x ξ
      have h1 := (hasDerivAt_lowRankEval (fun i ↦ hdX t ht i x) (hdS t ht)
        (fun j ↦ hdW t ht j ξ)).unique (hODE t ht x ξ)
      rw [projRandom_projSpatial_eq_sum hπ (hX_orth t ht) (hW_orth t ht) (hF t ht) x ξ] at h1
      rw [h1, tangentEval_def]
      simp only [Pi.zero_apply, zero_mul, zero_add, add_zero, mul_zero, M, Matrix.of_apply,
        mul_neg, neg_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact (tangentEval_inj_of_isOrthogonalGauge hπ (hX_orth t ht) (hW_orth t ht) (hS_unit t ht)
      (hgauge t ht) (isOrthogonalGauge_zero π (X₂ t) (W₂ t))).mp heq
  have hX_const : ∀ t ∈ Set.Icc t₀ t₁, X₂ t = X_n1 := fun t ht ↦ by
    ext i x
    have h0 := eq_const_of_hasDerivAt_zero
      (fun s hs ↦ (htriple s hs).1 ▸ hdX s hs i x) t ht
    exact h0.trans (congrFun (congrFun hX_init i) x)
  have hW_const : ∀ t ∈ Set.Icc t₀ t₁, W₂ t = W_n := fun t ht ↦ by
    ext j ξ
    have h0 := eq_const_of_hasDerivAt_zero
      (fun s hs ↦ (htriple s hs).2.2 ▸ hdW s hs j ξ) t ht
    exact h0.trans (congrFun (congrFun hW_init j) ξ)
  refine ⟨fun t ht ↦ ⟨hX_const t ht, hW_const t ht⟩, fun t ht i j ↦ ?_⟩
  have hrhs : dS₂ t i j =
      -jointInner π (F t (lowRankEval X_n1 (S₂ t) W_n)) (fun y η ↦ X_n1 i y * W_n j η) := by
    have hM := congrArg (fun (A : Matrix (Fin r) (Fin r) ℂ) ↦ A i j) (htriple t ht).2.1
    dsimp only [Matrix.of_apply] at hM
    rwa [hX_const t ht, hW_const t ht] at hM
  exact hrhs ▸ hdS t ht i j

/-- **Converse S-step splitting characterization**: any solution `S₂(t)` of the reduced core ODE
with fixed orthonormal `X_{n+1}, W_n` reconstructs `ψ₂(t) = lowRankEval X_{n+1} (S₂ t) W_n`
solving `∂_t ψ₂ = -P_{V_{W_n}} P_{V_{X_{n+1}}} F(t, ψ₂)` with
`⟨ψ₂(t), X_{n+1,i} W_{n,j}⟩_{x,ξ} = S₂(t, i, j)`. -/
theorem schrodingerSStep_converse
    (F : ℝ → (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    {t₀ t₁ : ℝ} {X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S_hat : Matrix (Fin r) (Fin r) ℂ} {W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {S₂ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X_n1) (hW : IsRandomOrthonormal π W_n)
    (hS0 : S₂ t₀ = S_hat)
    (hF : ∀ t ∈ Set.Icc t₀ t₁, MemJointL2 π (F t (lowRankEval X_n1 (S₂ t) W_n)))
    (hS : ∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S₂ s i j)
      (-jointInner π (F t (lowRankEval X_n1 (S₂ t) W_n)) (fun y η ↦ X_n1 i y * W_n j η)) t) :
    let ψ₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun t ↦ lowRankEval X_n1 (S₂ t) W_n
    ψ₂ t₀ = lowRankEval X_n1 S_hat W_n ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ, HasDerivAt (fun s ↦ ψ₂ s x ξ)
        (-projRandom π W_n (projSpatial X_n1 (F t (ψ₂ t))) x ξ) t) ∧
      (∀ t i j, jointInner π (ψ₂ t) (fun y η ↦ X_n1 i y * W_n j η) = S₂ t i j) := by
  dsimp only
  refine ⟨by rw [hS0], fun t ht x ξ ↦ ?_, fun t i j ↦ ?_⟩
  · have hder := hasDerivAt_lowRankEval (X_c := fun _ ↦ X_n1) (W_c := fun _ ↦ W_n)
      (dX := 0)
      (dS := Matrix.of fun i j ↦
        -jointInner π (F t (lowRankEval X_n1 (S₂ t) W_n)) (fun y η ↦ X_n1 i y * W_n j η))
      (dW := 0) (x := x) (ξ := ξ)
      (fun i ↦ hasDerivAt_const t (X_n1 i x)) (hS t ht) (fun j ↦ hasDerivAt_const t (W_n j ξ))
    refine hder.congr_deriv ?_
    rw [tangentEval_def, projRandom_projSpatial_eq_sum hπ hX hW (hF t ht) x ξ]
    simp only [Matrix.of_apply, Pi.zero_apply, zero_mul, zero_add, mul_zero, add_zero,
      mul_neg, neg_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [jointInner_mul_right_eq_randomInner hπ (memJointL2_lowRankEval hπ hX (S₂ t) hW)
      (hX.memLp i) (hW.memRandomL2 hπ j)]
    have hpx : partialInnerX (lowRankEval X_n1 (S₂ t) W_n) (X_n1 i) =
        fun ξ ↦ ∑ k : Fin r, S₂ t i k * W_n k ξ :=
      funext (partialInnerX_lowRankEval hX (S₂ t) W_n i)
    rw [hpx, randomInner_sum_mul_basis' hπ hW (S₂ t i) j]

/-- **Forward L-step splitting characterization**: along a differentiable factorized trajectory
`ψ₃(t) = ∑ᵢ ∑ⱼ X₃(t, i) S₃(t, i, j) W₃(t, j)` with orthonormal `(X₃, W₃)`, nonsingular `S₃`,
orthogonal gauge, and `∂_t ψ₃ = P_{V_{X₃}} F(t, ψ₃)` on `[t₀, t₁]`, `X₃` remains constant
(`X₃ t = X_{n+1}`) and `L_i(t, ξ) = ∑ⱼ S₃(t, i, j) W₃(t, j, ξ)` solves
`∂_t L_i(t, ξ) = ⟨F(t, ∑_l X_{n+1,l} L_l(t)), X_{n+1,i}⟩_x(ξ)`. -/
theorem schrodingerLStep_forward
    (F : ℝ → (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    {t₀ t₁ : ℝ} {X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {X₃ dX₃ : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S₃ dS₃ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    {W₃ dW₃ : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX_init : X₃ t₀ = X_n1)
    (hdX : ∀ t ∈ Set.Icc t₀ t₁, ∀ i x, HasDerivAt (fun s ↦ X₃ s i x) (dX₃ t i x) t)
    (hdS : ∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S₃ s i j) (dS₃ t i j) t)
    (hdW : ∀ t ∈ Set.Icc t₀ t₁, ∀ j ξ, HasDerivAt (fun s ↦ W₃ s j ξ) (dW₃ t j ξ) t)
    (hX_orth : ∀ t ∈ Set.Icc t₀ t₁, IsSpatialOrthonormal (X₃ t))
    (hW_orth : ∀ t ∈ Set.Icc t₀ t₁, IsRandomOrthonormal π (W₃ t))
    (hS_unit : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S₃ t))
    (hgauge : ∀ t ∈ Set.Icc t₀ t₁, IsOrthogonalGauge π (X₃ t) (W₃ t) (dX₃ t) (dW₃ t))
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
      HasDerivAt (fun s ↦ lowRankEval (X₃ s) (S₃ s) (W₃ s) x ξ)
        (projSpatial (X₃ t) (F t (lowRankEval (X₃ t) (S₃ t) (W₃ t))) x ξ) t) :
    (∀ t ∈ Set.Icc t₀ t₁, X₃ t = X_n1) ∧
      let L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ :=
        fun t i ξ ↦ ∑ j : Fin r, S₃ t i j * W₃ t j ξ
      ∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ,
        HasDerivAt (fun s ↦ L s i ξ)
          (partialInnerX (F t (fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η)) (X_n1 i) ξ) t := by
  let L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun t i ξ ↦ ∑ j : Fin r, S₃ t i j * W₃ t j ξ
  let dL : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun t i ξ ↦ ∑ j : Fin r, (dS₃ t i j * W₃ t j ξ + S₃ t i j * dW₃ t j ξ)
  have hdL : ∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ) (dL t i ξ) t :=
    fun t ht i ξ ↦ HasDerivAt.fun_sum fun j _ ↦ (hdS t ht i j).mul (hdW t ht j ξ)
  have htan : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
      ∑ i : Fin r, (dX₃ t i x * L t i ξ + X₃ t i x * dL t i ξ) =
        projSpatial (X₃ t) (F t (lowRankEval (X₃ t) (S₃ t) (W₃ t))) x ξ := by
    intro t ht x ξ
    have heq := (hasDerivAt_lowRankEval (fun i ↦ hdX t ht i x) (hdS t ht)
      (fun j ↦ hdW t ht j ξ)).unique (hODE t ht x ξ)
    rw [tangentEval_def] at heq
    refine Eq.trans ?_ heq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dL, L, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdL_eq : ∀ t ∈ Set.Icc t₀ t₁, ∀ k ξ,
      dL t k ξ = partialInnerX (F t (lowRankEval (X₃ t) (S₃ t) (W₃ t))) (X₃ t k) ξ := by
    intro t ht k ξ
    have hL_eq : (fun x ↦ ∑ i : Fin r, (dX₃ t i x * L t i ξ + X₃ t i x * dL t i ξ)) =
        fun x ↦ ∑ i : Fin r, partialInnerX (F t (lowRankEval (X₃ t) (S₃ t) (W₃ t)))
          (X₃ t i) ξ * X₃ t i x := funext (fun x ↦ htan t ht x ξ)
    have hml : ∀ i : Fin r, MemLp (fun x ↦ dX₃ t i x * L t i ξ + X₃ t i x * dL t i ξ) 2 volume :=
      fun i ↦ (((hgauge t ht).1 i).mul_const (L t i ξ)).add
        (((hX_orth t ht).memLp i).mul_const (dL t i ξ))
    have hsi := congrArg (fun f ↦ spatialInner f (X₃ t k)) hL_eq
    rw [spatialInner_sum_left Finset.univ (fun i _ ↦ hml i) ((hX_orth t ht).memLp k)] at hsi
    have hlterm : ∀ i : Fin r,
        spatialInner (fun x ↦ dX₃ t i x * L t i ξ + X₃ t i x * dL t i ξ) (X₃ t k) =
          dL t i ξ * (if i = k then 1 else 0) := fun i ↦ by
      have h1 : (fun x ↦ dX₃ t i x * L t i ξ) = (L t i ξ) • dX₃ t i := by
        ext x; simp [smul_eq_mul, mul_comm]
      have h2 : (fun x ↦ X₃ t i x * dL t i ξ) = (dL t i ξ) • X₃ t i := by
        ext x; simp [smul_eq_mul, mul_comm]
      change spatialInner ((fun x ↦ dX₃ t i x * L t i ξ) + (fun x ↦ X₃ t i x * dL t i ξ))
        (X₃ t k) = _
      rw [spatialInner_add_left (((hgauge t ht).1 i).mul_const (L t i ξ))
        (((hX_orth t ht).memLp i).mul_const (dL t i ξ)) ((hX_orth t ht).memLp k),
        h1, h2, spatialInner_smul_left, spatialInner_smul_left, (hgauge t ht).2.2.1 i k,
        (hX_orth t ht).2 i k, mul_zero, zero_add]
    simp_rw [hlterm] at hsi
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsi
    rw [hsi]
    exact spatialInner_sum_mul_basis' (hX_orth t ht)
      (fun i ↦ partialInnerX (F t (lowRankEval (X₃ t) (S₃ t) (W₃ t))) (X₃ t i) ξ) k
  have hdX_zero : ∀ t ∈ Set.Icc t₀ t₁, ∀ i x, dX₃ t i x = 0 := by
    intro t ht i x
    have hrem : ∀ ξ, ∑ l : Fin r, dX₃ t l x * L t l ξ = 0 := fun ξ ↦ by
      have hsub := htan t ht x ξ
      simp_rw [Finset.sum_add_distrib, projSpatial_def, ← hdL_eq t ht] at hsub
      have heq : ∑ l : Fin r, dL t l ξ * X₃ t l x = ∑ l : Fin r, X₃ t l x * dL t l ξ :=
        Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [heq] at hsub; exact add_eq_right.mp hsub
    have hvan : (fun ξ ↦ ∑ j : Fin r, (∑ l : Fin r, dX₃ t l x * S₃ t l j) * W₃ t j ξ) = 0 := by
      ext ξ
      have hre : ∑ j : Fin r, (∑ l : Fin r, dX₃ t l x * S₃ t l j) * W₃ t j ξ =
          ∑ l : Fin r, dX₃ t l x * L t l ξ := by
        simp only [L, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hre, hrem ξ]; rfl
    have hdXS : ∀ j : Fin r, ∑ l : Fin r, dX₃ t l x * S₃ t l j = 0 := fun j ↦ by
      have hj := congrArg (fun f ↦ randomInner π f (W₃ t j)) hvan
      rw [randomInner_sum_mul_basis' hπ (hW_orth t ht), randomInner_zero_left] at hj
      exact hj
    have hSdet : IsUnit (S₃ t).det := (Matrix.isUnit_iff_isUnit_det (S₃ t)).mp (hS_unit t ht)
    have hinv : ∑ j : Fin r, (∑ l : Fin r, dX₃ t l x * S₃ t l j) * (S₃ t)⁻¹ j i = 0 := by
      simp_rw [hdXS, zero_mul, Finset.sum_const_zero]
    simp_rw [Finset.sum_mul] at hinv
    rw [Finset.sum_comm] at hinv
    have hcoll : ∀ l : Fin r,
        (∑ j : Fin r, dX₃ t l x * S₃ t l j * (S₃ t)⁻¹ j i) =
          dX₃ t l x * (S₃ t * (S₃ t)⁻¹) l i := fun l ↦ by
      simp_rw [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    simp_rw [hcoll, Matrix.mul_nonsing_inv (S₃ t) hSdet, Matrix.one_apply] at hinv
    simpa using hinv
  have hX_const : ∀ t ∈ Set.Icc t₀ t₁, X₃ t = X_n1 := fun t ht ↦ by
    ext i x
    have h0 := eq_const_of_hasDerivAt_zero
      (fun s hs ↦ hdX_zero s hs i x ▸ hdX s hs i x) t ht
    exact h0.trans (congrFun (congrFun hX_init i) x)
  refine ⟨hX_const, fun t ht i ξ ↦ ?_⟩
  have hpsi : lowRankEval (X₃ t) (S₃ t) (W₃ t) =
      fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η := by
    ext y η
    rw [lowRankEval_def, hX_const t ht]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [L, Finset.mul_sum, mul_assoc]
  have hrhs : dL t i ξ =
      partialInnerX (F t (fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η)) (X_n1 i) ξ := by
    rw [hdL_eq t ht i ξ, hpsi, hX_const t ht]
  exact hrhs ▸ hdL t ht i ξ

/-- **Converse L-step splitting characterization**: any solution `L(t)` of the reduced L-step
equation with fixed `X_{n+1}` reconstructs `ψ₃(t, x, ξ) = ∑ᵢ X_{n+1,i}(x) L_i(t, ξ)` solving
`∂_t ψ₃ = P_{V_{X_{n+1}}} F(t, ψ₃)` with `⟨ψ₃(t), X_{n+1,i}⟩_x = L_i(t)`. -/
theorem schrodingerLStep_converse
    (F : ℝ → (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    {t₀ t₁ : ℝ} {X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S_tilde : Matrix (Fin r) (Fin r) ℂ} {W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hX : IsSpatialOrthonormal X_n1)
    (hL0 : ∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_tilde i j * W_n j ξ)
    (hL : ∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
      (partialInnerX (F t (fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η)) (X_n1 i) ξ) t) :
    let ψ₃ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun t x ξ ↦ ∑ i : Fin r, X_n1 i x * L t i ξ
    ψ₃ t₀ = lowRankEval X_n1 S_tilde W_n ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ,
        HasDerivAt (fun s ↦ ψ₃ s x ξ) (projSpatial X_n1 (F t (ψ₃ t)) x ξ) t) ∧
      (∀ t i ξ, partialInnerX (ψ₃ t) (X_n1 i) ξ = L t i ξ) := by
  dsimp only
  refine ⟨?_, fun t ht x ξ ↦ ?_, fun t i ξ ↦ ?_⟩
  · ext x ξ; simp only [lowRankEval_def, hL0]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc]
  · simp only [projSpatial_def]
    have hmul : ∀ i : Fin r, partialInnerX (F t (fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η))
          (X_n1 i) ξ * X_n1 i x =
        X_n1 i x * partialInnerX (F t (fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η))
          (X_n1 i) ξ := fun i ↦ mul_comm _ _
    simp_rw [hmul]
    exact HasDerivAt.fun_sum fun i _ ↦ (hL t ht i ξ).const_mul (X_n1 i x)
  · rw [partialInnerX_def]
    have hre : (fun x ↦ ∑ l : Fin r, X_n1 l x * L t l ξ) =
        fun x ↦ ∑ l : Fin r, L t l ξ * X_n1 l x := by ext x; simp [mul_comm]
    rw [hre]; exact spatialInner_sum_mul_basis' hX (fun l ↦ L t l ξ) i

end SplittingLemma

/-! ### 2. Coefficient matrices/tensors and separable potential factorizations -/

/-- K-step precomputed potential matrix `C^{(1)}_{jl}(x) = ⟨V(x, ·) W_l, W_j⟩_ξ`. -/
noncomputable def schrodingerKCoeff {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (j l : Fin r) : ℂ :=
  randomInner π (fun ξ ↦ (V x ξ : ℂ) * W l ξ) (W j)

/-- Spatial Laplacian coupling matrix `C^{(21)}_{il} = ⟨Δ_x X_l, X_i⟩_x`. -/
noncomputable def schrodingerLaplacianCoeff {m r : ℕ}
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (i l : Fin r) : ℂ :=
  spatialInner (Laplacian.laplacian (X l)) (X i)

/-- S-step four-index potential tensor `D^{(22)}_{iljk} = ⟨V X_l W_k, X_i W_j⟩_{x,ξ}`. -/
noncomputable def schrodingerPotentialTensor {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (i l j k : Fin r) : ℂ :=
  jointInner π (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ) (fun x ξ ↦ X i x * W j ξ)

/-- L-step spatial potential matrix `V_{il}(ξ) = ⟨V(·, ξ) X_l, X_i⟩_x`. -/
noncomputable def schrodingerLCoeff {m n r : ℕ}
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) (i l : Fin r) : ℂ :=
  spatialInner (fun x ↦ (V x ξ : ℂ) * X l x) (X i)

section CoefficientsAPI
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
  {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}

theorem schrodingerKCoeff_def (x : EuclideanSpace ℝ (Fin m)) (j l : Fin r) :
    schrodingerKCoeff π V W x j l = randomInner π (fun ξ ↦ (V x ξ : ℂ) * W l ξ) (W j) := rfl

theorem schrodingerLaplacianCoeff_def (i l : Fin r) :
    schrodingerLaplacianCoeff X i l = spatialInner (Laplacian.laplacian (X l)) (X i) := rfl

theorem schrodingerPotentialTensor_def (i l j k : Fin r) :
    schrodingerPotentialTensor π V X W i l j k =
      jointInner π (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ) (fun x ξ ↦ X i x * W j ξ) := rfl

theorem schrodingerLCoeff_def (ξ : EuclideanSpace ℝ (Fin n)) (i l : Fin r) :
    schrodingerLCoeff V X ξ i l = spatialInner (fun x ↦ (V x ξ : ℂ) * X l x) (X i) := rfl

/-- Reduction of the K-step operator right-hand side `⟨F(∑_l K_l W_l), W_j⟩_ξ(x)` to the matrix
Schrödinger expression in `schrodingerKCoeff`. -/
theorem partialInnerXi_schrodingerRHS_eq {ε : ℝ} {K : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (hK_cd : ∀ l, ContDiff ℝ 2 (K l))
    (x : EuclideanSpace ℝ (Fin m))
    (hVW : ∀ l, MemRandomL2 π (fun ξ ↦ (V x ξ : ℂ) * W l ξ)) (j : Fin r) :
    partialInnerXi π (schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, K l y * W l η)) (W j) x =
      (1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K l) x) +
          schrodingerKCoeff π V W x j l * K l x) := by
  rw [partialInnerXi_def]
  have hRHS : ∀ ξ, schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, K l y * W l η) x ξ =
      (1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x * W l ξ) +
          K l x * ((V x ξ : ℂ) * W l ξ)) := by
    intro ξ
    have hsum : (fun y ↦ ∑ l : Fin r, K l y * W l ξ) = fun y ↦ ∑ l : Fin r, W l ξ • K l y := by
      ext y; exact Finset.sum_congr rfl fun l _ ↦ by simp [smul_eq_mul, mul_comm]
    have hlap : Laplacian.laplacian (fun y ↦ ∑ l : Fin r, K l y * W l ξ) x =
        ∑ l : Fin r, W l ξ * Laplacian.laplacian (K l) x := by
      rw [hsum, laplacian_finset_sum (f := fun l y ↦ W l ξ • K l y)
        (fun l _ ↦ ((hK_cd l).const_smul (W l ξ)).contDiffAt)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact InnerProductSpace.laplacian_smul (W l ξ) (hK_cd l).contDiffAt
    rw [schrodingerRHS_def, hlap]
    congr 1
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [show schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, K l y * W l η) x =
      (1 / (Complex.I * (ε : ℂ))) • fun ξ ↦ ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x * W l ξ) +
          K l x * ((V x ξ : ℂ) * W l ξ)) from funext hRHS]
  rw [randomInner_smul_left]
  congr 1
  have hmem_l : ∀ l : Fin r, MemRandomL2 π (fun ξ ↦
      -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x * W l ξ) +
        K l x * ((V x ξ : ℂ) * W l ξ)) := fun l ↦
    (((hW.memRandomL2 hπ l).const_mul _).neg).add ((hVW l).const_mul (K l x))
  rw [randomInner_sum_left Finset.univ hπ (fun l _ ↦ hmem_l l) (hW.memRandomL2 hπ j)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : (fun ξ ↦ -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x * W l ξ)) =
      (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x)) • W l := by
    ext ξ; simp [smul_eq_mul]
  have h2 : (fun ξ ↦ K l x * ((V x ξ : ℂ) * W l ξ)) =
      (K l x) • (fun ξ ↦ (V x ξ : ℂ) * W l ξ) := rfl
  change randomInner π ((fun ξ ↦ -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x * W l ξ)) +
      (fun ξ ↦ K l x * ((V x ξ : ℂ) * W l ξ))) (W j) = _
  have hm1 : MemRandomL2 π
      (fun ξ ↦ -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K l) x * W l ξ)) :=
    ((hW.memRandomL2 hπ l).const_mul _).neg
  rw [randomInner_add_left hπ hm1 ((hVW l).const_mul (K l x)) (hW.memRandomL2 hπ j), h1, h2,
    randomInner_smul_left, randomInner_smul_left, hW.2 l j, schrodingerKCoeff_def]
  have hdelta : (if l = j then (1 : ℂ) else 0) = if j = l then 1 else 0 := by
    simp only [eq_comm]
  rw [hdelta]; ring

/-- Reduction of the S-step joint inner product `⟨F(lowRankEval X S W), X_i W_j⟩_{x,ξ}` to
`schrodingerLaplacianCoeff` and `schrodingerPotentialTensor`. -/
theorem jointInner_schrodingerRHS_lowRankEval_eq {ε : ℝ} (S : Matrix (Fin r) (Fin r) ℂ)
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hX_cd : ∀ l, ContDiff ℝ 2 (X l))
    (hX_lap : ∀ l, MemLp (Laplacian.laplacian (X l)) 2 volume)
    (hVXW : ∀ l k, MemJointL2 π (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ))
    (i j : Fin r) :
    jointInner π (schrodingerRHS ε V (lowRankEval X S W)) (fun x ξ ↦ X i x * W j ξ) =
      (1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X i l * (if k = j then 1 else 0)) +
          schrodingerPotentialTensor π V X W i l j k) * S l k := by
  have hRHS : schrodingerRHS ε V (lowRankEval X S W) =
      (1 / (Complex.I * (ε : ℂ))) • fun x ξ ↦ ∑ l : Fin r, ∑ k : Fin r, S l k *
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
          (V x ξ : ℂ) * X l x * W k ξ) := by
    ext x ξ
    have hsum : (fun y ↦ lowRankEval X S W y ξ) =
        fun y ↦ ∑ l : Fin r, (∑ k : Fin r, S l k * W k ξ) • X l y := by
      ext y; rw [lowRankEval_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hlap : Laplacian.laplacian (fun y ↦ lowRankEval X S W y ξ) x =
        ∑ l : Fin r, (∑ k : Fin r, S l k * W k ξ) * Laplacian.laplacian (X l) x := by
      let c : Fin r → ℂ := fun l ↦ ∑ k : Fin r, S l k * W k ξ
      have hsum' : (fun y ↦ lowRankEval X S W y ξ) = fun y ↦ ∑ l : Fin r, c l • X l y := hsum
      rw [hsum', laplacian_finset_sum (f := fun l y ↦ c l • X l y)
        (fun l _ ↦ ((hX_cd l).const_smul (c l)).contDiffAt)]
      exact Finset.sum_congr rfl fun l _ ↦
        InnerProductSpace.laplacian_smul (𝕜 := ℂ) (c l) (hX_cd l).contDiffAt
    rw [schrodingerRHS_def, hlap]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    simp_rw [lowRankEval_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hmem_lk : ∀ l k : Fin r, MemJointL2 π (fun x ξ ↦ S l k *
      (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
        (V x ξ : ℂ) * X l x * W k ξ)) := fun l k ↦ by
    have h1 : MemJointL2 π (fun x ξ ↦ Laplacian.laplacian (X l) x * W k ξ) :=
      memJointL2_mul hπ (hX_lap l) (hW.memRandomL2 hπ k)
    have hadd : (fun x ξ ↦ -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
        (V x ξ : ℂ) * X l x * W k ξ) =
        (-((ε ^ 2 / 2 : ℝ) : ℂ)) • (fun x ξ ↦ Laplacian.laplacian (X l) x * W k ξ) +
          (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ) := by
      ext x ξ; simp [smul_eq_mul, mul_assoc]
    change MemJointL2 π (S l k • fun x ξ ↦
      -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
        (V x ξ : ℂ) * X l x * W k ξ)
    rw [hadd]; exact ((h1.const_smul _).add (hVXW l k)).const_smul (S l k)
  rw [hRHS, jointInner_smul_left]
  congr 1
  have hij_L2 : MemJointL2 π (fun x ξ ↦ X i x * W j ξ) :=
    memJointL2_mul hπ (hX.memLp i) (hW.memRandomL2 hπ j)
  rw [jointInner_sum_left Finset.univ hπ
    (fun l _ ↦ memJointL2_finset_sum Finset.univ fun k _ ↦ hmem_lk l k) hij_L2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [jointInner_sum_left Finset.univ hπ (fun k _ ↦ hmem_lk l k) hij_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : MemJointL2 π (fun x ξ ↦ Laplacian.laplacian (X l) x * W k ξ) :=
    memJointL2_mul hπ (hX_lap l) (hW.memRandomL2 hπ k)
  rw [show (fun x ξ ↦ S l k * (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
      (V x ξ : ℂ) * X l x * W k ξ)) =
      S l k • (-((ε ^ 2 / 2 : ℝ) : ℂ) • (fun x ξ ↦ Laplacian.laplacian (X l) x * W k ξ) +
        (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ)) from by
      ext x ξ; simp [smul_eq_mul, mul_assoc]]
  rw [jointInner_smul_left, jointInner_add_left hπ (h1.const_smul _) (hVXW l k) hij_L2,
    jointInner_smul_left, jointInner_mul_mul, hW.2 k j, schrodingerLaplacianCoeff_def,
    schrodingerPotentialTensor_def]
  ring

/-- Reduction of the L-step operator right-hand side `⟨F(∑_l X_l L_l), X_i⟩_x(ξ)` to the ODE
expression in `schrodingerLaplacianCoeff` and `schrodingerLCoeff`. -/
theorem partialInnerX_schrodingerRHS_eq {ε : ℝ} {L : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hX : IsSpatialOrthonormal X) (hX_cd : ∀ l, ContDiff ℝ 2 (X l))
    (hX_lap : ∀ l, MemLp (Laplacian.laplacian (X l)) 2 volume)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hVX : ∀ l, MemLp (fun x ↦ (V x ξ : ℂ) * X l x) 2 volume) (i : Fin r) :
    partialInnerX (schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, X l y * L l η)) (X i) ξ =
      (1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X i l) +
          schrodingerLCoeff V X ξ i l) * L l ξ := by
  rw [partialInnerX_def]
  have hRHS : (fun x ↦ schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, X l y * L l η) x ξ) =
      (1 / (Complex.I * (ε : ℂ))) • fun x ↦ ∑ l : Fin r, L l ξ *
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x) + (V x ξ : ℂ) * X l x) := by
    ext x
    have hsum : (fun y ↦ ∑ l : Fin r, X l y * L l ξ) = fun y ↦ ∑ l : Fin r, L l ξ • X l y := by
      ext y; exact Finset.sum_congr rfl fun l _ ↦ by simp [smul_eq_mul, mul_comm]
    have hlap : Laplacian.laplacian (fun y ↦ ∑ l : Fin r, X l y * L l ξ) x =
        ∑ l : Fin r, L l ξ * Laplacian.laplacian (X l) x := by
      rw [hsum, laplacian_finset_sum (f := fun l y ↦ L l ξ • X l y)
        (fun l _ ↦ ((hX_cd l).const_smul (L l ξ)).contDiffAt)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact InnerProductSpace.laplacian_smul (L l ξ) (hX_cd l).contDiffAt
    rw [schrodingerRHS_def, hlap]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hRHS, spatialInner_smul_left]
  congr 1
  have hmem_l : ∀ l : Fin r, MemLp (fun x ↦ L l ξ *
      (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x) + (V x ξ : ℂ) * X l x)) 2 volume :=
    fun l ↦ (((hX_lap l).const_mul _).neg.add (hVX l)).const_mul (L l ξ)
  rw [spatialInner_sum_left Finset.univ (fun l _ ↦ hmem_l l) (hX.memLp i)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (fun x ↦ L l ξ * (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x) +
      (V x ξ : ℂ) * X l x)) =
      L l ξ • (-((ε ^ 2 / 2 : ℝ) : ℂ) • Laplacian.laplacian (X l) +
        fun x ↦ (V x ξ : ℂ) * X l x) from by
      ext x; simp [smul_eq_mul]]
  rw [spatialInner_smul_left,
    spatialInner_add_left ((hX_lap l).const_smul _) (hVX l) (hX.memLp i),
    spatialInner_smul_left, schrodingerLaplacianCoeff_def, schrodingerLCoeff_def]
  ring

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, `schrodingerKCoeff` decouples as
`V₁(x) ⟨V₂ W_l, W_j⟩_ξ`. -/
theorem schrodingerKCoeff_of_separable {V₁ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSeparablePotential V V₁ V₂)
    (x : EuclideanSpace ℝ (Fin m)) (j l : Fin r) :
    schrodingerKCoeff π V W x j l =
      (V₁ x : ℂ) * randomInner π (fun ξ ↦ (V₂ ξ : ℂ) * W l ξ) (W j) :=
  hV.randomInner_mul_eq π (W l) (W j) x

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, `schrodingerPotentialTensor` decouples
into independent spatial and random integrals `⟨V₁ X_l, X_i⟩_x ⟨V₂ W_k, W_j⟩_ξ`. -/
theorem schrodingerPotentialTensor_of_separable {V₁ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSeparablePotential V V₁ V₂)
    (i l j k : Fin r) :
    schrodingerPotentialTensor π V X W i l j k =
      spatialInner (fun x ↦ (V₁ x : ℂ) * X l x) (X i) *
        randomInner π (fun ξ ↦ (V₂ ξ : ℂ) * W k ξ) (W j) :=
  hV.jointInner_mul_eq π (X l) (X i) (W k) (W j)

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, `schrodingerLCoeff` decouples as
`V₂(ξ) ⟨V₁ X_l, X_i⟩_x`. -/
theorem schrodingerLCoeff_of_separable {V₁ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSeparablePotential V V₁ V₂)
    (ξ : EuclideanSpace ℝ (Fin n)) (i l : Fin r) :
    schrodingerLCoeff V X ξ i l =
      (V₂ ξ : ℂ) * spatialInner (fun x ↦ (V₁ x : ℂ) * X l x) (X i) :=
  hV.spatialInner_mul_eq (X l) (X i) ξ

end CoefficientsAPI

end Papers.arxiv_2602_06808
