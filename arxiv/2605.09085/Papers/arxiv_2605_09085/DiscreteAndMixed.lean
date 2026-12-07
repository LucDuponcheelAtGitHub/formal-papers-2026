module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Zeng, Yixuan Jiang, Pipi Hu,
   Zuoqiang Shi, "Constant-Target Energy Matching: A Unified Framework for Continuous and
   Discrete Density Estimation", arXiv:2605.09085 (v1), https://arxiv.org/abs/2605.09085v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.arxiv_2605_09085.Basic
public import Papers.arxiv_2605_09085.ContinuousLosses
import Papers.arxiv_2605_09085.UnifiedObjective
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Constant-Target Energy Matching: Discrete Kernels, Denoised Objectives, and Mixed Spaces

This module formalizes the discrete product-space comparison kernels, noise-conditional discrete
CTEM objectives, and mixed continuous-discrete product-space setup and losses from
arXiv:2605.09085v1.

## Main declarations

- `Papers.arxiv_2605_09085.hammingOneWeight` and
  `Papers.arxiv_2605_09085.uniformCorruptionKernel`: local Hamming-one and global uniform
  corruption kernels on `Fin L → V`, with symmetry, row-sum, positivity, and reachability proofs.
- `Papers.arxiv_2605_09085.empiricalDiscreteLoss`: mini-batch Monte Carlo discrete CTEM loss.
- `Papers.arxiv_2605_09085.IsMarkovMatrix`,
  `Papers.arxiv_2605_09085.IsSymmetricMarkovKernel`,
  `Papers.arxiv_2605_09085.corruptedMarginal`,
  `Papers.arxiv_2605_09085.denoisedDiscreteLoss`, and
  `Papers.arxiv_2605_09085.scheduleAveragedDenoisedLoss`: noise-conditional discrete CTEM
  formulation, equivalence with `sampleObjective` under counting measure, general
  measure-theoretic schedule-averaged loss, and zero-noise reduction to clean discrete CTEM.
- `Papers.arxiv_2605_09085.mixedRingMean`, `Papers.arxiv_2605_09085.normalizedLabelPrior`,
  `Papers.arxiv_2605_09085.mixedJointDensity`, `Papers.arxiv_2605_09085.mixedJointShift`,
  `Papers.arxiv_2605_09085.mixedJointShiftKernel`,
  `Papers.arxiv_2605_09085.nonzeroLabelShiftMeasure`,
  `Papers.arxiv_2605_09085.mixedJointComparisonKernel`,
  `Papers.arxiv_2605_09085.mixedJointComparisonMeasure`,
  `Papers.arxiv_2605_09085.mixedPopulationLoss`,
  `Papers.arxiv_2605_09085.mixed_ctem_objective`, and
  `Papers.arxiv_2605_09085.empiricalMixedLoss`: mixed product space
  `EuclideanSpace ℝ (Fin 2) × Fin K`, normalization of the joint Gaussian-mixture density,
  auxiliary Gaussian-smoothed joint shift density `mixedJointShiftKernel`,
  singular `𝕊¹ × {1, ..., K - 1}` joint shift Markov kernel, swap invariance, measure-level
  Theorem 1 reduction, and empirical mixed training loss.

## Source correspondence

- `ctem.tex`, `subsec:training-loss-disc` (`eq:omega-discrete-examples`,
  `eq:disc-training-loss`): Hamming-one and uniform corruption kernels on `V^L` and mini-batch
  discrete CTEM loss.
- `ctem.tex`, `app:denoised`
  (`eq:appendix-corrupted-marginal`–`eq:appendix-denoised-loss-expectation`): corrupted marginal
  distribution, symmetric Markov comparison kernels, noise-conditional discrete objective, Monte
  Carlo estimator, schedule-averaged objective, and zero-noise identity limit.
- `ctem.tex`, `subsec:exp-mixed` and `app:exp-mixed-setup`
  (`eq:app-mixed-density`–`eq:app-mixed-loss`): ring-arranged Gaussian mixture on
  `ℝ² × {0, ..., K - 1}`, normalized label prior, singular joint shift comparison kernel, and
  empirical mixed CTEM loss.

## Formalization Notes

- In Appendix A.5 (`eq:appendix-denoised-loss-expectation`), `scheduleAveragedDenoisedLoss` is
  formalized over an arbitrary measurable space `(S, π)` as a Bochner integral `∫ s, L_s(f) dπ(s)`,
  with `scheduleAveragedDenoisedLoss_finite_eq_sum` recovering the weighted finite sum for discrete
  schedules.
- In Appendix I (`eq:app-mixed-joint-kernel`), the joint perturbation `(x - 2ε u, (y + δ) mod K)`
  with `u ~ Unif(𝕊¹)` and `δ ~ Unif({1, ..., K - 1})` is singular with respect to Lebesgue ×
  counting measure; we formalize it directly as the Markov kernel `mixedJointComparisonKernel` and
  swap-invariant comparison measure `mixedJointComparisonMeasure`, yielding `mixed_ctem_objective`.
  The auxiliary density `mixedJointShiftKernel` replaces the singular `𝕊¹` continuous step with a
  2D Gaussian `𝒩(x, (2ε)² I₂)` coupled to the uniform nonzero cyclic label shift.
-/

public section

namespace Papers.arxiv_2605_09085

open MeasureTheory
open scoped ProbabilityTheory

section DiscreteProduct

variable {L : ℕ} {V : Type*}

/-- Local Hamming-one comparison weight on `Fin L → V`, equal to `1` iff `hammingDist z z' = 1`. -/
noncomputable def hammingOneWeight [DecidableEq V] (z z' : Fin L → V) : ℝ :=
  if hammingDist z z' = 1 then 1 else 0
@[simp] lemma hammingOneWeight_apply [DecidableEq V] (z z' : Fin L → V) :
    hammingOneWeight z z' = if hammingDist z z' = 1 then 1 else 0 := by unfold hammingOneWeight; rfl

/-- The Hamming-one comparison weight is everywhere non-negative. -/
theorem hammingOneWeight_nonneg [DecidableEq V] (z z' : Fin L → V) : 0 ≤ hammingOneWeight z z' := by
  rw [hammingOneWeight_apply]; split_ifs <;> norm_num

/-- The Hamming-one comparison weight is symmetric. -/
theorem hammingOneWeight_symm [DecidableEq V] (z z' : Fin L → V) :
    hammingOneWeight z' z = hammingOneWeight z z' := by
  simp only [hammingOneWeight_apply, hammingDist_comm]
theorem hammingOneWeight_self [DecidableEq V] (z : Fin L → V) :
    hammingOneWeight z z = 0 := by simp [hammingOneWeight_apply]

private lemma hammingDist_update_self [DecidableEq V] (z : Fin L → V) (i : Fin L) {v : V}
    (hv : v ≠ z i) : hammingDist z (Function.update z i v) = 1 := by
  have hfilt : Finset.univ.filter (fun j ↦ z j ≠ Function.update z i v j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hv.symm]
    · simp [hji]
  rw [hammingDist, hfilt, Finset.card_singleton]

private noncomputable def hammingOneNeighborEquiv [DecidableEq V] (z : Fin L → V) :
    (Σ i : Fin L, {v : V // v ≠ z i}) ≃ {z' : Fin L → V // hammingDist z z' = 1} :=
  Equiv.ofBijective
    (fun p ↦ ⟨Function.update z p.1 p.2.1, hammingDist_update_self z p.1 p.2.2⟩)
    ⟨by
      rintro ⟨i₁, v₁, hv₁⟩ ⟨i₂, v₂, hv₂⟩ h
      have hfun : Function.update z i₁ v₁ = Function.update z i₂ v₂ := congrArg Subtype.val h
      have hi : i₁ = i₂ := by
        by_contra hne
        have heval := congrFun hfun i₁
        rw [Function.update_self, Function.update_of_ne hne] at heval; exact hv₁ heval
      subst hi; cases (by simpa using congrFun hfun i₁ : v₁ = v₂); rfl,
    by
      rintro ⟨z', hz'⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz'
      have hzi : z' i ≠ z i := by
        have hmem : i ∈ Finset.univ.filter (fun j ↦ z j ≠ z' j) := by simp [hi]
        exact ((Finset.mem_filter.mp hmem).2).symm
      refine ⟨⟨i, ⟨z' i, hzi⟩⟩, Subtype.ext ?_⟩
      ext j; dsimp only
      by_cases hji : j = i
      · subst hji; simp
      · have hnotmem : j ∉ Finset.univ.filter (fun k ↦ z k ≠ z' k) := by simp [hi, hji]
        rw [Function.update_of_ne hji]; exact not_ne_iff.mp (by simpa using hnotmem)⟩

/-- Each state in `Fin L → V` has `L * (|V| - 1)` Hamming-one neighbors. -/
theorem sum_hammingOneWeight_eq [Fintype V] [DecidableEq V] [Nonempty V] (z : Fin L → V) :
    ∑ z' : Fin L → V, hammingOneWeight z z' = (L : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have hsum : ∑ z' : Fin L → V, hammingOneWeight z z' =
      ((Finset.univ.filter (fun z' ↦ hammingDist z z' = 1)).card : ℝ) := by
    simp [hammingOneWeight_apply, Finset.sum_boole]
  have hcard_ne : ∀ i : Fin L, Fintype.card {v : V // v ≠ z i} = Fintype.card V - 1 := by
    intro i; simp [Fintype.card_subtype_compl]
  rw [hsum, ← Fintype.card_subtype, ← Fintype.card_congr (hammingOneNeighborEquiv z),
    Fintype.card_sigma]
  simp only [hcard_ne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Every pair of states in `Fin L → V` is connected by a finite chain of Hamming-one steps. -/
theorem hammingOne_reachable_all [DecidableEq V] (z z' : Fin L → V) :
    Relation.ReflTransGen (fun a b ↦ 0 < hammingOneWeight a b) z z' := by
  suffices h : ∀ k : ℕ, ∀ a : Fin L → V, hammingDist a z' = k →
      Relation.ReflTransGen (fun u v ↦ 0 < hammingOneWeight u v) a z' from
    h (hammingDist z z') z rfl
  intro k; induction k with
  | zero => intro a ha; rw [hammingDist_eq_zero.mp ha]
  | succ k ih =>
    intro a ha
    have hpos : 0 < (Finset.univ.filter (fun j ↦ a j ≠ z' j)).card := by
      rw [← hammingDist, ha]; exact Nat.succ_pos k
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hne : z' i ≠ a i := ((Finset.mem_filter.mp hi).2).symm
    let w : Fin L → V := Function.update a i (z' i)
    have hstep : 0 < hammingOneWeight a w := by
      rw [hammingOneWeight_apply, hammingDist_update_self a i hne]; norm_num
    have hdist : hammingDist w z' = k := by
      have hfilt : Finset.univ.filter (fun j ↦ w j ≠ z' j) =
          (Finset.univ.filter (fun j ↦ a j ≠ z' j)).erase i := by
        ext j; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [hammingDist, hfilt, Finset.card_erase_of_mem hi, ← hammingDist, ha]; simp
    exact Relation.ReflTransGen.head hstep (ih w hdist)

/-- Global uniform corruption kernel `(1 - α) * 1_{z' = z} + α * |V|^{-L}` on `Fin L → V`. -/
noncomputable def uniformCorruptionKernel [Fintype V] [DecidableEq V]
    (α : ℝ) (z z' : Fin L → V) : ℝ :=
  (1 - α) * (if z' = z then 1 else 0) + α * ((Fintype.card V : ℝ) ^ L)⁻¹
@[simp] lemma uniformCorruptionKernel_apply [Fintype V] [DecidableEq V] (α : ℝ) (z z' : Fin L → V) :
    uniformCorruptionKernel α z z' =
      (1 - α) * (if z' = z then 1 else 0) + α * ((Fintype.card V : ℝ) ^ L)⁻¹ := by
  unfold uniformCorruptionKernel; rfl

/-- For `α ∈ [0, 1]`, the uniform corruption kernel is everywhere non-negative. -/
theorem uniformCorruptionKernel_nonneg [Fintype V] [DecidableEq V] {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) (z z' : Fin L → V) : 0 ≤ uniformCorruptionKernel α z z' := by
  rw [uniformCorruptionKernel_apply]
  have h1 : 0 ≤ (1 - α) * (if z' = z then (1 : ℝ) else 0) := by
    apply mul_nonneg (sub_nonneg.mpr hα.2); split_ifs <;> norm_num
  exact add_nonneg h1 (mul_nonneg hα.1 (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)))

/-- The uniform corruption kernel is symmetric in `(z, z')`. -/
theorem uniformCorruptionKernel_symm [Fintype V] [DecidableEq V] (α : ℝ) (z z' : Fin L → V) :
    uniformCorruptionKernel α z' z = uniformCorruptionKernel α z z' := by
  simp only [uniformCorruptionKernel_apply, eq_comm]

/-- On a non-empty alphabet `V`, the rows of `uniformCorruptionKernel α` sum to `1`. -/
theorem sum_uniformCorruptionKernel_eq_one [Fintype V] [DecidableEq V] [Nonempty V]
    (α : ℝ) (z : Fin L → V) : ∑ z' : Fin L → V, uniformCorruptionKernel α z z' = 1 := by
  simp only [uniformCorruptionKernel_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hne : ((Fintype.card V : ℝ) ^ L) ≠ 0 :=
    pow_ne_zero L (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_inv_cancel₀ hne, mul_one]; ring

/-- For `α ∈ (0, 1]`, the uniform corruption kernel is strictly positive on every pair. -/
theorem uniformCorruptionKernel_pos [Fintype V] [DecidableEq V] {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (z z' : Fin L → V) : 0 < uniformCorruptionKernel α z z' := by
  rw [uniformCorruptionKernel_apply]
  have h1 : 0 ≤ (1 - α) * (if z' = z then (1 : ℝ) else 0) := by
    apply mul_nonneg (sub_nonneg.mpr hα.2); split_ifs <;> norm_num
  have hpow : 0 < (Fintype.card V : ℝ) ^ L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · norm_num
    · have : Nonempty V := ⟨z ⟨0, hL⟩⟩; exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) L
  have h2 : 0 < α * ((Fintype.card V : ℝ) ^ L)⁻¹ := mul_pos hα.1 (inv_pos.mpr hpow)
  linarith

/-- Mini-batch Monte Carlo training loss `(B * M)⁻¹ * ∑_b ∑_m (T_f(z_b, zTilde_{b,m}) - 1)^2`. -/
noncomputable def empiricalDiscreteLoss {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) : ℝ :=
  ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (zTilde b m)
@[simp] lemma empiricalDiscreteLoss_apply {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) :
    empiricalDiscreteLoss f z zTilde =
      ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (zTilde b m) := by
  unfold empiricalDiscreteLoss; rfl

/-- The empirical discrete CTEM loss is always non-negative. -/
theorem empiricalDiscreteLoss_nonneg {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) : 0 ≤ empiricalDiscreteLoss f z zTilde := by
  rw [empiricalDiscreteLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg M)))
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ ctemPointwiseLoss_nonneg _ _ _)

/-- The empirical discrete CTEM loss is bounded above by `4`. -/
theorem empiricalDiscreteLoss_le_four {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) : empiricalDiscreteLoss f z zTilde ≤ 4 := by
  rw [empiricalDiscreteLoss_apply]
  have hsum : ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (zTilde b m) ≤
      (B : ℝ) * (M : ℝ) * 4 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun b _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ ↦
        ctemPointwiseLoss_le_four f (z b) (zTilde b m)
    simpa [mul_assoc] using h1
  refine (mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg M)))).trans ?_
  rcases eq_or_ne ((B : ℝ) * (M : ℝ)) 0 with h0 | hne
  · simp [h0]
  · rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end DiscreteProduct

section DenoisedDiscrete

variable {Z S : Type*}

/-- Row-stochastic transition matrix `q : Z → Z → ℝ` on a finite state space. -/
def IsMarkovMatrix [Fintype Z] (q : Z → Z → ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = 1)

@[simp] lemma isMarkovMatrix_iff [Fintype Z] (q : Z → Z → ℝ) :
    IsMarkovMatrix q ↔ (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = 1) := Iff.rfl

/-- Symmetric Markov comparison kernel `ω : Z → Z → ℝ` on a finite state space. -/
def IsSymmetricMarkovKernel [Fintype Z] (ω : Z → Z → ℝ) : Prop :=
  (∀ i j, ω i j = ω j i) ∧ IsMarkovMatrix ω

@[simp] lemma isSymmetricMarkovKernel_iff [Fintype Z] (ω : Z → Z → ℝ) :
    IsSymmetricMarkovKernel ω ↔ (∀ i j, ω i j = ω j i) ∧ IsMarkovMatrix ω := Iff.rfl

/-- For `α ∈ [0, 1]` and non-empty `V`, `uniformCorruptionKernel α` is a symmetric Markov
kernel on `Fin L → V`. -/
theorem isSymmetricMarkovKernel_uniformCorruptionKernel {L : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsSymmetricMarkovKernel (uniformCorruptionKernel α : (Fin L → V) → (Fin L → V) → ℝ) :=
  ⟨fun i j ↦ uniformCorruptionKernel_symm α j i,
    ⟨uniformCorruptionKernel_nonneg hα, sum_uniformCorruptionKernel_eq_one α⟩⟩

/-- Corrupted marginal probability mass `P_σ(z) = ∑_{z₀} p(z₀) q(z₀, z)`. -/
def corruptedMarginal [Fintype Z] (p : Z → ℝ) (q : Z → Z → ℝ) (z : Z) : ℝ :=
  ∑ z₀, p z₀ * q z₀ z

@[simp] lemma corruptedMarginal_apply [Fintype Z] (p : Z → ℝ) (q : Z → Z → ℝ) (z : Z) :
    corruptedMarginal p q z = ∑ z₀, p z₀ * q z₀ z := by unfold corruptedMarginal; rfl

/-- Pushing a non-negative mass vector through a Markov matrix preserves non-negativity. -/
theorem corruptedMarginal_nonneg [Fintype Z] {p : Z → ℝ} {q : Z → Z → ℝ}
    (hp : ∀ z₀, 0 ≤ p z₀) (hq : IsMarkovMatrix q) (z : Z) : 0 ≤ corruptedMarginal p q z :=
  Finset.sum_nonneg fun z₀ _ ↦ mul_nonneg (hp z₀) (hq.1 z₀ z)

/-- Pushing a normalized distribution through a Markov matrix preserves total mass `1`. -/
theorem sum_corruptedMarginal_eq_one [Fintype Z] {p : Z → ℝ} {q : Z → Z → ℝ}
    (hp : ∑ z₀, p z₀ = 1) (hq : IsMarkovMatrix q) : ∑ z, corruptedMarginal p q z = 1 := by
  simp only [corruptedMarginal_apply]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hq.2, mul_one, hp]

/-- If `p` is strictly positive everywhere and every state `z` is reachable with positive
transition probability from at least one `z₀`, then `corruptedMarginal p q` is strictly positive. -/
theorem corruptedMarginal_pos [Fintype Z] {p : Z → ℝ} {q : Z → Z → ℝ}
    (hp : ∀ z₀, 0 < p z₀) (hq : IsMarkovMatrix q) (hreach : ∀ z, ∃ z₀, 0 < q z₀ z) (z : Z) :
    0 < corruptedMarginal p q z := by
  obtain ⟨z₀, hq₀⟩ := hreach z
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hp x).le (hq.1 x z))
    ⟨z₀, Finset.mem_univ z₀, mul_pos (hp z₀) hq₀⟩

/-- If `q` is the identity kernel `q z₀ z = 1_{z = z₀}`, then `corruptedMarginal p q = p`. -/
theorem corruptedMarginal_eq_self_of_dirac [Fintype Z] [DecidableEq Z] (p : Z → ℝ)
    {q : Z → Z → ℝ} (hq : ∀ z₀ z, q z₀ z = if z = z₀ then 1 else 0) :
    corruptedMarginal p q = p := by
  ext z; simp [corruptedMarginal_apply, hq]

/-- Fixed-noise discrete CTEM objective `L_s(f)` evaluated on `corruptedMarginal p (q s)`. -/
noncomputable def denoisedDiscreteLoss [Fintype Z] (p : Z → ℝ) (q : S → Z → Z → ℝ)
    (ω : Z → Z → ℝ) (f : Z → S → ℝ) (s : S) : ℝ :=
  ∑ z, ∑ z', corruptedMarginal p (q s) z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z'

@[simp] lemma denoisedDiscreteLoss_apply [Fintype Z] (p : Z → ℝ) (q : S → Z → Z → ℝ)
    (ω : Z → Z → ℝ) (f : Z → S → ℝ) (s : S) :
    denoisedDiscreteLoss p q ω f s =
      ∑ z, ∑ z', corruptedMarginal p (q s) z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z' := by
  unfold denoisedDiscreteLoss; rfl

/-- The noise-conditional discrete CTEM objective is non-negative when `p ≥ 0`, `q s` is a Markov
matrix, and `ω ≥ 0`. -/
theorem denoisedDiscreteLoss_nonneg [Fintype Z] {p : Z → ℝ} {q : S → Z → Z → ℝ} {ω : Z → Z → ℝ}
    (f : Z → S → ℝ) (s : S) (hp : ∀ z₀, 0 ≤ p z₀) (hq : IsMarkovMatrix (q s))
    (hω : ∀ z z', 0 ≤ ω z z') : 0 ≤ denoisedDiscreteLoss p q ω f s :=
  Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun z' _ ↦
    mul_nonneg (mul_nonneg (corruptedMarginal_nonneg hp hq z) (hω z z'))
      (ctemPointwiseLoss_nonneg _ z z')

/-- Under counting measure on a finite state space `Z`, `denoisedDiscreteLoss p q ω f s` coincides
with `sampleObjective Measure.count (corruptedMarginal p (q s)) ω (fun x ↦ f x s)`. -/
theorem denoisedDiscreteLoss_eq_sampleObjective [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ)
    (f : Z → S → ℝ) (s : S) :
    denoisedDiscreteLoss p q ω f s =
      sampleObjective Measure.count (corruptedMarginal p (q s)) ω (fun x ↦ f x s) := by
  rw [sampleObjective_def, integral_prod _ (Integrable.of_finite)]
  simp only [integral_count, denoisedDiscreteLoss_apply, sampleIntegrand_apply]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_; ring

/-- When `q s₀ z₀ z = 1_{z = z₀}`, the denoised discrete objective reduces to the clean discrete
CTEM objective `sampleObjective Measure.count p ω (fun x ↦ f x s₀)`. -/
theorem denoisedDiscreteLoss_zero_eq_clean [Fintype Z] [DecidableEq Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ)
    (f : Z → S → ℝ) (s₀ : S) (hq : ∀ z₀ z, q s₀ z₀ z = if z = z₀ then 1 else 0) :
    denoisedDiscreteLoss p q ω f s₀ = sampleObjective Measure.count p ω (fun x ↦ f x s₀) := by
  rw [denoisedDiscreteLoss_eq_sampleObjective, corruptedMarginal_eq_self_of_dirac p hq]

/-- Explicit nested-expectation form (`eq:appendix-denoised-expectation`) of
`denoisedDiscreteLoss` over clean states `z₀ ~ p`, corrupted states `z ~ q s z₀`, and
comparison targets `z' ~ ω z`. -/
theorem denoisedDiscreteLoss_eq_expectation [Fintype Z] (p : Z → ℝ) (q : S → Z → Z → ℝ)
    (ω : Z → Z → ℝ) (f : Z → S → ℝ) (s : S) :
    denoisedDiscreteLoss p q ω f s =
      ∑ z₀ : Z, p z₀ * ∑ z : Z, q s z₀ z *
        ∑ z' : Z, ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z' := by
  simp only [denoisedDiscreteLoss_apply, corruptedMarginal_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ z : Z, ∑ z' : Z, ∑ z₀ : Z,
        p z₀ * q s z₀ z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z')
      = ∑ z : Z, ∑ z₀ : Z, ∑ z' : Z,
          p z₀ * q s z₀ z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z' := by
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
    _ = ∑ z₀ : Z, ∑ z : Z, ∑ z' : Z,
          p z₀ * q s z₀ z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z' :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun z _ ↦
          Finset.sum_congr rfl fun z' _ ↦ by ring

/-- Unbiased mini-batch Monte Carlo estimator for fixed-noise discrete CTEM at noise level `s`. -/
noncomputable def empiricalDenoisedLoss {B M : ℕ} (f : Z → S → ℝ) (s : S)
    (zNoisy : Fin B → Z) (zTilde : Fin B → Fin M → Z) : ℝ :=
  ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M,
    ctemPointwiseLoss (fun x ↦ f x s) (zNoisy b) (zTilde b m)

@[simp] lemma empiricalDenoisedLoss_apply {B M : ℕ} (f : Z → S → ℝ) (s : S)
    (zNoisy : Fin B → Z) (zTilde : Fin B → Fin M → Z) :
    empiricalDenoisedLoss f s zNoisy zTilde =
      ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M,
        ctemPointwiseLoss (fun x ↦ f x s) (zNoisy b) (zTilde b m) := by
  unfold empiricalDenoisedLoss; rfl

/-- At fixed noise `s`, `empiricalDenoisedLoss` equals `empiricalDiscreteLoss (fun x ↦ f x s)`. -/
theorem empiricalDenoisedLoss_eq_empiricalDiscreteLoss {B M : ℕ} (f : Z → S → ℝ) (s : S)
    (zNoisy : Fin B → Z) (zTilde : Fin B → Fin M → Z) :
    empiricalDenoisedLoss f s zNoisy zTilde =
      empiricalDiscreteLoss (fun x ↦ f x s) zNoisy zTilde := by
  rw [empiricalDenoisedLoss_apply, empiricalDiscreteLoss_apply]

/-- Noise-schedule-averaged denoised CTEM objective `𝔼_{σ ~ π}[L_σ(f)] = ∫ s, L_s(f) dπ(s)`
for an arbitrary measurable schedule space `(S, π)` (`eq:appendix-denoised-loss-expectation`). -/
noncomputable def scheduleAveragedDenoisedLoss [Fintype Z] [MeasurableSpace S] (π : Measure S)
    (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ) (f : Z → S → ℝ) : ℝ :=
  ∫ s : S, denoisedDiscreteLoss p q ω f s ∂π

@[simp] lemma scheduleAveragedDenoisedLoss_apply [Fintype Z] [MeasurableSpace S]
    (π : Measure S) (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ) (f : Z → S → ℝ) :
    scheduleAveragedDenoisedLoss π p q ω f = ∫ s : S, denoisedDiscreteLoss p q ω f s ∂π := by
  unfold scheduleAveragedDenoisedLoss; rfl

/-- The schedule-averaged denoised CTEM objective is non-negative under any noise-schedule
measure `π` and Markov forward kernels `q s`. -/
theorem scheduleAveragedDenoisedLoss_nonneg [Fintype Z] [MeasurableSpace S] {π : Measure S}
    {p : Z → ℝ} {q : S → Z → Z → ℝ} {ω : Z → Z → ℝ} (f : Z → S → ℝ)
    (hp : ∀ z₀, 0 ≤ p z₀) (hq : ∀ s, IsMarkovMatrix (q s)) (hω : ∀ z z', 0 ≤ ω z z') :
    0 ≤ scheduleAveragedDenoisedLoss π p q ω f :=
  integral_nonneg fun s ↦ denoisedDiscreteLoss_nonneg f s hp (hq s) hω

/-- Full nested-expectation form (`eq:appendix-denoised-loss-expectation`) of
`scheduleAveragedDenoisedLoss` for an arbitrary noise-schedule measure `π`. -/
theorem scheduleAveragedDenoisedLoss_eq_nested [Fintype Z] [MeasurableSpace S]
    (π : Measure S) (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ) (f : Z → S → ℝ) :
    scheduleAveragedDenoisedLoss π p q ω f =
      ∫ s : S, ∑ z₀ : Z, p z₀ * ∑ z : Z, q s z₀ z *
        ∑ z' : Z, ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z' ∂π := by
  rw [scheduleAveragedDenoisedLoss_apply]
  congr 1 with s
  exact denoisedDiscreteLoss_eq_expectation p q ω f s

/-- Specialization of `scheduleAveragedDenoisedLoss` to a finite discrete noise schedule
weighted by `w : S → ℝ` (e.g. a finite log-spaced schedule). -/
theorem scheduleAveragedDenoisedLoss_finite_eq_sum [Fintype Z] [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ) (f : Z → S → ℝ) :
    scheduleAveragedDenoisedLoss
        (Measure.count.withDensity (fun s ↦ ENNReal.ofReal (w s))) p q ω f =
      ∑ s : S, w s * denoisedDiscreteLoss p q ω f s := by
  rw [scheduleAveragedDenoisedLoss_apply,
    integral_withDensity_eq_integral_toReal_smul
      (Measurable.of_discrete) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_count]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [ENNReal.toReal_ofReal (hw s), smul_eq_mul]

end DenoisedDiscrete

section MixedSpace

variable {K : ℕ}

/-- Component mean `μ_y = (R * cos(2π y / K), R * sin(2π y / K))` on a ring of radius `R` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mixedRingMean (K : ℕ) (R : ℝ) (y : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (2 * Real.pi * (y : ℝ) / K),
    R * Real.sin (2 * Real.pi * (y : ℝ) / K)]

@[simp] lemma mixedRingMean_apply_zero (R : ℝ) (y : Fin K) :
    mixedRingMean K R y 0 = R * Real.cos (2 * Real.pi * (y : ℝ) / K) := by unfold mixedRingMean; rfl

@[simp] lemma mixedRingMean_apply_one (R : ℝ) (y : Fin K) :
    mixedRingMean K R y 1 = R * Real.sin (2 * Real.pi * (y : ℝ) / K) := by unfold mixedRingMean; rfl

/-- Every ring mean `mixedRingMean K R y` has squared Euclidean norm `R ^ 2`. -/
theorem norm_mixedRingMean_sq (R : ℝ) (y : Fin K) : ‖mixedRingMean K R y‖ ^ 2 = R ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, mixedRingMean_apply_zero, mixedRingMean_apply_one]
  set θ := 2 * Real.pi * (y : ℝ) / K
  calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
      = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Normalized discrete label prior `π_y = w_y / ∑_{j=0}^{K-1} w_j`. -/
noncomputable def normalizedLabelPrior (w : Fin K → ℝ) (y : Fin K) : ℝ := w y / ∑ j, w j

@[simp] lemma normalizedLabelPrior_apply (w : Fin K → ℝ) (y : Fin K) :
    normalizedLabelPrior w y = w y / ∑ j, w j := by unfold normalizedLabelPrior; rfl

/-- When all unnormalized weights `w_j` are strictly positive, `normalizedLabelPrior w y > 0`. -/
theorem normalizedLabelPrior_pos {w : Fin K → ℝ} (hw : ∀ j, 0 < w j) (y : Fin K) :
    0 < normalizedLabelPrior w y :=
  div_pos (hw y) (Finset.sum_pos (fun j _ ↦ hw j) ⟨y, Finset.mem_univ y⟩)

/-- Whenever `∑ j, w j ≠ 0`, the normalized label prior sums to `1`. -/
theorem sum_normalizedLabelPrior_eq_one {w : Fin K → ℝ} (hw : ∑ j, w j ≠ 0) :
    ∑ y, normalizedLabelPrior w y = 1 := by
  simp only [normalizedLabelPrior_apply, ← Finset.sum_div, div_self hw]

/-- Joint density `p(x, y) = π_y * N(x; μ_y, σ^2 I_2)` on `EuclideanSpace ℝ (Fin 2) × Fin K`. -/
noncomputable def mixedJointDensity (π : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  π z.2 * ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z.1 - μ z.2‖ ^ 2 / (2 * σ ^ 2)))

@[simp] lemma mixedJointDensity_apply (π : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointDensity π μ σ z =
      π z.2 * ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z.1 - μ z.2‖ ^ 2 / (2 * σ ^ 2))) := by
  unfold mixedJointDensity; rfl

/-- For `σ > 0` and strictly positive label weights `π y > 0`, `mixedJointDensity` is strictly
positive everywhere. -/
theorem mixedJointDensity_pos {π : Fin K → ℝ} (μ : Fin K → EuclideanSpace ℝ (Fin 2)) {σ : ℝ}
    (hσ : 0 < σ) (hπ : ∀ y, 0 < π y) (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    0 < mixedJointDensity π μ σ z := by
  rw [mixedJointDensity_apply]
  have hnorm : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (hπ z.2) (mul_pos (inv_pos.mpr hnorm) (Real.exp_pos _))

private lemma gaussian2D_eq_prod_coord {σ : ℝ} (u : Fin 2 → ℝ) :
    Real.exp (-‖WithLp.toLp 2 u‖ ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-(2 * σ ^ 2)⁻¹ * (u 0) ^ 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * (u 1) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, ← Real.exp_add]; congr 1; ring

private lemma integrable_gaussian2D (m : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2))) volume := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h1d := integrable_exp_neg_mul_sq hb
  have hfin2 : Integrable (fun u : Fin 2 → ℝ ↦
      Real.exp (-‖WithLp.toLp 2 u‖ ^ 2 / (2 * σ ^ 2))) volume := by
    refine ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding |>.mpr (h1d.mul_prod h1d)).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simpa using (gaussian2D_eq_prod_coord u).symm
  have hl2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) volume :=
    ((PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)))
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mp hfin2
  exact (hl2.comp_sub_right m).const_mul _

private lemma integral_gaussian2D (m : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2)) = 1 := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦
    Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) m,
    ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  simp only [gaussian2D_eq_prod_coord]
  have hfin := (volume_preserving_finTwoArrow ℝ).integral_comp' (fun p : ℝ × ℝ ↦
    Real.exp (-(2 * σ ^ 2)⁻¹ * p.1 ^ 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * p.2 ^ 2))
  simp only [MeasurableEquiv.finTwoArrow_apply] at hfin
  rw [hfin, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * y ^ 2)),
    integral_gaussian ((2 * σ ^ 2)⁻¹), div_inv_eq_mul, Real.mul_self_sqrt (by positivity)]
  have hne : 2 * Real.pi * σ ^ 2 ≠ 0 := by positivity
  have heq : (2 * Real.pi * σ ^ 2)⁻¹ * (Real.pi * (2 * σ ^ 2)) =
      (2 * Real.pi * σ ^ 2)⁻¹ * (2 * Real.pi * σ ^ 2) := by ring
  rw [heq, inv_mul_cancel₀ hne]

theorem measurable_mixedJointDensity (π : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    (σ : ℝ) : Measurable (mixedJointDensity π μ σ) := by
  unfold mixedJointDensity
  fun_prop

theorem integrable_mixedJointDensity (π : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (mixedJointDensity π μ σ)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) := by
  rw [integrable_prod_iff' (measurable_mixedJointDensity π μ σ).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y ↦ (integrable_gaussian2D (μ y) hσ).const_mul (π y),
    Integrable.of_finite⟩

/-- With respect to `(volume : Measure (EuclideanSpace ℝ (Fin 2))).prod Measure.count`, the joint
density `mixedJointDensity π μ σ` integrates to `1` whenever `σ > 0` and `∑ y, π y = 1`. -/
theorem mixedJointDensity_integral_eq_one {π : Fin K → ℝ} (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    {σ : ℝ} (hσ : 0 < σ) (hπ : ∑ y, π y = 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2) × Fin K, mixedJointDensity π μ σ z
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) =
      1 := by
  have hint := integrable_mixedJointDensity π μ hσ
  rw [integral_prod_symm _ hint]
  simp only [integral_count, mixedJointDensity_apply, integral_const_mul,
    integral_gaussian2D _ hσ, mul_one, hπ]

/-- Deterministic mixed-space perturbation `(x, y) ↦ (x - (2 * ε) • u, y + δ)` combining a
continuous shift `-2 ε u` and a cyclic discrete shift `(y + δ) mod K`. -/
def mixedJointShift (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K)
    (u : EuclideanSpace ℝ (Fin 2)) (δ : Fin K) : EuclideanSpace ℝ (Fin 2) × Fin K :=
  (z.1 - (2 * ε) • u, z.2 + δ)

@[simp] lemma mixedJointShift_apply (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K)
    (u : EuclideanSpace ℝ (Fin 2)) (δ : Fin K) :
    mixedJointShift ε z u δ = (z.1 - (2 * ε) • u, z.2 + δ) := by unfold mixedJointShift; rfl

/-- Auxiliary symmetric Gaussian-smoothed joint comparison density on
`EuclideanSpace ℝ (Fin 2) × Fin K`, coupling a 2D Gaussian continuous density `𝒩(x, (2ε)² I₂)`
with a uniform nonzero cyclic label shift (an absolutely continuous counterpart to the singular
`𝕊¹ × {1, ..., K - 1}` Markov kernel `mixedJointComparisonKernel` of `eq:app-mixed-joint-kernel`).
-/
noncomputable def mixedJointShiftKernel (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  ((2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) *
    (if z'.2 ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0)

@[simp] lemma mixedJointShiftKernel_apply (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointShiftKernel ε z z' =
      ((2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) *
        (if z'.2 ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0) := by unfold mixedJointShiftKernel; rfl

/-- For `1 ≤ K`, the mixed joint shift kernel is everywhere non-negative. -/
theorem mixedJointShiftKernel_nonneg (hK : 1 ≤ K) (ε : ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) : 0 ≤ mixedJointShiftKernel ε z z' := by
  rw [mixedJointShiftKernel_apply]
  have h1 : 0 ≤ (2 * Real.pi * (2 * ε) ^ 2)⁻¹ *
      Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2)) := by positivity
  have h2 : 0 ≤ if z'.2 ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (sub_nonneg.mpr (Nat.one_le_cast.mpr hK))
    · exact le_rfl
  exact mul_nonneg h1 h2

/-- The mixed joint shift kernel is symmetric in `(z, z')`. -/
theorem mixedJointShiftKernel_symm (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointShiftKernel ε z' z = mixedJointShiftKernel ε z z' := by
  simp only [mixedJointShiftKernel_apply, norm_sub_rev, ne_comm]

/-- For `ε > 0` and `2 ≤ K`, `mixedJointShiftKernel ε z` integrates to `1` over `z'` against
`volume.prod Measure.count`. -/
theorem mixedJointShiftKernel_integral_eq_one (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    ∫ z' : EuclideanSpace ℝ (Fin 2) × Fin K, mixedJointShiftKernel ε z z'
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) =
      1 := by
  have h2ε : 0 < 2 * ε := by positivity
  have hnorm_symm : ∀ x' : EuclideanSpace ℝ (Fin 2), ‖z.1 - x'‖ = ‖x' - z.1‖ :=
    fun x' ↦ norm_sub_rev z.1 x'
  have haesm : AEStronglyMeasurable (fun z' : EuclideanSpace ℝ (Fin 2) × Fin K ↦
      mixedJointShiftKernel ε z z')
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) := by
    unfold mixedJointShiftKernel
    have hm1 : Measurable (fun z' : EuclideanSpace ℝ (Fin 2) × Fin K ↦
        (2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) := by
      fun_prop
    exact (hm1.mul ((Measurable.of_discrete (f := fun y' : Fin K ↦
      if y' ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0)).comp measurable_snd)).aestronglyMeasurable
  have hslice : ∀ y' : Fin K, Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦
      mixedJointShiftKernel ε z (x', y')) volume := fun y' ↦
    ((integrable_gaussian2D z.1 h2ε).mul_const
      (if y' ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0)).congr
      (Filter.Eventually.of_forall fun x' ↦ by simp [mixedJointShiftKernel_apply, hnorm_symm])
  have hint : Integrable (fun z' : EuclideanSpace ℝ (Fin 2) × Fin K ↦
      mixedJointShiftKernel ε z z')
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) := by
    rw [integrable_prod_iff' haesm]
    exact ⟨Filter.Eventually.of_forall hslice, Integrable.of_finite⟩
  rw [integral_prod_symm _ hint]
  simp only [integral_count, mixedJointShiftKernel_apply, hnorm_symm]
  have hterm : ∀ y : Fin K, ∫ x : EuclideanSpace ℝ (Fin 2),
      ((2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖x - z.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) *
        (if y ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0) =
      if y ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0 := fun y ↦ by
    rw [integral_mul_const, integral_gaussian2D z.1 h2ε, one_mul]
  simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hcard : (Finset.univ.filter (fun y' : Fin K ↦ y' ≠ z.2)).card = K - 1 := by
    have hfilt : Finset.univ.filter (fun y' : Fin K ↦ y' ≠ z.2) = Finset.univ.erase z.2 := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z.2), Finset.card_univ, Fintype.card_fin]
  have hne : (K : ℝ) - 1 ≠ 0 := by have hK2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK; linarith
  rw [hcard, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hK), Nat.cast_one, mul_inv_cancel₀ hne]

private lemma measurable_mixedJointShift_snd (K : ℕ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K ↦
      mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2) := by
  simp only [mixedJointShift_apply]
  exact Measurable.prodMk (by fun_prop) (measurable_const.add measurable_snd)

private lemma measurable_mixedJointShift_pair (K : ℕ) (ε : ℝ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin 2) × Fin K) ×
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K) ↦
      (q.1, mixedJointShift ε q.1 (q.2.1 : EuclideanSpace ℝ (Fin 2)) q.2.2)) := by
  simp only [mixedJointShift_apply]
  exact Measurable.prodMk measurable_fst (Measurable.prodMk (by fun_prop)
    ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)))

private lemma measurable_tanh_mixed : Measurable Real.tanh := by
  have h : Real.tanh = fun x ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  rw [h]
  exact (Real.measurable_exp.sub (Real.measurable_exp.comp measurable_neg)).div
    (Real.measurable_exp.add (Real.measurable_exp.comp measurable_neg))

/-- Uniform probability measure on nonzero label shifts `{δ : Fin K | δ.val ≠ 0}`
(`eq:app-mixed-joint-kernel`). -/
noncomputable def nonzeroLabelShiftMeasure (K : ℕ) : Measure (Fin K) :=
  ENNReal.ofReal (((K : ℝ) - 1)⁻¹) • (Measure.count.restrict {δ : Fin K | δ.val ≠ 0})

lemma nonzeroLabelShiftMeasure_def (K : ℕ) :
    nonzeroLabelShiftMeasure K =
      ENNReal.ofReal (((K : ℝ) - 1)⁻¹) • (Measure.count.restrict {δ : Fin K | δ.val ≠ 0}) := by
  unfold nonzeroLabelShiftMeasure; rfl

private instance isFiniteMeasure_nonzeroLabelShiftMeasure (K : ℕ) :
    IsFiniteMeasure (nonzeroLabelShiftMeasure K) := by
  refine ⟨?_⟩
  rw [nonzeroLabelShiftMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- For `2 ≤ K`, `nonzeroLabelShiftMeasure K` is a probability measure on `Fin K`. -/
instance isProbabilityMeasure_nonzeroLabelShiftMeasure [hK : Fact (2 ≤ K)] :
    IsProbabilityMeasure (nonzeroLabelShiftMeasure K) := by
  have : NeZero K := ⟨by have := hK.out; omega⟩
  refine ⟨?_⟩
  have hK2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK.out
  have hpos : 0 < (K : ℝ) - 1 := by linarith
  have hcard : (Finset.univ.filter (fun δ : Fin K ↦ δ.val ≠ 0)).card = K - 1 := by
    have hfilt : Finset.univ.filter (fun δ : Fin K ↦ δ.val ≠ 0) =
        Finset.univ.erase (0 : Fin K) := by
      ext δ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        ne_eq, Fin.ext_iff, Fin.val_zero]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [nonzeroLabelShiftMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hcnt : (Measure.count : Measure (Fin K)) {δ : Fin K | δ.val ≠ 0} = (K - 1 : ℕ) := by
    have hset : {δ : Fin K | δ.val ≠ 0} = ↑(Finset.univ.filter (fun δ : Fin K ↦ δ.val ≠ 0)) := by
      ext δ; simp
    rw [hset, Measure.count_apply_finset, hcard]
  rw [hcnt, ← ENNReal.ofReal_natCast,
    Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hK.out), Nat.cast_one,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Negation `δ ↦ -δ` preserves `nonzeroLabelShiftMeasure K`. -/
theorem nonzeroLabelShiftMeasure_map_neg (K : ℕ) :
    Measure.map (Neg.neg : Fin K → Fin K) (nonzeroLabelShiftMeasure K) =
      nonzeroLabelShiftMeasure K := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · refine Measure.ext fun s _ ↦ ?_
    have h1 : (Neg.neg : Fin 0 → Fin 0) ⁻¹' s = s := Subsingleton.elim _ _
    rw [Measure.map_apply measurable_neg MeasurableSet.of_discrete, h1]
  have : NeZero K := ⟨hKpos.ne'⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, nonzeroLabelShiftMeasure_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  congr 1
  have hneg0 : ∀ δ : Fin K, (-δ).val ≠ 0 ↔ δ.val ≠ 0 := by
    intro δ
    constructor <;> intro h h0
    · apply h
      have h1 : δ = 0 := Fin.ext h0
      simp [h1]
    · apply h
      have h1 : -δ = 0 := Fin.ext h0
      simp [neg_eq_zero.mp h1]
  have h1 : (Neg.neg ⁻¹' s) ∩ {δ : Fin K | δ.val ≠ 0} =
      ↑(Finset.univ.filter (fun δ : Fin K ↦ -δ ∈ s ∧ δ.val ≠ 0)) := by
    ext δ; simp
  have h2 : s ∩ {δ : Fin K | δ.val ≠ 0} =
      ↑(Finset.univ.filter (fun δ : Fin K ↦ δ ∈ s ∧ δ.val ≠ 0)) := by
    ext δ; simp
  have hcard : (Finset.univ.filter (fun δ : Fin K ↦ -δ ∈ s ∧ δ.val ≠ 0)).card =
      (Finset.univ.filter (fun δ : Fin K ↦ δ ∈ s ∧ δ.val ≠ 0)).card := by
    refine Finset.card_bij (fun δ _ ↦ -δ) ?_ ?_ ?_
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      exact ⟨hδ.1, (hneg0 δ).mpr hδ.2⟩
    · intro δ₁ _ δ₂ _ h
      exact neg_inj.mp h
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
      refine ⟨-δ, ?_, neg_neg δ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
      exact ⟨hδ.1, (hneg0 δ).mpr hδ.2⟩
  rw [h1, h2, Measure.count_apply_finset, Measure.count_apply_finset, hcard]

/-- Joint perturbation distribution `Unif(𝕊¹) × Unif({1, ..., K - 1})` for the mixed
continuous-discrete comparison kernel (`eq:app-mixed-joint-kernel`). -/
noncomputable def mixedJointPerturbationMeasure (K : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K) :=
  (sphericalUniformMeasure 2).prod (nonzeroLabelShiftMeasure K)

lemma mixedJointPerturbationMeasure_def (K : ℕ) :
    mixedJointPerturbationMeasure K =
      (sphericalUniformMeasure 2).prod (nonzeroLabelShiftMeasure K) := by
  unfold mixedJointPerturbationMeasure; rfl

private instance isFiniteMeasure_mixedJointPerturbationMeasure (K : ℕ) :
    IsFiniteMeasure (mixedJointPerturbationMeasure K) := by
  rw [mixedJointPerturbationMeasure_def]
  infer_instance

private instance isProbabilityMeasure_mixedJointPerturbationMeasure [hK : Fact (2 ≤ K)] :
    IsProbabilityMeasure (mixedJointPerturbationMeasure K) := by
  rw [mixedJointPerturbationMeasure_def]
  infer_instance

/-- Singular mixed comparison kernel mapping `z = (x, y)` to the distribution of
`mixedJointShift ε z u δ = (x - 2ε u, y + δ)` with `u ~ Unif(𝕊¹)` and
`δ ~ Unif({1, ..., K - 1})` (`eq:app-mixed-joint-kernel`). -/
noncomputable def mixedJointComparisonKernel (K : ℕ) (ε : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2) × Fin K)
      (EuclideanSpace ℝ (Fin 2) × Fin K) where
  toFun z := (mixedJointPerturbationMeasure K).map
    (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K ↦
      mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm_snd : Measurable (fun q : (EuclideanSpace ℝ (Fin 2) × Fin K) ×
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K) ↦
        mixedJointShift ε q.1 (q.2.1 : EuclideanSpace ℝ (Fin 2)) q.2.2) :=
      measurable_snd.comp (measurable_mixedJointShift_pair K ε)
    have hmeas : Measurable (fun q : (EuclideanSpace ℝ (Fin 2) × Fin K) ×
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K) ↦
        ((fun r : (EuclideanSpace ℝ (Fin 2) × Fin K) ×
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K) ↦
          mixedJointShift ε r.1 (r.2.1 : EuclideanSpace ℝ (Fin 2)) r.2.2) ⁻¹' s).indicator
          (fun _ ↦ (1 : ENNReal)) q) :=
      Measurable.indicator measurable_const (hm_snd hs)
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) × Fin K ↦
        ((mixedJointPerturbationMeasure K).map
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K ↦
            mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2)) s) =
        fun z ↦ ∫⁻ p, ((fun r : (EuclideanSpace ℝ (Fin 2) × Fin K) ×
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K) ↦
          mixedJointShift ε r.1 (r.2.1 : EuclideanSpace ℝ (Fin 2)) r.2.2) ⁻¹' s).indicator
          (fun _ ↦ (1 : ENNReal)) (z, p) ∂(mixedJointPerturbationMeasure K) := by
      ext z
      have hp := measurable_mixedJointShift_snd K ε z
      rw [Measure.map_apply hp hs, ← lintegral_indicator_one (hp hs)]
      rfl
    rw [hfn]
    exact hmeas.lintegral_prod_right'

lemma mixedJointComparisonKernel_apply (K : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointComparisonKernel K ε z =
      (mixedJointPerturbationMeasure K).map
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K ↦
          mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2) := by
  unfold mixedJointComparisonKernel; rfl

instance isMarkovKernel_mixedJointComparisonKernel [hK : Fact (2 ≤ K)] (ε : ℝ) :
    ProbabilityTheory.IsMarkovKernel (mixedJointComparisonKernel K ε) where
  isProbabilityMeasure z := by
    rw [mixedJointComparisonKernel_apply]
    have hp := measurable_mixedJointShift_snd K ε z
    exact ⟨by rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Singular comparison measure `(volume.prod Measure.count) ⊗ₘ mixedJointComparisonKernel K ε` on
`(ℝ² × Fin K) × (ℝ² × Fin K)`. -/
noncomputable def mixedJointComparisonMeasure (K : ℕ) (ε : ℝ) :
    Measure ((EuclideanSpace ℝ (Fin 2) × Fin K) × (EuclideanSpace ℝ (Fin 2) × Fin K)) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) ⊗ₘ
    mixedJointComparisonKernel K ε

private lemma mixedJointComparisonMeasure_apply (K : ℕ) (ε : ℝ) (hK : 2 ≤ K)
    {t : Set ((EuclideanSpace ℝ (Fin 2) × Fin K) × (EuclideanSpace ℝ (Fin 2) × Fin K))}
    (ht : MeasurableSet t) :
    mixedJointComparisonMeasure K ε t =
      ∫⁻ z : EuclideanSpace ℝ (Fin 2) × Fin K,
        ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K,
          t.indicator (fun _ ↦ (1 : ENNReal))
            (z, mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2)
            ∂(mixedJointPerturbationMeasure K)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
            (Measure.count : Measure (Fin K))) := by
  have : Fact (2 ≤ K) := ⟨hK⟩
  rw [mixedJointComparisonMeasure, Measure.compProd_apply ht]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hp := measurable_mixedJointShift_snd K ε z
  rw [mixedJointComparisonKernel_apply, Measure.map_apply hp (measurable_prodMk_left ht),
    ← lintegral_indicator_one (hp (measurable_prodMk_left ht))]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases h : (z, (z.1 - (2 * ε) • (p.1 : EuclideanSpace ℝ (Fin 2)), z.2 + p.2)) ∈ t <;>
    simp [mixedJointShift_apply, h]

/-- The singular mixed-space comparison measure `mixedJointComparisonMeasure K ε` is invariant
under swapping `(z, z')`. -/
theorem mixedJointComparisonMeasure_measurePreserving_swap (hK : 2 ≤ K) (ε : ℝ) :
    MeasurePreserving Prod.swap
      (mixedJointComparisonMeasure K ε) (mixedJointComparisonMeasure K ε) := by
  classical
  have : Fact (2 ≤ K) := ⟨hK⟩
  have : NeZero K := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin 2)
  let S := Metric.sphere (0 : E) 1
  let ν : Measure (E × Fin K) := (volume : Measure E).prod (Measure.count : Measure (Fin K))
  refine ⟨measurable_swap, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_swap hs]
  have hm_pair := measurable_mixedJointShift_pair K ε
  have hmeas_swap : Measurable (fun q : (E × Fin K) × (S × Fin K) ↦
      (Prod.swap ⁻¹' s).indicator (fun _ ↦ (1 : ENNReal))
        (q.1, mixedJointShift ε q.1 (q.2.1 : E) q.2.2)) :=
    measurable_const.indicator (hm_pair (measurable_swap hs))
  have hswap1 : mixedJointComparisonMeasure K ε (Prod.swap ⁻¹' s) =
      ∫⁻ p : S × Fin K, ∫⁻ z : E × Fin K, s.indicator (fun _ ↦ (1 : ENNReal))
        (mixedJointShift ε z (p.1 : E) p.2, z) ∂ν ∂(mixedJointPerturbationMeasure K) := by
    rw [mixedJointComparisonMeasure_apply K ε hK (measurable_swap hs),
      lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases h : ((z.1 - (2 * ε) • (p.1 : E), z.2 + p.2), z) ∈ s <;>
      simp [mixedJointShift_apply, h]
  have hshift_mp : ∀ (u : S) (δ : Fin K),
      MeasurePreserving (fun z : E × Fin K ↦ mixedJointShift ε z (u : E) δ) ν ν := by
    intro u δ
    have mp1 : MeasurePreserving (fun x : E ↦ x - (2 * ε) • (u : E)) volume volume :=
      measurePreserving_sub_right volume ((2 * ε) • (u : E))
    have mp2 : MeasurePreserving (fun y : Fin K ↦ y + δ) Measure.count Measure.count := by
      refine ⟨measurable_add_const δ, Measure.ext fun t _ ↦ ?_⟩
      rw [Measure.map_apply (measurable_add_const δ) MeasurableSet.of_discrete]
      have hcard : (Finset.univ.filter (fun y : Fin K ↦ y + δ ∈ t)).card =
          (Finset.univ.filter (fun y : Fin K ↦ y ∈ t)).card := by
        refine Finset.card_bij (fun y _ ↦ y + δ) (fun y hy ↦ by simp_all)
          (fun y₁ _ y₂ _ h ↦ add_right_cancel h) (fun y hy ↦ ⟨y - δ, by simp_all⟩)
      have h1 : (fun y : Fin K ↦ y + δ) ⁻¹' t =
          ↑(Finset.univ.filter (fun y : Fin K ↦ y + δ ∈ t)) := by ext y; simp
      have h2 : t = ↑(Finset.univ.filter (fun y : Fin K ↦ y ∈ t)) := by ext y; simp
      rw [h1, Measure.count_apply_finset, hcard, ← Measure.count_apply_finset, ← h2]
    exact mp1.prod mp2
  have htrans : ∀ p : S × Fin K,
      (∫⁻ z : E × Fin K, s.indicator (fun _ ↦ (1 : ENNReal))
        (mixedJointShift ε z (p.1 : E) p.2, z) ∂ν) =
      ∫⁻ z' : E × Fin K, s.indicator (fun _ ↦ (1 : ENNReal))
        (z', (z'.1 + (2 * ε) • (p.1 : E), z'.2 - p.2)) ∂ν := by
    intro p
    have hcomp := (hshift_mp p.1 p.2).lintegral_comp
      (f := fun z' : E × Fin K ↦ s.indicator (fun _ ↦ (1 : ENNReal))
        (z', (z'.1 + (2 * ε) • (p.1 : E), z'.2 - p.2)))
      (Measurable.indicator measurable_const (Measurable.prodMk measurable_id
        (Measurable.prodMk (continuous_fst.add continuous_const).measurable
          (measurable_snd.sub measurable_const)) hs))
    refine Eq.trans ?_ hcomp
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [mixedJointShift_apply]
  let negP : S × Fin K → S × Fin K := fun p ↦
    (⟨-(p.1 : E), mem_sphere_zero_iff_norm.mpr
      (by rw [norm_neg, mem_sphere_zero_iff_norm.mp p.1.2])⟩, -p.2)
  have hnegP_map : Measure.map negP (mixedJointPerturbationMeasure K) =
      mixedJointPerturbationMeasure K := by
    let negS : S → S := fun u ↦
      ⟨-(u : E), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩
    have h1 : MeasurePreserving negS (sphericalUniformMeasure 2) (sphericalUniformMeasure 2) :=
      ⟨by fun_prop, sphericalUniformMeasure_map_neg 2⟩
    have h2 : MeasurePreserving (Neg.neg : Fin K → Fin K)
        (nonzeroLabelShiftMeasure K) (nonzeroLabelShiftMeasure K) :=
      ⟨measurable_neg, nonzeroLabelShiftMeasure_map_neg K⟩
    exact (h1.prod h2).map_eq
  have hneg_step :
      (∫⁻ p : S × Fin K, ∫⁻ z' : E × Fin K, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', (z'.1 + (2 * ε) • (p.1 : E), z'.2 - p.2)) ∂ν ∂(mixedJointPerturbationMeasure K)) =
        ∫⁻ p : S × Fin K, ∫⁻ z' : E × Fin K, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', mixedJointShift ε z' (p.1 : E) p.2) ∂ν ∂(mixedJointPerturbationMeasure K) := by
    have hneg_meas : Measurable negP := by
      dsimp only [negP]
      exact Measurable.prodMk (by fun_prop) (measurable_neg.comp measurable_snd)
    have hbody_meas : Measurable (fun p : S × Fin K ↦
        ∫⁻ z' : E × Fin K, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', mixedJointShift ε z' (p.1 : E) p.2) ∂ν) := by
      have hm : Measurable (fun q : (S × Fin K) × (E × Fin K) ↦
          s.indicator (fun _ ↦ (1 : ENNReal))
            (q.2, mixedJointShift ε q.2 (q.1.1 : E) q.1.2)) := by
        simp only [mixedJointShift_apply]
        exact measurable_const.indicator ((Measurable.prodMk measurable_snd
          (Measurable.prodMk (by fun_prop)
            ((measurable_snd.comp measurable_snd).add
              (measurable_snd.comp measurable_fst)))) hs)
      exact hm.lintegral_prod_right'
    have hmap_eq := lintegral_map hbody_meas hneg_meas (μ := mixedJointPerturbationMeasure K)
    rw [hnegP_map] at hmap_eq
    refine (lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans hmap_eq.symm
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
    have hpt : (z'.1 + (2 * ε) • (p.1 : E), z'.2 - p.2) =
        mixedJointShift ε z' (negP p).1 (negP p).2 := by
      simp [negP, mixedJointShift_apply, smul_neg, sub_eq_add_neg]
    dsimp only
    rw [hpt]
  have hmeas_orig : Measurable (fun q : (E × Fin K) × (S × Fin K) ↦
      s.indicator (fun _ ↦ (1 : ENNReal))
        (q.1, mixedJointShift ε q.1 (q.2.1 : E) q.2.2)) :=
    measurable_const.indicator (hm_pair hs)
  rw [hswap1]
  simp_rw [htrans]
  rw [hneg_step, ← lintegral_lintegral_swap hmeas_orig.aemeasurable,
    mixedJointComparisonMeasure_apply K ε hK hs]

/-- Inner expectation
`𝔼_{u ~ Unif(𝕊¹), δ ~ Unif({1, ..., K - 1})}[ctemPointwiseLoss f z (x - 2ε u, y + δ)]`. -/
noncomputable def mixedInnerExpectation (K : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K,
    ctemPointwiseLoss f z (mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2)
      ∂(mixedJointPerturbationMeasure K)

lemma mixedInnerExpectation_def (K : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ) :
    mixedInnerExpectation K ε f = fun z ↦
      ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin K,
        ctemPointwiseLoss f z (mixedJointShift ε z (p.1 : EuclideanSpace ℝ (Fin 2)) p.2)
          ∂(mixedJointPerturbationMeasure K) := by
  unfold mixedInnerExpectation; rfl

/-- Explicit sum-over-labels-and-sphere representation of `mixedInnerExpectation`
(`eq:app-mixed-joint-kernel`). -/
theorem mixedInnerExpectation_eq_sum [NeZero K] (hK : 2 ≤ K) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ} (hf : Measurable f)
    (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedInnerExpectation K ε f z =
      ((K : ℝ) - 1)⁻¹ * ∑ δ : Fin K, if δ ≠ 0 then
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ctemPointwiseLoss f z (mixedJointShift ε z (u : EuclideanSpace ℝ (Fin 2)) δ)
            ∂(sphericalUniformMeasure 2)
      else 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S := Metric.sphere (0 : E) 1
  have hmeas_g : Measurable (fun p : S × Fin K ↦
      ctemPointwiseLoss f z (mixedJointShift ε z (p.1 : E) p.2)) := by
    have hp := measurable_mixedJointShift_snd K ε z
    have hloss : Measurable (fun z' : E × Fin K ↦ ctemPointwiseLoss f z z') := by
      simp only [ctemPointwiseLoss_apply, modelTransform_apply]
      exact ((measurable_tanh_mixed.comp ((measurable_const.sub hf).div_const 2)).sub
        measurable_const).pow_const 2
    exact hloss.comp hp
  have hint_g : Integrable (fun p : S × Fin K ↦
      ctemPointwiseLoss f z (mixedJointShift ε z (p.1 : E) p.2))
      ((sphericalUniformMeasure 2).prod (nonzeroLabelShiftMeasure K)) := by
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (ctemPointwiseLoss_nonneg _ _ _)]
    exact ctemPointwiseLoss_le_four _ _ _
  rw [mixedInnerExpectation_def, mixedJointPerturbationMeasure_def]
  dsimp only
  rw [integral_prod_symm _ hint_g, nonzeroLabelShiftMeasure_def, integral_smul_measure]
  have hK1 : 0 ≤ ((K : ℝ) - 1)⁻¹ := by
    have hK2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
    have hsub : 0 < (K : ℝ) - 1 := by linarith
    exact inv_nonneg.mpr hsub.le
  rw [ENNReal.toReal_ofReal hK1, smul_eq_mul]
  congr 1
  rw [← integral_indicator MeasurableSet.of_discrete, integral_count]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  by_cases hδ : δ ≠ 0
  · simp [hδ]; rfl
  · simp [hδ]

/-- Population mixed CTEM loss `L_{ε,mixed}(f)` integrated against
`(volume.prod Measure.count)`. -/
noncomputable def mixedPopulationLoss (K : ℕ) (ε : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2) × Fin K, ρ z * mixedInnerExpectation K ε f z
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K)))

lemma mixedPopulationLoss_def (K : ℕ) (ε : ℝ)
    (ρ f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ) :
    mixedPopulationLoss K ε ρ f =
      ∫ z : EuclideanSpace ℝ (Fin 2) × Fin K, ρ z * mixedInnerExpectation K ε f z
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
          (Measure.count : Measure (Fin K))) := by
  unfold mixedPopulationLoss; rfl

private lemma integrable_fst_mixedJointComparisonMeasure (hK : 2 ≤ K) (ε : ℝ)
    {ρ : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ} (hρ : Measurable ρ)
    (hint : Integrable ρ
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K)))) :
    Integrable (fun p : (EuclideanSpace ℝ (Fin 2) × Fin K) × (EuclideanSpace ℝ (Fin 2) × Fin K) ↦
        ρ p.1) (mixedJointComparisonMeasure K ε) := by
  have : Fact (2 ≤ K) := ⟨hK⟩
  rw [mixedJointComparisonMeasure]
  refine (Measure.integrable_compProd_iff (f := fun p : (EuclideanSpace ℝ (Fin 2) × Fin K) ×
      (EuclideanSpace ℝ (Fin 2) × Fin K) ↦ ρ p.1)
      (hρ.comp measurable_fst).aestronglyMeasurable).mpr ?_
  refine ⟨Filter.Eventually.of_forall fun z ↦ integrable_const (ρ z), ?_⟩
  simpa [integral_const, measureReal_def, measure_univ, smul_eq_mul] using hint.norm

/-- `mixedPopulationLoss` coincides with `sampleObjectiveOn` against the singular mixed
comparison measure `mixedJointComparisonMeasure K ε`. -/
theorem mixedPopulationLoss_eq_sampleObjectiveOn (hK : 2 ≤ K) (ε : ℝ)
    {ρ f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ} (hρ : Measurable ρ) (hf : Measurable f)
    (hint : Integrable ρ
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K)))) :
    mixedPopulationLoss K ε ρ f =
      sampleObjectiveOn (mixedJointComparisonMeasure K ε) ρ f := by
  have : Fact (2 ≤ K) := ⟨hK⟩
  let Z := EuclideanSpace ℝ (Fin 2) × Fin K
  have hmeas_sample : Measurable (fun p : Z × Z ↦ sampleIntegrandOn ρ f p.1 p.2) := by
    simp only [sampleIntegrandOn_def, ctemPointwiseLoss_apply, modelTransform_apply]
    exact (((measurable_tanh_mixed.comp (((hf.comp measurable_fst).sub
      (hf.comp measurable_snd)).div_const 2)).sub measurable_const).pow_const 2).mul
      (hρ.comp measurable_fst)
  have hint_sample : Integrable (fun p : Z × Z ↦ sampleIntegrandOn ρ f p.1 p.2)
      (mixedJointComparisonMeasure K ε) := by
    refine Integrable.mono'
      ((integrable_fst_mixedJointComparisonMeasure hK ε hρ hint).norm.const_mul 4)
      hmeas_sample.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [sampleIntegrandOn_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (ctemPointwiseLoss_nonneg f p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (ctemPointwiseLoss_le_four f p.1 p.2) (norm_nonneg (ρ p.1))
  rw [sampleObjectiveOn_def, mixedJointComparisonMeasure, Measure.integral_compProd hint_sample,
    mixedPopulationLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [sampleIntegrandOn_apply, integral_mul_const]
  rw [mul_comm (∫ z', ctemPointwiseLoss f z z' ∂(mixedJointComparisonKernel K ε z)) (ρ z)]
  congr 1
  have hp := measurable_mixedJointShift_snd K ε z
  have hloss_meas : Measurable (fun z' : Z ↦ ctemPointwiseLoss f z z') := by
    simp only [ctemPointwiseLoss_apply, modelTransform_apply]
    exact ((measurable_tanh_mixed.comp ((measurable_const.sub hf).div_const 2)).sub
      measurable_const).pow_const 2
  rw [mixedJointComparisonKernel_apply,
    integral_map hp.aemeasurable hloss_meas.aestronglyMeasurable,
    mixedInnerExpectation_def]

/-- **Singular-measure Theorem 1 for mixed continuous-discrete CTEM** (`eq:app-mixed-joint-kernel`):
under `2 ≤ K`, measurable non-negative integrable density `ρ`, and measurable `f`, the singular
mixed oracle objective equals
`2 * mixedPopulationLoss K ε ρ f + oracleObjectiveShiftOn (mixedJointComparisonMeasure K ε) ρ`. -/
theorem mixed_ctem_objective (hK : 2 ≤ K) (ε : ℝ)
    {ρ f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ} (hρ : Measurable ρ) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hint : Integrable ρ
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K)))) :
    oracleObjectiveOn (mixedJointComparisonMeasure K ε) ρ f =
      2 * mixedPopulationLoss K ε ρ f +
        oracleObjectiveShiftOn (mixedJointComparisonMeasure K ε) ρ := by
  rw [mixedPopulationLoss_eq_sampleObjectiveOn hK ε hρ hf hint]
  exact computable_ctem_objectiveOn (mixedJointComparisonMeasure_measurePreserving_swap hK ε)
    f hρ hf hρ_nonneg (integrable_fst_mixedJointComparisonMeasure hK ε hρ hint)

/-- Minimizing the singular mixed oracle objective is equivalent to minimizing
`mixedPopulationLoss`. -/
theorem mixed_minimizer_iff (hK : 2 ≤ K) (ε : ℝ)
    {ρ f g : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ} (hρ : Measurable ρ) (hf : Measurable f)
    (hg : Measurable g) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hint : Integrable ρ
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K)))) :
    oracleObjectiveOn (mixedJointComparisonMeasure K ε) ρ f ≤
        oracleObjectiveOn (mixedJointComparisonMeasure K ε) ρ g ↔
      mixedPopulationLoss K ε ρ f ≤ mixedPopulationLoss K ε ρ g := by
  rw [mixed_ctem_objective hK ε hρ hf hρ_nonneg hint,
    mixed_ctem_objective hK ε hρ hg hρ_nonneg hint]
  constructor <;> intro h <;> linarith

/-- Mini-batch empirical CTEM loss `B⁻¹ * ∑_b (T_f(z_b, zTilde_b) - 1)^2` on the mixed
product space `EuclideanSpace ℝ (Fin 2) × Fin K` (`eq:app-mixed-loss`). -/
noncomputable def empiricalMixedLoss {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, ctemPointwiseLoss f (z b) (zTilde b)

@[simp] lemma empiricalMixedLoss_apply {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) :
    empiricalMixedLoss f z zTilde =
      (B : ℝ)⁻¹ * ∑ b : Fin B, ctemPointwiseLoss f (z b) (zTilde b) := by
  unfold empiricalMixedLoss; rfl

/-- Instantiating `empiricalMixedLoss` on the joint shifts `mixedJointShift ε (z b) (u b) (δ b)`
recovers the exact mini-batch loss (`eq:app-mixed-loss`). -/
theorem empiricalMixedLoss_of_shift {B : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K)
    (u : Fin B → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (δ : Fin B → Fin K) :
    empiricalMixedLoss f z
        (fun b ↦ mixedJointShift ε (z b) (u b : EuclideanSpace ℝ (Fin 2)) (δ b)) =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        ctemPointwiseLoss f (z b) ((z b).1 - (2 * ε) • (u b : EuclideanSpace ℝ (Fin 2)),
          (z b).2 + δ b) := by
  simp [empiricalMixedLoss_apply, mixedJointShift_apply]

/-- The empirical mixed CTEM loss is always non-negative. -/
theorem empiricalMixedLoss_nonneg {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) : 0 ≤ empiricalMixedLoss f z zTilde := by
  rw [empiricalMixedLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
    (Finset.sum_nonneg fun b _ ↦ ctemPointwiseLoss_nonneg _ _ _)

/-- The empirical mixed CTEM loss is bounded above by `4`. -/
theorem empiricalMixedLoss_le_four {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) : empiricalMixedLoss f z zTilde ≤ 4 := by
  rw [empiricalMixedLoss_apply]
  have hsum : ∑ b : Fin B, ctemPointwiseLoss f (z b) (zTilde b) ≤ (B : ℝ) * 4 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun b _ ↦
      ctemPointwiseLoss_le_four f (z b) (zTilde b)
    simpa using h1
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg B))).trans ?_
  rcases eq_or_ne (B : ℝ) 0 with h0 | hne
  · simp [h0]
  · rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end MixedSpace

end Papers.arxiv_2605_09085
