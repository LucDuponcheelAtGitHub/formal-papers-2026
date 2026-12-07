module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Ivanchenko, Rostyslav Yamnenko,
   "Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional
   reduction of multivariate-t integrals", arXiv:2610.26115v1, https://arxiv.org/abs/2610.26115v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2610_26115.Defs
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Second-Moment and Contrast Correlation Propositions (`arXiv:2610.26115`)

Formalizes the second-moment identities and contrast correlation propositions in Sections 1.1–1.2,
2.1, and 2.4 of `arXiv:2610.26115`:

* Polarization identity (`eq:polar`) and four-term contrast covariance identity (`eq:four-term`).
* Compound-symmetry covariance matrix `csMatrix` positive-semidefiniteness characterization and
  Proposition 1 (`prop:cs`).
* Sphericity contrast correlation (`prop:sphere`) and specialization to compound symmetry.
* Exact pairwise-contrast correlation (`prop:tukey`, `eq:tukey-exact`) and its disjoint,
  same-direction, opposite-direction, and identical-contrast corollaries (`eq:tukey-corr`).
* Shared treatment covariance (`prop:common`) deduced from Proposition 1 at `ρ_Y = 0`.
* Dunnett one-way unequal-sample-size correlation (`eq:rho-oneway`) and balanced specialization.
* Product-correlation (`eq:product-rep`) and equicorrelated (`eq:factor`) factor representations.
-/

namespace Papers.arxiv_2610_26115

open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators

public section

/-! ### 1. Polarization and Four-Term Covariance Identities -/

section Identities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Polarization identity for covariance (`eq:polar`):
`2 * cov[A, B; μ] = Var[A; μ] + Var[B; μ] - Var[A - B; μ]`. -/
theorem polarization_covariance {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    2 * cov[A, B; μ] = Var[A; μ] + Var[B; μ] - Var[A - B; μ] := by
  rw [variance_sub hA hB]
  ring

/-- Pointwise-difference form of the polarization identity (`eq:polar`):
`2 * cov[A, B; μ] = Var[A; μ] + Var[B; μ] - Var[fun ω ↦ A ω - B ω; μ]`. -/
theorem polarization_covariance_fun {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    2 * cov[A, B; μ] = Var[A; μ] + Var[B; μ] - Var[fun ω ↦ A ω - B ω; μ] := by
  rw [variance_fun_sub hA hB]
  ring

/-- Four-term covariance identity (`eq:four-term`) expressing twice the covariance of two
pairwise differences in terms of four pairwise difference variances. -/
theorem four_term_covariance {ι : Type*} {Y : ι → Ω → ℝ} (hY : ∀ k, MemLp (Y k) 2 μ)
    (i j a b : ι) :
    2 * cov[fun ω ↦ Y i ω - Y j ω, fun ω ↦ Y a ω - Y b ω; μ] =
      Var[fun ω ↦ Y i ω - Y b ω; μ] + Var[fun ω ↦ Y j ω - Y a ω; μ] -
        Var[fun ω ↦ Y i ω - Y a ω; μ] - Var[fun ω ↦ Y j ω - Y b ω; μ] := by
  rw [covariance_fun_sub_fun_sub (hY i) (hY j) (hY a) (hY b),
    variance_fun_sub (hY i) (hY b), variance_fun_sub (hY j) (hY a),
    variance_fun_sub (hY i) (hY a), variance_fun_sub (hY j) (hY b)]
  ring

end Identities

/-! ### 2. Compound Symmetry and Proposition 1 (`prop:cs`) -/

section CompoundSymmetry

/-- Compound-symmetry covariance matrix `Σ = τ² ((1 - ρ_Y) I_{p+1} + ρ_Y 1 1')` on
`Fin (p + 1)`. -/
@[expose]
def csMatrix (p : ℕ) (τSq ρY : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  fun i j ↦ τSq * ((if i = j then 1 - ρY else 0) + ρY)

/-- Definitional unfolding of `csMatrix`. -/
theorem csMatrix_def (p : ℕ) (τSq ρY : ℝ) :
    csMatrix p τSq ρY = fun i j ↦ τSq * ((if i = j then 1 - ρY else 0) + ρY) :=
  rfl

/-- Entry evaluation of `csMatrix`. -/
@[simp]
theorem csMatrix_apply (p : ℕ) (τSq ρY : ℝ) (i j : Fin (p + 1)) :
    csMatrix p τSq ρY i j = τSq * ((if i = j then 1 - ρY else 0) + ρY) :=
  rfl

/-- Diagonal entries of `csMatrix p τSq ρY` equal `τSq`. -/
theorem csMatrix_diag (p : ℕ) (τSq ρY : ℝ) (i : Fin (p + 1)) :
    csMatrix p τSq ρY i i = τSq := by
  simp [csMatrix]

/-- Off-diagonal entries of `csMatrix p τSq ρY` equal `ρY * τSq`. -/
theorem csMatrix_offDiag (p : ℕ) (τSq ρY : ℝ) {i j : Fin (p + 1)} (hij : i ≠ j) :
    csMatrix p τSq ρY i j = ρY * τSq := by
  simp [csMatrix, hij, mul_comm]

/-- `csMatrix p τSq ρY` is Hermitian (symmetric). -/
theorem csMatrix_isHermitian (p : ℕ) (τSq ρY : ℝ) :
    (csMatrix p τSq ρY).IsHermitian := by
  ext i j
  simp [csMatrix, eq_comm]

private lemma dotProduct_mulVec_csMatrix (p : ℕ) (τSq ρY : ℝ) (x : Fin (p + 1) → ℝ) :
    x ⬝ᵥ (csMatrix p τSq ρY *ᵥ x) =
      τSq * ((1 - ρY) * ∑ i : Fin (p + 1), x i ^ 2 + ρY * (∑ i : Fin (p + 1), x i) ^ 2) := by
  simp only [dotProduct, mulVec, csMatrix_apply]
  have hterm : ∀ i j : Fin (p + 1),
      x i * (τSq * ((if i = j then 1 - ρY else 0) + ρY) * x j) =
        τSq * ((if i = j then (1 - ρY) * x i ^ 2 else 0) + ρY * (x i * x j)) := by
    intro i j
    split_ifs with h
    · subst h
      ring
    · ring
  simp_rw [Finset.mul_sum, hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte, sq, Finset.sum_mul, Finset.mul_sum]
  ring_nf
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_fin_succ_eq_add_add {p : ℕ} {j1 : Fin (p + 1)} (hj1 : j1 ≠ 0)
    (f : Fin (p + 1) → ℝ) :
    ∑ i : Fin (p + 1), f i =
      f 0 + f j1 + ∑ i ∈ (Finset.univ.erase (0 : Fin (p + 1))).erase j1, f i := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (0 : Fin (p + 1)))]
  have hj1_mem : j1 ∈ Finset.univ.erase (0 : Fin (p + 1)) :=
    Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f hj1_mem, add_assoc]

private lemma sq_sum_fin_succ_le (p : ℕ) (x : Fin (p + 1) → ℝ) :
    (∑ i : Fin (p + 1), x i) ^ 2 ≤ ((p : ℝ) + 1) * ∑ i : Fin (p + 1), x i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (x i - x j) ^ 2 =
      2 * (((p : ℝ) + 1) * ∑ i : Fin (p + 1), x i ^ 2 - (∑ i : Fin (p + 1), x i) ^ 2) := by
    have hterm : ∀ i j : Fin (p + 1), (x i - x j) ^ 2 = x i ^ 2 - 2 * (x i * x j) + x j ^ 2 := by
      intro i j
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, sq, Finset.sum_mul, Finset.mul_sum]
    ring_nf
    simp_rw [← Finset.sum_mul]
  linarith

/-- For `1 ≤ p` and `0 < τSq`, the compound-symmetry matrix `csMatrix p τSq ρY` is positive
semidefinite if and only if `-1 / p ≤ ρY ≤ 1` (`prop:cs`). -/
theorem csMatrix_posSemidef_iff {p : ℕ} (hp : 1 ≤ p) {τSq ρY : ℝ} (hτ : 0 < τSq) :
    (csMatrix p τSq ρY).PosSemidef ↔ -1 / (p : ℝ) ≤ ρY ∧ ρY ≤ 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨csMatrix_isHermitian p τSq ρY, ?_⟩⟩
  · have h1 := hquad (fun _ ↦ 1)
    rw [star_trivial, dotProduct_mulVec_csMatrix] at h1
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_one] at h1
    have hfac : τSq * ((1 - ρY) * ((p : ℝ) + 1) + ρY * ((p : ℝ) + 1) ^ 2) =
        (τSq * ((p : ℝ) + 1)) * (1 + (p : ℝ) * ρY) := by ring
    rw [hfac] at h1
    have h0 : 0 ≤ 1 + (p : ℝ) * ρY := nonneg_of_mul_nonneg_right h1 (mul_pos hτ hp1_pos)
    rw [div_le_iff₀ hp_pos]
    linarith
  · let j1 : Fin (p + 1) := ⟨1, Nat.succ_lt_succ hp⟩
    have hj1 : j1 ≠ 0 := by simp [j1, Fin.ext_iff]
    let x : Fin (p + 1) → ℝ := fun i ↦ if i = 0 then 1 else if i = j1 then -1 else 0
    have hrest1 : ∑ i ∈ (Finset.univ.erase (0 : Fin (p + 1))).erase j1, x i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_j1 : i ≠ j1 := (Finset.mem_erase.mp hi).1
      have hi_0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x, hi_0, hi_j1]
    have hrest2 : ∑ i ∈ (Finset.univ.erase (0 : Fin (p + 1))).erase j1, x i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_j1 : i ≠ j1 := (Finset.mem_erase.mp hi).1
      have hi_0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x, hi_0, hi_j1]
    have hsum : ∑ i : Fin (p + 1), x i = 0 := by
      rw [sum_fin_succ_eq_add_add hj1 x, hrest1]
      simp [x, hj1]
    have hsq : ∑ i : Fin (p + 1), x i ^ 2 = 2 := by
      rw [sum_fin_succ_eq_add_add hj1 (fun i ↦ x i ^ 2), hrest2]
      simp [x, hj1]
      norm_num
    have h2 := hquad x
    rw [star_trivial, dotProduct_mulVec_csMatrix, hsum, hsq] at h2
    have hfac : τSq * ((1 - ρY) * 2 + ρY * 0 ^ 2) = (2 * τSq) * (1 - ρY) := by ring
    rw [hfac] at h2
    have h0 : 0 ≤ 1 - ρY := nonneg_of_mul_nonneg_right h2 (by positivity)
    linarith
  · intro x
    rw [star_trivial, dotProduct_mulVec_csMatrix]
    refine mul_nonneg hτ.le ?_
    have hsumsq_nonneg : 0 ≤ ∑ i : Fin (p + 1), x i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    rcases le_or_gt 0 ρY with hρ_nonneg | hρ_neg
    · have h1 : 0 ≤ (1 - ρY) * ∑ i : Fin (p + 1), x i ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hhi) hsumsq_nonneg
      have h2 : 0 ≤ ρY * (∑ i : Fin (p + 1), x i) ^ 2 :=
        mul_nonneg hρ_nonneg (sq_nonneg _)
      linarith
    · have hcs := sq_sum_fin_succ_le p x
      have hmul : ρY * (((p : ℝ) + 1) * ∑ i : Fin (p + 1), x i ^ 2) ≤
          ρY * (∑ i : Fin (p + 1), x i) ^ 2 :=
        mul_le_mul_of_nonpos_left hcs hρ_neg.le
      have hcoef : 0 ≤ 1 + (p : ℝ) * ρY := by
        rw [div_le_iff₀ hp_pos] at hlo
        linarith
      have hcombine : (1 - ρY) * ∑ i : Fin (p + 1), x i ^ 2 +
          ρY * (((p : ℝ) + 1) * ∑ i : Fin (p + 1), x i ^ 2) =
          (1 + (p : ℝ) * ρY) * ∑ i : Fin (p + 1), x i ^ 2 := by ring
      linarith [mul_nonneg hcoef hsumsq_nonneg]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under compound symmetry, every distinct pairwise difference `Y i - Y j` has variance
`2 * τSq * (1 - ρY)` (`prop:cs`). -/
theorem cs_variance_sub {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ)
    {τSq ρY : ℝ} (hvar : ∀ i, Var[Y i; μ] = τSq)
    (hcov : ∀ i j, i ≠ j → cov[Y i, Y j; μ] = ρY * τSq) {i j : Fin (p + 1)} (hij : i ≠ j) :
    Var[fun ω ↦ Y i ω - Y j ω; μ] = 2 * τSq * (1 - ρY) := by
  rw [variance_fun_sub (hY i) (hY j), hvar i, hvar j, hcov i j hij]
  ring

/-- Under compound symmetry with `τSq > 0` and `ρY < 1`, every distinct pairwise difference has
strictly positive variance (`prop:cs`). -/
theorem cs_variance_sub_pos {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ)
    {τSq ρY : ℝ} (hτ : 0 < τSq) (hρ_hi : ρY < 1) (hvar : ∀ i, Var[Y i; μ] = τSq)
    (hcov : ∀ i j, i ≠ j → cov[Y i, Y j; μ] = ρY * τSq) {i j : Fin (p + 1)} (hij : i ≠ j) :
    0 < Var[fun ω ↦ Y i ω - Y j ω; μ] := by
  rw [cs_variance_sub hY hvar hcov hij]
  have h1 : 0 < 1 - ρY := sub_pos.mpr hρ_hi
  positivity

/-- Under compound symmetry, any two distinct control contrasts `Y i - Y 0` and `Y k - Y 0`
(`i, k ≠ 0`, `i ≠ k`) have covariance `τSq * (1 - ρY)` (`prop:cs`). -/
theorem cs_covariance_control_contrast {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {τSq ρY : ℝ} (hvar : ∀ i, Var[Y i; μ] = τSq)
    (hcov : ∀ i j, i ≠ j → cov[Y i, Y j; μ] = ρY * τSq)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    cov[fun ω ↦ Y i ω - Y 0 ω, fun ω ↦ Y k ω - Y 0 ω; μ] = τSq * (1 - ρY) := by
  rw [covariance_fun_sub_fun_sub (hY i) (hY 0) (hY k) (hY 0),
    covariance_self (hY 0).aemeasurable, hcov i k hik, hcov i 0 hi0, hcov 0 k hk0.symm, hvar 0]
  ring

/-- Under compound symmetry with `τSq > 0` and `ρY < 1`, any two distinct control contrasts
`Y i - Y 0` and `Y k - Y 0` have Pearson correlation `1 / 2` (`prop:cs`). -/
theorem cs_pearsonCorr_control_contrast {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {τSq ρY : ℝ} (hτ : 0 < τSq) (hρ_hi : ρY < 1)
    (hvar : ∀ i, Var[Y i; μ] = τSq) (hcov : ∀ i j, i ≠ j → cov[Y i, Y j; μ] = ρY * τSq)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y 0 ω) (fun ω ↦ Y k ω - Y 0 ω) μ = 1 / 2 := by
  have hv_nonneg : 0 ≤ 2 * τSq * (1 - ρY) := by
    have h1 : 0 < 1 - ρY := sub_pos.mpr hρ_hi
    positivity
  have h1m : 1 - ρY ≠ 0 := (sub_pos.mpr hρ_hi).ne'
  rw [ProbabilityTheory.pearsonCorr_def,
    cs_covariance_control_contrast hY hvar hcov hi0 hk0 hik,
    cs_variance_sub hY hvar hcov hi0, cs_variance_sub hY hvar hcov hk0,
    Real.mul_self_sqrt hv_nonneg]
  field_simp [hτ.ne', h1m]

/-- **Proposition 1 (`prop:cs`)**: Under compound symmetry with `p ≥ 1`, common variance `τSq > 0`,
and intra-class correlation `-1 / p ≤ ρY < 1`, the covariance matrix `csMatrix p τSq ρY` is
positive semidefinite, every distinct difference `Y i - Y j` has variance `2 * τSq * (1 - ρY) > 0`,
and every pair of distinct control contrasts `Y i - Y 0`, `Y k - Y 0` (`1 ≤ i ≠ k ≤ p`) has
covariance `τSq * (1 - ρY)` and correlation `1 / 2`. -/
theorem prop_cs {p : ℕ} (hp : 1 ≤ p) {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ)
    {τSq ρY : ℝ} (hτ : 0 < τSq) (hρ_lo : -1 / (p : ℝ) ≤ ρY) (hρ_hi : ρY < 1)
    (hvar : ∀ i, Var[Y i; μ] = τSq) (hcov : ∀ i j, i ≠ j → cov[Y i, Y j; μ] = ρY * τSq) :
    (csMatrix p τSq ρY).PosSemidef ∧
      (∀ i j : Fin (p + 1), i ≠ j →
        Var[fun ω ↦ Y i ω - Y j ω; μ] = 2 * τSq * (1 - ρY) ∧
          0 < Var[fun ω ↦ Y i ω - Y j ω; μ]) ∧
      (∀ i k : Fin (p + 1), i ≠ 0 → k ≠ 0 → i ≠ k →
        cov[fun ω ↦ Y i ω - Y 0 ω, fun ω ↦ Y k ω - Y 0 ω; μ] = τSq * (1 - ρY) ∧
          ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y 0 ω)
            (fun ω ↦ Y k ω - Y 0 ω) μ = 1 / 2) := by
  refine ⟨(csMatrix_posSemidef_iff hp hτ).mpr ⟨hρ_lo, hρ_hi.le⟩, ?_, ?_⟩
  · intro i j hij
    exact ⟨cs_variance_sub hY hvar hcov hij, cs_variance_sub_pos hY hτ hρ_hi hvar hcov hij⟩
  · intro i k hi0 hk0 hik
    exact ⟨cs_covariance_control_contrast hY hvar hcov hi0 hk0 hik,
      cs_pearsonCorr_control_contrast hY hτ hρ_hi hvar hcov hi0 hk0 hik⟩

end CompoundSymmetry

/-! ### 3. Sphericity and Proposition 2 (`prop:sphere`) -/

section Sphericity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Symmetry helper: if `Var[Y i - Y j; μ] = v` for all `i < j`, then it holds for all `i ≠ j`. -/
theorem sphere_of_lt {ι : Type*} [LinearOrder ι] {Y : ι → Ω → ℝ} {v : ℝ}
    (hlt : ∀ i j, i < j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v) (i j : ι) (hij : i ≠ j) :
    Var[fun ω ↦ Y i ω - Y j ω; μ] = v := by
  rcases lt_or_gt_of_ne hij with hlt' | hgt'
  · exact hlt i j hlt'
  · have hneg : (fun ω ↦ Y i ω - Y j ω) = fun ω ↦ -(Y j ω - Y i ω) := by
      ext ω
      ring
    rw [hneg, variance_fun_neg, hlt j i hgt']

omit [IsProbabilityMeasure μ] in
/-- Under sphericity, each control contrast `Y i - Y 0` (`i ≠ 0`) has variance `v`
(`prop:sphere`). -/
theorem sphere_variance_control_contrast {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ} {v : ℝ}
    (hsphere : ∀ i j : Fin (p + 1), i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i : Fin (p + 1)} (hi0 : i ≠ 0) :
    Var[fun ω ↦ Y i ω - Y 0 ω; μ] = v :=
  hsphere i 0 hi0

/-- Under sphericity, any two distinct control contrasts `Y i - Y 0` and `Y k - Y 0`
(`i, k ≠ 0`, `i ≠ k`) have covariance `v / 2` (`prop:sphere`). -/
theorem sphere_covariance_control_contrast {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ}
    (hsphere : ∀ i j : Fin (p + 1), i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    cov[fun ω ↦ Y i ω - Y 0 ω, fun ω ↦ Y k ω - Y 0 ω; μ] = v / 2 := by
  have hpol : 2 * cov[fun ω ↦ Y i ω - Y 0 ω, fun ω ↦ Y k ω - Y 0 ω; μ] =
      Var[fun ω ↦ Y i ω - Y 0 ω; μ] + Var[fun ω ↦ Y k ω - Y 0 ω; μ] -
        Var[fun ω ↦ (Y i ω - Y 0 ω) - (Y k ω - Y 0 ω); μ] :=
    polarization_covariance_fun ((hY i).sub (hY 0)) ((hY k).sub (hY 0))
  have hdiff : (fun ω ↦ (Y i ω - Y 0 ω) - (Y k ω - Y 0 ω)) = fun ω ↦ Y i ω - Y k ω := by
    ext ω
    ring
  rw [hdiff, hsphere i 0 hi0, hsphere k 0 hk0, hsphere i k hik] at hpol
  linarith

/-- Under sphericity with `v > 0`, any two distinct control contrasts `Y i - Y 0` and `Y k - Y 0`
have Pearson correlation `1 / 2` (`prop:sphere`). -/
theorem sphere_pearsonCorr_control_contrast {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : Fin (p + 1), i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y 0 ω) (fun ω ↦ Y k ω - Y 0 ω) μ = 1 / 2 := by
  rw [ProbabilityTheory.pearsonCorr_def,
    sphere_covariance_control_contrast hY hsphere hi0 hk0 hik,
    sphere_variance_control_contrast hsphere hi0,
    sphere_variance_control_contrast hsphere hk0,
    Real.mul_self_sqrt hv.le]
  field_simp [hv.ne']

/-- **Proposition 2 (`prop:sphere`)**: For `p ≥ 2` and `Y_0, ..., Y_p` with finite second moments
satisfying `Var(Y_i - Y_j) = v > 0` for every `0 ≤ i < j ≤ p`, there exist distinct control
contrasts and for all `1 ≤ i ≠ k ≤ p` (`i ≠ 0`, `k ≠ 0`, `i ≠ k`), `Var(Y_i - Y_0) = v`,
`Cov(Y_i - Y_0, Y_k - Y_0) = v / 2`, and `Corr(Y_i - Y_0, Y_k - Y_0) = 1 / 2`. -/
theorem prop_sphere {p : ℕ} (hp : 2 ≤ p) {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ)
    {v : ℝ} (hv : 0 < v)
    (hlt : ∀ i j : Fin (p + 1), i < j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v) :
    (∃ i k : Fin (p + 1), i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k) ∧
      ∀ i k : Fin (p + 1), i ≠ 0 → k ≠ 0 → i ≠ k →
        Var[fun ω ↦ Y i ω - Y 0 ω; μ] = v ∧
          cov[fun ω ↦ Y i ω - Y 0 ω, fun ω ↦ Y k ω - Y 0 ω; μ] = v / 2 ∧
          ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y 0 ω)
            (fun ω ↦ Y k ω - Y 0 ω) μ = 1 / 2 := by
  have hsphere := sphere_of_lt hlt
  refine ⟨⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [Fin.ext_iff]⟩, ?_⟩
  intro i k hi0 hk0 hik
  exact ⟨sphere_variance_control_contrast hsphere hi0,
    sphere_covariance_control_contrast hY hsphere hi0 hk0 hik,
    sphere_pearsonCorr_control_contrast hY hv hsphere hi0 hk0 hik⟩

/-- Corollary deducing Proposition 1's contrast correlation `1 / 2` from Proposition 2 with
`v = 2 * τSq * (1 - ρY)`. -/
theorem cs_pearsonCorr_of_sphere {p : ℕ} {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ)
    {τSq ρY : ℝ} (hτ : 0 < τSq) (hρ_hi : ρY < 1) (hvar : ∀ i, Var[Y i; μ] = τSq)
    (hcov : ∀ i j, i ≠ j → cov[Y i, Y j; μ] = ρY * τSq)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y 0 ω) (fun ω ↦ Y k ω - Y 0 ω) μ = 1 / 2 :=
  sphere_pearsonCorr_control_contrast hY
    (v := 2 * τSq * (1 - ρY))
    (by have h1 : 0 < 1 - ρY := sub_pos.mpr hρ_hi; positivity)
    (fun a b hab ↦ cs_variance_sub hY hvar hcov hab)
    hi0 hk0 hik

end Sphericity

/-! ### 4. Pairwise Contrasts and Proposition 3 (`prop:tukey`, `eq:tukey-exact`) -/

section TukeyContrasts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma sphere_variance_sub_eq_ite {ι : Type*} [DecidableEq ι] {Y : ι → Ω → ℝ} {v : ℝ}
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v) (u w : ι) :
    Var[fun ω ↦ Y u ω - Y w ω; μ] = v * (1 - if u = w then 1 else 0) := by
  by_cases huw : u = w
  · subst huw
    have hzero : (fun ω ↦ Y u ω - Y u ω) = (0 : Ω → ℝ) := by
      ext ω
      simp
    rw [hzero, variance_zero]
    simp
  · simp [huw, hsphere u w huw]

/-- Exact covariance between arbitrary pairwise contrasts `Y i - Y j` and `Y a - Y b` under
sphericity (`prop:tukey`). -/
theorem tukey_covariance_contrast {ι : Type*} [DecidableEq ι] {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ}
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v) (i j a b : ι) :
    cov[fun ω ↦ Y i ω - Y j ω, fun ω ↦ Y a ω - Y b ω; μ] =
      (v / 2) * ((if i = a then 1 else 0) + (if j = b then 1 else 0) -
        (if i = b then 1 else 0) - (if j = a then 1 else 0)) := by
  have h4 := four_term_covariance hY i j a b
  rw [sphere_variance_sub_eq_ite hsphere i b, sphere_variance_sub_eq_ite hsphere j a,
    sphere_variance_sub_eq_ite hsphere i a, sphere_variance_sub_eq_ite hsphere j b] at h4
  linarith

/-- **Proposition 3 (`prop:tukey`, `eq:tukey-exact`)**: Under sphericity `Var(Y_i - Y_j) = v > 0`
for `i ≠ j`, the Pearson correlation between two non-degenerate pairwise contrasts `Y_i - Y_j`
(`i ≠ j`) and `Y_a - Y_b` (`a ≠ b`) is
`(1 / 2) * (1_{i = a} + 1_{j = b} - 1_{i = b} - 1_{j = a})`. -/
theorem prop_tukey {ι : Type*} [DecidableEq ι] {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j a b : ι} (hij : i ≠ j) (hab : a ≠ b) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y a ω - Y b ω) μ =
      (1 / 2 : ℝ) * ((if i = a then 1 else 0) + (if j = b then 1 else 0) -
        (if i = b then 1 else 0) - (if j = a then 1 else 0)) := by
  rw [ProbabilityTheory.pearsonCorr_def, tukey_covariance_contrast hY hsphere i j a b,
    hsphere i j hij, hsphere a b hab, Real.mul_self_sqrt hv.le]
  field_simp [hv.ne']

/-- Corollary of Proposition 3 (`eq:tukey-corr`): disjoint pairs have correlation `0`. -/
theorem tukey_pearsonCorr_disjoint {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j a b : ι} (hij : i ≠ j) (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y a ω - Y b ω) μ = 0 := by
  classical
  rw [prop_tukey hY hv hsphere hij hab]
  simp [hia, hjb, hib, hja]

/-- Corollary of Proposition 3 (`eq:tukey-corr`): two distinct contrasts leaving the same
treatment (`Y i - Y j` and `Y i - Y b`) have correlation `1 / 2`. -/
theorem tukey_pearsonCorr_shared_left {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j b : ι} (hij : i ≠ j) (hib : i ≠ b) (hjb : j ≠ b) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y i ω - Y b ω) μ = 1 / 2 := by
  classical
  rw [prop_tukey hY hv hsphere hij hib]
  simp [hjb, hib, hij.symm]

/-- Corollary of Proposition 3 (`eq:tukey-corr`): two distinct contrasts entering the same
treatment (`Y i - Y j` and `Y a - Y j`) have correlation `1 / 2`. -/
theorem tukey_pearsonCorr_shared_right {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j a : ι} (hij : i ≠ j) (haj : a ≠ j) (hia : i ≠ a) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y a ω - Y j ω) μ = 1 / 2 := by
  classical
  rw [prop_tukey hY hv hsphere hij haj]
  simp [hia, hij, haj.symm]

/-- Corollary of Proposition 3 (`eq:tukey-corr`): contrasts passing through a shared treatment in
opposite directions (`Y i - Y j` and `Y j - Y b`) have correlation `-1 / 2`. -/
theorem tukey_pearsonCorr_opposite_left_right {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j b : ι} (hij : i ≠ j) (hjb : j ≠ b) (hib : i ≠ b) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y j ω - Y b ω) μ = -1 / 2 := by
  classical
  rw [prop_tukey hY hv hsphere hij hjb]
  simp [hij, hjb, hib]
  norm_num

/-- Corollary of Proposition 3 (`eq:tukey-corr`): contrasts passing through a shared treatment in
opposite directions (`Y i - Y j` and `Y a - Y i`) have correlation `-1 / 2`. -/
theorem tukey_pearsonCorr_opposite_right_left {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j a : ι} (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y a ω - Y i ω) μ = -1 / 2 := by
  classical
  rw [prop_tukey hY hv hsphere hij hai]
  simp [hai.symm, hij.symm, haj.symm]
  norm_num

/-- Corollary of Proposition 3 (`eq:tukey-corr`): identical contrasts (`i ≠ j`) have correlation
`1`. -/
theorem tukey_pearsonCorr_self {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) {v : ℝ} (hv : 0 < v)
    (hsphere : ∀ i j : ι, i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; μ] = v)
    {i j : ι} (hij : i ≠ j) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Y i ω - Y j ω) (fun ω ↦ Y i ω - Y j ω) μ = 1 := by
  classical
  rw [prop_tukey hY hv hsphere hij hij]
  simp [hij, hij.symm]
  norm_num

end TukeyContrasts

/-! ### 5. Shared Treatment Covariance and Proposition 5 (`prop:common`) -/

section CommonCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under pairwise uncorrelated summaries `T_0, ..., T_p` with common variance `τSq`, each
control contrast `T i - T 0` (`i ≠ 0`) has variance `2 * τSq` (`prop:common`). -/
theorem common_variance_control_contrast {p : ℕ} {T : Fin (p + 1) → Ω → ℝ}
    (hT : ∀ i, MemLp (T i) 2 μ) {τSq : ℝ} (hvar : ∀ i, Var[T i; μ] = τSq)
    (huncorr : ∀ i k, i ≠ k → cov[T i, T k; μ] = 0) {i : Fin (p + 1)} (hi0 : i ≠ 0) :
    Var[fun ω ↦ T i ω - T 0 ω; μ] = 2 * τSq := by
  have h := cs_variance_sub (ρY := 0) hT hvar (fun a b hab ↦ by simp [huncorr a b hab]) hi0
  linarith

/-- Under pairwise uncorrelated summaries `T_0, ..., T_p` with common variance `τSq`, distinct
control contrasts `T i - T 0` and `T k - T 0` (`i, k ≠ 0`, `i ≠ k`) have covariance `τSq`
(`prop:common`). -/
theorem common_covariance_control_contrast {p : ℕ} {T : Fin (p + 1) → Ω → ℝ}
    (hT : ∀ i, MemLp (T i) 2 μ) {τSq : ℝ} (hvar : ∀ i, Var[T i; μ] = τSq)
    (huncorr : ∀ i k, i ≠ k → cov[T i, T k; μ] = 0)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    cov[fun ω ↦ T i ω - T 0 ω, fun ω ↦ T k ω - T 0 ω; μ] = τSq := by
  have h := cs_covariance_control_contrast (ρY := 0) hT hvar
    (fun a b hab ↦ by simp [huncorr a b hab]) hi0 hk0 hik
  linarith

/-- **Proposition 5 (`prop:common`)**: Pairwise uncorrelated treatment summaries `T_0, ..., T_p`
with common variance `τSq > 0` satisfy `Var(T_i - T_0) = 2 τ²`, `Cov(T_i - T_0, T_k - T_0) = τ²`,
and `Corr(T_i - T_0, T_k - T_0) = 1 / 2` for `1 ≤ i ≠ k ≤ p`, deduced from Proposition 1 at
`ρ_Y = 0`. -/
theorem prop_common {p : ℕ} (hp : 1 ≤ p) {T : Fin (p + 1) → Ω → ℝ} (hT : ∀ i, MemLp (T i) 2 μ)
    {τSq : ℝ} (hτ : 0 < τSq) (hvar : ∀ i, Var[T i; μ] = τSq)
    (huncorr : ∀ i k, i ≠ k → cov[T i, T k; μ] = 0) :
    (∀ i : Fin (p + 1), i ≠ 0 → Var[fun ω ↦ T i ω - T 0 ω; μ] = 2 * τSq) ∧
      (∀ i k : Fin (p + 1), i ≠ 0 → k ≠ 0 → i ≠ k →
        cov[fun ω ↦ T i ω - T 0 ω, fun ω ↦ T k ω - T 0 ω; μ] = τSq ∧
          ProbabilityTheory.pearsonCorr (fun ω ↦ T i ω - T 0 ω)
            (fun ω ↦ T k ω - T 0 ω) μ = 1 / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hρ_lo : -1 / (p : ℝ) ≤ (0 : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    norm_num
  obtain ⟨_, hdiff, hcorr⟩ := prop_cs hp hT hτ hρ_lo zero_lt_one hvar
    (fun a b hab ↦ by simp [huncorr a b hab])
  refine ⟨fun i hi0 ↦ ?_, fun i k hi0 hk0 hik ↦ ?_⟩
  · linarith [(hdiff i 0 hi0).1]
  · obtain ⟨hc, hr⟩ := hcorr i k hi0 hk0 hik
    exact ⟨by linarith, hr⟩

end CommonCovariance

/-! ### 6. Dunnett One-Way Sample-Size Correlation (`eq:rho-oneway`) -/

section OneWaySampleSize

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Variance of a one-way treatment-versus-control mean difference `Xbar i - Xbar 0` (`i ≠ 0`)
for uncorrelated sample means with `Var[Xbar i; μ] = σSq / n i`. -/
theorem oneway_variance_control_contrast {p : ℕ} {Xbar : Fin (p + 1) → Ω → ℝ}
    (hX : ∀ i, MemLp (Xbar i) 2 μ) {σSq : ℝ} {n : Fin (p + 1) → ℝ}
    (hvar : ∀ i, Var[Xbar i; μ] = σSq / n i)
    (huncorr : ∀ i j, i ≠ j → cov[Xbar i, Xbar j; μ] = 0) {i : Fin (p + 1)} (hi0 : i ≠ 0) :
    Var[fun ω ↦ Xbar i ω - Xbar 0 ω; μ] = σSq * (1 / n i + 1 / n 0) := by
  rw [variance_fun_sub (hX i) (hX 0), hvar i, hvar 0, huncorr i 0 hi0]
  ring

/-- Covariance between distinct one-way treatment-versus-control mean differences
`Xbar i - Xbar 0` and `Xbar j - Xbar 0` (`i, j ≠ 0`, `i ≠ j`). -/
theorem oneway_covariance_control_contrast {p : ℕ} {Xbar : Fin (p + 1) → Ω → ℝ}
    (hX : ∀ i, MemLp (Xbar i) 2 μ) {σSq : ℝ} {n : Fin (p + 1) → ℝ}
    (hvar : ∀ i, Var[Xbar i; μ] = σSq / n i)
    (huncorr : ∀ i j, i ≠ j → cov[Xbar i, Xbar j; μ] = 0)
    {i j : Fin (p + 1)} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
    cov[fun ω ↦ Xbar i ω - Xbar 0 ω, fun ω ↦ Xbar j ω - Xbar 0 ω; μ] = σSq / n 0 := by
  rw [covariance_fun_sub_fun_sub (hX i) (hX 0) (hX j) (hX 0),
    covariance_self (hX 0).aemeasurable, huncorr i j hij, huncorr i 0 hi0,
    huncorr 0 j hj0.symm, hvar 0]
  ring

/-- First expression of Dunnett's sample-size correlation (`eq:rho-oneway`):
`Corr(Xbar_i - Xbar_0, Xbar_j - Xbar_0) = (1 / n_0) / √((1 / n_i + 1 / n_0)(1 / n_j + 1 / n_0))`. -/
theorem oneway_pearsonCorr_div_sqrt {p : ℕ} {Xbar : Fin (p + 1) → Ω → ℝ}
    (hX : ∀ i, MemLp (Xbar i) 2 μ) {σSq : ℝ} {n : Fin (p + 1) → ℝ} (hσ : 0 < σSq)
    (hn : ∀ i, 0 < n i) (hvar : ∀ i, Var[Xbar i; μ] = σSq / n i)
    (huncorr : ∀ i j, i ≠ j → cov[Xbar i, Xbar j; μ] = 0)
    {i j : Fin (p + 1)} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Xbar i ω - Xbar 0 ω)
        (fun ω ↦ Xbar j ω - Xbar 0 ω) μ =
      (1 / n 0) / √((1 / n i + 1 / n 0) * (1 / n j + 1 / n 0)) := by
  have hni := hn i
  have hnj := hn j
  have hn0 := hn 0
  have hsi : 0 ≤ 1 / n i + 1 / n 0 := by positivity
  have hsj : 0 ≤ 1 / n j + 1 / n 0 := by positivity
  rw [ProbabilityTheory.pearsonCorr_def,
    oneway_covariance_control_contrast hX hvar huncorr hi0 hj0 hij,
    oneway_variance_control_contrast hX hvar huncorr hi0,
    oneway_variance_control_contrast hX hvar huncorr hj0,
    Real.sqrt_mul hσ.le, Real.sqrt_mul hσ.le]
  have hdenom : (√σSq * √(1 / n i + 1 / n 0)) * (√σSq * √(1 / n j + 1 / n 0)) =
      σSq * √((1 / n i + 1 / n 0) * (1 / n j + 1 / n 0)) := by
    calc
      (√σSq * √(1 / n i + 1 / n 0)) * (√σSq * √(1 / n j + 1 / n 0))
        = (√σSq * √σSq) * (√(1 / n i + 1 / n 0) * √(1 / n j + 1 / n 0)) := by ring
      _ = σSq * √((1 / n i + 1 / n 0) * (1 / n j + 1 / n 0)) := by
        rw [Real.mul_self_sqrt hσ.le, ← Real.sqrt_mul hsi]
  rw [hdenom]
  have hnum : σSq / n 0 = σSq * (1 / n 0) := by ring
  rw [hnum, mul_div_mul_left _ _ hσ.ne']

/-- Dunnett's printed sample-size correlation (`eq:rho-oneway`):
`Corr(Xbar_i - Xbar_0, Xbar_j - Xbar_0) = ((n_0 / n_i + 1) * (n_0 / n_j + 1))⁻¹ ^ (1 / 2)`. -/
theorem oneway_pearsonCorr_rpow {p : ℕ} {Xbar : Fin (p + 1) → Ω → ℝ}
    (hX : ∀ i, MemLp (Xbar i) 2 μ) {σSq : ℝ} {n : Fin (p + 1) → ℝ} (hσ : 0 < σSq)
    (hn : ∀ i, 0 < n i) (hvar : ∀ i, Var[Xbar i; μ] = σSq / n i)
    (huncorr : ∀ i j, i ≠ j → cov[Xbar i, Xbar j; μ] = 0)
    {i j : Fin (p + 1)} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Xbar i ω - Xbar 0 ω)
        (fun ω ↦ Xbar j ω - Xbar 0 ω) μ =
      ((n 0 / n i + 1) * (n 0 / n j + 1))⁻¹ ^ (1 / 2 : ℝ) := by
  have hni := hn i
  have hnj := hn j
  have hn0 := hn 0
  have ha : 0 < n 0 / n i + 1 := by positivity
  have hb : 0 < n 0 / n j + 1 := by positivity
  rw [oneway_pearsonCorr_div_sqrt hX hσ hn hvar huncorr hi0 hj0 hij]
  have hprod : (1 / n i + 1 / n 0) * (1 / n j + 1 / n 0) =
      ((n 0 / n i + 1) * (n 0 / n j + 1)) / n 0 ^ 2 := by
    field_simp [hni.ne', hnj.ne', hn0.ne']
  rw [hprod, Real.sqrt_div (mul_nonneg ha.le hb.le), Real.sqrt_sq hn0.le]
  have hcancel : 1 / n 0 / (√((n 0 / n i + 1) * (n 0 / n j + 1)) / n 0) =
      (√((n 0 / n i + 1) * (n 0 / n j + 1)))⁻¹ := by
    field_simp [hn0.ne', (Real.sqrt_pos.mpr (mul_pos ha hb)).ne']
  rw [hcancel, Real.sqrt_eq_rpow, ← Real.inv_rpow (mul_nonneg ha.le hb.le)]

/-- Equal sample sizes `n_i = n_j = n_0` yield Dunnett's correlation `1 / 2`
(`eq:rho-oneway`). -/
theorem oneway_pearsonCorr_eq_half_of_balanced {p : ℕ} {Xbar : Fin (p + 1) → Ω → ℝ}
    (hX : ∀ i, MemLp (Xbar i) 2 μ) {σSq : ℝ} {n : Fin (p + 1) → ℝ} (hσ : 0 < σSq)
    (hn : ∀ i, 0 < n i) (hvar : ∀ i, Var[Xbar i; μ] = σSq / n i)
    (huncorr : ∀ i j, i ≠ j → cov[Xbar i, Xbar j; μ] = 0)
    {i j : Fin (p + 1)} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
    (hni0 : n i = n 0) (hnj0 : n j = n 0) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ Xbar i ω - Xbar 0 ω)
        (fun ω ↦ Xbar j ω - Xbar 0 ω) μ = 1 / 2 := by
  have hn0 := hn 0
  rw [oneway_pearsonCorr_rpow hX hσ hn hvar huncorr hi0 hj0 hij, hni0, hnj0, div_self hn0.ne']
  norm_num [← Real.sqrt_eq_rpow]

end OneWaySampleSize

/-! ### 7. Product-Correlation and Equicorrelated Representations (`eq:product-rep`, `eq:factor`) -/

section ProductCorrelation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma memLp_productRep {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (b : ℝ) :
    MemLp (fun ω ↦ b * U ω + √(1 - b ^ 2) * V ω) 2 μ :=
  (hU.const_mul b).add (hV.const_mul √(1 - b ^ 2))

/-- If `U` and `V i` have mean zero, then `Z i = b i * U + √(1 - b i ^ 2) * V i` also has mean
zero (`eq:product-rep`). -/
theorem productRep_integral_eq_zero {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hmeanU : μ[U] = 0) (hmeanV : ∀ i, μ[V i] = 0) (b : ι → ℝ) (i : ι) :
    μ[fun ω ↦ b i * U ω + √(1 - b i ^ 2) * V i ω] = 0 := by
  rw [integral_add ((hU.const_mul (b i)).integrable one_le_two)
      (((hV i).const_mul √(1 - b i ^ 2)).integrable one_le_two),
    integral_const_mul, integral_const_mul, hmeanU, hmeanV i]
  ring

/-- For uncorrelated `U` and `V i` of unit variance and `|b i| < 1`, the factor coordinate
`Z i = b i * U + √(1 - b i ^ 2) * V i` has unit variance `1` (`eq:product-rep`). -/
theorem productRep_variance {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hvarU : Var[U; μ] = 1) (hvarV : ∀ i, Var[V i; μ] = 1)
    (hcovUV : ∀ i, cov[U, V i; μ] = 0) {b : ι → ℝ} (hb : ∀ i, |b i| < 1) (i : ι) :
    Var[fun ω ↦ b i * U ω + √(1 - b i ^ 2) * V i ω; μ] = 1 := by
  have hb_abs := hb i
  have hb_sq : b i ^ 2 < 1 := by
    nlinarith [abs_nonneg (b i), sq_abs (b i)]
  have h1b : 0 ≤ 1 - b i ^ 2 := sub_nonneg.mpr hb_sq.le
  rw [variance_fun_add (hU.const_mul (b i)) ((hV i).const_mul √(1 - b i ^ 2)),
    variance_const_mul, variance_const_mul, covariance_const_mul_left,
    covariance_const_mul_right, hvarU, hvarV i, hcovUV i, Real.sq_sqrt h1b]
  ring

/-- For mutually uncorrelated `U, V_1, ..., V_p` of unit variance, distinct coordinates
`Z i = b i * U + √(1 - b i ^ 2) * V i` and `Z k = b k * U + √(1 - b k ^ 2) * V k` (`i ≠ k`)
have covariance `b i * b k` (`eq:product-rep`). -/
theorem productRep_covariance {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hvarU : Var[U; μ] = 1)
    (hcovUV : ∀ i, cov[U, V i; μ] = 0)
    (hcovVV : ∀ i k, i ≠ k → cov[V i, V k; μ] = 0)
    (b : ι → ℝ) {i k : ι} (hik : i ≠ k) :
    cov[fun ω ↦ b i * U ω + √(1 - b i ^ 2) * V i ω,
        fun ω ↦ b k * U ω + √(1 - b k ^ 2) * V k ω; μ] = b i * b k := by
  have hcovVU : cov[V i, U; μ] = 0 := by rw [covariance_comm, hcovUV i]
  have hleft : cov[(fun ω ↦ b i * U ω) + (fun ω ↦ √(1 - b i ^ 2) * V i ω),
      fun ω ↦ b k * U ω + √(1 - b k ^ 2) * V k ω; μ] =
      cov[fun ω ↦ b i * U ω, fun ω ↦ b k * U ω + √(1 - b k ^ 2) * V k ω; μ] +
        cov[fun ω ↦ √(1 - b i ^ 2) * V i ω,
          fun ω ↦ b k * U ω + √(1 - b k ^ 2) * V k ω; μ] :=
    covariance_add_left (hU.const_mul (b i)) ((hV i).const_mul √(1 - b i ^ 2))
      (memLp_productRep hU (hV k) (b k))
  have hright1 : cov[fun ω ↦ b i * U ω,
      (fun ω ↦ b k * U ω) + (fun ω ↦ √(1 - b k ^ 2) * V k ω); μ] =
      cov[fun ω ↦ b i * U ω, fun ω ↦ b k * U ω; μ] +
        cov[fun ω ↦ b i * U ω, fun ω ↦ √(1 - b k ^ 2) * V k ω; μ] :=
    covariance_add_right (hU.const_mul (b i)) (hU.const_mul (b k))
      ((hV k).const_mul √(1 - b k ^ 2))
  have hright2 : cov[fun ω ↦ √(1 - b i ^ 2) * V i ω,
      (fun ω ↦ b k * U ω) + (fun ω ↦ √(1 - b k ^ 2) * V k ω); μ] =
      cov[fun ω ↦ √(1 - b i ^ 2) * V i ω, fun ω ↦ b k * U ω; μ] +
        cov[fun ω ↦ √(1 - b i ^ 2) * V i ω, fun ω ↦ √(1 - b k ^ 2) * V k ω; μ] :=
    covariance_add_right ((hV i).const_mul √(1 - b i ^ 2)) (hU.const_mul (b k))
      ((hV k).const_mul √(1 - b k ^ 2))
  change cov[(fun ω ↦ b i * U ω) + (fun ω ↦ √(1 - b i ^ 2) * V i ω),
    fun ω ↦ b k * U ω + √(1 - b k ^ 2) * V k ω; μ] = b i * b k
  rw [hleft]
  change cov[fun ω ↦ b i * U ω, (fun ω ↦ b k * U ω) + (fun ω ↦ √(1 - b k ^ 2) * V k ω); μ] +
    cov[fun ω ↦ √(1 - b i ^ 2) * V i ω,
      (fun ω ↦ b k * U ω) + (fun ω ↦ √(1 - b k ^ 2) * V k ω); μ] = b i * b k
  rw [hright1, hright2,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_self hU.aemeasurable, hvarU, hcovUV k, hcovVU, hcovVV i k hik]
  ring

/-- Under `|b i| < 1`, distinct coordinates `Z i` and `Z k` (`i ≠ k`) in the product-correlation
representation have Pearson correlation `b i * b k` (`eq:product-rep`). -/
theorem productRep_pearsonCorr {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hvarU : Var[U; μ] = 1) (hvarV : ∀ i, Var[V i; μ] = 1)
    (hcovUV : ∀ i, cov[U, V i; μ] = 0)
    (hcovVV : ∀ i k, i ≠ k → cov[V i, V k; μ] = 0)
    {b : ι → ℝ} (hb : ∀ i, |b i| < 1) {i k : ι} (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr
        (fun ω ↦ b i * U ω + √(1 - b i ^ 2) * V i ω)
        (fun ω ↦ b k * U ω + √(1 - b k ^ 2) * V k ω) μ = b i * b k := by
  rw [ProbabilityTheory.pearsonCorr_def,
    productRep_covariance hU hV hvarU hcovUV hcovVV b hik,
    productRep_variance hU hV hvarU hvarV hcovUV hb i,
    productRep_variance hU hV hvarU hvarV hcovUV hb k]
  simp

/-- Equicorrelated factor representation (`eq:factor`): for `0 ≤ ρ < 1`, setting `b i = √ρ` gives
unit-variance coordinates `√ρ * U + √(1 - ρ) * V i`. -/
theorem equicorrRep_variance {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hvarU : Var[U; μ] = 1) (hvarV : ∀ i, Var[V i; μ] = 1)
    (hcovUV : ∀ i, cov[U, V i; μ] = 0) {ρ : ℝ} (hρ_lo : 0 ≤ ρ) (hρ_hi : ρ < 1) (i : ι) :
    Var[fun ω ↦ √ρ * U ω + √(1 - ρ) * V i ω; μ] = 1 := by
  have hb : ∀ j : ι, |(fun _ : ι ↦ √ρ) j| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hρ_lo hρ_hi
  have h := productRep_variance hU hV hvarU hvarV hcovUV hb i
  simpa [Real.sq_sqrt hρ_lo] using h

/-- Equicorrelated factor representation (`eq:factor`): for `0 ≤ ρ < 1` and `i ≠ k`, distinct
coordinates `√ρ * U + √(1 - ρ) * V i` and `√ρ * U + √(1 - ρ) * V k` have covariance `ρ`. -/
theorem equicorrRep_covariance {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hvarU : Var[U; μ] = 1)
    (hcovUV : ∀ i, cov[U, V i; μ] = 0)
    (hcovVV : ∀ i k, i ≠ k → cov[V i, V k; μ] = 0)
    {ρ : ℝ} (hρ_lo : 0 ≤ ρ) {i k : ι} (hik : i ≠ k) :
    cov[fun ω ↦ √ρ * U ω + √(1 - ρ) * V i ω,
        fun ω ↦ √ρ * U ω + √(1 - ρ) * V k ω; μ] = ρ := by
  have h := productRep_covariance hU hV hvarU hcovUV hcovVV (fun _ ↦ √ρ) hik
  simpa [Real.sq_sqrt hρ_lo, Real.mul_self_sqrt hρ_lo] using h

/-- Equicorrelated factor representation (`eq:factor`): for `0 ≤ ρ < 1` and `i ≠ k`, distinct
coordinates `√ρ * U + √(1 - ρ) * V i` and `√ρ * U + √(1 - ρ) * V k` have Pearson correlation
`ρ`. -/
theorem equicorrRep_pearsonCorr {ι : Type*} {U : Ω → ℝ} {V : ι → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hvarU : Var[U; μ] = 1) (hvarV : ∀ i, Var[V i; μ] = 1)
    (hcovUV : ∀ i, cov[U, V i; μ] = 0)
    (hcovVV : ∀ i k, i ≠ k → cov[V i, V k; μ] = 0)
    {ρ : ℝ} (hρ_lo : 0 ≤ ρ) (hρ_hi : ρ < 1) {i k : ι} (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr
        (fun ω ↦ √ρ * U ω + √(1 - ρ) * V i ω)
        (fun ω ↦ √ρ * U ω + √(1 - ρ) * V k ω) μ = ρ := by
  have hb : ∀ j : ι, |(fun _ : ι ↦ √ρ) j| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hρ_lo hρ_hi
  have h := productRep_pearsonCorr hU hV hvarU hvarV hcovUV hcovVV hb hik
  simpa [Real.sq_sqrt hρ_lo, Real.mul_self_sqrt hρ_lo] using h

end ProductCorrelation

end

end Papers.arxiv_2610_26115
