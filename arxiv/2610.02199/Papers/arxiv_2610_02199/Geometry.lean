module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Basic.Real.Sign

/-!
# TACO Operator Norms, Spectral Bridge, and Frobenius Duality

This module formalizes the dimension-normalized vector norms, induced `(p, n → q, m)` operator
norms, Frobenius trace inner product, and TACO dual norm `(1, n → 1, m)^*` from Section 3
(`sec:TACO`) of `arXiv:2610.02199v2`.

## Main declarations

* `normalizedLpNorm`, `inducedOpNorm`, `opNormOneTo`, `tacoNorm`: dimension-normalized $\ell_r$
  vector norms, unnormalized $1 \to q$ operator norms, and induced $(p, n \to q, m)$ operator
  norms, specializing to `tacoNorm = inducedOpNorm 1 1`.
* `opNormOneTo_eq_sup`, `tacoNorm_eq_opNormOneTo`, `tacoNorm_eq`,
  `tacoNorm_eq_linfty_opNorm_transpose`, `tacoNorm_eq_sup'`: general $1 \to q$ maximum-column
  identity and exact characterization
  `‖D‖_{(1,n→1,m)} = (n/m) ‖D‖_{1→1} = (n/m) max_j ‖d_j‖_1 = (n/m) ‖Dᵀ‖_{∞-op}`.
* `spectralNormalizedOpNorm_eq`: exact link between `inducedOpNorm 2 2 D` and Mathlib's
  `Matrix.Norms.L2Operator` norm.
* `frobInner`, `tacoDualNorm`, `tacoDualNorm_eq`: Frobenius trace pairing and the dual norm
  `‖G‖_{(1,n→1,m)^*} = (m/n) ∑_j ‖g_j‖_∞`, plus generalized Hölder bound
  `abs_frobInner_le_tacoDualNorm_mul_tacoNorm`.

## Source correspondence

* `taco.tex` lines 219–310.

## Formalization Notes

None in this module (see `Selector.lean` and `SpectralScaling.lean` for errata in later
sections).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_02199

/-! ### 1. Dimension-Normalized Vector Norms and Induced Operator Norms -/

section VectorAndOperatorNorms

open WithLp

/-- The dimension-normalized `p`-norm `‖x‖_{p,d} = d^{-1/p} ‖x‖_p` on `d → ℝ` (`p ∈ [1, ∞]`),
using the convention `d^{-1/∞} = 1` (`p = ⊤`). -/
noncomputable def normalizedLpNorm {d : Type*} [Fintype d] (p : ENNReal) (x : d → ℝ) : ℝ :=
  if p = ⊤ then ‖WithLp.toLp ⊤ x‖
  else (Fintype.card d : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp p x‖

/-- Definitional expansion of `normalizedLpNorm`. -/
theorem normalizedLpNorm_def {d : Type*} [Fintype d] (p : ENNReal) (x : d → ℝ) :
    normalizedLpNorm p x =
      if p = ⊤ then ‖WithLp.toLp ⊤ x‖
      else (Fintype.card d : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp p x‖ :=
  rfl

/-- Explicit formula for the dimension-normalized `ℓ¹` norm `‖x‖_{1,d} = d⁻¹ ∑ i, |x i|`. -/
@[simp, grind =]
theorem normalizedLpNorm_one {d : Type*} [Fintype d] (x : d → ℝ) :
    normalizedLpNorm 1 x = (Fintype.card d : ℝ)⁻¹ * ∑ i : d, |x i| := by
  simp [normalizedLpNorm_def, PiLp.norm_eq_of_L1, Real.rpow_neg_one]

/-- Explicit formula for the dimension-normalized `ℓ²` norm
`‖x‖_{2,d} = d^{-1/2} √(∑ i, |x i|²)`. -/
theorem normalizedLpNorm_two {d : Type*} [Fintype d] (x : d → ℝ) :
    normalizedLpNorm 2 x = (√(Fintype.card d : ℝ))⁻¹ * √(∑ i : d, |x i| ^ 2) := by
  have hne : (2 : ENNReal) ≠ ⊤ := by simp
  rw [normalizedLpNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hcard : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  rw [ENNReal.toReal_ofNat, Real.rpow_neg hcard, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Explicit formula for the dimension-normalized `ℓ^∞` norm `‖x‖_{∞,d} = ‖x‖`. -/
@[simp, grind =]
theorem normalizedLpNorm_top {d : Type*} [Fintype d] (x : d → ℝ) :
    normalizedLpNorm ⊤ x = ‖x‖ := by
  rw [normalizedLpNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact congrArg NNReal.toReal (PiLp.nnNorm_toLp x)

private lemma piLp_norm_nonneg {d : Type*} [Fintype d] (p : ENNReal) (x : d → ℝ) :
    0 ≤ ‖WithLp.toLp p x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; positivity
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- `normalizedLpNorm` is always nonnegative. -/
theorem normalizedLpNorm_nonneg {d : Type*} [Fintype d] (p : ENNReal) (x : d → ℝ) :
    0 ≤ normalizedLpNorm p x := by
  rw [normalizedLpNorm_def]
  split_ifs
  · exact piLp_norm_nonneg ⊤ x
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (piLp_norm_nonneg p x)

/-- Absolute homogeneity of `normalizedLpNorm` for `1 ≤ p`. -/
theorem normalizedLpNorm_smul {d : Type*} [Fintype d] {p : ENNReal} (hp : 1 ≤ p)
    (c : ℝ) (x : d → ℝ) :
    normalizedLpNorm p (c • x) = |c| * normalizedLpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [normalizedLpNorm_def, normalizedLpNorm_def]
  split_ifs
  · rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  · rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]; ring

/-- On a nonempty domain, `normalizedLpNorm 1 x` is strictly positive whenever `x ≠ 0`. -/
theorem normalizedLpNorm_one_pos {d : Type*} [Fintype d] [Nonempty d] {x : d → ℝ}
    (hx : x ≠ 0) : 0 < normalizedLpNorm 1 x := by
  rw [normalizedLpNorm_one]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  simp only [Pi.zero_apply] at hj
  exact Finset.sum_pos' (fun i _ ↦ abs_nonneg (x i)) ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩

/-- On a nonempty domain, `normalizedLpNorm 2 x` is strictly positive whenever `x ≠ 0`. -/
theorem normalizedLpNorm_two_pos {d : Type*} [Fintype d] [Nonempty d] {x : d → ℝ}
    (hx : x ≠ 0) : 0 < normalizedLpNorm 2 x := by
  rw [normalizedLpNorm_two]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))) ?_
  rw [Real.sqrt_pos]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  simp only [Pi.zero_apply] at hj
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
    ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (abs_ne_zero.mpr hj)⟩

/-- Induced dimension-normalized `(p, n → q, m)` operator norm of a matrix `D : Matrix m n ℝ`:
`‖D‖_{(p,n→q,m)} = sup_{x ≠ 0} ‖D x‖_{q,m} / ‖x‖_{p,n}`. -/
noncomputable def inducedOpNorm {m n : Type*} [Fintype m] [Fintype n]
    (p q : ENNReal) (D : Matrix m n ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ r = normalizedLpNorm q (D *ᵥ x) / normalizedLpNorm p x}

/-- Definitional expansion of `inducedOpNorm`. -/
theorem inducedOpNorm_def {m n : Type*} [Fintype m] [Fintype n]
    (p q : ENNReal) (D : Matrix m n ℝ) :
    inducedOpNorm p q D =
      sSup {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ r = normalizedLpNorm q (D *ᵥ x) / normalizedLpNorm p x} :=
  rfl

/-- The TACO operator norm `‖D‖_{(1,n→1,m)}` induced by the normalized `ℓ¹` norms. -/
noncomputable def tacoNorm {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) : ℝ :=
  inducedOpNorm 1 1 D

/-- Definitional expansion of `tacoNorm`. -/
theorem tacoNorm_def {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    tacoNorm D = inducedOpNorm 1 1 D :=
  rfl

private noncomputable def maxColL1 {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) : ℝ :=
  ((Finset.univ.sup fun j : n ↦ ∑ i : m, ‖D i j‖₊ : NNReal) : ℝ)

private lemma maxColL1_eq_linfty_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) :
    maxColL1 D = (open scoped Matrix.Norms.Operator in ‖Dᵀ‖) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_def]
  simp only [maxColL1, Matrix.transpose_apply]

private lemma sum_abs_col_le_maxColL1 {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) (j : n) :
    ∑ i : m, |D i j| ≤ maxColL1 D := by
  have hsup : ∑ i : m, ‖D i j‖₊ ≤ Finset.univ.sup (fun k : n ↦ ∑ i : m, ‖D i k‖₊) :=
    Finset.le_sup (f := fun k : n ↦ ∑ i : m, ‖D i k‖₊) (Finset.mem_univ j)
  have hreal : ((∑ i : m, ‖D i j‖₊ : NNReal) : ℝ) ≤ maxColL1 D := hsup
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hreal

private lemma sum_abs_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) (x : n → ℝ) :
    ∑ i : m, |(D *ᵥ x) i| ≤ maxColL1 D * ∑ j : n, |x j| := by
  calc
    ∑ i : m, |(D *ᵥ x) i|
        = ∑ i : m, |∑ j : n, D i j * x j| := rfl
    _ ≤ ∑ i : m, ∑ j : n, |D i j| * |x j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ D i j * x j) Finset.univ
    _ = ∑ j : n, (∑ i : m, |D i j|) * |x j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ ≤ ∑ j : n, maxColL1 D * |x j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (sum_abs_col_le_maxColL1 D j)
            (abs_nonneg _)
    _ = maxColL1 D * ∑ j : n, |x j| := (Finset.mul_sum _ _ _).symm

/-- Closed-form identity `‖D‖_{(1,n→1,m)} = (n / m) * max_j ‖d_j‖₁`. -/
theorem tacoNorm_eq {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    tacoNorm D =
      ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        ((Finset.univ.sup fun j : n ↦ ∑ i : m, ‖D i j‖₊ : NNReal) : ℝ) := by
  classical
  change inducedOpNorm 1 1 D = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * maxColL1 D
  by_cases hn : IsEmpty n
  · have hS : {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
        r = normalizedLpNorm 1 (D *ᵥ x) / normalizedLpNorm 1 x} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx; exact absurd (Subsingleton.elim x 0) hx
    have hcn : Fintype.card n = 0 := @Fintype.card_eq_zero n _ hn
    rw [inducedOpNorm_def, hS, Real.sSup_empty, hcn, Nat.cast_zero, zero_div, zero_mul]
  rw [not_isEmpty_iff] at hn
  by_cases hm : IsEmpty m
  · have hS : ∀ r ∈ {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
        r = normalizedLpNorm 1 (D *ᵥ x) / normalizedLpNorm 1 x}, r = 0 := by
      rintro r ⟨x, _, rfl⟩; simp [normalizedLpNorm_one]
    have hle : inducedOpNorm 1 1 D ≤ 0 := Real.sSup_le (fun r hr ↦ (hS r hr).le) le_rfl
    have hge : 0 ≤ inducedOpNorm 1 1 D := by
      obtain ⟨j₀⟩ := hn
      have hx0 : (Pi.single j₀ (1 : ℝ) : n → ℝ) ≠ 0 := by
        intro h; have := congrFun h j₀; simp at this
      exact le_csSup ⟨0, fun r hr ↦ (hS r hr).le⟩
        ⟨Pi.single j₀ 1, hx0, by simp [normalizedLpNorm_one]⟩
    have hcm : Fintype.card m = 0 := @Fintype.card_eq_zero m _ hm
    rw [le_antisymm hle hge, hcm, Nat.cast_zero, div_zero, zero_mul]
  rw [not_isEmpty_iff] at hm
  let target := ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * maxColL1 D
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hratio : ∀ x : n → ℝ, x ≠ 0 →
      normalizedLpNorm 1 (D *ᵥ x) / normalizedLpNorm 1 x ≤ target := by
    intro x hx
    have hx_sum_pos : 0 < ∑ j : n, |x j| := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      simp only [Pi.zero_apply] at hj
      exact Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩
    rw [normalizedLpNorm_one, normalizedLpNorm_one,
      div_le_iff₀ (mul_pos (inv_pos.mpr hn_pos) hx_sum_pos)]
    calc
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |(D *ᵥ x) i|
          ≤ (Fintype.card m : ℝ)⁻¹ * (maxColL1 D * ∑ j : n, |x j|) := by
            gcongr; exact sum_abs_mulVec_le D x
      _ = target * ((Fintype.card n : ℝ)⁻¹ * ∑ j : n, |x j|) := by
            dsimp [target]; field_simp [hm_pos.ne', hn_pos.ne']
  have hbdd : BddAbove {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
      r = normalizedLpNorm 1 (D *ᵥ x) / normalizedLpNorm 1 x} :=
    ⟨target, by rintro r ⟨x, hx, rfl⟩; exact hratio x hx⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ ?_
    · rintro r ⟨x, hx, rfl⟩; exact hratio x hx
    · exact mul_nonneg (div_nonneg hn_pos.le hm_pos.le) (NNReal.coe_nonneg _)
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j : n ↦ ∑ i : m, ‖D i j‖₊)
    have hmax_eq : maxColL1 D = ∑ i : m, |D i j₀| := by
      rw [maxColL1, hj₀]; simp [NNReal.coe_sum]
    have hx0 : (Pi.single j₀ (1 : ℝ) : n → ℝ) ≠ 0 := by
      intro h; have := congrFun h j₀; simp at this
    refine le_csSup hbdd ⟨Pi.single j₀ 1, hx0, ?_⟩
    have hmul : D *ᵥ (Pi.single j₀ (1 : ℝ) : n → ℝ) = fun i ↦ D i j₀ := by
      ext i; simp [Matrix.mulVec_single]
    rw [hmul, normalizedLpNorm_one, normalizedLpNorm_one, hmax_eq]
    have hsum1 : ∑ j : n, |(Pi.single j₀ (1 : ℝ) : n → ℝ) j| = 1 := by
      simp [Pi.single_apply, apply_ite abs]
    rw [hsum1, mul_one]
    field_simp [hm_pos.ne', hn_pos.ne']

/-- Equivalence between `tacoNorm D` and Mathlib's `Matrix.Norms.Operator` norm on `Dᵀ`. -/
theorem tacoNorm_eq_linfty_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) :
    tacoNorm D =
      ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        (open scoped Matrix.Norms.Operator in ‖Dᵀ‖) := by
  rw [tacoNorm_eq, ← maxColL1_eq_linfty_opNorm_transpose]
  rfl

/-- Unnormalized `1 → q` operator norm `‖A‖_{1→q} = sup { ‖A x‖_q | ‖x‖₁ ≤ 1 }`. -/
noncomputable def opNormOneTo {m n : Type*} [Fintype m] [Fintype n]
    (q : ENNReal) (A : Matrix m n ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 ∧ r = ‖WithLp.toLp q (A *ᵥ x)‖}

/-- Definitional expansion of `opNormOneTo`. -/
theorem opNormOneTo_def {m n : Type*} [Fintype m] [Fintype n]
    (q : ENNReal) (A : Matrix m n ℝ) :
    opNormOneTo q A =
      sSup {r : ℝ | ∃ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 ∧ r = ‖WithLp.toLp q (A *ᵥ x)‖} :=
  rfl

/-- Maximum-column characterization `‖A‖_{1→q} = max_j ‖a_j‖_q` for all `1 ≤ q`. -/
theorem opNormOneTo_eq_sup {m n : Type*} [Fintype m] [Fintype n] {q : ENNReal} (hq : 1 ≤ q)
    (A : Matrix m n ℝ) :
    opNormOneTo q A =
      ((Finset.univ.sup fun j : n ↦
        Real.toNNReal ‖WithLp.toLp q (fun i : m ↦ A i j)‖ : NNReal) : ℝ) := by
  classical
  have : Fact (1 ≤ q) := ⟨hq⟩
  by_cases hn : IsEmpty n
  · have hS : {r : ℝ | ∃ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 ∧
        r = ‖WithLp.toLp q (A *ᵥ x)‖} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨x, _, rfl⟩; rw [Subsingleton.elim x 0]; simp,
        by rintro rfl; exact ⟨0, by simp, by simp⟩⟩
    rw [opNormOneTo_def, hS, csSup_singleton]
    simp
  rw [not_isEmpty_iff] at hn
  let M : ℝ := ((Finset.univ.sup fun j : n ↦
    Real.toNNReal ‖WithLp.toLp q (fun i : m ↦ A i j)‖ : NNReal) : ℝ)
  have hcol_le : ∀ j : n, ‖WithLp.toLp q (fun i : m ↦ A i j)‖ ≤ M := fun j ↦ by
    have hle := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : n ↦ Real.toNNReal ‖WithLp.toLp q (fun i : m ↦ A i k)‖)
        (Finset.mem_univ j))
    rwa [Real.coe_toNNReal _ (norm_nonneg _)] at hle
  have hub : ∀ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 → ‖WithLp.toLp q (A *ᵥ x)‖ ≤ M := by
    intro x hx
    have hlin : WithLp.toLp q (A *ᵥ x) = ∑ j : n, x j • WithLp.toLp q (fun i : m ↦ A i j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hlin]
    have hx_sum : ∑ j : n, |x j| ≤ 1 := by
      simpa [PiLp.norm_eq_of_L1] using hx
    calc
      ‖∑ j : n, x j • WithLp.toLp q (fun i : m ↦ A i j)‖
          ≤ ∑ j : n, ‖x j • WithLp.toLp q (fun i : m ↦ A i j)‖ := norm_sum_le _ _
      _ = ∑ j : n, |x j| * ‖WithLp.toLp q (fun i : m ↦ A i j)‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : n, |x j| * M :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol_le j) (abs_nonneg _)
      _ = (∑ j : n, |x j|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hx_sum (NNReal.coe_nonneg _)
      _ = M := one_mul M
  have hbdd : BddAbove {r : ℝ | ∃ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 ∧
      r = ‖WithLp.toLp q (A *ᵥ x)‖} := ⟨M, by rintro r ⟨x, hx, rfl⟩; exact hub x hx⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (NNReal.coe_nonneg _)
    rintro r ⟨x, hx, rfl⟩; exact hub x hx
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j : n ↦ Real.toNNReal ‖WithLp.toLp q (fun i : m ↦ A i j)‖)
    have hM_eq : M = ‖WithLp.toLp q (fun i : m ↦ A i j₀)‖ := by
      dsimp [M]; rw [hj₀, Real.coe_toNNReal _ (norm_nonneg _)]
    have hx1 : ‖WithLp.toLp 1 (Pi.single j₀ (1 : ℝ) : n → ℝ)‖ ≤ 1 := by
      rw [PiLp.norm_eq_of_L1]
      simp [Pi.single_apply, apply_ite norm]
    have hmul : A *ᵥ (Pi.single j₀ (1 : ℝ) : n → ℝ) = fun i : m ↦ A i j₀ := by
      ext i; simp [Matrix.mulVec_single]
    exact le_of_eq_of_le hM_eq (le_csSup hbdd ⟨Pi.single j₀ 1, hx1, by rw [hmul]⟩)

/-- On nonempty columns, `‖A‖_{1→q} = max_j ‖a_j‖_q` directly via `Finset.sup'`. -/
theorem opNormOneTo_eq_sup' {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {q : ENNReal} (hq : 1 ≤ q) (A : Matrix m n ℝ) :
    opNormOneTo q A =
      Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ‖WithLp.toLp q (fun i : m ↦ A i j)‖) := by
  rw [opNormOneTo_eq_sup hq]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : n ↦ Real.toNNReal ‖WithLp.toLp q (fun i : m ↦ A i j)‖)
  apply le_antisymm
  · rw [hj₀, Real.coe_toNNReal _ (piLp_norm_nonneg q _)]
    exact Finset.le_sup' (fun j : n ↦ ‖WithLp.toLp q (fun i : m ↦ A i j)‖) (Finset.mem_univ j₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hle := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : n ↦ Real.toNNReal ‖WithLp.toLp q (fun i : m ↦ A i k)‖)
        (Finset.mem_univ j))
    rwa [Real.coe_toNNReal _ (piLp_norm_nonneg q _)] at hle

/-- Dimension-normalization bridge `‖D‖_{(1,n→1,m)} = (n / m) * ‖D‖_{1→1}`. -/
theorem tacoNorm_eq_opNormOneTo {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    tacoNorm D = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * opNormOneTo 1 D := by
  rw [tacoNorm_eq, opNormOneTo_eq_sup le_rfl]
  congr 2
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (piLp_norm_nonneg 1 _), PiLp.norm_eq_of_L1]
  simp [NNReal.coe_sum]

/-- On nonempty columns, `tacoNorm D = (n / m) * max_j ∑ i, |D i j|` via `Finset.sup'`. -/
theorem tacoNorm_eq_sup' {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    (D : Matrix m n ℝ) :
    tacoNorm D =
      ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |D i j|) := by
  rw [tacoNorm_eq]
  congr 1
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : n ↦ ∑ i : m, ‖D i j‖₊)
  apply le_antisymm
  · have hsup := Finset.le_sup' (fun j : n ↦ ∑ i : m, |D i j|) (Finset.mem_univ j₀)
    have heq : ((Finset.univ.sup fun j : n ↦ ∑ i : m, ‖D i j‖₊ : NNReal) : ℝ) =
        ∑ i : m, |D i j₀| := by
      rw [hj₀]; simp [NNReal.coe_sum]
    exact heq ▸ hsup
  · exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ sum_abs_col_le_maxColL1 D j

/-- `tacoNorm` is always nonnegative. -/
theorem tacoNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    0 ≤ tacoNorm D := by
  rw [tacoNorm_eq]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)

@[simp]
theorem tacoNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    tacoNorm (0 : Matrix m n ℝ) = 0 := by
  open scoped Matrix.Norms.Operator in
  rw [tacoNorm_eq_linfty_opNorm_transpose, Matrix.transpose_zero, norm_zero, mul_zero]

/-- `tacoNorm` is absolutely homogeneous: `‖c • D‖_{(1,n→1,m)} = |c| * ‖D‖_{(1,n→1,m)}`. -/
theorem tacoNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (D : Matrix m n ℝ) :
    tacoNorm (c • D) = |c| * tacoNorm D := by
  open scoped Matrix.Norms.Operator in
  rw [tacoNorm_eq_linfty_opNorm_transpose, tacoNorm_eq_linfty_opNorm_transpose,
    Matrix.transpose_smul, norm_smul, Real.norm_eq_abs]
  ring

/-- `tacoNorm` satisfies the triangle inequality. -/
theorem tacoNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    tacoNorm (A + B) ≤ tacoNorm A + tacoNorm B := by
  open scoped Matrix.Norms.Operator in
  rw [tacoNorm_eq_linfty_opNorm_transpose, tacoNorm_eq_linfty_opNorm_transpose,
    tacoNorm_eq_linfty_opNorm_transpose, Matrix.transpose_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le Aᵀ Bᵀ)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- On nonempty dimensions, `tacoNorm D = 0` if and only if `D = 0`. -/
theorem tacoNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (D : Matrix m n ℝ) :
    tacoNorm D = 0 ↔ D = 0 := by
  open scoped Matrix.Norms.Operator in
  have hpos : 0 < (Fintype.card n : ℝ) / (Fintype.card m : ℝ) :=
    div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [tacoNorm_eq_linfty_opNorm_transpose, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hpos.ne'
    · rw [norm_eq_zero, Matrix.transpose_eq_zero] at h; exact h
  · rintro rfl; right; simp

/-- Entrywise bound from `tacoNorm`: `|D i j| ≤ (m / n) * tacoNorm D` on nonempty dimensions. -/
theorem abs_apply_le_tacoNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (D : Matrix m n ℝ) (i : m) (j : n) :
    |D i j| ≤ ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * tacoNorm D := by
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : |D i j| ≤ ∑ i' : m, |D i' j| :=
    Finset.single_le_sum (fun i' _ ↦ abs_nonneg (D i' j)) (Finset.mem_univ i)
  have hcol := hsum.trans (sum_abs_col_le_maxColL1 D j)
  have htn : tacoNorm D = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * maxColL1 D :=
    tacoNorm_eq D
  rw [htn]
  have hmul : ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
      (((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * maxColL1 D) = maxColL1 D := by
    field_simp [hm.ne', hn.ne']
  exact hcol.trans_eq hmul.symm

/-- Closed-form identity linking Muon's normalized `2 → 2` operator norm `inducedOpNorm 2 2 D`
to Mathlib's `Matrix.Norms.L2Operator` spectral norm `‖D‖`. -/
theorem spectralNormalizedOpNorm_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) :
    inducedOpNorm 2 2 D =
      √((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        (open scoped Matrix.Norms.L2Operator in ‖D‖) := by
  open scoped Matrix.Norms.L2Operator in
  by_cases hn : IsEmpty n
  · have hS : {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
        r = normalizedLpNorm 2 (D *ᵥ x) / normalizedLpNorm 2 x} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx; exact absurd (Subsingleton.elim x 0) hx
    have hcn : Fintype.card n = 0 := @Fintype.card_eq_zero n _ hn
    rw [inducedOpNorm_def, hS, Real.sSup_empty, hcn, Nat.cast_zero, zero_div,
      Real.sqrt_zero, zero_mul]
  rw [not_isEmpty_iff] at hn
  by_cases hm : IsEmpty m
  · have hS : ∀ r ∈ {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
        r = normalizedLpNorm 2 (D *ᵥ x) / normalizedLpNorm 2 x}, r = 0 := by
      rintro r ⟨x, _, rfl⟩; simp [normalizedLpNorm_two]
    have hle : inducedOpNorm 2 2 D ≤ 0 := Real.sSup_le (fun r hr ↦ (hS r hr).le) le_rfl
    have hge : 0 ≤ inducedOpNorm 2 2 D := by
      obtain ⟨j₀⟩ := hn
      have hx0 : (Pi.single j₀ (1 : ℝ) : n → ℝ) ≠ 0 := by
        intro h; have := congrFun h j₀; simp at this
      exact le_csSup ⟨0, fun r hr ↦ (hS r hr).le⟩
        ⟨Pi.single j₀ 1, hx0, by simp [normalizedLpNorm_two]⟩
    have hcm : Fintype.card m = 0 := @Fintype.card_eq_zero m _ hm
    rw [le_antisymm hle hge, hcm, Nat.cast_zero, div_zero, Real.sqrt_zero, zero_mul]
  rw [not_isEmpty_iff] at hm
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hfactor : ∀ x : n → ℝ, x ≠ 0 →
      normalizedLpNorm 2 (D *ᵥ x) / normalizedLpNorm 2 x =
        √((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
          (‖(EuclideanSpace.equiv m ℝ).symm (D *ᵥ x)‖ /
            ‖(EuclideanSpace.equiv n ℝ).symm x‖) := by
    intro x _
    have h2m : normalizedLpNorm 2 (D *ᵥ x) =
        (√(Fintype.card m : ℝ))⁻¹ * ‖(EuclideanSpace.equiv m ℝ).symm (D *ᵥ x)‖ := by
      rw [normalizedLpNorm_two, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have h2n : normalizedLpNorm 2 x =
        (√(Fintype.card n : ℝ))⁻¹ * ‖(EuclideanSpace.equiv n ℝ).symm x‖ := by
      rw [normalizedLpNorm_two, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    rw [h2m, h2n, Real.sqrt_div hn_pos.le]
    have hsm : √(Fintype.card m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsn : √(Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsm, hsn]
  let target := √((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * ‖D‖
  have hratio_le : ∀ x : n → ℝ, x ≠ 0 →
      normalizedLpNorm 2 (D *ᵥ x) / normalizedLpNorm 2 x ≤ target := by
    intro x hx
    rw [hfactor x hx]
    have hx' : (EuclideanSpace.equiv n ℝ).symm x ≠ 0 := fun h ↦
      hx (by simpa using congrArg (EuclideanSpace.equiv n ℝ) h)
    have hnx : 0 < ‖(EuclideanSpace.equiv n ℝ).symm x‖ := norm_pos_iff.mpr hx'
    have hmv : ‖(EuclideanSpace.equiv m ℝ).symm (D *ᵥ x)‖ /
        ‖(EuclideanSpace.equiv n ℝ).symm x‖ ≤ ‖D‖ := by
      rw [div_le_iff₀ hnx]
      simpa using D.l2_opNorm_mulVec ((EuclideanSpace.equiv n ℝ).symm x)
    exact mul_le_mul_of_nonneg_left hmv (Real.sqrt_nonneg _)
  have hbdd : BddAbove {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
      r = normalizedLpNorm 2 (D *ᵥ x) / normalizedLpNorm 2 x} :=
    ⟨target, by rintro r ⟨x, hx, rfl⟩; exact hratio_le x hx⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rintro r ⟨x, hx, rfl⟩; exact hratio_le x hx
  · have hscale_pos : 0 < √((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hn_pos hm_pos)
    rw [mul_comm, ← le_div_iff₀ hscale_pos]
    let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap D
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound T ?_ fun v ↦ ?_
    · obtain ⟨j₀⟩ := hn
      have hx0 : (Pi.single j₀ (1 : ℝ) : n → ℝ) ≠ 0 := by
        intro h; have := congrFun h j₀; simp at this
      have hn1 : 0 ≤ normalizedLpNorm 2 (D *ᵥ Pi.single j₀ 1) /
          normalizedLpNorm 2 (Pi.single j₀ 1) :=
        div_nonneg (normalizedLpNorm_nonneg _ _) (normalizedLpNorm_nonneg _ _)
      exact div_nonneg (hn1.trans (le_csSup hbdd ⟨Pi.single j₀ 1, hx0, rfl⟩)) hscale_pos.le
    · by_cases hv : v = 0
      · simp [hv]
      · have hvo : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 (by simp [h]))
        have hmem := le_csSup hbdd ⟨v.ofLp, hvo, rfl⟩
        rw [hfactor v.ofLp hvo, ← le_div_iff₀' hscale_pos] at hmem
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have heqv : (EuclideanSpace.equiv n ℝ).symm v.ofLp = v := rfl
        rw [heqv, div_le_iff₀ hnv] at hmem
        have hT : T v = (EuclideanSpace.equiv m ℝ).symm (D *ᵥ v.ofLp) := rfl
        rw [hT]
        exact hmem

end VectorAndOperatorNorms

/-! ### 2. Frobenius Inner Product and TACO Dual Norm -/

section DualNorm

private lemma mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

/-- Frobenius trace inner product `⟨A, B⟩_F = tr(Aᵀ B) = ∑ i, ∑ j, A i j * B i j`. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  (Aᵀ * B).trace

theorem frobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = (Aᵀ * B).trace :=
  rfl

/-- `frobInner` equals the double entrywise sum `∑ i, ∑ j, A i j * B i j`. -/
theorem frobInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [frobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Under `Matrix.Norms.Frobenius`, `frobInner A B` coincides with `⟪A, B⟫_ℝ`. -/
theorem frobInner_eq_inner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B =
      (open scoped InnerProductSpace Matrix.Norms.Frobenius in ⟪A, B⟫_ℝ) := by
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  rw [frobInner_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Symmetry of the Frobenius inner product: `⟨A, B⟩_F = ⟨B, A⟩_F`. -/
theorem frobInner_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp]
theorem frobInner_zero_left {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobInner 0 B = 0 := by simp [frobInner_eq_sum]

@[simp]
theorem frobInner_zero_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A 0 = 0 := by simp [frobInner_eq_sum]

@[simp]
theorem frobInner_neg_left {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner (-A) B = -frobInner A B := by simp [frobInner_eq_sum, Finset.sum_neg_distrib]

@[simp]
theorem frobInner_neg_right {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A (-B) = -frobInner A B := by simp [frobInner_eq_sum, Finset.sum_neg_distrib]

@[simp]
theorem frobInner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_eq_sum, mul_assoc, Finset.mul_sum]

@[simp]
theorem frobInner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner_eq_sum, mul_left_comm, Finset.mul_sum]

/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner_eq_sum, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Left subtraction linearity of `frobInner`. -/
theorem frobInner_sub_left {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  rw [sub_eq_add_neg, frobInner_add_left, frobInner_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `frobInner`. -/
theorem frobInner_sub_right {m n : Type*} [Fintype m] [Fintype n]
    (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  rw [sub_eq_add_neg, frobInner_add_right, frobInner_neg_right, ← sub_eq_add_neg]

/-- The dual norm of `‖·‖_{(1,n→1,m)}` under the Frobenius inner product:
`‖G‖_{(1,n→1,m)^*} = sup { ⟨G, D⟩_F | ‖D‖_{(1,n→1,m)} ≤ 1 }`. -/
noncomputable def tacoDualNorm {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : ℝ :=
  sSup {r : ℝ | ∃ D : Matrix m n ℝ, tacoNorm D ≤ 1 ∧ r = frobInner G D}

theorem tacoDualNorm_def {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    tacoDualNorm G = sSup {r : ℝ | ∃ D : Matrix m n ℝ, tacoNorm D ≤ 1 ∧ r = frobInner G D} :=
  rfl

private lemma frobInner_le_colMax_of_tacoNorm_le_one {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (G D : Matrix m n ℝ) (hD : tacoNorm D ≤ 1) :
    frobInner G D ≤
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
        ∑ j : n, ((Finset.univ.sup fun i : m ↦ ‖G i j‖₊ : NNReal) : ℝ) := by
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  rw [tacoNorm_eq_sup'] at hD
  have hD_col : ∀ j : n, ∑ i : m, |D i j| ≤ (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := by
    intro j
    have hj := Finset.le_sup' (fun k : n ↦ ∑ i : m, |D i k|) (Finset.mem_univ j)
    have h1 : ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * (∑ i : m, |D i j|) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hj (div_nonneg hn_pos.le hm_pos.le)).trans hD
    calc
      ∑ i : m, |D i j|
          = ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
              (((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * ∑ i : m, |D i j|) := by
            field_simp [hm_pos.ne', hn_pos.ne']
      _ ≤ ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * 1 := by gcongr
      _ = (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := mul_one _
  have hcol_le : ∀ j : n, ∀ i : m,
      |G i j| ≤ ((Finset.univ.sup fun r : m ↦ ‖G r j‖₊ : NNReal) : ℝ) := by
    intro j i
    simpa [coe_nnNorm] using
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r : m ↦ ‖G r j‖₊) (Finset.mem_univ i)))
  rw [frobInner_eq_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    ∑ i : m, G i j * D i j
        ≤ ∑ i : m, |G i j| * |D i j| :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ ((Finset.univ.sup fun r : m ↦ ‖G r j‖₊ : NNReal) : ℝ) * ∑ i : m, |D i j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcol_le j i) (abs_nonneg _)
    _ ≤ ((Finset.univ.sup fun r : m ↦ ‖G r j‖₊ : NNReal) : ℝ) *
          ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hD_col j) (NNReal.coe_nonneg _)
    _ = ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
          ((Finset.univ.sup fun r : m ↦ ‖G r j‖₊ : NNReal) : ℝ) := mul_comm _ _

/-- Explicit column-wise `ℓ^∞` sum formula for `tacoDualNorm G`:
`‖G‖_{(1,n→1,m)^*} = (m / n) * ∑ j, ‖g_j‖_∞`. -/
theorem tacoDualNorm_eq {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    tacoDualNorm G =
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
        ∑ j : n, ((Finset.univ.sup fun i : m ↦ ‖G i j‖₊ : NNReal) : ℝ) := by
  classical
  by_cases hm : IsEmpty m
  · have hS : {r : ℝ | ∃ D : Matrix m n ℝ, tacoNorm D ≤ 1 ∧ r = frobInner G D} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨D, _, rfl⟩; simp [frobInner_eq_sum],
        by rintro rfl; exact ⟨0, by simp, by simp⟩⟩
    have hcm : Fintype.card m = 0 := @Fintype.card_eq_zero m _ hm
    rw [tacoDualNorm_def, hS, csSup_singleton, hcm, Nat.cast_zero, zero_div, zero_mul]
  rw [not_isEmpty_iff] at hm
  by_cases hn : IsEmpty n
  · have hS : {r : ℝ | ∃ D : Matrix m n ℝ, tacoNorm D ≤ 1 ∧ r = frobInner G D} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨D, _, rfl⟩; simp [frobInner_eq_sum],
        by rintro rfl; exact ⟨0, by simp, by simp⟩⟩
    have hcn : Fintype.card n = 0 := @Fintype.card_eq_zero n _ hn
    rw [tacoDualNorm_def, hS, csSup_singleton, hcn, Nat.cast_zero, div_zero, zero_mul]
  rw [not_isEmpty_iff] at hn
  let target := ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
    ∑ j : n, ((Finset.univ.sup fun i : m ↦ ‖G i j‖₊ : NNReal) : ℝ)
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hbdd : BddAbove {r : ℝ | ∃ D : Matrix m n ℝ, tacoNorm D ≤ 1 ∧ r = frobInner G D} :=
    ⟨target, by rintro r ⟨D, hD, rfl⟩; exact frobInner_le_colMax_of_tacoNorm_le_one G D hD⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (mul_nonneg (div_nonneg hm_pos.le hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _))
    rintro r ⟨D, hD, rfl⟩; exact frobInner_le_colMax_of_tacoNorm_le_one G D hD
  · have hpick : ∀ j : n, ∃ i₀ : m,
        ((Finset.univ.sup fun r : m ↦ ‖G r j‖₊ : NNReal) : ℝ) = |G i₀ j| := by
      intro j
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun r : m ↦ ‖G r j‖₊)
      exact ⟨i₀, by simp [hi₀]⟩
    choose i_star hi_star using hpick
    let c := (Fintype.card m : ℝ) / (Fintype.card n : ℝ)
    let D₀ : Matrix m n ℝ := fun i j ↦ if i = i_star j then c * Real.sign (G i j) else 0
    have hD₀_norm : tacoNorm D₀ ≤ 1 := by
      rw [tacoNorm_eq_sup']
      have hc : 0 ≤ c := div_nonneg hm_pos.le hn_pos.le
      have hcol : ∀ j : n, ∑ i : m, |D₀ i j| ≤ c := by
        intro j
        calc
          ∑ i : m, |D₀ i j|
              = ∑ i : m, if i = i_star j then |c * Real.sign (G i j)| else 0 :=
                  Finset.sum_congr rfl fun i _ ↦ by dsimp [D₀]; split_ifs <;> simp
          _ = |c * Real.sign (G (i_star j) j)| := by simp [Finset.sum_ite_eq']
          _ = c * |Real.sign (G (i_star j) j)| := by rw [abs_mul, abs_of_nonneg hc]
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left (by
                rcases Real.sign_apply_eq (G (i_star j) j) with hs | hs | hs <;>
                  rw [hs] <;> norm_num) hc
          _ = c := mul_one _
      calc
        ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
            Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |D₀ i j|)
            ≤ ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * c := by
                gcongr; exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hcol j
        _ = 1 := by dsimp [c]; field_simp [hm_pos.ne', hn_pos.ne']
    have hD₀_inner : frobInner G D₀ = target := by
      rw [frobInner_eq_sum, Finset.sum_comm]
      calc
        ∑ j : n, ∑ i : m, G i j * D₀ i j
            = ∑ j : n, ∑ i : m,
                if i = i_star j then G i j * (c * Real.sign (G i j)) else 0 :=
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
                  dsimp [D₀]; split_ifs <;> simp
        _ = ∑ j : n, c * (G (i_star j) j * Real.sign (G (i_star j) j)) :=
                Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite_eq', mul_left_comm]
        _ = ∑ j : n, c * |G (i_star j) j| :=
                Finset.sum_congr rfl fun j _ ↦ by rw [mul_sign_self]
        _ = target := by
                dsimp [target, c]
                rw [← Finset.mul_sum]
                congr 1
                exact Finset.sum_congr rfl fun j _ ↦ (hi_star j).symm
    exact le_of_eq_of_le hD₀_inner.symm (le_csSup hbdd ⟨D₀, hD₀_norm, rfl⟩)

/-- `Finset.sup'` version of `tacoDualNorm_eq` on nonempty rows. -/
theorem tacoDualNorm_eq_sup' {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (G : Matrix m n ℝ) :
    tacoDualNorm G =
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
        ∑ j : n, Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ |G i j|) := by
  rw [tacoDualNorm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : m ↦ ‖G i j‖₊)
  apply le_antisymm
  · have hsup := Finset.le_sup' (fun i : m ↦ |G i j|) (Finset.mem_univ i₀)
    have heq : ((Finset.univ.sup fun i : m ↦ ‖G i j‖₊ : NNReal) : ℝ) = |G i₀ j| := by
      rw [hi₀]; simp
    exact heq ▸ hsup
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simpa [coe_nnNorm] using
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r : m ↦ ‖G r j‖₊) (Finset.mem_univ i)))

/-- `tacoDualNorm` is always nonnegative. -/
theorem tacoDualNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    0 ≤ tacoDualNorm G := by
  rw [tacoDualNorm_eq]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)

@[simp]
theorem tacoDualNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    tacoDualNorm (0 : Matrix m n ℝ) = 0 := by
  rw [tacoDualNorm_eq]; simp

/-- `tacoDualNorm` is absolutely homogeneous. -/
theorem tacoDualNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (G : Matrix m n ℝ) :
    tacoDualNorm (c • G) = |c| * tacoDualNorm G := by
  rw [tacoDualNorm_eq, tacoDualNorm_eq, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (Finset.univ.sup fun i : m ↦ ‖c‖₊ * ‖G i j‖₊) =
      ‖c‖₊ * Finset.univ.sup fun i : m ↦ ‖G i j‖₊ := by
    by_cases hm : IsEmpty m
    · simp
    rw [not_isEmpty_iff] at hm
    refine le_antisymm (Finset.sup_le fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun r : m ↦ ‖G r j‖₊) (Finset.mem_univ i))
        zero_le) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun r : m ↦ ‖G r j‖₊)
    rw [hi₀]
    exact Finset.le_sup (f := fun r : m ↦ ‖c‖₊ * ‖G r j‖₊) (Finset.mem_univ i₀)
  calc
    ((Finset.univ.sup fun i : m ↦ ‖(c • G) i j‖₊ : NNReal) : ℝ)
        = ((Finset.univ.sup fun i : m ↦ ‖c‖₊ * ‖G i j‖₊ : NNReal) : ℝ) := by
            congr 1
            exact Finset.sup_congr rfl fun i _ ↦ by simp [nnNorm_mul]
    _ = ((‖c‖₊ * Finset.univ.sup fun i : m ↦ ‖G i j‖₊ : NNReal) : ℝ) := by rw [h1]
    _ = |c| * ((Finset.univ.sup fun i : m ↦ ‖G i j‖₊ : NNReal) : ℝ) := by simp

/-- `tacoDualNorm` satisfies the triangle inequality. -/
theorem tacoDualNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    tacoDualNorm (A + B) ≤ tacoDualNorm A + tacoDualNorm B := by
  rw [tacoDualNorm_eq, tacoDualNorm_eq, tacoDualNorm_eq, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact_mod_cast (Finset.sup_le fun i _ ↦
    (nnNorm_add_le (A i j) (B i j)).trans (add_le_add
      (Finset.le_sup (f := fun r : m ↦ ‖A r j‖₊) (Finset.mem_univ i))
      (Finset.le_sup (f := fun r : m ↦ ‖B r j‖₊) (Finset.mem_univ i))))

/-- `tacoDualNorm G = 0 ↔ G = 0` on nonempty matrix dimensions. -/
theorem tacoDualNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (G : Matrix m n ℝ) :
    tacoDualNorm G = 0 ↔ G = 0 := by
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hscale : 0 < (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := div_pos hm_pos hn_pos
  rw [tacoDualNorm_eq_sup', mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hscale.ne'
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        Finset.le_sup'_of_le (fun r : m ↦ |G r j|)
          (Finset.mem_univ (Classical.arbitrary m)) (abs_nonneg _))] at h
      ext i j
      have hj := Finset.le_sup' (fun r : m ↦ |G r j|) (Finset.mem_univ i)
      rw [h j (Finset.mem_univ j)] at hj
      exact abs_nonpos_iff.mp hj
  · rintro rfl; right; simp

/-- Generalized Hölder / dual-norm inequality `|⟨G, D⟩_F| ≤ ‖G‖_{(1,n→1,m)^*} * ‖D‖_{(1,n→1,m)}`. -/
theorem abs_frobInner_le_tacoDualNorm_mul_tacoNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (G D : Matrix m n ℝ) :
    |frobInner G D| ≤ tacoDualNorm G * tacoNorm D := by
  by_cases hD : D = 0
  · subst hD; simp
  have hD_pos : 0 < tacoNorm D :=
    lt_of_le_of_ne (tacoNorm_nonneg D) (Ne.symm (mt (tacoNorm_eq_zero_iff D).mp hD))
  let Dhat : Matrix m n ℝ := (tacoNorm D)⁻¹ • D
  have hDhat_norm : tacoNorm Dhat ≤ 1 := by
    rw [tacoNorm_smul, abs_of_pos (inv_pos.mpr hD_pos), inv_mul_cancel₀ hD_pos.ne']
  have h_pos_bound : ∀ S : Matrix m n ℝ, tacoNorm S ≤ 1 → frobInner G S ≤ tacoDualNorm G := by
    intro S hS
    rw [tacoDualNorm_eq]
    exact frobInner_le_colMax_of_tacoNorm_le_one G S hS
  have h1 : frobInner G Dhat ≤ tacoDualNorm G := h_pos_bound Dhat hDhat_norm
  have h2 : frobInner G (-Dhat) ≤ tacoDualNorm G := by
    refine h_pos_bound (-Dhat) ?_
    rw [← neg_one_smul ℝ Dhat, tacoNorm_smul, abs_neg, abs_one, one_mul]
    exact hDhat_norm
  have habs_hat : |frobInner G Dhat| ≤ tacoDualNorm G :=
    abs_le.mpr ⟨by linarith [frobInner_neg_right G Dhat], h1⟩
  have hnorm_eq : frobInner G D = tacoNorm D * frobInner G Dhat := by
    dsimp [Dhat]
    rw [frobInner_smul_right, ← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul]
  rw [hnorm_eq, abs_mul, abs_of_pos hD_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right habs_hat hD_pos.le

/-- Frobenius upper bound `frobInner G D ≤ ‖G‖_{(1,n→1,m)^*} * ‖D‖_{(1,n→1,m)}`. -/
theorem frobInner_le_tacoDualNorm_mul_tacoNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (G D : Matrix m n ℝ) :
    frobInner G D ≤ tacoDualNorm G * tacoNorm D :=
  (le_abs_self _).trans (abs_frobInner_le_tacoDualNorm_mul_tacoNorm G D)

/-- Entrywise bound from `tacoDualNorm`: `|G i j| ≤ (n / m) * tacoDualNorm G`. -/
theorem abs_apply_le_tacoDualNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (G : Matrix m n ℝ) (i : m) (j : n) :
    |G i j| ≤ ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * tacoDualNorm G := by
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hle1 : |G i j| ≤ Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ |G r j|) :=
    Finset.le_sup' (fun r : m ↦ |G r j|) (Finset.mem_univ i)
  have hle2 : Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ |G r j|) ≤
      ∑ k : n, Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ |G r k|) :=
    Finset.single_le_sum (fun k _ ↦
      Finset.le_sup'_of_le (fun r : m ↦ |G r k|) (Finset.mem_univ i) (abs_nonneg _))
      (Finset.mem_univ j)
  rw [tacoDualNorm_eq_sup']
  calc
    |G i j| ≤ ∑ k : n, Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ |G r k|) :=
      hle1.trans hle2
    _ = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
          (((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
            ∑ k : n, Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ |G r k|)) := by
          field_simp [hm_pos.ne', hn_pos.ne']

end DualNorm

end Papers.arxiv_2610_02199
