module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader Hamdouni, Imed Basdouri, Mariem
   Jendoubi, Ahmed Zahari Abdou Damdji, "Splitting of operations for Hom-diassociative and
   Hom-triassociative Algebras", arXiv:2601.00040, https://arxiv.org/abs/2601.00040. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00040.Classification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Averaging Operator Matrices (`arXiv:2601.00040v2`, Section 4)

Formalization of the 2-dimensional and 3-dimensional averaging-operator matrix families from
Propositions 4.3 and 4.4 of A. Hamdouni, I. Basdouri, M. Jendoubi, and A. Z. A. Damdji,
*Splitting of operations for Hom-diassociative and Hom-triassociative Algebras*
(`arXiv:2601.00040v2`, `Homquadri_six_dendriformVersion2.tex`,
lines 1198–1476).

## Main declarations

- **2-dimensional operator families (Proposition 4.3)**: `twoDimD1Op1`, `twoDimD1Op2`,
  `twoDimD2Op1`, `twoDimD2Op2`, `twoDimD3Op1`, `twoDimD4Op1`, `twoDimD4Op2`, `twoDimD5Op1`, with
  exact entry characterizations `twoDimD1Op1_isAveragingOp_iff`, `twoDimD1Op2_isAveragingOp_iff`,
  `twoDimD2Op1_isAveragingOp_iff`, `twoDimD2Op2_isAveragingOp_iff`, unconditional proofs
  `twoDimD3Op1_isAveragingOp`, `twoDimD4Op1_isAveragingOp`, `twoDimD4Op2_isAveragingOp`, raw
  table verifications `twoDimD3Op1_isRawAveragingOp`, `twoDimD4Op1_isRawAveragingOp`,
  `twoDimD4Op2_isRawAveragingOp`, `twoDimD5Op1_isRawAveragingOp`, and full arbitrary-operator `↔`
  classifications `twoDimD1_isAveragingOp_iff`, `twoDimD2_isAveragingOp_iff`,
  `twoDimD3Zero_isAveragingOp_iff`, and `twoDimD4Zero_isAveragingOp_iff`.
- **3-dimensional operator families (Proposition 4.4)**: `threeDimD1Op1`–`threeDimD13Op2`, with
  unconditional averaging theorems for scalar multiples of the identity and shifts on `D₃`/`D₄`,
  exact `↔` characterizations on `D₁`, `D₅`, `D₁₀`, `D₁₁`, `D₁₂`, `D₁₃` (plus counterexamples
  `threeDimD13Op1_not_isAveragingOp`, `threeDimD13Op2_not_isAveragingOp`), full classification
  and non-exhaustiveness on `D₂` (`threeDimD2ExtraOp1`, `threeDimD2ExtraOp2`,
  `threeDimD2_isAveragingOp_iff`, `threeDimD2_not_exhaustive`) and `D₉` (`threeDimD9ExtraOp`,
  `threeDimD9ExtraOp_isAveragingOp`, `threeDimD9_not_exhaustive`), and raw/specialized
  characterizations for `D₆`, `D₇`, and `D₈` (`threeDimD6Op1_isRawAveragingOp`,
  `threeDimD6Op2_isRawAveragingOp_iff`, `threeDimD6Op3_isRawAveragingOp_iff`,
  `threeDimD7Op1_isRawAveragingOp`, `threeDimD7Op2_isRawAveragingOp_iff`,
  `threeDimD7Op3_isRawAveragingOp_iff`, `threeDimD8Op1_isRawAveragingOp_iff`,
  `threeDimD8Op2_isRawAveragingOp_iff`).

## Source correspondence

- `Homquadri_six_dendriformVersion2.tex` (Section 4):
  - Proposition 4.3 (lines 1198–1251) — `twoDimD1Op1`–`twoDimD5Op1`, entry characterizations, and
    full 2D classifications `twoDimD1_isAveragingOp_iff`–`twoDimD4Zero_isAveragingOp_iff`
  - Proposition 4.4 (lines 1254–1476) — `threeDimD1Op1`–`threeDimD13Op2` and their averaging
    theorems, plus `threeDimD2_isAveragingOp_iff`, `threeDimD2_not_exhaustive`, and
    `threeDimD9_not_exhaustive`

## Formalization Notes

- **Propositions 4.3 and 4.4 (lines 1198–1476)**: several listed operator families require
  additional entry/parameter relations to commute with `α` or satisfy the averaging identities
  (characterized by `↔` theorems below); in particular, `threeDimD1Op3 t₂₃` commutes with `α`
  for all `t₂₃` yet fails `precVdash` averaging when `t₂₃ ≠ 0`, both matrices listed for `D₁₃`
  fail `IsAveragingOp` for generic parameters (`threeDimD13Op1_isAveragingOp_iff`,
  `threeDimD13Op2_isAveragingOp_iff`), Proposition 4.4 omits valid non-scalar averaging operators
  on `D₂` and `D₉` (`threeDimD2_not_exhaustive`, `threeDimD9_not_exhaustive`), and Proposition 4.4
  also lists matrices under the non-algebraic raw tables `D₆`, `D₇(a)`, and `D₈`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00040

private lemma isAvg_zero {K : Type*} [Field K] {n : ℕ} (A : HomQuadriDendriform K (Fin n → K))
    (T : (Fin n → K) →ₗ[K] (Fin n → K)) (h : ∀ x i, T x i = 0) : A.IsAveragingOp T := by
  have hT : T = 0 := by apply LinearMap.ext; intro x; ext i; exact h x i
  rw [hT]; exact A.isAveragingOp_zero

private lemma isAvg_of {K : Type*} [Field K] {n : ℕ} (A : HomQuadriDendriform K (Fin n → K))
    (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (hc : ∀ x i, T (A.twist x) i = A.twist (T x) i)
    (h1 : ∀ x y i, A.precVdash (T x) (T y) i = T (A.precVdash (T x) y) i)
    (h2 : ∀ x y i, A.precVdash (T x) (T y) i = T (A.precVdash x (T y)) i)
    (h3 : ∀ x y i, A.precDashv (T x) (T y) i = T (A.precDashv (T x) y) i)
    (h4 : ∀ x y i, A.precDashv (T x) (T y) i = T (A.precDashv x (T y)) i)
    (h5 : ∀ x y i, A.succVdash (T x) (T y) i = T (A.succVdash (T x) y) i)
    (h6 : ∀ x y i, A.succVdash (T x) (T y) i = T (A.succVdash x (T y)) i)
    (h7 : ∀ x y i, A.succDashv (T x) (T y) i = T (A.succDashv (T x) y) i)
    (h8 : ∀ x y i, A.succDashv (T x) (T y) i = T (A.succDashv x (T y)) i) :
    A.IsAveragingOp T :=
  ⟨fun x ↦ funext (hc x), fun x y ↦ funext (h1 x y), fun x y ↦ funext (h2 x y),
    fun x y ↦ funext (h3 x y), fun x y ↦ funext (h4 x y), fun x y ↦ funext (h5 x y),
    fun x y ↦ funext (h6 x y), fun x y ↦ funext (h7 x y), fun x y ↦ funext (h8 x y)⟩

private lemma isRawAvg_of {K : Type*} [Field K] {n : ℕ} (A : RawHomQuadriDendriform K (Fin n → K))
    (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (hc : ∀ x i, T (A.twist x) i = A.twist (T x) i)
    (h1 : ∀ x y i, A.precVdash (T x) (T y) i = T (A.precVdash (T x) y) i)
    (h2 : ∀ x y i, A.precVdash (T x) (T y) i = T (A.precVdash x (T y)) i)
    (h3 : ∀ x y i, A.precDashv (T x) (T y) i = T (A.precDashv (T x) y) i)
    (h4 : ∀ x y i, A.precDashv (T x) (T y) i = T (A.precDashv x (T y)) i)
    (h5 : ∀ x y i, A.succVdash (T x) (T y) i = T (A.succVdash (T x) y) i)
    (h6 : ∀ x y i, A.succVdash (T x) (T y) i = T (A.succVdash x (T y)) i)
    (h7 : ∀ x y i, A.succDashv (T x) (T y) i = T (A.succDashv (T x) y) i)
    (h8 : ∀ x y i, A.succDashv (T x) (T y) i = T (A.succDashv x (T y)) i) :
    A.IsAveragingOp T :=
  ⟨fun x ↦ funext (hc x), fun x y ↦ funext (h1 x y), fun x y ↦ funext (h2 x y),
    fun x y ↦ funext (h3 x y), fun x y ↦ funext (h4 x y), fun x y ↦ funext (h5 x y),
    fun x y ↦ funext (h6 x y), fun x y ↦ funext (h7 x y), fun x y ↦ funext (h8 x y)⟩

private lemma eq_mkMat2 {K : Type*} [Field K] (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    T = mkMat2 (T (basis2 K 0) 0) (T (basis2 K 1) 0)
          (T (basis2 K 0) 1) (T (basis2 K 1) 1) := by
  apply LinearMap.ext; intro x; ext i
  have hx : x = x 0 • basis2 K 0 + x 1 • basis2 K 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul]
  fin_cases i <;> simp [mul_comm]

private lemma exists_mkMat2 {K : Type*} [Field K] (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    ∃ t11 t12 t21 t22 : K, T = mkMat2 t11 t12 t21 t22 :=
  ⟨_, _, _, _, eq_mkMat2 T⟩

private lemma eq_mkMat3 {K : Type*} [Field K] (T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) :
    T = mkMat3 (T (basis3 K 0) 0) (T (basis3 K 1) 0) (T (basis3 K 2) 0)
          (T (basis3 K 0) 1) (T (basis3 K 1) 1) (T (basis3 K 2) 1)
          (T (basis3 K 0) 2) (T (basis3 K 1) 2) (T (basis3 K 2) 2) := by
  apply LinearMap.ext; intro x; ext i
  have hx : x = x 0 • basis3 K 0 + x 1 • basis3 K 1 + x 2 • basis3 K 2 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  fin_cases i <;> simp [mul_comm]

private lemma exists_mkMat3 {K : Type*} [Field K] (T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) :
    ∃ t11 t12 t13 t21 t22 t23 t31 t32 t33 : K,
      T = mkMat3 t11 t12 t13 t21 t22 t23 t31 t32 t33 :=
  ⟨_, _, _, _, _, _, _, _, _, eq_mkMat3 T⟩

/-! ### 1. 2-Dimensional Averaging Operator Matrices -/

section TwoDimOps

variable {K : Type*} [Field K]

/-- First operator family for 2D `D₁` and `D₂`: `[[t₁₁, 0], [t₂₁, t₁₁]]`. -/
def twoDimD1Op1 (t11 t21 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := mkMat2 t11 0 t21 t11
/-- Second operator family for 2D `D₁` and `D₂`: `[[0, 0], [t₂₁, t₂₂]]`. -/
def twoDimD1Op2 (t21 t22 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := mkMat2 0 0 t21 t22
/-- First operator family for 2D `D₂` (alias of `twoDimD1Op1`). -/
abbrev twoDimD2Op1 (t11 t21 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := twoDimD1Op1 t11 t21
/-- Second operator family for 2D `D₂` (alias of `twoDimD1Op2`). -/
abbrev twoDimD2Op2 (t21 t22 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := twoDimD1Op2 t21 t22
/-- Operator family for 2D `D₃`: `[[t₂₂, 0], [0, t₂₂]]`. -/
def twoDimD3Op1 (t22 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := t22 • LinearMap.id
/-- First operator family for 2D `D₄`: `[[t₁₁, 0], [0, t₁₁]]`. -/
def twoDimD4Op1 (t11 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := t11 • LinearMap.id
/-- Second operator family for 2D `D₄`: `[[0, t₁₂], [0, 0]]`. -/
def twoDimD4Op2 (t12 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := mkMat2 0 t12 0 0
/-- Operator family for 2D `D₅`: `[[t₂₂, 0], [0, t₂₂]]`. -/
def twoDimD5Op1 (t22 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := t22 • LinearMap.id

@[simp, grind =] theorem twoDimD1Op1_apply (t11 t21 : K) (x : Fin 2 → K) (i : Fin 2) :
    twoDimD1Op1 t11 t21 x i = if i = 0 then t11 * x 0 else t21 * x 0 + t11 * x 1 := by
  fin_cases i <;> simp [twoDimD1Op1]
@[simp, grind =] theorem twoDimD1Op2_apply (t21 t22 : K) (x : Fin 2 → K) (i : Fin 2) :
    twoDimD1Op2 t21 t22 x i = if i = 0 then 0 else t21 * x 0 + t22 * x 1 := by
  fin_cases i <;> simp [twoDimD1Op2]
@[simp, grind =] theorem twoDimD3Op1_apply (t22 : K) (x : Fin 2 → K) (i : Fin 2) :
    twoDimD3Op1 t22 x i = t22 * x i := by simp [twoDimD3Op1]
@[simp, grind =] theorem twoDimD4Op1_apply (t11 : K) (x : Fin 2 → K) (i : Fin 2) :
    twoDimD4Op1 t11 x i = t11 * x i := by simp [twoDimD4Op1]
@[simp, grind =] theorem twoDimD4Op2_apply (t12 : K) (x : Fin 2 → K) (i : Fin 2) :
    twoDimD4Op2 t12 x i = if i = 0 then t12 * x 1 else 0 := by fin_cases i <;> simp [twoDimD4Op2]
@[simp, grind =] theorem twoDimD5Op1_apply (t22 : K) (x : Fin 2 → K) (i : Fin 2) :
    twoDimD5Op1 t22 x i = t22 * x i := by simp [twoDimD5Op1]

/-- Scalar multiple of the identity `twoDimD3Op1 t22` is an averaging operator on `twoDimD3Zero`. -/
theorem twoDimD3Op1_isAveragingOp (t22 : K) :
    (twoDimD3Zero (K := K)).IsAveragingOp (twoDimD3Op1 t22) :=
  (twoDimD3Zero (K := K)).isAveragingOp_smul_id t22

/-- `twoDimD3Op1 t22` is a raw averaging operator on `twoDimD3Raw b` for all `b, t22`. -/
theorem twoDimD3Op1_isRawAveragingOp (b t22 : K) :
    (twoDimD3Raw b).IsAveragingOp (twoDimD3Op1 t22) :=
  (twoDimD3Raw b).isAveragingOp_smul_id t22

/-- Scalar multiple of the identity `twoDimD4Op1 t11` is an averaging operator on `twoDimD4Zero`. -/
theorem twoDimD4Op1_isAveragingOp (t11 : K) :
    (twoDimD4Zero (K := K)).IsAveragingOp (twoDimD4Op1 t11) :=
  (twoDimD4Zero (K := K)).isAveragingOp_smul_id t11

/-- `twoDimD4Op1 t11` is a raw averaging operator on `twoDimD4Raw γ` for all `γ, t11`. -/
theorem twoDimD4Op1_isRawAveragingOp (γ t11 : K) :
    (twoDimD4Raw γ).IsAveragingOp (twoDimD4Op1 t11) :=
  (twoDimD4Raw γ).isAveragingOp_smul_id t11

/-- The shift `twoDimD4Op2 t12` is an averaging operator on `twoDimD4Zero`. -/
theorem twoDimD4Op2_isAveragingOp (t12 : K) :
    (twoDimD4Zero (K := K)).IsAveragingOp (twoDimD4Op2 t12) := by
  apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp

/-- `twoDimD4Op2 t12` is a raw averaging operator on `twoDimD4Raw γ` for all `γ, t12`. -/
theorem twoDimD4Op2_isRawAveragingOp (γ t12 : K) :
    (twoDimD4Raw γ).IsAveragingOp (twoDimD4Op2 t12) := by
  apply isRawAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp

/-- `twoDimD5Op1 t22` is a raw averaging operator on `twoDimD5Raw η`. -/
theorem twoDimD5Op1_isRawAveragingOp (η t22 : K) :
    (twoDimD5Raw η).IsAveragingOp (twoDimD5Op1 t22) :=
  (twoDimD5Raw η).isAveragingOp_smul_id t22

/-- `twoDimD1Op1 t11 t21` is an averaging operator on `twoDimD1 a` iff `t21 = 0`. -/
theorem twoDimD1Op1_isAveragingOp_iff [CharZero K] (a t11 t21 : K) :
    (twoDimD1 a).IsAveragingOp (twoDimD1Op1 t11 t21) ↔ t21 = 0 := by
  constructor
  · intro h; have h0 := congrFun (h.comm_twist (basis2 K 0)) 0; simp at h0; linear_combination -h0
  · rintro rfl; apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp <;> ring

/-- `twoDimD1Op2 t21 t22` is an averaging operator on `twoDimD1 a` iff `t21 = 0 ∧ t22 = 0`. -/
theorem twoDimD1Op2_isAveragingOp_iff [CharZero K] (a t21 t22 : K) :
    (twoDimD1 a).IsAveragingOp (twoDimD1Op2 t21 t22) ↔ t21 = 0 ∧ t22 = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using (congrFun (h.comm_twist (basis2 K 0)) 0).symm,
      by simpa using (congrFun (h.comm_twist (basis2 K 1)) 0).symm⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp

/-- `twoDimD2Op1 t11 t21` is an averaging operator on `twoDimD2 a` iff `a * t21 = 0`. -/
theorem twoDimD2Op1_isAveragingOp_iff (a t11 t21 : K) :
    (twoDimD2 a).IsAveragingOp (twoDimD2Op1 t11 t21) ↔ a * t21 = 0 := by
  constructor
  · intro h; have h0 := congrFun (h.comm_twist (basis2 K 0)) 1
    simp only [twoDimD1Op1_apply, twoDimD2_twist_apply, basis2_apply] at h0
    norm_num at h0; exact mul_eq_zero.mpr (Or.symm h0)
  · intro h; rcases mul_eq_zero.mp h with rfl | rfl <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp <;> ring)

/-- `twoDimD2Op2 t21 t22` is an averaging operator on `twoDimD2 a` iff `a * t21 = 0`. -/
theorem twoDimD2Op2_isAveragingOp_iff (a t21 t22 : K) :
    (twoDimD2 a).IsAveragingOp (twoDimD2Op2 t21 t22) ↔ a * t21 = 0 := by
  constructor
  · intro h; have h0 := congrFun (h.comm_twist (basis2 K 0)) 1
    simp only [twoDimD1Op2_apply, twoDimD2_twist_apply, basis2_apply] at h0
    norm_num at h0; exact mul_eq_zero.mpr (Or.symm h0)
  · intro h; rcases mul_eq_zero.mp h with rfl | rfl <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp)

/-- Full classification of averaging operators on `twoDimD1 a`: an arbitrary linear endomorphism `T`
is an averaging operator if and only if `T = twoDimD1Op1 t11 0` for some `t11 : K`. -/
theorem twoDimD1_isAveragingOp_iff [CharZero K] (a : K) (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    (twoDimD1 a).IsAveragingOp T ↔ ∃ t11 : K, T = twoDimD1Op1 t11 0 := by
  constructor
  · intro h
    obtain ⟨t11, t12, t21, t22, rfl⟩ := exists_mkMat2 T
    have hc0 := congrFun (h.comm_twist (basis2 K 1)) 0
    have hc1 := congrFun (h.comm_twist (basis2 K 1)) 1
    have hp := congrFun (h.precVdash_left (basis2 K 1) (basis2 K 0)) 0
    simp only [mkMat2_apply, twoDimD1_twist_apply, twoDimD1_precVdash_apply, basis2_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc0 hc1 hp
    have ht22 : t22 = t11 := by linear_combination -hc0
    have ht21 : t21 = 0 := by linear_combination hc1
    have ht12 : t12 = 0 := mul_self_eq_zero.mp (by linear_combination -hp)
    exact ⟨t11, by rw [ht12, ht21, ht22]; rfl⟩
  · rintro ⟨t11, rfl⟩
    exact (twoDimD1Op1_isAveragingOp_iff a t11 0).mpr rfl

/-- Full classification of averaging operators on `twoDimD2 a`: an arbitrary linear endomorphism `T`
is an averaging operator if and only if `T = twoDimD2Op1 t11 t21` or `T = twoDimD2Op2 t21 t22`
with `a * t21 = 0`. -/
theorem twoDimD2_isAveragingOp_iff (a : K) (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    (twoDimD2 a).IsAveragingOp T ↔
      (∃ t11 t21 : K, a * t21 = 0 ∧ T = twoDimD2Op1 t11 t21) ∨
      (∃ t21 t22 : K, a * t21 = 0 ∧ T = twoDimD2Op2 t21 t22) := by
  constructor
  · intro h
    obtain ⟨t11, t12, t21, t22, rfl⟩ := exists_mkMat2 T
    have hp0 := congrFun (h.precVdash_left (basis2 K 1) (basis2 K 0)) 0
    simp only [mkMat2_apply, twoDimD2_precVdash_apply, basis2_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp0
    obtain rfl : t12 = 0 := mul_self_eq_zero.mp (by linear_combination -hp0)
    have hp1 := congrFun (h.precVdash_left (basis2 K 0) (basis2 K 0)) 1
    simp only [mkMat2_apply, twoDimD2_precVdash_apply, basis2_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp1
    have hfac : t11 * (t11 - t22) = 0 := by linear_combination hp1
    rcases mul_eq_zero.mp hfac with rfl | hsub
    · exact Or.inr ⟨t21, t22, (twoDimD2Op2_isAveragingOp_iff a t21 t22).mp h, rfl⟩
    · have ht : t22 = t11 := by linear_combination -hsub
      rw [ht] at h
      exact Or.inl ⟨t11, t21, (twoDimD2Op1_isAveragingOp_iff a t11 t21).mp h, by rw [ht]; rfl⟩
  · rintro (⟨t11, t21, ha, rfl⟩ | ⟨t21, t22, ha, rfl⟩)
    · exact (twoDimD2Op1_isAveragingOp_iff a t11 t21).mpr ha
    · exact (twoDimD2Op2_isAveragingOp_iff a t21 t22).mpr ha

/-- Full classification of averaging operators on `twoDimD3Zero`: an arbitrary linear endomorphism
`T` is an averaging operator if and only if `T = twoDimD3Op1 t22` for some `t22 : K`. -/
theorem twoDimD3Zero_isAveragingOp_iff (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    (twoDimD3Zero (K := K)).IsAveragingOp T ↔ ∃ t22 : K, T = twoDimD3Op1 t22 := by
  constructor
  · intro h
    obtain ⟨t11, t12, t21, t22, rfl⟩ := exists_mkMat2 T
    have hs := congrFun (h.succVdash_right (basis2 K 1) (basis2 K 1)) 0
    simp only [mkMat2_apply, twoDimD3Zero_succVdash_apply, basis2_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hs
    obtain rfl : t12 = 0 := mul_self_eq_zero.mp (by linear_combination hs)
    have hs0 := congrFun (h.succVdash_left (basis2 K 0) (basis2 K 0)) 1
    have hp0 := congrFun (h.precVdash_left (basis2 K 0) (basis2 K 0)) 1
    simp only [mkMat2_apply, twoDimD3Zero_succVdash_apply, twoDimD3Zero_precVdash_apply,
      basis2_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hs0 hp0
    obtain rfl : t21 = 0 := mul_self_eq_zero.mp (by linear_combination hs0 - hp0)
    have hpr := congrFun (h.precVdash_right (basis2 K 1) (basis2 K 0)) 0
    have hpd := congrFun (h.precDashv_left (basis2 K 1) (basis2 K 1)) 0
    simp only [mkMat2_apply, twoDimD3Zero_precVdash_apply, twoDimD3Zero_precDashv_apply,
      basis2_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hpr hpd
    have hd : t11 - t22 = 0 := mul_self_eq_zero.mp (by linear_combination -hpr + hpd)
    have ht : t22 = t11 := by linear_combination -hd
    rw [ht]
    exact ⟨t11, by apply LinearMap.ext; intro x; ext i; fin_cases i <;> simp⟩
  · rintro ⟨t22, rfl⟩
    exact twoDimD3Op1_isAveragingOp t22

/-- Full classification of averaging operators on `twoDimD4Zero`: an arbitrary linear endomorphism
`T` is an averaging operator if and only if `T = twoDimD4Op1 t11` or `T = twoDimD4Op2 t12`. -/
theorem twoDimD4Zero_isAveragingOp_iff (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    (twoDimD4Zero (K := K)).IsAveragingOp T ↔
      (∃ t11 : K, T = twoDimD4Op1 t11) ∨ (∃ t12 : K, T = twoDimD4Op2 t12) := by
  constructor
  · intro h
    obtain ⟨t11, t12, t21, t22, rfl⟩ := exists_mkMat2 T
    have hc0 := congrFun (h.comm_twist (basis2 K 0)) 0
    have hc1 := congrFun (h.comm_twist (basis2 K 1)) 0
    simp only [mkMat2_apply, twoDimD4Zero_twist_apply, basis2_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc0 hc1
    obtain rfl : t21 = 0 := by linear_combination -hc0
    have ht22 : t22 = t11 := by linear_combination -hc1
    rw [ht22] at h
    have hp := congrFun (h.precVdash_right (basis2 K 1) (basis2 K 1)) 0
    simp only [mkMat2_apply, twoDimD4Zero_precVdash_apply, basis2_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp
    have hfac : t12 * t11 = 0 := by linear_combination hp
    rcases mul_eq_zero.mp hfac with rfl | rfl
    · rw [ht22]
      exact Or.inl ⟨t11, by apply LinearMap.ext; intro x; ext i; fin_cases i <;> simp⟩
    · rw [ht22]
      exact Or.inr ⟨t12, rfl⟩
  · rintro (⟨t11, rfl⟩ | ⟨t12, rfl⟩)
    · exact twoDimD4Op1_isAveragingOp t11
    · exact twoDimD4Op2_isAveragingOp t12

end TwoDimOps

/-! ### 2. 3-Dimensional Averaging Operator Matrices -/

section ThreeDimOps

variable {K : Type*} [Field K]

/-- First operator for 3D `D₁`: `t₁₁ I`. -/
def threeDimD1Op1 (t11 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t11 • LinearMap.id
/-- Second operator for 3D `D₁`: `[[0,0,0],[0,t₂₂,t₂₃],[0,0,0]]`. -/
def threeDimD1Op2 (t22 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 0 0 t22 t23 0 0 0
/-- Third operator for 3D `D₁`: `[[0,0,0],[0,0,0],[0,0,t₂₃]]`. -/
def threeDimD1Op3 (t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 0 0 0 0 0 0 t23
/-- Operator for 3D `D₂`: `t₂₂ I`. -/
def threeDimD2Op1 (t22 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t22 • LinearMap.id
/-- First operator for 3D `D₃`: `t₃₃ I`. -/
def threeDimD3Op1 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t33 • LinearMap.id
/-- Second operator for 3D `D₃`: `[[0,t₁₂,0],[0,0,0],[0,0,0]]`. -/
def threeDimD3Op2 (t12 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 t12 0 0 0 0 0 0 0
/-- First operator for 3D `D₄`: `t₂₂ I`. -/
def threeDimD4Op1 (t22 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t22 • LinearMap.id
/-- Second operator for 3D `D₄`: `[[0,0,t₁₃],[0,0,0],[0,0,0]]`. -/
def threeDimD4Op2 (t13 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 t13 0 0 0 0 0 0
/-- First operator for 3D `D₅`: `t₃₃ I`. -/
def threeDimD5Op1 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t33 • LinearMap.id
/-- Second operator for 3D `D₅`: `[[t₁₁,0,t₁₃],[0,0,0],[0,0,0]]`. -/
def threeDimD5Op2 (t11 t13 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 t11 0 t13 0 0 0 0 0 0
/-- Third operator for 3D `D₅`: `[[0,0,0],[0,t₂₂,0],[0,0,0]]`. -/
def threeDimD5Op3 (t22 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 0 0 t22 0 0 0 0
/-- First operator for 3D `D₆`: `t₂₂ I`. -/
def threeDimD6Op1 (t22 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t22 • LinearMap.id
/-- Second operator for 3D `D₆` over `ℂ`: `[[0,0,0],[t₂₁,t₂₂,0],[i t₂₁,i t₂₂,0]]`. -/
def threeDimD6Op2 (t21 t22 : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMat3 0 0 0 t21 t22 0 (Complex.I * t21) (Complex.I * t22) 0
/-- Third operator for 3D `D₆`: `[[0,0,0],[0,0,0],[0,0,t₃₃]]`. -/
def threeDimD6Op3 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 0 0 0 0 0 0 t33
/-- First operator for 3D `D₇`: `t₃₃ I`. -/
def threeDimD7Op1 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t33 • LinearMap.id
/-- Second operator for 3D `D₇`: `[[0,-t₃₃,0],[0,t₃₃,0],[0,t₃₃,0]]`. -/
def threeDimD7Op2 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 (-t33) 0 0 t33 0 0 t33 0
/-- Third operator for 3D `D₇`: `[[0,0,0],[0,0,0],[0,0,t₃₃]]`. -/
def threeDimD7Op3 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 0 0 0 0 0 0 t33
/-- First operator for 3D `D₈`:
`[[t₁₁, 0, t₁₃], [t₂₁, t₂₂, t₂₃], [t₂₂ - t₁₁, 0, t₂₂ - t₁₃]]`. -/
def threeDimD8Op1 (t11 t13 t21 t22 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t11 0 t13 t21 t22 t23 (t22 - t11) 0 (t22 - t13)
/-- Second operator for 3D `D₈`:
`[[t₁₁, -t₁₂, t₁₃], [t₂₁, t₂₂, t₂₃], [-t₁₁, -t₁₂, -t₁₃]]`. -/
def threeDimD8Op2 (t11 t12 t13 t21 t22 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t11 (-t12) t13 t21 t22 t23 (-t11) (-t12) (-t13)
/-- Operator for 3D `D₉`: `t₃₃ I`. -/
def threeDimD9Op1 (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t33 • LinearMap.id
/-- First operator for 3D `D₁₀`: `[[t₃₃,0,0],[0,t₃₃,t₂₃],[0,0,t₃₃]]`. -/
def threeDimD10Op1 (t33 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t33 0 0 0 t33 t23 0 0 t33
/-- Second operator for 3D `D₁₀`: `[[0,0,t₁₃],[0,0,t₂₃],[0,0,0]]`. -/
def threeDimD10Op2 (t13 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 t13 0 0 t23 0 0 0
/-- Third operator for 3D `D₁₀`: `[[t₃₃,0,0],[0,0,t₂₃],[0,0,t₃₃]]`. -/
def threeDimD10Op3 (t33 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t33 0 0 0 0 t23 0 0 t33
/-- Fourth operator for 3D `D₁₀`: `[[0,0,0],[t₂₁,t₂₂,t₂₃],[0,0,0]]`. -/
def threeDimD10Op4 (t21 t22 t23 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 0 0 0 t21 t22 t23 0 0 0
/-- First operator for 3D `D₁₁`: `t₂₂ I`. -/
def threeDimD11Op1 (t22 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t22 • LinearMap.id
/-- Second operator for 3D `D₁₁`: `[[0,0,0],[0,0,0],[0,t₃₂,0]]`. -/
def threeDimD11Op2 (t32 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 0 0 0 0 0 0 t32 0
/-- Third operator for 3D `D₁₁`: `[[0,-t₂₂,0],[0,t₂₂,0],[0,t₂₂,0]]`. -/
def threeDimD11Op3 (t22 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 0 (-t22) 0 0 t22 0 0 t22 0
/-- Fourth operator for 3D `D₁₁`: `[[0,0,0],[0,0,0],[-t₃₃,t₃₂,t₃₃]]`. -/
def threeDimD11Op4 (t32 t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 0 0 0 0 0 0 (-t33) t32 t33
/-- First operator for 3D `D₁₂`: `t₁₁ I`. -/
def threeDimD12Op1 (t11 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := t11 • LinearMap.id
/-- Second operator for 3D `D₁₂`: `[[0,t₁₂,t₁₃],[0,0,0],[0,0,0]]`. -/
def threeDimD12Op2 (t12 t13 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := mkMat3 0 t12 t13 0 0 0 0 0 0
/-- First operator for 3D `D₁₃`: `[[t₁₁,t₁₂,t₁₃],[-t₁₁,-t₁₂,-t₃₁],[t₃₁,t₃₂,t₃₃]]`. -/
def threeDimD13Op1 (t11 t12 t13 t31 t32 t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t11 t12 t13 (-t11) (-t12) (-t31) t31 t32 t33
/-- Second operator for 3D `D₁₃`:
`[[t₁₁,t₁₂,0],[t₂₁,t₁₁-t₁₂+t₂₁,0],[t₁₂,t₃₂,t₁₁+t₂₂]]`. -/
def threeDimD13Op2 (t11 t12 t21 t22 t32 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t11 t12 0 t21 (t11 - t12 + t21) 0 t12 t32 (t11 + t22)

@[simp, grind =] theorem threeDimD1Op1_apply (t11 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD1Op1 t11 x i = t11 * x i := by simp [threeDimD1Op1]
@[simp, grind =] theorem threeDimD1Op2_apply (t22 t23 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD1Op2 t22 t23 x i = if i = 1 then t22 * x 1 + t23 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD1Op2]
@[simp, grind =] theorem threeDimD1Op3_apply (t23 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD1Op3 t23 x i = if i = 2 then t23 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD1Op3]
@[simp, grind =] theorem threeDimD2Op1_apply (t22 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD2Op1 t22 x i = t22 * x i := by simp [threeDimD2Op1]
@[simp, grind =] theorem threeDimD3Op1_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD3Op1 t33 x i = t33 * x i := by simp [threeDimD3Op1]
@[simp, grind =] theorem threeDimD3Op2_apply (t12 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD3Op2 t12 x i = if i = 0 then t12 * x 1 else 0 := by
  fin_cases i <;> simp [threeDimD3Op2]
@[simp, grind =] theorem threeDimD4Op1_apply (t22 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD4Op1 t22 x i = t22 * x i := by simp [threeDimD4Op1]
@[simp, grind =] theorem threeDimD4Op2_apply (t13 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD4Op2 t13 x i = if i = 0 then t13 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD4Op2]
@[simp, grind =] theorem threeDimD5Op1_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD5Op1 t33 x i = t33 * x i := by simp [threeDimD5Op1]
@[simp, grind =] theorem threeDimD5Op2_apply (t11 t13 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD5Op2 t11 t13 x i = if i = 0 then t11 * x 0 + t13 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD5Op2]
@[simp, grind =] theorem threeDimD5Op3_apply (t22 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD5Op3 t22 x i = if i = 1 then t22 * x 1 else 0 := by
  fin_cases i <;> simp [threeDimD5Op3]
@[simp, grind =] theorem threeDimD6Op1_apply (t22 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD6Op1 t22 x i = t22 * x i := by simp [threeDimD6Op1]
@[simp, grind =] theorem threeDimD6Op2_apply (t21 t22 : ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    threeDimD6Op2 t21 t22 x i = match i with
      | 0 => 0 | 1 => t21 * x 0 + t22 * x 1
      | 2 => Complex.I * t21 * x 0 + Complex.I * t22 * x 1 := by
  fin_cases i <;> simp [threeDimD6Op2]
@[simp, grind =] theorem threeDimD6Op3_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD6Op3 t33 x i = if i = 2 then t33 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD6Op3]
@[simp, grind =] theorem threeDimD7Op1_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD7Op1 t33 x i = t33 * x i := by simp [threeDimD7Op1]
@[simp, grind =] theorem threeDimD7Op2_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD7Op2 t33 x i = if i = 0 then -(t33 * x 1) else t33 * x 1 := by
  fin_cases i <;> simp [threeDimD7Op2]
@[simp, grind =] theorem threeDimD7Op3_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD7Op3 t33 x i = if i = 2 then t33 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD7Op3]
@[simp, grind =] theorem threeDimD8Op1_apply (t11 t13 t21 t22 t23 : K) (x : Fin 3 → K)
    (i : Fin 3) : threeDimD8Op1 t11 t13 t21 t22 t23 x i = match i with
      | 0 => t11 * x 0 + t13 * x 2 | 1 => t21 * x 0 + t22 * x 1 + t23 * x 2
      | 2 => (t22 - t11) * x 0 + (t22 - t13) * x 2 := by fin_cases i <;> simp [threeDimD8Op1]
@[simp, grind =] theorem threeDimD8Op2_apply (t11 t12 t13 t21 t22 t23 : K) (x : Fin 3 → K)
    (i : Fin 3) : threeDimD8Op2 t11 t12 t13 t21 t22 t23 x i = match i with
      | 0 => t11 * x 0 - t12 * x 1 + t13 * x 2 | 1 => t21 * x 0 + t22 * x 1 + t23 * x 2
      | 2 => -(t11 * x 0) - t12 * x 1 - t13 * x 2 := by
  fin_cases i <;> simp [threeDimD8Op2]; all_goals ring
@[simp, grind =] theorem threeDimD9Op1_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD9Op1 t33 x i = t33 * x i := by simp [threeDimD9Op1]
@[simp, grind =] theorem threeDimD10Op1_apply (t33 t23 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD10Op1 t33 t23 x i = match i with
      | 0 => t33 * x 0 | 1 => t33 * x 1 + t23 * x 2 | 2 => t33 * x 2 := by
  fin_cases i <;> simp [threeDimD10Op1]
@[simp, grind =] theorem threeDimD10Op2_apply (t13 t23 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD10Op2 t13 t23 x i = match i with | 0 => t13 * x 2 | 1 => t23 * x 2 | 2 => 0 := by
  fin_cases i <;> simp [threeDimD10Op2]
@[simp, grind =] theorem threeDimD10Op3_apply (t33 t23 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD10Op3 t33 t23 x i = match i with
      | 0 => t33 * x 0 | 1 => t23 * x 2 | 2 => t33 * x 2 := by fin_cases i <;> simp [threeDimD10Op3]
@[simp, grind =] theorem threeDimD10Op4_apply (t21 t22 t23 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD10Op4 t21 t22 t23 x i = if i = 1 then t21 * x 0 + t22 * x 1 + t23 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD10Op4]
@[simp, grind =] theorem threeDimD11Op1_apply (t22 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD11Op1 t22 x i = t22 * x i := by simp [threeDimD11Op1]
@[simp, grind =] theorem threeDimD11Op2_apply (t32 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD11Op2 t32 x i = if i = 2 then t32 * x 1 else 0 := by
  fin_cases i <;> simp [threeDimD11Op2]
@[simp, grind =] theorem threeDimD11Op3_apply (t22 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD11Op3 t22 x i = if i = 0 then -(t22 * x 1) else t22 * x 1 := by
  fin_cases i <;> simp [threeDimD11Op3]
@[simp, grind =] theorem threeDimD11Op4_apply (t32 t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD11Op4 t32 t33 x i = if i = 2 then -(t33 * x 0) + t32 * x 1 + t33 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD11Op4]
@[simp, grind =] theorem threeDimD12Op1_apply (t11 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD12Op1 t11 x i = t11 * x i := by simp [threeDimD12Op1]
@[simp, grind =] theorem threeDimD12Op2_apply (t12 t13 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD12Op2 t12 t13 x i = if i = 0 then t12 * x 1 + t13 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD12Op2]
@[simp, grind =] theorem threeDimD13Op1_apply (t11 t12 t13 t31 t32 t33 : K) (x : Fin 3 → K)
    (i : Fin 3) : threeDimD13Op1 t11 t12 t13 t31 t32 t33 x i = match i with
      | 0 => t11 * x 0 + t12 * x 1 + t13 * x 2 | 1 => -(t11 * x 0) - t12 * x 1 - t31 * x 2
      | 2 => t31 * x 0 + t32 * x 1 + t33 * x 2 := by
  fin_cases i <;> simp [threeDimD13Op1]; ring
@[simp, grind =] theorem threeDimD13Op2_apply (t11 t12 t21 t22 t32 : K) (x : Fin 3 → K)
    (i : Fin 3) : threeDimD13Op2 t11 t12 t21 t22 t32 x i = match i with
      | 0 => t11 * x 0 + t12 * x 1 | 1 => t21 * x 0 + (t11 - t12 + t21) * x 1
      | 2 => t12 * x 0 + t32 * x 1 + (t11 + t22) * x 2 := by fin_cases i <;> simp [threeDimD13Op2]

/-- `threeDimD1Op1 t11` is an averaging operator on `threeDimD1 a`. -/
theorem threeDimD1Op1_isAveragingOp (a t11 : K) :
    (threeDimD1 a).IsAveragingOp (threeDimD1Op1 t11) := (threeDimD1 a).isAveragingOp_smul_id t11
/-- `threeDimD2Op1 t22` is an averaging operator on `threeDimD2 a`. -/
theorem threeDimD2Op1_isAveragingOp (a t22 : K) :
    (threeDimD2 a).IsAveragingOp (threeDimD2Op1 t22) := (threeDimD2 a).isAveragingOp_smul_id t22
/-- `threeDimD3Op1 t33` is an averaging operator on `threeDimD3 σ η`. -/
theorem threeDimD3Op1_isAveragingOp (σ η t33 : K) :
    (threeDimD3 σ η).IsAveragingOp (threeDimD3Op1 t33) := (threeDimD3 σ η).isAveragingOp_smul_id t33
/-- `threeDimD3Op2 t12` is an averaging operator on `threeDimD3 σ η`. -/
theorem threeDimD3Op2_isAveragingOp (σ η t12 : K) :
    (threeDimD3 σ η).IsAveragingOp (threeDimD3Op2 t12) := by
  apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp
/-- `threeDimD4Op1 t22` is an averaging operator on `threeDimD4`. -/
theorem threeDimD4Op1_isAveragingOp (t22 : K) :
    (threeDimD4 (K := K)).IsAveragingOp (threeDimD4Op1 t22) :=
  (threeDimD4 (K := K)).isAveragingOp_smul_id t22
/-- `threeDimD4Op2 t13` is an averaging operator on `threeDimD4`. -/
theorem threeDimD4Op2_isAveragingOp (t13 : K) :
    (threeDimD4 (K := K)).IsAveragingOp (threeDimD4Op2 t13) := by
  apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp
/-- `threeDimD5Op1 t33` is an averaging operator on `threeDimD5 b`. -/
theorem threeDimD5Op1_isAveragingOp (b t33 : K) :
    (threeDimD5 b).IsAveragingOp (threeDimD5Op1 t33) := (threeDimD5 b).isAveragingOp_smul_id t33
/-- `threeDimD9Op1 t33` is an averaging operator on `threeDimD9 a b`. -/
theorem threeDimD9Op1_isAveragingOp (a b t33 : K) :
    (threeDimD9 a b).IsAveragingOp (threeDimD9Op1 t33) := (threeDimD9 a b).isAveragingOp_smul_id t33
/-- `threeDimD11Op1 t22` is an averaging operator on `threeDimD11 a c η`. -/
theorem threeDimD11Op1_isAveragingOp (a c η t22 : K) :
    (threeDimD11 a c η).IsAveragingOp (threeDimD11Op1 t22) :=
  (threeDimD11 a c η).isAveragingOp_smul_id t22
/-- `threeDimD12Op1 t11` is an averaging operator on `threeDimD12 η`. -/
theorem threeDimD12Op1_isAveragingOp [CharZero K] (η t11 : K) :
    (threeDimD12 η).IsAveragingOp (threeDimD12Op1 t11) := (threeDimD12 η).isAveragingOp_smul_id t11

/-- `threeDimD1Op2 t22 t23` is an averaging operator on `threeDimD1 a` iff `t22 = 0 ∧ t23 = 0`. -/
theorem threeDimD1Op2_isAveragingOp_iff (a t22 t23 : K) :
    (threeDimD1 a).IsAveragingOp (threeDimD1Op2 t22 t23) ↔ t22 = 0 ∧ t23 = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using (congrFun (h.comm_twist (basis3 K 1)) 0).symm,
      by simpa using (congrFun (h.comm_twist (basis3 K 2)) 0).symm⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp

/-- `threeDimD1Op3 t23` is an averaging operator on `threeDimD1 a` iff `t23 = 0`; it always
commutes with `α`, but fails `precVdash` at `(e₂, e₂)` whenever `t23 ≠ 0`. -/
theorem threeDimD1Op3_isAveragingOp_iff (a t23 : K) :
    (threeDimD1 a).IsAveragingOp (threeDimD1Op3 t23) ↔ t23 = 0 := by
  constructor
  · intro h; simpa using congrFun (h.precVdash_left (basis3 K 2) (basis3 K 2)) 1
  · rintro rfl; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp

/-- `threeDimD5Op2 t11 t13` is an averaging operator on `threeDimD5 b` iff
`t11 = 0 ∧ b * t13 = 0`. -/
theorem threeDimD5Op2_isAveragingOp_iff (b t11 t13 : K) :
    (threeDimD5 b).IsAveragingOp (threeDimD5Op2 t11 t13) ↔ t11 = 0 ∧ b * t13 = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun (h.comm_twist (basis3 K 1)) 0,
      by simpa [mul_eq_zero, or_comm] using congrFun (h.comm_twist (basis3 K 2)) 0⟩, ?_⟩
  rintro ⟨rfl, hb⟩; rcases mul_eq_zero.mp hb with rfl | rfl <;>
    (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp)

/-- `threeDimD5Op3 t22` is an averaging operator on `threeDimD5 b` iff `t22 = 0`. -/
theorem threeDimD5Op3_isAveragingOp_iff (b t22 : K) :
    (threeDimD5 b).IsAveragingOp (threeDimD5Op3 t22) ↔ t22 = 0 := by
  constructor
  · intro h; simpa using (congrFun (h.comm_twist (basis3 K 1)) 0).symm
  · rintro rfl; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp

/-- `threeDimD10Op1 t33 t23` is an averaging operator on `threeDimD10 a b lam` iff `b * t23 = 0`. -/
theorem threeDimD10Op1_isAveragingOp_iff [CharZero K] (a b lam t33 t23 : K) :
    (threeDimD10 a b lam).IsAveragingOp (threeDimD10Op1 t33 t23) ↔ b * t23 = 0 := by
  constructor
  · intro h; simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 2)) 1
  · intro hb; rcases mul_eq_zero.mp hb with rfl | rfl <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp <;> ring)

/-- `threeDimD10Op2 t13 t23` is an averaging operator on `threeDimD10 a b lam` iff
`a * t13 = 0 ∧ b * t23 = 0`. -/
theorem threeDimD10Op2_isAveragingOp_iff [CharZero K] (a b lam t13 t23 : K) :
    (threeDimD10 a b lam).IsAveragingOp (threeDimD10Op2 t13 t23) ↔
      a * t13 = 0 ∧ b * t23 = 0 := by
  refine ⟨fun h ↦ ⟨by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 2)) 0,
      by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 2)) 1⟩, ?_⟩
  rintro ⟨ha, hb⟩
  rcases mul_eq_zero.mp ha with rfl | rfl <;> rcases mul_eq_zero.mp hb with rfl | rfl <;>
    (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp)

/-- `threeDimD10Op3 t33 t23` is an averaging operator on `threeDimD10 a b lam` iff
`b * t23 = 0 ∧ t33 = 0`. -/
theorem threeDimD10Op3_isAveragingOp_iff [CharZero K] (a b lam t33 t23 : K) :
    (threeDimD10 a b lam).IsAveragingOp (threeDimD10Op3 t33 t23) ↔
      b * t23 = 0 ∧ t33 = 0 := by
  refine ⟨fun h ↦ ⟨by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 2)) 1,
      by simpa using congrFun (h.precVdash_left (basis3 K 0) (basis3 K 2)) 1⟩, ?_⟩
  rintro ⟨hb, rfl⟩; rcases mul_eq_zero.mp hb with rfl | rfl <;>
    (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp)

/-- `threeDimD10Op4 t21 t22 t23` is an averaging operator on `threeDimD10 a b lam` iff
`b * t23 = 0 ∧ (a - b) * t21 = 0`. -/
theorem threeDimD10Op4_isAveragingOp_iff [CharZero K] (a b lam t21 t22 t23 : K) :
    (threeDimD10 a b lam).IsAveragingOp (threeDimD10Op4 t21 t22 t23) ↔
      b * t23 = 0 ∧ (a - b) * t21 = 0 := by
  constructor
  · intro h
    have h0 := congrFun (h.comm_twist (basis3 K 0)) 1
    simp only [threeDimD10Op4_apply, threeDimD10_twist_apply, basis3_apply] at h0
    norm_num at h0
    refine ⟨by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 2)) 1, ?_⟩
    linear_combination h0
  · rintro ⟨hb, hab⟩
    rcases mul_eq_zero.mp hb with rfl | rfl <;> rcases mul_eq_zero.mp hab with hsub | rfl <;>
      (try rw [sub_eq_zero.mp hsub]) <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;>
        simp [mul_add, mul_left_comm, mul_comm])

/-- `threeDimD11Op2 t32` is an averaging operator on `threeDimD11 a c η` iff `c * t32 = 0`. -/
theorem threeDimD11Op2_isAveragingOp_iff (a c η t32 : K) :
    (threeDimD11 a c η).IsAveragingOp (threeDimD11Op2 t32) ↔ c * t32 = 0 := by
  constructor
  · intro h; simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 1)) 2
  · intro hc; rcases mul_eq_zero.mp hc with rfl | rfl <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp)

/-- `threeDimD11Op3 t22` is an averaging operator on `threeDimD11 a c η` iff
`a * t22 = 0 ∧ c * t22 = 0 ∧ (η - 1) * t22 = 0`. -/
theorem threeDimD11Op3_isAveragingOp_iff (a c η t22 : K) :
    (threeDimD11 a c η).IsAveragingOp (threeDimD11Op3 t22) ↔
      a * t22 = 0 ∧ c * t22 = 0 ∧ (η - 1) * t22 = 0 := by
  constructor
  · intro h
    have hs := congrFun (h.succDashv_left (basis3 K 1) (basis3 K 1)) 0
    simp only [threeDimD11Op3_apply, threeDimD11_succDashv_apply, basis3_apply] at hs
    norm_num at hs
    refine ⟨by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 1)) 0,
      by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 1)) 2, ?_⟩
    by_cases ht : t22 = 0
    · simp [ht]
    · have hs' : (η - 1) * t22 * t22 = 0 := by linear_combination hs
      exact (mul_eq_zero.mp hs').resolve_right ht
  · rintro ⟨ha, hc, he⟩
    by_cases ht : t22 = 0
    · subst ht; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp
    · obtain rfl := (mul_eq_zero.mp ha).resolve_right ht
      obtain rfl := (mul_eq_zero.mp hc).resolve_right ht
      obtain rfl := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ht)
      apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp

/-- `threeDimD11Op4 t32 t33` is an averaging operator on `threeDimD11 a c η` iff
`(a - c) * t33 = 0 ∧ c * t32 = 0`. -/
theorem threeDimD11Op4_isAveragingOp_iff (a c η t32 t33 : K) :
    (threeDimD11 a c η).IsAveragingOp (threeDimD11Op4 t32 t33) ↔
      (a - c) * t33 = 0 ∧ c * t32 = 0 := by
  constructor
  · intro h
    have h0 := congrFun (h.comm_twist (basis3 K 0)) 2
    simp only [threeDimD11Op4_apply, threeDimD11_twist_apply, basis3_apply] at h0
    norm_num at h0
    refine ⟨?_, by simpa [mul_eq_zero] using congrFun (h.comm_twist (basis3 K 1)) 2⟩
    linear_combination h0
  · rintro ⟨hac, hc⟩
    rcases mul_eq_zero.mp hc with rfl | rfl <;> rcases mul_eq_zero.mp hac with hsub | rfl <;>
      (try rw [sub_eq_zero.mp hsub]) <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp) ; ring

/-- `threeDimD12Op2 t12 t13` is an averaging operator on `threeDimD12 η` iff `t12 = 0`. -/
theorem threeDimD12Op2_isAveragingOp_iff [CharZero K] (η t12 t13 : K) :
    (threeDimD12 η).IsAveragingOp (threeDimD12Op2 t12 t13) ↔ t12 = 0 := by
  constructor
  · intro h; simpa using (congrFun (h.comm_twist (basis3 K 1)) 0).symm
  · rintro rfl; apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp

/-- Exact characterization for `threeDimD13Op1` on `threeDimD13 a b c`: it is an averaging
operator if and only if `t11 = 0 ∧ t12 = 0 ∧ t13 = 0 ∧ t31 = 0 ∧ (b - c) * t32 = 0`. -/
theorem threeDimD13Op1_isAveragingOp_iff (a b c t11 t12 t13 t31 t32 t33 : K) :
    (threeDimD13 a b c).IsAveragingOp (threeDimD13Op1 t11 t12 t13 t31 t32 t33) ↔
      t11 = 0 ∧ t12 = 0 ∧ t13 = 0 ∧ t31 = 0 ∧ (b - c) * t32 = 0 := by
  constructor
  · intro h
    have hp2 := congrFun (h.precVdash_left (basis3 K 2) (basis3 K 2)) 2
    simp only [threeDimD13Op1_apply, threeDimD13_precVdash_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp2
    have hd : t13 - t31 = 0 :=
      mul_self_eq_zero.mp (by linear_combination hp2)
    have ht31 : t31 = t13 := by linear_combination -hd
    rw [ht31] at h
    have hs22 := congrFun (h.succVdash_left (basis3 K 2) (basis3 K 2)) 2
    have hs00 := congrFun (h.succVdash_left (basis3 K 0) (basis3 K 0)) 2
    have hs11 := congrFun (h.succVdash_right (basis3 K 1) (basis3 K 1)) 2
    have hc2 := congrFun (h.comm_twist (basis3 K 1)) 2
    simp only [threeDimD13Op1_apply, threeDimD13_succVdash_apply, threeDimD13_twist_apply,
      basis3_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hs22 hs00 hs11 hc2
    have ht13 : t13 = 0 := mul_self_eq_zero.mp (by linear_combination hs22)
    have ht11 : t11 = 0 := mul_self_eq_zero.mp (by linear_combination hs00)
    have ht12 : t12 = 0 := mul_self_eq_zero.mp (by linear_combination hs11)
    exact ⟨ht11, ht12, ht13, ht31.trans ht13, by linear_combination hc2⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hbc⟩
    rcases mul_eq_zero.mp hbc with hsub | rfl
    · rw [sub_eq_zero.mp hsub]
      apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp; ring
    · apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp; ring

/-- Concrete counterexamples for `threeDimD13Op1` on `threeDimD13 a b c`. -/
theorem threeDimD13Op1_not_isAveragingOp (a b c : K) :
    ¬ (threeDimD13 a b c).IsAveragingOp (threeDimD13Op1 1 0 0 0 0 0) ∧
    ¬ (threeDimD13 a b c).IsAveragingOp (threeDimD13Op1 0 0 1 0 0 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrFun (h.succVdash_left (basis3 K 0) (basis3 K 0)) 2; simp at h2
  · have h0 := congrFun (h.precVdash_left (basis3 K 2) (basis3 K 0)) 0; simp at h0

/-- Exact characterization for `threeDimD13Op2` on `threeDimD13 a b c`: it is an averaging
operator if and only if `t12 = 0 ∧ t21 = 0 ∧ (t11 = 0 ∨ t22 = 0) ∧ (b - c) * t32 = 0`. -/
theorem threeDimD13Op2_isAveragingOp_iff (a b c t11 t12 t21 t22 t32 : K) :
    (threeDimD13 a b c).IsAveragingOp (threeDimD13Op2 t11 t12 t21 t22 t32) ↔
      t12 = 0 ∧ t21 = 0 ∧ (t11 = 0 ∨ t22 = 0) ∧ (b - c) * t32 = 0 := by
  constructor
  · intro h
    have hp00 := congrFun (h.precVdash_left (basis3 K 0) (basis3 K 0)) 2
    have hs00l := congrFun (h.succVdash_left (basis3 K 0) (basis3 K 0)) 2
    have hs00r := congrFun (h.succVdash_right (basis3 K 0) (basis3 K 0)) 2
    have hs01l := congrFun (h.succVdash_left (basis3 K 0) (basis3 K 1)) 2
    have hs11r := congrFun (h.succVdash_right (basis3 K 1) (basis3 K 1)) 2
    have hc2 := congrFun (h.comm_twist (basis3 K 1)) 2
    simp only [threeDimD13Op2_apply, threeDimD13_precVdash_apply, threeDimD13_succVdash_apply,
      threeDimD13_twist_apply, basis3_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      at hp00 hs00l hs00r hs01l hs11r hc2
    have hf : (t11 + t21) * (t21 - t22) = 0 := by linear_combination hp00
    rcases mul_eq_zero.mp hf with hsum | heq
    · have ht11 : t11 = 0 :=
        mul_self_eq_zero.mp (by linear_combination hs00l + (t11 + t22 - t21) * hsum)
      have ht21 : t21 = 0 := by linear_combination hsum - ht11
      rw [ht11, ht21] at hs11r
      have ht12 : t12 = 0 := mul_self_eq_zero.mp (by linear_combination hs11r)
      exact ⟨ht12, ht21, Or.inl ht11, by linear_combination hc2⟩
    · have ht22_eq : t22 = t21 := by linear_combination -heq
      have ht21 : t21 = 0 :=
        mul_self_eq_zero.mp (by linear_combination hs00r + t11 * ht22_eq)
      have ht22 : t22 = 0 := ht22_eq.trans ht21
      rw [ht21, ht22] at hs11r hs01l
      have ht12 : t12 = 0 := mul_self_eq_zero.mp (by linear_combination hs11r + hs01l)
      exact ⟨ht12, ht21, Or.inr ht22, by linear_combination hc2⟩
  · rintro ⟨rfl, rfl, ht, hbc⟩
    rcases ht with rfl | rfl <;> rcases mul_eq_zero.mp hbc with hsub | rfl <;>
      (try rw [sub_eq_zero.mp hsub]) <;>
      (apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp <;> ring)

/-- Concrete counterexample for `threeDimD13Op2` on `threeDimD13 a b c`. -/
theorem threeDimD13Op2_not_isAveragingOp (a b c : K) :
    ¬ (threeDimD13 a b c).IsAveragingOp (threeDimD13Op2 1 0 0 1 0) := by
  intro h; have h2 := congrFun (h.precVdash_left (basis3 K 0) (basis3 K 0)) 2; simp at h2

/-- `threeDimD6Op1 t22` is a raw averaging operator on `threeDimD6Raw`. -/
theorem threeDimD6Op1_isRawAveragingOp (t22 : K) :
    (threeDimD6Raw (K := K)).IsAveragingOp (threeDimD6Op1 t22) :=
  (threeDimD6Raw (K := K)).isAveragingOp_smul_id t22

/-- `threeDimD6Op2 t21 t22` is a raw averaging operator on `threeDimD6Raw` iff both vanish. -/
theorem threeDimD6Op2_isRawAveragingOp_iff (t21 t22 : ℂ) :
    (threeDimD6Raw (K := ℂ)).IsAveragingOp (threeDimD6Op2 t21 t22) ↔ t21 = 0 ∧ t22 = 0 := by
  refine ⟨fun ⟨hc, _⟩ ↦ ⟨by simpa using (congrFun (hc (basis3 ℂ 0)) 0).symm,
      by simpa using (congrFun (hc (basis3 ℂ 1)) 0).symm⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  convert (threeDimD6Raw (K := ℂ)).isAveragingOp_smul_id 0 using 1; ext x i; fin_cases i <;> simp

/-- `threeDimD6Op3 t33` is a raw averaging operator on `threeDimD6Raw` iff `t33 = 0`. -/
theorem threeDimD6Op3_isRawAveragingOp_iff (t33 : K) :
    (threeDimD6Raw (K := K)).IsAveragingOp (threeDimD6Op3 t33) ↔ t33 = 0 := by
  refine ⟨fun ⟨hc, _⟩ ↦ by simpa using (congrFun (hc (basis3 K 2)) 1).symm, ?_⟩
  rintro rfl
  convert (threeDimD6Raw (K := K)).isAveragingOp_smul_id 0 using 1; ext x i; fin_cases i <;> simp

/-- `threeDimD7Op1 t33` is a raw averaging operator on `threeDimD7Raw a` for all `a, t33`. -/
theorem threeDimD7Op1_isRawAveragingOp (a t33 : K) :
    (threeDimD7Raw a).IsAveragingOp (threeDimD7Op1 t33) :=
  (threeDimD7Raw a).isAveragingOp_smul_id t33

/-- `threeDimD7Op1 t33` is an averaging operator on `threeDimD7Zero`. -/
theorem threeDimD7Op1_isAveragingOp (t33 : K) :
    (threeDimD7Zero (K := K)).IsAveragingOp (threeDimD7Op1 t33) :=
  (threeDimD7Zero (K := K)).isAveragingOp_smul_id t33

/-- `threeDimD7Op2 t33` is a raw averaging operator on `threeDimD7Raw a` iff `t33 = 0`. -/
theorem threeDimD7Op2_isRawAveragingOp_iff (a t33 : K) :
    (threeDimD7Raw a).IsAveragingOp (threeDimD7Op2 t33) ↔ t33 = 0 := by
  constructor
  · rintro ⟨hc, _⟩
    have h0 := congrFun (hc (basis3 K 1)) 0
    simp only [threeDimD7Op2_apply, threeDimD7Raw_twist_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
    linear_combination -h0
  · rintro rfl
    convert (threeDimD7Raw a).isAveragingOp_smul_id 0 using 1; ext x i; fin_cases i <;> simp

/-- `threeDimD7Op2 t33` is an averaging operator on `threeDimD7Zero` iff `t33 = 0`. -/
theorem threeDimD7Op2_isAveragingOp_iff (t33 : K) :
    (threeDimD7Zero (K := K)).IsAveragingOp (threeDimD7Op2 t33) ↔ t33 = 0 := by
  constructor
  · intro h; simpa using (congrFun (h.comm_twist (basis3 K 1)) 0).symm
  · rintro rfl; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp

/-- `threeDimD7Op3 t33` is a raw averaging operator on `threeDimD7Raw a` iff `t33 = 0`. -/
theorem threeDimD7Op3_isRawAveragingOp_iff (a t33 : K) :
    (threeDimD7Raw a).IsAveragingOp (threeDimD7Op3 t33) ↔ t33 = 0 := by
  constructor
  · rintro ⟨hc, _⟩; simpa using (congrFun (hc (basis3 K 2)) 1).symm
  · rintro rfl
    convert (threeDimD7Raw a).isAveragingOp_smul_id 0 using 1; ext x i; fin_cases i <;> simp

/-- `threeDimD7Op3 t33` is an averaging operator on `threeDimD7Zero` iff `t33 = 0`. -/
theorem threeDimD7Op3_isAveragingOp_iff (t33 : K) :
    (threeDimD7Zero (K := K)).IsAveragingOp (threeDimD7Op3 t33) ↔ t33 = 0 := by
  constructor
  · intro h; simpa using (congrFun (h.comm_twist (basis3 K 2)) 1).symm
  · rintro rfl; exact isAvg_zero _ _ fun x i ↦ by fin_cases i <;> simp

/-- `threeDimD8Op1 t11 t13 t21 t22 t23` is a raw averaging operator on `threeDimD8Raw` iff it
reduces to the scalar multiple `t22 • id` (i.e., `t11 = t22 ∧ t13 = 0 ∧ t21 = 0 ∧ t23 = 0`). -/
theorem threeDimD8Op1_isRawAveragingOp_iff (t11 t13 t21 t22 t23 : K) :
    (threeDimD8Raw (K := K)).IsAveragingOp (threeDimD8Op1 t11 t13 t21 t22 t23) ↔
      t11 = t22 ∧ t13 = 0 ∧ t21 = 0 ∧ t23 = 0 := by
  constructor
  · rintro ⟨hc, _⟩
    have hc00 := congrFun (hc (basis3 K 0)) 0
    have hc01 := congrFun (hc (basis3 K 1)) 0
    have hc02 := congrFun (hc (basis3 K 2)) 0
    have hc12 := congrFun (hc (basis3 K 2)) 1
    simp only [threeDimD8Op1_apply, threeDimD8Raw_twist_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc00 hc01 hc02 hc12
    exact ⟨by linear_combination hc01, by linear_combination hc12,
      by linear_combination -hc00, by linear_combination -hc02⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    convert (threeDimD8Raw (K := K)).isAveragingOp_smul_id t11 using 1
    ext x i; fin_cases i <;> simp

/-- Counterexample showing `threeDimD8Op1 1 0 1 1 0` fails raw averaging on `threeDimD8Raw`. -/
theorem threeDimD8Op1_not_isRawAveragingOp :
    ¬ (threeDimD8Raw (K := K)).IsAveragingOp (threeDimD8Op1 1 0 1 1 0) := by
  rintro ⟨hc, _⟩; have h := congrFun (hc (basis3 K 0)) 0; simp at h

/-- `threeDimD8Op2 t11 t12 t13 t21 t22 t23` is a raw averaging operator on `threeDimD8Raw` iff
all six entries vanish. -/
theorem threeDimD8Op2_isRawAveragingOp_iff (t11 t12 t13 t21 t22 t23 : K) :
    (threeDimD8Raw (K := K)).IsAveragingOp (threeDimD8Op2 t11 t12 t13 t21 t22 t23) ↔
      t11 = 0 ∧ t12 = 0 ∧ t13 = 0 ∧ t21 = 0 ∧ t22 = 0 ∧ t23 = 0 := by
  constructor
  · rintro ⟨hc, _⟩
    have hc10 := congrFun (hc (basis3 K 0)) 1
    have hc22 := congrFun (hc (basis3 K 2)) 2
    have hc00 := congrFun (hc (basis3 K 0)) 0
    have hc01 := congrFun (hc (basis3 K 1)) 0
    have hc02 := congrFun (hc (basis3 K 2)) 0
    have hc12 := congrFun (hc (basis3 K 2)) 1
    simp only [threeDimD8Op2_apply, threeDimD8Raw_twist_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc10 hc22 hc00 hc01 hc02 hc12
    have ht11 : t11 = 0 := by linear_combination hc10
    have ht12 : t12 = 0 := by linear_combination -hc22
    have ht21 : t21 = 0 := by linear_combination -hc00
    have ht22 : t22 = 0 := by linear_combination ht11 - hc01
    have ht23 : t23 = 0 := by linear_combination -hc02 - ht12
    have ht13 : t13 = 0 := by linear_combination hc12 - ht22
    exact ⟨ht11, ht12, ht13, ht21, ht22, ht23⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    convert (threeDimD8Raw (K := K)).isAveragingOp_smul_id 0 using 1
    ext x i; fin_cases i <;> simp

/-- Counterexample showing `threeDimD8Op2 1 0 0 0 0 0` fails raw averaging on `threeDimD8Raw`. -/
theorem threeDimD8Op2_not_isRawAveragingOp :
    ¬ (threeDimD8Raw (K := K)).IsAveragingOp (threeDimD8Op2 1 0 0 0 0 0) := by
  rintro ⟨hc, _⟩; have h := congrFun (hc (basis3 K 0)) 1; simp at h

/-- First 2-parameter averaging-operator family on 3D `D₂`:
`[[t₂₂, 0, 0], [0, t₂₂, 0], [0, t₃₂, t₂₂]]`. -/
def threeDimD2ExtraOp1 (t22 t32 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 t22 0 0 0 t22 0 0 t32 t22

/-- Second 2-parameter averaging-operator family on 3D `D₂`:
`[[0, 0, 0], [0, 0, 0], [0, t₃₂, t₃₃]]`. -/
def threeDimD2ExtraOp2 (t32 t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 0 0 0 0 0 0 0 t32 t33

@[simp, grind =] theorem threeDimD2ExtraOp1_apply (t22 t32 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD2ExtraOp1 t22 t32 x i = match i with
      | 0 => t22 * x 0 | 1 => t22 * x 1 | 2 => t32 * x 1 + t22 * x 2 := by
  fin_cases i <;> simp [threeDimD2ExtraOp1]

@[simp, grind =] theorem threeDimD2ExtraOp2_apply (t32 t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD2ExtraOp2 t32 t33 x i = if i = 2 then t32 * x 1 + t33 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD2ExtraOp2]

/-- Full classification of averaging operators on `threeDimD2 a`: an arbitrary linear endomorphism
`T` is an averaging operator if and only if `T = threeDimD2ExtraOp1 t22 t32` or
`T = threeDimD2ExtraOp2 t32 t33`. -/
theorem threeDimD2_isAveragingOp_iff (a : K) (T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) :
    (threeDimD2 a).IsAveragingOp T ↔
      (∃ t22 t32 : K, T = threeDimD2ExtraOp1 t22 t32) ∨
      (∃ t32 t33 : K, T = threeDimD2ExtraOp2 t32 t33) := by
  constructor
  · intro h
    obtain ⟨t11, t12, t13, t21, t22, t23, t31, t32, t33, rfl⟩ := exists_mkMat3 T
    have hc10 := congrFun (h.comm_twist (basis3 K 1)) 0
    have hc11 := congrFun (h.comm_twist (basis3 K 1)) 1
    have hc12 := congrFun (h.comm_twist (basis3 K 1)) 2
    have hc20 := congrFun (h.comm_twist (basis3 K 2)) 0
    simp only [mkMat3_apply, threeDimD2_twist_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc10 hc11 hc12 hc20
    have ht22 : t22 = t11 := by linear_combination -hc10
    obtain rfl : t21 = 0 := by linear_combination hc11
    obtain rfl : t31 = 0 := by linear_combination hc12
    obtain rfl : t23 = 0 := by linear_combination -hc20
    rw [ht22] at h
    have hp20 := congrFun (h.precVdash_left (basis3 K 2) (basis3 K 0)) 0
    simp only [mkMat3_apply, threeDimD2_precVdash_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp20
    obtain rfl : t13 = 0 := mul_self_eq_zero.mp (by linear_combination -hp20)
    have hp00 := congrFun (h.precVdash_left (basis3 K 0) (basis3 K 0)) 2
    have hp01l := congrFun (h.precVdash_left (basis3 K 0) (basis3 K 1)) 2
    have hp01r := congrFun (h.precVdash_right (basis3 K 0) (basis3 K 1)) 2
    have hp11 := congrFun (h.precVdash_left (basis3 K 1) (basis3 K 1)) 2
    simp only [mkMat3_apply, threeDimD2_precVdash_apply, basis3_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp00 hp01l hp01r hp11
    obtain rfl : t12 = 0 :=
      mul_self_eq_zero.mp (by linear_combination hp11 - hp01r - hp01l + hp00)
    have hfac : t11 * (t11 - t33) = 0 := by linear_combination hp00
    rcases mul_eq_zero.mp hfac with rfl | hsub
    · rw [ht22]; exact Or.inr ⟨t32, t33, rfl⟩
    · have ht33 : t33 = t11 := by linear_combination -hsub
      rw [ht22, ht33]; exact Or.inl ⟨t11, t32, rfl⟩
  · rintro (⟨t22, t32, rfl⟩ | ⟨t32, t33, rfl⟩)
    · apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp <;> ring
    · apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp; ring

/-- Non-exhaustiveness of the scalar family `threeDimD2Op1` on `threeDimD2 a`:
`threeDimD2ExtraOp2 1 0` is an averaging operator not of the form `threeDimD2Op1 t22`. -/
theorem threeDimD2_not_exhaustive (a : K) :
    (threeDimD2 a).IsAveragingOp (threeDimD2ExtraOp2 1 0) ∧
    ∀ t22 : K, threeDimD2ExtraOp2 1 0 ≠ threeDimD2Op1 t22 := by
  refine ⟨(threeDimD2_isAveragingOp_iff a _).mpr (Or.inr ⟨1, 0, rfl⟩), fun t22 h ↦ ?_⟩
  have h2 := congrFun (LinearMap.congr_fun h (basis3 K 1)) 2
  simp at h2

/-- Additional averaging-operator family on 3D `D₉`: `[[0, 0, 0], [0, 0, 0], [0, 0, t₃₃]]`. -/
def threeDimD9ExtraOp (t33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkMat3 0 0 0 0 0 0 0 0 t33

@[simp, grind =] theorem threeDimD9ExtraOp_apply (t33 : K) (x : Fin 3 → K) (i : Fin 3) :
    threeDimD9ExtraOp t33 x i = if i = 2 then t33 * x 2 else 0 := by
  fin_cases i <;> simp [threeDimD9ExtraOp]

/-- `threeDimD9ExtraOp t33` is an averaging operator on `threeDimD9 a b` for all `a, b, t33`. -/
theorem threeDimD9ExtraOp_isAveragingOp (a b t33 : K) :
    (threeDimD9 a b).IsAveragingOp (threeDimD9ExtraOp t33) := by
  apply isAvg_of <;> intros <;> rename_i i <;> fin_cases i <;> simp <;> ring

/-- Non-exhaustiveness of the scalar family `threeDimD9Op1` on `threeDimD9 a b`:
`threeDimD9ExtraOp 1` is an averaging operator not of the form `threeDimD9Op1 t33`. -/
theorem threeDimD9_not_exhaustive (a b : K) :
    (threeDimD9 a b).IsAveragingOp (threeDimD9ExtraOp 1) ∧
    ∀ t33 : K, threeDimD9ExtraOp 1 ≠ threeDimD9Op1 t33 := by
  refine ⟨threeDimD9ExtraOp_isAveragingOp a b 1, fun t33 h ↦ ?_⟩
  have h0 := congrFun (LinearMap.congr_fun h (basis3 K 0)) 0
  have h2 := congrFun (LinearMap.congr_fun h (basis3 K 2)) 2
  simp at h0 h2
  exact one_ne_zero (h2.trans h0.symm)

end ThreeDimOps

/-- Jointly non-vacuous positive witness for `HomQuadriDendriform.quotRep`: on
`A = threeDimD13 2 3 5` over `ℚ`, `A.twist` is surjective and non-identity, `A.diffIdeal` is
`twist`-invariant and strictly between `⊥` and `⊤`, and `quotRep` recovers `A`. -/
theorem nontrivial_quotRep_threeDimD13 :
    ∃ (A : HomQuadriDendriform ℚ (Fin 3 → ℚ))
      (htwist : ∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal)
      (hsurj : Function.Surjective A.twist),
      A = threeDimD13 2 3 5 ∧
      A.twist ≠ LinearMap.id ∧
      ⊥ < A.diffIdeal ∧ A.diffIdeal < ⊤ ∧
      (A.quotRep htwist hsurj).toHomQuadriDendriform A.diffIdeal.mkQ
        (havg := A.isRelativeAveragingOp_quotMkQ htwist hsurj) = A := by
  let A := threeDimD13 (K := ℚ) 2 3 5
  have hle : A.diffIdeal ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 0) ⊓
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 1) := by
    rw [A.diffIdeal_le_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [A]
  have htw : ∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal := fun z hz ↦ by
    obtain ⟨hz0, hz1⟩ := hle hz
    have h0 : z 0 = 0 := LinearMap.mem_ker.mp hz0
    have h1 : z 1 = 0 := LinearMap.mem_ker.mp hz1
    have htz : A.twist z = (5 : ℚ) • z := by
      ext i; fin_cases i
      · simp [A, h0]
      · simp [A, h1]
      · simp [A]
    rw [htz]; exact A.diffIdeal.smul_mem 5 hz
  have hsu : Function.Surjective A.twist := fun y ↦
    ⟨fun i ↦ match i with | 0 => y 0 / 2 | 1 => y 1 / 3 | 2 => y 2 / 5,
      by ext i; fin_cases i <;> simp [A] <;> ring⟩
  refine ⟨A, htw, hsu, rfl, ?_, ?_, ?_, A.quotRep_toHomQuadriDendriform_eq htw hsu⟩
  · intro h
    have h0 := congrFun (LinearMap.congr_fun h (basis3 ℚ 0)) 0
    dsimp [A] at h0; simp at h0
  · rw [bot_lt_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]; push Not
    refine ⟨A.precDashv (basis3 ℚ 0) (basis3 ℚ 0) - A.precVdash (basis3 ℚ 0) (basis3 ℚ 0),
      A.precDashv_sub_precVdash_mem_diffIdeal _ _, fun h ↦ ?_⟩
    have h2 := congrFun h 2
    simp [A] at h2
  · rw [lt_top_iff_ne_top, ne_eq, Submodule.eq_top_iff']; push Not
    refine ⟨basis3 ℚ 0, fun hm ↦ ?_⟩
    have h0 : basis3 ℚ 0 0 = 0 := (hle hm).1
    simp at h0

end Papers.arxiv_2601_00040
