module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Mersenne-Bernoulli and Mersenne-Euler polynomials", arXiv:2607.01269 (v1),
   https://arxiv.org/abs/2607.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01269.Moments
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mersenne-Pascal, Mersenne-Bernoulli, and Mersenne-Euler Matrices

This module formalizes Section 3 (lines 556–683) of Artatrana Suna and Prasanta Kumar Ray,
*On Mersenne-Bernoulli and Mersenne-Euler polynomials* (`arXiv:2607.01269v1`), constructing
the lower-triangular $n \times n$ Mersenne-Pascal matrix $\mathcal{M}_n(x)$, Mersenne-Bernoulli
matrix $\mathcal{B}_n(x)$, and Mersenne-Euler matrix $\mathcal{E}_n(x)$, establishing their
explicit inverses, $M$-binomial addition factorizations, and explicit $3 \times 3$ matrix
formulas.

## Main declarations

- `mersennePascalMatrix`, `mersennePascalMatrixOne`, `mersennePascalInvSeq`,
  `mersennePascalInvCoeff`, `mersennePascalInvMatrix`, `mersennePascalMatrix_inv`:
  the Mersenne-Pascal matrix $\mathcal{M}_n(x)$ and its inverse $(\mathcal{M}_n(x))^{-1}$
- `mersenneBernoulliMatrix`, `mersenneBernoulliMatrixZero`, `mersenneBernoulliInvMatrix`,
  `mersenneBernoulliMatrixZero_inv`: $\mathcal{B}_n(x)$, $\mathcal{B}_n = \mathcal{B}_n(0)$, and
  Theorem 3.1 ($\mathcal{B}_n^{-1} = \mathcal{Q}_n$)
- `mersenneEulerMatrix`, `mersenneEulerMatrixZero`, `mersenneEulerMatrixZero_inv`:
  $\mathcal{E}_n(x)$, $\mathcal{E}_n = \mathcal{E}_n(0)$, and Theorem 3.2
  ($\mathcal{E}_n^{-1} = \frac{1}{2}(\mathcal{M}_n(1) + I_n)$)
- `mersenneBernoulliMatrixMBinom`, `mersenneEulerMatrixMBinom`,
  `mersenneBernoulliMatrixMBinom_eq_mul`, `mersenneEulerMatrixMBinom_eq_mul`:
  Theorem 3.3, $\mathcal{B}_n(x +_M y) = \mathcal{B}_n(x)\mathcal{M}_n(y)$ and
  $\mathcal{E}_n(x +_M y) = \mathcal{E}_n(x)\mathcal{M}_n(y)$
- `mersenneBernoulliMatrix_inv`, `mersenneEulerMatrix_inv`:
  Corollary 3.4, $\mathcal{B}_n(x)^{-1} = \mathcal{M}_n(x)^{-1}\mathcal{B}_n^{-1}$ and
  $\mathcal{E}_n(x)^{-1} = \mathcal{M}_n(x)^{-1}\mathcal{E}_n^{-1}$
- `mersenneBernoulliMatrix_three_entries`, `mersenneBernoulliMatrix_three_inv_entries`,
  `mersenneEulerMatrix_three_entries`, `mersenneEulerMatrix_three_inv_entries`:
  explicit $3 \times 3$ matrices $\mathcal{B}_3(x)$, $\mathcal{B}_3(x)^{-1}$, $\mathcal{E}_3(x)$,
  and $\mathcal{E}_3(x)^{-1}$ (lines 656–683)

## Source correspondence

- `Bernoulli_Mersenne.tex`, Section 3 (lines 556–683):
  - Mersenne-Pascal matrix $\mathcal{M}_n(x)$ and inverse (lines 558–572):
    `mersennePascalMatrix`, `mersennePascalInvCoeff`, `mersennePascalInvMatrix`,
    `mersennePascalMatrix_inv`
  - Mersenne-Bernoulli and Mersenne-Euler matrices (lines 573–587):
    `mersenneBernoulliMatrix`, `mersenneEulerMatrix`
  - Theorem at lines 588–607: `mersenneBernoulliInvMatrix`, `mersenneBernoulliMatrixZero_inv`
  - Theorem at lines 608–619: `mersenneEulerMatrixZero_inv`
  - Theorem at lines 620–648: `mersenneBernoulliMatrixMBinom_eq_mul`,
    `mersenneBernoulliMatrixMBinom_eq_mul'`, `mersenneEulerMatrixMBinom_eq_mul`,
    `mersenneEulerMatrixMBinom_eq_mul'`
  - Corollary at lines 649–655: `mersenneBernoulliMatrix_inv`, `mersenneEulerMatrix_inv`
  - Explicit $3 \times 3$ matrices at lines 656–683:
    `mersenneBernoulliMatrix_three_entries`, `mersenneBernoulliMatrix_three_inv_entries`,
    `mersenneEulerMatrix_three_entries`, `mersenneEulerMatrix_three_inv_entries`
-/

public section

open Finset

namespace Papers.arxiv_2607_01269

/-! ### Lower-triangular $M$-binomial matrix convolution -/

section LowerTriConvolution

variable {R : Type*} [CommRing R]

/-- A lower-triangular $n \times n$ matrix $L_n(f)$ with $(i, j)$ entry $\binom{i}{j}_M f(i - j)$
for $j \le i$ and $0$ otherwise (in 0-indexed coordinates $0 \le i, j < n$). -/
def lowerTriMMatrix (n : ℕ) (f : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then (mersenneBinom i j : R) * f ((i : ℕ) - (j : ℕ)) else 0

@[simp, grind =]
theorem lowerTriMMatrix_apply_of_le {n : ℕ} (f : ℕ → R) {i j : Fin n} (hij : (j : ℕ) ≤ (i : ℕ)) :
    lowerTriMMatrix n f i j = (mersenneBinom i j : R) * f ((i : ℕ) - (j : ℕ)) := by
  simp only [lowerTriMMatrix, Matrix.of_apply, hij, ↓reduceIte]

@[simp, grind =]
theorem lowerTriMMatrix_apply_of_lt {n : ℕ} (f : ℕ → R) {i j : Fin n} (hij : (i : ℕ) < (j : ℕ)) :
    lowerTriMMatrix n f i j = 0 := by
  simp only [lowerTriMMatrix, Matrix.of_apply, not_le.mpr hij, ↓reduceIte]

/-- Product of two lower-triangular $M$-binomial matrices:
$(L_n(f) L_n(g))_{ij} = \binom{i}{j}_M \sum_{r=0}^{i - j} \binom{i - j}{r}_M f(i - j - r) g(r)$
for $j \le i$ and $0$ otherwise. -/
theorem lowerTriMMatrix_mul_apply (n : ℕ) (f g : ℕ → R) (i j : Fin n) :
    (lowerTriMMatrix n f * lowerTriMMatrix n g) i j =
      if (j : ℕ) ≤ (i : ℕ) then
        (mersenneBinom i j : R) *
          ∑ r ∈ range ((i : ℕ) - (j : ℕ) + 1),
            (mersenneBinom ((i : ℕ) - (j : ℕ)) r : R) * f ((i : ℕ) - (j : ℕ) - r) * g r
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [hij, ↓reduceIte]
    have hsplit : (∑ k : Fin n, lowerTriMMatrix n f i k * lowerTriMMatrix n g k j) =
        ∑ k ∈ Finset.univ.filter fun k : Fin n ↦ (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (i : ℕ),
          (mersenneBinom i j : R) *
            ((mersenneBinom ((i : ℕ) - (j : ℕ)) ((k : ℕ) - (j : ℕ)) : R) *
              f ((i : ℕ) - (j : ℕ) - ((k : ℕ) - (j : ℕ))) * g ((k : ℕ) - (j : ℕ))) := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun k : Fin n ↦ (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (i : ℕ)) Finset.univ)]
      · refine sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        obtain ⟨_, hjk, hki⟩ := hk
        rw [lowerTriMMatrix_apply_of_le f hki, lowerTriMMatrix_apply_of_le g hjk]
        have hthree : (mersenneBinom i k : R) * (mersenneBinom k j : R) =
            (mersenneBinom i j : R) *
              (mersenneBinom ((i : ℕ) - (j : ℕ)) ((k : ℕ) - (j : ℕ)) : R) := by
          have hnat := mersenneBinom_three_term hjk hki
          simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hnat
        have hsub : (i : ℕ) - (k : ℕ) = (i : ℕ) - (j : ℕ) - ((k : ℕ) - (j : ℕ)) := by omega
        rw [hsub]
        calc
          ((mersenneBinom i k : R) * f ((i : ℕ) - (j : ℕ) - ((k : ℕ) - (j : ℕ)))) *
              ((mersenneBinom k j : R) * g ((k : ℕ) - (j : ℕ)))
              = ((mersenneBinom i k : R) * (mersenneBinom k j : R)) *
                  f ((i : ℕ) - (j : ℕ) - ((k : ℕ) - (j : ℕ))) * g ((k : ℕ) - (j : ℕ)) := by ring
          _ = (mersenneBinom i j : R) *
                ((mersenneBinom ((i : ℕ) - (j : ℕ)) ((k : ℕ) - (j : ℕ)) : R) *
                  f ((i : ℕ) - (j : ℕ) - ((k : ℕ) - (j : ℕ))) * g ((k : ℕ) - (j : ℕ))) := by
                rw [hthree]; ring
      · intro k _ hk
        rw [Finset.mem_filter, not_and_or] at hk
        rcases hk with h | h
        · exact absurd (Finset.mem_univ k) h
        · rw [not_and_or] at h
          rcases h with hjk | hki
          · rw [lowerTriMMatrix_apply_of_lt g (not_le.mp hjk), mul_zero]
          · rw [lowerTriMMatrix_apply_of_lt f (not_le.mp hki), zero_mul]
    rw [hsplit, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - (j : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter] at hk₁ hk₂
      ext
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨⟨(j : ℕ) + r, by omega⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp, by simp; omega⟩
    · intro _ _
      rfl
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : (j : ℕ) ≤ (k : ℕ)
    · have hik : (i : ℕ) < (k : ℕ) := by omega
      rw [lowerTriMMatrix_apply_of_lt f hik, zero_mul]
    · rw [lowerTriMMatrix_apply_of_lt g (not_le.mp hjk), mul_zero]

/-- If $\sum_{r=0}^d \binom{d}{r}_M f(d - r) g(r) = \delta_{d, 0}$ for all $d$, then
$L_n(f) L_n(g) = 1$. -/
theorem lowerTriMMatrix_mul_eq_one_of_diag_delta (n : ℕ) (f g : ℕ → R)
    (hdiag : ∀ d : ℕ,
      (∑ r ∈ range (d + 1), (mersenneBinom d r : R) * f (d - r) * g r) =
        if d = 0 then 1 else 0) :
    lowerTriMMatrix n f * lowerTriMMatrix n g = 1 := by
  ext i j
  rw [lowerTriMMatrix_mul_apply, Matrix.one_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [hij, ↓reduceIte, hdiag]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : (i : ℕ) - (j : ℕ) ≠ 0 := by
        intro h0
        apply heq
        ext
        omega
      simp [heq, hne]
  · simp only [hij, ↓reduceIte]
    have hne : i ≠ j := fun h ↦ hij (by simp [h])
    simp [hne]

end LowerTriConvolution

/-! ### Mersenne-Pascal, Mersenne-Bernoulli, and Mersenne-Euler matrices (lines 558–587) -/

section MatrixDefs

/-- The $n \times n$ Mersenne-Pascal matrix $\mathcal{M}_n(x)$ (line 558), with $(i, j)$ entry
$\binom{i-1}{j-1}_M x^{i-j}$ for $i \ge j$ and $0$ otherwise. -/
def mersennePascalMatrix {R : Type*} [Semiring R] (n : ℕ) (x : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then (mersenneBinom i j : R) * x ^ ((i : ℕ) - (j : ℕ)) else 0

/-- The unspecialized Mersenne-Pascal matrix $\mathcal{M}_n = \mathcal{M}_n(1)$ appearing in
Theorem 3.2 (line 609). -/
def mersennePascalMatrixOne {R : Type*} [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  mersennePascalMatrix n (1 : R)

/-- Definitional unfolding of `mersennePascalMatrixOne`. -/
theorem mersennePascalMatrixOne_def {R : Type*} [Semiring R] (n : ℕ) :
    mersennePascalMatrixOne (R := R) n = mersennePascalMatrix n (1 : R) := by
  rw [mersennePascalMatrixOne]

/-- Lower-triangular unfolding of `mersennePascalMatrixOne`. -/
theorem mersennePascalMatrixOne_eq_lowerTri {R : Type*} [CommRing R] (n : ℕ) :
    mersennePascalMatrixOne (R := R) n = lowerTriMMatrix n fun _ ↦ (1 : R) := by
  ext i j
  simp [mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix]

/-- Zero-indexed inverse Mersenne-Pascal coefficient sequence $c'_{m} = c_{m+1}$ (line 572),
defined by $c'_0 = 1$ and $c'_m = -\sum_{k=0}^{m-1} \binom{m}{k}_M c'_k$ for $m \ge 1$. -/
def mersennePascalInvSeq : ℕ → ℚ
  | 0 => 1
  | m + 1 => -∑ k ∈ (range (m + 1)).attach,
      (mersenneBinom (m + 1) k.1 : ℚ) * mersennePascalInvSeq k.1
termination_by m => m
decreasing_by
  have := mem_range.mp k.2
  omega

/-- One-indexed inverse Mersenne-Pascal sequence $\{c_n\}_{n \ge 1}$ of line 572: $c_1 = 1$ and
$c_n = -\sum_{k=1}^{n-1} \binom{n-1}{k-1}_M c_k$. -/
def mersennePascalInvCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0 else mersennePascalInvSeq (n - 1)

theorem mersennePascalInvSeq_eq_mersenneRecSeqD (m : ℕ) :
    mersennePascalInvSeq m = mersenneRecSeqD m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [mersennePascalInvSeq, mersenneRecSeqD_zero]
    | succ d =>
      rw [mersennePascalInvSeq, mersenneRecSeqD_succ,
        Finset.sum_attach (range (d + 1))
          (fun k ↦ (mersenneBinom (d + 1) k : ℚ) * mersennePascalInvSeq k)]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [ih k (mem_range.mp hk)]

/-- Closed form $c'_{m} = (-1)^m 2^{\frac{m(m-1)}{2}}$
(so $c_n = (-1)^{n-1} 2^{\frac{(n-1)(n-2)}{2}}$). -/
theorem mersennePascalInvSeq_eq (m : ℕ) :
    mersennePascalInvSeq m = (-1 : ℚ) ^ m * (2 : ℚ) ^ (m * (m - 1) / 2) := by
  rw [mersennePascalInvSeq_eq_mersenneRecSeqD, mersenneRecSeqD_eq]

theorem mersennePascalInvCoeff_one : mersennePascalInvCoeff 1 = 1 := by
  simp [mersennePascalInvCoeff, mersennePascalInvSeq]

theorem mersennePascalInvCoeff_succ_succ (m : ℕ) :
    mersennePascalInvCoeff (m + 2) =
      -∑ k ∈ Icc 1 (m + 1), (mersenneBinom (m + 1) (k - 1) : ℚ) * mersennePascalInvCoeff k := by
  have h1 : mersennePascalInvCoeff (m + 2) = mersennePascalInvSeq (m + 1) := by
    simp [mersennePascalInvCoeff]
  rw [h1, mersennePascalInvSeq,
    Finset.sum_attach (range (m + 1))
      (fun k ↦ (mersenneBinom (m + 1) k : ℚ) * mersennePascalInvSeq k),
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  simp [mersennePascalInvCoeff]

/-- The explicit inverse $\mathcal{M}_n^{\mathrm{inv}}(x)$ of the Mersenne-Pascal matrix
(lines 565–572), with $(i, j)$ entry $c_{i-j+1} \binom{i-1}{j-1}_M x^{i-j}$ for $i \ge j$ and $0$
otherwise. -/
def mersennePascalInvMatrix {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Matrix (Fin n) (Fin n) R :=
  lowerTriMMatrix n fun d ↦ algebraMap ℚ R (mersennePascalInvSeq d) * x ^ d

/-- Lower-triangular unfolding of `mersennePascalInvMatrix`. -/
theorem mersennePascalInvMatrix_eq_lowerTri {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    mersennePascalInvMatrix n x =
      lowerTriMMatrix n fun d ↦ algebraMap ℚ R (mersennePascalInvSeq d) * x ^ d := by
  rw [mersennePascalInvMatrix]

theorem mersennePascalMatrix_eq_lowerTri {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    mersennePascalMatrix n x = lowerTriMMatrix n fun d ↦ x ^ d := by
  unfold mersennePascalMatrix lowerTriMMatrix
  rfl

/-- Product $\mathcal{M}_n(x) \mathcal{M}_n^{\mathrm{inv}}(x) = I_n$. -/
theorem mersennePascalMatrix_mul_mersennePascalInvMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    mersennePascalMatrix n x * mersennePascalInvMatrix n x = 1 := by
  rw [mersennePascalMatrix_eq_lowerTri]
  refine lowerTriMMatrix_mul_eq_one_of_diag_delta n _ _ fun d ↦ ?_
  have hpow : ∀ r ∈ range (d + 1),
      (mersenneBinom d r : R) * x ^ (d - r) *
        (algebraMap ℚ R (mersennePascalInvSeq r) * x ^ r) =
      algebraMap ℚ R ((mersenneBinom d r : ℚ) * mersennePascalInvSeq r) * x ^ d := by
    intro r hr
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
    calc
      (mersenneBinom d r : R) * x ^ (d - r) *
          (algebraMap ℚ R (mersennePascalInvSeq r) * x ^ r)
          = (mersenneBinom d r : R) * algebraMap ℚ R (mersennePascalInvSeq r) *
              (x ^ (d - r) * x ^ r) := by ring
      _ = algebraMap ℚ R ((mersenneBinom d r : ℚ) * mersennePascalInvSeq r) * x ^ d := by
            rw [← pow_add, Nat.sub_add_cancel hrd, map_mul, map_natCast]
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← map_sum]
  have hsum : (∑ r ∈ range (d + 1), (mersenneBinom d r : ℚ) * mersennePascalInvSeq r) =
      if d = 0 then 1 else 0 := by
    have h := sum_mersenneBinom_neg_one_pow_two_pow d
    refine Eq.trans ?_ h
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mersennePascalInvSeq_eq]
  rw [hsum]
  split_ifs with hd <;> simp [hd]

/-- Inverse of the Mersenne-Pascal matrix (lines 565–572):
$(\mathcal{M}_n(x))^{-1} = \mathcal{M}_n^{\mathrm{inv}}(x)$. -/
theorem mersennePascalMatrix_inv {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (mersennePascalMatrix n x)⁻¹ = mersennePascalInvMatrix n x :=
  Matrix.inv_eq_right_inv (mersennePascalMatrix_mul_mersennePascalInvMatrix n x)

/-- The $n \times n$ Mersenne-Bernoulli polynomial matrix $\mathcal{B}_n(x)$ (line 573), with
$(i, j)$ entry $\binom{i-1}{j-1}_M B_{i-j,M}(x)$ for $i \ge j$ and $0$ otherwise. -/
noncomputable def mersenneBernoulliMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) : Matrix (Fin n) (Fin n) R :=
  lowerTriMMatrix n fun d ↦ (mersenneBernoulliPolyOver R d).eval x

/-- The Mersenne-Bernoulli number matrix $\mathcal{B}_n = \mathcal{B}_n(0)$. -/
noncomputable def mersenneBernoulliMatrixZero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  mersenneBernoulliMatrix n (0 : R)

theorem mersenneBernoulliMatrixZero_eq_lowerTri {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    mersenneBernoulliMatrixZero n =
      lowerTriMMatrix n fun d ↦ algebraMap ℚ R (mersenneBernoulli d) := by
  ext i j
  simp [mersenneBernoulliMatrixZero, mersenneBernoulliMatrix, lowerTriMMatrix]

/-- The $n \times n$ Mersenne-Euler polynomial matrix $\mathcal{E}_n(x)$ (line 580), with
$(i, j)$ entry $\binom{i-1}{j-1}_M E_{i-j,M}(x)$ for $i \ge j$ and $0$ otherwise. -/
noncomputable def mersenneEulerMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) : Matrix (Fin n) (Fin n) R :=
  lowerTriMMatrix n fun d ↦ (mersenneEulerPolyOver R d).eval x

/-- The Mersenne-Euler number matrix $\mathcal{E}_n = \mathcal{E}_n(0)$. -/
noncomputable def mersenneEulerMatrixZero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  mersenneEulerMatrix n (0 : R)

theorem mersenneEulerMatrixZero_eq_lowerTri {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    mersenneEulerMatrixZero n =
      lowerTriMMatrix n fun d ↦ algebraMap ℚ R (mersenneEuler d) := by
  ext i j
  simp [mersenneEulerMatrixZero, mersenneEulerMatrix, lowerTriMMatrix]

end MatrixDefs

/-! ### Theorems 3.1, 3.2, 3.3, and Corollary 3.4 (lines 588–655) -/

section MatrixTheorems

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The matrix $\mathcal{Q}_n$ of Theorem 3.1 (lines 590–594), with $(i, j)$ entry
$\frac{1}{M_{i-j+1}} \binom{i-1}{j-1}_M$ for $i \ge j$ and $0$ otherwise. -/
def mersenneBernoulliInvMatrix (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  lowerTriMMatrix n fun d ↦ algebraMap ℚ R (1 / (mersenne (d + 1) : ℚ))

/-- Lower-triangular unfolding of `mersenneBernoulliInvMatrix`. -/
theorem mersenneBernoulliInvMatrix_eq_lowerTri (n : ℕ) :
    (mersenneBernoulliInvMatrix n : Matrix (Fin n) (Fin n) R) =
      lowerTriMMatrix n fun d ↦ algebraMap ℚ R (1 / (mersenne (d + 1) : ℚ)) := by
  rw [mersenneBernoulliInvMatrix]

/-- Left inverse identity $\mathcal{Q}_n \mathcal{B}_n = I_n$ (lines 598–605). -/
theorem mersenneBernoulliInvMatrix_mul_mersenneBernoulliMatrixZero (n : ℕ) :
    (mersenneBernoulliInvMatrix n : Matrix (Fin n) (Fin n) R) *
      mersenneBernoulliMatrixZero n = 1 := by
  rw [mersenneBernoulliInvMatrix, mersenneBernoulliMatrixZero_eq_lowerTri]
  refine lowerTriMMatrix_mul_eq_one_of_diag_delta n _ _ fun d ↦ ?_
  rw [← sum_range_reflect]
  have hrefl : (∑ x ∈ range (d + 1),
      (mersenneBinom d (d + 1 - 1 - x) : R) *
        algebraMap ℚ R (1 / (mersenne (d - (d + 1 - 1 - x) + 1) : ℚ)) *
        algebraMap ℚ R (mersenneBernoulli (d + 1 - 1 - x))) =
      ∑ x ∈ range (d + 1),
        (mersenneBinom d x : R) *
          algebraMap ℚ R (1 / (mersenne (x + 1) : ℚ)) *
          algebraMap ℚ R (mersenneBernoulli (d - x)) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxd : x ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hx)
    rw [Nat.add_succ_sub_one, add_zero, mersenneBinom_sub_self hxd, Nat.sub_sub_self hxd]
  rw [hrefl, sum_mersenneBinom_div_mersenne_mul_mersenneBernoulli (R := R) d]
  split_ifs with hd
  · subst hd
    simp [mersenneFactorial_zero]
  · rfl

/-- Theorem 3.1 (lines 588–607): $\mathcal{B}_n^{-1} = \mathcal{Q}_n$. -/
theorem mersenneBernoulliMatrixZero_inv (n : ℕ) :
    (mersenneBernoulliMatrixZero n : Matrix (Fin n) (Fin n) R)⁻¹ =
      mersenneBernoulliInvMatrix n :=
  Matrix.inv_eq_left_inv (mersenneBernoulliInvMatrix_mul_mersenneBernoulliMatrixZero n)

/-- Identity $\mathcal{E}_n (\mathcal{M}_n(1) + I_n) = 2 I_n$ (lines 613–618). -/
theorem mersenneEulerMatrixZero_mul_pascal_add_one (n : ℕ) :
    (mersenneEulerMatrixZero n : Matrix (Fin n) (Fin n) R) *
      (mersennePascalMatrixOne n + 1) = (2 : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [mul_add, mul_one, mersenneEulerMatrixZero_eq_lowerTri, mersennePascalMatrixOne,
    mersennePascalMatrix_eq_lowerTri]
  ext i j
  rw [Matrix.add_apply, lowerTriMMatrix_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [hij, ↓reduceIte, lowerTriMMatrix_apply_of_le _ hij]
    have hrefl : (∑ r ∈ range ((i : ℕ) - (j : ℕ) + 1),
        (mersenneBinom ((i : ℕ) - (j : ℕ)) r : R) *
          algebraMap ℚ R (mersenneEuler ((i : ℕ) - (j : ℕ) - r)) * (1 : R) ^ r) =
        ∑ s ∈ range ((i : ℕ) - (j : ℕ) + 1),
          (mersenneBinom ((i : ℕ) - (j : ℕ)) s : R) * algebraMap ℚ R (mersenneEuler s) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun s hs ↦ ?_
      have hsd : s ≤ (i : ℕ) - (j : ℕ) := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [Nat.add_succ_sub_one, add_zero, mersenneBinom_sub_self hsd,
        Nat.sub_sub_self hsd, one_pow, mul_one]
    rw [hrefl, ← mul_add]
    have h15 : (∑ s ∈ range ((i : ℕ) - (j : ℕ) + 1),
          (mersenneBinom ((i : ℕ) - (j : ℕ)) s : R) * algebraMap ℚ R (mersenneEuler s)) +
        algebraMap ℚ R (mersenneEuler ((i : ℕ) - (j : ℕ))) =
        if (i : ℕ) - (j : ℕ) = 0 then (2 : R) else 0 := by
      have hq := congrArg (algebraMap ℚ R) (sum_mersenneBinom_mersenneEuler ((i : ℕ) - (j : ℕ)))
      simp only [map_add, map_sum, map_mul, map_natCast, apply_ite (algebraMap ℚ R),
        map_ofNat, map_zero] at hq
      exact hq
    rw [h15]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : (i : ℕ) - (j : ℕ) ≠ 0 := fun h0 ↦ heq (Fin.ext (by omega))
      simp [heq, hne]
  · simp only [hij, ↓reduceIte, lowerTriMMatrix_apply_of_lt _ (not_le.mp hij)]
    have hne : i ≠ j := fun h ↦ hij (by simp [h])
    simp [hne]

/-- Theorem 3.2 (lines 608–619): $\mathcal{E}_n^{-1} = \frac{1}{2} (\mathcal{M}_n(1) + I_n)$. -/
theorem mersenneEulerMatrixZero_inv (n : ℕ) :
    (mersenneEulerMatrixZero n : Matrix (Fin n) (Fin n) R)⁻¹ =
      algebraMap ℚ R (1 / 2) • (mersennePascalMatrixOne n + 1) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, mersenneEulerMatrixZero_mul_pascal_add_one, smul_smul]
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]
    norm_num
  rw [hhalf, one_smul]

/-- The $M$-binomial-shifted Mersenne-Bernoulli matrix $\mathcal{B}_n(x +_M y)$ (line 624),
with $(i, j)$ entry $\binom{i-1}{j-1}_M B_{i-j,M}(x +_M y)$ for $i \ge j$ and $0$ otherwise. -/
noncomputable def mersenneBernoulliMatrixMBinom (n : ℕ) (x y : R) : Matrix (Fin n) (Fin n) R :=
  lowerTriMMatrix n fun d ↦ evalMBinom (mersenneBernoulliPolyOver R d) x y

/-- Lower-triangular unfolding of `mersenneBernoulliMatrixMBinom`. -/
theorem mersenneBernoulliMatrixMBinom_eq_lowerTri (n : ℕ) (x y : R) :
    mersenneBernoulliMatrixMBinom n x y =
      lowerTriMMatrix n fun d ↦ evalMBinom (mersenneBernoulliPolyOver R d) x y := by
  rw [mersenneBernoulliMatrixMBinom]

/-- The $M$-binomial-shifted Mersenne-Euler matrix $\mathcal{E}_n(x +_M y)$ (line 628),
with $(i, j)$ entry $\binom{i-1}{j-1}_M E_{i-j,M}(x +_M y)$ for $i \ge j$ and $0$ otherwise. -/
noncomputable def mersenneEulerMatrixMBinom (n : ℕ) (x y : R) : Matrix (Fin n) (Fin n) R :=
  lowerTriMMatrix n fun d ↦ evalMBinom (mersenneEulerPolyOver R d) x y

/-- Lower-triangular unfolding of `mersenneEulerMatrixMBinom`. -/
theorem mersenneEulerMatrixMBinom_eq_lowerTri (n : ℕ) (x y : R) :
    mersenneEulerMatrixMBinom n x y =
      lowerTriMMatrix n fun d ↦ evalMBinom (mersenneEulerPolyOver R d) x y := by
  rw [mersenneEulerMatrixMBinom]

/-- Theorem 3.3 (Eq. `(25)`, line 624):
$\mathcal{B}_n(x +_M y) = \mathcal{B}_n(x)\mathcal{M}_n(y)$. -/
theorem mersenneBernoulliMatrixMBinom_eq_mul (n : ℕ) (x y : R) :
    mersenneBernoulliMatrixMBinom n x y =
      mersenneBernoulliMatrix n x * mersennePascalMatrix n y := by
  ext i j
  rw [mersenneBernoulliMatrixMBinom, mersenneBernoulliMatrix, mersennePascalMatrix_eq_lowerTri,
    lowerTriMMatrix_mul_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [lowerTriMMatrix_apply_of_le _ hij, hij, ↓reduceIte]
    congr 1
    rw [evalMBinom_mersenneBernoulliPoly, ← sum_range_reflect]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ (i : ℕ) - (j : ℕ) := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [Nat.add_succ_sub_one, add_zero, mersenneBinom_sub_self hrd, Nat.sub_sub_self hrd]
  · simp only [lowerTriMMatrix_apply_of_lt _ (not_le.mp hij), hij, ↓reduceIte]

/-- Commuted product form in the proof of Theorem 3.3 (line 645):
$\mathcal{B}_n(x +_M y) = \mathcal{M}_n(y)\mathcal{B}_n(x)$. -/
theorem mersenneBernoulliMatrixMBinom_eq_mul' (n : ℕ) (x y : R) :
    mersenneBernoulliMatrixMBinom n x y =
      mersennePascalMatrix n y * mersenneBernoulliMatrix n x := by
  ext i j
  rw [mersenneBernoulliMatrixMBinom, mersenneBernoulliMatrix, mersennePascalMatrix_eq_lowerTri,
    lowerTriMMatrix_mul_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [lowerTriMMatrix_apply_of_le _ hij, hij, ↓reduceIte]
    congr 1
    rw [evalMBinom_mersenneBernoulliPoly]
    refine sum_congr rfl fun r _ ↦ ?_
    ring
  · simp only [lowerTriMMatrix_apply_of_lt _ (not_le.mp hij), hij, ↓reduceIte]

/-- Theorem 3.3 (Eq. `(26)`, line 628):
$\mathcal{E}_n(x +_M y) = \mathcal{E}_n(x)\mathcal{M}_n(y)$. -/
theorem mersenneEulerMatrixMBinom_eq_mul (n : ℕ) (x y : R) :
    mersenneEulerMatrixMBinom n x y =
      mersenneEulerMatrix n x * mersennePascalMatrix n y := by
  ext i j
  rw [mersenneEulerMatrixMBinom, mersenneEulerMatrix, mersennePascalMatrix_eq_lowerTri,
    lowerTriMMatrix_mul_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [lowerTriMMatrix_apply_of_le _ hij, hij, ↓reduceIte]
    congr 1
    rw [evalMBinom_mersenneEulerPoly, ← sum_range_reflect]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ (i : ℕ) - (j : ℕ) := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [Nat.add_succ_sub_one, add_zero, mersenneBinom_sub_self hrd, Nat.sub_sub_self hrd]
  · simp only [lowerTriMMatrix_apply_of_lt _ (not_le.mp hij), hij, ↓reduceIte]

/-- Commuted product form for the Mersenne-Euler matrix (line 647):
$\mathcal{E}_n(x +_M y) = \mathcal{M}_n(y)\mathcal{E}_n(x)$. -/
theorem mersenneEulerMatrixMBinom_eq_mul' (n : ℕ) (x y : R) :
    mersenneEulerMatrixMBinom n x y =
      mersennePascalMatrix n y * mersenneEulerMatrix n x := by
  ext i j
  rw [mersenneEulerMatrixMBinom, mersenneEulerMatrix, mersennePascalMatrix_eq_lowerTri,
    lowerTriMMatrix_mul_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · simp only [lowerTriMMatrix_apply_of_le _ hij, hij, ↓reduceIte]
    congr 1
    rw [evalMBinom_mersenneEulerPoly]
    refine sum_congr rfl fun r _ ↦ ?_
    ring
  · simp only [lowerTriMMatrix_apply_of_lt _ (not_le.mp hij), hij, ↓reduceIte]

/-- Factorization $\mathcal{B}_n(x) = \mathcal{B}_n \mathcal{M}_n(x)$. -/
theorem mersenneBernoulliMatrix_eq_zero_mul (n : ℕ) (x : R) :
    mersenneBernoulliMatrix n x = mersenneBernoulliMatrixZero n * mersennePascalMatrix n x := by
  have h := mersenneBernoulliMatrixMBinom_eq_mul n (0 : R) x
  have h0 : mersenneBernoulliMatrixMBinom n (0 : R) x = mersenneBernoulliMatrix n x := by
    ext i j
    simp [mersenneBernoulliMatrixMBinom, mersenneBernoulliMatrix, lowerTriMMatrix]
  rw [h0] at h
  exact h

/-- Factorization $\mathcal{E}_n(x) = \mathcal{E}_n \mathcal{M}_n(x)$. -/
theorem mersenneEulerMatrix_eq_zero_mul (n : ℕ) (x : R) :
    mersenneEulerMatrix n x = mersenneEulerMatrixZero n * mersennePascalMatrix n x := by
  have h := mersenneEulerMatrixMBinom_eq_mul n (0 : R) x
  have h0 : mersenneEulerMatrixMBinom n (0 : R) x = mersenneEulerMatrix n x := by
    ext i j
    simp [mersenneEulerMatrixMBinom, mersenneEulerMatrix, lowerTriMMatrix]
  rw [h0] at h
  exact h

/-- Corollary 3.4 (first identity, line 651):
$(\mathcal{B}_n(x))^{-1} = (\mathcal{M}_n(x))^{-1} \mathcal{B}_n^{-1}$. -/
theorem mersenneBernoulliMatrix_inv (n : ℕ) (x : R) :
    (mersenneBernoulliMatrix n x)⁻¹ =
      (mersennePascalMatrix n x)⁻¹ * (mersenneBernoulliMatrixZero n)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hdet : IsUnit (mersenneBernoulliMatrixZero n : Matrix (Fin n) (Fin n) R).det := by
    refine isUnit_iff_exists_inv.mpr
      ⟨(mersenneBernoulliInvMatrix n : Matrix (Fin n) (Fin n) R).det, ?_⟩
    rw [mul_comm, ← Matrix.det_mul,
      mersenneBernoulliInvMatrix_mul_mersenneBernoulliMatrixZero, Matrix.det_one]
  rw [mersenneBernoulliMatrix_eq_zero_mul, mersennePascalMatrix_inv, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mersennePascalMatrix n x),
    mersennePascalMatrix_mul_mersennePascalInvMatrix, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hdet]

/-- Corollary 3.4 (second identity, line 651):
$(\mathcal{E}_n(x))^{-1} = (\mathcal{M}_n(x))^{-1} \mathcal{E}_n^{-1}$. -/
theorem mersenneEulerMatrix_inv (n : ℕ) (x : R) :
    (mersenneEulerMatrix n x)⁻¹ =
      (mersennePascalMatrix n x)⁻¹ * (mersenneEulerMatrixZero n)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hE : (mersenneEulerMatrixZero n : Matrix (Fin n) (Fin n) R) *
      (mersenneEulerMatrixZero n)⁻¹ = 1 := by
    rw [mersenneEulerMatrixZero_inv, Matrix.mul_smul,
      mersenneEulerMatrixZero_mul_pascal_add_one, smul_smul]
    have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
    rw [hhalf, one_smul]
  rw [mersenneEulerMatrix_eq_zero_mul, mersennePascalMatrix_inv, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mersennePascalMatrix n x),
    mersennePascalMatrix_mul_mersennePascalInvMatrix, Matrix.one_mul, hE]

end MatrixTheorems

/-! ### Explicit $3 \times 3$ matrices $\mathcal{B}_3(x)$, $\mathcal{B}_3(x)^{-1}$,
$\mathcal{E}_3(x)$, and $\mathcal{E}_3(x)^{-1}$ (lines 656–683) -/

section ExplicitThreeByThree

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma mersenne_one_cast : (mersenne 1 : R) = 1 := by norm_num [mersenne]

omit [Algebra ℚ R] in
private lemma mersenne_two_cast : (mersenne 2 : R) = 3 := by norm_num [mersenne]

omit [Algebra ℚ R] in
private lemma mersenne_one_q : (mersenne 1 : ℚ) = 1 := by norm_num [mersenne]

omit [Algebra ℚ R] in
private lemma mersenne_two_q : (mersenne 2 : ℚ) = 3 := by norm_num [mersenne]

omit [Algebra ℚ R] in
private lemma mersenne_three_q : (mersenne 3 : ℚ) = 7 := by norm_num [mersenne]

private lemma mersenneBernoulliPoly_zero_eval (x : R) :
    Polynomial.eval x (mersenneBernoulliPolyOver R 0) = 1 := by
  simp [mersenneBernoulliPoly_eval]

private lemma mersenneEulerPoly_zero_eval (x : R) :
    Polynomial.eval x (mersenneEulerPolyOver R 0) = 1 := by
  simp [mersenneEulerPoly_eval]

private lemma algebraMap_three_div_two :
    algebraMap ℚ R (3 / 2) = 3 * algebraMap ℚ R 2⁻¹ := by
  rw [show (3 / 2 : ℚ) = 3 * 2⁻¹ by norm_num, map_mul, map_ofNat]

/-- Explicit entries of $\mathcal{B}_3(x)$ (lines 657–662):
$\begin{bmatrix} 1 & 0 & 0 \\ x - \frac{1}{3} & 1 & 0 \\
x^2 - x + \frac{4}{21} & 3x - 1 & 1 \end{bmatrix}$. -/
theorem mersenneBernoulliMatrix_three_entries (x : R) :
    mersenneBernoulliMatrix 3 x 0 0 = 1 ∧
    mersenneBernoulliMatrix 3 x 0 1 = 0 ∧
    mersenneBernoulliMatrix 3 x 0 2 = 0 ∧
    mersenneBernoulliMatrix 3 x 1 0 = x - algebraMap ℚ R (1 / 3) ∧
    mersenneBernoulliMatrix 3 x 1 1 = 1 ∧
    mersenneBernoulliMatrix 3 x 1 2 = 0 ∧
    mersenneBernoulliMatrix 3 x 2 0 = x ^ 2 - x + algebraMap ℚ R (4 / 21) ∧
    mersenneBernoulliMatrix 3 x 2 1 = 3 * x - 1 ∧
    mersenneBernoulliMatrix 3 x 2 2 = 1 := by
  have hm2 : (mersenne 2 : R) = 3 := mersenne_two_cast
  have h3inv : (3 : R) * algebraMap ℚ R 3⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
  have hneg : algebraMap ℚ R (-1 / 3) = -algebraMap ℚ R 3⁻¹ := by
    rw [show (-1 / 3 : ℚ) = -(3⁻¹ : ℚ) by norm_num, map_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix, mersenneBernoulliPoly_zero_eval]
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix]
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix]
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix, mersenneBernoulliPoly_eval, sum_range_succ,
      mersenneBernoulli_zero, mersenneBernoulli_one, hneg]; ring
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix, mersenneBernoulliPoly_zero_eval]
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix]
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix, mersenneBernoulliPoly_eval, sum_range_succ,
      mersenneBernoulli_zero, mersenneBernoulli_one, mersenneBernoulli_two, hm2, hneg]
    linear_combination -x * h3inv
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix, mersenneBernoulliPoly_eval, sum_range_succ,
      mersenneBernoulli_zero, mersenneBernoulli_one, hm2, hneg]
    linear_combination -h3inv
  · simp [mersenneBernoulliMatrix, lowerTriMMatrix, mersenneBernoulliPoly_zero_eval]

/-- Explicit entries of $(\mathcal{B}_3(x))^{-1}$ (lines 663–668):
$\begin{bmatrix} 1 & 0 & 0 \\ -x + \frac{1}{3} & 1 & 0 \\
2x^2 - x + \frac{1}{7} & -3x + 1 & 1 \end{bmatrix}$. -/
theorem mersenneBernoulliMatrix_three_inv_entries (x : R) :
    (mersenneBernoulliMatrix 3 x)⁻¹ 0 0 = 1 ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 0 1 = 0 ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 0 2 = 0 ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 1 0 = -x + algebraMap ℚ R (1 / 3) ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 1 1 = 1 ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 1 2 = 0 ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 2 0 = 2 * x ^ 2 - x + algebraMap ℚ R (1 / 7) ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 2 1 = -3 * x + 1 ∧
    (mersenneBernoulliMatrix 3 x)⁻¹ 2 2 = 1 := by
  have hm1 : (mersenne 1 : R) = 1 := mersenne_one_cast
  have hm2 : (mersenne 2 : R) = 3 := mersenne_two_cast
  have hm1q : (mersenne 1 : ℚ) = 1 := mersenne_one_q
  have hm2q : (mersenne 2 : ℚ) = 3 := mersenne_two_q
  have hm3q : (mersenne 3 : ℚ) = 7 := mersenne_three_q
  have h3inv : (3 : R) * algebraMap ℚ R 3⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
  rw [mersenneBernoulliMatrix_inv, mersennePascalMatrix_inv, mersenneBernoulliMatrixZero_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, mersennePascalInvMatrix, mersenneBernoulliInvMatrix,
      lowerTriMMatrix, mersennePascalInvSeq_eq, hm1q]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq, hm1q, hm2q]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq, hm1, hm1q]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix]
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, le_refl, ↓reduceIte, Nat.zero_le, Nat.le_of_lt Nat.one_lt_two, Nat.sub_self,
      Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,
      mersenneBinom_self, mersenneBinom_zero_right, mersenneBinom_one_right, Nat.cast_one,
      one_mul, mul_one, zero_add, mersennePascalInvSeq_eq, pow_zero, pow_one, map_one,
      hm2, hm1q, hm2q, hm3q, one_div]
    have hq : (-1 : ℚ) ^ 2 * 2 = 2 := by norm_num
    rw [hq, map_ofNat, inv_one, map_one, map_neg, map_one]
    linear_combination -x * h3inv
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq, hm1, hm2, hm1q, hm2q]
    linear_combination h3inv
  · simp [Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersenneBernoulliInvMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq, hm1q]

/-- Explicit entries of $\mathcal{E}_3(x)$ (lines 670–675):
$\begin{bmatrix} 1 & 0 & 0 \\ x - \frac{1}{2} & 1 & 0 \\
x^2 - \frac{3}{2}x + \frac{1}{4} & 3x - \frac{3}{2} & 1 \end{bmatrix}$. -/
theorem mersenneEulerMatrix_three_entries (x : R) :
    mersenneEulerMatrix 3 x 0 0 = 1 ∧
    mersenneEulerMatrix 3 x 0 1 = 0 ∧
    mersenneEulerMatrix 3 x 0 2 = 0 ∧
    mersenneEulerMatrix 3 x 1 0 = x - algebraMap ℚ R (1 / 2) ∧
    mersenneEulerMatrix 3 x 1 1 = 1 ∧
    mersenneEulerMatrix 3 x 1 2 = 0 ∧
    mersenneEulerMatrix 3 x 2 0 = x ^ 2 - algebraMap ℚ R (3 / 2) * x + algebraMap ℚ R (1 / 4) ∧
    mersenneEulerMatrix 3 x 2 1 = 3 * x - algebraMap ℚ R (3 / 2) ∧
    mersenneEulerMatrix 3 x 2 2 = 1 := by
  have hm2 : (mersenne 2 : R) = 3 := mersenne_two_cast
  have h2inv : (2 : R) * algebraMap ℚ R 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
  have hneg : algebraMap ℚ R (-1 / 2) = -algebraMap ℚ R 2⁻¹ := by
    rw [show (-1 / 2 : ℚ) = -(2⁻¹ : ℚ) by norm_num, map_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mersenneEulerMatrix, lowerTriMMatrix, mersenneEulerPoly_zero_eval]
  · simp [mersenneEulerMatrix, lowerTriMMatrix]
  · simp [mersenneEulerMatrix, lowerTriMMatrix]
  · simp [mersenneEulerMatrix, lowerTriMMatrix, mersenneEulerPoly_eval, sum_range_succ,
      mersenneEuler_zero, mersenneEuler_one, hneg]; ring
  · simp [mersenneEulerMatrix, lowerTriMMatrix, mersenneEulerPoly_zero_eval]
  · simp [mersenneEulerMatrix, lowerTriMMatrix]
  · simp [mersenneEulerMatrix, lowerTriMMatrix, mersenneEulerPoly_eval, sum_range_succ,
      mersenneEuler_zero, mersenneEuler_one, mersenneEuler_two, hm2, hneg,
      algebraMap_three_div_two]
    ring
  · simp [mersenneEulerMatrix, lowerTriMMatrix, mersenneEulerPoly_eval, sum_range_succ,
      mersenneEuler_zero, mersenneEuler_one, hm2, hneg, algebraMap_three_div_two]
    ring
  · simp [mersenneEulerMatrix, lowerTriMMatrix, mersenneEulerPoly_zero_eval]

/-- Explicit entries of $(\mathcal{E}_3(x))^{-1}$ (lines 677–682):
$\begin{bmatrix} 1 & 0 & 0 \\ -x + \frac{1}{2} & 1 & 0 \\
2x^2 - \frac{3}{2}x + \frac{1}{2} & -3x + \frac{3}{2} & 1 \end{bmatrix}$. -/
theorem mersenneEulerMatrix_three_inv_entries (x : R) :
    (mersenneEulerMatrix 3 x)⁻¹ 0 0 = 1 ∧
    (mersenneEulerMatrix 3 x)⁻¹ 0 1 = 0 ∧
    (mersenneEulerMatrix 3 x)⁻¹ 0 2 = 0 ∧
    (mersenneEulerMatrix 3 x)⁻¹ 1 0 = -x + algebraMap ℚ R (1 / 2) ∧
    (mersenneEulerMatrix 3 x)⁻¹ 1 1 = 1 ∧
    (mersenneEulerMatrix 3 x)⁻¹ 1 2 = 0 ∧
    (mersenneEulerMatrix 3 x)⁻¹ 2 0 =
      2 * x ^ 2 - algebraMap ℚ R (3 / 2) * x + algebraMap ℚ R (1 / 2) ∧
    (mersenneEulerMatrix 3 x)⁻¹ 2 1 = -3 * x + algebraMap ℚ R (3 / 2) ∧
    (mersenneEulerMatrix 3 x)⁻¹ 2 2 = 1 := by
  have hm1 : (mersenne 1 : R) = 1 := mersenne_one_cast
  have hm2 : (mersenne 2 : R) = 3 := mersenne_two_cast
  have h2inv : algebraMap ℚ R 2⁻¹ * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
  rw [mersenneEulerMatrix_inv, mersennePascalMatrix_inv, mersenneEulerMatrixZero_inv,
    Matrix.mul_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.smul_apply, Matrix.mul_apply, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq]
    linear_combination h2inv
  · simp [Matrix.smul_apply, Matrix.mul_apply, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix]
  · simp [Matrix.smul_apply, Matrix.mul_apply, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix]
  · simp [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq]
    linear_combination -x * h2inv
  · simp [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq,
      hm1]
    linear_combination h2inv
  · simp [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
      mersennePascalInvMatrix, mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      le_refl, ↓reduceIte, Nat.le_of_lt Nat.one_lt_two, Nat.zero_le, Nat.sub_self,
      Nat.sub_zero, Nat.reduceSub, mersenneBinom_self, mersenneBinom_zero_right,
      mersenneBinom_one_right, Nat.cast_one, one_mul, mul_one, zero_mul, add_zero,
      mersennePascalInvSeq_eq, pow_zero, pow_one, Fin.isValue, Fin.reduceEq,
      Nat.reduceDiv, map_one, map_neg, one_div, hm2, algebraMap_three_div_two]
    have hq : (-1 : ℚ) ^ 2 * 2 = 2 := by norm_num
    rw [hq, map_ofNat]
    linear_combination 2 * x ^ 2 * h2inv
  · simp [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq,
      hm1, hm2, algebraMap_three_div_two]
    linear_combination -3 * x * h2inv
  · simp [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, mersennePascalInvMatrix,
      mersennePascalMatrixOne, mersennePascalMatrix, lowerTriMMatrix, mersennePascalInvSeq_eq]
    linear_combination h2inv

end ExplicitThreeByThree

end Papers.arxiv_2607_01269
