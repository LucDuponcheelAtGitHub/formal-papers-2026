module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10890.BidiagonalFactorization
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin

/-!
# Recursion Polynomials, Christoffel–Darboux Formulas, and Biorthogonal Eigenvectors

Left and right recursion polynomials associated with a `(p, q)`-banded semi-infinite matrix `T`,
Casorati determinant identities `P_N = α_N det A_N = β_N det B_N`, determinantal polynomials
`Q_{n,N}` and `R_{n,N}`, adjugate identities, generalized and confluent Christoffel–Darboux
formulas, biorthogonal left and right eigenvectors of the leading principal truncations `T^{[N]}`,
Christoffel numbers, linear-form expansions, and total-mass identities for *Spectral theory for
Markov chains with transition matrix admitting a stochastic bidiagonal factorization*
(`arXiv:2601.10890`, Appendix B). All declarations are proved under standard Lean axioms.

## Main declarations

* Initial condition matrices: `IsLowerUnitriangular`, `rectId`.
* Recursion polynomials: `rightRecPoly`, `leftRecPoly`, `rightRecPoly_rec`, `leftRecPoly_rec`,
  `eq_sum_rightRecPoly_of_rec`, `eq_sum_leftRecPoly_of_rec`.
* Characteristic polynomials & Casorati blocks: `charPolyN`, `alphaConst`, `betaConst`,
  `leftPolyBlock`, `rightPolyBlock`, `charPolyN_eq_betaConst_mul_det_rightPolyBlock`,
  `charPolyN_eq_alphaConst_mul_det_leftPolyBlock`.
* Determinantal polynomials & Christoffel–Darboux: `detPolyQ`, `detPolyR`,
  `adjugate_mulVec_detPolyR`, `vecMul_adjugate_detPolyQ`, `generalized_christoffel_darboux`,
  `confluent_christoffel_darboux`.
* Biorthogonal eigenvectors & Christoffel numbers: `detRightEigvec`, `detLeftEigvec`,
  `eigvecMatU`, `eigvecMatW`, `truncMat_pow_eq_eigvecMatU_mul_diagonal_mul_eigvecMatW`,
  `christoffelRho`, `christoffelMu`, `detRightEigvec_eq_sum_christoffelRho`,
  `detLeftEigvec_eq_sum_christoffelMu`, `sum_christoffelRho_mul_christoffelMu_eq_rectId`.
-/

public section

namespace Papers.arxiv_2601_10890

open Matrix Polynomial
open scoped BigOperators

private lemma eval_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma sum_fin_dite_lt {m n : ℕ} (hmn : m ≤ n) (f : Fin m → ℝ) :
    (∑ i : Fin n, if hi : i.1 < m then f ⟨i.1, hi⟩ else 0) = ∑ j : Fin m, f j := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < m then f ⟨k, hk⟩ else 0
  have h1 : (∑ i : Fin n, if hi : i.1 < m then f ⟨i.1, hi⟩ else 0) = ∑ k ∈ Finset.range n, g k :=
    Fin.sum_univ_eq_sum_range g n
  have h2 : (∑ j : Fin m, f j) = ∑ k ∈ Finset.range m, g k := by
    rw [← Fin.sum_univ_eq_sum_range g m]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, j.2, ↓reduceDIte]
  rw [h1, h2]
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  simp only [g, hnot, ↓reduceDIte]

/-! ### 1. Lower unitriangular initial condition matrices -/

/-- A square matrix `M` over `ℝ` is lower unitriangular if its diagonal entries are `1` and all
strictly upper-triangular entries vanish. -/
def IsLowerUnitriangular {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ i, M i i = 1) ∧ (∀ i j, i < j → M i j = 0)

theorem isLowerUnitriangular_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} :
    IsLowerUnitriangular M ↔ (∀ i, M i i = 1) ∧ (∀ i j, i < j → M i j = 0) := by rfl

private lemma det_of_lowerTriangular_fin {R : Type*} [CommRing R] {k : ℕ}
    {M : Matrix (Fin k) (Fin k) R} (hM : ∀ i j : Fin k, i < j → M i j = 0) :
    M.det = ∏ i : Fin k, M i i := by
  rw [← Matrix.det_transpose]
  have hbt : Mᵀ.BlockTriangular id := fun i j hij ↦ hM j i hij
  rw [Matrix.BlockTriangular.det_fintype hbt]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : Unique {j : Fin k // id j = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, ha⟩ ↦ Subtype.ext ha⟩
  rw [Matrix.det_unique, Matrix.toSquareBlock_def]
  have hdef : (default : {j : Fin k // id j = i}).1 = i := (default : {j : Fin k // id j = i}).2
  exact congrArg₂ M hdef hdef

theorem IsLowerUnitriangular.det_eq_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsLowerUnitriangular M) : M.det = 1 := by
  rw [det_of_lowerTriangular_fin hM.2]; simp [hM.1]

theorem IsLowerUnitriangular.isUnit_det {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsLowerUnitriangular M) : IsUnit M.det := by
  rw [hM.det_eq_one]; exact isUnit_one

theorem IsLowerUnitriangular.mul_nonsing_inv {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsLowerUnitriangular M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M hM.isUnit_det

theorem IsLowerUnitriangular.nonsing_inv_mul {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsLowerUnitriangular M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M hM.isUnit_det

theorem IsLowerUnitriangular.inv {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsLowerUnitriangular M) : IsLowerUnitriangular M⁻¹ := by
  have hmul : M * M⁻¹ = 1 := hM.mul_nonsing_inv
  have hmain : ∀ n : ℕ, ∀ (i : Fin k), i.1 = n →
      M⁻¹ i i = 1 ∧ ∀ j : Fin k, i < j → M⁻¹ i j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hrow : ∀ j : Fin k, i ≤ j → M⁻¹ i j = if i = j then 1 else 0 := by
        intro j hij
        have h := congrFun (congrFun hmul i) j
        rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i] at h
        · simpa [hM.1 i] using h
        · intro l _ hli
          rcases lt_or_gt_of_ne hli with hlt | hgt
          · rw [(ih l.1 (by omega) l rfl).2 j (lt_of_lt_of_le hlt hij), mul_zero]
          · rw [hM.2 i l hgt, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      exact ⟨by simpa using hrow i le_rfl,
        fun j hij ↦ by simpa [ne_of_lt hij] using hrow j (le_of_lt hij)⟩
  exact ⟨fun i ↦ (hmain i.1 i rfl).1, fun i j hij ↦ (hmain i.1 i rfl).2 j hij⟩

/-- Rectangular identity matrix `I_{q, p}` with entry `1` when row and column indices coincide
as natural numbers and `0` otherwise. -/
def rectId (q p : ℕ) : Matrix (Fin q) (Fin p) ℝ :=
  fun i j ↦ if i.1 = j.1 then 1 else 0

theorem rectId_def (q p : ℕ) : rectId q p = fun i j ↦ if i.1 = j.1 then 1 else 0 := by rfl

@[simp] theorem rectId_apply (q p : ℕ) (i : Fin q) (j : Fin p) :
    rectId q p i j = if i.1 = j.1 then 1 else 0 := by rfl

/-! ### 2. Left and right recursion polynomials -/

theorem IsBanded.transpose {p q : ℕ} {T : ℕ → ℕ → ℝ} (hT : IsBanded p q T) :
    IsBanded q p (fun i j ↦ T j i) := fun _ _ hij ↦
  hij.elim (fun h ↦ hT.eq_zero_of_add_lt_right h) (fun h ↦ hT.eq_zero_of_add_lt_left h)

/-- Right recursion polynomials `B^{(b)}_n(x)` determined by the initial condition matrix `ξ`
and the recursion `∑_k T_{n,k} B^{(b)}_k(x) = x B^{(b)}_n(x)`. -/
noncomputable def rightRecPoly (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (b : Fin q) : ℕ → Polynomial ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦
    if hn : n < q then Polynomial.C (ξ ⟨n, hn⟩ b)
    else
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 b)
      let m := n - q
      have hm : m < n := Nat.sub_lt (by omega) hq
      Polynomial.C (T m (m + q))⁻¹ *
        (Polynomial.X * ih m hm - ∑ k : Fin n, Polynomial.C (T m k.1) * ih k.1 k.2)

/-- Left recursion polynomials `A^{(a)}_n(x)` determined by the initial condition matrix `ν`
and the recursion `∑_k A^{(a)}_k(x) T_{k,n} = x A^{(a)}_n(x)`. -/
noncomputable def leftRecPoly (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (a : Fin p) : ℕ → Polynomial ℝ :=
  rightRecPoly p (fun i j ↦ T j i) ν a

theorem leftRecPoly_eq_rightRecPoly_transpose (p : ℕ) (T : ℕ → ℕ → ℝ)
    (ν : Matrix (Fin p) (Fin p) ℝ) (a : Fin p) (n : ℕ) :
    leftRecPoly p T ν a n = rightRecPoly p (fun i j ↦ T j i) ν a n := by rfl

theorem rightRecPoly_of_lt {q : ℕ} {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    (b : Fin q) {n : ℕ} (hn : n < q) :
    rightRecPoly q T ξ b n = Polynomial.C (ξ ⟨n, hn⟩ b) := by
  rw [rightRecPoly, WellFounded.fix_eq]; simp only [hn, ↓reduceDIte]

theorem leftRecPoly_of_lt {p : ℕ} {T : ℕ → ℕ → ℝ} {ν : Matrix (Fin p) (Fin p) ℝ}
    (a : Fin p) {n : ℕ} (hn : n < p) :
    leftRecPoly p T ν a n = Polynomial.C (ν ⟨n, hn⟩ a) :=
  rightRecPoly_of_lt a hn

theorem rightRecPoly_zero {q : ℕ} {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (b : Fin q) :
    rightRecPoly q T ξ b 0 = if b.1 = 0 then 1 else 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 b)
  rw [rightRecPoly_of_lt b hq]
  split_ifs with hb
  · rw [show b = ⟨0, hq⟩ from Fin.ext hb, hξ.1, map_one]
  · rw [hξ.2 ⟨0, hq⟩ b (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hb)), map_zero]

theorem leftRecPoly_zero {p : ℕ} {T : ℕ → ℕ → ℝ} {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) (a : Fin p) :
    leftRecPoly p T ν a 0 = if a.1 = 0 then 1 else 0 :=
  rightRecPoly_zero hν a

theorem rightRecPoly_add_q {q : ℕ} {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    (b : Fin q) (m : ℕ) :
    rightRecPoly q T ξ b (m + q) =
      Polynomial.C (T m (m + q))⁻¹ *
        (Polynomial.X * rightRecPoly q T ξ b m -
          ∑ k ∈ Finset.range (m + q), Polynomial.C (T m k) * rightRecPoly q T ξ b k) := by
  have hnot : ¬ (m + q < q) := by omega
  have hstep : rightRecPoly q T ξ b (m + q) =
      Polynomial.C (T (m + q - q) (m + q - q + q))⁻¹ *
        (Polynomial.X * rightRecPoly q T ξ b (m + q - q) -
          ∑ k : Fin (m + q), Polynomial.C (T (m + q - q) k.1) * rightRecPoly q T ξ b k.1) := by
    conv_lhs => rw [rightRecPoly, WellFounded.fix_eq]
    simp only [hnot, ↓reduceDIte]; rfl
  rw [hstep, Nat.add_sub_cancel,
    Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (T m k) * rightRecPoly q T ξ b k) (m + q)]

theorem leftRecPoly_add_p {p : ℕ} {T : ℕ → ℕ → ℝ} {ν : Matrix (Fin p) (Fin p) ℝ}
    (a : Fin p) (m : ℕ) :
    leftRecPoly p T ν a (m + p) =
      Polynomial.C (T (m + p) m)⁻¹ *
        (Polynomial.X * leftRecPoly p T ν a m -
          ∑ k ∈ Finset.range (m + p), leftRecPoly p T ν a k * Polynomial.C (T k m)) := by
  rw [leftRecPoly_eq_rightRecPoly_transpose, rightRecPoly_add_q]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem rightRecPoly_rec {q : ℕ} {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    (b : Fin q) {m : ℕ} (hSup : T m (m + q) ≠ 0) :
    ∑ k ∈ Finset.range (m + q + 1), Polynomial.C (T m k) * rightRecPoly q T ξ b k =
      Polynomial.X * rightRecPoly q T ξ b m := by
  rw [Finset.sum_range_succ, rightRecPoly_add_q, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hSup, map_one, one_mul, add_sub_cancel]

theorem leftRecPoly_rec {p : ℕ} {T : ℕ → ℕ → ℝ} {ν : Matrix (Fin p) (Fin p) ℝ}
    (a : Fin p) {m : ℕ} (hSub : T (m + p) m ≠ 0) :
    ∑ k ∈ Finset.range (m + p + 1), leftRecPoly p T ν a k * Polynomial.C (T k m) =
      Polynomial.X * leftRecPoly p T ν a m := by
  simpa [leftRecPoly_eq_rightRecPoly_transpose, mul_comm] using
    rightRecPoly_rec (T := fun i j ↦ T j i) (ξ := ν) a (m := m) hSub

theorem eval_rightRecPoly_rec {q : ℕ} {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    (b : Fin q) {m : ℕ} (hSup : T m (m + q) ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (m + q + 1), T m k * (rightRecPoly q T ξ b k).eval x =
      x * (rightRecPoly q T ξ b m).eval x := by
  have h := congrArg (Polynomial.eval x) (rightRecPoly_rec (ξ := ξ) b hSup)
  rw [eval_finset_sum_eq] at h; simpa using h

theorem eval_leftRecPoly_rec {p : ℕ} {T : ℕ → ℕ → ℝ} {ν : Matrix (Fin p) (Fin p) ℝ}
    (a : Fin p) {m : ℕ} (hSub : T (m + p) m ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (m + p + 1), (leftRecPoly p T ν a k).eval x * T k m =
      x * (leftRecPoly p T ν a m).eval x := by
  have h := congrArg (Polynomial.eval x) (leftRecPoly_rec (ν := ν) a hSub)
  rw [eval_finset_sum_eq] at h; simpa using h

/-- Uniqueness of right recursion solutions: any scalar sequence `v` satisfying the `q`-step
right recursion for `m < M` is the linear combination of `B^{(b)}_n(x)` with coefficients
`ξ⁻¹ *ᵥ (v|_q)` for all `n < M + q`. -/
theorem eq_sum_rightRecPoly_of_rec {q M : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ)
    (hSup : ∀ n, T n (n + q) ≠ 0) {x : ℝ} {v : ℕ → ℝ}
    (hv : ∀ m < M, ∑ k ∈ Finset.range (m + q + 1), T m k * v k = x * v m) :
    ∀ n < M + q,
      v n = ∑ b : Fin q, (rightRecPoly q T ξ b n).eval x * (ξ⁻¹ *ᵥ fun i : Fin q ↦ v i.1) b := by
  set c : Fin q → ℝ := ξ⁻¹ *ᵥ fun i : Fin q ↦ v i.1
  let w : ℕ → ℝ := fun n ↦ ∑ b : Fin q, (rightRecPoly q T ξ b n).eval x * c b
  have hw_rec : ∀ m, ∑ k ∈ Finset.range (m + q + 1), T m k * w k = x * w m := fun m ↦ by
    calc ∑ k ∈ Finset.range (m + q + 1), T m k * w k
        = ∑ b : Fin q, (∑ k ∈ Finset.range (m + q + 1),
            T m k * (rightRecPoly q T ξ b k).eval x) * c b := by
          simp_rw [w, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ b : Fin q, (x * (rightRecPoly q T ξ b m).eval x) * c b :=
          Finset.sum_congr rfl fun b _ ↦ by rw [eval_rightRecPoly_rec b (hSup m) x]
      _ = x * w m := by
          simp_rw [w, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hnq : n < q
    · have hmul : (ξ *ᵥ c) ⟨n, hnq⟩ = v n := by
        simp [c, Matrix.mulVec_mulVec, hξ.mul_nonsing_inv]
      rw [← hmul, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [rightRecPoly_of_lt b hnq, Polynomial.eval_C]
    · set m := n - q
      have hmq : m + q = n := Nat.sub_add_cancel (Nat.le_of_not_lt hnq)
      have h1 := hv m (by omega); have h2 := hw_rec m
      rw [Finset.sum_range_succ] at h1 h2
      have hsum : ∑ k ∈ Finset.range (m + q), T m k * v k =
          ∑ k ∈ Finset.range (m + q), T m k * w k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; rw [ih k (by omega) (by omega)]
      rw [ih m (by omega) (by omega), hsum] at h1; rw [← hmq]
      have hmul_eq : T m (m + q) * v (m + q) = T m (m + q) * w (m + q) := by linarith
      exact mul_left_cancel₀ (hSup m) hmul_eq

/-- Uniqueness of left recursion solutions: dual to `eq_sum_rightRecPoly_of_rec`. -/
theorem eq_sum_leftRecPoly_of_rec {p M : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν)
    (hSub : ∀ n, T (n + p) n ≠ 0) {x : ℝ} {v : ℕ → ℝ}
    (hv : ∀ m < M, ∑ k ∈ Finset.range (m + p + 1), v k * T k m = x * v m) :
    ∀ n < M + p,
      v n = ∑ a : Fin p, (leftRecPoly p T ν a n).eval x * (ν⁻¹ *ᵥ fun i : Fin p ↦ v i.1) a :=
  eq_sum_rightRecPoly_of_rec hp hν hSub (T := fun i j ↦ T j i) fun m hm ↦ by
    simpa [mul_comm] using hv m hm

/-! ### 3. Characteristic polynomials, Casorati blocks, and determinant identities -/

/-- Characteristic polynomials `P_N(x)` of the leading principal truncations `T^{[N-1]}`,
with `P_0(x) = 1`. -/
noncomputable def charPolyN (T : ℕ → ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | N + 1 => (truncMat N T).charpoly

@[simp] theorem charPolyN_zero (T : ℕ → ℕ → ℝ) : charPolyN T 0 = 1 := by rfl
@[simp] theorem charPolyN_succ (T : ℕ → ℕ → ℝ) (N : ℕ) :
    charPolyN T (N + 1) = (truncMat N T).charpoly := by rfl

theorem charPolyN_monic (T : ℕ → ℕ → ℝ) : ∀ N, (charPolyN T N).Monic
  | 0 => Polynomial.monic_one
  | N + 1 => Matrix.charpoly_monic (truncMat N T)

theorem charPolyN_natDegree (T : ℕ → ℕ → ℝ) : ∀ N, (charPolyN T N).natDegree = N
  | 0 => Polynomial.natDegree_one
  | N + 1 => by rw [charPolyN_succ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem charPolyN_transpose (T : ℕ → ℕ → ℝ) : ∀ N, charPolyN (fun i j ↦ T j i) N = charPolyN T N
  | 0 => rfl
  | N + 1 => by
    have htr : truncMat N (fun i j ↦ T j i) = (truncMat N T)ᵀ := by ext i j; rfl
    rw [charPolyN_succ, charPolyN_succ, htr, Matrix.charpoly_transpose]

/-- Normalization constant `α_N = (-1)^{(p-1)N} ∏_{k < N} T_{k+p, k}`. -/
def alphaConst (T : ℕ → ℕ → ℝ) (p N : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((p - 1) * N) * ∏ k ∈ Finset.range N, T (k + p) k

/-- Normalization constant `β_N = (-1)^{(q-1)N} ∏_{k < N} T_{k, k+q}`. -/
def betaConst (T : ℕ → ℕ → ℝ) (q N : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((q - 1) * N) * ∏ k ∈ Finset.range N, T k (k + q)

theorem alphaConst_def (T : ℕ → ℕ → ℝ) (p N : ℕ) :
    alphaConst T p N = (-1 : ℝ) ^ ((p - 1) * N) * ∏ k ∈ Finset.range N, T (k + p) k := by rfl
theorem betaConst_def (T : ℕ → ℕ → ℝ) (q N : ℕ) :
    betaConst T q N = (-1 : ℝ) ^ ((q - 1) * N) * ∏ k ∈ Finset.range N, T k (k + q) := by rfl
@[simp] theorem alphaConst_zero (T : ℕ → ℕ → ℝ) (p : ℕ) : alphaConst T p 0 = 1 := by
  simp [alphaConst]
@[simp] theorem betaConst_zero (T : ℕ → ℕ → ℝ) (q : ℕ) : betaConst T q 0 = 1 := by
  simp [betaConst]
theorem alphaConst_eq_betaConst_transpose (T : ℕ → ℕ → ℝ) (p N : ℕ) :
    alphaConst T p N = betaConst (fun i j ↦ T j i) p N := by rfl

theorem betaConst_succ (T : ℕ → ℕ → ℝ) (q N : ℕ) :
    betaConst T q (N + 1) = (-1 : ℝ) ^ (q - 1) * betaConst T q N * T N (N + q) := by
  rw [betaConst_def, betaConst_def, Finset.prod_range_succ, mul_add, mul_one, pow_add]; ring

theorem alphaConst_succ (T : ℕ → ℕ → ℝ) (p N : ℕ) :
    alphaConst T p (N + 1) = (-1 : ℝ) ^ (p - 1) * alphaConst T p N * T (N + p) N :=
  betaConst_succ (fun i j ↦ T j i) p N

theorem betaConst_ne_zero {T : ℕ → ℕ → ℝ} {q : ℕ} (hSup : ∀ n, T n (n + q) ≠ 0) (N : ℕ) :
    betaConst T q N ≠ 0 := by
  rw [betaConst_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hSup k)

theorem alphaConst_ne_zero {T : ℕ → ℕ → ℝ} {p : ℕ} (hSub : ∀ n, T (n + p) n ≠ 0) (N : ℕ) :
    alphaConst T p N ≠ 0 :=
  betaConst_ne_zero (T := fun i j ↦ T j i) hSub N

/-- Left Casorati polynomial block `A_N`, with `(a, j)` entry `A^{(a)}_{N + j}`. -/
noncomputable def leftPolyBlock (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) : Matrix (Fin p) (Fin p) (Polynomial ℝ) :=
  fun a j ↦ leftRecPoly p T ν a (N + j.1)

/-- Right Casorati polynomial block `B_N`, with `(i, b)` entry `B^{(b)}_{N + i}`. -/
noncomputable def rightPolyBlock (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) : Matrix (Fin q) (Fin q) (Polynomial ℝ) :=
  fun i b ↦ rightRecPoly q T ξ b (N + i.1)

theorem leftPolyBlock_def (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    leftPolyBlock p T ν N = fun a j ↦ leftRecPoly p T ν a (N + j.1) := by rfl
@[simp] theorem leftPolyBlock_apply (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (a j : Fin p) :
    leftPolyBlock p T ν N a j = leftRecPoly p T ν a (N + j.1) := by rfl
theorem rightPolyBlock_def (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ) (N : ℕ) :
    rightPolyBlock q T ξ N = fun i b ↦ rightRecPoly q T ξ b (N + i.1) := by rfl
@[simp] theorem rightPolyBlock_apply (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (i b : Fin q) :
    rightPolyBlock q T ξ N i b = rightRecPoly q T ξ b (N + i.1) := by rfl
theorem leftPolyBlock_transpose_eq_rightPolyBlock (p : ℕ) (T : ℕ → ℕ → ℝ)
    (ν : Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    (leftPolyBlock p T ν N)ᵀ = rightPolyBlock p (fun i j ↦ T j i) ν N := by rfl

private lemma finRotate_val_apply {m : ℕ} (hm : 0 < m) (x : Fin m) :
    (finRotate m x).1 = (x.1 + 1) % m := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [finRotate_apply]; simp only [Fin.val_add, Fin.val_one']
    rcases m' with _ | m'
    · omega
    · simp [Nat.mod_eq_of_lt (by omega : 1 < m' + 2)]

private lemma finRotate_pow_apply {m : ℕ} (hm : 0 < m) (r : ℕ) (x : Fin m) :
    ((finRotate m ^ r) x).1 = (x.1 + r) % m := by
  induction r generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ r ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, finRotate_val_apply hm, Nat.mod_add_mod,
      Nat.add_assoc, Nat.add_comm 1 r]

private lemma sign_pow_finRotate_mul (N q : ℕ) (hq : 0 < q) :
    (Equiv.Perm.sign ((finRotate (N + q)) ^ q) : ℤ) = (-1 : ℤ) ^ (N * q) := by
  rw [map_pow, sign_finRotate]; push_cast
  rw [← pow_mul, show (N + q - 1) * q = N * q + (q - 1) * q by
    rw [show N + q - 1 = N + (q - 1) by omega, add_mul], pow_add]
  have heven : Even ((q - 1) * q) := by
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k - 1) * k, by ring⟩
    · rw [Nat.add_sub_cancel]; exact ⟨k * (2 * k + 1), by ring⟩
  rw [heven.neg_one_pow, mul_one]

/-- Casorati determinant identity for the right recursion polynomial block:
`P_N(x) = β_N det B_N(x)`. -/
theorem charPolyN_eq_betaConst_mul_det_rightPolyBlock {p q : ℕ} (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) :
    charPolyN T N = Polynomial.C (betaConst T q N) * (rightPolyBlock q T ξ N).det := by
  cases N with
  | zero =>
    have hblock : rightPolyBlock q T ξ 0 = Polynomial.C.mapMatrix ξ :=
      Matrix.ext fun i b ↦ by
        simp [rightPolyBlock_apply, rightRecPoly_of_lt b i.2, RingHom.mapMatrix_apply]
    rw [charPolyN_zero, betaConst_zero, map_one, one_mul, hblock,
      ← RingHom.map_det Polynomial.C, hξ.det_eq_one, map_one]
  | succ N' =>
    let eL : Fin (N' + 1) ⊕ Fin q ≃ Fin (N' + 1 + q) := finSumFinEquiv
    let eR : Fin q ⊕ Fin (N' + 1) ≃ Fin (N' + 1 + q) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm q (N' + 1)))
    let M : Matrix (Fin (N' + 1 + q)) (Fin (N' + 1 + q)) (Polynomial ℝ) :=
      Matrix.of fun u v ↦
        if u.1 < N' + 1 then (if u = v then Polynomial.X else 0) - Polynomial.C (T u.1 v.1)
        else if u = v then 1 else 0
    let W : Matrix (Fin (N' + 1 + q)) (Fin (N' + 1 + q)) (Polynomial ℝ) :=
      Matrix.of fun u v ↦
        if hv : v.1 < q then rightRecPoly q T ξ ⟨v.1, hv⟩ u.1 else if u = v then 1 else 0
    have hM_det : M.det = charPolyN T (N' + 1) := by
      rw [← Matrix.det_reindex_self eL.symm M]
      have hfb : M.submatrix eL eL = Matrix.fromBlocks (truncMat N' T).charmatrix
          (Matrix.of fun (i : Fin (N' + 1)) (j : Fin q) ↦ -Polynomial.C (T i.1 (N' + 1 + j.1)))
          0 1 := by
        refine Matrix.ext fun r c ↦ ?_
        rcases r with i | i <;> rcases c with j | j
        · simp [M, eL, Nat.lt_succ_iff.mp i.2, Matrix.charmatrix, Matrix.diagonal_apply,
            RingHom.mapMatrix_apply, Fin.ext_iff]
        · have hne : Fin.castAdd q i ≠ Fin.natAdd (N' + 1) j := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [M, eL, hne]; omega
        · have hne : Fin.natAdd (N' + 1) i ≠ Fin.castAdd q j := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [M, eL, hne]; omega
        · simp [M, eL, Matrix.one_apply, Fin.ext_iff]; omega
      rw [show Matrix.reindex eL.symm eL.symm M = M.submatrix eL eL from rfl, hfb,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, charPolyN_succ, Matrix.charpoly]
    have hW_det : W.det = 1 := by
      rw [← Matrix.det_reindex_self eR.symm W]
      have hfb : W.submatrix eR eR = Matrix.fromBlocks (Polynomial.C.mapMatrix ξ) 0
          (Matrix.of fun (i : Fin (N' + 1)) (b : Fin q) ↦ rightRecPoly q T ξ b (q + i.1)) 1 := by
        refine Matrix.ext fun r c ↦ ?_
        rcases r with i | i <;> rcases c with j | j
        · simp [W, eR, j.2, rightRecPoly_of_lt j i.2, RingHom.mapMatrix_apply]
        · have hne : Fin.cast (Nat.add_comm q (N' + 1)) (Fin.castAdd (N' + 1) i) ≠
              j.addNat q := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          simp [W, eR, hne]
        · simp [W, eR, j.2, Nat.add_comm]
        · simp [W, eR, Matrix.one_apply, Fin.ext_iff]
      rw [show Matrix.reindex eR.symm eR.symm W = W.submatrix eR eR from rfl, hfb,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
        ← RingHom.map_det Polynomial.C, hξ.det_eq_one, map_one]
    let σ : Equiv.Perm (Fin (N' + 1 + q)) := (finRotate (N' + 1 + q)) ^ q
    have hσ_left : ∀ i : Fin (N' + 1), (σ (Fin.castAdd q i)).1 = q + i.1 := fun i ↦ by
      rw [finRotate_pow_apply (by omega), Fin.val_castAdd, Nat.mod_eq_of_lt (by omega)]; omega
    have hσ_right : ∀ b : Fin q, (σ (Fin.natAdd (N' + 1) b)).1 = b.1 := fun b ↦ by
      rw [finRotate_pow_apply (by omega), Fin.val_natAdd,
        show N' + 1 + b.1 + q = b.1 + (N' + 1 + q) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    let Ltop : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (Polynomial ℝ) :=
      Matrix.of fun i j ↦ M (Fin.castAdd q i) (σ (Fin.castAdd q j))
    let Bbot : Matrix (Fin q) (Fin (N' + 1)) (Polynomial ℝ) :=
      Matrix.of fun r j ↦ (M * W) (Fin.natAdd (N' + 1) r) (σ (Fin.castAdd q j))
    have hMW_block : ((M * W).submatrix id σ).submatrix eL eL =
        Matrix.fromBlocks Ltop 0 Bbot (rightPolyBlock q T ξ (N' + 1)) := by
      refine Matrix.ext fun r c ↦ ?_
      rcases r with i | r <;> rcases c with j | b
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, Ltop,
          Matrix.of_apply, Matrix.mul_apply, eL, finSumFinEquiv_apply_left]
        have hnot : ¬ ((σ (Fin.castAdd q j)).1 < q) := by rw [hσ_left j]; omega
        rw [Finset.sum_eq_single (σ (Fin.castAdd q j))]
        · simp [W, hnot]
        · intro k _ hk; simp [W, hnot, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          Matrix.mul_apply, eL, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        have hlt : (σ (Fin.natAdd (N' + 1) b)).1 < q := by rw [hσ_right b]; exact b.2
        have hbfin : (⟨(σ (Fin.natAdd (N' + 1) b)).1, hlt⟩ : Fin q) = b := Fin.ext (hσ_right b)
        have hMrow : ∀ k : Fin (N' + 1 + q),
            M (Fin.castAdd q i) k * W k (σ (Fin.natAdd (N' + 1) b)) =
              ((if Fin.castAdd q i = k then Polynomial.X else 0) - Polynomial.C (T i.1 k.1)) *
                rightRecPoly q T ξ b k.1 := fun k ↦ by
          simp only [M, W, Matrix.of_apply, Fin.val_castAdd, i.2, ↓reduceIte, hlt, ↓reduceDIte,
            hbfin]
        simp only [hMrow, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.val_castAdd]
        have hsum_eq :
            ∑ k : Fin (N' + 1 + q), Polynomial.C (T i.1 k.1) * rightRecPoly q T ξ b k.1 =
            ∑ k ∈ Finset.range (i.1 + q + 1), Polynomial.C (T i.1 k) * rightRecPoly q T ξ b k := by
          rw [Fin.sum_univ_eq_sum_range
            (fun k ↦ Polynomial.C (T i.1 k) * rightRecPoly q T ξ b k) (N' + 1 + q)]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
          rw [Finset.mem_range] at hk hnot
          rw [hB.eq_zero_of_add_lt_right (by omega : i.1 + q < k), map_zero, zero_mul]
        rw [hsum_eq, rightRecPoly_rec b (hSup i.1), sub_self]
      · rfl
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
          rightPolyBlock_apply, eL, finSumFinEquiv_apply_right]
        have hlt : (σ (Fin.natAdd (N' + 1) b)).1 < q := by rw [hσ_right b]; exact b.2
        have hbfin : (⟨(σ (Fin.natAdd (N' + 1) b)).1, hlt⟩ : Fin q) = b := Fin.ext (hσ_right b)
        rw [Finset.sum_eq_single (Fin.natAdd (N' + 1) r)]
        · simp [M, W, hlt, hbfin]; omega
        · intro k _ hk; simp [M, Ne.symm hk]; omega
        · intro h; exact absurd (Finset.mem_univ _) h
    have hLtop_det : Ltop.det =
        Polynomial.C ((-1 : ℝ) ^ (N' + 1) * ∏ k ∈ Finset.range (N' + 1), T k (k + q)) := by
      have hlt : ∀ i j : Fin (N' + 1), i < j → Ltop i j = 0 := fun i j hij ↦ by
        have hne : Fin.castAdd q i ≠ σ (Fin.castAdd q j) := fun h ↦ by
          have := congrArg Fin.val h; rw [hσ_left j] at this; simp at this; omega
        simp only [Ltop, M, Matrix.of_apply, Fin.val_castAdd, i.2, ↓reduceIte, hne, zero_sub,
          hσ_left j, hB.eq_zero_of_add_lt_right (by omega : i.1 + q < q + j.1), map_zero, neg_zero]
      rw [det_of_lowerTriangular_fin hlt]
      have hdiag : ∀ i : Fin (N' + 1), Ltop i i = -Polynomial.C (T i.1 (i.1 + q)) := fun i ↦ by
        have hne : Fin.castAdd q i ≠ σ (Fin.castAdd q i) := fun h ↦ by
          have := congrArg Fin.val h; rw [hσ_left i] at this; simp at this; omega
        simp only [Ltop, M, Matrix.of_apply, Fin.val_castAdd, i.2, ↓reduceIte, hne, zero_sub,
          hσ_left i, Nat.add_comm q i.1]
      simp_rw [hdiag, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← map_prod,
        Fin.prod_univ_eq_prod_range (fun k ↦ T k (k + q)) (N' + 1), map_mul, map_pow, map_neg,
        map_one]
    have hdet_lhs : ((M * W).submatrix id σ).det =
        Ltop.det * (rightPolyBlock q T ξ (N' + 1)).det := by
      rw [← Matrix.det_reindex_self eL.symm ((M * W).submatrix id σ),
        show Matrix.reindex eL.symm eL.symm ((M * W).submatrix id σ) =
          ((M * W).submatrix id σ).submatrix eL eL from rfl,
        hMW_block, Matrix.det_fromBlocks_zero₁₂]
    have hsign_poly :
        (Equiv.Perm.sign σ : Polynomial ℝ) = (-1 : Polynomial ℝ) ^ ((N' + 1) * q) := by
      have h1 : (Equiv.Perm.sign σ : Polynomial ℝ) = ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) := rfl
      rw [h1, sign_pow_finRotate_mul (N' + 1) q hq]; push_cast; rfl
    have hstep : Ltop.det * (rightPolyBlock q T ξ (N' + 1)).det =
        (Equiv.Perm.sign σ : Polynomial ℝ) * (M.det * W.det) :=
      hdet_lhs.symm.trans (by simpa [Matrix.det_mul] using Matrix.det_permute' σ (M * W))
    rw [hM_det, hW_det, mul_one, hsign_poly, hLtop_det] at hstep
    have hsq : (-1 : Polynomial ℝ) ^ ((N' + 1) * q) * (-1 : Polynomial ℝ) ^ ((N' + 1) * q) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsol : charPolyN T (N' + 1) = (-1 : Polynomial ℝ) ^ ((N' + 1) * q) *
        (Polynomial.C ((-1 : ℝ) ^ (N' + 1) * ∏ k ∈ Finset.range (N' + 1), T k (k + q)) *
          (rightPolyBlock q T ξ (N' + 1)).det) := by
      rw [hstep, ← mul_assoc, hsq, one_mul]
    rw [hsol, betaConst_def, ← mul_assoc]
    congr 1
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add]
    congr 1
    have hpar : (N' + 1) * q + (N' + 1) = (q - 1) * (N' + 1) + 2 * (N' + 1) := by
      have : (q - 1) * (N' + 1) + (N' + 1) = q * (N' + 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
      linarith
    rw [hpar, pow_add, pow_mul]; norm_num

/-- Casorati determinant identity for the left recursion polynomial block:
`P_N(x) = α_N det A_N(x)`. -/
theorem charPolyN_eq_alphaConst_mul_det_leftPolyBlock {p q : ℕ} (hp : 0 < p)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) :
    charPolyN T N = Polynomial.C (alphaConst T p N) * (leftPolyBlock p T ν N).det := by
  have h := charPolyN_eq_betaConst_mul_det_rightPolyBlock hp hB.transpose hSub hν N
  rw [charPolyN_transpose, ← alphaConst_eq_betaConst_transpose,
    ← leftPolyBlock_transpose_eq_rightPolyBlock, Matrix.det_transpose] at h
  exact h

/-! ### 4. Determinantal polynomials, adjugate identities, and Christoffel–Darboux formulas -/

/-- Left determinantal polynomial `Q_{n, N}(x)` obtained by replacing row `0` of `A_Nᵀ` with
`[A^{(1)}_n, ..., A^{(p)}_n]`. -/
noncomputable def detPolyQ (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (n N : ℕ) : Polynomial ℝ :=
  (Matrix.of fun (r c : Fin p) ↦ leftRecPoly p T ν c (if r.1 = 0 then n else N + r.1)).det

/-- Right determinantal polynomial `R_{n, N}(x)` obtained by replacing row `0` of `B_N` with
`[B^{(1)}_n, ..., B^{(q)}_n]`. -/
noncomputable def detPolyR (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (n N : ℕ) : Polynomial ℝ :=
  (Matrix.of fun (r c : Fin q) ↦ rightRecPoly q T ξ c (if r.1 = 0 then n else N + r.1)).det

theorem detPolyQ_eq_detPolyR_transpose (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (n N : ℕ) : detPolyQ p T ν n N = detPolyR p (fun i j ↦ T j i) ν n N := by rfl

theorem detPolyR_eq_zero_of_lt {q : ℕ} {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    {n N : ℕ} (h1 : N < n) (h2 : n < N + q) : detPolyR q T ξ n N = 0 := by
  have hq : 0 < q := by omega
  let r₀ : Fin q := ⟨0, hq⟩
  let r₁ : Fin q := ⟨n - N, by omega⟩
  have hne : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; simp [r₀, r₁] at this; omega
  refine Matrix.det_zero_of_row_eq hne (funext fun c ↦ ?_)
  have hr₁ : r₁.1 ≠ 0 := by simp [r₁]; omega
  simp [r₀, hr₁, r₁, Nat.add_sub_of_le (le_of_lt h1)]

theorem detPolyQ_eq_zero_of_lt {p : ℕ} {T : ℕ → ℕ → ℝ} {ν : Matrix (Fin p) (Fin p) ℝ}
    {n N : ℕ} (h1 : N < n) (h2 : n < N + p) : detPolyQ p T ν n N = 0 :=
  detPolyR_eq_zero_of_lt h1 h2

theorem detPolyR_self_eq_det_rightPolyBlock {q : ℕ} {T : ℕ → ℕ → ℝ}
    {ξ : Matrix (Fin q) (Fin q) ℝ} (N : ℕ) :
    detPolyR q T ξ N N = (rightPolyBlock q T ξ N).det := by
  rw [detPolyR]; congr 1
  refine Matrix.ext fun r c ↦ ?_
  simp only [Matrix.of_apply, rightPolyBlock_apply]
  split_ifs with hr
  · rw [hr, add_zero]
  · rfl

theorem detPolyQ_self_eq_det_leftPolyBlock {p : ℕ} {T : ℕ → ℕ → ℝ}
    {ν : Matrix (Fin p) (Fin p) ℝ} (N : ℕ) :
    detPolyQ p T ν N N = (leftPolyBlock p T ν N).det := by
  rw [detPolyQ_eq_detPolyR_transpose, detPolyR_self_eq_det_rightPolyBlock,
    ← leftPolyBlock_transpose_eq_rightPolyBlock, Matrix.det_transpose]

theorem betaConst_mul_detPolyR_self {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) :
    Polynomial.C (betaConst T q N) * detPolyR q T ξ N N = charPolyN T N := by
  rw [detPolyR_self_eq_det_rightPolyBlock]
  exact (charPolyN_eq_betaConst_mul_det_rightPolyBlock hq hB hSup hξ N).symm

theorem alphaConst_mul_detPolyQ_self {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) :
    Polynomial.C (alphaConst T p N) * detPolyQ p T ν N N = charPolyN T N := by
  rw [detPolyQ_self_eq_det_leftPolyBlock]
  exact (charPolyN_eq_alphaConst_mul_det_leftPolyBlock hp hB hSub hν N).symm

theorem betaConst_mul_extreme_detPolyR {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) :
    Polynomial.C (betaConst T q N * T N (N + q)) * detPolyR q T ξ (N + q) N =
      charPolyN T (N + 1) := by
  let A : Matrix (Fin q) (Fin q) (Polynomial ℝ) :=
    Matrix.of fun r c ↦ rightRecPoly q T ξ c (if r.1 = 0 then N + q else N + r.1)
  have hrot : rightPolyBlock q T ξ (N + 1) = A.submatrix (finRotate q) id := by
    refine Matrix.ext fun i c ↦ ?_
    simp only [rightPolyBlock_apply, Matrix.submatrix_apply, id_eq, A, Matrix.of_apply]
    have hval : ((finRotate q) i).1 = (i.1 + 1) % q := finRotate_val_apply hq i
    by_cases hi : i.1 + 1 < q
    · have h1 : ((finRotate q) i).1 = i.1 + 1 := by rw [hval, Nat.mod_eq_of_lt hi]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), h1, show N + 1 + i.1 = N + (i.1 + 1) by omega]
    · have h0 : ((finRotate q) i).1 = 0 := by rw [hval, show i.1 + 1 = q by omega, Nat.mod_self]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), show N + 1 + i.1 = N + q by omega]
  have hdet : (rightPolyBlock q T ξ (N + 1)).det =
      (-1 : Polynomial ℝ) ^ (q - 1) * detPolyR q T ξ (N + q) N := by
    rw [hrot, Matrix.det_permute, sign_finRotate]; push_cast; rfl
  rw [charPolyN_eq_betaConst_mul_det_rightPolyBlock hq hB hSup hξ (N + 1), hdet, betaConst_succ]
  have hsq : (-1 : Polynomial ℝ) ^ (q - 1) * (-1 : Polynomial ℝ) ^ (q - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc Polynomial.C (betaConst T q N * T N (N + q)) * detPolyR q T ξ (N + q) N
      = ((-1 : Polynomial ℝ) ^ (q - 1) * (-1 : Polynomial ℝ) ^ (q - 1)) *
          (Polynomial.C (betaConst T q N * T N (N + q)) * detPolyR q T ξ (N + q) N) := by
        rw [hsq, one_mul]
    _ = Polynomial.C ((-1 : ℝ) ^ (q - 1) * betaConst T q N * T N (N + q)) *
          ((-1 : Polynomial ℝ) ^ (q - 1) * detPolyR q T ξ (N + q) N) := by
        simp only [map_mul, map_pow, map_neg, map_one]; ring

theorem alphaConst_mul_extreme_detPolyQ {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) :
    Polynomial.C (alphaConst T p N * T (N + p) N) * detPolyQ p T ν (N + p) N =
      charPolyN T (N + 1) := by
  have h := betaConst_mul_extreme_detPolyR hp hB.transpose hSub hν N
  rw [charPolyN_transpose] at h; exact h

private lemma det_updateRow_finset_sum {ι R : Type*} [CommRing R] {q : ℕ}
    (M : Matrix (Fin q) (Fin q) R) (r₀ : Fin q) (s : Finset ι) (f : ι → Fin q → R) :
    (M.updateRow r₀ (∑ k ∈ s, f k)).det = ∑ k ∈ s, (M.updateRow r₀ (f k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.det_updateRow_smul M r₀ (0 : R) (0 : Fin q → R)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

theorem detPolyR_rec {q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ} {ξ : Matrix (Fin q) (Fin q) ℝ}
    {m : ℕ} (hSup : T m (m + q) ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range (m + q + 1), Polynomial.C (T m k) * detPolyR q T ξ k N =
      Polynomial.X * detPolyR q T ξ m N := by
  let r₀ : Fin q := ⟨0, hq⟩
  let base : Matrix (Fin q) (Fin q) (Polynomial ℝ) :=
    Matrix.of fun r c ↦ rightRecPoly q T ξ c (N + r.1)
  have hupd : ∀ k : ℕ, detPolyR q T ξ k N =
      (base.updateRow r₀ (fun c ↦ rightRecPoly q T ξ c k)).det := fun k ↦ by
    rw [detPolyR]; congr 1
    refine Matrix.ext fun r c ↦ ?_
    by_cases hr : r = r₀
    · subst hr; simp [r₀]
    · have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [Matrix.updateRow_ne hr, hr0, base]
  simp_rw [hupd, ← Matrix.det_updateRow_smul, ← det_updateRow_finset_sum]
  congr 1
  refine Matrix.ext fun r c ↦ ?_
  by_cases hr : r = r₀
  · subst hr; simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact rightRecPoly_rec c hSup
  · simp [Matrix.updateRow_ne hr]

/-- Vector recursion for `R_{n,N}` under `charmatrix (truncMat N T)`:
`(X I - T^{[N]}) (β_N R^{\langle N \rangle}) = P_{N+1}(X) e_N`. -/
theorem charmatrix_mulVec_detPolyR {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) :
    (truncMat N T).charmatrix *ᵥ
      (fun k : Fin (N + 1) ↦ Polynomial.C (betaConst T q N) * detPolyR q T ξ k.1 N) =
      charPolyN T (N + 1) • Pi.single (Fin.last N) 1 := by
  refine funext fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, truncMat_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrec := detPolyR_rec (ξ := ξ) hq (hSup i.1) N
  have hsplit : ∑ k ∈ Finset.range (i.1 + q + 1), Polynomial.C (T i.1 k) * detPolyR q T ξ k N =
      (∑ k : Fin (N + 1), Polynomial.C (T i.1 k.1) * detPolyR q T ξ k.1 N) +
        (if i = Fin.last N then
          Polynomial.C (T N (N + q)) * detPolyR q T ξ (N + q) N
        else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (T i.1 k) * detPolyR q T ξ k N) (N + 1)]
    by_cases hi : i = Fin.last N
    · subst hi; simp only [↓reduceIte, Fin.val_last]
      rw [Finset.sum_range_succ]
      congr 1; symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      rw [detPolyR_eq_zero_of_lt (by omega) (by omega), mul_zero]
    · simp only [hi, ↓reduceIte, add_zero]
      have hilt : i.1 < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hi (Fin.ext h))
      by_cases hle : i.1 + q + 1 ≤ N + 1
      · refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        rw [hB.eq_zero_of_add_lt_right (by omega : i.1 + q < k), map_zero, zero_mul]
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        rw [detPolyR_eq_zero_of_lt (by omega) (by omega), mul_zero]
  have hmul : ∑ k : Fin (N + 1),
      Polynomial.C (T i.1 k.1) * (Polynomial.C (betaConst T q N) * detPolyR q T ξ k.1 N) =
      Polynomial.C (betaConst T q N) *
        ∑ k : Fin (N + 1), Polynomial.C (T i.1 k.1) * detPolyR q T ξ k.1 N := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul]
  have hrec' := congrArg (Polynomial.C (betaConst T q N) * ·) hrec
  rw [hsplit, mul_add] at hrec'
  by_cases hi : i = Fin.last N
  · subst hi; simp only [↓reduceIte, mul_one] at hrec' ⊢
    rw [← mul_assoc, ← map_mul, betaConst_mul_extreme_detPolyR hq hB hSup hξ N] at hrec'
    linear_combination -hrec'
  · simp only [hi, ↓reduceIte, mul_zero, add_zero] at hrec' ⊢
    linear_combination -hrec'

/-- Dual vector recursion for `Q_{n,N}` under `charmatrix (truncMat N T)`:
`(α_N Q^{\langle N \rangle}) (X I - T^{[N]}) = P_{N+1}(X) e_N`. -/
theorem vecMul_charmatrix_detPolyQ {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) :
    (fun k : Fin (N + 1) ↦ Polynomial.C (alphaConst T p N) * detPolyQ p T ν k.1 N) ᵥ*
      (truncMat N T).charmatrix =
      charPolyN T (N + 1) • Pi.single (Fin.last N) 1 := by
  have h := charmatrix_mulVec_detPolyR hp hB.transpose hSub hν N
  have htr : (truncMat N (fun i j ↦ T j i)).charmatrix = (truncMat N T).charmatrixᵀ :=
    Matrix.ext fun i j ↦ by
      simp [Matrix.charmatrix, Matrix.diagonal_apply, RingHom.mapMatrix_apply, eq_comm]
  rw [htr, Matrix.mulVec_transpose, charPolyN_transpose] at h
  exact h

/-- Adjugate column identity: the last column of `adj(X I - T^{[N]})` is
`β_N R^{\langle N \rangle}`. -/
theorem adjugate_mulVec_detPolyR {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) :
    (truncMat N T).charmatrix.adjugate *ᵥ Pi.single (Fin.last N) 1 =
      fun k : Fin (N + 1) ↦ Polynomial.C (betaConst T q N) * detPolyR q T ξ k.1 N := by
  set A := (truncMat N T).charmatrix
  set r : Fin (N + 1) → Polynomial ℝ :=
    fun k ↦ Polynomial.C (betaConst T q N) * detPolyR q T ξ k.1 N
  have h1 : A.adjugate *ᵥ (A *ᵥ r) = A.det • (A.adjugate *ᵥ Pi.single (Fin.last N) 1) := by
    rw [charmatrix_mulVec_detPolyR hq hB hSup hξ N, Matrix.mulVec_smul]; rfl
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hdet_ne : A.det ≠ 0 := (Matrix.charpoly_monic (truncMat N T)).ne_zero
  refine funext fun k ↦ ?_
  have hk := congrFun h1 k; simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact (mul_left_cancel₀ hdet_ne hk).symm

/-- Adjugate row identity: the last row of `adj(X I - T^{[N]})` is `α_N Q^{\langle N \rangle}`. -/
theorem vecMul_adjugate_detPolyQ {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) :
    Pi.single (Fin.last N) 1 ᵥ* (truncMat N T).charmatrix.adjugate =
      fun k : Fin (N + 1) ↦ Polynomial.C (alphaConst T p N) * detPolyQ p T ν k.1 N := by
  have h := adjugate_mulVec_detPolyR hp hB.transpose hSub hν N
  have htr : (truncMat N (fun i j ↦ T j i)).charmatrix = (truncMat N T).charmatrixᵀ :=
    Matrix.ext fun i j ↦ by
      simp [Matrix.charmatrix, Matrix.diagonal_apply, RingHom.mapMatrix_apply, eq_comm]
  rw [htr, ← Matrix.adjugate_transpose, Matrix.mulVec_transpose] at h
  exact h

private lemma eval_charmatrix_mulVec_detPolyR {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) (x : ℝ) :
    (x • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - truncMat N T) *ᵥ
      (fun k : Fin (N + 1) ↦ betaConst T q N * (detPolyR q T ξ k.1 N).eval x) =
      (charPolyN T (N + 1)).eval x • Pi.single (Fin.last N) 1 := by
  have h := charmatrix_mulVec_detPolyR hq hB hSup hξ N
  ext i
  have hi := congrArg (Polynomial.eval x) (congrFun h i)
  simp only [Matrix.mulVec, dotProduct, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, truncMat_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.smul_apply, Matrix.one_apply,
    eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    apply_ite (Polynomial.eval x), Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.eval_one] at hi ⊢
  simpa [mul_ite] using hi

private lemma eval_vecMul_charmatrix_detPolyQ {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) (x : ℝ) :
    (fun k : Fin (N + 1) ↦ alphaConst T p N * (detPolyQ p T ν k.1 N).eval x) ᵥ*
      (x • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - truncMat N T) =
      (charPolyN T (N + 1)).eval x • Pi.single (Fin.last N) 1 := by
  have h := eval_charmatrix_mulVec_detPolyR hp hB.transpose hSub hν N x
  have htr : x • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - truncMat N (fun i j ↦ T j i) =
      (x • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - truncMat N T)ᵀ := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  rw [htr, Matrix.mulVec_transpose, charPolyN_transpose] at h; exact h

/-- Generalized Christoffel–Darboux identity for `Q_{n,N}` and `R_{n,N}`:
`(x - y) α_N β_N ∑_{n=0}^N Q_{n,N}(x) R_{n,N}(y) = P_{N+1}(x) P_N(y) - P_N(x) P_{N+1}(y)`. -/
theorem generalized_christoffel_darboux {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) (x y : ℝ) :
    (x - y) * (alphaConst T p N * betaConst T q N *
      ∑ n : Fin (N + 1), (detPolyQ p T ν n.1 N).eval x * (detPolyR q T ξ n.1 N).eval y) =
      (charPolyN T (N + 1)).eval x * (charPolyN T N).eval y -
        (charPolyN T N).eval x * (charPolyN T (N + 1)).eval y := by
  set qv : Fin (N + 1) → ℝ := fun n ↦ alphaConst T p N * (detPolyQ p T ν n.1 N).eval x
  set rv : Fin (N + 1) → ℝ := fun n ↦ betaConst T q N * (detPolyR q T ξ n.1 N).eval y
  set Ax : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := x • 1 - truncMat N T
  set Ay : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := y • 1 - truncMat N T
  have hdiff : Ax - Ay = (x - y) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    simp [Ax, Ay, sub_smul]
  have hdot : qv ⬝ᵥ rv = alphaConst T p N * betaConst T q N *
      ∑ n : Fin (N + 1), (detPolyQ p T ν n.1 N).eval x * (detPolyR q T ξ n.1 N).eval y := by
    simp only [dotProduct, qv, rv, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hqlast : qv (Fin.last N) = (charPolyN T N).eval x := by
    simpa [qv] using congrArg (Polynomial.eval x) (alphaConst_mul_detPolyQ_self hp hB hSub hν N)
  have hrlast : rv (Fin.last N) = (charPolyN T N).eval y := by
    simpa [rv] using congrArg (Polynomial.eval y) (betaConst_mul_detPolyR_self hq hB hSup hξ N)
  calc (x - y) * (alphaConst T p N * betaConst T q N *
          ∑ n : Fin (N + 1), (detPolyQ p T ν n.1 N).eval x * (detPolyR q T ξ n.1 N).eval y)
      = qv ⬝ᵥ ((Ax - Ay) *ᵥ rv) := by
        rw [hdiff, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot]
    _ = (qv ᵥ* Ax) ⬝ᵥ rv - qv ⬝ᵥ (Ay *ᵥ rv) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec]
    _ = (charPolyN T (N + 1)).eval x * (charPolyN T N).eval y -
          (charPolyN T N).eval x * (charPolyN T (N + 1)).eval y := by
        rw [eval_vecMul_charmatrix_detPolyQ hp hB hSub hν N x,
          eval_charmatrix_mulVec_detPolyR hq hB hSup hξ N y,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        simp [dotProduct, Pi.single_apply, hqlast, hrlast, mul_comm]

/-- Confluent Christoffel–Darboux identity in `Polynomial ℝ`:
`α_N β_N ∑_{n=0}^N Q_{n,N} R_{n,N} = P'_{N+1} P_N - P'_N P_{N+1}`. -/
theorem confluent_christoffel_darboux {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) :
    Polynomial.C (alphaConst T p N * betaConst T q N) *
      ∑ n : Fin (N + 1), detPolyQ p T ν n.1 N * detPolyR q T ξ n.1 N =
      (charPolyN T (N + 1)).derivative * charPolyN T N -
        (charPolyN T N).derivative * charPolyN T (N + 1) := by
  set qp : Fin (N + 1) → Polynomial ℝ :=
    fun n ↦ Polynomial.C (alphaConst T p N) * detPolyQ p T ν n.1 N
  set rp : Fin (N + 1) → Polynomial ℝ :=
    fun n ↦ Polynomial.C (betaConst T q N) * detPolyR q T ξ n.1 N
  set rp' : Fin (N + 1) → Polynomial ℝ := fun n ↦ (rp n).derivative
  set A : Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial ℝ) := (truncMat N T).charmatrix
  have hAr : A *ᵥ rp = _ := charmatrix_mulVec_detPolyR hq hB hSup hξ N
  have hqA : qp ᵥ* A = _ := vecMul_charmatrix_detPolyQ hp hB hSub hν N
  have hderiv : rp + A *ᵥ rp' = (charPolyN T (N + 1)).derivative • Pi.single (Fin.last N) 1 := by
    refine funext fun i ↦ ?_
    have hi := congrArg Polynomial.derivative (congrFun hAr i)
    simp only [Matrix.mulVec, dotProduct, A, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      truncMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.add_apply] at hi ⊢
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      map_sum] at hi
    simp only [Polynomial.derivative_C_mul] at hi
    by_cases hif : i = Fin.last N
    · subst hif; simp only [↓reduceIte, mul_one] at hi ⊢; linear_combination hi
    · simp only [hif, ↓reduceIte, mul_zero, Polynomial.derivative_zero] at hi ⊢
      linear_combination hi
  have hdot : qp ⬝ᵥ rp = Polynomial.C (alphaConst T p N * betaConst T q N) *
      ∑ n : Fin (N + 1), detPolyQ p T ν n.1 N * detPolyR q T ξ n.1 N := by
    simp only [dotProduct, qp, rp, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hqlast : qp (Fin.last N) = charPolyN T N := by
    simpa [qp] using alphaConst_mul_detPolyQ_self hp hB hSub hν N
  have hrplast : rp' (Fin.last N) = (charPolyN T N).derivative := by
    simp only [rp', rp]
    rw [show (Fin.last N).1 = N from rfl, betaConst_mul_detPolyR_self hq hB hSup hξ N]
  have hstep : qp ⬝ᵥ rp + (qp ᵥ* A) ⬝ᵥ rp' =
      qp (Fin.last N) * (charPolyN T (N + 1)).derivative := by
    rw [← Matrix.dotProduct_mulVec, ← dotProduct_add, hderiv, dotProduct_smul, smul_eq_mul,
      mul_comm]; simp [dotProduct, Pi.single_apply]
  have hsecond : (qp ᵥ* A) ⬝ᵥ rp' = (charPolyN T N).derivative * charPolyN T (N + 1) := by
    rw [hqA, smul_dotProduct, smul_eq_mul, mul_comm]; simp [dotProduct, Pi.single_apply, hrplast]
  rw [hdot, hqlast, hsecond] at hstep; linear_combination hstep

theorem eval_confluent_christoffel_darboux_of_root {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0) :
    alphaConst T p N * betaConst T q N *
      ∑ n : Fin (N + 1), (detPolyQ p T ν n.1 N).eval lam * (detPolyR q T ξ n.1 N).eval lam =
      (charPolyN T N).eval lam * (charPolyN T (N + 1)).derivative.eval lam := by
  have h := congrArg (Polynomial.eval lam)
    (confluent_christoffel_darboux hp hq hB hSub hSup hν hξ N)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, eval_finset_sum_eq,
    hroot, mul_zero, sub_zero] at h
  linarith

/-! ### 5. Biorthogonal eigenvectors, diagonalization, Christoffel numbers, and total mass -/

/-- Right eigenvector `u^{\langle N \rangle}(\lambda) = \beta_N R^{\langle N \rangle}(\lambda)`
of `T^{[N]}`. -/
noncomputable def detRightEigvec (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦ betaConst T q N * (detPolyR q T ξ n.1 N).eval lam

/-- Left eigenvector `w^{\langle N \rangle}(\lambda)` of `T^{[N]}` normalized to be biorthogonal
to `detRightEigvec`. -/
noncomputable def detLeftEigvec (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦ (alphaConst T p N /
    ((charPolyN T N).eval lam * (charPolyN T (N + 1)).derivative.eval lam)) *
    (detPolyQ p T ν n.1 N).eval lam

theorem detRightEigvec_def (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : ℝ) :
    detRightEigvec q T ξ N lam = fun n ↦ betaConst T q N * (detPolyR q T ξ n.1 N).eval lam := by rfl
@[simp] theorem detRightEigvec_apply (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : ℝ) (n : Fin (N + 1)) :
    detRightEigvec q T ξ N lam n = betaConst T q N * (detPolyR q T ξ n.1 N).eval lam := by rfl
theorem detLeftEigvec_def (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : ℝ) :
    detLeftEigvec p T ν N lam = fun n ↦
      (alphaConst T p N / ((charPolyN T N).eval lam * (charPolyN T (N + 1)).derivative.eval lam)) *
        (detPolyQ p T ν n.1 N).eval lam := by rfl
@[simp] theorem detLeftEigvec_apply (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : ℝ) (n : Fin (N + 1)) :
    detLeftEigvec p T ν N lam n =
      (alphaConst T p N / ((charPolyN T N).eval lam * (charPolyN T (N + 1)).derivative.eval lam)) *
        (detPolyQ p T ν n.1 N).eval lam := by rfl

theorem truncMat_mulVec_detRightEigvec {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0) :
    truncMat N T *ᵥ detRightEigvec q T ξ N lam = lam • detRightEigvec q T ξ N lam := by
  have h := eval_charmatrix_mulVec_detPolyR hq hB hSup hξ N lam
  rw [hroot, zero_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (sub_eq_zero.mp h).symm

theorem detLeftEigvec_vecMul_truncMat {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0) :
    detLeftEigvec p T ν N lam ᵥ* truncMat N T = lam • detLeftEigvec p T ν N lam := by
  have h := eval_vecMul_charmatrix_detPolyQ hp hB hSub hν N lam
  rw [hroot, zero_smul, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] at h
  have hq := (sub_eq_zero.mp h).symm
  set s : ℝ := ((charPolyN T N).eval lam * (charPolyN T (N + 1)).derivative.eval lam)⁻¹
  have hscale : detLeftEigvec p T ν N lam =
      s • (fun k : Fin (N + 1) ↦ alphaConst T p N * (detPolyQ p T ν k.1 N).eval lam) := by
    ext n; simp only [detLeftEigvec_apply, Pi.smul_apply, smul_eq_mul, s, div_eq_mul_inv]; ring
  rw [hscale, Matrix.smul_vecMul, hq, smul_comm]

/-- Equivalence between the characteristic-polynomial form and the inner-product normalization
of the left eigenvector `w^{\langle N \rangle}_k`. -/
theorem detLeftEigvec_eq_inv_sum_mul_detPolyQ {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0) (n : Fin (N + 1)) :
    detLeftEigvec p T ν N lam n =
      (betaConst T q N *
        ∑ l : Fin (N + 1), (detPolyQ p T ν l.1 N).eval lam * (detPolyR q T ξ l.1 N).eval lam)⁻¹ *
        (detPolyQ p T ν n.1 N).eval lam := by
  have hcd := eval_confluent_christoffel_darboux_of_root hp hq hB hSub hSup hν hξ N hroot
  rw [detLeftEigvec_apply, ← hcd, mul_assoc, div_mul_eq_div_div,
    div_self (alphaConst_ne_zero hSub N), one_div]

theorem detLeftEigvec_dotProduct_detRightEigvec_of_ne {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam₁ lam₂ : ℝ}
    (hroot₁ : (charPolyN T (N + 1)).eval lam₁ = 0)
    (hroot₂ : (charPolyN T (N + 1)).eval lam₂ = 0) (hne : lam₁ ≠ lam₂) :
    detLeftEigvec p T ν N lam₁ ⬝ᵥ detRightEigvec q T ξ N lam₂ = 0 := by
  have hcd := generalized_christoffel_darboux hp hq hB hSub hSup hν hξ N lam₁ lam₂
  rw [hroot₁, hroot₂, zero_mul, mul_zero, sub_self] at hcd
  have hsum_zero := (mul_eq_zero.mp hcd).resolve_left (sub_ne_zero.mpr hne)
  calc detLeftEigvec p T ν N lam₁ ⬝ᵥ detRightEigvec q T ξ N lam₂
      = ((charPolyN T N).eval lam₁ * (charPolyN T (N + 1)).derivative.eval lam₁)⁻¹ *
          (alphaConst T p N * betaConst T q N *
            ∑ n : Fin (N + 1),
              (detPolyQ p T ν n.1 N).eval lam₁ * (detPolyR q T ξ n.1 N).eval lam₂) := by
        simp only [dotProduct, detLeftEigvec_apply, detRightEigvec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ = 0 := by rw [hsum_zero, mul_zero]

theorem detLeftEigvec_dotProduct_detRightEigvec_self {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0)
    (hPN : (charPolyN T N).eval lam ≠ 0)
    (hderiv : (charPolyN T (N + 1)).derivative.eval lam ≠ 0) :
    detLeftEigvec p T ν N lam ⬝ᵥ detRightEigvec q T ξ N lam = 1 := by
  have hcd := eval_confluent_christoffel_darboux_of_root hp hq hB hSub hSup hν hξ N hroot
  calc detLeftEigvec p T ν N lam ⬝ᵥ detRightEigvec q T ξ N lam
      = ((charPolyN T N).eval lam * (charPolyN T (N + 1)).derivative.eval lam)⁻¹ *
          (alphaConst T p N * betaConst T q N *
            ∑ n : Fin (N + 1),
              (detPolyQ p T ν n.1 N).eval lam * (detPolyR q T ξ n.1 N).eval lam) := by
        simp only [dotProduct, detLeftEigvec_apply, detRightEigvec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ = 1 := by rw [hcd, inv_mul_cancel₀ (mul_ne_zero hPN hderiv)]

/-- If `charPolyN T (N + 1)` has `N + 1` distinct real roots `lam`, then its derivative does not
vanish at any `lam k`. -/
theorem charPolyN_derivative_eval_ne_zero_of_distinct_roots {T : ℕ → ℕ → ℝ} (N : ℕ)
    {lam : Fin (N + 1) → ℝ} (hinj : Function.Injective lam)
    (hroot : ∀ k, (charPolyN T (N + 1)).eval (lam k) = 0) (k : Fin (N + 1)) :
    (charPolyN T (N + 1)).derivative.eval (lam k) ≠ 0 := by
  set P := charPolyN T (N + 1)
  set g : Polynomial ℝ := ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (lam j))
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)
  have hg_deg : g.natDegree = N + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)]; simp
  have hdvd : g ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot j)
    intro i _ j _ hij
    refine ⟨Polynomial.C (lam j - lam i)⁻¹, -Polynomial.C (lam j - lam i)⁻¹, ?_⟩
    have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hinj h.symm))
    calc Polynomial.C (lam j - lam i)⁻¹ * (Polynomial.X - Polynomial.C (lam i)) +
            -Polynomial.C (lam j - lam i)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
        = Polynomial.C (lam j - lam i)⁻¹ * Polynomial.C (lam j - lam i) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  rcases hdvd with ⟨h, hP⟩
  have hh_ne : h ≠ 0 := fun hh ↦ (charPolyN_monic T (N + 1)).ne_zero (by rwa [hh, mul_zero] at hP)
  have hh_deg : h.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hP
    rw [charPolyN_natDegree, Polynomial.natDegree_mul hg_monic.ne_zero hh_ne, hg_deg] at hdeg; omega
  have hh_lc : h.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hP
    rw [(charPolyN_monic T (N + 1)).leadingCoeff, Polynomial.leadingCoeff_mul,
      hg_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hh_one : h = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg] at hh_lc ⊢
    rw [Polynomial.leadingCoeff_C] at hh_lc; rw [hh_lc, map_one]
  rw [hh_one, mul_one] at hP
  rw [show (charPolyN T (N + 1)).derivative = g.derivative from congrArg Polynomial.derivative hP,
    Polynomial.derivative_prod_finset, eval_finset_sum_eq, Finset.sum_eq_single k]
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (hinj h.symm))
  · intro m _ hmk
    have hkmem : k ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmk, Finset.mem_univ k⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero hkmem (by simp), zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Right eigenvector matrix `U` with columns `u^{\langle N \rangle}_k`. -/
noncomputable def eigvecMatU (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun n k ↦ detRightEigvec q T ξ N (lam k) n

/-- Left eigenvector matrix `W` with rows `w^{\langle N \rangle}_k`. -/
noncomputable def eigvecMatW (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun k n ↦ detLeftEigvec p T ν N (lam k) n

theorem eigvecMatU_def (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : Fin (N + 1) → ℝ) :
    eigvecMatU q T ξ N lam = fun n k ↦ detRightEigvec q T ξ N (lam k) n := by rfl
@[simp] theorem eigvecMatU_apply (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : Fin (N + 1) → ℝ) (n k : Fin (N + 1)) :
    eigvecMatU q T ξ N lam n k = detRightEigvec q T ξ N (lam k) n := by rfl
theorem eigvecMatW_def (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : Fin (N + 1) → ℝ) :
    eigvecMatW p T ν N lam = fun k n ↦ detLeftEigvec p T ν N (lam k) n := by rfl
@[simp] theorem eigvecMatW_apply (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : Fin (N + 1) → ℝ) (k n : Fin (N + 1)) :
    eigvecMatW p T ν N lam k n = detLeftEigvec p T ν N (lam k) n := by rfl

theorem eigvecMatW_mul_eigvecMatU {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : Fin (N + 1) → ℝ}
    (hinj : Function.Injective lam)
    (hroot : ∀ k, (charPolyN T (N + 1)).eval (lam k) = 0)
    (hPN : ∀ k, (charPolyN T N).eval (lam k) ≠ 0) :
    eigvecMatW p T ν N lam * eigvecMatU q T ξ N lam = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  change detLeftEigvec p T ν N (lam k) ⬝ᵥ detRightEigvec q T ξ N (lam l) = if k = l then 1 else 0
  split_ifs with hkl
  · subst hkl
    exact detLeftEigvec_dotProduct_detRightEigvec_self hp hq hB hSub hSup hν hξ N (hroot k)
      (hPN k) (charPolyN_derivative_eval_ne_zero_of_distinct_roots N hinj hroot k)
  · exact detLeftEigvec_dotProduct_detRightEigvec_of_ne hp hq hB hSub hSup hν hξ N
      (hroot k) (hroot l) (fun h ↦ hkl (hinj h))

theorem eigvecMatU_mul_eigvecMatW {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : Fin (N + 1) → ℝ}
    (hinj : Function.Injective lam)
    (hroot : ∀ k, (charPolyN T (N + 1)).eval (lam k) = 0)
    (hPN : ∀ k, (charPolyN T N).eval (lam k) ≠ 0) :
    eigvecMatU q T ξ N lam * eigvecMatW p T ν N lam = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp
    (eigvecMatW_mul_eigvecMatU hp hq hB hSub hSup hν hξ N hinj hroot hPN)

/-- Spectral diagonalization of powers of `T^{[N]}`: `(T^{[N]})^m = U D^m W`. -/
theorem truncMat_pow_eq_eigvecMatU_mul_diagonal_mul_eigvecMatW {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : Fin (N + 1) → ℝ}
    (hinj : Function.Injective lam)
    (hroot : ∀ k, (charPolyN T (N + 1)).eval (lam k) = 0)
    (hPN : ∀ k, (charPolyN T N).eval (lam k) ≠ 0) (m : ℕ) :
    (truncMat N T) ^ m =
      eigvecMatU q T ξ N lam * Matrix.diagonal (fun k ↦ (lam k) ^ m) *
        eigvecMatW p T ν N lam := by
  set U := eigvecMatU q T ξ N lam
  set W := eigvecMatW p T ν N lam
  have hWU : W * U = 1 := eigvecMatW_mul_eigvecMatU hp hq hB hSub hSup hν hξ N hinj hroot hPN
  have hUW : U * W = 1 := eigvecMatU_mul_eigvecMatW hp hq hB hSub hSup hν hξ N hinj hroot hPN
  have hTU : truncMat N T * U = U * Matrix.diagonal lam := by
    ext i k; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hk := congrFun (truncMat_mulVec_detRightEigvec hq hB hSup hξ N (hroot k)) i
    simpa [Matrix.mulVec, dotProduct, U, mul_comm] using hk
  have hT1 : truncMat N T = U * Matrix.diagonal lam * W := by
    rw [← mul_one (truncMat N T), ← hUW, ← Matrix.mul_assoc, hTU]
  induction m with
  | zero => simp [hUW]
  | succ m ih =>
    rw [pow_succ, ih, hT1]
    have hassoc :
        U * Matrix.diagonal (fun k ↦ lam k ^ m) * W * (U * Matrix.diagonal lam * W) =
        U * (Matrix.diagonal (fun k ↦ lam k ^ m) * ((W * U) * Matrix.diagonal lam)) * W := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hWU, one_mul, Matrix.diagonal_mul_diagonal]
    simp_rw [pow_succ]

/-- Right Christoffel numbers `ρ^{[N]}_{k, b}` (zero-padded when `N + 1 < q`). -/
noncomputable def christoffelRho (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : ℝ) : Fin q → ℝ :=
  ξ⁻¹ *ᵥ fun i : Fin q ↦
    if hi : i.1 ≤ N then detRightEigvec q T ξ N lam ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0

/-- Left Christoffel numbers `μ^{[N]}_{k, a}` (zero-padded when `N + 1 < p`). -/
noncomputable def christoffelMu (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : ℝ) : Fin p → ℝ :=
  ν⁻¹ *ᵥ fun i : Fin p ↦
    if hi : i.1 ≤ N then detLeftEigvec p T ν N lam ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0

theorem christoffelRho_def (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : ℝ) :
    christoffelRho q T ξ N lam = ξ⁻¹ *ᵥ fun i : Fin q ↦
      if hi : i.1 ≤ N then detRightEigvec q T ξ N lam ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0 := by rfl
@[simp] theorem christoffelRho_apply (q : ℕ) (T : ℕ → ℕ → ℝ) (ξ : Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (lam : ℝ) (b : Fin q) :
    christoffelRho q T ξ N lam b = (ξ⁻¹ *ᵥ fun i : Fin q ↦
      if hi : i.1 ≤ N then detRightEigvec q T ξ N lam ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0) b := by
  rfl
theorem christoffelMu_def (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : ℝ) :
    christoffelMu p T ν N lam = ν⁻¹ *ᵥ fun i : Fin p ↦
      if hi : i.1 ≤ N then detLeftEigvec p T ν N lam ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0 := by rfl
@[simp] theorem christoffelMu_apply (p : ℕ) (T : ℕ → ℕ → ℝ) (ν : Matrix (Fin p) (Fin p) ℝ)
    (N : ℕ) (lam : ℝ) (a : Fin p) :
    christoffelMu p T ν N lam a = (ν⁻¹ *ᵥ fun i : Fin p ↦
      if hi : i.1 ≤ N then detLeftEigvec p T ν N lam ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0) a := by
  rfl

/-- Linear-form expansion of the right eigenvector `u^{\langle N \rangle}(\lambda)` in terms of
right recursion polynomials and Christoffel numbers `ρ^{[N]}_{k,b}`. -/
theorem detRightEigvec_eq_sum_christoffelRho {p q : ℕ} (hq : 0 < q) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSup : ∀ n, T n (n + q) ≠ 0)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0) (n : Fin (N + 1)) :
    detRightEigvec q T ξ N lam n =
      ∑ b : Fin q, (rightRecPoly q T ξ b n.1).eval lam * christoffelRho q T ξ N lam b := by
  let v : ℕ → ℝ := fun k ↦
    if hk : k ≤ N then detRightEigvec q T ξ N lam ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hv_apply : ∀ (k : Fin (N + 1)), v k.1 = detRightEigvec q T ξ N lam k := fun k ↦ by
    simp [v, Nat.lt_succ_iff.mp k.2]
  rw [christoffelRho_def, ← hv_apply n]
  by_cases hqN : q ≤ N + 1
  · refine eq_sum_rightRecPoly_of_rec (M := N + 1 - q) hq hξ hSup (fun m hm ↦ ?_) n.1 (by omega)
    have heig := congrFun (truncMat_mulVec_detRightEigvec hq hB hSup hξ N hroot)
      ⟨m, Nat.lt_succ_of_le (by omega)⟩
    simp only [Matrix.mulVec, dotProduct, truncMat_apply, Pi.smul_apply, smul_eq_mul,
      ← hv_apply] at heig
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ T m k * v k) (N + 1)] at heig
    rw [← heig]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot
    rw [hB.eq_zero_of_add_lt_right (by omega : m + q < k), zero_mul]
  · have hnq : n.1 < q := by omega
    have hmul : (ξ *ᵥ (ξ⁻¹ *ᵥ fun i : Fin q ↦ v i.1)) ⟨n.1, hnq⟩ = v n.1 := by
      simp [Matrix.mulVec_mulVec, hξ.mul_nonsing_inv]
    rw [← hmul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [rightRecPoly_of_lt b hnq, Polynomial.eval_C]

/-- Linear-form expansion of the left eigenvector `w^{\langle N \rangle}(\lambda)` in terms of
left recursion polynomials and Christoffel numbers `μ^{[N]}_{k,a}`. -/
theorem detLeftEigvec_eq_sum_christoffelMu {p q : ℕ} (hp : 0 < p) {T : ℕ → ℕ → ℝ}
    (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) {lam : ℝ}
    (hroot : (charPolyN T (N + 1)).eval lam = 0) (n : Fin (N + 1)) :
    detLeftEigvec p T ν N lam n =
      ∑ a : Fin p, (leftRecPoly p T ν a n.1).eval lam * christoffelMu p T ν N lam a := by
  let v : ℕ → ℝ := fun k ↦
    if hk : k ≤ N then detLeftEigvec p T ν N lam ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hv_apply : ∀ (k : Fin (N + 1)), v k.1 = detLeftEigvec p T ν N lam k := fun k ↦ by
    simp [v, Nat.lt_succ_iff.mp k.2]
  rw [christoffelMu_def, ← hv_apply n]
  by_cases hpN : p ≤ N + 1
  · refine eq_sum_leftRecPoly_of_rec (M := N + 1 - p) hp hν hSub (fun m hm ↦ ?_) n.1 (by omega)
    have heig := congrFun (detLeftEigvec_vecMul_truncMat hp hB hSub hν N hroot)
      ⟨m, Nat.lt_succ_of_le (by omega)⟩
    simp only [Matrix.vecMul, dotProduct, truncMat_apply, Pi.smul_apply, smul_eq_mul,
      ← hv_apply] at heig
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ v k * T k m) (N + 1)] at heig
    rw [← heig]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot
    rw [hB.eq_zero_of_add_lt_left (by omega : m + p < k), mul_zero]
  · have hnp : n.1 < p := by omega
    have hmul : (ν *ᵥ (ν⁻¹ *ᵥ fun i : Fin p ↦ v i.1)) ⟨n.1, hnp⟩ = v n.1 := by
      simp [Matrix.mulVec_mulVec, hν.mul_nonsing_inv]
    rw [← hmul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [leftRecPoly_of_lt a hnp, Polynomial.eval_C]

/-- Exact total-mass formula for all `N : ℕ`:
`∑_{k=0}^N ρ^{[N]}_{k,b} μ^{[N]}_{k,a} = ∑_{m < min(min(p, q), N + 1)} (ξ⁻¹)_{b,m} (ν⁻¹)_{a,m}`. -/
theorem sum_christoffelRho_mul_christoffelMu {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) (N : ℕ) {lam : Fin (N + 1) → ℝ}
    (hinj : Function.Injective lam)
    (hroot : ∀ k, (charPolyN T (N + 1)).eval (lam k) = 0)
    (hPN : ∀ k, (charPolyN T N).eval (lam k) ≠ 0) (b : Fin q) (a : Fin p) :
    ∑ k : Fin (N + 1), christoffelRho q T ξ N (lam k) b * christoffelMu p T ν N (lam k) a =
      ∑ m : Fin (min (min p q) (N + 1)),
        ξ⁻¹ b ⟨m.1, lt_of_lt_of_le m.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩ *
          ν⁻¹ a ⟨m.1, lt_of_lt_of_le m.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩ := by
  have hUW := eigvecMatU_mul_eigvecMatW hp hq hB hSub hSup hν hξ N hinj hroot hPN
  let uPad : Fin (N + 1) → Fin q → ℝ := fun k i ↦
    if hi : i.1 ≤ N then detRightEigvec q T ξ N (lam k) ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0
  let wPad : Fin (N + 1) → Fin p → ℝ := fun k j ↦
    if hj : j.1 ≤ N then detLeftEigvec p T ν N (lam k) ⟨j.1, Nat.lt_succ_of_le hj⟩ else 0
  have hinner : ∀ (i : Fin q) (j : Fin p),
      ∑ k : Fin (N + 1), uPad k i * wPad k j = if i.1 = j.1 ∧ i.1 ≤ N then 1 else 0 := fun i j ↦ by
    by_cases hi : i.1 ≤ N
    · by_cases hj : j.1 ≤ N
      · have hij := congrFun (congrFun hUW ⟨i.1, Nat.lt_succ_of_le hi⟩) ⟨j.1, Nat.lt_succ_of_le hj⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at hij
        simpa [uPad, wPad, hi, hj, Fin.ext_iff] using hij
      · have hne : ¬ (i.1 = j.1 ∧ i.1 ≤ N) := fun h ↦ hj (h.1 ▸ h.2)
        simp [uPad, wPad, hj, hne]
    · simp [uPad, wPad, hi]
  have hexpand : ∑ k : Fin (N + 1),
      christoffelRho q T ξ N (lam k) b * christoffelMu p T ν N (lam k) a =
      ∑ i : Fin q, ∑ j : Fin p, ξ⁻¹ b i * ν⁻¹ a j *
        (if i.1 = j.1 ∧ i.1 ≤ N then 1 else 0) := by
    calc ∑ k : Fin (N + 1),
            christoffelRho q T ξ N (lam k) b * christoffelMu p T ν N (lam k) a
        = ∑ k : Fin (N + 1), ∑ i : Fin q, ∑ j : Fin p,
            ξ⁻¹ b i * ν⁻¹ a j * (uPad k i * wPad k j) := Finset.sum_congr rfl fun k _ ↦ by
          simp only [christoffelRho_apply, christoffelMu_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin q, ∑ j : Fin p, ∑ k : Fin (N + 1),
            ξ⁻¹ b i * ν⁻¹ a j * (uPad k i * wPad k j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin q, ∑ j : Fin p, ξ⁻¹ b i * ν⁻¹ a j *
            (if i.1 = j.1 ∧ i.1 ≤ N then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.mul_sum, hinner i j]
  rw [hexpand]
  have hcollapse : ∀ i : Fin q,
      ∑ j : Fin p, ξ⁻¹ b i * ν⁻¹ a j * (if i.1 = j.1 ∧ i.1 ≤ N then 1 else 0) =
        if hi : i.1 < min (min p q) (N + 1) then
          ξ⁻¹ b ⟨i.1, lt_of_lt_of_le hi (le_trans (min_le_left _ _) (min_le_right _ _))⟩ *
            ν⁻¹ a ⟨i.1, lt_of_lt_of_le hi (le_trans (min_le_left _ _) (min_le_left _ _))⟩
        else 0 := fun i ↦ by
    by_cases hi : i.1 < min (min p q) (N + 1)
    · simp only [hi, ↓reduceDIte]
      have hip : i.1 < p := lt_of_lt_of_le hi (le_trans (min_le_left _ _) (min_le_left _ _))
      have hiN : i.1 ≤ N := Nat.lt_succ_iff.mp (lt_of_lt_of_le hi (min_le_right _ _))
      rw [Finset.sum_eq_single ⟨i.1, hip⟩]
      · simp [hiN]
      · intro j _ hji; simp [show i.1 ≠ j.1 from fun h ↦ hji (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hnot : ¬ (i.1 = j.1 ∧ i.1 ≤ N) := fun ⟨hij, hiN⟩ ↦
          hi (by have := j.2; have := i.2; omega)
        simp [hnot]
  simp_rw [hcollapse]
  exact sum_fin_dite_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    (fun m ↦ ξ⁻¹ b ⟨m.1, lt_of_lt_of_le m.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩ *
      ν⁻¹ a ⟨m.1, lt_of_lt_of_le m.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩)

/-- Total-mass bound for the discrete spectral measures (`min p q ≤ N + 1`):
`∑_{k=0}^N ρ^{[N]}_{k,b} μ^{[N]}_{k,a} = (ξ⁻¹ I_{q,p} ν⁻ᵀ)_{b,a}`. -/
theorem sum_christoffelRho_mul_christoffelMu_eq_rectId {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {T : ℕ → ℕ → ℝ} (hB : IsBanded p q T) (hSub : ∀ n, T (n + p) n ≠ 0)
    (hSup : ∀ n, T n (n + q) ≠ 0) {ν : Matrix (Fin p) (Fin p) ℝ}
    (hν : IsLowerUnitriangular ν) {ξ : Matrix (Fin q) (Fin q) ℝ}
    (hξ : IsLowerUnitriangular ξ) {N : ℕ} (hN : min p q ≤ N + 1)
    {lam : Fin (N + 1) → ℝ} (hinj : Function.Injective lam)
    (hroot : ∀ k, (charPolyN T (N + 1)).eval (lam k) = 0)
    (hPN : ∀ k, (charPolyN T N).eval (lam k) ≠ 0) (b : Fin q) (a : Fin p) :
    ∑ k : Fin (N + 1), christoffelRho q T ξ N (lam k) b * christoffelMu p T ν N (lam k) a =
      (ξ⁻¹ * rectId q p * ν⁻¹ᵀ) b a := by
  rw [sum_christoffelRho_mul_christoffelMu hp hq hB hSub hSup hν hξ N hinj hroot hPN b a,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectId_apply]
  have hinner : ∀ j : Fin p,
      (∑ i : Fin q, ξ⁻¹ b i * if i.1 = j.1 then 1 else 0) * ν⁻¹ a j =
        if hj : j.1 < min p q then
          ξ⁻¹ b ⟨j.1, lt_of_lt_of_le hj (min_le_right _ _)⟩ *
            ν⁻¹ a ⟨j.1, lt_of_lt_of_le hj (min_le_left _ _)⟩
        else 0 := fun j ↦ by
    by_cases hj : j.1 < min p q
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le hj (min_le_right _ _)⟩]
      · simp
      · intro i _ hij; simp [show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_zero fun i _ ↦ by
        simp [show i.1 ≠ j.1 from fun h ↦ hj (by have := j.2; have := i.2; omega)], zero_mul]
  simp_rw [hinner]
  refine Eq.trans ?_ (sum_fin_dite_lt (min_le_left p q)
    (fun m ↦ ξ⁻¹ b ⟨m.1, lt_of_lt_of_le m.2 (min_le_right _ _)⟩ *
      ν⁻¹ a ⟨m.1, lt_of_lt_of_le m.2 (min_le_left _ _)⟩)).symm
  exact Finset.sum_equiv (finCongr (min_eq_left hN)) (fun _ ↦ by simp) fun _ _ ↦ rfl

end Papers.arxiv_2601_10890
