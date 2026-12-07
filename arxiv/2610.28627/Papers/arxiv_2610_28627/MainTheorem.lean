module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v2),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Papers.arxiv_2610_28627.Conversion
import Batteries.Tactic.Lint
import Cslib.Computability.Circuit.Composition
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Arithmetic Block Recursion and Main Theorem ($\omega \le 9/4$)

Formalizes Section 1 (Theorem 1.1, `thm:main`, `MM-rewritten-updated.tex:93`) and Section 4.3
(`MM-rewritten-updated.tex:1524–1551`) of Rafael Pass, *"Matrix Multiplication from Polynomial
Packings: A Constructive Proof of $\omega \le 9/4$"* (`arXiv:2610.28627v2`), under standard Lean
axioms, together with computable scheme/algorithm extraction for any rational `γ > 0`, unconditional
non-degenerate joint-hypothesis witnesses, and inline derivation of `ω(K) ≤ 9/4` over every
characteristic-zero field `K` from `fixedMatMulIdentity`.

## Main definitions

* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme`: Fixed `v × v` cleared-denominator integer
  bilinear matrix multiplication scheme using `r` products with fixed positive integer scale `Δ`
  (`MM-rewritten-updated.tex:1532–1534`).
* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.ofMatMulBilinearScheme`,
  `Papers.arxiv_2610_28627.IntMatMulAlgoWitness`,
  `Papers.arxiv_2610_28627.intMatMulScheme`,
  `Papers.arxiv_2610_28627.intMatMulAlgo`: Purely computable cleared-denominator scheme
  extraction and explicit recursive integer matrix multiplication algorithm for any rational
  `γ > 0` (`MM-rewritten-updated.tex:93–98, 1531–1550`).
* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.mulPow`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.mulMat`: Explicit computable recursive
  integer matrix multiplication algorithm dividing each decoded entry exactly by `Δ` at every
  recursion level, with zero-padding for arbitrary `n ≥ 1` (`MM-rewritten-updated.tex:1536–1550`).
* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.AllDivisionsExact`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.opsPow`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.opsMat`: Recursive exact-divisibility
  predicate (zero remainder at every division across all recursion levels) and integer arithmetic
  operation counter (`MM-rewritten-updated.tex:1543–1550`).
* `Papers.arxiv_2610_28627.IntExactArithOp`,
  `Papers.arxiv_2610_28627.intExactArithSignature`,
  `Papers.arxiv_2610_28627.intExactArithInterpretation`,
  `Papers.arxiv_2610_28627.ComputesIntMatMulExact`: Machine-checked `Cslib.Circuits` gate basis
  of integer addition, integer multiplication, integer constants, and exact integer division
  evaluated strictly in `Option ℤ` (returning `none` on any non-exact division).

## Main results

* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.ofHasMatMulBilinearAlgo`: Clearing denominators
  of any exact rational bilinear algorithm for `v × v` matrix multiplication yields a
  `ScaledIntBilinearScheme v r` (`MM-rewritten-updated.tex:1532–1534`).
* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.block_spec`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.denom_dvd_block`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.mulMat_eq`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.allDivisionsExact_mulPow`,
  `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.opsMat_bound`: Block-matrix substitution,
  unconditional exact divisibility by `Δ` at every level, correctness, and `O(n^τ)` operation bound
  (`MM-rewritten-updated.tex:1536–1551`).
* `Papers.arxiv_2610_28627.ScaledIntBilinearScheme.exists_exact_int_circuits`: Synthesizes a
  concrete family of `Cslib.Circuits.Circuit intExactArithSignature` of gate count `≤ C · n^τ`
  computing `n × n` integer matrix multiplication with every gate in `ℤ` and every division exact.
* `Papers.arxiv_2610_28627.int_matmul_nine_quarters`,
  `Papers.arxiv_2610_28627.int_matmul_exact_circuits_nine_quarters`: Theorem 1.1 (`thm:main`,
  `MM-rewritten-updated.tex:93`) — explicit recursive integer matrix multiplication and verified
  exact-division integer arithmetic circuits of size `O(n^{9/4 + γ})` for every `γ > 0`.
* `Papers.arxiv_2610_28627.admissibleExponent_rat_nine_quarters`,
  `Papers.arxiv_2610_28627.omega_rat_le_nine_quarters`,
  `Papers.arxiv_2610_28627.admissibleExponent_nine_quarters`,
  `Papers.arxiv_2610_28627.omega_le_nine_quarters`: Theorem 1.1 (`ω ≤ 9/4`) derived inline over
  `ℚ` and every characteristic-zero field `K` from `fixedMatMulIdentity`.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Cslib.Circuits
open Cslib.Circuits.Arithmetic.MatrixMultiplication (entry matrixInputs ComputesMatMul
  AdmissibleExponent omega)

/-! ### Section 4.3: Cleared-Denominator Integer Bilinear Schemes and Block Recursion -/

/-- A fixed cleared-denominator integer bilinear scheme for `v × v` matrix multiplication using `r`
products (`MM-rewritten-updated.tex:1532–1534`): integer encoders `encL, encR`, integer decoder
`dec`, and a positive integer denominator `denom = Δ ≥ 1` whose decoded output equals `Δ (A * B)`
for all `A, B : Matrix (Fin v) (Fin v) ℤ`. -/
@[ext]
structure ScaledIntBilinearScheme (v r : ℕ) where
  /-- Fixed positive integer cleared denominator `Δ`. -/
  denom : ℕ
  /-- Positivity `Δ ≥ 1`. -/
  denom_pos : 1 ≤ denom
  /-- Integer left-encoding coefficients `encL ν (a, b)`. -/
  encL : Matrix (Fin r) (Fin v × Fin v) ℤ
  /-- Integer right-encoding coefficients `encR ν (c, d)`. -/
  encR : Matrix (Fin r) (Fin v × Fin v) ℤ
  /-- Integer decoding coefficients `dec (i, k) ν`. -/
  dec : Matrix (Fin v × Fin v) (Fin r) ℤ
  /-- Exact scaled bilinear identity `Δ · (A * B)_{i,k} = ∑_ν dec_{(i,k),ν} · L_ν(A) · R_ν(B)`. -/
  spec : ∀ (A B : Matrix (Fin v) (Fin v) ℤ) (i k : Fin v),
    (denom : ℤ) * (A * B) i k =
      ∑ ν : Fin r, dec (i, k) ν *
        ((∑ p : Fin v × Fin v, encL ν p * A p.1 p.2) *
          (∑ q : Fin v × Fin v, encR ν q * B q.1 q.2))

/-- Multiplying a rational `q` by a natural-number multiple `d` of `q.den` yields the integer
`(d / q.den) * q.num`. -/
private theorem rat_mul_of_den_dvd {q : ℚ} {d : ℕ} (hd : q.den ∣ d) :
    (d : ℚ) * q = ((((d / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) := by
  set k : ℕ := d / q.den
  have hd_eq : (d : ℚ) = (k : ℚ) * (q.den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := mul_comm q (q.den : ℚ) ▸ Rat.mul_den_eq_num q
  rw [hd_eq, mul_assoc, hq, Int.cast_mul, Int.cast_natCast]

/-- Clear denominators from explicit `ℚ`-bilinear coefficient matrices for `v × v` matrix
multiplication to produce a computable `ScaledIntBilinearScheme v r`
(`MM-rewritten-updated.tex:1532–1534`). -/
private def scaledIntOfMatrices {v r : ℕ}
    (α β : Matrix (Fin r) (Fin v × Fin v) ℚ)
    (γ : Matrix (Fin v × Fin v) (Fin r) ℚ)
    (hspec : ∀ (A B : Matrix (Fin v) (Fin v) ℚ) (i k : Fin v),
      (A * B) i k = ∑ ν : Fin r, γ (i, k) ν *
        ((∑ p : Fin v × Fin v, α ν p * A p.1 p.2) *
          (∑ q : Fin v × Fin v, β ν q * B q.1 q.2))) :
    ScaledIntBilinearScheme v r :=
  let dL : ℕ := (univ : Finset (Fin r × (Fin v × Fin v))).lcm fun x ↦ (α x.1 x.2).den
  let dR : ℕ := (univ : Finset (Fin r × (Fin v × Fin v))).lcm fun x ↦ (β x.1 x.2).den
  let dD : ℕ := (univ : Finset ((Fin v × Fin v) × Fin r)).lcm fun x ↦ (γ x.1 x.2).den
  have hdL_pos : 0 < dL := Nat.pos_of_ne_zero fun h0 ↦ by
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨x, _, hx⟩
    exact (α x.1 x.2).pos.ne' (by simp at hx)
  have hdR_pos : 0 < dR := Nat.pos_of_ne_zero fun h0 ↦ by
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨x, _, hx⟩
    exact (β x.1 x.2).pos.ne' (by simp at hx)
  have hdD_pos : 0 < dD := Nat.pos_of_ne_zero fun h0 ↦ by
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨x, _, hx⟩
    exact (γ x.1 x.2).pos.ne' (by simp at hx)
  let encL : Matrix (Fin r) (Fin v × Fin v) ℤ :=
    fun ν p ↦ ((dL / (α ν p).den : ℕ) : ℤ) * (α ν p).num
  let encR : Matrix (Fin r) (Fin v × Fin v) ℤ :=
    fun ν q ↦ ((dR / (β ν q).den : ℕ) : ℤ) * (β ν q).num
  let dec : Matrix (Fin v × Fin v) (Fin r) ℤ :=
    fun c ν ↦ ((dD / (γ c ν).den : ℕ) : ℤ) * (γ c ν).num
  { denom := dD * dL * dR
    denom_pos := Nat.one_le_iff_ne_zero.mpr (by positivity)
    encL := encL
    encR := encR
    dec := dec
    spec := fun A B i k ↦ by
      have hencL : ∀ ν p, (encL ν p : ℚ) = (dL : ℚ) * α ν p := fun ν p ↦
        (rat_mul_of_den_dvd
          (Finset.dvd_lcm (f := fun x : Fin r × (Fin v × Fin v) ↦ (α x.1 x.2).den)
            (mem_univ (ν, p)))).symm
      have hencR : ∀ ν q, (encR ν q : ℚ) = (dR : ℚ) * β ν q := fun ν q ↦
        (rat_mul_of_den_dvd
          (Finset.dvd_lcm (f := fun x : Fin r × (Fin v × Fin v) ↦ (β x.1 x.2).den)
            (mem_univ (ν, q)))).symm
      have hdec : ∀ c ν, (dec c ν : ℚ) = (dD : ℚ) * γ c ν := fun c ν ↦
        (rat_mul_of_den_dvd
          (Finset.dvd_lcm (f := fun x : (Fin v × Fin v) × Fin r ↦ (γ x.1 x.2).den)
            (mem_univ (c, ν)))).symm
      suffices hq : (((dD * dL * dR : ℕ) : ℤ) * (A * B) i k : ℚ) =
          ((∑ ν : Fin r, dec (i, k) ν *
            ((∑ p : Fin v × Fin v, encL ν p * A p.1 p.2) *
              (∑ q : Fin v × Fin v, encR ν q * B q.1 q.2)) : ℤ) : ℚ) by
        exact_mod_cast hq
      let AQ : Matrix (Fin v) (Fin v) ℚ := A.map Int.cast
      let BQ : Matrix (Fin v) (Fin v) ℚ := B.map Int.cast
      have hAB : ((A * B) i k : ℚ) = (AQ * BQ) i k := by
        simp only [Matrix.mul_apply, AQ, BQ, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      push_cast
      rw [hAB, hspec AQ BQ i k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hdec (i, k) ν]
      have hLsum : (∑ p : Fin v × Fin v, (encL ν p : ℚ) * (A p.1 p.2 : ℚ)) =
          (dL : ℚ) * ∑ p : Fin v × Fin v, α ν p * AQ p.1 p.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [hencL ν p, mul_assoc]; rfl
      have hRsum : (∑ q : Fin v × Fin v, (encR ν q : ℚ) * (B q.1 q.2 : ℚ)) =
          (dR : ℚ) * ∑ q : Fin v × Fin v, β ν q * BQ q.1 q.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [hencR ν q, mul_assoc]; rfl
      rw [hLsum, hRsum]
      ring }

/-- Computably clear denominators in a `MatMulBilinearScheme v r` to obtain an exact
`ScaledIntBilinearScheme v r` (`MM-rewritten-updated.tex:1532–1534`). -/
def ScaledIntBilinearScheme.ofMatMulBilinearScheme {v r : ℕ}
    (S : MatMulBilinearScheme v r) : ScaledIntBilinearScheme v r :=
  scaledIntOfMatrices S.α S.β S.γ fun A B i k ↦ by
    have hbil := congrFun (congrArg (fun M : Cslib.Tensor ℚ _ _ _ ↦
      M.bil (fun x ↦ A x.1 x.2) (fun y ↦ B y.1 y.2)) S.spec) (i, k)
    have hmm : (Cslib.Tensor.mm v v v : Cslib.Tensor ℚ _ _ _).bil
        (fun x ↦ A x.1 x.2) (fun y ↦ B y.1 y.2) (i, k) = (A * B) i k := by
      rw [bil_mm_apply, Matrix.mul_apply]
    have hbu : ∀ u w : Fin r → ℚ, ∀ ν,
        (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _).bil u w ν = u ν * w ν := fun u w ν ↦ by
      simp [Cslib.Tensor.bil, Cslib.Tensor.unit_apply, ite_and, ite_mul]
    rw [← hmm, ← hbil, Cslib.Tensor.bil_restrict]
    simp only [Matrix.mulVec, dotProduct, hbu]

/-- Clearing denominators in any exact rational bilinear algorithm for `v × v` matrix multiplication
using `r` scalar multiplications produces a `ScaledIntBilinearScheme v r`
(`MM-rewritten-updated.tex:1532–1534`). -/
theorem ScaledIntBilinearScheme.ofHasMatMulBilinearAlgo {v r : ℕ}
    (h : HasMatMulBilinearAlgo v r) : Nonempty (ScaledIntBilinearScheme v r) := by
  rcases hasMatMulBilinearAlgo_iff.mp h with ⟨ℓ, m, W, hspec⟩
  let α : Matrix (Fin r) (Fin v × Fin v) ℚ := fun ν p ↦ ℓ ν (Matrix.single p.1 p.2 1)
  let β : Matrix (Fin r) (Fin v × Fin v) ℚ := fun ν q ↦ m ν (Matrix.single q.1 q.2 1)
  let γ : Matrix (Fin v × Fin v) (Fin r) ℚ := fun c ν ↦ W ν c.1 c.2
  have hmat_expand : ∀ M : Matrix (Fin v) (Fin v) ℚ,
      M = ∑ p : Fin v × Fin v, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℚ) := fun M ↦ by
    ext a b
    simp [Matrix.sum_apply, Matrix.single, Fintype.sum_prod_type, ite_and]
  refine ⟨scaledIntOfMatrices α β γ fun A B i k ↦ ?_⟩
  have hQ := congrArg (fun M : Matrix (Fin v) (Fin v) ℚ ↦ M i k) (hspec A B)
  have hℓ : ∀ ν, ℓ ν A = ∑ p : Fin v × Fin v, α ν p * A p.1 p.2 := fun ν ↦ by
    conv_lhs => rw [hmat_expand A, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hm : ∀ ν, m ν B = ∑ q : Fin v × Fin v, β ν q * B q.1 q.2 := fun ν ↦ by
    conv_lhs => rw [hmat_expand B, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hℓ, hm] at hQ
  rw [hQ]
  exact Finset.sum_congr rfl fun ν _ ↦ by dsimp only [γ]; ring

/-- The `ν`-th integer left-encoded `m × m` block of a `(v m) × (v m)` integer matrix
(`MM-rewritten-updated.tex:1536–1542`). -/
def ScaledIntBilinearScheme.encodeLeft {v r m : ℕ} (S : ScaledIntBilinearScheme v r) (ν : Fin r)
    (A : Matrix (Fin (v * m)) (Fin (v * m)) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a l ↦ ∑ p : Fin v × Fin v,
    S.encL ν p * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))

/-- The `ν`-th integer right-encoded `m × m` block of a `(v m) × (v m)` integer matrix
(`MM-rewritten-updated.tex:1536–1542`). -/
def ScaledIntBilinearScheme.encodeRight {v r m : ℕ} (S : ScaledIntBilinearScheme v r) (ν : Fin r)
    (B : Matrix (Fin (v * m)) (Fin (v * m)) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun l b ↦ ∑ q : Fin v × Fin v,
    S.encR ν q * B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))

/-- **Block-matrix substitution identity** (`MM-rewritten-updated.tex:1536–1541`): applying a fixed
`v × v` integer bilinear scheme `S` to a `v × v` array of `m × m` integer blocks outputs `Δ (A * B)`
entrywise (valid over the non-commutative matrix ring `Matrix (Fin m) (Fin m) ℤ` because every
expanded term multiplies an entry of `A` on the left by an entry of `B` on the right). -/
theorem ScaledIntBilinearScheme.block_spec {v r m : ℕ} (S : ScaledIntBilinearScheme v r)
    (A B : Matrix (Fin (v * m)) (Fin (v * m)) ℤ) (i k : Fin v) (a b : Fin m) :
    (S.denom : ℤ) * (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
      ∑ ν : Fin r, S.dec (i, k) ν * (S.encodeLeft ν A * S.encodeRight ν B) a b := by
  have h1 : (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
      ∑ l : Fin m, ∑ j : Fin v,
        A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, l)) *
          B (finProdFinEquiv (j, l)) (finProdFinEquiv (k, b)) := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  have h2 : ∀ ν : Fin r, S.dec (i, k) ν * (S.encodeLeft ν A * S.encodeRight ν B) a b =
      ∑ l : Fin m, S.dec (i, k) ν *
        ((∑ p : Fin v × Fin v,
            S.encL ν p * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))) *
          (∑ q : Fin v × Fin v,
            S.encR ν q * B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b)))) := fun ν ↦ by
    simp only [Matrix.mul_apply, encodeLeft, encodeRight, Matrix.of_apply, Finset.mul_sum]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact S.spec
    (Matrix.of fun p₁ p₂ ↦ A (finProdFinEquiv (p₁, a)) (finProdFinEquiv (p₂, l)))
    (Matrix.of fun q₁ q₂ ↦ B (finProdFinEquiv (q₁, l)) (finProdFinEquiv (q₂, b))) i k

/-- Every decoded block entry is an exact integer multiple of `Δ = S.denom`
(`MM-rewritten-updated.tex:1543–1544`). -/
theorem ScaledIntBilinearScheme.denom_dvd_block {v r m : ℕ} (S : ScaledIntBilinearScheme v r)
    (A B : Matrix (Fin (v * m)) (Fin (v * m)) ℤ) (i k : Fin v) (a b : Fin m) :
    (S.denom : ℤ) ∣ ∑ ν : Fin r, S.dec (i, k) ν * (S.encodeLeft ν A * S.encodeRight ν B) a b :=
  ⟨(A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)),
    (S.block_spec A B i k a b).symm⟩

/-- Dividing each decoded block entry by `Δ = S.denom` recovers `(A * B)` with zero remainder
(`MM-rewritten-updated.tex:1543–1544`). -/
theorem ScaledIntBilinearScheme.block_ediv_eq {v r m : ℕ} (S : ScaledIntBilinearScheme v r)
    (A B : Matrix (Fin (v * m)) (Fin (v * m)) ℤ) (i k : Fin v) (a b : Fin m) :
    (∑ ν : Fin r, S.dec (i, k) ν * (S.encodeLeft ν A * S.encodeRight ν B) a b) / (S.denom : ℤ) =
      (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) := by
  have hd0 : (S.denom : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by
    have := S.denom_pos; omega)).ne'
  rw [← S.block_spec A B i k a b, Int.mul_ediv_cancel_left _ hd0]

/-- Reindex a square matrix along a dimension equality `n = n'`. -/
private def reindexSq {R : Type*} {n n' : ℕ} (h : n = n') (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n') (Fin n') R :=
  A.submatrix (Fin.cast h.symm) (Fin.cast h.symm)

private theorem reindexSq_mul {R : Type*} [Semiring R] {n n' : ℕ} (h : n = n')
    (A B : Matrix (Fin n) (Fin n) R) :
    reindexSq h A * reindexSq h B = reindexSq h (A * B) := by
  subst h
  rfl

/-- Explicit computable recursive integer matrix multiplication on side `v^j` using integer
encodings, `r` recursive block products, integer decodings, and exact integer division by `Δ` at
every recursion level (`MM-rewritten-updated.tex:1536–1545`). -/
def ScaledIntBilinearScheme.mulPow {v r : ℕ} (S : ScaledIntBilinearScheme v r) :
    ∀ j : ℕ, Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ → Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ →
      Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ
  | 0, A, B => Matrix.of fun i k ↦ A i ⟨0, by simp⟩ * B ⟨0, by simp⟩ k
  | j + 1, A, B =>
    let A' := reindexSq (pow_succ' v j) A
    let B' := reindexSq (pow_succ' v j) B
    let P : Fin r → Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ :=
      fun ν ↦ S.mulPow j (S.encodeLeft ν A') (S.encodeRight ν B')
    let C' : Matrix (Fin (v * v ^ j)) (Fin (v * v ^ j)) ℤ :=
      Matrix.of fun row col ↦
        let ia := finProdFinEquiv.symm row
        let kb := finProdFinEquiv.symm col
        (∑ ν : Fin r, S.dec (ia.1, kb.1) ν * P ν ia.2 kb.2) / (S.denom : ℤ)
    reindexSq (pow_succ' v j).symm C'

/-- `S.mulPow j A B` computes the exact integer matrix product `A * B` for all `j ≥ 0`
(`MM-rewritten-updated.tex:1536–1545`). -/
theorem ScaledIntBilinearScheme.mulPow_eq {v r : ℕ} (S : ScaledIntBilinearScheme v r) :
    ∀ (j : ℕ) (A B : Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ), S.mulPow j A B = A * B
  | 0, A, B => by
    ext i k
    simp only [mulPow, Matrix.of_apply, Matrix.mul_apply]
    have huniq : ∀ x : Fin (v ^ 0), x = ⟨0, by simp⟩ := fun x ↦ Fin.ext (by
      have hlt : x.val < 1 := by simpa using x.isLt
      change x.val = 0; omega)
    rw [Fintype.sum_eq_single ⟨0, by simp⟩ fun x hx ↦ (hx (huniq x)).elim]
  | j + 1, A, B => by
    ext row col
    let A' := reindexSq (pow_succ' v j) A
    let B' := reindexSq (pow_succ' v j) B
    let row' : Fin (v * v ^ j) := Fin.cast (pow_succ' v j) row
    let col' : Fin (v * v ^ j) := Fin.cast (pow_succ' v j) col
    let ia := finProdFinEquiv.symm row'
    let kb := finProdFinEquiv.symm col'
    change (∑ ν : Fin r, S.dec (ia.1, kb.1) ν *
        S.mulPow j (S.encodeLeft ν A') (S.encodeRight ν B') ia.2 kb.2) / (S.denom : ℤ) =
      (A * B) row col
    have hsum : (∑ ν : Fin r, S.dec (ia.1, kb.1) ν *
          S.mulPow j (S.encodeLeft ν A') (S.encodeRight ν B') ia.2 kb.2) =
        ∑ ν : Fin r, S.dec (ia.1, kb.1) ν *
          (S.encodeLeft ν A' * S.encodeRight ν B') ia.2 kb.2 :=
      Finset.sum_congr rfl fun ν _ ↦ by rw [S.mulPow_eq j]
    rw [hsum, S.block_ediv_eq A' B' ia.1 kb.1 ia.2 kb.2, Prod.mk.eta, Prod.mk.eta,
      finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply, reindexSq_mul]
    rfl

/-- Inductive predicate certifying that **every** intermediate division executed across all
recursion levels of `S.mulPow j A B` divides an exact multiple of `S.denom` (zero remainder)
(`MM-rewritten-updated.tex:1543–1544`). -/
def ScaledIntBilinearScheme.AllDivisionsExact {v r : ℕ} (S : ScaledIntBilinearScheme v r) :
    ∀ j : ℕ, Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ → Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ → Prop
  | 0, _, _ => True
  | j + 1, A, B =>
    let A' := reindexSq (pow_succ' v j) A
    let B' := reindexSq (pow_succ' v j) B
    let P := fun ν ↦ S.mulPow j (S.encodeLeft ν A') (S.encodeRight ν B')
    (∀ ν : Fin r, S.AllDivisionsExact j (S.encodeLeft ν A') (S.encodeRight ν B')) ∧
      ∀ (i k : Fin v) (a b : Fin (v ^ j)),
        (S.denom : ℤ) ∣ ∑ ν : Fin r, S.dec (i, k) ν * P ν a b

/-- Every intermediate division in `S.mulPow j A B` is unconditionally exact for all `j, A, B`
(`MM-rewritten-updated.tex:1543–1544`). -/
theorem ScaledIntBilinearScheme.allDivisionsExact_mulPow {v r : ℕ}
    (S : ScaledIntBilinearScheme v r) :
    ∀ (j : ℕ) (A B : Matrix (Fin (v ^ j)) (Fin (v ^ j)) ℤ), S.AllDivisionsExact j A B := by
  intro j
  induction j with
  | zero => intro _ _; trivial
  | succ j ih =>
    intro A B
    refine ⟨fun ν ↦ ih _ _, fun i k a b ↦ ?_⟩
    simp_rw [S.mulPow_eq j]
    exact S.denom_dvd_block _ _ i k a b

/-- Zero-pad an `n × n` integer matrix to an `N × N` integer matrix
(`MM-rewritten-updated.tex:1549–1550`). -/
def padIntMatrix {n : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ if h : i.val < n ∧ j.val < n then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

private theorem padIntMatrix_castLE {n N : ℕ} (hnN : n ≤ N) (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : padIntMatrix N A (Fin.castLE hnN i) (Fin.castLE hnN j) = A i j := by
  rw [padIntMatrix, Matrix.of_apply, dite_eq_left ⟨i.isLt, j.isLt⟩]
  rfl

private theorem padIntMatrix_mul {n N : ℕ} (hnN : n ≤ N) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i k : Fin n) :
    (padIntMatrix N A * padIntMatrix N B) (Fin.castLE hnN i) (Fin.castLE hnN k) = (A * B) i k := by
  simp only [Matrix.mul_apply]
  symm
  calc ∑ j : Fin n, A i j * B j k
      = ∑ j : Fin n, padIntMatrix N A (Fin.castLE hnN i) (Fin.castLE hnN j) *
          padIntMatrix N B (Fin.castLE hnN j) (Fin.castLE hnN k) := by
        simp only [padIntMatrix_castLE]
    _ = ∑ j ∈ (univ : Finset (Fin n)).map (Fin.castLEEmb hnN),
          padIntMatrix N A (Fin.castLE hnN i) j * padIntMatrix N B j (Fin.castLE hnN k) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ j : Fin N,
          padIntMatrix N A (Fin.castLE hnN i) j * padIntMatrix N B j (Fin.castLE hnN k) := by
        refine Finset.sum_subset (subset_univ _) fun j _ hj ↦ ?_
        have hjn : ¬ j.val < n := fun h ↦
          hj (mem_map.mpr ⟨⟨j.val, h⟩, mem_univ _, Fin.ext rfl⟩)
        simp [padIntMatrix, hjn]

/-- Explicit computable recursive integer matrix multiplication for arbitrary `n × n` integer
matrices (`v ≥ 2`): pads inputs with zeros to `v^j` where `j = ⌊log_v n⌋ + 1` (`n < v^j ≤ v n`),
executes `S.mulPow j`, and extracts the top-left `n × n` submatrix
(`MM-rewritten-updated.tex:1549–1550`). -/
def ScaledIntBilinearScheme.mulMat {v r n : ℕ} (S : ScaledIntBilinearScheme v r) (hv : 2 ≤ v)
    (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  let j := Nat.log v n + 1
  have hnj : n ≤ v ^ j := (Nat.lt_pow_succ_log_self (by omega) n).le
  let C := S.mulPow j (padIntMatrix (v ^ j) A) (padIntMatrix (v ^ j) B)
  Matrix.of fun i k ↦ C (Fin.castLE hnj i) (Fin.castLE hnj k)

/-- `S.mulMat hv A B` computes the exact integer matrix product `A * B` for every `n` and all
`A, B : Matrix (Fin n) (Fin n) ℤ` (`MM-rewritten-updated.tex:1549–1550`). -/
theorem ScaledIntBilinearScheme.mulMat_eq {v r n : ℕ} (S : ScaledIntBilinearScheme v r)
    (hv : 2 ≤ v) (A B : Matrix (Fin n) (Fin n) ℤ) :
    S.mulMat hv A B = A * B := by
  ext i k
  simp only [mulMat, Matrix.of_apply, S.mulPow_eq, padIntMatrix_mul]

/-- Every intermediate division in the execution of `S.mulMat hv A B` has zero remainder. -/
theorem ScaledIntBilinearScheme.mulMat_allDivisionsExact {v r n : ℕ}
    (S : ScaledIntBilinearScheme v r) (A B : Matrix (Fin n) (Fin n) ℤ) :
    S.AllDivisionsExact (Nat.log v n + 1)
      (padIntMatrix (v ^ (Nat.log v n + 1)) A)
      (padIntMatrix (v ^ (Nat.log v n + 1)) B) :=
  S.allDivisionsExact_mulPow _ _ _

/-- Total number of integer arithmetic operations (integer multiplications, additions, and exact
divisions by `Δ`) performed by `S.mulPow j` (`MM-rewritten-updated.tex:1545–1548`):
* `opsPow 0 = 1` (one scalar multiplication `A_{0,0} · B_{0,0}`);
* `opsPow (j + 1) = r · opsPow j + (6 r + 1) · (v^{j+1})^2`, charging `2 r · 2 v^2 · (v^j)^2 =
  4 r (v^{j+1})^2` operations to form the `2 r` encoded `v^j × v^j` blocks (`v^2` multiplications
  and `v^2` additions per entry), `r · opsPow j` operations for the `r` recursive calls, and
  `(2 r + 1) · (v^{j+1})^2` operations to decode and divide each of the `(v^{j+1})^2` outputs by
  `Δ`. -/
def ScaledIntBilinearScheme.opsPow {v r : ℕ} (_S : ScaledIntBilinearScheme v r) : ℕ → ℕ
  | 0 => 1
  | j + 1 => r * _S.opsPow j + (6 * r + 1) * (v ^ (j + 1)) ^ 2

/-- Total number of integer arithmetic operations performed by `S.mulMat` on `n × n` matrices,
including padding to side `v^{⌊log_v n⌋ + 1}` (`MM-rewritten-updated.tex:1547–1550`). -/
def ScaledIntBilinearScheme.opsMat {v r : ℕ} (S : ScaledIntBilinearScheme v r) (n : ℕ) : ℕ :=
  S.opsPow (Nat.log v n + 1)

/-- Solving the Strassen-style recurrence `T(j + 1) ≤ r T(j) + a (v^{j+1})^2 + b` when `v ≥ 2`,
`τ > 2`, and `r < v^τ` yields `T(j) ≤ C (v^τ)^j` (`MM-rewritten-updated.tex:1547–1549`). -/
private theorem solve_block_recurrence {v r a b : ℕ} {τ : ℝ}
    (hv : 2 ≤ v) (hτ2 : 2 < τ) (hrv : (r : ℝ) < (v : ℝ) ^ τ)
    {T : ℕ → ℕ} (hstep : ∀ j, T (j + 1) ≤ r * T j + a * (v ^ (j + 1)) ^ 2 + b) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, (T j : ℝ) ≤ C * ((v : ℝ) ^ τ) ^ j := by
  have hv1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  set R : ℝ := (v : ℝ) ^ τ
  have hv2R : (v : ℝ) ^ 2 ≤ R := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hv1.le (by push_cast; linarith)
  have hR1 : 1 ≤ R := le_trans (by nlinarith) hv2R
  have hR_pos : 0 < R := by linarith
  have hgap : 0 < R - (r : ℝ) := by linarith
  let C : ℝ := (((a + b : ℕ) : ℝ) * R) / (R - (r : ℝ)) + ((T 0 : ℝ) + 1)
  have hC_pos : 0 < C := by
    have : 0 ≤ (((a + b : ℕ) : ℝ) * R) / (R - (r : ℝ)) := by positivity
    have : 0 ≤ (T 0 : ℝ) := by positivity
    dsimp only [C]; linarith
  have hCR : ((a + b : ℕ) : ℝ) * R ≤ C * (R - (r : ℝ)) := by
    dsimp only [C]
    rw [add_mul, div_mul_cancel₀ _ hgap.ne']
    have : 0 ≤ ((T 0 : ℝ) + 1) * (R - (r : ℝ)) := by positivity
    linarith
  refine ⟨C, hC_pos, fun j ↦ ?_⟩
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    have : 0 ≤ (((a + b : ℕ) : ℝ) * R) / (R - (r : ℝ)) := by positivity
    dsimp only [C]; linarith
  | succ j ih =>
    have hst : (T (j + 1) : ℝ) ≤
        (r : ℝ) * (T j : ℝ) + (a : ℝ) * (((v ^ (j + 1) : ℕ) : ℝ) ^ 2) + (b : ℝ) := by
      exact_mod_cast hstep j
    have hvpow : (((v ^ (j + 1) : ℕ) : ℝ) ^ 2) ≤ R ^ (j + 1) := by
      push_cast
      rw [show ((v : ℝ) ^ (j + 1)) ^ 2 = ((v : ℝ) ^ 2) ^ (j + 1) by ring]
      exact pow_le_pow_left₀ (by positivity) hv2R (j + 1)
    have h1pow : (1 : ℝ) ≤ R ^ (j + 1) := one_le_pow₀ hR1
    have hmul1 : (r : ℝ) * (T j : ℝ) ≤ (r : ℝ) * (C * R ^ j) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hmul2 : (a : ℝ) * (((v ^ (j + 1) : ℕ) : ℝ) ^ 2) ≤ (a : ℝ) * R ^ (j + 1) :=
      mul_le_mul_of_nonneg_left hvpow (by positivity)
    have hmul3 : (b : ℝ) ≤ (b : ℝ) * R ^ (j + 1) := by
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      nlinarith
    have hcomb : (r : ℝ) * (C * R ^ j) + ((a : ℝ) + (b : ℝ)) * R ^ (j + 1) ≤ C * R ^ (j + 1) := by
      have hm := mul_le_mul_of_nonneg_right hCR (pow_nonneg hR_pos.le j)
      push_cast at hm
      rw [pow_succ']
      linarith
    linarith

/-- Padding bound: `T (⌊log_v n⌋ + 1) ≤ C · v^τ · n^τ` for all `n ≥ 1` whenever
`T j ≤ C · (v^τ)^j` (`MM-rewritten-updated.tex:1549–1550`). -/
private theorem pad_recurrence_bound {v n : ℕ} {τ C : ℝ}
    (hv : 2 ≤ v) (hn : 1 ≤ n) (hτ0 : 0 ≤ τ) (hC : 0 < C)
    {x : ℝ} (hx : x ≤ C * ((v : ℝ) ^ τ) ^ (Nat.log v n + 1)) :
    x ≤ (C * (v : ℝ) ^ τ) * (n : ℝ) ^ τ := by
  set j := Nat.log v n + 1
  have hjn : v ^ j ≤ v * n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left v (Nat.pow_log_le_self v (by omega))
  have hRj : ((v : ℝ) ^ τ) ^ j = ((v ^ j : ℕ) : ℝ) ^ τ := by
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)]
    push_cast; rfl
  have hle : ((v ^ j : ℕ) : ℝ) ^ τ ≤ ((v * n : ℕ) : ℝ) ^ τ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hjn) hτ0
  have hvn : ((v * n : ℕ) : ℝ) ^ τ = (v : ℝ) ^ τ * (n : ℝ) ^ τ := by
    push_cast; exact Real.mul_rpow (by positivity) (by positivity)
  calc x ≤ C * ((v : ℝ) ^ τ) ^ j := hx
    _ = C * ((v ^ j : ℕ) : ℝ) ^ τ := by rw [hRj]
    _ ≤ C * ((v * n : ℕ) : ℝ) ^ τ := mul_le_mul_of_nonneg_left hle hC.le
    _ = (C * (v : ℝ) ^ τ) * (n : ℝ) ^ τ := by rw [hvn]; ring

/-- Asymptotic operation bound `S.opsMat n ≤ C · n^τ` for all `n ≥ 1` whenever `v ≥ 2`, `τ > 2`,
and `r < v^τ` (`MM-rewritten-updated.tex:1547–1550`). -/
theorem ScaledIntBilinearScheme.opsMat_bound {v r : ℕ} (S : ScaledIntBilinearScheme v r)
    {τ : ℝ} (hv : 2 ≤ v) (hτ2 : 2 < τ) (hrv : (r : ℝ) < (v : ℝ) ^ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (S.opsMat n : ℝ) ≤ C * (n : ℝ) ^ τ := by
  obtain ⟨C₀, hC₀, hpow⟩ := solve_block_recurrence (a := 6 * r + 1) (b := 0) hv hτ2 hrv
    (T := S.opsPow) (fun j ↦ by simp [opsPow])
  refine ⟨C₀ * (v : ℝ) ^ τ, mul_pos hC₀ (Real.rpow_pos_of_pos (by positivity) τ), fun n hn ↦ ?_⟩
  exact pad_recurrence_bound hv hn (by linarith) hC₀ (hpow (Nat.log v n + 1))

/-! ### Verified Exact-Division Integer Arithmetic Circuits via `Cslib.Circuits` -/

/-- Elementary operations of exact-division integer arithmetic
(`MM-rewritten-updated.tex:93,1530–1551`): binary integer addition, binary integer multiplication,
nullary integer constants, and unary exact integer division by a fixed positive integer `d`. -/
inductive IntExactArithOp : Type
  /-- Binary integer addition `(a, b) ↦ a + b`. -/
  | add
  /-- Binary integer multiplication `(a, b) ↦ a * b`. -/
  | mul
  /-- Nullary integer constant `c ∈ ℤ`. -/
  | const (c : ℤ)
  /-- Unary exact integer division `a ↦ a / d`, defined only when `d ≥ 1` and `(d : ℤ) ∣ a`. -/
  | exactDiv (d : ℕ)
  deriving DecidableEq

/-- Gate arity of each operation in `IntExactArithOp`. -/
abbrev IntExactArithOp.arity : IntExactArithOp → ℕ
  | .add => 2
  | .mul => 2
  | .const _ => 0
  | .exactDiv _ => 1

/-- `Cslib.Circuits.Signature` for exact-division integer arithmetic circuits. -/
abbrev intExactArithSignature : Signature.{0} where
  Op := IntExactArithOp
  Arity := IntExactArithOp.arity

/-- Strict partial interpretation of `intExactArithSignature` in `Option ℤ`: `.exactDiv d` returns
`some (a / d)` if and only if `1 ≤ d` and `(d : ℤ) ∣ a`, and fails to `none` on any division by zero
or non-exact division; any `none` propagates strictly through downstream gates. -/
def intExactArithInterpretation : Interpretation intExactArithSignature (Option ℤ)
  | .add, x => (x 0).bind fun a ↦ (x 1).map (a + ·)
  | .mul, x => (x 0).bind fun a ↦ (x 1).map (a * ·)
  | .const c, _ => some c
  | .exactDiv d, x => (x 0).bind fun a ↦
      if 1 ≤ d ∧ (d : ℤ) ∣ a then some (a / (d : ℤ)) else none

/-- A circuit `C : Circuit intExactArithSignature (n * n + n * n) (n * n)` computes `n × n` integer
matrix multiplication with strictly exact integer arithmetic when, on every pair of integer matrices
`A, B : Matrix (Fin n) (Fin n) ℤ`, (1) its output wires equal `some ((A * B)_{i,k})` in row-major
order, and (2) **every** internal gate of `C` evaluates to a valid integer `some z` (no gate ever
attempts a non-exact division or division by zero). -/
def ComputesIntMatMulExact {n : ℕ}
    (C : Circuit intExactArithSignature (n * n + n * n) (n * n)) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℤ,
    C.eval intExactArithInterpretation (fun i ↦ some (matrixInputs ℤ A B i)) =
      (fun t ↦ some (entry ℤ (A * B) t)) ∧
    ∀ k : Fin C.size,
      (C.program.eval intExactArithInterpretation
        (fun i ↦ some (matrixInputs ℤ A B i)) k).isSome = true

section IntCircuitSynthesis

private abbrev boxInputs {N : ℕ} (y : Fin N → ℤ) : Fin N → Option ℤ :=
  fun i ↦ some (y i)

/-- A wire in program `p` realizes `f : (Fin N → ℤ) → ℤ` as `some (f y)` on all integer inputs. -/
private def WireRealizes {N g : ℕ} (p : Program intExactArithSignature N g)
    (f : (Fin N → ℤ) → ℤ) : Prop :=
  ∃ w : Wire N g, ∀ y : Fin N → ℤ,
    p.trace intExactArithInterpretation (boxInputs y) w = some (f y)

/-- All internal gates of `p` evaluate to `some _` (zero remainder at every `.exactDiv` gate) on
all integer inputs. -/
private def AllGatesValid {N g : ℕ} (p : Program intExactArithSignature N g) : Prop :=
  ∀ (y : Fin N → ℤ) (k : Fin g),
    (p.eval intExactArithInterpretation (boxInputs y) k).isSome = true

/-- Exact-division integer circuit synthesis certificate: extends any all-gates-valid program
realizing `s` by at most `cost` gates to an all-gates-valid program preserving all previously
realized functions and also realizing `t`. -/
private def IntSynth {N : ℕ} (s t : Set ((Fin N → ℤ) → ℤ)) (cost : ℕ) : Prop :=
  ∀ (g₁ : ℕ) (p : Program intExactArithSignature N g₁),
    AllGatesValid p → (∀ f ∈ s, WireRealizes p f) →
    ∃ (g₂ : ℕ) (q : Program intExactArithSignature N g₂),
      g₂ ≤ g₁ + cost ∧ AllGatesValid q ∧
      (∀ f, WireRealizes p f → WireRealizes q f) ∧ (∀ f ∈ t, WireRealizes q f)

private def intInputSet (N : ℕ) : Set ((Fin N → ℤ) → ℤ) :=
  Set.range fun i : Fin N ↦ fun y : Fin N → ℤ ↦ y i

private theorem IntSynth.of_subset {N : ℕ} {s t : Set ((Fin N → ℤ) → ℤ)} (h : t ⊆ s) :
    IntSynth s t 0 := fun g₁ p hv hp ↦
  ⟨g₁, p, le_rfl, hv, fun _ hf ↦ hf, fun f hf ↦ hp f (h hf)⟩

private theorem IntSynth.of_mem {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} {f : (Fin N → ℤ) → ℤ}
    (hf : f ∈ s) : IntSynth s {f} 0 :=
  IntSynth.of_subset (Set.singleton_subset_iff.mpr hf)

private theorem IntSynth.mono {N a b : ℕ} {s s' t t' : Set ((Fin N → ℤ) → ℤ)}
    (h : IntSynth s t a) (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b) : IntSynth s' t' b := by
  intro g₁ p hv hp
  obtain ⟨g₂, q, hq, hvq, hkeep, hout⟩ := h g₁ p hv (fun f hf ↦ hp f (hs hf))
  exact ⟨g₂, q, by omega, hvq, hkeep, fun f hf ↦ hout f (ht hf)⟩

private theorem IntSynth.comp {N a b : ℕ} {s t u : Set ((Fin N → ℤ) → ℤ)}
    (h₁ : IntSynth s t a) (h₂ : IntSynth (s ∪ t) u b) : IntSynth s (t ∪ u) (a + b) := by
  intro g₁ p hv hp
  obtain ⟨g₂, q, hq, hvq, hpq, ht⟩ := h₁ g₁ p hv hp
  have hst : ∀ f ∈ s ∪ t, WireRealizes q f := by
    rintro f (hf | hf)
    · exact hpq f (hp f hf)
    · exact ht f hf
  obtain ⟨g₃, q', hq', hvq', hqq', hu⟩ := h₂ g₂ q hvq hst
  refine ⟨g₃, q', by omega, hvq', fun f hf ↦ hqq' f (hpq f hf), ?_⟩
  rintro f (hf | hf)
  · exact hqq' f (ht f hf)
  · exact hu f hf

private theorem IntSynth.trans {N a b : ℕ} {s t u : Set ((Fin N → ℤ) → ℤ)}
    (h₁ : IntSynth s t a) (h₂ : IntSynth (s ∪ t) u b) : IntSynth s u (a + b) :=
  (h₁.comp h₂).mono Set.Subset.rfl Set.subset_union_right le_rfl

private theorem IntSynth.union {N a b : ℕ} {s t u : Set ((Fin N → ℤ) → ℤ)}
    (h₁ : IntSynth s t a) (h₂ : IntSynth s u b) : IntSynth s (t ∪ u) (a + b) :=
  h₁.comp (h₂.mono Set.subset_union_left Set.Subset.rfl le_rfl)

/-- Add a single verified gate whose output equals `some (out y)` for all integer inputs `y`. -/
private theorem IntSynth.gate {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} (op : IntExactArithOp)
    (args : Fin op.arity → (Fin N → ℤ) → ℤ) (hargs : ∀ i, args i ∈ s)
    (out : (Fin N → ℤ) → ℤ)
    (hout : ∀ y : Fin N → ℤ,
      intExactArithInterpretation op (fun i ↦ some (args i y)) = some (out y)) :
    IntSynth s {out} 1 := by
  intro g₁ p hv hp
  choose wires hw using fun i ↦ hp (args i) (hargs i)
  let line : Line intExactArithSignature N g₁ := ⟨op, wires⟩
  have hlast : ∀ y : Fin N → ℤ,
      (p.gate line).eval intExactArithInterpretation (boxInputs y) (Fin.last g₁) =
        some (out y) := fun y ↦ by
    rw [Program.eval_gate_last]
    change intExactArithInterpretation op
      (fun i ↦ p.trace intExactArithInterpretation (boxInputs y) (wires i)) = some (out y)
    simp only [hw, hout]
  refine ⟨g₁ + 1, p.gate line, le_rfl, ?_, ?_, ?_⟩
  · intro y k
    refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
    · simp [hlast y]
    · simp [Program.eval_gate_castSucc, hv y k₀]
  · rintro f ⟨w, hw'⟩
    exact ⟨w.castSucc, fun y ↦ (Program.trace_gate_castSucc _ _ _ _ _).trans (hw' y)⟩
  · rintro _ rfl
    exact ⟨.gate (Fin.last g₁), fun y ↦ hlast y⟩

private theorem IntSynth.const {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} (c : ℤ) :
    IntSynth s {fun _ ↦ c} 1 :=
  IntSynth.gate (.const c) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun _ ↦ c) fun _ ↦ rfl

private theorem IntSynth.add {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} {f g : (Fin N → ℤ) → ℤ}
    (hf : f ∈ s) (hg : g ∈ s) : IntSynth s {fun y ↦ f y + g y} 1 :=
  IntSynth.gate .add ![f, g] (fun i ↦ by fin_cases i <;> assumption) (fun y ↦ f y + g y)
    fun _ ↦ rfl

private theorem IntSynth.mul {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} {f g : (Fin N → ℤ) → ℤ}
    (hf : f ∈ s) (hg : g ∈ s) : IntSynth s {fun y ↦ f y * g y} 1 :=
  IntSynth.gate .mul ![f, g] (fun i ↦ by fin_cases i <;> assumption) (fun y ↦ f y * g y)
    fun _ ↦ rfl

private theorem IntSynth.const_mul {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} (c : ℤ)
    {f : (Fin N → ℤ) → ℤ} (hf : f ∈ s) : IntSynth s {fun y ↦ c * f y} 2 :=
  (IntSynth.const (s := s) c).trans <|
    IntSynth.mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hf)

private theorem IntSynth.exactDiv {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)} (d : ℕ) (hd : 1 ≤ d)
    {f : (Fin N → ℤ) → ℤ} (hf : f ∈ s) (hdvd : ∀ y : Fin N → ℤ, (d : ℤ) ∣ f y) :
    IntSynth s {fun y ↦ f y / (d : ℤ)} 1 :=
  IntSynth.gate (.exactDiv d) ![f] (fun i ↦ by fin_cases i; exact hf)
    (fun y ↦ f y / (d : ℤ)) fun y ↦ by
      simp [intExactArithInterpretation, hd, hdvd y]

private theorem IntSynth.biUnion {ι : Type*} {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)}
    (indices : Finset ι) (targets : ι → Set ((Fin N → ℤ) → ℤ)) (cost : ι → ℕ)
    (h : ∀ i ∈ indices, IntSynth s (targets i) (cost i)) :
    IntSynth s (⋃ i ∈ indices, targets i) (∑ i ∈ indices, cost i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact IntSynth.of_subset (by simp)
  | @insert i indices hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (mem_insert_self i indices)).union
        (ih fun j hj ↦ h j (mem_insert_of_mem hj))

private theorem IntSynth.iUnion {ι : Type*} [Fintype ι] {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)}
    (targets : ι → Set ((Fin N → ℤ) → ℤ)) (cost : ι → ℕ)
    (h : ∀ i, IntSynth s (targets i) (cost i)) :
    IntSynth s (⋃ i, targets i) (∑ i, cost i) := by
  simpa using IntSynth.biUnion univ targets cost fun i _ ↦ h i

private theorem IntSynth.family {ι : Type*} [Fintype ι] {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)}
    (f : ι → (Fin N → ℤ) → ℤ) (cost : ι → ℕ)
    (h : ∀ i, IntSynth s {f i} (cost i)) :
    IntSynth s (Set.range f) (∑ i, cost i) := by
  simpa using IntSynth.iUnion (fun i ↦ {f i}) cost h

private theorem IntSynth.sum {ι : Type*} {N : ℕ} {s : Set ((Fin N → ℤ) → ℤ)}
    (indices : Finset ι) (summand : ι → (Fin N → ℤ) → ℤ) (cost : ι → ℕ)
    (hzero : (fun _ : Fin N → ℤ ↦ (0 : ℤ)) ∈ s)
    (h : ∀ i ∈ indices, IntSynth s {summand i} (cost i)) :
    IntSynth s {fun y ↦ ∑ i ∈ indices, summand i y} (∑ i ∈ indices, (cost i + 1)) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simpa using IntSynth.of_mem hzero
  | @insert i indices hi ih =>
    have hrest := ih fun j hj ↦ h j (mem_insert_of_mem hj)
    have hi' : IntSynth (s ∪ {fun y ↦ ∑ j ∈ indices, summand j y}) {summand i} (cost i) :=
      (h i (mem_insert_self i indices)).mono Set.subset_union_left Set.Subset.rfl le_rfl
    have hboth := hrest.comp hi'
    have hadd : IntSynth
        (s ∪ ({fun y ↦ ∑ j ∈ indices, summand j y} ∪ {summand i}))
        {fun y ↦ summand i y + ∑ j ∈ indices, summand j y} 1 :=
      IntSynth.add (Set.mem_union_right _ (Set.mem_union_right _ rfl))
        (Set.mem_union_right _ (Set.mem_union_left _ rfl))
    refine (hboth.trans hadd).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) ?_
    · funext y; rw [Finset.sum_insert hi]
    · rw [Finset.sum_insert hi]; omega

/-- Insert an existing all-gates-valid exact-division integer circuit by wiring its inputs to
available integer functions, preserving strict validity of every internal gate. -/
private theorem IntSynth.circuit {N M P : ℕ} {s : Set ((Fin N → ℤ) → ℤ)}
    (c : Circuit intExactArithSignature M P)
    (out : Fin P → (Fin M → ℤ) → ℤ)
    (hc_out : ∀ z : Fin M → ℤ,
      c.eval intExactArithInterpretation (boxInputs z) = fun j ↦ some (out j z))
    (hc_valid : ∀ (z : Fin M → ℤ) (k : Fin c.size),
      (c.program.eval intExactArithInterpretation (boxInputs z) k).isSome = true)
    (g : Fin M → (Fin N → ℤ) → ℤ) (hg : ∀ i, g i ∈ s) :
    IntSynth s (Set.range fun j y ↦ out j (fun i ↦ g i y)) c.size := by
  intro g₁ p hv hp
  choose wires hw using fun i ↦ hp (g i) (hg i)
  have hfeed : ∀ y : Fin N → ℤ,
      (fun i ↦ p.trace intExactArithInterpretation (boxInputs y) (wires i)) =
        boxInputs (fun i ↦ g i y) :=
    fun y ↦ funext fun i ↦ hw i y
  refine ⟨g₁ + c.size, p.append wires c.program, le_rfl, ?_, ?_, ?_⟩
  · intro y k
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
    · change ((p.append wires c.program).trace intExactArithInterpretation (boxInputs y)
        ((Wire.gate k₁).castAdd c.size)).isSome = true
      rw [Program.trace_append_castAdd]
      exact hv y k₁
    · change ((p.append wires c.program).trace intExactArithInterpretation (boxInputs y)
        (Program.appendedWire wires (.gate k₂))).isSome = true
      rw [Program.trace_append_appendedWire, hfeed y]
      exact hc_valid (fun i ↦ g i y) k₂
  · rintro f ⟨w, hw'⟩
    exact ⟨w.castAdd c.size, fun y ↦
      (Program.trace_append_castAdd p wires intExactArithInterpretation (boxInputs y) c.program
        w).trans (hw' y)⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨Program.appendedWire wires (c.outputs j), fun y ↦ ?_⟩
    rw [Program.trace_append_appendedWire, hfeed y]
    exact congrFun (hc_out (fun i ↦ g i y)) j

/-- Turn an `IntSynth` certificate from `intInputSet N` into a concrete `Circuit`. -/
private theorem IntSynth.to_circuit {N M cost : ℕ} {F : Fin M → (Fin N → ℤ) → ℤ}
    (h : IntSynth (intInputSet N) (Set.range F) cost) :
    ∃ C : Circuit intExactArithSignature N M,
      C.size ≤ cost ∧
      (∀ y : Fin N → ℤ, C.eval intExactArithInterpretation (boxInputs y) = fun t ↦ some (F t y)) ∧
      (∀ (y : Fin N → ℤ) (k : Fin C.size),
        (C.program.eval intExactArithInterpretation (boxInputs y) k).isSome = true) := by
  have hvalid0 : AllGatesValid (Program.empty : Program intExactArithSignature N 0) :=
    fun _ k ↦ Fin.elim0 k
  have hin0 : ∀ f ∈ intInputSet N,
      WireRealizes (Program.empty : Program intExactArithSignature N 0) f := by
    rintro _ ⟨i, rfl⟩
    exact ⟨.input i, fun _ ↦ rfl⟩
  obtain ⟨g, q, hcost, hvq, _, hout⟩ := h 0 .empty hvalid0 hin0
  choose outWires houtW using fun t : Fin M ↦ hout (F t) ⟨t, rfl⟩
  exact ⟨⟨q, outWires⟩, by simpa using hcost, fun y ↦ funext fun t ↦ houtW t y, hvq⟩

private def leftIntMat {n : ℕ} (y : Fin (n * n + n * n) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ y (Fin.castAdd (n * n) (finProdFinEquiv (i, j)))

private def rightIntMat {n : ℕ} (y : Fin (n * n + n * n) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ y (Fin.natAdd (n * n) (finProdFinEquiv (i, j)))

private def intMatMulFun (n : ℕ) (t : Fin (n * n)) (y : Fin (n * n + n * n) → ℤ) : ℤ :=
  entry ℤ (leftIntMat y * rightIntMat y) t

private theorem leftIntMat_matrixInputs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    leftIntMat (matrixInputs ℤ A B) = A := by
  ext i j
  simp only [leftIntMat, Matrix.of_apply, matrixInputs, Fin.append_left, entry,
    Equiv.symm_apply_apply]

private theorem rightIntMat_matrixInputs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    rightIntMat (matrixInputs ℤ A B) = B := by
  ext i j
  simp only [rightIntMat, Matrix.of_apply, matrixInputs, Fin.append_right, entry,
    Equiv.symm_apply_apply]

private theorem leftIntMat_mem_inputs {n : ℕ} (i j : Fin n) :
    (fun y : Fin (n * n + n * n) → ℤ ↦ leftIntMat y i j) ∈ intInputSet (n * n + n * n) :=
  ⟨Fin.castAdd (n * n) (finProdFinEquiv (i, j)), rfl⟩

private theorem rightIntMat_mem_inputs {n : ℕ} (i j : Fin n) :
    (fun y : Fin (n * n + n * n) → ℤ ↦ rightIntMat y i j) ∈ intInputSet (n * n + n * n) :=
  ⟨Fin.natAdd (n * n) (finProdFinEquiv (i, j)), rfl⟩

private def HasIntExactCircuit (n s : ℕ) : Prop :=
  ∃ C : Circuit intExactArithSignature (n * n + n * n) (n * n),
    ComputesIntMatMulExact C ∧ C.size ≤ s

private theorem hasIntExactCircuit_of_synth {n cost : ℕ}
    (h : IntSynth (intInputSet (n * n + n * n)) (Set.range (intMatMulFun n)) cost) :
    HasIntExactCircuit n cost := by
  obtain ⟨C, hsize, heval, hvalid⟩ := h.to_circuit
  refine ⟨C, fun A B ↦ ⟨?_, hvalid (matrixInputs ℤ A B)⟩, hsize⟩
  rw [heval (matrixInputs ℤ A B)]
  funext t
  simp [intMatMulFun, leftIntMat_matrixInputs, rightIntMat_matrixInputs]

private theorem HasIntExactCircuit.congr {n n' s : ℕ} (h : n = n')
    (hC : HasIntExactCircuit n s) : HasIntExactCircuit n' s :=
  h ▸ hC

private theorem computesIntMatMulExact_on_vec {n : ℕ}
    {C : Circuit intExactArithSignature (n * n + n * n) (n * n)}
    (hC : ComputesIntMatMulExact C) (z : Fin (n * n + n * n) → ℤ) :
    C.eval intExactArithInterpretation (boxInputs z) = (fun t ↦ some (intMatMulFun n t z)) ∧
      ∀ k : Fin C.size,
        (C.program.eval intExactArithInterpretation (boxInputs z) k).isSome = true := by
  have hz : matrixInputs ℤ (leftIntMat z) (rightIntMat z) = z := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [matrixInputs, Fin.append_left, entry, leftIntMat, Matrix.of_apply,
        Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [matrixInputs, Fin.append_right, entry, rightIntMat, Matrix.of_apply,
        Prod.mk.eta, Equiv.apply_symm_apply]
  simpa [intMatMulFun, hz] using hC (leftIntMat z) (rightIntMat z)

/-- Base case `1 × 1` integer matrix multiplication uses a single `.mul` gate (`size ≤ 1`). -/
private theorem hasIntExactCircuit_one : HasIntExactCircuit 1 1 := by
  refine hasIntExactCircuit_of_synth ?_
  have h1 := IntSynth.mul (s := intInputSet (1 * 1 + 1 * 1))
    (leftIntMat_mem_inputs 0 0) (rightIntMat_mem_inputs 0 0)
  refine h1.mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨t, rfl⟩
  rw [Set.mem_singleton_iff]
  funext y
  have ht : finProdFinEquiv.symm t = ((0 : Fin 1), (0 : Fin 1)) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp [intMatMulFun, entry, ht, Matrix.mul_apply]

/-- Recursive block-step for exact-division integer circuits (`MM-rewritten-updated.tex:1536–1548`):
extends an `m × m` circuit of size `s` to a `(v m) × (v m)` circuit of size at most
`r s + (9 r + 1) (v m)^2 + 1`, with every `.exactDiv S.denom` gate proved exact via
`S.denom_dvd_block`. -/
private theorem hasIntExactCircuit_step {v r m s : ℕ} (S : ScaledIntBilinearScheme v r)
    (hm : HasIntExactCircuit m s) :
    HasIntExactCircuit (v * m) (r * s + (9 * r + 1) * (v * m) ^ 2 + 1) := by
  obtain ⟨C, hC, hs⟩ := hm
  refine hasIntExactCircuit_of_synth (n := v * m) ?_
  let N := v * m * (v * m) + v * m * (v * m)
  let zeroFn : (Fin N → ℤ) → ℤ := fun _ ↦ 0
  let encIn : Fin r → Fin (m * m + m * m) → (Fin N → ℤ) → ℤ := fun ν i y ↦
    matrixInputs ℤ (S.encodeLeft ν (leftIntMat y)) (S.encodeRight ν (rightIntMat y)) i
  let blkProd : Fin r → Fin (m * m) → (Fin N → ℤ) → ℤ := fun ν t y ↦
    entry ℤ (S.encodeLeft ν (leftIntMat y) * S.encodeRight ν (rightIntMat y)) t
  let s₀ := intInputSet N
  let s₁ : Set ((Fin N → ℤ) → ℤ) := {zeroFn}
  let s₂ := Set.range fun p : Fin r × Fin (m * m + m * m) ↦ encIn p.1 p.2
  let s₃ := ⋃ ν : Fin r, Set.range (blkProd ν)
  have S₀ : IntSynth s₀ s₁ 1 := IntSynth.const 0
  have S₁ : IntSynth (s₀ ∪ s₁) s₂
      (∑ _p : Fin r × Fin (m * m + m * m), ∑ _q : Fin v × Fin v, (2 + 1)) := by
    refine IntSynth.family _ _ fun ⟨ν, idx⟩ ↦ ?_
    have h0 : zeroFn ∈ s₀ ∪ s₁ := Set.mem_union_right _ rfl
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
    · have hsum := IntSynth.sum (univ : Finset (Fin v × Fin v))
        (fun p y ↦ S.encL ν p *
          leftIntMat y (finProdFinEquiv (p.1, (finProdFinEquiv.symm i).1))
            (finProdFinEquiv (p.2, (finProdFinEquiv.symm i).2)))
        (fun _ ↦ 2) h0 fun p _ ↦
          IntSynth.const_mul (S.encL ν p) (Set.mem_union_left _ (leftIntMat_mem_inputs _ _))
      refine hsum.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext y
      simp only [encIn, matrixInputs, Fin.append_left, entry, ScaledIntBilinearScheme.encodeLeft,
        Matrix.of_apply]
    · have hsum := IntSynth.sum (univ : Finset (Fin v × Fin v))
        (fun q y ↦ S.encR ν q *
          rightIntMat y (finProdFinEquiv (q.1, (finProdFinEquiv.symm i).1))
            (finProdFinEquiv (q.2, (finProdFinEquiv.symm i).2)))
        (fun _ ↦ 2) h0 fun q _ ↦
          IntSynth.const_mul (S.encR ν q) (Set.mem_union_left _ (rightIntMat_mem_inputs _ _))
      refine hsum.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext y
      simp only [encIn, matrixInputs, Fin.append_right, entry, ScaledIntBilinearScheme.encodeRight,
        Matrix.of_apply]
  have S₂ : IntSynth (s₀ ∪ (s₁ ∪ s₂)) s₃ (∑ _ν : Fin r, C.size) := by
    refine IntSynth.iUnion _ _ fun ν ↦ ?_
    have hc := IntSynth.circuit (s := s₀ ∪ (s₁ ∪ s₂)) C (intMatMulFun m)
      (fun z ↦ (computesIntMatMulExact_on_vec hC z).1)
      (fun z ↦ (computesIntMatMulExact_on_vec hC z).2)
      (encIn ν) (fun i ↦ Or.inr (Or.inr ⟨(ν, i), rfl⟩))
    refine hc.mono Set.Subset.rfl (le_of_eq ?_) le_rfl
    ext f; simp only [Set.mem_range]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm.trans (funext fun y ↦ ?_) |>.symm⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, ht.symm.trans (funext fun y ↦ ?_) |>.symm⟩⟩ <;>
    · simp only [intMatMulFun, blkProd]
      have hfn : (fun i ↦ encIn ν i y) =
          matrixInputs ℤ (S.encodeLeft ν (leftIntMat y)) (S.encodeRight ν (rightIntMat y)) := rfl
      rw [hfn, leftIntMat_matrixInputs, rightIntMat_matrixInputs]
  have S₃ : IntSynth (s₀ ∪ (s₁ ∪ s₂ ∪ s₃)) (Set.range (intMatMulFun (v * m)))
      (∑ _t : Fin (v * m * (v * m)), ((∑ _ν : Fin r, (2 + 1)) + 1)) := by
    refine IntSynth.family _ _ fun t ↦ ?_
    let row := finProdFinEquiv.symm (finProdFinEquiv.symm t).1
    let col := finProdFinEquiv.symm (finProdFinEquiv.symm t).2
    let subIdx : Fin (m * m) := finProdFinEquiv (row.2, col.2)
    let numFn : (Fin N → ℤ) → ℤ := fun y ↦
      ∑ ν : Fin r, S.dec (row.1, col.1) ν * blkProd ν subIdx y
    have h0 : zeroFn ∈ s₀ ∪ (s₁ ∪ s₂ ∪ s₃) := Or.inr (Or.inl (Or.inl rfl))
    have hbp : ∀ ν, blkProd ν subIdx ∈ s₀ ∪ (s₁ ∪ s₂ ∪ s₃) := fun ν ↦
      Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨ν, subIdx, rfl⟩))
    have hnum : IntSynth (s₀ ∪ (s₁ ∪ s₂ ∪ s₃)) {numFn} (∑ _ν : Fin r, (2 + 1)) :=
      IntSynth.sum (univ : Finset (Fin r))
        (fun ν y ↦ S.dec (row.1, col.1) ν * blkProd ν subIdx y) (fun _ ↦ 2) h0
        fun ν _ ↦ IntSynth.const_mul (S.dec (row.1, col.1) ν) (hbp ν)
    have hdvd : ∀ y : Fin N → ℤ, (S.denom : ℤ) ∣ numFn y := fun y ↦ by
      simpa only [numFn, blkProd, entry, subIdx, Equiv.symm_apply_apply] using
        S.denom_dvd_block (leftIntMat y) (rightIntMat y) row.1 col.1 row.2 col.2
    have hdiv := hnum.trans <|
      IntSynth.exactDiv S.denom S.denom_pos (Set.mem_union_right _ rfl) hdvd
    refine hdiv.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
    funext y
    simp only [numFn, blkProd, entry, subIdx, Equiv.symm_apply_apply, intMatMulFun]
    have hrow : finProdFinEquiv row = (finProdFinEquiv.symm t).1 :=
      finProdFinEquiv.apply_symm_apply _
    have hcol : finProdFinEquiv col = (finProdFinEquiv.symm t).2 :=
      finProdFinEquiv.apply_symm_apply _
    rw [S.block_ediv_eq (leftIntMat y) (rightIntMat y) row.1 col.1 row.2 col.2,
      Prod.mk.eta, Prod.mk.eta, hrow, hcol]
  refine (((S₀.comp S₁).comp S₂).comp S₃).mono Set.Subset.rfl Set.subset_union_right ?_
  simp only [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hmul : r * C.size ≤ r * s := Nat.mul_le_mul_left r hs
  nlinarith

/-- Zero-padding an `N × N` exact-division integer circuit down to `n × n` (`n ≤ N`) adds one
constant-zero gate (`MM-rewritten-updated.tex:1549–1550`). -/
private theorem hasIntExactCircuit_pad {n N s : ℕ} (hnN : n ≤ N)
    (hN : HasIntExactCircuit N s) : HasIntExactCircuit n (s + 1) := by
  obtain ⟨C, hC, hs⟩ := hN
  refine hasIntExactCircuit_of_synth (n := n) ?_
  let zeroFn : (Fin (n * n + n * n) → ℤ) → ℤ := fun _ ↦ 0
  let g : Fin (N * N + N * N) → (Fin (n * n + n * n) → ℤ) → ℤ := fun i y ↦
    matrixInputs ℤ (padIntMatrix N (leftIntMat y)) (padIntMatrix N (rightIntMat y)) i
  have hg : ∀ i, g i ∈ intInputSet (n * n + n * n) ∪ {zeroFn} := fun i ↦ by
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · by_cases h : (finProdFinEquiv.symm a).1.val < n ∧ (finProdFinEquiv.symm a).2.val < n
      · refine Set.mem_union_left _ ?_
        convert leftIntMat_mem_inputs (n := n) ⟨_, h.1⟩ ⟨_, h.2⟩ using 1
        funext y
        simp only [g, matrixInputs, Fin.append_left, entry, padIntMatrix, Matrix.of_apply,
          dite_eq_left h]
      · exact Set.mem_union_right _ (funext fun y ↦ by
          simp only [g, matrixInputs, Fin.append_left, entry, padIntMatrix, Matrix.of_apply,
            dite_eq_right h, zeroFn])
    · by_cases h : (finProdFinEquiv.symm b).1.val < n ∧ (finProdFinEquiv.symm b).2.val < n
      · refine Set.mem_union_left _ ?_
        convert rightIntMat_mem_inputs (n := n) ⟨_, h.1⟩ ⟨_, h.2⟩ using 1
        funext y
        simp only [g, matrixInputs, Fin.append_right, entry, padIntMatrix, Matrix.of_apply,
          dite_eq_left h]
      · exact Set.mem_union_right _ (funext fun y ↦ by
          simp only [g, matrixInputs, Fin.append_right, entry, padIntMatrix, Matrix.of_apply,
            dite_eq_right h, zeroFn])
  have hcomp := (IntSynth.const (s := intInputSet (n * n + n * n)) 0).comp <|
    IntSynth.circuit C (intMatMulFun N)
      (fun z ↦ (computesIntMatMulExact_on_vec hC z).1)
      (fun z ↦ (computesIntMatMulExact_on_vec hC z).2) g hg
  refine hcomp.mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨t, rfl⟩
  refine Set.mem_union_right _
    ⟨finProdFinEquiv (Fin.castLE hnN (finProdFinEquiv.symm t).1,
      Fin.castLE hnN (finProdFinEquiv.symm t).2), ?_⟩
  funext y
  have hfn : (fun i ↦ g i y) =
      matrixInputs ℤ (padIntMatrix N (leftIntMat y)) (padIntMatrix N (rightIntMat y)) := rfl
  simp only [intMatMulFun, hfn, leftIntMat_matrixInputs, rightIntMat_matrixInputs, entry,
    Equiv.symm_apply_apply, padIntMatrix_mul]

end IntCircuitSynthesis

/-- Compiling a `ScaledIntBilinearScheme v r` (`v ≥ 2, τ > 2, r < v^τ`) via block recursion yields
an explicit family of exact-division integer arithmetic circuits of gate count `≤ C · n^τ` for all
`n ≥ 1`, with every intermediate gate guaranteed integer-valued and every division exact
(`MM-rewritten-updated.tex:1536–1551`). -/
theorem ScaledIntBilinearScheme.exists_exact_int_circuits {v r : ℕ}
    (S : ScaledIntBilinearScheme v r) {τ : ℝ} (hv : 2 ≤ v) (hτ2 : 2 < τ)
    (hrv : (r : ℝ) < (v : ℝ) ^ τ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ C : Circuit intExactArithSignature (n * n + n * n) (n * n),
        ComputesIntMatMulExact C ∧ (C.size : ℝ) ≤ C₀ * (n : ℝ) ^ τ := by
  let recSize : ℕ → ℕ := Nat.rec 1 fun j sj ↦ r * sj + (9 * r + 1) * (v ^ (j + 1)) ^ 2 + 1
  have hpow_circ : ∀ j : ℕ, HasIntExactCircuit (v ^ j) (recSize j) := by
    intro j
    induction j with
    | zero => exact HasIntExactCircuit.congr (pow_zero v).symm hasIntExactCircuit_one
    | succ j ih =>
      exact HasIntExactCircuit.congr (pow_succ' v j).symm (by
        simpa only [recSize, pow_succ'] using hasIntExactCircuit_step S ih)
  obtain ⟨C₁, hC₁, hbound⟩ := solve_block_recurrence (a := 9 * r + 1) (b := 1) hv hτ2 hrv
    (T := recSize) (fun _ ↦ le_rfl)
  refine ⟨C₁ * (v : ℝ) ^ τ + 1, by positivity, fun n hn ↦ ?_⟩
  set j := Nat.log v n + 1
  have hnj : n ≤ v ^ j := (Nat.lt_pow_succ_log_self (by omega) n).le
  obtain ⟨C, hC, hCs⟩ := hasIntExactCircuit_pad hnj (hpow_circ j)
  refine ⟨C, hC, ?_⟩
  have hpad : (recSize j : ℝ) ≤ (C₁ * (v : ℝ) ^ τ) * (n : ℝ) ^ τ :=
    pad_recurrence_bound hv hn (by linarith) hC₁ (hbound j)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ τ := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  calc (C.size : ℝ) ≤ (recSize j : ℝ) + 1 := by exact_mod_cast hCs
    _ ≤ (C₁ * (v : ℝ) ^ τ) * (n : ℝ) ^ τ + (n : ℝ) ^ τ := by linarith
    _ = (C₁ * (v : ℝ) ^ τ + 1) * (n : ℝ) ^ τ := by ring

/-! ### Section 1: Theorem 1.1 (`thm:main`) -/

/-- Witness bundle for the computable integer matrix multiplication algorithm at rational
`γ > 0` (`MM-rewritten-updated.tex:93–98, 1531–1550`). -/
structure IntMatMulAlgoWitness (γ : ℚ) where
  /-- Block dimension `v ≥ 2`. -/
  v : ℕ
  /-- Multiplication count `r ≥ 1`. -/
  r : ℕ
  /-- Non-trivial dimension guard `2 ≤ v`. -/
  hv : 2 ≤ v
  /-- Non-trivial rank guard `1 ≤ r`. -/
  hr : 1 ≤ r
  /-- Exponent bound `r < v^(9/4 + γ)`. -/
  hrv : (r : ℝ) < (v : ℝ) ^ ((9 : ℝ) / 4 + (γ : ℝ))
  /-- Cleared-denominator exact integer bilinear scheme for `v × v` multiplication. -/
  scheme : ScaledIntBilinearScheme v r

/-- Computable cleared-denominator integer bilinear scheme for any rational `γ > 0`
(`MM-rewritten-updated.tex:93–98, 1531–1534`). -/
def intMatMulScheme (γ : ℚ) (hγ : 0 < γ) : IntMatMulAlgoWitness γ :=
  let w := fixedMatMulIdentity ((9 : ℚ) / 4 + γ) (by linarith)
  { v := w.v
    r := w.r
    hv := w.hv
    hr := w.hr
    hrv := by simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using w.hrv
    scheme := ScaledIntBilinearScheme.ofMatMulBilinearScheme w.scheme }

/-- Explicit computable recursive integer matrix multiplication algorithm for any rational `γ > 0`
and all `n × n` integer matrices (`MM-rewritten-updated.tex:93–98, 1536–1550`). -/
def intMatMulAlgo (γ : ℚ) (hγ : 0 < γ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  let W := intMatMulScheme γ hγ
  W.scheme.mulMat W.hv A B

/-- `intMatMulAlgo γ hγ A B` computes the exact integer product `A * B`. -/
theorem intMatMulAlgo_eq (γ : ℚ) (hγ : 0 < γ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    intMatMulAlgo γ hγ A B = A * B :=
  (intMatMulScheme γ hγ).scheme.mulMat_eq (intMatMulScheme γ hγ).hv A B

/-- Every intermediate division in `intMatMulAlgo γ hγ A B` has zero remainder. -/
theorem intMatMulAlgo_allDivisionsExact (γ : ℚ) (hγ : 0 < γ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (intMatMulScheme γ hγ).scheme.AllDivisionsExact
      (Nat.log (intMatMulScheme γ hγ).v n + 1)
      (padIntMatrix ((intMatMulScheme γ hγ).v ^ (Nat.log (intMatMulScheme γ hγ).v n + 1)) A)
      (padIntMatrix ((intMatMulScheme γ hγ).v ^ (Nat.log (intMatMulScheme γ hγ).v n + 1)) B) :=
  (intMatMulScheme γ hγ).scheme.mulMat_allDivisionsExact A B

/-- `intMatMulAlgo γ hγ` performs at most `C · n^(9/4 + γ)` integer arithmetic operations for all
`n ≥ 1`. -/
theorem intMatMulAlgo_ops_bound (γ : ℚ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((intMatMulScheme γ hγ).scheme.opsMat n : ℝ) ≤
        C * (n : ℝ) ^ ((9 : ℝ) / 4 + (γ : ℝ)) := by
  let W := intMatMulScheme γ hγ
  have hγR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  exact W.scheme.opsMat_bound W.hv (by linarith) W.hrv

/-- **Theorem 1.1: Explicit recursive integer matrix multiplication in `O(n^{9/4 + γ})` integer
arithmetic operations** (`MM-rewritten-updated.tex:93`, `thm:main`):
for every `γ > 0`, there exist a block size `v ≥ 2`, a multiplication count `r ≥ 1` with
`r < v^{9/4 + γ}`, a cleared-denominator integer bilinear scheme `S : ScaledIntBilinearScheme v r`,
and a constant `C > 0` (constructed computably via `intMatMulScheme` for a rational `0 < γ₀ < γ`)
such that for every `n ≥ 1`, `S.mulMat hv` computes `A * B` exactly for all `n × n` integer
matrices `A, B`, performs only exact integer divisions (zero remainder at every recursion level),
and uses at most `C · n^{9/4 + γ}` integer arithmetic operations. -/
theorem int_matmul_nine_quarters {γ : ℝ} (hγ : 0 < γ) :
    ∃ (v r : ℕ) (hv : 2 ≤ v) (_hr : 1 ≤ r) (S : ScaledIntBilinearScheme v r) (C : ℝ),
      (r : ℝ) < (v : ℝ) ^ ((9 : ℝ) / 4 + γ) ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        (∀ A B : Matrix (Fin n) (Fin n) ℤ, S.mulMat hv A B = A * B) ∧
        (∀ A B : Matrix (Fin n) (Fin n) ℤ,
          S.AllDivisionsExact (Nat.log v n + 1)
            (padIntMatrix (v ^ (Nat.log v n + 1)) A)
            (padIntMatrix (v ^ (Nat.log v n + 1)) B)) ∧
        (S.opsMat n : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 4 + γ) := by
  obtain ⟨γ₀, hγ₀_pos, hγ₀_lt⟩ := exists_rat_btwn hγ
  have hγ₀ : (0 : ℚ) < γ₀ := by exact_mod_cast hγ₀_pos
  let W := intMatMulScheme γ₀ hγ₀
  have hv1 : (1 : ℝ) ≤ (W.v : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) W.hv
  have hrv : (W.r : ℝ) < (W.v : ℝ) ^ ((9 : ℝ) / 4 + γ) :=
    W.hrv.trans_le (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith))
  obtain ⟨C, hC, hops⟩ := W.scheme.opsMat_bound W.hv (by linarith) hrv
  exact ⟨W.v, W.r, W.hv, W.hr, W.scheme, C, hrv, hC, fun n hn ↦
    ⟨W.scheme.mulMat_eq W.hv, W.scheme.mulMat_allDivisionsExact, hops n hn⟩⟩

/-- **Theorem 1.1 (verified exact-division integer arithmetic circuit complexity form)**
(`MM-rewritten-updated.tex:93,1530–1551`, `thm:main`):
for every `γ > 0`, there exists `C₀ > 0` such that for every integer `n ≥ 1`, there is an
exact-division integer arithmetic circuit `C` over `{+, ×, const_ℤ, exactDiv_ℕ}` of gate count at
most `C₀ · n^{9/4 + γ}` that computes `n × n` integer matrix multiplication with every gate
evaluating inside `ℤ` and every division having zero remainder on all inputs. -/
theorem int_matmul_exact_circuits_nine_quarters {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ C : Circuit intExactArithSignature (n * n + n * n) (n * n),
        ComputesIntMatMulExact C ∧ (C.size : ℝ) ≤ C₀ * (n : ℝ) ^ ((9 : ℝ) / 4 + γ) := by
  obtain ⟨γ₀, hγ₀_pos, hγ₀_lt⟩ := exists_rat_btwn hγ
  have hγ₀ : (0 : ℚ) < γ₀ := by exact_mod_cast hγ₀_pos
  let W := intMatMulScheme γ₀ hγ₀
  have hv1 : (1 : ℝ) ≤ (W.v : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) W.hv
  have hrv : (W.r : ℝ) < (W.v : ℝ) ^ ((9 : ℝ) / 4 + γ) :=
    W.hrv.trans_le (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith))
  exact W.scheme.exists_exact_int_circuits W.hv (by linarith) hrv

/-- Push a rational `MatMulBilinearScheme v r` along `Rat.castHom K` to obtain a tensor rank bound
for `mm v v v` over any characteristic-zero field `K`. -/
private theorem rank_mm_of_scheme (K : Type*) [Field K] [CharZero K] {v r : ℕ}
    (S : MatMulBilinearScheme v r) :
    Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v : Cslib.Tensor K _ _ _) := by
  let φ : ℚ →+* K := Rat.castHom K
  refine ⟨S.α.map φ, S.β.map φ, S.γ.map φ, ?_⟩
  funext a b c
  have hs := congrFun (congrFun (congrFun S.spec a) b) c
  have hrestrict : Cslib.Tensor.restrict (S.α.map φ) (S.β.map φ) (S.γ.map φ)
      (Cslib.Tensor.unit r : Cslib.Tensor K _ _ _) a b c =
      φ (Cslib.Tensor.restrict S.α S.β S.γ (Cslib.Tensor.unit r) a b c) := by
    simp only [Cslib.Tensor.restrict, Matrix.map_apply, Cslib.Tensor.unit_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp
  rw [hrestrict, hs]
  simp only [Cslib.Tensor.mm_apply]
  split_ifs <;> simp

/-- **Theorem 1.1 (admissible exponents over any characteristic-zero field)**
(`MM-rewritten-updated.tex:93`, `thm:main`): every `τ > 9 / 4` is an admissible matrix
multiplication exponent over every characteristic-zero field `K`, derived inline from
`fixedMatMulIdentity` via `Rat.castHom K` and `admissibleExponent_of_rank`. -/
theorem admissibleExponent_nine_quarters (K : Type*) [Field K] [CharZero K] {τ : ℝ}
    (hτ : (9 : ℝ) / 4 < τ) : AdmissibleExponent K τ := by
  obtain ⟨τ₀, hτ₀_gt, hτ₀_lt⟩ := exists_rat_btwn hτ
  have hτ₀ : (9 : ℚ) / 4 < τ₀ := by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact hτ₀_gt
  let w := fixedMatMulIdentity τ₀ hτ₀
  have hv1 : (1 : ℝ) ≤ (w.v : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) w.hv
  have hrv : (w.r : ℝ) < (w.v : ℝ) ^ τ :=
    w.hrv.trans_le (Real.rpow_le_rpow_of_exponent_le hv1 hτ₀_lt.le)
  exact Cslib.Circuits.Arithmetic.MatrixMultiplication.admissibleExponent_of_rank
    w.hv (rank_mm_of_scheme K w.scheme) hrv.le (by linarith)

/-- **Theorem 1.1 (`ω ≤ 9 / 4` over any characteristic-zero field)**
(`MM-rewritten-updated.tex:93,97`, `thm:main`): derived inline from `fixedMatMulIdentity`. -/
theorem omega_le_nine_quarters (K : Type*) [Field K] [CharZero K] : omega K ≤ 9 / 4 := by
  refine le_of_forall_pos_lt_add fun γ hγ ↦ ?_
  exact (Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_of_admissibleExponent
    (admissibleExponent_nine_quarters K (τ := (9 : ℝ) / 4 + γ / 2) (by linarith))).trans_lt
    (by linarith)

/-- **Theorem 1.1 (rational arithmetic circuit admissibility from Corollary 4.4)**
(`MM-rewritten-updated.tex:93`, `thm:main`). -/
theorem admissibleExponent_rat_nine_quarters {τ : ℝ} (hτ : (9 : ℝ) / 4 < τ) :
    AdmissibleExponent ℚ τ :=
  admissibleExponent_nine_quarters ℚ hτ

/-- **Theorem 1.1 (`ω(ℚ) ≤ 9 / 4` directly from Corollary 4.4)**
(`MM-rewritten-updated.tex:93,97`, `thm:main`). -/
theorem omega_rat_le_nine_quarters : omega ℚ ≤ 9 / 4 :=
  omega_le_nine_quarters ℚ

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness for Theorem 3.1 (`primal_packing`): a `7`-for-`5`
same-left polynomial packing modulo `ε` on `2 × 2` matrix polynomials of positive degree
(`a = 2, b = 2, c = 5, t = 1, p = q = r = 2`, satisfying `a + 2 b - 1 = 5 ≤ c t`). -/
theorem primal_packing_nondegenerate_witness :
    HasModEpsSLPP ℚ (primalTargetSameLeft 2 2 5 2 2 2) (primalSourceSameLeft 2 2 5 1 2 2 2) :=
  primal_packing (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- Unconditional non-degenerate witness for Corollary 4.4 and Theorem 1.1 at `γ = 1 / 4`
(`τ = 5 / 2 < 3`, strictly sub-cubic) evaluated on an explicit pair of non-commuting `2 × 2`
integer matrices `A, B` (`A * B ≠ B * A`, `A * B ≠ 0`): simultaneously exhibits `v ≥ 2`,
`1 ≤ r < v^{5/2}`, an exact `ScaledIntBilinearScheme v r` whose recursive algorithm `S.mulMat`
recovers `A * B` with all divisions exact, and a verified exact-division integer circuit computing
`A * B` within the `O(n^{5/2})` gate bound. -/
theorem int_matmul_nine_quarters_nondegenerate_witness :
    ∃ (v r : ℕ) (hv : 2 ≤ v) (S : ScaledIntBilinearScheme v r)
      (A B : Matrix (Fin 2) (Fin 2) ℤ)
      (C : Circuit intExactArithSignature (2 * 2 + 2 * 2) (2 * 2)) (C₀ : ℝ),
      1 ≤ r ∧ (r : ℝ) < (v : ℝ) ^ ((5 : ℝ) / 2) ∧ 0 < C₀ ∧
      A * B ≠ B * A ∧ A * B ≠ 0 ∧
      S.mulMat hv A B = A * B ∧
      S.AllDivisionsExact (Nat.log v 2 + 1)
        (padIntMatrix (v ^ (Nat.log v 2 + 1)) A)
        (padIntMatrix (v ^ (Nat.log v 2 + 1)) B) ∧
      ComputesIntMatMulExact C ∧ (C.size : ℝ) ≤ C₀ * (2 : ℝ) ^ ((5 : ℝ) / 2) := by
  have hγ : (0 : ℝ) < 1 / 4 := by norm_num
  have hτeq : (9 : ℝ) / 4 + 1 / 4 = 5 / 2 := by norm_num
  obtain ⟨v, r, hv, hr, S, _, hrv, _, hS⟩ := int_matmul_nine_quarters hγ
  obtain ⟨C₀, hC₀, hcirc⟩ := int_matmul_exact_circuits_nine_quarters hγ
  obtain ⟨C, hCexact, hCsize⟩ := hcirc 2 (by omega)
  rw [hτeq] at hrv hCsize
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
  have hnc : A * B ≠ B * A := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hnz : A * B ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  rcases hS 2 (by omega) with ⟨hmul, hdvd, _⟩
  exact ⟨v, r, hv, S, A, B, C, C₀, hr, hrv, hC₀, hnc, hnz, hmul A B, hdvd A B, hCexact, hCsize⟩

attribute [nolint defsWithUnderscore]
  ComputesIntMatMulExact IntExactArithOp.arity IntMatMulAlgoWitness.r
  IntMatMulAlgoWitness.scheme IntMatMulAlgoWitness.v
  ScaledIntBilinearScheme.AllDivisionsExact ScaledIntBilinearScheme.dec
  ScaledIntBilinearScheme.denom ScaledIntBilinearScheme.encL ScaledIntBilinearScheme.encR
  ScaledIntBilinearScheme.encodeLeft ScaledIntBilinearScheme.encodeRight
  ScaledIntBilinearScheme.mulMat ScaledIntBilinearScheme.mulPow
  ScaledIntBilinearScheme.ofMatMulBilinearScheme ScaledIntBilinearScheme.opsMat
  ScaledIntBilinearScheme.opsPow instDecidableEqIntExactArithOp
  instDecidableEqIntExactArithOp.decEq intExactArithInterpretation intExactArithSignature
  intMatMulAlgo intMatMulScheme padIntMatrix

end Papers.arxiv_2610_28627
