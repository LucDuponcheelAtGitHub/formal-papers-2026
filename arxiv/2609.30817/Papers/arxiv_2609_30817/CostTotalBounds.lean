module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.CostCompression
public import Papers.arxiv_2609_30817.CostPrefixPolynomial
public import Papers.arxiv_2609_30817.CostPreprocess
public import Papers.arxiv_2609_30817.CostInitial
public import Papers.arxiv_2609_30817.CostDescentMatrix
import Mathlib.Tactic.Ring

/-!
# End-to-End Polynomial Register-Work Majorants (`arXiv:2609.30817v2`)

Polynomial majorants (involving only constants, addition, multiplication, and fixed natural powers
of input lengths `L` and `d`, with no exponential value cap) for every preprocessing,
cycle-compression, prefix-search, and rotation-descent budget, culminating in the degree-14
monomial bound `totalPolynomial_le_monomial : totalPolynomial L d ≤ 4174 * (L + d + 1) ^ 14` in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostTotalBounds.statesPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.statesPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.statesBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.lettersPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.lettersPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.lettersBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.indicesPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.indicesPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.indicesBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.powerPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.powerPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.powerBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.replicateBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.countPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.countPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.countBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.marginalBudget_input`,
  `Papers.arxiv_2609_30817.CostTotalBounds.compressedBudget_input`,
  `Papers.arxiv_2609_30817.CostTotalBounds.rotationBudget_input`,
  `Papers.arxiv_2609_30817.CostTotalBounds.descentPolynomial_mono`,
  `Papers.arxiv_2609_30817.CostTotalBounds.searchPolynomial_input`
* `Papers.arxiv_2609_30817.CostTotalBounds.cycleKernelBudget`,
  `Papers.arxiv_2609_30817.CostTotalBounds.cycleKernelBudget_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.cycleKernelPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.cycleKernelPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.cycleKernelBudget_polynomial`
* `Papers.arxiv_2609_30817.CostTotalBounds.preparationPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.preparationPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.totalPolynomial`,
  `Papers.arxiv_2609_30817.CostTotalBounds.totalPolynomial_def`,
  `Papers.arxiv_2609_30817.CostTotalBounds.totalPolynomial_mono`,
  `Papers.arxiv_2609_30817.CostTotalBounds.totalPolynomial_diagonal`,
  `Papers.arxiv_2609_30817.CostTotalBounds.totalPolynomial_le_monomial`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:formal-cost}` giving `4174 (L + d + 1)^{14}`, and ).
* `anc/proof/Proof/CostTotalBounds.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostTotalBounds

open CostModel CostCompression CostCodeData CostPreprocess

/-- Polynomial upper bound on suffix-state table construction work. -/
def statesPolynomial (L d : ℕ) : ℕ :=
  3 + 4 * L + (L + 1) * (2 + (L + 1) * (2 + L * (2 + 2 * d))) +
    1 + L * (3 + L) + L * (L * (1 + L) + 1)

/-- Definitional unfolding of `statesPolynomial`. -/
theorem statesPolynomial_def (L d : ℕ) :
    statesPolynomial L d =
      3 + 4 * L + (L + 1) * (2 + (L + 1) * (2 + L * (2 + 2 * d))) +
        1 + L * (3 + L) + L * (L * (1 + L) + 1) := rfl

/-- Polynomial upper bound on building all `d` stored letter transition matrices. -/
def lettersPolynomial (L d : ℕ) : ℕ :=
  d * (L * (L * ((1 + (L + 1) * (4 + L * (2 + 2 * d) + 2 * (L + 1))) + 3 + 2 * L) + 1) + 1)

/-- Definitional unfolding of `lettersPolynomial`. -/
theorem lettersPolynomial_def (L d : ℕ) :
    lettersPolynomial L d =
      d * (L * (L * ((1 + (L + 1) * (4 + L * (2 + 2 * d) + 2 * (L + 1))) + 3 + 2 * L) + 1) +
        1) := rfl

/-- Polynomial upper bound on looking up all cycle-state indices. -/
def indicesPolynomial (L d : ℕ) : ℕ :=
  L * (L + 3 + L * (3 + L * (2 + 2 * d) + 2 * (L + 1)))

/-- Definitional unfolding of `indicesPolynomial`. -/
theorem indicesPolynomial_def (L d : ℕ) :
    indicesPolynomial L d =
      L * (L + 3 + L * (3 + L * (2 + 2 * d) + 2 * (L + 1))) := rfl

/-- Polynomial upper bound on computing the long idempotent pure-power matrix `a ^ (2 * k * r)`.
-/
def powerPolynomial (L d : ℕ) : ℕ :=
  L * (L * (2 + 2 * L) + 1) + (2 * L ^ 2) * (2 + d + matrixMulPolynomial L 1)

/-- Definitional unfolding of `powerPolynomial`. -/
theorem powerPolynomial_def (L d : ℕ) :
    powerPolynomial L d =
      L * (L * (2 + 2 * L) + 1) + (2 * L ^ 2) * (2 + d + matrixMulPolynomial L 1) := rfl

/-- Polynomial upper bound on computing `longPowerLength k r = 2 * k * (r + 1)`. -/
def countPolynomial (L : ℕ) : ℕ := 2 + L + 3 * (1 + L) + (1 + 2 * L) * (1 + L)

/-- Definitional unfolding of `countPolynomial`. -/
theorem countPolynomial_def (L : ℕ) :
    countPolynomial L = 2 + L + 3 * (1 + L) + (1 + 2 * L) * (1 + L) := rfl

/-- State-table construction budget is bounded by `statesPolynomial L d`. -/
theorem statesBudget_polynomial (L d : ℕ) :
    stateNamesBudget d L + 1 + L * (3 + Nat.size L) + L * (L * (1 + Nat.size L) + 1) ≤
      statesPolynomial L d := by
  have hd := CostModel.size_le_self d
  have hL := CostModel.size_le_self L
  rw [stateNamesBudget_def, statesPolynomial_def]
  gcongr

/-- Stored letter-matrix construction budget is bounded by `lettersPolynomial L d` when `N ≤ L`.
-/
theorem lettersBudget_polynomial (N L d : ℕ) (hN : N ≤ L) :
    d * (letterMatrixBudget d L N + 1) ≤ lettersPolynomial L d := by
  have hd := CostModel.size_le_self d
  have hNs := (CostModel.size_le_self N).trans hN
  have hLs := CostModel.size_le_self (L + 1)
  rw [letterMatrixBudget_def, letterEntryBudget_def, lettersPolynomial_def]
  gcongr

/-- Cycle-index lookup budget is bounded by `indicesPolynomial L d` when `N ≤ L` and `r + 1 ≤ L`.
-/
theorem indicesBudget_polynomial (N r L d : ℕ) (hN : N ≤ L) (hr : r + 1 ≤ L) :
    (r + 1) * (r + 3 + N * (3 + r * (2 + 2 * Nat.size d) + 2 * Nat.size (N + 1))) ≤
      indicesPolynomial L d := by
  have hr' : r ≤ L := by omega
  have hd := CostModel.size_le_self d
  have hNs : Nat.size (N + 1) ≤ L + 1 :=
    (CostModel.size_le_self (N + 1)).trans (by omega)
  rw [indicesPolynomial_def]
  gcongr

/-- Long pure-power matrix budget is bounded by `powerPolynomial L d` when `N ≤ L` and
`q ≤ 2 * L ^ 2`. -/
theorem powerBudget_polynomial (N q L d : ℕ) (hN : N ≤ L) (hq : q ≤ 2 * L ^ 2) :
    N * (N * (2 + 2 * Nat.size N) + 1) + q * (2 + Nat.size d + binaryMultiplyBudget N) ≤
      powerPolynomial L d := by
  have hNs := (CostModel.size_le_self N).trans hN
  have hd := CostModel.size_le_self d
  have hm : binaryMultiplyBudget N ≤ matrixMulPolynomial L 1 := by
    rw [binaryMultiplyBudget_def]
    apply (matrixMulBudget_polynomial N 1 1 (by simp)).trans
    rw [matrixMulPolynomial_def, dotPolynomial_def, matrixMulPolynomial_def, dotPolynomial_def]
    gcongr
  rw [powerPolynomial_def]
  gcongr

/-- Pure-letter replication budget for `q ≤ 2 * L ^ 2` is bounded by `(2 * L ^ 2 + 1) ^ 2`. -/
theorem replicateBudget_polynomial (q L : ℕ) (hq : q ≤ 2 * L ^ 2) :
    (q + 1) * (1 + Nat.size q) ≤ (2 * L ^ 2 + 1) ^ 2 := by
  have hqsize := (CostModel.size_le_self q).trans hq
  calc
    (q + 1) * (1 + Nat.size q) ≤ (2 * L ^ 2 + 1) * (2 * L ^ 2 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- Arithmetic work for computing `longPowerLength k r = 2 * k * (r + 1)` is bounded by
`countPolynomial L`. -/
theorem countBudget_polynomial (r k L : ℕ) (hr : r ≤ L) (hk : k ≤ L) (hr1 : r + 1 ≤ L) :
    (natAdd r 1).cost + (natMul 2 k).cost + (natMul (2 * k) (r + 1)).cost ≤
      countPolynomial L := by
  have hrs := (CostModel.size_le_self r).trans hr
  have hks := (CostModel.size_le_self k).trans hk
  have hr1s := (CostModel.size_le_self (r + 1)).trans hr1
  have hk2s : Nat.size (2 * k) ≤ 2 * L :=
    (CostModel.size_le_self (2 * k)).trans (Nat.mul_le_mul_left 2 hk)
  have htwo : Nat.size 2 = 2 := by simpa using (@Nat.size_pow 1)
  rw [natAdd_cost, natMul_cost, natMul_cost, Nat.size_one, htwo, countPolynomial_def]
  have ha : 1 + Nat.size r + 1 ≤ 2 + L := by omega
  have hb : (1 + 2) * (1 + Nat.size k) ≤ 3 * (1 + L) := by gcongr
  have hc : (1 + Nat.size (2 * k)) * (1 + Nat.size (r + 1)) ≤ (1 + 2 * L) * (1 + L) := by
    gcongr
  omega

/-- Marginal projection budget `marginalBudget N r` is bounded by `marginalPolynomial L L`. -/
theorem marginalBudget_input (N r L : ℕ) (hN : N ≤ L) (hr : r ≤ L) :
    marginalBudget N r ≤ marginalPolynomial L L := by
  apply (marginalBudget_polynomial N r).trans
  rw [marginalPolynomial_def, marginalPolynomial_def]
  gcongr

/-- Compression budget `compressedBudget N d r (2 * k)` is bounded by
`compressedPolynomial L d L (2 * L)`. -/
theorem compressedBudget_input (N r k L d : ℕ) (hN : N ≤ L) (hr : r ≤ L) (hk : k ≤ L) :
    compressedBudget N d r (2 * k) ≤ compressedPolynomial L d L (2 * L) := by
  apply (compressedBudget_polynomial N d r (2 * k)).trans
  rw [compressedPolynomial_def, compressedPolynomial_def, submatrixPolynomial_def,
    submatrixPolynomial_def, matrixMulPolynomial_def, matrixMulPolynomial_def,
    dotPolynomial_def, dotPolynomial_def]
  gcongr

/-- Rotation-table budget `r * (rotationBudget N d r (k - 1) + 1)` is bounded by
`L * (rotationPolynomial L d L L + 1)`. -/
theorem rotationBudget_input (N r k L d : ℕ) (hN : N ≤ L) (hr : r ≤ L) (hk : k ≤ L) :
    r * (rotationBudget N d r (k - 1) + 1) ≤ L * (rotationPolynomial L d L L + 1) := by
  have hp : k - 1 ≤ L := (Nat.sub_le k 1).trans hk
  have hm : rotationBudget N d r (k - 1) ≤ rotationPolynomial L d L L := by
    apply (rotationBudget_polynomial N d r (k - 1)).trans
    rw [rotationPolynomial_def, rotationPolynomial_def, compressedPolynomial_def,
      compressedPolynomial_def, submatrixPolynomial_def, submatrixPolynomial_def,
      matrixMulPolynomial_def, matrixMulPolynomial_def, dotPolynomial_def, dotPolynomial_def]
    gcongr
  gcongr

/-- Stored-matrix descent polynomial bound `CostDescent.descentPolynomial` is monotone. -/
theorem descentPolynomial_mono (r L : ℕ) (hr : r ≤ L) :
    CostDescent.descentPolynomial r ≤ CostDescent.descentPolynomial L := by
  rw [CostDescent.descentPolynomial_def, CostDescent.descentPolynomial_def]
  dsimp only
  rw [CostDescent.descentEntryBound_def, CostDescent.descentEntryBound_def,
    CostDescent.massPolynomial_def, CostDescent.massPolynomial_def,
    CostDescent.mulPolynomial_def, CostDescent.mulPolynomial_def]
  gcongr

/-- Prefix-search polynomial bound `CostPrefix.searchPolynomial` is monotone in `N, r, k`. -/
theorem searchPolynomial_input (N r k L d : ℕ) (hN : N ≤ L) (hr : r ≤ L) (hk : k ≤ L) :
    CostPrefix.searchPolynomial d N (CostPrefix.valueBits d N r (2 * k)) (2 * k) ≤
      CostPrefix.searchPolynomial d L (CostPrefix.valueBits d L L (2 * L)) (2 * L) := by
  simp only [CostPrefix.searchPolynomial_def, CostPrefix.aggregatePolynomial_def,
    CostPrefix.advancePolynomial_def, CostPrefix.coefficientPolynomial_def,
    CostPrefix.extractionPolynomial_def, CostPrefix.updatePolynomial_def,
    CostPrefix.valueBits_def, vectorMulPolynomial_def, scalarPolynomial_def,
    dotPolynomial_def, CostPrefix.rangeBudget_def]
  gcongr

/-- Cycle-branch kernel register-work budget parameterized by `N, d, r, k`. -/
def cycleKernelBudget (N d r k : ℕ) : ℕ :=
  CostPrefix.searchPolynomial d N (CostPrefix.valueBits d N r (2 * k)) (2 * k) +
    compressedBudget N d r (2 * k) + r * (rotationBudget N d r (k - 1) + 1) +
    CostDescent.descentPolynomial r + 34 * (k + 1) ^ 2 + 2 + 4 * (r + 1) ^ 3 + (k + 2)

/-- Definitional unfolding of `cycleKernelBudget`. -/
theorem cycleKernelBudget_def (N d r k : ℕ) :
    cycleKernelBudget N d r k =
      CostPrefix.searchPolynomial d N (CostPrefix.valueBits d N r (2 * k)) (2 * k) +
        compressedBudget N d r (2 * k) + r * (rotationBudget N d r (k - 1) + 1) +
        CostDescent.descentPolynomial r + 34 * (k + 1) ^ 2 + 2 + 4 * (r + 1) ^ 3 + (k + 2) := rfl

/-- Polynomial cycle-branch kernel budget in input size `L` and alphabet size `d`. -/
def cycleKernelPolynomial (L d : ℕ) : ℕ :=
  CostPrefix.searchPolynomial d L (CostPrefix.valueBits d L L (2 * L)) (2 * L) +
    compressedPolynomial L d L (2 * L) + L * (rotationPolynomial L d L L + 1) +
    CostDescent.descentPolynomial L + 34 * (L + 1) ^ 2 + 2 + 4 * (L + 1) ^ 3 + (L + 2)

/-- Definitional unfolding of `cycleKernelPolynomial`. -/
theorem cycleKernelPolynomial_def (L d : ℕ) :
    cycleKernelPolynomial L d =
      CostPrefix.searchPolynomial d L (CostPrefix.valueBits d L L (2 * L)) (2 * L) +
        compressedPolynomial L d L (2 * L) + L * (rotationPolynomial L d L L + 1) +
        CostDescent.descentPolynomial L + 34 * (L + 1) ^ 2 + 2 + 4 * (L + 1) ^ 3 + (L + 2) := rfl

/-- `cycleKernelBudget N d r k` is bounded by `cycleKernelPolynomial L d` when `N, r, k ≤ L`. -/
theorem cycleKernelBudget_polynomial (N d r k L : ℕ)
    (hN : N ≤ L) (hr : r ≤ L) (hk : k ≤ L) :
    cycleKernelBudget N d r k ≤ cycleKernelPolynomial L d := by
  have hs := searchPolynomial_input N r k L d hN hr hk
  have hc := compressedBudget_input N r k L d hN hr hk
  have hrot := rotationBudget_input N r k L d hN hr hk
  have hdesc := descentPolynomial_mono r L hr
  rw [cycleKernelBudget_def, cycleKernelPolynomial_def]
  gcongr

/-- Preparation after the pure-power scan, including indexed state construction, the letter
table, the cycle table, and the long power. -/
def preparationPolynomial (L d : ℕ) : ℕ :=
  statesPolynomial L d + lettersPolynomial L d + indicesPolynomial L d +
    countPolynomial L + (2 * L ^ 2 + 1) ^ 2 + powerPolynomial L d +
    2 * marginalPolynomial L L + (1 + L)

/-- Definitional unfolding of `preparationPolynomial`. -/
theorem preparationPolynomial_def (L d : ℕ) :
    preparationPolynomial L d =
      statesPolynomial L d + lettersPolynomial L d + indicesPolynomial L d +
        countPolynomial L + (2 * L ^ 2 + 1) ^ 2 + powerPolynomial L d +
        2 * marginalPolynomial L L + (1 + L) := rfl

/-- Complete end-to-end polynomial work bound in total codeword length `L` and alphabet size `d`.
-/
def totalPolynomial (L d : ℕ) : ℕ :=
  (L * (L * (3 + L) + 2 * L + 4) + 1) + CostInitial.initialPolynomial L d +
    preparationPolynomial L d + cycleKernelPolynomial L d + 1

/-- Definitional unfolding of `totalPolynomial`. -/
theorem totalPolynomial_def (L d : ℕ) :
    totalPolynomial L d =
      (L * (L * (3 + L) + 2 * L + 4) + 1) + CostInitial.initialPolynomial L d +
        preparationPolynomial L d + cycleKernelPolynomial L d + 1 := rfl

private theorem searchPolynomial_mono (L d L' d' : ℕ) (hL : L ≤ L') (hd : d ≤ d') :
    CostPrefix.searchPolynomial d L (CostPrefix.valueBits d L L (2 * L)) (2 * L) ≤
      CostPrefix.searchPolynomial d' L' (CostPrefix.valueBits d' L' L' (2 * L')) (2 * L') := by
  simp only [CostPrefix.searchPolynomial_def, CostPrefix.aggregatePolynomial_def,
    CostPrefix.advancePolynomial_def, CostPrefix.coefficientPolynomial_def,
    CostPrefix.extractionPolynomial_def, CostPrefix.updatePolynomial_def,
    CostPrefix.valueBits_def, vectorMulPolynomial_def, scalarPolynomial_def,
    dotPolynomial_def, CostPrefix.rangeBudget_def]
  gcongr

private theorem preparationPolynomial_mono (L d L' d' : ℕ) (hL : L ≤ L') (hd : d ≤ d') :
    preparationPolynomial L d ≤ preparationPolynomial L' d' := by
  simp only [preparationPolynomial_def, statesPolynomial_def, lettersPolynomial_def,
    indicesPolynomial_def, countPolynomial_def, powerPolynomial_def,
    marginalPolynomial_def, matrixMulPolynomial_def, dotPolynomial_def]
  gcongr

private theorem cycleKernelPolynomial_mono (L d L' d' : ℕ) (hL : L ≤ L') (hd : d ≤ d') :
    cycleKernelPolynomial L d ≤ cycleKernelPolynomial L' d' := by
  have hs := searchPolynomial_mono L d L' d' hL hd
  have hdesc := descentPolynomial_mono L L' hL
  simp only [cycleKernelPolynomial_def, compressedPolynomial_def,
    rotationPolynomial_def, submatrixPolynomial_def, matrixMulPolynomial_def,
    dotPolynomial_def]
  gcongr

/-- `totalPolynomial L d` is monotone in both `L` and `d`. -/
theorem totalPolynomial_mono (L d L' d' : ℕ) (hL : L ≤ L') (hd : d ≤ d') :
    totalPolynomial L d ≤ totalPolynomial L' d' := by
  have hp := preparationPolynomial_mono L d L' d' hL hd
  have hc := cycleKernelPolynomial_mono L d L' d' hL hd
  rw [totalPolynomial_def, totalPolynomial_def,
    CostInitial.initialPolynomial_def, CostInitial.initialPolynomial_def]
  gcongr

private theorem statesPolynomial_diag (s : ℕ) :
    statesPolynomial s s = 8 + 16 * s + 10 * s ^ 2 + 7 * s ^ 3 + 2 * s ^ 4 := by
  rw [statesPolynomial_def]
  ring

private theorem lettersPolynomial_diag (s : ℕ) :
    lettersPolynomial s s =
      s + s ^ 2 + 10 * s ^ 3 + 12 * s ^ 4 + 6 * s ^ 5 + 2 * s ^ 6 := by
  rw [lettersPolynomial_def]
  ring

private theorem indicesPolynomial_diag (s : ℕ) :
    indicesPolynomial s s = 3 * s + 6 * s ^ 2 + 4 * s ^ 3 + 2 * s ^ 4 := by
  rw [indicesPolynomial_def]
  ring

private theorem countPolynomial_diag (s : ℕ) :
    countPolynomial s = 6 + 7 * s + 2 * s ^ 2 := by
  rw [countPolynomial_def]
  ring

private theorem matrixMulPolynomial_one_diag (s : ℕ) :
    matrixMulPolynomial s 1 = s + 2 * s ^ 2 + 19 * s ^ 3 + 6 * s ^ 4 := by
  rw [matrixMulPolynomial_def, dotPolynomial_def]
  ring

private theorem powerPolynomial_diag (s : ℕ) :
    powerPolynomial s s =
      s + 6 * s ^ 2 + 6 * s ^ 3 + 4 * s ^ 4 + 38 * s ^ 5 + 12 * s ^ 6 := by
  rw [powerPolynomial_def, matrixMulPolynomial_one_diag]
  ring

private theorem marginalPolynomial_diag (s : ℕ) :
    marginalPolynomial s s = 2 * s + 7 * s ^ 2 + 6 * s ^ 3 := by
  rw [marginalPolynomial_def]
  ring

private theorem initialPolynomial_diag (s : ℕ) :
    CostInitial.initialPolynomial s s = 8 + 10 * s + 5 * s ^ 2 + 3 * s ^ 3 := by
  rw [CostInitial.initialPolynomial_def]
  ring

private theorem valueBits_diag (s : ℕ) :
    CostPrefix.valueBits s s s (2 * s) = 2 + 4 * s + 3 * s ^ 2 + 2 * s ^ 3 := by
  rw [CostPrefix.valueBits_def]
  ring

private theorem scalarPolynomial_diag (s : ℕ) :
    scalarPolynomial s (2 + 4 * s + 3 * s ^ 2 + 2 * s ^ 3) =
      1 + 28 * s + 52 * s ^ 2 + 52 * s ^ 3 + 48 * s ^ 4 +
        25 * s ^ 5 + 12 * s ^ 6 + 4 * s ^ 7 := by
  rw [scalarPolynomial_def, dotPolynomial_def]
  ring

private theorem vectorMulPolynomial_diag (s : ℕ) :
    vectorMulPolynomial s (2 + 4 * s + 3 * s ^ 2 + 2 * s ^ 3) =
      2 * s + 29 * s ^ 2 + 53 * s ^ 3 + 52 * s ^ 4 +
        48 * s ^ 5 + 25 * s ^ 6 + 12 * s ^ 7 + 4 * s ^ 8 := by
  rw [vectorMulPolynomial_def, dotPolynomial_def]
  ring

private theorem searchPolynomial_diag (s : ℕ) :
    CostPrefix.searchPolynomial s s (CostPrefix.valueBits s s s (2 * s)) (2 * s) =
      18 + 135 * s + 334 * s ^ 2 + 540 * s ^ 3 + 635 * s ^ 4 +
        597 * s ^ 5 + 472 * s ^ 6 + 278 * s ^ 7 + 130 * s ^ 8 +
        48 * s ^ 9 + 8 * s ^ 10 := by
  simp only [valueBits_diag, CostPrefix.searchPolynomial_def, CostPrefix.aggregatePolynomial_def,
    CostPrefix.advancePolynomial_def, CostPrefix.coefficientPolynomial_def,
    CostPrefix.extractionPolynomial_def, CostPrefix.updatePolynomial_def,
    CostPrefix.rangeBudget_def, scalarPolynomial_diag, vectorMulPolynomial_diag]
  ring

private theorem compressedPolynomial_diag (s : ℕ) :
    compressedPolynomial s s s (2 * s) =
      8 * s + 16 * s ^ 2 + 50 * s ^ 3 + 50 * s ^ 4 + 12 * s ^ 5 := by
  rw [compressedPolynomial_def, submatrixPolynomial_def, matrixMulPolynomial_one_diag]
  ring

private theorem rotationPolynomial_diag (s : ℕ) :
    rotationPolynomial s s s s =
      2 + 14 * s + 20 * s ^ 2 + 50 * s ^ 3 + 50 * s ^ 4 + 12 * s ^ 5 := by
  rw [rotationPolynomial_def, show s + s = 2 * s by ring, compressedPolynomial_diag]
  ring

private theorem descentPolynomial_diag (s : ℕ) :
    CostDescent.descentPolynomial s =
      3 + 9 * s + 15 * s ^ 2 + 21 * s ^ 3 + 23 * s ^ 4 + 43 * s ^ 5 +
        35 * s ^ 6 + 31 * s ^ 7 + 22 * s ^ 8 + 26 * s ^ 9 + 16 * s ^ 10 +
        12 * s ^ 11 + 8 * s ^ 12 + 2 * s ^ 13 + 4 * s ^ 14 := by
  rw [CostDescent.descentPolynomial_def, CostDescent.descentEntryBound_def]
  dsimp only
  rw [CostDescent.massPolynomial_def, CostDescent.mulPolynomial_def]
  ring

/-- Expanded degree-14 diagonal polynomial evaluation `totalPolynomial s s`. -/
theorem totalPolynomial_diagonal (s : ℕ) :
    totalPolynomial s s =
      89 + 283 * s + 478 * s ^ 2 + 678 * s ^ 3 + 782 * s ^ 4 + 746 * s ^ 5 +
        533 * s ^ 6 + 309 * s ^ 7 + 152 * s ^ 8 + 74 * s ^ 9 + 24 * s ^ 10 +
        12 * s ^ 11 + 8 * s ^ 12 + 2 * s ^ 13 + 4 * s ^ 14 := by
  rw [totalPolynomial_def, preparationPolynomial_def, cycleKernelPolynomial_def,
    initialPolynomial_diag, statesPolynomial_diag, lettersPolynomial_diag,
    indicesPolynomial_diag, countPolynomial_diag, powerPolynomial_diag,
    marginalPolynomial_diag, searchPolynomial_diag, compressedPolynomial_diag,
    rotationPolynomial_diag, descentPolynomial_diag]
  ring

/-- A single conventional polynomial-time majorant, with a fixed degree and constant, for the
entire concrete decision-and-search budget. -/
theorem totalPolynomial_le_monomial (L d : ℕ) :
    totalPolynomial L d ≤ 4174 * (L + d + 1) ^ 14 := by
  let s := L + d
  let Q := (s + 1) ^ 14
  have hp (i : ℕ) (hi : i ≤ 14) : s ^ i ≤ Q :=
    (Nat.pow_le_pow_left (Nat.le_succ s) i).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ s) hi)
  have hb : totalPolynomial s s ≤ 4174 * (s + 1) ^ 14 := by
    calc
      totalPolynomial s s =
          89 + 283 * s + 478 * s ^ 2 + 678 * s ^ 3 + 782 * s ^ 4 + 746 * s ^ 5 +
            533 * s ^ 6 + 309 * s ^ 7 + 152 * s ^ 8 + 74 * s ^ 9 + 24 * s ^ 10 +
            12 * s ^ 11 + 8 * s ^ 12 + 2 * s ^ 13 + 4 * s ^ 14 :=
          totalPolynomial_diagonal s
      _ ≤ 89 * Q + 283 * Q + 478 * Q + 678 * Q + 782 * Q + 746 * Q +
            533 * Q + 309 * Q + 152 * Q + 74 * Q + 24 * Q + 12 * Q +
            8 * Q + 2 * Q + 4 * Q := by
          have h0 : 1 ≤ Q := one_le_pow₀ (Nat.succ_pos s)
          have h1 : s ≤ Q := by simpa only [pow_one] using hp 1 (by decide)
          gcongr
          all_goals first | exact Nat.le_mul_of_pos_right 89 h0 | (apply hp; decide)
      _ = 4174 * (s + 1) ^ 14 := by
          dsimp [Q]
          ring
  exact (totalPolynomial_mono L d s s (by dsimp [s]; omega) (by dsimp [s]; omega)).trans hb

end CostTotalBounds

end Papers.arxiv_2609_30817
