module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2610_33425.Errata
public import Papers.arxiv_2610_33425.NCManifolds
public import Papers.arxiv_2610_33425.RationalMapLowerBound

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski

/-!
# Möbius-Transformation Matrix Equations and Krull Dimension Lower Bounds

This module formalizes the concluding Möbius-transformation remark in Section 4 of Jiachen Lu,
*Noncommutative algebraic sets are not generically nc manifolds* (`arXiv:2610.33425v1`):

* **Möbius matrix and free polynomial**: `mobiusMatrix a b c d` encodes the `2 × 2` complex
  matrix associated to `z ↦ (a * z + b) / (c * z + d)` (`mobiusApply`), and
  `mobiusFreePoly a b c d` encodes `(c • Y + d • 1) * X * Y - (a • Y + b • 1) * X` in
  `FreeAlgebra ℂ (Fin 2)`.
* **Matrix-power iteration formula**: `mobiusIterate_eq_of_matrix_pow` proves that when
  `(mobiusMatrix a b c d) ^ n = 1` and `z₀ : ℂ` has a regular orbit under `mobiusApply a b c d`,
  the `n`-th iterate satisfies `(mobiusApply a b c d)^[n] z₀ = z₀`.
* **Affine Zariski Krull dimension lower bound**:
  `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly` establishes
  `((N ^ 2 + N / n : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim` for all `N ≥ 1` and all
  `(a, b, c, d)` with `(mobiusMatrix a b c d) ^ n = 1` (`1 ≤ n`) under standard Lean axioms, by
  reducing to the minimal scalar period `k ∣ n` (`1 ≤ k ≤ n`): either `k = 1` (commuting variety
  lower bound `N ^ 2 + N`) or `2 ≤ k ≤ n` (rational unipotent-conjugacy parametrization along
  generic period-`k` orbits with invertible Jacobian minor), instantiated concretely in
  `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_involution_example` and
  `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_subperiod_example`.

## Main declarations

* `mobiusMatrix`, `mobiusMatrix_def`, `mobiusMatrix_zero_zero`, `mobiusMatrix_zero_one`,
  `mobiusMatrix_one_zero`, `mobiusMatrix_one_one`
* `mobiusFreePoly`, `mobiusFreePoly_def`, `freeEval_mobiusFreePoly`, `lift_mobiusFreePoly`
* `mobiusApply`, `mobiusApply_def`, `mobiusApply_apply`, `mobiusIterate_eq_of_matrix_pow`
* `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly`,
  `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_involution_example`,
  `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_subperiod_example`

## Source correspondence

* Section 4 (concluding Möbius-transformation remark) of Jiachen Lu, *Noncommutative algebraic
  sets are not generically nc manifolds*, `arXiv:2610.33425v1`: rational parametrization of
  solutions to `(c Y + d) X Y = (a Y + b) X` in `𝕄_N²` via unipotent conjugation of cyclic blocks
  along regular period-`n` orbits.

## Formalization Notes

None.
-/

public section

open AlgebraicGeometry Matrix MvPolynomial Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### 1. Möbius Matrices, Free Polynomials, and Fractional Linear Iteration -/

section MobiusBasics

/-- The `2 × 2` complex matrix with top row `(a, b)` and bottom row `(c, d)` representing the
fractional linear transformation `z ↦ (a * z + b) / (c * z + d)`. -/
@[expose]
def mobiusMatrix (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional expansion of `mobiusMatrix`. -/
theorem mobiusMatrix_def (a b c d : ℂ) :
    mobiusMatrix a b c d =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

/-- Top-left `(0, 0)` entry of `mobiusMatrix a b c d`. -/
@[simp, grind =]
theorem mobiusMatrix_zero_zero (a b c d : ℂ) : mobiusMatrix a b c d 0 0 = a :=
  rfl

/-- Top-right `(0, 1)` entry of `mobiusMatrix a b c d`. -/
@[simp, grind =]
theorem mobiusMatrix_zero_one (a b c d : ℂ) : mobiusMatrix a b c d 0 1 = b :=
  rfl

/-- Bottom-left `(1, 0)` entry of `mobiusMatrix a b c d`. -/
@[simp, grind =]
theorem mobiusMatrix_one_zero (a b c d : ℂ) : mobiusMatrix a b c d 1 0 = c :=
  rfl

/-- Bottom-right `(1, 1)` entry of `mobiusMatrix a b c d`. -/
@[simp, grind =]
theorem mobiusMatrix_one_one (a b c d : ℂ) : mobiusMatrix a b c d 1 1 = d :=
  rfl

/-- Free polynomial `(c • Y + d • 1) * X * Y - (a • Y + b • 1) * X` in `FreeAlgebra ℂ (Fin 2)`
representing the Möbius matrix equation `(c Y + d) X Y - (a Y + b) X = 0`. -/
@[expose]
noncomputable def mobiusFreePoly (a b c d : ℂ) : FreeAlgebra ℂ (Fin 2) :=
  let X : FreeAlgebra ℂ (Fin 2) := FreeAlgebra.ι ℂ 0
  let Y : FreeAlgebra ℂ (Fin 2) := FreeAlgebra.ι ℂ 1
  (c • Y + d • 1) * X * Y - (a • Y + b • 1) * X

/-- Definitional expansion of `mobiusFreePoly`. -/
theorem mobiusFreePoly_def (a b c d : ℂ) :
    mobiusFreePoly a b c d =
      let X : FreeAlgebra ℂ (Fin 2) := FreeAlgebra.ι ℂ 0
      let Y : FreeAlgebra ℂ (Fin 2) := FreeAlgebra.ι ℂ 1
      (c • Y + d • 1) * X * Y - (a • Y + b • 1) * X :=
  rfl

/-- Evaluation of `mobiusFreePoly a b c d` via `freeEval`. -/
@[simp, grind =]
theorem freeEval_mobiusFreePoly {n : ℕ+} (a b c d : ℂ) (x : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    freeEval (mobiusFreePoly a b c d) x =
      (c • x 1 + d • 1) * x 0 * x 1 - (a • x 1 + b • 1) * x 0 := by
  simp [mobiusFreePoly_def]

/-- Evaluation of `mobiusFreePoly a b c d` via `FreeAlgebra.lift ℂ`. -/
@[simp, grind =]
theorem lift_mobiusFreePoly {n : ℕ} (a b c d : ℂ) (x : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    FreeAlgebra.lift ℂ x (mobiusFreePoly a b c d) =
      (c • x 1 + d • 1) * x 0 * x 1 - (a • x 1 + b • 1) * x 0 := by
  simp only [mobiusFreePoly_def, map_sub, map_mul, map_add, map_smul, map_one,
    FreeAlgebra.lift_ι_apply]

/-- Fractional linear (Möbius) action `z ↦ (a * z + b) / (c * z + d)` on `ℂ`. -/
@[expose]
noncomputable def mobiusApply (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- Definitional expansion of `mobiusApply`. -/
theorem mobiusApply_def (a b c d z : ℂ) :
    mobiusApply a b c d z = (a * z + b) / (c * z + d) :=
  rfl

/-- Simplification of `mobiusApply`. -/
@[simp, grind =]
theorem mobiusApply_apply (a b c d z : ℂ) :
    mobiusApply a b c d z = (a * z + b) / (c * z + d) :=
  rfl

private noncomputable def mobiusNumPoly (a b c d : ℂ) (k : ℕ) : Polynomial ℂ :=
  Polynomial.C (((mobiusMatrix a b c d) ^ k) 0 0) * Polynomial.X +
    Polynomial.C (((mobiusMatrix a b c d) ^ k) 0 1)

private noncomputable def mobiusDenPoly (a b c d : ℂ) (k : ℕ) : Polynomial ℂ :=
  Polynomial.C (((mobiusMatrix a b c d) ^ k) 1 0) * Polynomial.X +
    Polynomial.C (((mobiusMatrix a b c d) ^ k) 1 1)

private lemma mobiusNumDen_succ (a b c d : ℂ) (k : ℕ) :
    (Polynomial.C a * mobiusNumPoly a b c d k + Polynomial.C b * mobiusDenPoly a b c d k =
        mobiusNumPoly a b c d (k + 1)) ∧
      (Polynomial.C c * mobiusNumPoly a b c d k + Polynomial.C d * mobiusDenPoly a b c d k =
        mobiusDenPoly a b c d (k + 1)) := by
  dsimp only [mobiusNumPoly, mobiusDenPoly]
  rw [pow_succ']
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mobiusMatrix_zero_zero, mobiusMatrix_zero_one,
    mobiusMatrix_one_zero, mobiusMatrix_one_one, map_add, map_mul]
  exact ⟨by ring, by ring⟩

private lemma mobiusIterate_eq_div_of_reg {a b c d z : ℂ} {k : ℕ}
    (hreg : ∀ r < k, c * (mobiusApply a b c d)^[r] z + d ≠ 0) :
    (mobiusDenPoly a b c d k).eval z ≠ 0 ∧
      (mobiusApply a b c d)^[k] z =
        (mobiusNumPoly a b c d k).eval z / (mobiusDenPoly a b c d k).eval z := by
  induction k with
  | zero => simp [mobiusNumPoly, mobiusDenPoly]
  | succ k ih =>
    obtain ⟨hD, hrat⟩ := ih fun r hr ↦ hreg r (Nat.lt_succ_of_lt hr)
    have hstep := hreg k (Nat.lt_succ_self k)
    obtain ⟨hN_succ, hD_succ⟩ := mobiusNumDen_succ a b c d k
    have hD1 : (mobiusDenPoly a b c d (k + 1)).eval z =
        (c * (mobiusApply a b c d)^[k] z + d) * (mobiusDenPoly a b c d k).eval z := by
      rw [← hD_succ, hrat]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp [hD]
    refine ⟨by rw [hD1]; exact mul_ne_zero hstep hD, ?_⟩
    rw [Function.iterate_succ_apply', mobiusApply_apply, ← hN_succ, hD1, hrat]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hD, hstep]

/-- If `M = mobiusMatrix a b c d` satisfies `M ^ n = 1` and `z₀ : ℂ` avoids the poles
`c * g^[r](z₀) + d = 0` for all `r < n`, then `(mobiusApply a b c d)^[n] z₀ = z₀`. -/
theorem mobiusIterate_eq_of_matrix_pow {a b c d : ℂ} {n : ℕ}
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    {z₀ : ℂ} (hreg : ∀ r < n, c * (mobiusApply a b c d)^[r] z₀ + d ≠ 0) :
    (mobiusApply a b c d)^[n] z₀ = z₀ := by
  rw [(mobiusIterate_eq_div_of_reg hreg).2]
  simp [mobiusNumPoly, mobiusDenPoly, hMn]

end MobiusBasics

/-! ### 2. Zariski Closedness and Regular Periodic Orbit Separation -/

section MobiusOrbits

private lemma isClosed_ncZeroCoordsAt_mobiusFreePoly (a b c d : ℂ) (N : ℕ) [NeZero N] :
    @IsClosed (Fin 2 × Fin N × Fin N → ℂ) (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))
      (ncZeroCoordsAt N {mobiusFreePoly a b c d}) := by
  let Xg : Matrix (Fin N) (Fin N) (MvPolynomial (Fin 2 × Fin N × Fin N) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (0, i, j)
  let Yg : Matrix (Fin N) (Fin N) (MvPolynomial (Fin 2 × Fin N × Fin N) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (1, i, j)
  let Eg : Matrix (Fin N) (Fin N) (MvPolynomial (Fin 2 × Fin N × Fin N) ℂ) :=
    (Matrix.of fun i j ↦ MvPolynomial.C c * Yg i j + if i = j then MvPolynomial.C d else 0) *
      Xg * Yg -
    (Matrix.of fun i j ↦ MvPolynomial.C a * Yg i j + if i = j then MvPolynomial.C b else 0) * Xg
  have heq : ncZeroCoordsAt N {mobiusFreePoly a b c d} =
      MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range fun p : Fin N × Fin N ↦ Eg p.1 p.2)) := by
    ext z
    rw [mem_ncZeroCoordsAt_iff, MvPolynomial.mem_zeroLocus_iff]
    have hrhs : (∀ p ∈ Ideal.span (Set.range fun p : Fin N × Fin N ↦ Eg p.1 p.2),
        MvPolynomial.aeval z p = 0) ↔
        ∀ i j : Fin N, MvPolynomial.eval z (Eg i j) = 0 := by
      change Ideal.span (Set.range fun p : Fin N × Fin N ↦ Eg p.1 p.2) ≤
        RingHom.ker (MvPolynomial.aeval z).toRingHom ↔ _
      rw [Ideal.span_le, Set.range_subset_iff]
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_def, Prod.forall]
      rfl
    rw [hrhs]
    simp only [Set.mem_singleton_iff, forall_eq, lift_mobiusFreePoly]
    have heval (i j : Fin N) :
        MvPolynomial.eval z (Eg i j) =
          (((c • Matrix.of fun i' j' ↦ z (1, i', j')) + d • 1) *
            (Matrix.of fun i' j' ↦ z (0, i', j')) *
            (Matrix.of fun i' j' ↦ z (1, i', j')) -
            ((a • Matrix.of fun i' j' ↦ z (1, i', j')) + b • 1) *
            (Matrix.of fun i' j' ↦ z (0, i', j'))) i j := by
      simp [Eg, Xg, Yg, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, apply_ite (MvPolynomial.eval z)]
    exact ⟨fun h i j ↦ by rw [heval, h]; rfl,
      fun h ↦ by ext i j; rw [← heval]; exact h i j⟩
  rw [heq]
  exact isClosed_affineZariski_zeroLocus _

private noncomputable def mobiusRegPoly (a b c d : ℂ) (n : ℕ) : Polynomial ℂ :=
  (∏ r ∈ Finset.range n, mobiusDenPoly a b c d r) *
    ∏ r ∈ Finset.Ioo 0 n, (mobiusNumPoly a b c d r - Polynomial.X * mobiusDenPoly a b c d r)

private lemma mobiusRegPoly_ne_zero_of_nonScalar {a b c d : ℂ} {k : ℕ}
    (hdet : (mobiusMatrix a b c d).det ≠ 0)
    (hnonscalar : ∀ r, 0 < r → r < k → ∀ μ : ℂ, (mobiusMatrix a b c d) ^ r ≠ μ • 1) :
    mobiusRegPoly a b c d k ≠ 0 := by
  simp only [mobiusRegPoly, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine ⟨fun r _ hD0 ↦ ?_, fun r hr hN0 ↦ ?_⟩
  · have h10 : ((mobiusMatrix a b c d) ^ r) 1 0 = 0 := by
      have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hD0
      simpa [mobiusDenPoly] using hc1
    have h11 : ((mobiusMatrix a b c d) ^ r) 1 1 = 0 := by
      have hc0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hD0
      simpa [mobiusDenPoly] using hc0
    have hdetr : ((mobiusMatrix a b c d) ^ r).det ≠ 0 := by
      rw [Matrix.det_pow]; exact pow_ne_zero r hdet
    apply hdetr
    rw [Matrix.det_fin_two, h10, h11, mul_zero, mul_zero, sub_zero]
  · obtain ⟨hr0, hrk⟩ := Finset.mem_Ioo.mp hr
    have hc0 : ((mobiusMatrix a b c d) ^ r) 0 1 = 0 := by
      have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hN0
      simpa [mobiusNumPoly, mobiusDenPoly] using h
    have hc1 : ((mobiusMatrix a b c d) ^ r) 0 0 - ((mobiusMatrix a b c d) ^ r) 1 1 = 0 := by
      have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hN0
      simpa [mobiusNumPoly, mobiusDenPoly] using h
    have hc2 : -((mobiusMatrix a b c d) ^ r) 1 0 = 0 := by
      have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) hN0
      simpa [mobiusNumPoly, mobiusDenPoly, mul_add, add_mul, mul_assoc, ← sq] using h
    have h00_11 : ((mobiusMatrix a b c d) ^ r) 0 0 = ((mobiusMatrix a b c d) ^ r) 1 1 :=
      sub_eq_zero.mp hc1
    have h10 : ((mobiusMatrix a b c d) ^ r) 1 0 = 0 := neg_eq_zero.mp hc2
    apply hnonscalar r hr0 hrk (((mobiusMatrix a b c d) ^ r) 0 0)
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc0, h10, h00_11]

private lemma reg_of_mobiusRegPoly_eval_ne_zero {a b c d z : ℂ} {n : ℕ}
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    (hz : (mobiusRegPoly a b c d n).eval z ≠ 0) :
    ∀ r < n, c * (mobiusApply a b c d)^[r] z + d ≠ 0 := by
  have hD_lt : ∀ r < n, (mobiusDenPoly a b c d r).eval z ≠ 0 := by
    simp only [mobiusRegPoly, Polynomial.eval_mul, Polynomial.eval_prod] at hz
    intro r hr
    exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) r (Finset.mem_range.mpr hr)
  have hD_le : ∀ k ≤ n, (mobiusDenPoly a b c d k).eval z ≠ 0 := by
    intro k hk
    by_cases hlt : k < n
    · exact hD_lt k hlt
    · have heq : k = n := by omega
      rw [heq]; simp [mobiusDenPoly, hMn]
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · intro hr
      simpa [mobiusDenPoly] using hD_le 1 hr
    · intro hr
      obtain ⟨hD_succ_ne, hrat⟩ := mobiusIterate_eq_div_of_reg (z := z) fun s hs ↦
        ih s hs (hs.trans hr)
      obtain ⟨_, hD_succ⟩ := mobiusNumDen_succ a b c d (r + 1)
      intro h0; apply hD_le (r + 2) (by omega); rw [← hD_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hrat] at h0; field_simp [hD_succ_ne] at h0; linear_combination h0

private lemma per_of_mobiusRegPoly_eval_ne_zero {a b c d z : ℂ} {n : ℕ}
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    (hz : (mobiusRegPoly a b c d n).eval z ≠ 0) {r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    (mobiusApply a b c d)^[r] z ≠ z := by
  have hz' := hz
  simp only [mobiusRegPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X] at hz'
  have hnum := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz') r
    (Finset.mem_Ioo.mpr ⟨hr0, hrn⟩)
  obtain ⟨hD, hrat⟩ := mobiusIterate_eq_div_of_reg fun s hs ↦
    reg_of_mobiusRegPoly_eval_ne_zero hMn hz s (hs.trans hrn)
  intro heq; apply hnum; rw [hrat, div_eq_iff hD] at heq; linear_combination heq

private lemma mobiusIterate_add_mod {a b c d z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    (hz : (mobiusRegPoly a b c d n).eval z ≠ 0) (k₁ k₂ : ℕ) :
    (mobiusApply a b c d)^[k₁ + k₂] z = (mobiusApply a b c d)^[(k₁ + k₂) % n] z := by
  have hreg_all : ∀ k, c * (mobiusApply a b c d)^[k] z + d ≠ 0 := by
    have hper_n := mobiusIterate_eq_of_matrix_pow hMn (reg_of_mobiusRegPoly_eval_ne_zero hMn hz)
    have hmod : ∀ k, (mobiusApply a b c d)^[k] z = (mobiusApply a b c d)^[k % n] z := fun k ↦ by
      obtain ⟨q, r, hqr, hrn⟩ : ∃ q r, k = n * q + r ∧ r < n :=
        ⟨k / n, k % n, (Nat.div_add_mod k n).symm, Nat.mod_lt k hn⟩
      have hr_mod : k % n = r := by
        rw [hqr, Nat.mul_add_mod, Nat.mod_eq_of_lt hrn]
      rw [hr_mod, hqr, Nat.add_comm, Function.iterate_add_apply]
      clear hqr
      congr 1
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper_n, ih]
    intro k; rw [hmod k]; exact reg_of_mobiusRegPoly_eval_ne_zero hMn hz (k % n) (Nat.mod_lt k hn)
  obtain ⟨_, h1⟩ := mobiusIterate_eq_div_of_reg fun r _ ↦ hreg_all r
  obtain ⟨_, h2⟩ := mobiusIterate_eq_div_of_reg fun r _ ↦ hreg_all r
  rw [h1, h2]
  have hpow : (mobiusMatrix a b c d) ^ (k₁ + k₂) =
      (mobiusMatrix a b c d) ^ ((k₁ + k₂) % n) := by
    conv_lhs => rw [← Nat.div_add_mod (k₁ + k₂) n, pow_add, pow_mul, hMn, one_pow, one_mul]
  simp [mobiusNumPoly, mobiusDenPoly, hpow]

private lemma exists_distinct_mobius_orbits {a b c d : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    (hF_ne : mobiusRegPoly a b c d n ≠ 0) (k : ℕ) :
    ∃ ySeed : Fin k → ℂ,
      (∀ u, (mobiusRegPoly a b c d n).eval (ySeed u) ≠ 0) ∧
      ∀ u₁ u₂ r₁ r₂, r₁ < n → r₂ < n →
        (mobiusApply a b c d)^[r₁] (ySeed u₁) = (mobiusApply a b c d)^[r₂] (ySeed u₂) →
        u₁ = u₂ ∧ r₁ = r₂ := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun u ↦ u.elim0, fun u ↦ u.elim0⟩
  | succ k ih =>
    obtain ⟨yP, hyPF, hyPInj⟩ := ih
    let bad : Finset ℂ := (mobiusRegPoly a b c d n).roots.toFinset ∪
      (Finset.univ ×ˢ Finset.range n).image fun p : Fin k × ℕ ↦
        (mobiusApply a b c d)^[p.2] (yP p.1)
    obtain ⟨yN, hyN⟩ := Set.infinite_univ.exists_notMem_finset bad
    simp only [bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq,
      Finset.mem_image, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and,
      not_or, not_and, not_exists] at hyN
    have hyNF : (mobiusRegPoly a b c d n).eval yN ≠ 0 := fun h0 ↦ hyN.2.1 hF_ne h0
    refine ⟨Fin.snoc yP yN, ?_, ?_⟩
    · intro u
      refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [Fin.snoc_last]; exact hyNF
      · rw [Fin.snoc_castSucc]; exact hyPF u'
    · have hsame {z : ℂ} (hz : (mobiusRegPoly a b c d n).eval z ≠ 0)
          {r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n)
          (heq : (mobiusApply a b c d)^[r₁] z = (mobiusApply a b c d)^[r₂] z) : r₁ = r₂ := by
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · exfalso
          have h1 := congrArg ((mobiusApply a b c d)^[n - r₁]) heq
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hr₁.le,
            mobiusIterate_eq_of_matrix_pow hMn (reg_of_mobiusRegPoly_eval_ne_zero hMn hz),
            mobiusIterate_add_mod hn hMn hz] at h1
          have hpos : 0 < (n - r₁ + r₂) % n := by
            have hsplit : n - r₁ + r₂ = n + (r₂ - r₁) := by omega
            rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          exact per_of_mobiusRegPoly_eval_ne_zero hMn hz hpos (Nat.mod_lt _ hn) h1.symm
        · rfl
        · exfalso
          have h1 := congrArg ((mobiusApply a b c d)^[n - r₂]) heq
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hr₂.le,
            mobiusIterate_eq_of_matrix_pow hMn (reg_of_mobiusRegPoly_eval_ne_zero hMn hz),
            mobiusIterate_add_mod hn hMn hz] at h1
          have hpos : 0 < (n - r₂ + r₁) % n := by
            have hsplit : n - r₂ + r₁ = n + (r₁ - r₂) := by omega
            rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          exact per_of_mobiusRegPoly_eval_ne_zero hMn hz hpos (Nat.mod_lt _ hn) h1
      have hcross {u' : Fin k} {r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n)
          (heq : (mobiusApply a b c d)^[r₁] (yP u') = (mobiusApply a b c d)^[r₂] yN) : False := by
        have h1 := congrArg ((mobiusApply a b c d)^[n - r₂]) heq
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hr₂.le,
          mobiusIterate_eq_of_matrix_pow hMn (reg_of_mobiusRegPoly_eval_ne_zero hMn hyNF),
          mobiusIterate_add_mod hn hMn (hyPF u')] at h1
        exact hyN.2.2 (u', (n - r₂ + r₁) % n) (Nat.mod_lt _ hn) h1
      intro u₁ u₂ r₁ r₂ hr₁ hr₂ heq
      revert heq
      refine Fin.lastCases ?_ ?_ u₁ <;> refine Fin.lastCases ?_ ?_ u₂
      · intro heq
        rw [Fin.snoc_last] at heq; exact ⟨rfl, hsame hyNF hr₁ hr₂ heq⟩
      · intro u₂' heq
        rw [Fin.snoc_last, Fin.snoc_castSucc] at heq; exact absurd heq.symm (hcross hr₂ hr₁)
      · intro u₁' heq
        rw [Fin.snoc_castSucc, Fin.snoc_last] at heq; exact absurd heq (hcross hr₁ hr₂)
      · intro u₁' u₂' heq
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
        obtain ⟨hu, hr⟩ := hyPInj _ _ r₁ r₂ hr₁ hr₂ heq
        exact ⟨congrArg Fin.castSucc hu, hr⟩

end MobiusOrbits

/-! ### 3. Unipotent Conjugation Calculus and Jacobian Row Identities -/

section UnipotentJacobian

private lemma nilpotent_of_strictTri {R : Type*} [Ring R] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (hA : ∀ i j : Fin N, i.1 ≤ j.1 → A i j = 0) :
    A ^ N = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin N, i.1 < j.1 + k → (A ^ k) i j = 0 := by
    intro k; induction k with
    | zero => intro i j hij; rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ by subst h; omega
    | succ k ih =>
      intro i j hij; rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i.1 ≤ l.1
      · rw [hA i l hil, zero_mul]
      · rw [ih l j (by omega), mul_zero]
  ext i j; exact hstep N i j (Nat.lt_add_left (j : ℕ) i.2)

private lemma one_add_mul_geom_eq_one {R : Type*} [Ring R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (hAN : A ^ N = 0) :
    (1 + A) * (∑ k ∈ Finset.range N, (-A) ^ k) = 1 ∧
      (∑ k ∈ Finset.range N, (-A) ^ k) * (1 + A) = 1 := by
  have hnegN : (-A) ^ N = 0 := by
    have hpow : ∀ k : ℕ, (-A) ^ k = (-1 : R) ^ k • A ^ k := fun k ↦ by
      induction k with
      | zero => simp only [pow_zero, one_smul]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ, pow_succ, mul_smul, smul_mul_assoc, mul_neg,
          ← neg_one_smul R (A ^ k * A)]
    rw [hpow, hAN, smul_zero]
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range N, A * (-A) ^ k =
        -(∑ k ∈ Finset.range N, (-A) ^ (k + 1)) := by
      calc ∑ k ∈ Finset.range N, A * (-A) ^ k
          = ∑ k ∈ Finset.range N, -((-A) ^ (k + 1)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', neg_mul, neg_neg]
        _ = -(∑ k ∈ Finset.range N, (-A) ^ (k + 1)) := by rw [Finset.sum_neg_distrib]
    rw [hsum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun k ↦ (-A) ^ k) N, pow_zero, hnegN, sub_zero]
  · rw [mul_add, mul_one, Finset.sum_mul]
    have hsum : ∑ k ∈ Finset.range N, (-A) ^ k * A =
        -(∑ k ∈ Finset.range N, (-A) ^ (k + 1)) := by
      calc ∑ k ∈ Finset.range N, (-A) ^ k * A
          = ∑ k ∈ Finset.range N, -((-A) ^ (k + 1)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ, mul_neg, neg_neg]
        _ = -(∑ k ∈ Finset.range N, (-A) ^ (k + 1)) := by rw [Finset.sum_neg_distrib]
    rw [hsum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun k ↦ (-A) ^ k) N, pow_zero, hnegN, sub_zero]

private lemma eval_mapMatrix_pderiv_mul {σ : Type*} {N : ℕ} (v : σ → ℂ)
    (B C : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ)) (s : σ) :
    (MvPolynomial.eval v).mapMatrix ((B * C).map (MvPolynomial.pderiv s)) =
      (MvPolynomial.eval v).mapMatrix (B.map (MvPolynomial.pderiv s)) *
        (MvPolynomial.eval v).mapMatrix C +
      (MvPolynomial.eval v).mapMatrix B *
        (MvPolynomial.eval v).mapMatrix (C.map (MvPolynomial.pderiv s)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    Derivation.leibniz, map_sum, map_add, map_mul, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma conj_pderiv_entry_of_eval_eq_one {σ : Type*} {N : ℕ} (v : σ → ℂ)
    {Ppoly Pinv : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ)}
    (hP_inv : Ppoly * Pinv = 1)
    (hPv : (MvPolynomial.eval v).mapMatrix Ppoly = 1)
    (hPiv : (MvPolynomial.eval v).mapMatrix Pinv = 1)
    (A : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ)) (s : σ) (i j : Fin N) :
    (MvPolynomial.eval v).mapMatrix ((Ppoly * A * Pinv).map (MvPolynomial.pderiv s)) i j =
      ((MvPolynomial.eval v).mapMatrix (Ppoly.map (MvPolynomial.pderiv s)) *
          ((MvPolynomial.eval v).mapMatrix A)) i j -
        (((MvPolynomial.eval v).mapMatrix A) *
          (MvPolynomial.eval v).mapMatrix (Ppoly.map (MvPolynomial.pderiv s))) i j +
        (MvPolynomial.eval v).mapMatrix (A.map (MvPolynomial.pderiv s)) i j := by
  have hP_der :
      (MvPolynomial.eval v).mapMatrix (Pinv.map (MvPolynomial.pderiv s)) =
        -(MvPolynomial.eval v).mapMatrix (Ppoly.map (MvPolynomial.pderiv s)) := by
    have hd :
        (MvPolynomial.eval v).mapMatrix ((Ppoly * Pinv).map (MvPolynomial.pderiv s)) = 0 := by
      rw [hP_inv]; ext a b'
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs <;> simp
    rw [eval_mapMatrix_pderiv_mul, hPv, hPiv, Matrix.mul_one, Matrix.one_mul] at hd
    exact eq_neg_of_add_eq_zero_right hd
  have hconj :
      (MvPolynomial.eval v).mapMatrix ((Ppoly * A * Pinv).map (MvPolynomial.pderiv s)) =
        (MvPolynomial.eval v).mapMatrix (Ppoly.map (MvPolynomial.pderiv s)) *
          ((MvPolynomial.eval v).mapMatrix A) -
        ((MvPolynomial.eval v).mapMatrix A) *
          (MvPolynomial.eval v).mapMatrix (Ppoly.map (MvPolynomial.pderiv s)) +
        (MvPolynomial.eval v).mapMatrix (A.map (MvPolynomial.pderiv s)) := by
    rw [eval_mapMatrix_pderiv_mul, eval_mapMatrix_pderiv_mul, map_mul, hPv, hPiv, hP_der]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg]
    exact add_sub_right_comm _ _ _
  rw [hconj]; rfl

private noncomputable def unipotentL (N : ℕ) (τ : Type*) :
    Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ) :=
  Matrix.of fun i j ↦ if h : j < i then MvPolynomial.X (Sum.inl ⟨(i, j), ne_of_gt h⟩) else 0

private noncomputable def unipotentU (N : ℕ) (τ : Type*) :
    Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ) :=
  Matrix.of fun i j ↦ if h : i < j then MvPolynomial.X (Sum.inl ⟨(i, j), ne_of_lt h⟩) else 0

private noncomputable def unipotentP (N : ℕ) (τ : Type*) :
    Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ) :=
  (1 + unipotentL N τ) * (1 + unipotentU N τ)

private noncomputable def unipotentPinv (N : ℕ) (τ : Type*) :
    Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ) :=
  (∑ k ∈ Finset.range N, (-unipotentU N τ) ^ k) * (∑ k ∈ Finset.range N, (-unipotentL N τ) ^ k)

private lemma unipotentP_mul_inv (N : ℕ) (τ : Type*) :
    unipotentP N τ * unipotentPinv N τ = 1 ∧ unipotentPinv N τ * unipotentP N τ = 1 := by
  have hLN : (unipotentL N τ) ^ N = 0 := nilpotent_of_strictTri _ fun i j hij ↦ by
    dsimp only [unipotentL, Matrix.of_apply]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hij)
  have hUN : (unipotentU N τ) ^ N = 0 := by
    have hUT : (unipotentU N τ)ᵀ ^ N = 0 := nilpotent_of_strictTri _ fun i j hij ↦ by
      dsimp only [Matrix.transpose_apply, unipotentU, Matrix.of_apply]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hij)
    rw [← Matrix.transpose_inj, Matrix.transpose_pow, hUT, Matrix.transpose_zero]
  obtain ⟨hL1, hL2⟩ := one_add_mul_geom_eq_one (unipotentL N τ) hLN
  obtain ⟨hU1, hU2⟩ := one_add_mul_geom_eq_one (unipotentU N τ) hUN
  refine ⟨?_, ?_⟩
  · calc unipotentP N τ * unipotentPinv N τ
        = (1 + unipotentL N τ) * ((1 + unipotentU N τ) *
            (∑ k ∈ Finset.range N, (-unipotentU N τ) ^ k)) *
            (∑ k ∈ Finset.range N, (-unipotentL N τ) ^ k) := by
          simp only [unipotentP, unipotentPinv, Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hL1]
  · calc unipotentPinv N τ * unipotentP N τ
        = (∑ k ∈ Finset.range N, (-unipotentU N τ) ^ k) *
            ((∑ k ∈ Finset.range N, (-unipotentL N τ) ^ k) * (1 + unipotentL N τ)) *
            (1 + unipotentU N τ) := by
          simp only [unipotentP, unipotentPinv, Matrix.mul_assoc]
      _ = 1 := by rw [hL2, Matrix.mul_one, hU2]

private lemma eval_unipotentP_eq_one {N : ℕ} {τ : Type*}
    {v : ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) → ℂ} (hv : ∀ p, v (Sum.inl p) = 0) :
    (MvPolynomial.eval v).mapMatrix (unipotentP N τ) = 1 := by
  have hLv : (MvPolynomial.eval v).mapMatrix (unipotentL N τ) = 0 := by
    ext a b'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unipotentL, Matrix.of_apply,
      Matrix.zero_apply]
    split_ifs <;> simp [hv]
  have hUv : (MvPolynomial.eval v).mapMatrix (unipotentU N τ) = 0 := by
    ext a b'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unipotentU, Matrix.of_apply,
      Matrix.zero_apply]
    split_ifs <;> simp [hv]
  dsimp only [unipotentP]
  rw [map_mul, map_add, map_add, map_one, hLv, hUv, add_zero, mul_one]

private lemma eval_unipotentPinv_eq_one {N : ℕ} {τ : Type*}
    {v : ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) → ℂ} (hv : ∀ p, v (Sum.inl p) = 0) :
    (MvPolynomial.eval v).mapMatrix (unipotentPinv N τ) = 1 := by
  have h1 : ((MvPolynomial.eval v).mapMatrix (unipotentP N τ)) *
      ((MvPolynomial.eval v).mapMatrix (unipotentPinv N τ)) = 1 := by
    rw [← map_mul, (unipotentP_mul_inv N τ).1, map_one]
  rwa [eval_unipotentP_eq_one hv, Matrix.one_mul] at h1

private lemma eval_pderiv_unipotentP {N : ℕ} {τ : Type*}
    {v : ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) → ℂ} (hv : ∀ p, v (Sum.inl p) = 0)
    (s : {p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) (i j : Fin N) :
    (MvPolynomial.eval v).mapMatrix ((unipotentP N τ).map (MvPolynomial.pderiv s)) i j =
      match s with
      | Sum.inl p => if i = p.1.1 ∧ j = p.1.2 then 1 else 0
      | Sum.inr _ => 0 := by
  classical
  have hLv : (MvPolynomial.eval v).mapMatrix (unipotentL N τ) = 0 := by
    ext a b'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unipotentL, Matrix.of_apply,
      Matrix.zero_apply]
    split_ifs <;> simp [hv]
  have hUv : (MvPolynomial.eval v).mapMatrix (unipotentU N τ) = 0 := by
    ext a b'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unipotentU, Matrix.of_apply,
      Matrix.zero_apply]
    split_ifs <;> simp [hv]
  have hP_exp : unipotentP N τ = 1 + unipotentL N τ + unipotentU N τ +
      unipotentL N τ * unipotentU N τ := by
    dsimp only [unipotentP]; noncomm_ring
  have hLUd : (MvPolynomial.eval v).mapMatrix
      ((unipotentL N τ * unipotentU N τ).map (MvPolynomial.pderiv s)) = 0 := by
    rw [eval_mapMatrix_pderiv_mul, hLv, hUv, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hsum : (MvPolynomial.eval v).mapMatrix ((unipotentP N τ).map (MvPolynomial.pderiv s)) =
      (MvPolynomial.eval v).mapMatrix ((unipotentL N τ).map (MvPolynomial.pderiv s)) +
        (MvPolynomial.eval v).mapMatrix ((unipotentU N τ).map (MvPolynomial.pderiv s)) := by
    rw [hP_exp]; ext a b'
    have h1a : MvPolynomial.eval v
        (MvPolynomial.pderiv s ((1 : Matrix (Fin N) (Fin N) _) a b')) = 0 := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    have hLUa : MvPolynomial.eval v
        (MvPolynomial.pderiv s ((unipotentL N τ * unipotentU N τ) a b')) = 0 :=
      congr_fun (congr_fun hLUd a) b'
    simp [h1a, hLUa]
  rw [hsum, Matrix.add_apply]
  rcases s with ⟨⟨pi, pj⟩, hpne⟩ | s'
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unipotentL, unipotentU, Matrix.of_apply]
    by_cases h1 : j < i
    · have h2 : ¬ i < j := by omega
      simp only [h1, h2, ↓reduceDIte, map_zero, add_zero, MvPolynomial.pderiv_X,
        Pi.single_apply, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq,
        apply_ite (MvPolynomial.eval v), map_one]
    · by_cases h2 : i < j
      · simp only [h1, h2, ↓reduceDIte, map_zero, zero_add, MvPolynomial.pderiv_X,
          Pi.single_apply, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq,
          apply_ite (MvPolynomial.eval v), map_one]
      · simp only [h1, h2, ↓reduceDIte, map_zero, add_zero]
        have hij : i = j := by omega
        symm; exact ite_eq_right_iff.mpr fun ⟨hpi, hpj⟩ ↦
          False.elim (hpne (hpi.symm.trans (hij.trans hpj)))
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unipotentL, unipotentU, Matrix.of_apply]
    split_ifs <;> simp

private lemma mobius_jacobi_offDiag_row {N : ℕ} {τ : Type*} [DecidableEq τ]
    {Pmap Dmap : (Fin 2 × Fin N × Fin N) → MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ}
    {Q : MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ}
    {Y₀sub : Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ)}
    {v : ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) → ℂ} {dN : Fin N → ℂ}
    (hv_inl : ∀ p, v (Sum.inl p) = 0) (hvQ : MvPolynomial.eval v Q ≠ 0)
    (hY₀_diag : (MvPolynomial.eval v).mapMatrix Y₀sub = MvPolynomial.eval v Q • Matrix.diagonal dN)
    (q : {p : Fin N × Fin N // p.1 ≠ p.2})
    (hP_q : Pmap (1, q.1.1, q.1.2) =
      (unipotentP N τ * Y₀sub * unipotentPinv N τ) q.1.1 q.1.2)
    (hD_q : Dmap (1, q.1.1, q.1.2) = Q)
    (hY₀_der : ∀ s, (MvPolynomial.eval v).mapMatrix (Y₀sub.map (MvPolynomial.pderiv s))
      q.1.1 q.1.2 = 0)
    (s : {p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) :
    ratJacobiMatrixAt Pmap Dmap v (1, q.1.1, q.1.2) s =
      if s = Sum.inl q then dN q.1.2 - dN q.1.1 else 0 := by
  have hPv := eval_unipotentP_eq_one hv_inl
  have hPiv := eval_unipotentPinv_eq_one hv_inl
  have hYN_q : MvPolynomial.eval v (Pmap (1, q.1.1, q.1.2)) = 0 := by
    rw [hP_q]
    change ((MvPolynomial.eval v).mapMatrix (unipotentP N τ * Y₀sub * unipotentPinv N τ))
      q.1.1 q.1.2 = 0
    rw [map_mul, map_mul, hPv, hPiv, Matrix.one_mul, Matrix.mul_one, hY₀_diag,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ q.2, smul_zero]
  rw [ratJacobiMatrixAt_apply, hD_q, hYN_q, zero_mul, sub_zero, hP_q]
  have hd := conj_pderiv_entry_of_eval_eq_one v (unipotentP_mul_inv N τ).1 hPv hPiv Y₀sub s
    q.1.1 q.1.2
  have hYN_der :
      ((MvPolynomial.eval v).mapMatrix
        ((unipotentP N τ * Y₀sub * unipotentPinv N τ).map (MvPolynomial.pderiv s))) q.1.1 q.1.2 =
        if s = Sum.inl q then MvPolynomial.eval v Q * (dN q.1.2 - dN q.1.1) else 0 := by
    rw [hd, hY₀_der s, add_zero]
    simp only [Matrix.mul_apply, hY₀_diag, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, eval_pderiv_unipotentP hv_inl]
    rcases s with p | s'
    · by_cases hpq : p = q
      · subst p; simp only [↓reduceIte, and_self, mul_one]; ring
      · have hneq : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
          hpq (Subtype.ext (Prod.ext h1.symm h2.symm))
        simp only [hneq, ↓reduceIte, zero_mul, mul_zero, sub_self]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (Sum.inl.inj h) hpq).symm
    · simp only [reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, sub_self]
  change (((MvPolynomial.eval v).mapMatrix
    ((unipotentP N τ * Y₀sub * unipotentPinv N τ).map (MvPolynomial.pderiv s))) q.1.1 q.1.2 *
    MvPolynomial.eval v Q) / MvPolynomial.eval v Q ^ 2 = _
  rw [hYN_der]; split_ifs
  · field_simp [hvQ]
  · simp only [zero_mul, zero_div]

private lemma mobius_jacobi_diag_row {N : ℕ} {τ : Type*} [DecidableEq τ]
    {Pmap Dmap : (Fin 2 × Fin N × Fin N) → MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ}
    {Q : MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ}
    {Y₀sub : Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ)}
    {v : ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) → ℂ}
    (hv_inl : ∀ p, v (Sum.inl p) = 0) (hvQ : MvPolynomial.eval v Q ≠ 0)
    (k : Fin 2) (i : Fin N) (t₀ : τ)
    (hP_i : Pmap (k, i, i) = (unipotentP N τ * Y₀sub * unipotentPinv N τ) i i)
    (hD_i : Dmap (k, i, i) = Q)
    (hY₀_i : Y₀sub i i = MvPolynomial.X (Sum.inr t₀) * Q)
    (t : τ) :
    ratJacobiMatrixAt Pmap Dmap v (k, i, i) (Sum.inr t) = if t = t₀ then 1 else 0 := by
  have hPv := eval_unipotentP_eq_one hv_inl
  have hPiv := eval_unipotentPinv_eq_one hv_inl
  rw [ratJacobiMatrixAt_apply, hP_i, hD_i]
  have hd := conj_pderiv_entry_of_eval_eq_one v (unipotentP_mul_inv N τ).1 hPv hPiv Y₀sub
    (Sum.inr t) i i
  have hYN_ev : MvPolynomial.eval v ((unipotentP N τ * Y₀sub * unipotentPinv N τ) i i) =
      MvPolynomial.eval v (MvPolynomial.X (Sum.inr t₀) * Q) := by
    change ((MvPolynomial.eval v).mapMatrix (unipotentP N τ * Y₀sub * unipotentPinv N τ)) i i = _
    rw [map_mul, map_mul, hPv, hPiv, Matrix.one_mul, Matrix.mul_one]
    change MvPolynomial.eval v (Y₀sub i i) = _
    rw [hY₀_i]
  have hYN_der :
      MvPolynomial.eval v
        (MvPolynomial.pderiv (Sum.inr t) ((unipotentP N τ * Y₀sub * unipotentPinv N τ) i i)) =
      MvPolynomial.eval v (MvPolynomial.pderiv (Sum.inr t) (MvPolynomial.X (Sum.inr t₀) * Q)) := by
    change ((MvPolynomial.eval v).mapMatrix
      ((unipotentP N τ * Y₀sub * unipotentPinv N τ).map (MvPolynomial.pderiv (Sum.inr t)))) i i = _
    rw [hd]
    have hP0 : (MvPolynomial.eval v).mapMatrix
        ((unipotentP N τ).map (MvPolynomial.pderiv (Sum.inr t))) = 0 := by
      ext a b'; exact eval_pderiv_unipotentP hv_inl (Sum.inr t) a b'
    rw [hP0, Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add]
    simp [hY₀_i]
  rw [hYN_ev, hYN_der, Derivation.leibniz, MvPolynomial.pderiv_X]
  simp only [map_add, map_mul, smul_eq_mul, Pi.single_apply, Sum.inr.injEq]
  by_cases htu : t = t₀
  · subst t; simp only [↓reduceIte, map_one, mul_one]; field_simp [hvQ]; ring
  · have htu' : t₀ ≠ t := Ne.symm htu
    simp only [htu, htu', ↓reduceIte, map_zero]; ring

private lemma mobius_jacobi_shift_row {N : ℕ} {τ : Type*} [DecidableEq τ]
    {Pmap Dmap : (Fin 2 × Fin N × Fin N) → MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ}
    {Q : MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ}
    {X₀sub : Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) ℂ)}
    {v : ({p : Fin N × Fin N // p.1 ≠ p.2} ⊕ τ) → ℂ}
    (hv_inl : ∀ p, v (Sum.inl p) = 0) (hvQ : MvPolynomial.eval v Q ≠ 0)
    (i j : Fin N) (ur : τ)
    (hP_ij : Pmap (0, i, j) = Q * (unipotentP N τ * X₀sub * unipotentPinv N τ) i j)
    (hD_ij : Dmap (0, i, j) = Q)
    (hX₀_ij : X₀sub i j = MvPolynomial.X (Sum.inr ur))
    (t : τ) :
    ratJacobiMatrixAt Pmap Dmap v (0, i, j) (Sum.inr t) = if t = ur then 1 else 0 := by
  have hPv := eval_unipotentP_eq_one hv_inl
  have hPiv := eval_unipotentPinv_eq_one hv_inl
  rw [ratJacobiMatrixAt_apply, hP_ij, hD_ij]
  have hd := conj_pderiv_entry_of_eval_eq_one v (unipotentP_mul_inv N τ).1 hPv hPiv X₀sub
    (Sum.inr t) i j
  have hP0 : (MvPolynomial.eval v).mapMatrix
      ((unipotentP N τ).map (MvPolynomial.pderiv (Sum.inr t))) = 0 := by
    ext a b'; exact eval_pderiv_unipotentP hv_inl (Sum.inr t) a b'
  have hXN_der :
      MvPolynomial.eval v
        (MvPolynomial.pderiv (Sum.inr t) ((unipotentP N τ * X₀sub * unipotentPinv N τ) i j)) =
      if t = ur then 1 else 0 := by
    change ((MvPolynomial.eval v).mapMatrix
      ((unipotentP N τ * X₀sub * unipotentPinv N τ).map (MvPolynomial.pderiv (Sum.inr t)))) i j = _
    rw [hd, hP0, Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add]
    simp [hX₀_ij, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (MvPolynomial.eval v),
      eq_comm]
  simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hXN_der]
  have hnum :
      (MvPolynomial.eval v Q * (if t = ur then 1 else 0) +
        MvPolynomial.eval v ((unipotentP N τ * X₀sub * unipotentPinv N τ) i j) *
          MvPolynomial.eval v (MvPolynomial.pderiv (Sum.inr t) Q)) *
        MvPolynomial.eval v Q -
      MvPolynomial.eval v Q *
        MvPolynomial.eval v ((unipotentP N τ * X₀sub * unipotentPinv N τ) i j) *
        MvPolynomial.eval v (MvPolynomial.pderiv (Sum.inr t) Q) =
      MvPolynomial.eval v Q ^ 2 * (if t = ur then 1 else 0) := by ring
  rw [hnum]; split_ifs
  · field_simp [hvQ]
  · simp only [mul_zero, zero_div]

end UnipotentJacobian

/-! ### 4. Krull Dimension Lower Bound and Involution Witness -/

section MobiusDimensionBound

private lemma conj_eval_mobiusFreePoly {N : ℕ} (a b c d : ℂ)
    (Px Pxi X₀x Y₀x : Matrix (Fin N) (Fin N) ℂ)
    (hPx_inv : Px * Pxi = 1 ∧ Pxi * Px = 1)
    (hdiag_eq : (c • Y₀x + d • 1) * X₀x * Y₀x - (a • Y₀x + b • 1) * X₀x = 0) :
    (c • (Px * Y₀x * Pxi) + d • 1) * (Px * X₀x * Pxi) * (Px * Y₀x * Pxi) -
      (a • (Px * Y₀x * Pxi) + b • 1) * (Px * X₀x * Pxi) = 0 := by
  have hconj (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
      (Px * M₁ * Pxi) * (Px * M₂ * Pxi) = Px * (M₁ * M₂) * Pxi := by
    calc (Px * M₁ * Pxi) * (Px * M₂ * Pxi)
        = Px * M₁ * (Pxi * Px) * M₂ * Pxi := by simp only [Matrix.mul_assoc]
      _ = Px * (M₁ * M₂) * Pxi := by rw [hPx_inv.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hconj_lin (α β : ℂ) (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
      α • (Px * M₁ * Pxi) + β • (Px * M₂ * Pxi) = Px * (α • M₁ + β • M₂) * Pxi := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) = Px * 1 * Pxi := by rw [Matrix.mul_one, hPx_inv.1]
  conv_lhs =>
    rw [h1, hconj_lin c d, hconj_lin a b, hconj, hconj, hconj, ← Matrix.sub_mul, ← Matrix.mul_sub,
      hdiag_eq, Matrix.mul_zero, Matrix.zero_mul]

private lemma card_offDiag (N : ℕ) :
    Fintype.card {p : Fin N × Fin N // p.1 ≠ p.2} + N = N * N := by
  have hc := Fintype.card_subtype_compl (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
  have hdiag : Fintype.card {p : Fin N × Fin N // ¬ (p.1 ≠ p.2)} = N := by
    have e : Fin N ≃ {p : Fin N × Fin N // ¬ (p.1 ≠ p.2)} :=
      { toFun := fun i ↦ ⟨(i, i), not_not.mpr rfl⟩, invFun := fun p ↦ p.1.1,
        left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨i, j⟩, hp⟩ ↦ by
          have hij : i = j := not_not.mp hp
          subst hij; rfl }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hle : Fintype.card {p : Fin N × Fin N // p.1 ≠ p.2} ≤ N * N :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fin])
  rw [Fintype.card_prod, Fintype.card_fin, hdiag] at hc
  omega

private lemma le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_of_regPoly
    {a b c d : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    (hF_ne : mobiusRegPoly a b c d n ≠ 0)
    (N : ℕ) [NeZero N] :
    ((N ^ 2 + N / n : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt N {mobiusFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _
          (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))) := by
  classical
  let g := mobiusApply a b c d
  let m := N / n
  let r₀ := N % n
  have hmn : m * n + r₀ = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N n
  obtain ⟨ySeed, hyF, hyInj⟩ :=
    exists_distinct_mobius_orbits hn hMn hF_ne (m + r₀)
  let zSeed (u : Fin m) : ℂ := ySeed (Fin.castAdd r₀ u)
  let ζSeed (s : Fin r₀) : ℂ := ySeed (Fin.natAdd m s)
  let Idx := (Fin m × Fin n) ⊕ Fin r₀
  have hIdx_card : Fintype.card Idx = N := by
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact hmn
  let eIdx : Idx ≃ Fin N := Fintype.equivFinOfCardEq hIdx_card
  let OffDiag := {p : Fin N × Fin N // p.1 ≠ p.2}
  let τ := Fin m ⊕ Fin r₀ ⊕ (Fin m × Fin n)
  let σ := OffDiag ⊕ τ
  have hOff_card : Fintype.card OffDiag + N = N * N := card_offDiag N
  have hσ_card : Fintype.card σ = N ^ 2 + N / n := by
    simp only [σ, τ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hN1 : 1 ≤ N := NeZero.pos N; have hNsq : N ^ 2 = N * N := sq N
    change Fintype.card OffDiag + (m + (r₀ + m * n)) = N ^ 2 + m; omega
  let zVar (u : Fin m) : σ := Sum.inr (Sum.inl u)
  let ζVar (s : Fin r₀) : σ := Sum.inr (Sum.inr (Sum.inl s))
  let wVar (ur : Fin m × Fin n) : σ := Sum.inr (Sum.inr (Sum.inr ur))
  let numM (r : ℕ) (Z : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
    MvPolynomial.C (((mobiusMatrix a b c d) ^ r) 0 0) * Z +
      MvPolynomial.C (((mobiusMatrix a b c d) ^ r) 0 1)
  let denM (r : ℕ) (Z : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
    MvPolynomial.C (((mobiusMatrix a b c d) ^ r) 1 0) * Z +
      MvPolynomial.C (((mobiusMatrix a b c d) ^ r) 1 1)
  have hnum_eval (r : ℕ) (u : Fin m) (x : σ → ℂ) :
      MvPolynomial.eval x (numM r (MvPolynomial.X (zVar u))) =
        (mobiusNumPoly a b c d r).eval (x (zVar u)) := by simp [numM, mobiusNumPoly]
  have hden_eval (r : ℕ) (u : Fin m) (x : σ → ℂ) :
      MvPolynomial.eval x (denM r (MvPolynomial.X (zVar u))) =
        (mobiusDenPoly a b c d r).eval (x (zVar u)) := by simp [denM, mobiusDenPoly]
  have hstep_poly (r : Fin n) (Z : MvPolynomial σ ℂ) :
      let r' : Fin n := ⟨(r.1 + 1) % n, Nat.mod_lt _ hn⟩
      (MvPolynomial.C a * numM r.1 Z + MvPolynomial.C b * denM r.1 Z = numM r'.1 Z) ∧
        (MvPolynomial.C c * numM r.1 Z + MvPolynomial.C d * denM r.1 Z = denM r'.1 Z) := by
    dsimp only
    have hpow_r : (mobiusMatrix a b c d) ^ ((r.1 + 1) % n) =
        (mobiusMatrix a b c d) ^ (r.1 + 1) := by
      by_cases hlt : r.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : r.1 + 1 = n := by omega
        rw [heq, Nat.mod_self, pow_zero, hMn]
    dsimp only [numM, denM]; rw [hpow_r, pow_succ']
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mobiusMatrix_zero_zero, mobiusMatrix_zero_one,
      mobiusMatrix_one_zero, mobiusMatrix_one_one, map_add, map_mul]
    exact ⟨by ring, by ring⟩
  let Q : MvPolynomial σ ℂ := ∏ u : Fin m, ∏ r : Fin n, denM r.1 (MvPolynomial.X (zVar u))
  let Qomit (u : Fin m) (r : Fin n) : MvPolynomial σ ℂ :=
    ∏ p ∈ (Finset.univ : Finset (Fin m × Fin n)).erase (u, r),
      denM p.2.1 (MvPolynomial.X (zVar p.1))
  have hQ_prod (u : Fin m) (r : Fin n) : denM r.1 (MvPolynomial.X (zVar u)) * Qomit u r = Q := by
    dsimp only [Q, Qomit]
    rw [← Fintype.prod_prod_type
      (f := fun p : Fin m × Fin n ↦ denM p.2.1 (MvPolynomial.X (zVar p.1)))]
    convert Finset.mul_prod_erase Finset.univ
      (fun p : Fin m × Fin n ↦ denM p.2.1 (MvPolynomial.X (zVar p.1))) (Finset.mem_univ (u, r))
  let Ppoly := unipotentP N τ
  let Pinv := unipotentPinv N τ
  let X₀ : Matrix Idx Idx (MvPolynomial σ ℂ) :=
    Matrix.of fun α β ↦
      match α, β with
      | Sum.inl (u, r), Sum.inl (u', r') =>
        if u = u' ∧ r'.1 = (r.1 + 1) % n then MvPolynomial.X (wVar (u, r)) else 0
      | _, _ => 0
  let Y₀ : Matrix Idx Idx (MvPolynomial σ ℂ) :=
    Matrix.diagonal fun α ↦
      match α with
      | Sum.inl (u, r) => numM r.1 (MvPolynomial.X (zVar u)) * Qomit u r
      | Sum.inr s => MvPolynomial.X (ζVar s) * Q
  let X₀sub := X₀.submatrix eIdx.symm eIdx.symm
  let Y₀sub := Y₀.submatrix eIdx.symm eIdx.symm
  let XN := Ppoly * X₀sub * Pinv
  let YN := Ppoly * Y₀sub * Pinv
  let Pmap : (Fin 2 × Fin N × Fin N) → MvPolynomial σ ℂ := fun p ↦
    if p.1 = 0 then Q * XN p.2.1 p.2.2 else YN p.2.1 p.2.2
  let Dmap : (Fin 2 × Fin N × Fin N) → MvPolynomial σ ℂ := fun _ ↦ Q
  let Uopen : Set (σ → ℂ) := {x : σ → ℂ | MvPolynomial.eval x Q ≠ 0}
  let v : σ → ℂ := fun s ↦
    match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl u) => zSeed u
    | Sum.inr (Sum.inr (Sum.inl s)) => ζSeed s
    | Sum.inr (Sum.inr (Sum.inr _)) => 1
  have hvU : v ∈ Uopen := by
    change MvPolynomial.eval v Q ≠ 0
    simp only [Q, map_prod, hden_eval]
    refine Finset.prod_ne_zero_iff.mpr fun u _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    exact (mobiusIterate_eq_div_of_reg fun s hs ↦
      reg_of_mobiusRegPoly_eval_ne_zero hMn (hyF (Fin.castAdd r₀ u)) s (hs.trans r.2)).1
  have hsub_Z : ∀ x ∈ Uopen,
      (fun j ↦ MvPolynomial.eval x (Pmap j) / MvPolynomial.eval x (Dmap j)) ∈
        ncZeroCoordsAt N {mobiusFreePoly a b c d} := by
    intro x hxU
    have hxQ : MvPolynomial.eval x Q ≠ 0 := hxU
    rw [mem_ncZeroCoordsAt_iff]
    simp only [Set.mem_singleton_iff, forall_eq, lift_mobiusFreePoly]
    let Px := (MvPolynomial.eval x).mapMatrix Ppoly
    let Pxi := (MvPolynomial.eval x).mapMatrix Pinv
    have hPx_inv : Px * Pxi = 1 ∧ Pxi * Px = 1 :=
      ⟨by rw [← map_mul, (unipotentP_mul_inv N τ).1, map_one],
        by rw [← map_mul, (unipotentP_mul_inv N τ).2, map_one]⟩
    let X₀x := (MvPolynomial.eval x).mapMatrix X₀sub
    let yDiag : Idx → ℂ := fun α ↦
      match α with
      | Sum.inl (u, r) =>
        MvPolynomial.eval x (numM r.1 (MvPolynomial.X (zVar u))) /
          MvPolynomial.eval x (denM r.1 (MvPolynomial.X (zVar u)))
      | Sum.inr s => x (ζVar s)
    let Y₀x : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (yDiag ∘ eIdx.symm)
    have hY₀_eq : (1 / MvPolynomial.eval x Q) • ((MvPolynomial.eval x).mapMatrix Y₀sub) = Y₀x := by
      ext i j; rcases eq_or_ne i j with rfl | hne
      · rcases hα : eIdx.symm i with ⟨u, r⟩ | s
        · have hQ1 := congrArg (MvPolynomial.eval x) (hQ_prod u r)
          rw [map_mul] at hQ1
          have hD_ne : MvPolynomial.eval x (denM r.1 (MvPolynomial.X (zVar u))) ≠ 0 :=
            left_ne_zero_of_mul (hQ1.symm ▸ hxQ)
          have hQo_ne : MvPolynomial.eval x (Qomit u r) ≠ 0 :=
            right_ne_zero_of_mul (hQ1.symm ▸ hxQ)
          simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Y₀sub,
            Matrix.submatrix_apply, hα, Y₀, Matrix.diagonal_apply_eq, map_mul, Y₀x,
            Function.comp_apply, yDiag, smul_eq_mul, one_div]
          rw [← hQ1]; field_simp [hD_ne, hQo_ne]
        · simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Y₀sub,
            Matrix.submatrix_apply, hα, Y₀, Matrix.diagonal_apply_eq, map_mul,
            MvPolynomial.eval_X, Y₀x, Function.comp_apply, yDiag, smul_eq_mul, one_div]
          field_simp [hxQ]
      · simp [Y₀sub, Y₀, Y₀x, Matrix.diagonal_apply_ne _ hne]
    have hX_mat : (Matrix.of fun i j : Fin N ↦
        MvPolynomial.eval x (Pmap (0, i, j)) / MvPolynomial.eval x (Dmap (0, i, j))) =
        Px * X₀x * Pxi := by
      ext i j
      simp only [Matrix.of_apply, Pmap, Dmap, ↓reduceIte, map_mul, mul_div_cancel_left₀ _ hxQ]
      change ((MvPolynomial.eval x).mapMatrix (Ppoly * X₀sub * Pinv)) i j = _
      rw [map_mul, map_mul]
    have hY_mat : (Matrix.of fun i j : Fin N ↦
        MvPolynomial.eval x (Pmap (1, i, j)) / MvPolynomial.eval x (Dmap (1, i, j))) =
        Px * Y₀x * Pxi := by
      rw [← hY₀_eq]; ext i j
      simp only [Matrix.of_apply, Pmap, Dmap, one_ne_zero, ↓reduceIte, div_eq_inv_mul]
      dsimp only [YN]
      have hentry : (MvPolynomial.eval x) ((Ppoly * Y₀sub * Pinv) i j) =
          ((MvPolynomial.eval x).mapMatrix (Ppoly * Y₀sub * Pinv)) i j := rfl
      rw [hentry, map_mul, map_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, mul_one]
    have hdiag_eq : (c • Y₀x + d • 1) * X₀x * Y₀x - (a • Y₀x + b • 1) * X₀x = 0 := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Y₀x, Matrix.diagonal_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.zero_apply, Function.comp_apply, X₀x,
        RingHom.mapMatrix_apply, Matrix.map_apply, X₀sub, Matrix.submatrix_apply]
      rcases hα : eIdx.symm i with ⟨u, r⟩ | s <;> rcases hβ : eIdx.symm j with ⟨u', r'⟩ | s'
      · simp only [X₀, Matrix.of_apply]
        split_ifs with hcond
        · obtain ⟨rfl, hr'⟩ := hcond
          obtain ⟨hN_s, hD_s⟩ := hstep_poly r (MvPolynomial.X (zVar u))
          have hQ1 := congrArg (MvPolynomial.eval x) (hQ_prod u r)
          have hQ2 := congrArg (MvPolynomial.eval x) (hQ_prod u r')
          rw [map_mul] at hQ1 hQ2
          have hD1 : MvPolynomial.eval x (denM r.1 (MvPolynomial.X (zVar u))) ≠ 0 :=
            left_ne_zero_of_mul (hQ1.symm ▸ hxQ)
          have hD2 : MvPolynomial.eval x (denM r'.1 (MvPolynomial.X (zVar u))) ≠ 0 :=
            left_ne_zero_of_mul (hQ2.symm ▸ hxQ)
          rw [hr'] at hD2
          have hN_ev := congrArg (MvPolynomial.eval x) hN_s
          have hD_ev := congrArg (MvPolynomial.eval x) hD_s
          simp only [map_add, map_mul, MvPolynomial.eval_C] at hN_ev hD_ev
          dsimp only [yDiag]; rw [hr', ← hN_ev, ← hD_ev]
          have hD_step : c * MvPolynomial.eval x (numM r.1 (MvPolynomial.X (zVar u))) +
              d * MvPolynomial.eval x (denM r.1 (MvPolynomial.X (zVar u))) ≠ 0 :=
            hD_ev.symm ▸ hD2
          have hD_step' : MvPolynomial.eval x (numM r.1 (MvPolynomial.X (zVar u))) * c +
              MvPolynomial.eval x (denM r.1 (MvPolynomial.X (zVar u))) * d ≠ 0 := by
            rwa [mul_comm _ c, mul_comm _ d]
          field_simp [hD1, hD_step]; field_simp [hD_step']; ring
        · rw [map_zero]; ring
      · dsimp only [X₀, Matrix.of_apply]; rw [map_zero]; ring
      · dsimp only [X₀, Matrix.of_apply]; rw [map_zero]; ring
      · dsimp only [X₀, Matrix.of_apply]; rw [map_zero]; ring
    rw [hX_mat, hY_mat]
    exact conj_eval_mobiusFreePoly a b c d Px Pxi X₀x Y₀x hPx_inv hdiag_eq
  let rIdx : σ ↪ Fin 2 × Fin N × Fin N :=
    ⟨fun s ↦ match s with
      | Sum.inl p => (1, p.1.1, p.1.2)
      | Sum.inr (Sum.inl u) => (1, eIdx (Sum.inl (u, ⟨0, hn⟩)), eIdx (Sum.inl (u, ⟨0, hn⟩)))
      | Sum.inr (Sum.inr (Sum.inl s)) => (1, eIdx (Sum.inr s), eIdx (Sum.inr s))
      | Sum.inr (Sum.inr (Sum.inr ur)) =>
        (0, eIdx (Sum.inl ur), eIdx (Sum.inl (ur.1, ⟨(ur.2.1 + 1) % n, Nat.mod_lt _ hn⟩))),
    by
      intro s₁ s₂ heq
      rcases s₁ with p₁ | u₁ | s₁ | ur₁ <;> rcases s₂ with p₂ | u₂ | s₂ | ur₂ <;>
        simp only [Prod.mk.injEq] at heq
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext heq.2.1 heq.2.2))
      · exact absurd (heq.2.1.trans heq.2.2.symm) p₁.2
      · exact absurd (heq.2.1.trans heq.2.2.symm) p₁.2
      · exact absurd heq.1 one_ne_zero
      · exact absurd (heq.2.1.symm.trans heq.2.2) p₂.2
      · have h := eIdx.injective heq.2.1; cases h; rfl
      · exact absurd (eIdx.injective heq.2.1) (by simp)
      · exact absurd heq.1 one_ne_zero
      · exact absurd (heq.2.1.symm.trans heq.2.2) p₂.2
      · exact absurd (eIdx.injective heq.2.1) (by simp)
      · have h := eIdx.injective heq.2.1; cases h; rfl
      · exact absurd heq.1 one_ne_zero
      · exact absurd heq.1 zero_ne_one
      · exact absurd heq.1 zero_ne_one
      · exact absurd heq.1 zero_ne_one
      · have h := eIdx.injective heq.2.1; cases h; rfl⟩
  have hdet : ((ratJacobiMatrixAt Pmap Dmap v).submatrix rIdx (Equiv.refl σ)).det ≠ 0 := by
    intro hdet0
    obtain ⟨ξ, hξ_ne, hξ_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let dIdx : Idx → ℂ := fun α ↦
      match α with
      | Sum.inl (u, r) => g^[r.1] (zSeed u)
      | Sum.inr s => ζSeed s
    have hdIdx_inj : Function.Injective dIdx := by
      intro α₁ α₂ heq
      rcases α₁ with ⟨u₁, r₁⟩ | s₁ <;> rcases α₂ with ⟨u₂, r₂⟩ | s₂ <;> dsimp only [dIdx] at heq
      · obtain ⟨hu, hr⟩ := hyInj (Fin.castAdd r₀ u₁) (Fin.castAdd r₀ u₂) r₁.1 r₂.1 r₁.2 r₂.2 heq
        exact congrArg Sum.inl (Prod.ext (Fin.castAdd_injective m r₀ hu) (Fin.ext hr))
      · obtain ⟨hc, _⟩ := hyInj (Fin.castAdd r₀ u₁) (Fin.natAdd m s₂) r₁.1 0 r₁.2 hn heq
        exact absurd (congrArg Fin.val hc) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
      · obtain ⟨hc, _⟩ := hyInj (Fin.natAdd m s₁) (Fin.castAdd r₀ u₂) 0 r₂.1 hn r₂.2 heq
        exact absurd (congrArg Fin.val hc) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
      · obtain ⟨hs, _⟩ := hyInj (Fin.natAdd m s₁) (Fin.natAdd m s₂) 0 0 hn hn heq
        exact congrArg Sum.inr (Fin.natAdd_injective r₀ m hs)
    let dN : Fin N → ℂ := dIdx ∘ eIdx.symm
    have hdN_inj : Function.Injective dN := hdIdx_inj.comp eIdx.symm.injective
    have hY₀_diag : (MvPolynomial.eval v).mapMatrix Y₀sub =
        MvPolynomial.eval v Q • Matrix.diagonal dN := by
      ext i j; rcases eq_or_ne i j with rfl | hne
      · rcases hα : eIdx.symm i with ⟨u, r⟩ | s
        · have hQ1 := congrArg (MvPolynomial.eval v) (hQ_prod u r)
          rw [map_mul] at hQ1
          obtain ⟨hD, hrat⟩ := mobiusIterate_eq_div_of_reg fun s hs ↦
            reg_of_mobiusRegPoly_eval_ne_zero hMn (hyF (Fin.castAdd r₀ u)) s (hs.trans r.2)
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y₀sub, Matrix.submatrix_apply, hα,
            Y₀, Matrix.diagonal_apply_eq, map_mul, Matrix.smul_apply, dN, Function.comp_apply,
            dIdx, smul_eq_mul, hnum_eval, hden_eval] at hQ1 ⊢
          change Polynomial.eval (ySeed (Fin.castAdd r₀ u)) _ * _ = _ at hQ1 ⊢
          rw [← hQ1, hrat]; field_simp [hD]
        · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y₀sub, Matrix.submatrix_apply, hα,
            Y₀, Matrix.diagonal_apply_eq, map_mul, MvPolynomial.eval_X, v, ζSeed,
            Matrix.smul_apply, dN, Function.comp_apply, dIdx, smul_eq_mul]
          exact mul_comm _ _
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y₀sub, Matrix.submatrix_apply, Y₀,
          Matrix.diagonal_apply_ne _ (fun h ↦ hne (eIdx.symm.injective h)), map_zero,
          Matrix.smul_apply, Matrix.diagonal_apply_ne _ hne, smul_zero]
    have hξ1 : ∀ q : OffDiag, ξ (Sum.inl q) = 0 := by
      intro q
      have hrow := congrFun hξ_mul (Sum.inl q)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply,
        Pi.zero_apply] at hrow
      have hent (s : σ) :
          ratJacobiMatrixAt Pmap Dmap v (rIdx (Sum.inl q)) s =
            if s = Sum.inl q then dN q.1.2 - dN q.1.1 else 0 := by
        dsimp only [rIdx]
        exact mobius_jacobi_offDiag_row (fun _ ↦ rfl) hvU hY₀_diag q rfl rfl (fun s' ↦ by
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y₀sub, Matrix.submatrix_apply, Y₀,
            Matrix.diagonal_apply_ne _ (fun h ↦ q.2 (eIdx.symm.injective h)), map_zero]) s
      simp_rw [hent] at hrow
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (sub_ne_zero.mpr fun h ↦ q.2 (hdN_inj h).symm)
    have hpick (t₀ : τ)
        (hent : ∀ t, ratJacobiMatrixAt Pmap Dmap v (rIdx (Sum.inr t₀)) (Sum.inr t) =
          if t = t₀ then 1 else 0) :
        ξ (Sum.inr t₀) = 0 := by
      have hrow := congrFun hξ_mul (Sum.inr t₀)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply,
        Pi.zero_apply] at hrow
      have hsum1 :
          ∑ q : OffDiag,
            ratJacobiMatrixAt Pmap Dmap v (rIdx (Sum.inr t₀)) (Sum.inl q) * ξ (Sum.inl q) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by rw [hξ1 q, mul_zero]
      rw [Fintype.sum_sum_type, hsum1, zero_add] at hrow
      simp_rw [hent] at hrow
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hrow
      exact hrow
    have hξ2 : ∀ u : Fin m, ξ (Sum.inr (Sum.inl u)) = 0 := fun u ↦
      hpick (Sum.inl u) fun t ↦
        mobius_jacobi_diag_row (fun _ ↦ rfl) hvU 1 _ (Sum.inl u) rfl rfl (by
          have hQ0 := hQ_prod u ⟨0, hn⟩
          have hden0 : denM 0 (MvPolynomial.X (zVar u)) = 1 := by
            simp only [denM, pow_zero, Matrix.one_apply_ne zero_ne_one.symm,
              Matrix.one_apply_eq, map_zero, map_one, zero_mul, zero_add]
          rw [hden0, one_mul] at hQ0
          dsimp only [Y₀sub, Y₀, Matrix.submatrix_apply]
          rw [Equiv.symm_apply_apply, Matrix.diagonal_apply_eq]
          dsimp only [numM]
          rw [pow_zero, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
            map_one, map_zero, one_mul, add_zero, hQ0]) t
    have hξ3 : ∀ s : Fin r₀, ξ (Sum.inr (Sum.inr (Sum.inl s))) = 0 := fun s ↦
      hpick (Sum.inr (Sum.inl s)) fun t ↦
        mobius_jacobi_diag_row (fun _ ↦ rfl) hvU 1 _ (Sum.inr (Sum.inl s)) rfl rfl (by
          dsimp only [Y₀sub, Y₀, Matrix.submatrix_apply]
          rw [Equiv.symm_apply_apply, Matrix.diagonal_apply_eq]) t
    have hξ4 : ∀ ur : Fin m × Fin n, ξ (Sum.inr (Sum.inr (Sum.inr ur))) = 0 := fun ur ↦
      hpick (Sum.inr (Sum.inr ur)) fun t ↦
        mobius_jacobi_shift_row (fun _ ↦ rfl) hvU _ _ (Sum.inr (Sum.inr ur)) rfl rfl (by
          dsimp only [X₀sub, X₀, Matrix.submatrix_apply, Matrix.of_apply]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp only [and_self, ↓reduceIte]; rfl) t
    apply hξ_ne; ext s
    rcases s with q | u | s | ur
    · exact hξ1 q
    · exact hξ2 u
    · exact hξ3 s
    · exact hξ4 ur
  have hU_open : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) Uopen := by
    have hU_eq : Uopen =
        (MvPolynomial.zeroLocus ℂ (Ideal.span ({Q} : Set (MvPolynomial σ ℂ))))ᶜ := by
      ext x
      simp only [Uopen, Set.mem_ofPred_eq, Set.mem_compl_iff, MvPolynomial.mem_zeroLocus_iff,
        not_forall]
      refine ⟨fun hQ ↦ ⟨Q, Ideal.subset_span rfl, hQ⟩, ?_⟩
      rintro ⟨p, hp, hpx⟩ hQ0
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      exact hpx (by simp [hQ0])
    rw [hU_eq]
    exact (isClosed_affineZariski_zeroLocus _).isOpen_compl
  rw [← hσ_card]
  exact le_topologicalKrullDim_of_rat_param_det_ne_zero Pmap Q hU_open hvU (fun _ hx ↦ hx)
    (isClosed_ncZeroCoordsAt_mobiusFreePoly a b c d N) hsub_Z rIdx hdet

private lemma le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_of_scalar
    {a b c d μ : ℂ} (hM : mobiusMatrix a b c d = μ • 1)
    (n N : ℕ) [NeZero N] :
    ((N ^ 2 + N / n : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt N {mobiusFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _
          (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))) := by
  classical
  have ha : a = μ := by simpa [mobiusMatrix] using congrFun (congrFun hM 0) 0
  have hb : b = 0 := by simpa [mobiusMatrix] using congrFun (congrFun hM 0) 1
  have hc : c = 0 := by simpa [mobiusMatrix] using congrFun (congrFun hM 1) 0
  have hd : d = μ := by simpa [mobiusMatrix] using congrFun (congrFun hM 1) 1
  let OffDiag := {p : Fin N × Fin N // p.1 ≠ p.2}
  let τ := Fin N ⊕ Fin N
  let σ := OffDiag ⊕ τ
  have hOff_card : Fintype.card OffDiag + N = N * N := card_offDiag N
  have hσ_card : Fintype.card σ = N ^ 2 + N := by
    simp only [σ, τ, Fintype.card_sum, Fintype.card_fin]
    have hN1 : 1 ≤ N := NeZero.pos N
    have hNsq : N ^ 2 = N * N := sq N
    omega
  let Ppoly := unipotentP N τ
  let Pinv := unipotentPinv N τ
  let X₀ : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ) :=
    Matrix.diagonal fun i : Fin N ↦ MvPolynomial.X (Sum.inr (Sum.inl i))
  let Y₀ : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ) :=
    Matrix.diagonal fun i : Fin N ↦ MvPolynomial.X (Sum.inr (Sum.inr i))
  let XN := Ppoly * X₀ * Pinv
  let YN := Ppoly * Y₀ * Pinv
  let Pmap : (Fin 2 × Fin N × Fin N) → MvPolynomial σ ℂ := fun p ↦
    if p.1 = 0 then XN p.2.1 p.2.2 else YN p.2.1 p.2.2
  let Q : MvPolynomial σ ℂ := 1
  let v : σ → ℂ := fun s ↦
    match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr i) => (i : ℂ)
  have hv_inl : ∀ p, v (Sum.inl p) = 0 := fun _ ↦ rfl
  have hvQ : MvPolynomial.eval v Q ≠ 0 := by simp [Q]
  have hsub_Z : ∀ x ∈ (Set.univ : Set (σ → ℂ)),
      (fun j ↦ MvPolynomial.eval x (Pmap j) / MvPolynomial.eval x Q) ∈
        ncZeroCoordsAt N {mobiusFreePoly a b c d} := by
    intro x _
    rw [mem_ncZeroCoordsAt_iff]
    simp only [Set.mem_singleton_iff, forall_eq, lift_mobiusFreePoly]
    let Px := (MvPolynomial.eval x).mapMatrix Ppoly
    let Pxi := (MvPolynomial.eval x).mapMatrix Pinv
    have hPx_inv : Px * Pxi = 1 ∧ Pxi * Px = 1 :=
      ⟨by rw [← map_mul, (unipotentP_mul_inv N τ).1, map_one],
        by rw [← map_mul, (unipotentP_mul_inv N τ).2, map_one]⟩
    let X₀x := (MvPolynomial.eval x).mapMatrix X₀
    let Y₀x := (MvPolynomial.eval x).mapMatrix Y₀
    have hX_mat : (Matrix.of fun i j : Fin N ↦
        MvPolynomial.eval x (Pmap (0, i, j)) / MvPolynomial.eval x Q) = Px * X₀x * Pxi := by
      ext i j; simp only [Matrix.of_apply, Pmap, Q, ↓reduceIte, map_one, div_one]
      change ((MvPolynomial.eval x).mapMatrix (Ppoly * X₀ * Pinv)) i j = _
      rw [map_mul, map_mul]
    have hY_mat : (Matrix.of fun i j : Fin N ↦
        MvPolynomial.eval x (Pmap (1, i, j)) / MvPolynomial.eval x Q) = Px * Y₀x * Pxi := by
      ext i j; simp only [Matrix.of_apply, Pmap, Q, one_ne_zero, ↓reduceIte, map_one, div_one]
      change ((MvPolynomial.eval x).mapMatrix (Ppoly * Y₀ * Pinv)) i j = _
      rw [map_mul, map_mul]
    have hcomm₀ : X₀x * Y₀x = Y₀x * X₀x := by
      have hX₀x : X₀x = Matrix.diagonal fun i : Fin N ↦ x (Sum.inr (Sum.inl i)) := by
        ext i j; simp only [X₀x, X₀, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.diagonal_apply]; split_ifs <;> simp
      have hY₀x : Y₀x = Matrix.diagonal fun i : Fin N ↦ x (Sum.inr (Sum.inr i)) := by
        ext i j; simp only [Y₀x, Y₀, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.diagonal_apply]; split_ifs <;> simp
      rw [hX₀x, hY₀x, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    have hcomm : (Px * X₀x * Pxi) * (Px * Y₀x * Pxi) = (Px * Y₀x * Pxi) * (Px * X₀x * Pxi) := by
      calc (Px * X₀x * Pxi) * (Px * Y₀x * Pxi)
          = Px * X₀x * (Pxi * Px) * Y₀x * Pxi := by simp only [Matrix.mul_assoc]
        _ = Px * (X₀x * Y₀x) * Pxi := by
            rw [hPx_inv.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Px * (Y₀x * X₀x) * Pxi := by rw [hcomm₀]
        _ = Px * Y₀x * (Pxi * Px) * X₀x * Pxi := by
            rw [hPx_inv.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Px * Y₀x * Pxi) * (Px * X₀x * Pxi) := by simp only [Matrix.mul_assoc]
    rw [hX_mat, hY_mat, ha, hb, hc, hd]
    simp only [zero_smul, zero_add, add_zero, Matrix.one_mul, smul_mul_assoc, hcomm, sub_self]
  let rIdx : σ ↪ Fin 2 × Fin N × Fin N :=
    ⟨fun s ↦ match s with
      | Sum.inl p => (1, p.1.1, p.1.2)
      | Sum.inr (Sum.inl i) => (0, i, i)
      | Sum.inr (Sum.inr i) => (1, i, i),
    by
      intro s₁ s₂ heq
      rcases s₁ with p₁ | (i₁ | i₁) <;> rcases s₂ with p₂ | (i₂ | i₂) <;>
        simp only [Prod.mk.injEq] at heq
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext heq.2.1 heq.2.2))
      · exact absurd heq.1 one_ne_zero
      · exact absurd (heq.2.1.trans heq.2.2.symm) p₁.2
      · exact absurd heq.1 zero_ne_one
      · cases heq.2.1; rfl
      · exact absurd heq.1 zero_ne_one
      · exact absurd (heq.2.1.symm.trans heq.2.2) p₂.2
      · exact absurd heq.1 one_ne_zero
      · cases heq.2.1; rfl⟩
  have hdet : ((ratJacobiMatrixAt Pmap (fun _ ↦ Q) v).submatrix rIdx (Equiv.refl σ)).det ≠ 0 := by
    intro hdet0
    obtain ⟨ξ, hξ_ne, hξ_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let dN : Fin N → ℂ := fun i ↦ (i : ℂ)
    have hY₀_diag :
        (MvPolynomial.eval v).mapMatrix Y₀ = MvPolynomial.eval v Q • Matrix.diagonal dN := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y₀, Q, map_one, one_smul,
        Matrix.diagonal_apply, dN]; split_ifs <;> simp [v]
    have hξ1 : ∀ q : OffDiag, ξ (Sum.inl q) = 0 := by
      intro q
      have hrow := congrFun hξ_mul (Sum.inl q)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply,
        Pi.zero_apply] at hrow
      have hent (s : σ) :
          ratJacobiMatrixAt Pmap (fun _ ↦ Q) v (rIdx (Sum.inl q)) s =
            if s = Sum.inl q then dN q.1.2 - dN q.1.1 else 0 :=
        mobius_jacobi_offDiag_row hv_inl hvQ hY₀_diag q rfl rfl (fun s' ↦ by
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y₀,
            Matrix.diagonal_apply_ne _ q.2, map_zero]) s
      simp_rw [hent] at hrow
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left
        (sub_ne_zero.mpr (Nat.cast_injective.ne fun h ↦ q.2 (Fin.ext h).symm))
    have hpick (t₀ : τ)
        (hent : ∀ t, ratJacobiMatrixAt Pmap (fun _ ↦ Q) v (rIdx (Sum.inr t₀)) (Sum.inr t) =
          if t = t₀ then 1 else 0) :
        ξ (Sum.inr t₀) = 0 := by
      have hrow := congrFun hξ_mul (Sum.inr t₀)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply,
        Pi.zero_apply] at hrow
      have hsum1 :
          ∑ q : OffDiag,
            ratJacobiMatrixAt Pmap (fun _ ↦ Q) v (rIdx (Sum.inr t₀)) (Sum.inl q) *
              ξ (Sum.inl q) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by rw [hξ1 q, mul_zero]
      rw [Fintype.sum_sum_type, hsum1, zero_add] at hrow
      simp_rw [hent] at hrow
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hrow
      exact hrow
    have hξ2 : ∀ i : Fin N, ξ (Sum.inr (Sum.inl i)) = 0 := fun i ↦
      hpick (Sum.inl i) fun t ↦
        mobius_jacobi_diag_row hv_inl hvQ 0 i (Sum.inl i) rfl rfl (by
          simp only [X₀, Matrix.diagonal_apply_eq, Q, mul_one]) t
    have hξ3 : ∀ i : Fin N, ξ (Sum.inr (Sum.inr i)) = 0 := fun i ↦
      hpick (Sum.inr i) fun t ↦
        mobius_jacobi_diag_row hv_inl hvQ 1 i (Sum.inr i) rfl rfl (by
          simp only [Y₀, Matrix.diagonal_apply_eq, Q, mul_one]) t
    apply hξ_ne; ext s
    rcases s with q | (i | i)
    · exact hξ1 q
    · exact hξ2 i
    · exact hξ3 i
  have hdim_sq := le_topologicalKrullDim_of_rat_param_det_ne_zero Pmap Q
    (@isOpen_univ _ (affineZariskiTopology ℂ σ))
    (Set.mem_univ v) (fun _ _ ↦ by simp [Q]) (isClosed_ncZeroCoordsAt_mobiusFreePoly a b c d N)
    hsub_Z rIdx hdet
  rw [hσ_card] at hdim_sq
  refine le_trans ?_ hdim_sq
  exact_mod_cast Nat.add_le_add_left (Nat.div_le_self N n) (N ^ 2)

/-- **Möbius equation Zariski Krull dimension lower bound** (`Section 4`, concluding remark):
whenever `M = mobiusMatrix a b c d` satisfies `M ^ n = 1` (`1 ≤ n`), the level-`N`
noncommutative zero locus of `(c Y + d) X Y - (a Y + b) X = 0` has affine Zariski topological
Krull dimension at least `N ^ 2 + N / n` for every `N ≥ 1`. -/
theorem le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly
    {a b c d : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hMn : (mobiusMatrix a b c d) ^ n = 1)
    (N : ℕ) [NeZero N] :
    ((N ^ 2 + N / n : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt N {mobiusFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _
          (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ μ : ℂ, (mobiusMatrix a b c d) ^ k = μ • 1 :=
    ⟨n, hn, 1, by simp [hMn]⟩
  let k := Nat.find hex
  obtain ⟨hk1, μ, hMk⟩ := Nat.find_spec hex
  have hk_le : k ≤ n := Nat.find_le ⟨hn, 1, by simp [hMn]⟩
  have hdetM : (mobiusMatrix a b c d).det ≠ 0 := by
    have h1 : (mobiusMatrix a b c d).det ^ n = 1 := by
      rw [← Matrix.det_pow, hMn, Matrix.det_one]
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at h1; exact zero_ne_one h1
  by_cases hk_eq : k = 1
  · change (mobiusMatrix a b c d) ^ k = μ • 1 at hMk
    rw [hk_eq, pow_one] at hMk
    exact le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_of_scalar hMk n N
  · have hμ_ne : μ ≠ 0 := by
      have hdetk : ((mobiusMatrix a b c d) ^ k).det ≠ 0 := by
        rw [Matrix.det_pow]; exact pow_ne_zero k hdetM
      intro h0
      rw [hMk, h0, zero_smul] at hdetk
      simp only [Matrix.det_zero, ne_eq, not_true_eq_false] at hdetk
    obtain ⟨α, hα_eval⟩ := IsAlgClosed.exists_root (Polynomial.X ^ k - Polynomial.C μ⁻¹) (by
      rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < k) μ⁻¹]; exact_mod_cast (by omega : k ≠ 0))
    have hα_pow : α ^ k = μ⁻¹ := sub_eq_zero.mp (by
      simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] using hα_eval)
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega : k ≠ 0)] at hα_pow
      exact inv_ne_zero hμ_ne hα_pow.symm
    let a' := α * a
    let b' := α * b
    let c' := α * c
    let d' := α * d
    have hM'_eq : mobiusMatrix a' b' c' d' = α • mobiusMatrix a b c d := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mobiusMatrix, a', b', c', d']
    have hM'k : (mobiusMatrix a' b' c' d') ^ k = 1 := by
      rw [hM'_eq, smul_pow, hα_pow, hMk, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
    have hdetM' : (mobiusMatrix a' b' c' d').det ≠ 0 := by
      have h1 : (mobiusMatrix a' b' c' d').det ^ k = 1 := by
        rw [← Matrix.det_pow, hM'k, Matrix.det_one]
      intro h0; rw [h0, zero_pow (by omega : k ≠ 0)] at h1; exact zero_ne_one h1
    have hnonscalar : ∀ r, 0 < r → r < k → ∀ β : ℂ, (mobiusMatrix a' b' c' d') ^ r ≠ β • 1 := by
      intro r hr0 hrk β hβ
      rw [hM'_eq, smul_pow] at hβ
      have hMr : (mobiusMatrix a b c d) ^ r = ((α ^ r)⁻¹ * β) • 1 := by
        calc (mobiusMatrix a b c d) ^ r
            = ((α ^ r)⁻¹ * α ^ r) • (mobiusMatrix a b c d) ^ r := by
              rw [inv_mul_cancel₀ (pow_ne_zero r hα_ne), one_smul]
          _ = (α ^ r)⁻¹ • (α ^ r • (mobiusMatrix a b c d) ^ r) := (smul_smul _ _ _).symm
          _ = ((α ^ r)⁻¹ * β) • 1 := by rw [hβ, smul_smul]
      exact Nat.find_min hex hrk ⟨hr0, (α ^ r)⁻¹ * β, hMr⟩
    have hregPoly : mobiusRegPoly a' b' c' d' k ≠ 0 :=
      mobiusRegPoly_ne_zero_of_nonScalar hdetM' hnonscalar
    have hdim' := le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_of_regPoly
      hk1 hM'k hregPoly N
    have hcoords : ncZeroCoordsAt N {mobiusFreePoly a' b' c' d'} =
        ncZeroCoordsAt N {mobiusFreePoly a b c d} := by
      ext z
      simp only [mem_ncZeroCoordsAt_iff, Set.mem_singleton_iff, forall_eq, lift_mobiusFreePoly]
      let X := Matrix.of fun i j ↦ z (0, i, j)
      let Y := Matrix.of fun i j ↦ z (1, i, j)
      have hscale : (c' • Y + d' • 1) * X * Y - (a' • Y + b' • 1) * X =
          α • ((c • Y + d • 1) * X * Y - (a • Y + b • 1) * X) := by
        simp only [a', b', c', d', ← smul_smul, ← smul_add, smul_mul_assoc, ← smul_sub]
      change (c' • Y + d' • 1) * X * Y - (a' • Y + b' • 1) * X = 0 ↔
        (c • Y + d • 1) * X * Y - (a • Y + b • 1) * X = 0
      rw [hscale, smul_eq_zero, or_iff_right hα_ne]
    rw [hcoords] at hdim'
    refine le_trans ?_ hdim'
    exact_mod_cast Nat.add_le_add_left (Nat.div_le_div_left hk_le (by omega : 0 < k)) (N ^ 2)

/-- Concrete non-vacuity instantiation of `le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly` at
the involution `(a, b, c, d) = (0, 1, 1, 0)` (`M ^ 2 = 1`, `g(z) = 1 / z`): the level-`N`
noncommutative zero locus of `Y X Y - X = 0` has affine Zariski topological Krull dimension at
least `N ^ 2 + N / 2` for every `N ≥ 1`. -/
theorem le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_involution_example
    (N : ℕ) [NeZero N] :
    ((N ^ 2 + N / 2 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt N {mobiusFreePoly 0 1 1 0}}
        (@instTopologicalSpaceSubtype _ _
          (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))) := by
  have hM2 : (mobiusMatrix 0 1 1 0) ^ 2 = 1 := by
    rw [sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly (by omega) hM2 N

/-- Concrete subperiod instantiation (`k = 2 < 4 = n`) of
`le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly` at `(a, b, c, d) = (i, 0, 0, -i)`, where
`M ^ 4 = 1` and `M ^ 2 = -1` (projective period `2`, so no `ℂ`-orbit has minimal period `4`). -/
theorem le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_subperiod_example
    (N : ℕ) [NeZero N] :
    ((N ^ 2 + N / 4 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {z // z ∈ ncZeroCoordsAt N {mobiusFreePoly Complex.I 0 0 (-Complex.I)}}
        (@instTopologicalSpaceSubtype _ _
          (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))) := by
  have hM4 : (mobiusMatrix Complex.I 0 0 (-Complex.I)) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly (by omega) hM4 N

/-- Concrete scalar (`k = 1 < 2 = n`) instantiation of
`le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly` at `(a, b, c, d) = (1, 0, 0, 1)`, where
`M = 1` satisfies `M ^ 2 = 1` and `g(z) = z` fixes every point. -/
theorem le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly_id_example
    (N : ℕ) [NeZero N] :
    ((N ^ 2 + N / 2 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt N {mobiusFreePoly 1 0 0 1}}
        (@instTopologicalSpaceSubtype _ _
          (affineZariskiTopology ℂ (Fin 2 × Fin N × Fin N))) := by
  have hM2 : (mobiusMatrix 1 0 0 1) ^ 2 = 1 := by
    rw [sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact le_topologicalKrullDim_ncZeroCoordsAt_mobiusFreePoly (by omega) hM2 N

end MobiusDimensionBound

attribute [nolint defsWithUnderscore] mobiusMatrix mobiusFreePoly mobiusApply

end Papers.arxiv_2610_33425
