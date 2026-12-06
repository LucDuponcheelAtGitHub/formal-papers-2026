module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "First integrals of dense
   hard-ball gases", arXiv:2608.29694v1, https://arxiv.org/abs/2608.29694v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Geometry.Euclidean.ReflectionGroup
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Orthogonal Polynomial Invariants, Kozlov's Thin-Gas Theorem, and Graph Swap Generation

Householder reflections, classification of $O(d)$-invariant polynomials as polynomials in the
kinetic energy, Kozlov's thin-gas invariant theorem for multi-particle hard-ball configuration
spaces, and generation of the symmetric group by edge transpositions of a connected simple graph.

## Main declarations

* **Householder Reflections & $O(d)$-Invariant Polynomials**:
  `Papers.«arxiv-2608.29694».exists_linearIsometryEquiv_map_eq_norm_smul`,
  `Papers.«arxiv-2608.29694».even_poly_eq_comp_half_sq`,
  `Papers.«arxiv-2608.29694».exists_poly_kineticEnergy_of_orthogonal_invariant`.
* **Kozlov's Thin-Gas Invariant Theorem**: `Papers.«arxiv-2608.29694».ConfigSpace`,
  `Papers.«arxiv-2608.29694».evalConfigPoly`, `Papers.«arxiv-2608.29694».permConfig`,
  `Papers.«arxiv-2608.29694».flipCoordConfig`, `Papers.«arxiv-2608.29694».pairCollideConfig`,
  `Papers.«arxiv-2608.29694».exists_poly_totalKineticEnergy_of_symmetries`.
* **Connected-Graph Swap Generation**: `Papers.«arxiv-2608.29694».closure_swap_adj_eq_top`.

## Source correspondence

* `main.tex` (`arXiv:2608.29694`):
  - Theorem 1: orthogonal-invariant polynomial classification via Householder
    reflections (`exists_linearIsometryEquiv_map_eq_norm_smul`,
    `exists_poly_kineticEnergy_of_orthogonal_invariant`).
  - Lemma 6: generation of all particle permutations by edge swaps along a
    connected collision graph (`closure_swap_adj_eq_top`).
  - Theorem 2 (citing Theorem 11 in `[Kozlov]`): reduction of permutation-,
    sign-flip-, and pair-collision-invariant configuration polynomials to polynomials in the
    total kinetic energy (`exists_poly_totalKineticEnergy_of_symmetries`).
-/

public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_29694

/-! ### Householder Reflections and $O(d)$-Invariant Polynomials -/

private lemma hyperplaneReflection_map_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (huv : u ≠ v) (hnorm : ‖u‖ = ‖v‖) :
    EuclideanGeometry.hyperplaneReflection (u - v) (sub_ne_zero.mpr huv) u = v := by
  rw [EuclideanGeometry.hyperplaneReflection_apply]
  have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hwn : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have h2 : ⟪u - v, u⟫_ℝ = ‖u‖ ^ 2 - ⟪v, u⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hsq : ‖u - v‖ ^ 2 = 2 * ⟪u - v, u⟫_ℝ := by
    rw [h1, h2, hnorm, real_inner_comm v u]
    ring
  rw [← hsq, div_self (pow_ne_zero 2 hwn), one_smul, sub_sub_cancel]

private lemma unit_reflection_map_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (huv : u ≠ v) (hnorm : ‖u‖ = ‖v‖) :
    let n : V := ‖u - v‖⁻¹ • (u - v)
    ‖n‖ = 1 ∧ u - (2 * ⟪u, n⟫_ℝ) • n = v := by
  intro n
  have hwn : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
  refine ⟨?_, ?_⟩
  · simp only [n, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  · have hstep : (2 * ⟪u, n⟫_ℝ) • n = (2 * ⟪u - v, u⟫_ℝ / ‖u - v‖ ^ 2) • (u - v) := by
      simp only [n, real_inner_smul_right, real_inner_comm u (u - v), smul_smul]
      congr 1
      ring
    rw [hstep, ← EuclideanGeometry.hyperplaneReflection_apply (u - v) (sub_ne_zero.mpr huv) u]
    exact hyperplaneReflection_map_eq huv hnorm

/-- Any vector `p` in `EuclideanSpace ℝ (Fin d)` (`d > 0`) can be mapped by a linear isometry
equivalence (specifically `1` or a Householder reflection) to `‖p‖ • single 0 1`. -/
theorem exists_linearIsometryEquiv_map_eq_norm_smul {d : ℕ} [NeZero d]
    (p : EuclideanSpace ℝ (Fin d)) :
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      g p = ‖p‖ • EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  by_cases hp : p = ‖p‖ • e₀
  · exact ⟨1, by simpa using hp⟩
  · have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one 0
    have hnorm : ‖p‖ = ‖‖p‖ • e₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg p), he₀, mul_one]
    exact ⟨EuclideanGeometry.hyperplaneReflection (p - ‖p‖ • e₀) (sub_ne_zero.mpr hp),
      hyperplaneReflection_map_eq hp hnorm⟩

private lemma coeff_comp_neg_X (q : Polynomial ℝ) (k : ℕ) :
    (q.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * q.coeff k := by
  induction q using Polynomial.induction_on' generalizing k with
  | add p r hp hr =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hr, mul_add]
  | monomial n a =>
    have hpow : (-Polynomial.X : Polynomial ℝ) ^ n =
        Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp
    rw [Polynomial.monomial_comp, hpow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

/-- Every real univariate polynomial satisfying `q(-t) = q(t)` for all `t : ℝ` is a polynomial
in `t^2 / 2`. -/
theorem even_poly_eq_comp_half_sq (q : Polynomial ℝ) (hq : ∀ t : ℝ, q.eval (-t) = q.eval t) :
    ∃ Φ : Polynomial ℝ, ∀ t : ℝ, q.eval t = Φ.eval ((1 / 2 : ℝ) * t ^ 2) := by
  have hcomp : q.comp (-Polynomial.X) = q := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hq t]
  refine ⟨q.sum fun k a ↦
    if k % 2 = 0 then Polynomial.monomial (k / 2) (a * (2 : ℝ) ^ (k / 2)) else 0, ?_⟩
  intro t
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    have hpow : (2 : ℝ) ^ (k / 2) * ((1 / 2 : ℝ) * t ^ 2) ^ (k / 2) = t ^ k := by
      rw [← mul_pow, show (2 : ℝ) * ((1 / 2 : ℝ) * t ^ 2) = t ^ 2 by ring, ← pow_mul,
        show 2 * (k / 2) = k by omega]
    rw [mul_assoc, hpow]
  · simp only [hk, ↓reduceIte, map_zero]
    have hk1 : k % 2 = 1 := by omega
    have hneg : (-1 : ℝ) ^ k = -1 := by
      rw [show k = 2 * (k / 2) + 1 by omega, pow_add, pow_mul]
      norm_num
    have hck := congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hcomp
    rw [coeff_comp_neg_X, hneg] at hck
    have hzero : q.coeff k = 0 := by linarith
    simp [hzero]

/-- Every $O(d)$-invariant multivariate polynomial on `EuclideanSpace ℝ (Fin d)` (`d > 0`)
factors as a univariate polynomial in the kinetic energy `(1 / 2) * ‖p‖^2`. -/
theorem exists_poly_kineticEnergy_of_orthogonal_invariant {d : ℕ} [NeZero d]
    (Q : MvPolynomial (Fin d) ℝ)
    (hQ : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d)),
      MvPolynomial.eval (g p).ofLp Q = MvPolynomial.eval p.ofLp Q) :
    ∃ Φ : Polynomial ℝ, ∀ p : EuclideanSpace ℝ (Fin d),
      MvPolynomial.eval p.ofLp Q = Φ.eval ((1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  set q : Polynomial ℝ :=
    MvPolynomial.eval₂ Polynomial.C (fun i : Fin d ↦ if i = 0 then Polynomial.X else 0) Q
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (t • e₀).ofLp Q := by
    intro t
    have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext x; simp
    rw [MvPolynomial.polynomial_eval_eval₂, hid, MvPolynomial.eval₂_id]
    refine congrArg (fun v ↦ MvPolynomial.eval v Q) (funext fun i ↦ ?_)
    by_cases hi : i = 0
    · subst hi; simp [e₀]
    · simp [e₀, hi]
  let negIso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ -x
      invFun := fun x ↦ -x
      map_add' := neg_add
      map_smul' := fun r x ↦ (smul_neg r x).symm
      left_inv := neg_neg
      right_inv := neg_neg
      norm_map' := norm_neg }
  have hq_even : ∀ t : ℝ, q.eval (-t) = q.eval t := by
    intro t
    rw [hq_eval (-t), hq_eval t]
    have hneg : (-t) • e₀ = negIso (t • e₀) := by simp [negIso]
    rw [hneg]
    exact hQ negIso (t • e₀)
  obtain ⟨Φ, hΦ⟩ := even_poly_eq_comp_half_sq q hq_even
  refine ⟨Φ, fun p ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_linearIsometryEquiv_map_eq_norm_smul p
  rw [← hQ g p, hg, ← hq_eval ‖p‖, hΦ ‖p‖]

/-! ### Kozlov's Thin-Gas Invariant Theorem -/

/-- The momentum configuration space of `N` particles in `d`-dimensional Euclidean space. -/
abbrev ConfigSpace (d N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Evaluate a multivariate polynomial on `ConfigSpace d N`. -/
@[expose]
def evalConfigPoly {d N : ℕ} (Q : MvPolynomial (Fin N × Fin d) ℝ) (p : ConfigSpace d N) : ℝ :=
  MvPolynomial.eval (fun idx : Fin N × Fin d ↦ p idx.1 idx.2) Q

/-- Definitional unfolding of `evalConfigPoly`. -/
theorem evalConfigPoly_def {d N : ℕ} (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (p : ConfigSpace d N) :
    evalConfigPoly Q p = MvPolynomial.eval (fun idx : Fin N × Fin d ↦ p idx.1 idx.2) Q :=
  rfl

/-- Permute the particle indices of a configuration in `ConfigSpace d N`. -/
@[expose]
def permConfig {d N : ℕ} (π : Equiv.Perm (Fin N)) (p : ConfigSpace d N) : ConfigSpace d N :=
  WithLp.toLp 2 (fun i ↦ p (π i))

/-- Definitional unfolding of `permConfig`. -/
theorem permConfig_def {d N : ℕ} (π : Equiv.Perm (Fin N)) (p : ConfigSpace d N) :
    permConfig π p = WithLp.toLp 2 (fun i ↦ p (π i)) :=
  rfl

/-- Coordinatewise evaluation of `permConfig`. -/
@[simp, grind =]
theorem permConfig_apply {d N : ℕ} (π : Equiv.Perm (Fin N)) (p : ConfigSpace d N) (a : Fin N) :
    permConfig π p a = p (π a) :=
  rfl

/-- Reflect the `k`-th coordinate of particle `i` across the coordinate hyperplane. -/
@[expose]
def flipCoordConfig {d N : ℕ} (i : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦
    if a = i then WithLp.toLp 2 (fun m ↦ if m = k then -p i k else p i m) else p a)

/-- Definitional unfolding of `flipCoordConfig`. -/
theorem flipCoordConfig_def {d N : ℕ} (i : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    flipCoordConfig i k p = WithLp.toLp 2 (fun a ↦
      if a = i then WithLp.toLp 2 (fun m ↦ if m = k then -p i k else p i m) else p a) :=
  rfl

/-- Particle evaluation of `flipCoordConfig`. -/
@[simp, grind =]
theorem flipCoordConfig_apply {d N : ℕ} (i : Fin N) (k : Fin d) (p : ConfigSpace d N)
    (a : Fin N) :
    flipCoordConfig i k p a =
      if a = i then WithLp.toLp 2 (fun m ↦ if m = k then -p i k else p i m) else p a :=
  rfl

/-- Elastic pair collision between particles `i` and `j` along normal `n`. -/
@[expose]
def pairCollideConfig {d N : ℕ} (i j : Fin N) (n : EuclideanSpace ℝ (Fin d))
    (p : ConfigSpace d N) : ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦
    if a = i then p i - ⟪p i - p j, n⟫_ℝ • n
    else if a = j then p j + ⟪p i - p j, n⟫_ℝ • n
    else p a)

/-- Definitional unfolding of `pairCollideConfig`. -/
theorem pairCollideConfig_def {d N : ℕ} (i j : Fin N) (n : EuclideanSpace ℝ (Fin d))
    (p : ConfigSpace d N) :
    pairCollideConfig i j n p = WithLp.toLp 2 (fun a ↦
      if a = i then p i - ⟪p i - p j, n⟫_ℝ • n
      else if a = j then p j + ⟪p i - p j, n⟫_ℝ • n
      else p a) :=
  rfl

/-- Particle evaluation of `pairCollideConfig`. -/
@[simp, grind =]
theorem pairCollideConfig_apply {d N : ℕ} (i j : Fin N) (n : EuclideanSpace ℝ (Fin d))
    (p : ConfigSpace d N) (a : Fin N) :
    pairCollideConfig i j n p a =
      if a = i then p i - ⟪p i - p j, n⟫_ℝ • n
      else if a = j then p j + ⟪p i - p j, n⟫_ℝ • n
      else p a :=
  rfl

private lemma fin_one_val_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) : 0 < (1 : Fin n).val := by
  change 0 < 1 % n
  rw [Nat.mod_eq_of_lt (by omega)]
  exact zero_lt_one

private lemma fin_zero_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (0 : Fin n) ≠ 1 := by
  intro h
  have hlt := fin_one_val_pos hn
  have hv : (0 : Fin n).val = (1 : Fin n).val := congrArg Fin.val h
  rw [Fin.val_zero] at hv
  omega

private def flipPrefix (d N : ℕ) (i : Fin N) : ℕ → ConfigSpace d N → ConfigSpace d N
  | 0, p => p
  | m + 1, p =>
    if h : m < d then flipCoordConfig i ⟨m, h⟩ (flipPrefix d N i m p)
    else flipPrefix d N i m p

private lemma flipPrefix_eval {d N : ℕ} (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hflip : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p)
    (i : Fin N) (m : ℕ) (p : ConfigSpace d N) :
    evalConfigPoly Q (flipPrefix d N i m p) = evalConfigPoly Q p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [flipPrefix]
    split_ifs with h
    · rw [hflip, ih]
    · exact ih

private lemma flipPrefix_ne {d N : ℕ} (i : Fin N) (m : ℕ) (p : ConfigSpace d N)
    {a : Fin N} (ha : a ≠ i) : flipPrefix d N i m p a = p a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < d
    · simp [flipPrefix, h, ha, ih]
    · simp [flipPrefix, h, ih]

private lemma flipPrefix_self {d N : ℕ} (i : Fin N) (m : ℕ) (p : ConfigSpace d N)
    (k : Fin d) :
    flipPrefix d N i m p i k = if k.val < m then -p i k else p i k := by
  induction m with
  | zero => simp [flipPrefix]
  | succ m ih =>
    by_cases h : m < d
    · have hstep : flipPrefix d N i (m + 1) p =
          flipCoordConfig i ⟨m, h⟩ (flipPrefix d N i m p) := by
        simp [flipPrefix, h]
      rw [hstep, flipCoordConfig_apply]
      simp only [↓reduceIte, PiLp.toLp_apply]
      by_cases hkm : k = ⟨m, h⟩
      · subst hkm; simp [ih]
      · have hval : k.val ≠ m := fun hv ↦ hkm (Fin.ext hv)
        have hlt : k.val < m + 1 ↔ k.val < m := by omega
        simp [hkm, ih, hlt]
    · have hstep : flipPrefix d N i (m + 1) p = flipPrefix d N i m p := by
        simp [flipPrefix, h]
      have hlt : k.val < m + 1 ↔ k.val < m := by have := k.isLt; omega
      simp [hstep, ih, hlt]

private lemma exists_neg_ball_one {d N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hflip : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p)
    (p : ConfigSpace d N) :
    ∃ q : ConfigSpace d N,
      evalConfigPoly Q q = evalConfigPoly Q p ∧
      q 0 - q 1 = p 0 + p 1 ∧
      q 0 + q 1 = p 0 - p 1 ∧
      (∀ a : Fin N, a ≠ 1 → q a = p a) := by
  have h01 : (0 : Fin N) ≠ 1 := fin_zero_ne_one hN
  refine ⟨flipPrefix d N 1 d p, flipPrefix_eval Q hflip 1 d p, ?_, ?_, ?_⟩
  · have hq0 : flipPrefix d N 1 d p 0 = p 0 := flipPrefix_ne 1 d p h01
    have hq1 : flipPrefix d N 1 d p 1 = -p 1 := by
      ext k
      simp [flipPrefix_self, k.isLt]
    rw [hq0, hq1, sub_neg_eq_add]
  · have hq0 : flipPrefix d N 1 d p 0 = p 0 := flipPrefix_ne 1 d p h01
    have hq1 : flipPrefix d N 1 d p 1 = -p 1 := by
      ext k
      simp [flipPrefix_self, k.isLt]
    rw [hq0, hq1, ← sub_eq_add_neg]
  · intro a ha
    exact flipPrefix_ne 1 d p ha

private lemma exists_pairCollide_diff_eq {d N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hcoll : ∀ (i j : Fin N), i ≠ j → ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ p : ConfigSpace d N, evalConfigPoly Q (pairCollideConfig i j n p) = evalConfigPoly Q p)
    (p : ConfigSpace d N) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖p 0 - p 1‖ = ‖v‖) :
    ∃ q : ConfigSpace d N,
      evalConfigPoly Q q = evalConfigPoly Q p ∧
      q 0 - q 1 = v ∧
      q 0 + q 1 = p 0 + p 1 ∧
      (∀ a : Fin N, a ≠ 0 → a ≠ 1 → q a = p a) := by
  have h01 : (0 : Fin N) ≠ 1 := fin_zero_ne_one hN
  by_cases huv : p 0 - p 1 = v
  · exact ⟨p, rfl, huv, rfl, fun _ _ _ ↦ rfl⟩
  · obtain ⟨hn, hrefl⟩ := unit_reflection_map_eq huv hv
    set n : EuclideanSpace ℝ (Fin d) := ‖p 0 - p 1 - v‖⁻¹ • (p 0 - p 1 - v)
    refine ⟨pairCollideConfig 0 1 n p, hcoll 0 1 h01 n hn p, ?_, ?_, ?_⟩
    · have h0 : pairCollideConfig 0 1 n p 0 = p 0 - ⟪p 0 - p 1, n⟫_ℝ • n := by simp
      have h1 : pairCollideConfig 0 1 n p 1 = p 1 + ⟪p 0 - p 1, n⟫_ℝ • n := by
        simp [h01.symm]
      rw [h0, h1]
      have hsub :
          p 0 - ⟪p 0 - p 1, n⟫_ℝ • n - (p 1 + ⟪p 0 - p 1, n⟫_ℝ • n) =
            (p 0 - p 1) - (2 * ⟪p 0 - p 1, n⟫_ℝ) • n := by
        module
      rw [hsub]
      exact hrefl
    · have h0 : pairCollideConfig 0 1 n p 0 = p 0 - ⟪p 0 - p 1, n⟫_ℝ • n := by simp
      have h1 : pairCollideConfig 0 1 n p 1 = p 1 + ⟪p 0 - p 1, n⟫_ℝ • n := by
        simp [h01.symm]
      rw [h0, h1]
      abel
    · intro a ha0 ha1
      simp [ha0, ha1]

private lemma exists_pairCollide_add_eq {d N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hflip : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p)
    (hcoll : ∀ (i j : Fin N), i ≠ j → ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ p : ConfigSpace d N, evalConfigPoly Q (pairCollideConfig i j n p) = evalConfigPoly Q p)
    (p : ConfigSpace d N) (w : EuclideanSpace ℝ (Fin d)) (hw : ‖p 0 + p 1‖ = ‖w‖) :
    ∃ q : ConfigSpace d N,
      evalConfigPoly Q q = evalConfigPoly Q p ∧
      q 0 - q 1 = p 0 - p 1 ∧
      q 0 + q 1 = w ∧
      (∀ a : Fin N, a ≠ 0 → a ≠ 1 → q a = p a) := by
  obtain ⟨p₁, hp₁_eval, hp₁_diff, hp₁_add, hp₁_rest⟩ := exists_neg_ball_one hN Q hflip p
  obtain ⟨p₂, hp₂_eval, hp₂_diff, hp₂_add, hp₂_rest⟩ :=
    exists_pairCollide_diff_eq hN Q hcoll p₁ w (hp₁_diff.symm ▸ hw)
  obtain ⟨p₃, hp₃_eval, hp₃_diff, hp₃_add, hp₃_rest⟩ := exists_neg_ball_one hN Q hflip p₂
  refine ⟨p₃, hp₃_eval.trans (hp₂_eval.trans hp₁_eval), ?_, ?_, ?_⟩
  · rw [hp₃_diff, hp₂_add, hp₁_add]
  · rw [hp₃_add, hp₂_diff]
  · intro a ha0 ha1
    rw [hp₃_rest a ha1, hp₂_rest a ha0 ha1, hp₁_rest a ha1]

private lemma flipCoordConfig_one_zero_diff_add {d N : ℕ} [NeZero d] [NeZero N] (hN : 2 ≤ N)
    (p : ConfigSpace d N) (m : Fin d) :
    ((flipCoordConfig 1 0 p 0 - flipCoordConfig 1 0 p 1) m =
        if m = 0 then (p 0 + p 1) 0 else (p 0 - p 1) m) ∧
      ((flipCoordConfig 1 0 p 0 + flipCoordConfig 1 0 p 1) m =
        if m = 0 then (p 0 - p 1) 0 else (p 0 + p 1) m) := by
  have hN01 : (0 : Fin N) ≠ 1 := fin_zero_ne_one hN
  simp only [flipCoordConfig_apply, hN01, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply]
  by_cases hm : m = 0
  · subst hm; simp [sub_eq_add_neg]
  · simp [hm]

private lemma exists_reduce_pair {d N : ℕ} [NeZero d] [NeZero N] (hd : 2 ≤ d) (hN : 2 ≤ N)
    (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hflip : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p)
    (hcoll : ∀ (i j : Fin N), i ≠ j → ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ p : ConfigSpace d N, evalConfigPoly Q (pairCollideConfig i j n p) = evalConfigPoly Q p)
    (p : ConfigSpace d N) :
    ∃ q : ConfigSpace d N,
      evalConfigPoly Q q = evalConfigPoly Q p ∧
      q 0 = √(‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∧
      q 1 = 0 ∧
      (∀ a : Fin N, a ≠ 0 → a ≠ 1 → q a = p a) := by
  have hd01 : (0 : Fin d) ≠ 1 := fin_zero_ne_one hd
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (1 : Fin d) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one 0
  have he₁ : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).inner_eq_zero hd01
  set u₀ : EuclideanSpace ℝ (Fin d) := p 0 - p 1
  set z₀ : EuclideanSpace ℝ (Fin d) := p 0 + p 1
  set S : ℝ := ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨p₁, hp₁_eval, hp₁_diff, hp₁_add, hp₁_rest⟩ :=
    exists_pairCollide_diff_eq hN Q hcoll p (‖u₀‖ • e₁) (by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₁, mul_one])
  obtain ⟨p₂, hp₂_eval, hp₂_diff, hp₂_add, hp₂_rest⟩ :=
    exists_pairCollide_add_eq hN Q hflip hcoll p₁ (‖z₀‖ • e₀) (by
      rw [hp₁_add, norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one])
  have hp₂_diff' : p₂ 0 - p₂ 1 = ‖u₀‖ • e₁ := hp₂_diff.trans hp₁_diff
  set p₃ : ConfigSpace d N := flipCoordConfig 1 0 p₂
  have hp₃_eval : evalConfigPoly Q p₃ = evalConfigPoly Q p₂ := hflip 1 0 p₂
  have hp₃_diff : p₃ 0 - p₃ 1 = ‖z₀‖ • e₀ + ‖u₀‖ • e₁ := by
    ext m
    rw [(flipCoordConfig_one_zero_diff_add hN p₂ m).1]
    by_cases hm : m = 0
    · subst hm
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) hp₂_add
      simpa [e₀, e₁, hd01.symm] using h0
    · have hm' := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) hp₂_diff'
      simpa [e₀, e₁, hm] using hm'
  have hp₃_add : p₃ 0 + p₃ 1 = 0 := by
    ext m
    rw [(flipCoordConfig_one_zero_diff_add hN p₂ m).2]
    by_cases hm : m = 0
    · subst hm
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) hp₂_diff'
      simpa [e₁, hd01] using h0
    · have hm' := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) hp₂_add
      simpa [e₀, hm] using hm'
  have hnorm_p₃ : ‖p₃ 0 - p₃ 1‖ = ‖√S • (e₀ + e₁)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hp₃_diff]
    have hlhs : ‖‖z₀‖ • e₀ + ‖u₀‖ • e₁‖ ^ 2 = ‖z₀‖ ^ 2 + ‖u₀‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), he₀, he₁, real_inner_smul_left,
        real_inner_smul_right, he₀₁]
      ring
    have hpar : ‖z₀‖ ^ 2 + ‖u₀‖ ^ 2 = 2 * S := by
      have hz := norm_add_sq_real (p 0) (p 1)
      have hu := norm_sub_sq_real (p 0) (p 1)
      simp only [z₀, u₀, S]
      linarith
    have hrhs : ‖√S • (e₀ + e₁)‖ ^ 2 = 2 * S := by
      have he01_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, he₀, he₁, he₀₁]
        ring
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg S), Real.sq_sqrt hS,
        he01_sq]
      ring
    linarith
  obtain ⟨p₄, hp₄_eval, hp₄_diff, hp₄_add, hp₄_rest⟩ :=
    exists_pairCollide_diff_eq hN Q hcoll p₃ (√S • (e₀ + e₁)) hnorm_p₃
  set p₅ : ConfigSpace d N := flipCoordConfig 1 0 p₄
  have hp₅_eval : evalConfigPoly Q p₅ = evalConfigPoly Q p₄ := hflip 1 0 p₄
  have hp₄_sum : p₄ 0 + p₄ 1 = 0 := hp₄_add.trans hp₃_add
  have hp₅_diff : p₅ 0 - p₅ 1 = √S • e₁ := by
    ext m
    rw [(flipCoordConfig_one_zero_diff_add hN p₄ m).1]
    by_cases hm : m = 0
    · subst hm
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) hp₄_sum
      simpa [e₁, hd01] using h0
    · have hm' := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) hp₄_diff
      simpa [e₀, e₁, hm] using hm'
  have hp₅_add : p₅ 0 + p₅ 1 = √S • e₀ := by
    ext m
    rw [(flipCoordConfig_one_zero_diff_add hN p₄ m).2]
    by_cases hm : m = 0
    · subst hm
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) hp₄_diff
      simpa [e₀, e₁, hd01.symm] using h0
    · have hm' := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) hp₄_sum
      simpa [e₀, hm] using hm'
  obtain ⟨p₆, hp₆_eval, hp₆_diff, hp₆_add, hp₆_rest⟩ :=
    exists_pairCollide_diff_eq hN Q hcoll p₅ (√S • e₀) (by
      rw [hp₅_diff, norm_smul, norm_smul, he₀, he₁])
  refine ⟨p₆, hp₆_eval.trans (hp₅_eval.trans (hp₄_eval.trans
    (hp₃_eval.trans (hp₂_eval.trans hp₁_eval)))), ?_, ?_, ?_⟩
  · have h2 : (2 : ℝ) • p₆ 0 = (2 : ℝ) • (√S • e₀) := by
      calc (2 : ℝ) • p₆ 0 = (p₆ 0 + p₆ 1) + (p₆ 0 - p₆ 1) := by module
      _ = √S • e₀ + √S • e₀ := by rw [hp₆_add, hp₅_add, hp₆_diff]
      _ = (2 : ℝ) • (√S • e₀) := by rw [two_smul]
    exact smul_right_injective (EuclideanSpace ℝ (Fin d)) two_ne_zero h2
  · have h2 : (2 : ℝ) • p₆ 1 = (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) := by
      calc (2 : ℝ) • p₆ 1 = (p₆ 0 + p₆ 1) - (p₆ 0 - p₆ 1) := by module
      _ = √S • e₀ - √S • e₀ := by rw [hp₆_add, hp₅_add, hp₆_diff]
      _ = (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) := by simp
    exact smul_right_injective (EuclideanSpace ℝ (Fin d)) two_ne_zero h2
  · intro a ha0 ha1
    have hp₅_a : p₅ a = p₄ a := by simp [p₅, ha1]
    have hp₃_a : p₃ a = p₂ a := by simp [p₃, ha1]
    rw [hp₆_rest a ha0 ha1, hp₅_a, hp₄_rest a ha0 ha1, hp₃_a, hp₂_rest a ha0 ha1,
      hp₁_rest a ha0 ha1]

private lemma reduce_all_prefix {d N : ℕ} [NeZero d] [NeZero N] (hd : 2 ≤ d) (hN : 2 ≤ N)
    (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin N)) (p : ConfigSpace d N),
      evalConfigPoly Q (permConfig π p) = evalConfigPoly Q p)
    (hflip : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p)
    (hcoll : ∀ (i j : Fin N), i ≠ j → ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ p : ConfigSpace d N, evalConfigPoly Q (pairCollideConfig i j n p) = evalConfigPoly Q p)
    (p : ConfigSpace d N) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∃ q : ConfigSpace d N,
        evalConfigPoly Q q = evalConfigPoly Q p ∧
        (∑ i : Fin N, ‖q i‖ ^ 2 = ∑ i : Fin N, ‖p i‖ ^ 2) ∧
        (∀ i : Fin N, 0 < i.val → i.val < m → q i = 0) := by
  have hN01 : (0 : Fin N) ≠ 1 := fin_zero_ne_one hN
  have h1_pos : 0 < (1 : Fin N).val := fin_one_val_pos hN
  intro m hm1 hmN
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨p, rfl, rfl, fun i hi0 hi1 ↦ by omega⟩
    · have hm_ge : 1 ≤ m := by omega
      obtain ⟨q, hq_eval, hq_en, hq_zero⟩ := ih hm_ge (by omega)
      let i₀ : Fin N := ⟨m, hmN⟩
      have hi₀0 : i₀ ≠ 0 := by intro h; exact hm0 (congrArg Fin.val h)
      let π : Equiv.Perm (Fin N) := Equiv.swap 1 i₀
      set q₁ : ConfigSpace d N := permConfig π q
      obtain ⟨q₂, hq₂_eval, hq₂_0, hq₂_1, hq₂_rest⟩ := exists_reduce_pair hd hN Q hflip hcoll q₁
      set q₃ : ConfigSpace d N := permConfig π q₂
      refine ⟨q₃, ?_, ?_, ?_⟩
      · rw [hperm π q₂, hq₂_eval, hperm π q, hq_eval]
      · have hsum_q₃ : ∑ i : Fin N, ‖q₃ i‖ ^ 2 = ∑ i : Fin N, ‖q₂ i‖ ^ 2 := by
          simpa [q₃] using Equiv.sum_comp π (fun i ↦ ‖q₂ i‖ ^ 2)
        have hsum_q₁ : ∑ i : Fin N, ‖q₁ i‖ ^ 2 = ∑ i : Fin N, ‖q i‖ ^ 2 := by
          simpa [q₁] using Equiv.sum_comp π (fun i ↦ ‖q i‖ ^ 2)
        have hpair : ‖q₂ 0‖ ^ 2 + ‖q₂ 1‖ ^ 2 = ‖q₁ 0‖ ^ 2 + ‖q₁ 1‖ ^ 2 := by
          have he₀ : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 :=
            (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one 0
          have hS : 0 ≤ ‖q₁ 0‖ ^ 2 + ‖q₁ 1‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          rw [hq₂_0, hq₂_1, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), he₀, mul_one, Real.sq_sqrt hS]
        have hsum_q₂ : ∑ i : Fin N, ‖q₂ i‖ ^ 2 = ∑ i : Fin N, ‖q₁ i‖ ^ 2 := by
          have h1_mem : (1 : Fin N) ∈ Finset.univ.erase (0 : Fin N) :=
            Finset.mem_erase.mpr ⟨hN01.symm, Finset.mem_univ 1⟩
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖q₂ i‖ ^ 2) (Finset.mem_univ 0),
            ← Finset.add_sum_erase (Finset.univ.erase 0) (fun i ↦ ‖q₂ i‖ ^ 2) h1_mem,
            ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖q₁ i‖ ^ 2) (Finset.mem_univ 0),
            ← Finset.add_sum_erase (Finset.univ.erase 0) (fun i ↦ ‖q₁ i‖ ^ 2) h1_mem,
            ← add_assoc, ← add_assoc, hpair]
          congr 1
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [hq₂_rest a ha0 ha1]
        rw [hsum_q₃, hsum_q₂, hsum_q₁, hq_en]
      · intro i hi0 him
        by_cases hi_eq : i = i₀
        · subst hi_eq
          simp only [q₃, permConfig_apply, π, Equiv.swap_apply_right, hq₂_1]
        · have hi_lt : i.val < m := by
            have hne : i.val ≠ m := fun hv ↦ hi_eq (Fin.ext hv)
            omega
          by_cases hi1 : i = 1
          · subst hi1
            have hq₃_1 : q₃ 1 = q₂ i₀ := by
              simp [q₃, permConfig_apply, π, Equiv.swap_apply_left]
            have hq₂_i₀ : q₂ i₀ = q₁ i₀ := hq₂_rest i₀ hi₀0 (Ne.symm hi_eq)
            have hq₁_i₀ : q₁ i₀ = q 1 := by
              simp [q₁, permConfig_apply, π, Equiv.swap_apply_right]
            rw [hq₃_1, hq₂_i₀, hq₁_i₀]
            exact hq_zero 1 h1_pos hi_lt
          · have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hi1 hi_eq
            have hi0' : i ≠ 0 := fun h ↦ by subst h; simp at hi0
            have hq₃_i : q₃ i = q₂ i := by simp [q₃, permConfig_apply, hπi]
            have hq₂_i : q₂ i = q₁ i := hq₂_rest i hi0' hi1
            have hq₁_i : q₁ i = q i := by simp [q₁, permConfig_apply, hπi]
            rw [hq₃_i, hq₂_i, hq₁_i]
            exact hq_zero i hi0 hi_lt

/-- **Kozlov's thin-gas invariant theorem**: any multivariate polynomial on `ConfigSpace d N`
(`2 ≤ d`, `2 ≤ N`) invariant under particle permutations, single-coordinate sign flips, and
elastic pair collisions is a univariate polynomial in the total kinetic energy
`(1 / 2) * ∑ i, ‖p i‖^2`. -/
theorem exists_poly_totalKineticEnergy_of_symmetries {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (Q : MvPolynomial (Fin N × Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin N)) (p : ConfigSpace d N),
      evalConfigPoly Q (permConfig π p) = evalConfigPoly Q p)
    (hflip : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p)
    (hcoll : ∀ (i j : Fin N), i ≠ j → ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ p : ConfigSpace d N, evalConfigPoly Q (pairCollideConfig i j n p) = evalConfigPoly Q p) :
    ∃ Φ : Polynomial ℝ, ∀ p : ConfigSpace d N,
      evalConfigPoly Q p = Φ.eval ((1 / 2 : ℝ) * ∑ i : Fin N, ‖p i‖ ^ 2) := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero N := ⟨by omega⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let cfg : ℝ → ConfigSpace d N := fun t ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then t • e₀ else 0)
  let q₁ : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (fun idx : Fin N × Fin d ↦ if idx = (0, 0) then Polynomial.X else 0) Q
  have hq₁_eval : ∀ t : ℝ, q₁.eval t = evalConfigPoly Q (cfg t) := by
    intro t
    have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext x; simp
    rw [evalConfigPoly_def]
    dsimp only [q₁]
    rw [MvPolynomial.polynomial_eval_eval₂, hid, MvPolynomial.eval₂_id]
    refine congrArg (fun v ↦ MvPolynomial.eval v Q) (funext fun ⟨i, k⟩ ↦ ?_)
    by_cases hi : i = 0 <;> by_cases hk : k = 0
    · subst hi hk; simp [cfg, e₀]
    · simp [cfg, e₀, hi, hk]
    · simp [cfg, hi]
    · simp [cfg, hi]
  have hq₁_even : ∀ t : ℝ, q₁.eval (-t) = q₁.eval t := by
    intro t
    have hflip_cfg : flipCoordConfig 0 0 (cfg t) = cfg (-t) := by
      ext i k
      by_cases hi : i = 0 <;> by_cases hk : k = 0
      · subst hi hk; simp [cfg, e₀]
      · simp [cfg, e₀, hi, hk]
      · simp [cfg, hi]
      · simp [cfg, hi]
    rw [hq₁_eval (-t), hq₁_eval t, ← hflip_cfg, hflip 0 0 (cfg t)]
  obtain ⟨Φ, hΦ⟩ := even_poly_eq_comp_half_sq q₁ hq₁_even
  refine ⟨Φ, fun p ↦ ?_⟩
  obtain ⟨q, hq_eval, hq_en, hq_zero⟩ :=
    reduce_all_prefix hd hN Q hperm hflip hcoll p N (by omega) le_rfl
  obtain ⟨q', hq'_eval, hq'_0, hq'_1, hq'_rest⟩ := exists_reduce_pair hd hN Q hflip hcoll q
  have hN01 : (0 : Fin N) ≠ 1 := fin_zero_ne_one hN
  have h1_pos : 0 < (1 : Fin N).val := fin_one_val_pos hN
  have hq_one : q 1 = 0 := hq_zero 1 h1_pos (Fin.isLt 1)
  have hq0_sq : ‖q 0‖ ^ 2 = ∑ i : Fin N, ‖p i‖ ^ 2 := by
    rw [← hq_en, Finset.sum_eq_single (0 : Fin N)]
    · intro i _ hi0
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
      simp [hq_zero i hi_pos (Fin.isLt i)]
    · intro h
      exact False.elim (h (Finset.mem_univ 0))
  have hq'_cfg : q' = cfg (√(∑ i : Fin N, ‖p i‖ ^ 2)) := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0
      simp only [cfg, ↓reduceIte]
      rw [hq'_0, hq_one, norm_zero, zero_pow two_ne_zero, add_zero, hq0_sq]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [cfg, hN01.symm, hq'_1]
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
        simp [cfg, hi0, hq'_rest i hi0 hi1, hq_zero i hi_pos (Fin.isLt i)]
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, ‖p i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← hq_eval, ← hq'_eval, hq'_cfg, ← hq₁_eval, hΦ, Real.sq_sqrt hsum_nonneg]

/-! ### Connected-Graph Swap Generation -/

/-- Edge transpositions of a connected simple graph on a finite vertex type generate the full
symmetric group `⊤`. -/
theorem closure_swap_adj_eq_top {V : Type*} [Finite V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.Connected) :
    Subgroup.closure { σ : Equiv.Perm V | ∃ u v, Γ.Adj u v ∧ σ = Equiv.swap u v } = ⊤ := by
  let H := Subgroup.closure { σ : Equiv.Perm V | ∃ u v, Γ.Adj u v ∧ σ = Equiv.swap u v }
  have hwalk : ∀ {u v : V}, Γ.Walk u v → Equiv.swap u v ∈ H := by
    intro u v w
    induction w with
    | nil =>
      rw [Equiv.swap_self]
      exact H.one_mem
    | @cons u m v hadj _ ih =>
      exact SubmonoidClass.swap_mem_trans H (Subgroup.subset_closure ⟨u, m, hadj, rfl⟩) ih
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨u, v, _, rfl⟩
  exact (hΓ u v).elim hwalk

end Papers.arxiv_2608_29694
