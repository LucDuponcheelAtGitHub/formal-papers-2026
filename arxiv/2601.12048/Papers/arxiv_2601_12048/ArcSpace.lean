module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12048.Basic
public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import PaperLib.AlgebraicGeometry.SingularityTheory.ArcAlgebra
public import PaperLib.RingTheory.Derivation.Polynomial
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Arc Algebras, Monomial Ideals, and Partition Bijections for $A_{r-1}$

Algebraic-geometric and commutative-algebraic formalization of the arc space of an $A_{r-1}$
surface singularity $h_r = z^r - x y$, its jet derivation and factorial differential-ideal
structure, the centered arc algebra $\mathcal{A}^0 = \mathcal{S} / \mathfrak{a}$, the monomial
ideals $I_r$ and $J_r$, and the exact correspondences between their standard monomials and the
partition classes $\mathcal{B}_{r,r}(n)$ and $\mathcal{F}_r(n)$.

## Main declarations

- $A_{r-1}$ surface polynomial, full arc ring, and differential structure:
  - `ArcColor`, `arcColorEquivFin3`, `h_r`, `aeval_h_r_eq_duValPoly_A`, `duValChangeVarsEquiv`,
    `duValChangeVarsEquiv_h_r`.
  - `ArcRing`, `arcDeriv`, `arcAlgebraEquivArcRing`, `arcSeries`, `H_poly`, `factorialRescale`,
    `arcDeriv_factorialRescale_H_poly`, `iterate_arcDeriv_H_poly_zero`,
    `map_factorialRescale_span_H_poly_eq_differentialSpan`,
    `isDifferential_map_factorialRescale_span_H_poly`.
- Centered arc ring, centered arc ideal $\mathfrak{a}$, and arc Hilbert–Poincaré series:
  - `CenteredRing`, `arcWeight`, `centerEval`, `centeredSeries`, `Hbar`, `Hbar_one_eq_zero`,
    `isWeightedHomogeneous_Hbar`, `ideal_a`, `isHomogeneous_ideal_a`, `A0`, `AHP_series`.
- Monomial ideals $I_r, J_r$ and partition correspondences:
  - `monomialEquivPartition`, `monomialEquivThreeColoredPartition`, `ideal_I`, `ideal_J`,
    `isGordonB_self_iff_forall_count_add_lt`, `monomial_notMem_ideal_I_iff_isGordonB`,
    `monomial_notMem_ideal_J_iff_inF`.

## Source correspondence

- `Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex` (`arXiv:2601.12048`):
  - Section 1 (lines 187–245, ): $h_r = z^r - x y$, arc algebra
    $\mathcal{A}_r$, factorial rescaling to a differential ideal under $D$, centered arc algebra
    $\mathcal{A}^0 = \mathcal{S}/\mathfrak{a}$, and arc Hilbert–Poincaré series
    $\mathrm{AHP}_{X_{r-1},0}(q)$.
  - Section 2 (lines 260–296, ): monomial ideals $I_r$ and $J_r$ and bijection
    between monomials outside $J_r$ of weight $n$ and $\mathcal{F}_r(n)$.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_12048/ArcHilbert.lean` for the
printed formula discrepancy in `Theorem \ref{RDP}`. None in this file.
-/

public section

namespace Papers.arxiv_2601_12048

open MvPolynomial
open scoped Finset PowerSeries

/-! ### 1. Coordinates, $A_{r-1}$ surface polynomial, and Du Val bridge -/

/-- Coordinate and color index for the three variables $(x, y, z)$, corresponding respectively to
black, red, and green parts of $3$-colored partitions. -/
inductive ArcColor : Type
  | black | red | green
  deriving DecidableEq

/-- Canonical bijection between `ArcColor` and `Fin 3` (`black ↦ 0`, `red ↦ 1`, `green ↦ 2`). -/
def arcColorEquivFin3 : ArcColor ≃ Fin 3 where
  toFun | .black => 0 | .red => 1 | .green => 2
  invFun | ⟨0, _⟩ => .black | ⟨1, _⟩ => .red | ⟨2, _⟩ => .green
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of `ArcColor` of cardinality $3$. -/
instance instFintypeArcColor : Fintype ArcColor := Fintype.ofEquiv (Fin 3) arcColorEquivFin3.symm

@[simp]
theorem card_arcColor : Fintype.card ArcColor = 3 := by
  rw [Fintype.card_congr arcColorEquivFin3, Fintype.card_fin]

/-- Index order `green < red < black` on `ArcColor`, so that under colexicographic reversal within
a fixed positive weight $i$, variables satisfy $z_i > y_i > x_i$. -/
def arcColorRank : ArcColor → Fin 3 | .green => 0 | .red => 1 | .black => 2

theorem arcColorRank_injective : Function.Injective arcColorRank := by
  intro a b h; cases a <;> cases b <;> simp [arcColorRank] at h <;> rfl

/-- Linear order on `ArcColor` induced by `arcColorRank` (`green < red < black`). -/
instance instLinearOrderArcColor : LinearOrder ArcColor :=
  LinearOrder.lift' arcColorRank arcColorRank_injective

theorem arcColor_lt_iff {a b : ArcColor} : a < b ↔ arcColorRank a < arcColorRank b := Iff.rfl

@[simp]
theorem arcColor_le_black (c : ArcColor) : c ≤ .black := by
  rw [← not_lt, arcColor_lt_iff]; cases c <;> simp [arcColorRank]

/-- Defining polynomial $h_r = z^r - x y \in K[x, y, z]$ (`0 = x`, `1 = y`, `2 = z`) of the
$A_{r-1}$ rational double point surface singularity at the origin. -/
noncomputable def h_r (K : Type*) [CommRing K] (r : ℕ) : MvPolynomial (Fin 3) K :=
  X 2 ^ r - X 0 * X 1

theorem h_r_def (K : Type*) [CommRing K] (r : ℕ) : h_r K r = X 2 ^ r - X 0 * X 1 := by rw [h_r]

/-- Over any commutative ring $K$ containing $i$ with $i^2 = -1$, substituting $x \mapsto u + i v$,
$y \mapsto -u + i v$, $z \mapsto z$ transforms $h_r = z^r - x y$ ($r \ge 1$) into the canonical
Du Val polynomial $u^2 + v^2 + z^r$ of affine type $A_{r-1}$. -/
theorem aeval_h_r_eq_duValPoly_A {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1)
    {r : ℕ} (hr : 1 ≤ r) :
    aeval ![X 0 + C i * X 1, -X 0 + C i * X 1, X 2] (h_r K r) =
      AlgebraicGeometry.duValPoly K (.A (r - 1)) := by
  rw [h_r_def, AlgebraicGeometry.duValPoly_A, Nat.sub_add_cancel hr]
  simp only [map_sub, map_pow, map_mul, aeval_X]
  change (X 2 : MvPolynomial (Fin 3) K) ^ r - (X 0 + C i * X 1) * (-X 0 + C i * X 1) = _
  have hi2 : (C i : MvPolynomial (Fin 3) K) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  calc
    (X 2 : MvPolynomial (Fin 3) K) ^ r - (X 0 + C i * X 1) * (-X 0 + C i * X 1)
        = X 2 ^ r - (-X 0 ^ 2 + C i ^ 2 * X 1 ^ 2) := by ring
    _ = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ r := by rw [hi2]; ring

/-- Invertible linear change of coordinates $(x, y, z) \mapsto (u + i v, -u + i v, z)$ on
$K[X_0, X_1, X_2]$ whenever $i^2 = -1$ and $2$ is invertible in $K$. -/
noncomputable def duValChangeVarsEquiv {K : Type*} [CommRing K] (i half : K)
    (hi : i ^ 2 = -1) (h2 : 2 * half = 1) :
    MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K := by
  let f : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![X 0 + C i * X 1, -X 0 + C i * X 1, X 2]
  let g : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![C half * (X 0 - X 1), -C (i * half) * (X 0 + X 1), X 2]
  have hC2 : (2 : MvPolynomial (Fin 3) K) * C half = 1 := by
    simpa [map_mul, map_ofNat] using congrArg (C : K →+* MvPolynomial (Fin 3) K) h2
  have hCi : (C i : MvPolynomial (Fin 3) K) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  refine AlgEquiv.ofAlgHom f g (algHom_ext fun j ↦ ?_) (algHom_ext fun j ↦ ?_)
  · fin_cases j
    · change f (g (X 0)) = X 0; dsimp only [f, g]; rw [aeval_X]
      simp only [map_mul, map_sub, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination (X 0 : MvPolynomial (Fin 3) K) * hC2
    · change f (g (X 1)) = X 1; dsimp only [f, g]; rw [aeval_X]
      simp only [map_mul, map_neg, map_add, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -(2 * C half * X 1) * hCi + X 1 * hC2
    · change f (g (X 2)) = X 2; dsimp only [f, g]; rw [aeval_X]; exact aeval_X _ 2
  · fin_cases j
    · change g (f (X 0)) = X 0; dsimp only [f, g]; rw [aeval_X]
      simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -(C half * (X 0 + X 1)) * hCi + X 0 * hC2
    · change g (f (X 1)) = X 1; dsimp only [f, g]; rw [aeval_X]
      simp only [map_add, map_neg, map_mul, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -(C half * (X 0 + X 1)) * hCi + X 1 * hC2
    · change g (f (X 2)) = X 2; dsimp only [f, g]; rw [aeval_X]; exact aeval_X _ 2

/-- The $K$-algebra automorphism `duValChangeVarsEquiv` carries $h_r$ onto
`AlgebraicGeometry.duValPoly K (.A (r - 1))` for all $r \ge 1$. -/
theorem duValChangeVarsEquiv_h_r {K : Type*} [CommRing K] (i half : K)
    (hi : i ^ 2 = -1) (h2 : 2 * half = 1) {r : ℕ} (hr : 1 ≤ r) :
    duValChangeVarsEquiv i half hi h2 (h_r K r) =
      AlgebraicGeometry.duValPoly K (.A (r - 1)) :=
  aeval_h_r_eq_duValPoly_A hi hr

/-! ### 2. Full arc ring, jet derivation, and factorial rescaling -/

/-- Full arc coordinate ring $K[x_i, y_i, z_i : i \in \mathbb{N}]$. -/
abbrev ArcRing (K : Type*) [CommSemiring K] : Type _ :=
  MvPolynomial (ArcColor × ℕ) K

/-- Canonical jet derivation $D$ on `ArcRing K` satisfying $D(x_i) = x_{i+1}$,
$D(y_i) = y_{i+1}$, and $D(z_i) = z_{i+1}$. -/
noncomputable abbrev arcDeriv (K : Type*) [CommSemiring K] :
    Derivation K (ArcRing K) (ArcRing K) :=
  MvPolynomial.differentialDeriv K ArcColor

/-- Isomorphism between the universal formal arc algebra $\mathrm{HS}^\infty_{K[x,y,z]/K}$ and
`ArcRing K`. -/
noncomputable def arcAlgebraEquivArcRing (K : Type*) [CommRing K] :
    Algebra.ArcAlgebra K (MvPolynomial ArcColor K) ≃ₐ[K] ArcRing K :=
  Algebra.ArcAlgebra.mvPolynomialEquiv K ArcColor

/-- Universal coordinate formal power series $\sum_{i \ge 0} c_i t^i \in (\mathrm{ArcRing}\, K)
\llbracket X \rrbracket$ for color $c \in \{x, y, z\}$. -/
noncomputable def arcSeries (K : Type*) [CommSemiring K] (c : ArcColor) : (ArcRing K)⟦X⟧ :=
  PowerSeries.mk fun i ↦ X (c, i)

@[simp]
theorem coeff_arcSeries (K : Type*) [CommSemiring K] (c : ArcColor) (i : ℕ) :
    PowerSeries.coeff i (arcSeries K c) = X (c, i) :=
  PowerSeries.coeff_mk i _

/-- Coefficient $H_i \in K[x_j, y_j, z_j : j \ge 0]$ of $t^i$ in $h_r(x(t), y(t), z(t))$. -/
noncomputable def H_poly (K : Type*) [CommRing K] (r i : ℕ) : ArcRing K :=
  PowerSeries.coeff i
    (aeval (fun j : Fin 3 ↦ arcSeries K (arcColorEquivFin3.symm j)) (h_r K r))

theorem H_poly_eq (K : Type*) [CommRing K] (r i : ℕ) :
    H_poly K r i =
      PowerSeries.coeff i (arcSeries K .green ^ r - arcSeries K .black * arcSeries K .red) := by
  simp [H_poly, h_r_def, arcColorEquivFin3]

@[simp]
theorem H_poly_zero (K : Type*) [CommRing K] {r : ℕ} (hr : 1 ≤ r) :
    H_poly K r 0 = X (.green, 0) ^ r - X (.black, 0) * X (.red, 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [H_poly_eq, map_sub]
  have hmul : PowerSeries.coeff 0 (arcSeries K .black * arcSeries K .red) =
      X (.black, 0) * X (.red, 0) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_arcSeries, coeff_arcSeries]
  have hpow : PowerSeries.coeff 0 (arcSeries K .green ^ (1 + k)) =
      X (.green, 0) ^ (1 + k) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_arcSeries]
  rw [hpow, hmul]

/-- Characteristic-zero factorial change of variables $c_i \mapsto c_i / i!$ on `ArcRing K`, as a
$K$-algebra automorphism over any commutative $\mathbb{Q}$-algebra $K$. -/
noncomputable def factorialRescale (K : Type*) [CommRing K] [Algebra ℚ K] :
    ArcRing K ≃ₐ[K] ArcRing K := by
  let f : ArcRing K →ₐ[K] ArcRing K :=
    aeval fun p : ArcColor × ℕ ↦ (1 / (p.2.factorial : ℚ)) • X p
  let g : ArcRing K →ₐ[K] ArcRing K :=
    aeval fun p : ArcColor × ℕ ↦ (p.2.factorial : ℚ) • X p
  have hfg : ∀ p : ArcColor × ℕ, (p.2.factorial : ℚ) * (1 / (p.2.factorial : ℚ)) = 1 := fun p ↦
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2))
  refine AlgEquiv.ofAlgHom f g (algHom_ext fun p ↦ ?_) (algHom_ext fun p ↦ ?_)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X]
    rw [← IsScalarTower.algebraMap_smul K, map_smul, aeval_X, IsScalarTower.algebraMap_smul K,
      smul_smul, hfg p, one_smul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X]
    rw [← IsScalarTower.algebraMap_smul K, map_smul, aeval_X, IsScalarTower.algebraMap_smul K,
      smul_smul, mul_comm, hfg p, one_smul]

@[simp]
theorem factorialRescale_X (K : Type*) [CommRing K] [Algebra ℚ K] (p : ArcColor × ℕ) :
    factorialRescale K (X p) = (1 / (p.2.factorial : ℚ)) • X p :=
  aeval_X _ p

@[simp]
theorem factorialRescale_symm_X (K : Type*) [CommRing K] [Algebra ℚ K] (p : ArcColor × ℕ) :
    (factorialRescale K).symm (X p) = (p.2.factorial : ℚ) • X p :=
  aeval_X _ p

private noncomputable def mapDerivSeries (K : Type*) [CommRing K]
    (f : (ArcRing K)⟦X⟧) : (ArcRing K)⟦X⟧ :=
  PowerSeries.mk fun i ↦ arcDeriv K (PowerSeries.coeff i f)

private theorem mapDerivSeries_sub (K : Type*) [CommRing K] (f g : (ArcRing K)⟦X⟧) :
    mapDerivSeries K (f - g) = mapDerivSeries K f - mapDerivSeries K g :=
  PowerSeries.ext fun i ↦ by simp [mapDerivSeries]

private theorem mapDerivSeries_mul (K : Type*) [CommRing K] (f g : (ArcRing K)⟦X⟧) :
    mapDerivSeries K (f * g) = f * mapDerivSeries K g + g * mapDerivSeries K f :=
  PowerSeries.ext fun i ↦ by
    simp only [mapDerivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
      Derivation.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem mapDerivSeries_pow (K : Type*) [CommRing K] (f : (ArcRing K)⟦X⟧)
    (hf : mapDerivSeries K f = d⁄dX f) (r : ℕ) :
    mapDerivSeries K (f ^ r) = d⁄dX (f ^ r) := by
  induction r with
  | zero =>
    refine PowerSeries.ext fun i ↦ ?_
    simp only [pow_zero, mapDerivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    rw [pow_succ, mapDerivSeries_mul, ih, hf, Derivation.leibniz]
    simp only [smul_eq_mul]

/-- Action of the jet derivation $D$ on the factorial-rescaled arc equations:
$D(\widetilde{H}_i) = (i + 1) \widetilde{H}_{i+1}$. -/
theorem arcDeriv_factorialRescale_H_poly (K : Type*) [CommRing K] [Algebra ℚ K] (r i : ℕ) :
    arcDeriv K (factorialRescale K (H_poly K r i)) =
      (i + 1 : K) • factorialRescale K (H_poly K r (i + 1)) := by
  let φ : ArcRing K →+* ArcRing K := (factorialRescale K).toRingHom
  let expS : ArcColor → (ArcRing K)⟦X⟧ := fun c ↦ PowerSeries.map φ (arcSeries K c)
  have hexpD : ∀ c : ArcColor, mapDerivSeries K (expS c) = d⁄dX (expS c) := fun c ↦
    PowerSeries.ext fun j ↦ by
      simp only [mapDerivSeries, expS, PowerSeries.coeff_mk, PowerSeries.coeff_map,
        coeff_arcSeries, PowerSeries.coeff_derivative]
      change arcDeriv K (factorialRescale K (X (c, j))) =
        factorialRescale K (X (c, j + 1)) * (j + 1 : ArcRing K)
      rw [factorialRescale_X, factorialRescale_X, ← IsScalarTower.algebraMap_smul K,
        (arcDeriv K).map_smul, differentialDeriv_X, IsScalarTower.algebraMap_smul K]
      have hfac : ((j + 1 : ℕ) : ℚ) * (1 / ((j + 1).factorial : ℚ)) = 1 / (j.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        field_simp
      have hnat : ((j + 1 : ℕ) : ℚ) • (X (c, j + 1) : ArcRing K) =
          X (c, j + 1) * (j + 1 : ArcRing K) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; push_cast; ring
      calc
        (1 / (j.factorial : ℚ)) • (X (c, j + 1) : ArcRing K)
            = ((1 / ((j + 1).factorial : ℚ)) * ((j + 1 : ℕ) : ℚ)) • X (c, j + 1) := by
              rw [mul_comm, hfac]
        _ = (1 / ((j + 1).factorial : ℚ)) • X (c, j + 1) * (j + 1 : ArcRing K) := by
              rw [mul_smul, hnat, smul_mul_assoc]
  let F : (ArcRing K)⟦X⟧ := expS .green ^ r - expS .black * expS .red
  have hF_coeff : ∀ m : ℕ, PowerSeries.coeff m F = factorialRescale K (H_poly K r m) := fun m ↦ by
    have hmap : F = PowerSeries.map φ
        (arcSeries K .green ^ r - arcSeries K .black * arcSeries K .red) := by
      simp [F, expS, map_sub, map_pow, map_mul]
    rw [hmap, PowerSeries.coeff_map, ← H_poly_eq]; rfl
  have hFD : mapDerivSeries K F = d⁄dX F := by
    dsimp only [F]
    rw [mapDerivSeries_sub, map_sub, mapDerivSeries_pow K _ (hexpD .green) r,
      mapDerivSeries_mul, hexpD .black, hexpD .red, Derivation.leibniz]
    simp only [smul_eq_mul]
  simpa only [mapDerivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, hF_coeff,
    Algebra.smul_def, map_add, map_natCast, map_one, mul_comm] using
    congrArg (PowerSeries.coeff i) hFD

/-- Iterating $D$ on $H_0$ recovers $i!$ times the factorial-rescaled polynomial $H_i$. -/
theorem iterate_arcDeriv_H_poly_zero (K : Type*) [CommRing K] [Algebra ℚ K] (r i : ℕ) :
    (⇑(arcDeriv K))^[i] (H_poly K r 0) =
      (i.factorial : K) • factorialRescale K (H_poly K r i) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_smul]
    have hsupp : ∀ c : ArcColor, factorialRescale K (X (c, 0)) = X (c, 0) := fun c ↦ by simp
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hc0 : H_poly K 0 0 = 1 - X (.black, 0) * X (.red, 0) := by
        rw [H_poly_eq, pow_zero, map_sub, PowerSeries.coeff_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_arcSeries, coeff_arcSeries]
      rw [hc0, map_sub, map_one, map_mul, hsupp, hsupp]
    · rw [H_poly_zero K hr, map_sub, map_pow, map_mul, hsupp, hsupp, hsupp]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, (arcDeriv K).map_smul, arcDeriv_factorialRescale_H_poly,
      smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm (i.factorial : K)]
    push_cast; rfl

/-- Under the characteristic-zero factorial rescaling $c_i \mapsto c_i / i!$, the arc ideal
$(H_i \mid i \ge 0)$ coincides with the differential ideal generated by $H_0$ under $D$. -/
theorem map_factorialRescale_span_H_poly_eq_differentialSpan
    (K : Type*) [CommRing K] [Algebra ℚ K] (r : ℕ) :
    Ideal.map (factorialRescale K).toRingHom (Ideal.span (Set.range (H_poly K r))) =
      Ideal.differentialSpan (arcDeriv K) {H_poly K r 0} := by
  rw [Ideal.map_span, Ideal.differentialSpan_def]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hunit : (1 / (i.factorial : ℚ)) • ((i.factorial : K) •
        factorialRescale K (H_poly K r i)) = factorialRescale K (H_poly K r i) := by
      have hcast : ((i.factorial : K) : K) • factorialRescale K (H_poly K r i) =
          (i.factorial : ℚ) • factorialRescale K (H_poly K r i) := by
        rw [← IsScalarTower.algebraMap_smul K (i.factorial : ℚ), map_natCast]
      rw [hcast, smul_smul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), one_smul]
    let S0 : Set (ArcRing K) :=
      {y | ∃ n x, x ∈ ({H_poly K r 0} : Set (ArcRing K)) ∧ (⇑(arcDeriv K))^[n] x = y}
    have hmem0 : (⇑(arcDeriv K))^[i] (H_poly K r 0) ∈ Ideal.span S0 :=
      Ideal.subset_span (show _ ∈ S0 from ⟨i, H_poly K r 0, rfl, rfl⟩)
    change factorialRescale K (H_poly K r i) ∈ Ideal.span S0
    rw [← hunit, ← iterate_arcDeriv_H_poly_zero, ← IsScalarTower.algebraMap_smul K,
      Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hmem0
  · rw [Ideal.span_le]
    rintro _ ⟨i, _, rfl, rfl⟩
    let S1 : Set (ArcRing K) := (factorialRescale K).toRingHom '' Set.range (H_poly K r)
    have hmem1 : factorialRescale K (H_poly K r i) ∈ Ideal.span S1 :=
      Ideal.subset_span ⟨H_poly K r i, Set.mem_range_self i, rfl⟩
    change (⇑(arcDeriv K))^[i] (H_poly K r 0) ∈ Ideal.span S1
    rw [iterate_arcDeriv_H_poly_zero, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hmem1

/-- The factorial-rescaled arc ideal $(H_i \mid i \ge 0)$ is a $D$-differential ideal of
`ArcRing K`. -/
theorem isDifferential_map_factorialRescale_span_H_poly
    (K : Type*) [CommRing K] [Algebra ℚ K] (r : ℕ) :
    (Ideal.map (factorialRescale K).toRingHom
      (Ideal.span (Set.range (H_poly K r)))).IsDifferential (arcDeriv K) := by
  rw [map_factorialRescale_span_H_poly_eq_differentialSpan]
  exact Ideal.isDifferential_differentialSpan (arcDeriv K) {H_poly K r 0}

/-! ### 3. Centered arc polynomial ring $\mathcal{S}$, ideal $\mathfrak{a}$, and $\mathrm{AHP}$ -/

/-- Centered arc coordinate polynomial ring $\mathcal{S} = K[x_i, y_i, z_i : i \ge 1]$. -/
abbrev CenteredRing (K : Type*) [CommSemiring K] : Type _ :=
  MvPolynomial (ArcColor × ℕ+) K

/-- Weight assignment $w(x_i) = w(y_i) = w(z_i) = i$ on `CenteredRing K`. -/
def arcWeight (p : ArcColor × ℕ+) : ℕ :=
  p.2.1

@[simp]
theorem arcWeight_apply (c : ArcColor) (i : ℕ+) : arcWeight (c, i) = i.1 := by rw [arcWeight]

theorem arcWeight_pos (p : ArcColor × ℕ+) : 0 < arcWeight p := p.2.2

/-- Specialization homomorphism $K[x_i, y_i, z_i : i \ge 0] \to_K \mathcal{S}$ setting
$x_0 = y_0 = z_0 = 0$. -/
noncomputable def centerEval (K : Type*) [CommSemiring K] :
    ArcRing K →ₐ[K] CenteredRing K :=
  aeval fun p : ArcColor × ℕ ↦ if h : 0 < p.2 then X (p.1, ⟨p.2, h⟩) else 0

/-- Centered coordinate formal power series $\sum_{i \ge 1} c_i t^i \in \mathcal{S}\llbracket X
\rrbracket$ with constant term $0$. -/
noncomputable def centeredSeries (K : Type*) [CommSemiring K] (c : ArcColor) :
    (CenteredRing K)⟦X⟧ :=
  PowerSeries.mk fun i ↦ if h : 0 < i then X (c, ⟨i, h⟩) else 0

@[simp]
theorem constantCoeff_centeredSeries (K : Type*) [CommSemiring K] (c : ArcColor) :
    PowerSeries.constantCoeff (centeredSeries K c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, centeredSeries, PowerSeries.coeff_mk]
  simp

theorem coeff_centeredSeries_pos (K : Type*) [CommSemiring K] (c : ArcColor) {i : ℕ}
    (hi : 0 < i) :
    PowerSeries.coeff i (centeredSeries K c) = X (c, ⟨i, hi⟩) := by
  rw [centeredSeries, PowerSeries.coeff_mk]
  simp [hi]

/-- Centered arc equation $\overline{H}_i \in \mathcal{S}$ ($i \ge 1$), obtained from $H_i$ by
setting $x_0 = y_0 = z_0 = 0$. -/
noncomputable def Hbar (K : Type*) [CommRing K] (r : ℕ) (i : ℕ+) : CenteredRing K :=
  centerEval K (H_poly K r i.1)

theorem Hbar_eq_coeff (K : Type*) [CommRing K] (r : ℕ) (i : ℕ+) :
    Hbar K r i =
      PowerSeries.coeff i.1
        (centeredSeries K .green ^ r - centeredSeries K .black * centeredSeries K .red) := by
  let ψ : ArcRing K →+* CenteredRing K := (centerEval K).toRingHom
  have hmap : ∀ c : ArcColor, PowerSeries.map ψ (arcSeries K c) = centeredSeries K c := fun c ↦
    PowerSeries.ext fun j ↦ by
      simp only [PowerSeries.coeff_map, coeff_arcSeries, centeredSeries, PowerSeries.coeff_mk]
      exact aeval_X _ (c, j)
  calc
    Hbar K r i = ψ (H_poly K r i.1) := rfl
    _ = PowerSeries.coeff i.1
          (PowerSeries.map ψ
            (arcSeries K .green ^ r - arcSeries K .black * arcSeries K .red)) := by
        rw [H_poly_eq, PowerSeries.coeff_map]
    _ = PowerSeries.coeff i.1
          (centeredSeries K .green ^ r - centeredSeries K .black * centeredSeries K .red) := by
        rw [map_sub, map_pow, map_mul, hmap, hmap, hmap]

/-- Explicit expansion of $\overline{H}_i$ separating the pure green jet term $[t^i] z(t)^r$ from
the quadratic black-red sum $-\sum_{a+b=i,\, a,b \ge 1} x_a y_b$. -/
theorem Hbar_eq_green_sub_sum (K : Type*) [CommRing K] (r : ℕ) (i : ℕ+) :
    Hbar K r i =
      PowerSeries.coeff i.1 (centeredSeries K .green ^ r) -
        ∑ ab ∈ ((Finset.antidiagonal i.1).filter fun ab : ℕ × ℕ ↦ 0 < ab.1 ∧ 0 < ab.2).attach,
          X (.black, ⟨ab.1.1, (Finset.mem_filter.mp ab.2).2.1⟩) *
            X (.red, ⟨ab.1.2, (Finset.mem_filter.mp ab.2).2.2⟩) := by
  rw [Hbar_eq_coeff, map_sub, PowerSeries.coeff_mul]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun ab : ℕ × ℕ ↦ 0 < ab.1 ∧ 0 < ab.2)]
  · rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp ab.2
    rw [coeff_centeredSeries_pos K .black ha, coeff_centeredSeries_pos K .red hb]
  · intro ab _ hne
    by_contra hnot
    simp only [not_and_or, not_lt, Nat.le_zero] at hnot
    rcases hnot with ha | hb
    · rw [ha, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_centeredSeries,
        zero_mul] at hne
      exact hne rfl
    · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_centeredSeries,
        mul_zero] at hne
      exact hne rfl

/-- For $r \ge 2$, the weight-$1$ centered equation $\overline{H}_1$ vanishes identically. -/
@[simp]
theorem Hbar_one_eq_zero (K : Type*) [CommRing K] {r : ℕ} (hr : 2 ≤ r) :
    Hbar K r 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [Hbar_eq_coeff, show (1 : ℕ+).1 = 1 from rfl, map_sub]
  have h1 : PowerSeries.coeff 1 (centeredSeries K .black * centeredSeries K .red) = 0 := by
    rw [PowerSeries.coeff_mul, hant]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h2 : PowerSeries.coeff 1 (centeredSeries K .green ^ (2 + k)) = 0 := by
    rw [pow_add, pow_two, mul_assoc, PowerSeries.coeff_mul, hant]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [h1, h2, sub_self]

theorem isWeightedHomogeneous_coeff_centeredSeries_pow (K : Type*) [CommSemiring K]
    (c : ArcColor) (r m : ℕ) :
    IsWeightedHomogeneous arcWeight (PowerSeries.coeff m (centeredSeries K c ^ r)) m := by
  induction r generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hm
    · subst hm; exact isWeightedHomogeneous_one K arcWeight
    · exact isWeightedHomogeneous_zero K arcWeight m
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine IsWeightedHomogeneous.sum _ _ m fun pq hpq ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hpq]
    refine (ih pq.1).mul ?_
    rcases Nat.eq_zero_or_pos pq.2 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_centeredSeries]
      exact isWeightedHomogeneous_zero K arcWeight 0
    · rw [coeff_centeredSeries_pos K c hpos]
      exact isWeightedHomogeneous_X K arcWeight (c, ⟨pq.2, hpos⟩)

/-- Every centered arc equation $\overline{H}_i$ is weighted homogeneous of weight $i$. -/
theorem isWeightedHomogeneous_Hbar (K : Type*) [CommRing K] (r : ℕ) (i : ℕ+) :
    IsWeightedHomogeneous arcWeight (Hbar K r i) i.1 := by
  have hc (c : ArcColor) (m : ℕ) :
      IsWeightedHomogeneous arcWeight (PowerSeries.coeff m (centeredSeries K c)) m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_centeredSeries]
      exact isWeightedHomogeneous_zero K arcWeight 0
    · rw [coeff_centeredSeries_pos K c hpos]
      exact isWeightedHomogeneous_X K arcWeight (c, ⟨m, hpos⟩)
  rw [Hbar_eq_coeff, map_sub]
  refine (isWeightedHomogeneous_coeff_centeredSeries_pow K .green r i.1).sub ?_
  rw [PowerSeries.coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ i.1 fun pq hpq ↦
    Finset.mem_antidiagonal.mp hpq ▸ (hc .black pq.1).mul (hc .red pq.2)

/-- Defining ideal $\mathfrak{a} = (\overline{H}_i \mid i \ge 1) \subset \mathcal{S}$ of the
centered arc space $X_{r-1,\infty}^0$ at the origin. -/
noncomputable def ideal_a (K : Type*) [CommRing K] (r : ℕ) : Ideal (CenteredRing K) :=
  Ideal.span (Set.range (Hbar K r))

theorem ideal_a_def (K : Type*) [CommRing K] (r : ℕ) :
    ideal_a K r = Ideal.span (Set.range (Hbar K r)) := by rw [ideal_a]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The centered arc ideal $\mathfrak{a}$ is weighted homogeneous with respect to `arcWeight`. -/
theorem isHomogeneous_ideal_a (K : Type*) [CommRing K] (r : ℕ) :
    (ideal_a K r).IsHomogeneous (weightedHomogeneousSubmodule K arcWeight) := by
  rw [ideal_a_def]
  exact Ideal.homogeneous_span _ _ fun _ ⟨i, h⟩ ↦ h ▸ ⟨i.1, isWeightedHomogeneous_Hbar K r i⟩

/-- Coordinate ring $\mathcal{A}^0 = \mathcal{S} / \mathfrak{a}$ of arcs on $X_{r-1}$ centered at
the singular point $0$. -/
abbrev A0 (K : Type*) [CommRing K] (r : ℕ) : Type _ :=
  CenteredRing K ⧸ ideal_a K r

/-- Arc Hilbert–Poincaré series $\mathrm{AHP}_{X_{r-1},0}(q) = \sum_{n \ge 0} (\dim_K
\mathcal{A}^0_n) q^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def AHP_series (K : Type*) [CommRing K] (r : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Module.finrank K
      (TauCeti.GradedAlgebra.quotientPiece
        (weightedHomogeneousSubmodule K arcWeight) (ideal_a K r) n) : ℤ)

@[simp]
theorem coeff_AHP_series (K : Type*) [CommRing K] (r n : ℕ) :
    PowerSeries.coeff n (AHP_series K r) =
      (Module.finrank K
        ((weightedHomogeneousSubmodule K arcWeight n).map
          (Ideal.Quotient.mkₐ K (ideal_a K r)).toLinearMap) : ℤ) := by
  rw [AHP_series, PowerSeries.coeff_mk, TauCeti.GradedAlgebra.quotientPiece_def]

/-! ### 4. Bijections between monomials and ordinary / $3$-colored partitions -/

/-- Weight assignment $w(x_i) = i$ on single-color variables $\mathbb{N}_+$. -/
def posWeight (i : ℕ+) : ℕ := i.1

@[simp]
theorem posWeight_apply (i : ℕ+) : posWeight i = i.1 := by rw [posWeight]

/-- Multiset of positive parts associated to a multiplicity function $f : \mathbb{N}_+ \to_0
\mathbb{N}$. -/
def partsOfFinsupp (f : ℕ+ →₀ ℕ) : Multiset ℕ :=
  f.sum fun i e ↦ Multiset.replicate e i.1

private theorem pos_of_mem_partsOfFinsupp {f : ℕ+ →₀ ℕ} {x : ℕ} (hx : x ∈ partsOfFinsupp f) :
    0 < x := by
  rw [partsOfFinsupp, Finsupp.sum, Multiset.mem_sum] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact Multiset.eq_of_mem_replicate hi ▸ i.2

@[simp]
theorem sum_partsOfFinsupp (f : ℕ+ →₀ ℕ) :
    (partsOfFinsupp f).sum = Finsupp.weight posWeight f := by
  rw [partsOfFinsupp, Finsupp.weight_apply, Finsupp.sum, Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; rw [Multiset.sum_replicate, posWeight_apply]

@[simp]
theorem count_partsOfFinsupp (f : ℕ+ →₀ ℕ) (i : ℕ+) :
    (partsOfFinsupp f).count i.1 = f i := by
  classical
  rw [partsOfFinsupp, Finsupp.sum, Multiset.count_sum', Finset.sum_eq_single i]
  · simp
  · intro j _ hji; have hne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
    simp [Multiset.count_replicate, hne]
  · intro hi; rw [Finsupp.notMem_support_iff.mp hi, Multiset.replicate_zero, Multiset.count_zero]

/-- Multiplicity function $\mathbb{N}_+ \to_0 \mathbb{N}$ associated to an integer partition
$p \vdash n$. -/
noncomputable def finsuppOfPartition {n : ℕ} (p : n.Partition) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset ((Finset.range n).map ⟨Nat.succPNat, Nat.succPNat_injective⟩)
    (fun i ↦ p.parts.count (i : ℕ)) fun i hi ↦ by
      have hle : (i : ℕ) ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem (Multiset.count_ne_zero.mp hi)
      have hipos : 0 < (i : ℕ) := i.pos
      exact Finset.mem_map.mpr ⟨(i : ℕ) - 1, Finset.mem_range.mpr (by omega),
        PNat.eq (by simp; omega)⟩

@[simp]
theorem finsuppOfPartition_apply {n : ℕ} (p : n.Partition) (i : ℕ+) :
    finsuppOfPartition p i = p.parts.count i.1 := by
  rw [finsuppOfPartition, Finsupp.onFinset_apply]; rfl

private theorem partsOfFinsupp_finsuppOfPartition {n : ℕ} (p : n.Partition) :
    partsOfFinsupp (finsuppOfPartition p) = p.parts := by
  ext k; rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Multiset.count_eq_zero_of_notMem fun h ↦ (lt_irrefl 0) (pos_of_mem_partsOfFinsupp h),
      Multiset.count_eq_zero_of_notMem fun h ↦ (lt_irrefl 0) (p.parts_pos h)]
  · exact (count_partsOfFinsupp (finsuppOfPartition p) ⟨k, hk⟩).trans
      (finsuppOfPartition_apply p ⟨k, hk⟩)

/-- Canonical bijection between weight-$n$ exponent vectors in a single-color variable set
$\mathbb{N}_+$ and ordinary integer partitions of $n$. -/
noncomputable def monomialEquivPartition (n : ℕ) :
    {f : ℕ+ →₀ ℕ // Finsupp.weight posWeight f = n} ≃ n.Partition where
  toFun f := { parts := partsOfFinsupp f.1, parts_pos := @pos_of_mem_partsOfFinsupp f.1,
               parts_sum := (sum_partsOfFinsupp f.1).trans f.2 }
  invFun p := ⟨finsuppOfPartition p, by
    rw [← sum_partsOfFinsupp, partsOfFinsupp_finsuppOfPartition, p.parts_sum]⟩
  left_inv f := Subtype.ext <| Finsupp.ext fun i ↦
    (finsuppOfPartition_apply _ i).trans (count_partsOfFinsupp f.1 i)
  right_inv p := Nat.Partition.ext (partsOfFinsupp_finsuppOfPartition p)

@[simp]
theorem count_monomialEquivPartition_parts {n : ℕ}
    (f : {f : ℕ+ →₀ ℕ // Finsupp.weight posWeight f = n}) (i : ℕ+) :
    (monomialEquivPartition n f).parts.count i.1 = f.1 i := by
  rw [monomialEquivPartition]; exact count_partsOfFinsupp f.1 i

private theorem finsuppOfPartition_monomialEquivPartition {n : ℕ}
    (f : {f : ℕ+ →₀ ℕ // Finsupp.weight posWeight f = n}) :
    finsuppOfPartition (monomialEquivPartition n f) = f.1 :=
  Finsupp.ext fun i ↦ (finsuppOfPartition_apply _ i).trans (count_monomialEquivPartition_parts f i)

/-- Extract the single-color exponent vector $i \mapsto c(\mathrm{col}, i)$ from a $3$-colored
exponent vector $c$. -/
noncomputable def colorSlice (col : ArcColor) (c : (ArcColor × ℕ+) →₀ ℕ) : ℕ+ →₀ ℕ :=
  Finsupp.comapDomain (fun i : ℕ+ ↦ (col, i)) c
    (Function.Injective.injOn fun _ _ h ↦ (Prod.mk.inj h).2)

@[simp]
theorem colorSlice_apply (col : ArcColor) (c : (ArcColor × ℕ+) →₀ ℕ) (i : ℕ+) :
    colorSlice col c i = c (col, i) := by rw [colorSlice, Finsupp.comapDomain_apply]

private theorem colorSlice_add (col : ArcColor) (a b : (ArcColor × ℕ+) →₀ ℕ) :
    colorSlice col (a + b) = colorSlice col a + colorSlice col b := by ext i; simp

private theorem colorSlice_mapDomain (c₁ c₂ : ArcColor) (f : ℕ+ →₀ ℕ) :
    colorSlice c₁ (f.mapDomain (c₂, ·)) = if c₁ = c₂ then f else 0 := by
  ext i
  by_cases h : c₁ = c₂
  · subst h; simp only [↓reduceIte, colorSlice_apply]
    exact Finsupp.mapDomain_apply_of_injective (fun _ _ eq ↦ (Prod.mk.inj eq).2) f i
  · simp only [h, ↓reduceIte, Finsupp.zero_apply, colorSlice_apply]
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨_, hj⟩; exact h (Prod.mk.inj hj).1.symm

private theorem eq_sum_mapDomain_colorSlice (c : (ArcColor × ℕ+) →₀ ℕ) :
    c = (colorSlice .black c).mapDomain (ArcColor.black, ·) +
        (colorSlice .red c).mapDomain (ArcColor.red, ·) +
        (colorSlice .green c).mapDomain (ArcColor.green, ·) := by
  ext ⟨col, i⟩
  rw [← colorSlice_apply col c i, ← colorSlice_apply col _ i, colorSlice_add, colorSlice_add,
    colorSlice_mapDomain, colorSlice_mapDomain, colorSlice_mapDomain]
  cases col <;> simp

private theorem weight_mapDomain_color (col : ArcColor) (f : ℕ+ →₀ ℕ) :
    Finsupp.weight arcWeight (f.mapDomain (col, ·)) = Finsupp.weight posWeight f := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun p e ↦ e • arcWeight p)
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [arcWeight_apply, posWeight_apply]

private theorem weight_eq_sum_colorSlice (c : (ArcColor × ℕ+) →₀ ℕ) :
    Finsupp.weight arcWeight c =
      Finsupp.weight posWeight (colorSlice .black c) +
      Finsupp.weight posWeight (colorSlice .red c) +
      Finsupp.weight posWeight (colorSlice .green c) := by
  conv_lhs => rw [eq_sum_mapDomain_colorSlice c]
  rw [map_add, map_add, weight_mapDomain_color, weight_mapDomain_color, weight_mapDomain_color]

private theorem threeColoredPartition_ext_parts {n : ℕ} {p q : ThreeColoredPartition n}
    (hb : p.black.parts = q.black.parts) (hr : p.red.parts = q.red.parts)
    (hg : p.green.parts = q.green.parts) : p = q := by
  have hnb : p.nb = q.nb := by rw [← p.black.parts_sum, hb, q.black.parts_sum]
  have hnr : p.nr = q.nr := by rw [← p.red.parts_sum, hr, q.red.parts_sum]
  have hng : p.ng = q.ng := by rw [← p.green.parts_sum, hg, q.green.parts_sum]
  cases p; cases q
  dsimp only at hb hr hg hnb hnr hng
  subst hnb; subst hnr; subst hng
  congr 1
  · exact Nat.Partition.ext hb
  · exact Nat.Partition.ext hr
  · exact Nat.Partition.ext hg

/-- Canonical bijection between weight-$n$ monomials in $\mathcal{S} = K[x_i, y_i, z_i : i \ge 1]$
and $3$-colored partitions of $n$. -/
noncomputable def monomialEquivThreeColoredPartition (n : ℕ) :
    {c : (ArcColor × ℕ+) →₀ ℕ // Finsupp.weight arcWeight c = n} ≃ ThreeColoredPartition n where
  toFun c :=
    { nb := Finsupp.weight posWeight (colorSlice .black c.1)
      nr := Finsupp.weight posWeight (colorSlice .red c.1)
      ng := Finsupp.weight posWeight (colorSlice .green c.1)
      sum_eq := (weight_eq_sum_colorSlice c.1).symm.trans c.2
      black := monomialEquivPartition _ ⟨colorSlice .black c.1, rfl⟩
      red := monomialEquivPartition _ ⟨colorSlice .red c.1, rfl⟩
      green := monomialEquivPartition _ ⟨colorSlice .green c.1, rfl⟩ }
  invFun p :=
    ⟨(finsuppOfPartition p.black).mapDomain (ArcColor.black, ·) +
      (finsuppOfPartition p.red).mapDomain (ArcColor.red, ·) +
      (finsuppOfPartition p.green).mapDomain (ArcColor.green, ·), by
      have hb := ((monomialEquivPartition p.nb).symm p.black).2
      have hr := ((monomialEquivPartition p.nr).symm p.red).2
      have hg := ((monomialEquivPartition p.ng).symm p.green).2
      rw [map_add, map_add, weight_mapDomain_color, weight_mapDomain_color, weight_mapDomain_color]
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hb hr) hg).trans p.sum_eq⟩
  left_inv c := Subtype.ext <| by
    dsimp only
    rw [finsuppOfPartition_monomialEquivPartition, finsuppOfPartition_monomialEquivPartition,
      finsuppOfPartition_monomialEquivPartition, ← eq_sum_mapDomain_colorSlice c.1]
  right_inv p := by
    let e := (finsuppOfPartition p.black).mapDomain (ArcColor.black, ·) +
        (finsuppOfPartition p.red).mapDomain (ArcColor.red, ·) +
        (finsuppOfPartition p.green).mapDomain (ArcColor.green, ·)
    have hsb : colorSlice .black e = finsuppOfPartition p.black := by
      simp [e, colorSlice_add, colorSlice_mapDomain]
    have hsr : colorSlice .red e = finsuppOfPartition p.red := by
      simp [e, colorSlice_add, colorSlice_mapDomain]
    have hsg : colorSlice .green e = finsuppOfPartition p.green := by
      simp [e, colorSlice_add, colorSlice_mapDomain]
    refine threeColoredPartition_ext_parts ?_ ?_ ?_
    · dsimp only; rw [monomialEquivPartition]
      exact (congrArg partsOfFinsupp hsb).trans (partsOfFinsupp_finsuppOfPartition p.black)
    · dsimp only; rw [monomialEquivPartition]
      exact (congrArg partsOfFinsupp hsr).trans (partsOfFinsupp_finsuppOfPartition p.red)
    · dsimp only; rw [monomialEquivPartition]
      exact (congrArg partsOfFinsupp hsg).trans (partsOfFinsupp_finsuppOfPartition p.green)

@[simp]
theorem count_black_monomialEquiv {n : ℕ}
    (c : {c : (ArcColor × ℕ+) →₀ ℕ // Finsupp.weight arcWeight c = n}) (i : ℕ+) :
    (monomialEquivThreeColoredPartition n c).black.parts.count i.1 = c.1 (.black, i) := by
  rw [monomialEquivThreeColoredPartition]
  exact (count_monomialEquivPartition_parts _ i).trans (colorSlice_apply _ _ _)

@[simp]
theorem count_red_monomialEquiv {n : ℕ}
    (c : {c : (ArcColor × ℕ+) →₀ ℕ // Finsupp.weight arcWeight c = n}) (i : ℕ+) :
    (monomialEquivThreeColoredPartition n c).red.parts.count i.1 = c.1 (.red, i) := by
  rw [monomialEquivThreeColoredPartition]
  exact (count_monomialEquivPartition_parts _ i).trans (colorSlice_apply _ _ _)

@[simp]
theorem count_green_monomialEquiv {n : ℕ}
    (c : {c : (ArcColor × ℕ+) →₀ ℕ // Finsupp.weight arcWeight c = n}) (i : ℕ+) :
    (monomialEquivThreeColoredPartition n c).green.parts.count i.1 = c.1 (.green, i) := by
  rw [monomialEquivThreeColoredPartition]
  exact (count_monomialEquivPartition_parts _ i).trans (colorSlice_apply _ _ _)

/-! ### 5. Monomial ideals $I_r$, $J_r$, and partition correspondences -/

/-- Exponent set of the green monomial ideal $I_r = (z_i^{r-a} z_{i+1}^a \mid i \ge 1,\,
0 \le a < r)$. -/
def exponents_I (r : ℕ) : Set ((ArcColor × ℕ+) →₀ ℕ) :=
  {α | ∃ (i : ℕ+) (a : ℕ), a < r ∧
    α = Finsupp.single (.green, i) (r - a) + Finsupp.single (.green, i + 1) a}

/-- Green monomial ideal $I_r = (z_i^r, z_i^{r-1} z_{i+1}, \dots, z_i z_{i+1}^{r-1} \mid i \ge 1)$
in $\mathcal{S} = K[x_i, y_i, z_i : i \ge 1]$. -/
noncomputable def ideal_I (K : Type*) [CommSemiring K] (r : ℕ) : Ideal (CenteredRing K) :=
  Ideal.span {f | ∃ (i : ℕ+) (a : ℕ), a < r ∧
    f = X (.green, i) ^ (r - a) * X (.green, i + 1) ^ a}

theorem ideal_I_eq_span_monomial (K : Type*) [CommSemiring K] (r : ℕ) :
    ideal_I K r = Ideal.span ((fun α ↦ monomial α (1 : K)) '' exponents_I r) := by
  rw [ideal_I]
  refine congrArg Ideal.span (Set.ext fun f ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_image, exponents_I]
  constructor
  · rintro ⟨i, a, ha, rfl⟩
    refine ⟨_, ⟨i, a, ha, rfl⟩, ?_⟩
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  · rintro ⟨_, ⟨i, a, ha, rfl⟩, rfl⟩
    refine ⟨i, a, ha, ?_⟩
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-- Exponent set of the candidate initial ideal $J_r \subset \mathcal{S}$, combining `exponents_I`
with the type-2 monomials $x_k y_{i_1}\cdots y_{i_k}$ ($k + i_k \le r - 1$) and type-3 monomials
$x_k y_{i_1}\cdots y_{i_k} z_{j_1}\cdots z_{j_{k+i_k-r+1}}$ ($k + i_k \ge r$, $j_t \ge 2$). -/
def exponents_J (r : ℕ) : Set ((ArcColor × ℕ+) →₀ ℕ) :=
  exponents_I r ∪
  {α | ∃ (k : ℕ+) (ys : List ℕ+) (hlen : ys.length = k.1),
    ys.Pairwise (· ≤ ·) ∧
    k.1 + (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ k.2))).1 ≤ r - 1 ∧
    α = Finsupp.single (.black, k) 1 + (ys.map fun i ↦ Finsupp.single (.red, i) 1).sum} ∪
  {α | ∃ (k : ℕ+) (ys : List ℕ+) (hlen : ys.length = k.1) (zs : List ℕ+),
    ys.Pairwise (· ≤ ·) ∧
    r ≤ k.1 + (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ k.2))).1 ∧
    zs.length = k.1 + (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ k.2))).1 - r + 1 ∧
    zs.Pairwise (· ≤ ·) ∧ (∀ j ∈ zs, 2 ≤ j.1) ∧
    α = Finsupp.single (.black, k) 1 + (ys.map fun i ↦ Finsupp.single (.red, i) 1).sum +
      (zs.map fun j ↦ Finsupp.single (.green, j) 1).sum}

theorem prod_map_X_eq_monomial_sum {σ : Type*} (K : Type*) [CommSemiring K]
    (emb : ℕ+ → σ) (l : List ℕ+) :
    (l.map fun i ↦ (X (emb i) : MvPolynomial σ K)).prod =
      monomial (l.map fun i ↦ Finsupp.single (emb i) 1).sum (1 : K) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih, X,
      monomial_mul_monomial, one_mul]

/-- Candidate initial ideal $J_r \subset \mathcal{S}$ generated by $I_r$ together with the
monomials $x_k y_{i_1}\cdots y_{i_k}$ ($k + i_k \le r - 1$) and
$x_k y_{i_1}\cdots y_{i_k} z_{j_1}\cdots z_{j_{k+i_k-r+1}}$ ($k + i_k \ge r$, $j_t \ge 2$). -/
noncomputable def ideal_J (K : Type*) [CommSemiring K] (r : ℕ) : Ideal (CenteredRing K) :=
  Ideal.span
    ({f | ∃ (i : ℕ+) (a : ℕ), a < r ∧
        f = X (.green, i) ^ (r - a) * X (.green, i + 1) ^ a} ∪
     {f | ∃ (k : ℕ+) (ys : List ℕ+) (hlen : ys.length = k.1),
        ys.Pairwise (· ≤ ·) ∧
        k.1 + (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ k.2))).1 ≤ r - 1 ∧
        f = X (.black, k) * (ys.map fun i ↦ X (.red, i)).prod} ∪
     {f | ∃ (k : ℕ+) (ys : List ℕ+) (hlen : ys.length = k.1) (zs : List ℕ+),
        ys.Pairwise (· ≤ ·) ∧
        r ≤ k.1 + (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ k.2))).1 ∧
        zs.length = k.1 + (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ k.2))).1 - r + 1 ∧
        zs.Pairwise (· ≤ ·) ∧ (∀ j ∈ zs, 2 ≤ j.1) ∧
        f = X (.black, k) * (ys.map fun i ↦ X (.red, i)).prod *
          (zs.map fun j ↦ X (.green, j)).prod})

theorem ideal_J_eq_span_monomial (K : Type*) [CommSemiring K] (r : ℕ) :
    ideal_J K r = Ideal.span ((fun α ↦ monomial α (1 : K)) '' exponents_J r) := by
  rw [ideal_J]
  refine congrArg Ideal.span (Set.ext fun f ↦ ?_)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, exponents_J, exponents_I]
  constructor
  · rintro ((⟨i, a, ha, rfl⟩ | ⟨k, ys, hlen, hp, hle, rfl⟩) |
        ⟨k, ys, hlen, zs, hp, hge, hzl, hzp, hj2, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨i, a, ha, rfl⟩), by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]⟩
    · exact ⟨_, Or.inl (Or.inr ⟨k, ys, hlen, hp, hle, rfl⟩), by
        rw [prod_map_X_eq_monomial_sum K (ArcColor.red, ·), X, monomial_mul_monomial, one_mul]⟩
    · exact ⟨_, Or.inr ⟨k, ys, hlen, zs, hp, hge, hzl, hzp, hj2, rfl⟩, by
        rw [prod_map_X_eq_monomial_sum K (ArcColor.red, ·),
          prod_map_X_eq_monomial_sum K (ArcColor.green, ·), X, monomial_mul_monomial,
          monomial_mul_monomial, one_mul, one_mul]⟩
  · rintro ⟨_, (⟨i, a, ha, rfl⟩ | ⟨k, ys, hlen, hp, hle, rfl⟩) |
        ⟨k, ys, hlen, zs, hp, hge, hzl, hzp, hj2, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨i, a, ha, by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]⟩)
    · exact Or.inl (Or.inr ⟨k, ys, hlen, hp, hle, by
        rw [prod_map_X_eq_monomial_sum K (ArcColor.red, ·), X, monomial_mul_monomial, one_mul]⟩)
    · exact Or.inr ⟨k, ys, hlen, zs, hp, hge, hzl, hzp, hj2, by
        rw [prod_map_X_eq_monomial_sum K (ArcColor.red, ·),
          prod_map_X_eq_monomial_sum K (ArcColor.green, ·), X, monomial_mul_monomial,
          monomial_mul_monomial, one_mul, one_mul]⟩

theorem monomial_one_mem_span_monomial_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set (σ →₀ ℕ)} {c : σ →₀ ℕ} :
    monomial c (1 : R) ∈ Ideal.span ((fun α ↦ monomial α (1 : R)) '' S) ↔ ∃ α ∈ S, α ≤ c := by
  classical
  rw [mem_ideal_span_monomial_image]
  simp [support_monomial, one_ne_zero]

private theorem count_pair_le_length {u v : ℕ} (hne : u ≠ v) :
    ∀ t : List ℕ, t.count u + t.count v ≤ t.length
  | [] => by simp
  | b :: bs => by
    have ih := count_pair_le_length hne bs
    simp only [List.count_cons, List.length_cons, beq_iff_eq]; split_ifs <;> omega

private theorem isGordonList_self_iff_forall_count_add_lt {r : ℕ} (hr : 1 ≤ r) :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (∀ x ∈ l, 1 ≤ x) →
      (isGordonList r r l ↔ ∀ v : ℕ, 1 ≤ v → l.count v + l.count (v + 1) < r)
  | [], _, _ => by
    rw [isGordonList_iff]
    simp only [List.count_nil, List.length_nil, not_lt_zero, IsEmpty.forall_iff, implies_true,
      and_true, zero_add]
    exact ⟨fun h _ _ ↦ h, fun h ↦ h 1 le_rfl⟩
  | a :: as, hsort, hpos => by
    obtain ⟨hale, has_sort⟩ := List.pairwise_cons.mp hsort
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    have has_pos : ∀ x ∈ as, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    have ih := isGordonList_self_iff_forall_count_add_lt hr has_sort has_pos
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [isGordonList_iff]
      refine ⟨fun ⟨_, hj⟩ ↦ ?_, fun hall ↦ ?_⟩
      · have := hj 0 (by simp); simp at this
      · have := hall a ha1; rw [List.count_cons_self] at this; omega
    · have hgt_zero : ∀ u, a < u → as.count u = 0 := fun u hu ↦
        List.count_eq_zero.mpr fun hmem ↦ (hale u hmem).not_gt hu
      rw [isGordonList_iff]
      constructor
      · rintro ⟨hc1, hdiff⟩
        have has_gordon : isGordonList r r as := by
          rw [isGordonList_iff]
          refine ⟨(List.Sublist.cons _ (List.Sublist.refl as)).count_le 1 |>.trans_lt hc1,
            fun j hj ↦ ?_⟩
          simpa only [Nat.succ_add, List.getElem_cons_succ] using
            hdiff (j + 1) (by simp only [List.length_cons]; omega)
        have hall_as := ih.mp has_gordon
        have htop : (a :: as).count (a - 1) + (a :: as).count a < r := by
          rcases eq_or_lt_of_le ha1 with rfl | ha2
          · rw [Nat.sub_self, List.count_eq_zero.mpr fun h ↦ by have := hpos 0 h; omega, zero_add]
            exact hc1
          · have hne1 : a - 1 ≠ a := by omega
            rw [List.count_cons_of_ne hne1.symm, List.count_cons_self]
            by_cases hlen : r - 2 < as.length
            · have hj0 := hdiff 0 (by simp only [List.length_cons]; omega)
              have h0 : r - 1 = (r - 2) + 1 := by omega
              simp only [Nat.zero_add, List.getElem_cons_zero, h0, List.getElem_cons_succ] at hj0
              have hdrop_le : ∀ x ∈ as.drop (r - 2), x ≤ a - 2 := fun x hx ↦ by
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
                rw [List.getElem_drop]
                have hge : as[r - 2 + idx]'(by rw [List.length_drop] at hidx; omega) ≤
                    as[r - 2]'hlen := by
                  rcases Nat.eq_zero_or_pos idx with rfl | hpos_i
                  · simp
                  · exact List.pairwise_iff_getElem.mp has_sort (r - 2) (r - 2 + idx) hlen
                      (by rw [List.length_drop] at hidx; omega) (by omega)
                omega
              have hcnt_drop : ∀ w : ℕ, a - 1 ≤ w → (as.drop (r - 2)).count w = 0 := fun w hw ↦
                List.count_eq_zero.mpr fun hm ↦ by have := hdrop_le w hm; omega
              have hsum_le : as.count (a - 1) + as.count a ≤ (as.take (r - 2)).length := by
                conv_lhs => rw [(List.take_append_drop (r - 2) as).symm]
                rw [List.count_append, List.count_append, hcnt_drop (a - 1) le_rfl,
                  hcnt_drop a (by omega), add_zero, add_zero]
                exact count_pair_le_length hne1 (as.take (r - 2))
              have htake_len : (as.take (r - 2)).length ≤ r - 2 := List.length_take_le _ _
              omega
            · have := count_pair_le_length hne1 as; omega
        intro v hv
        rcases lt_trichotomy v (a - 1) with hlt | rfl | hgt
        · rw [List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega)]
          exact hall_as v hv
        · rw [show a - 1 + 1 = a from by omega]; exact htop
        · rcases eq_or_lt_of_le (show a ≤ v from by omega) with rfl | hgt'
          · have hc_succ : (a :: as).count (a + 1) = 0 := by
              rw [List.count_cons_of_ne (by omega), hgt_zero (a + 1) (by omega)]
            rw [hc_succ, add_zero]; exact (Nat.le_add_left _ _).trans_lt htop
          · rw [List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega),
              hgt_zero v hgt', hgt_zero (v + 1) (by omega)]; omega
      · intro hall
        have hall_as : ∀ v : ℕ, 1 ≤ v → as.count v + as.count (v + 1) < r := fun v hv ↦ by
          have := hall v hv
          have := (List.Sublist.cons a (List.Sublist.refl as)).count_le v
          have := (List.Sublist.cons a (List.Sublist.refl as)).count_le (v + 1); omega
        have has_gordon := (ih.mpr hall_as); rw [isGordonList_iff] at has_gordon
        refine ⟨(Nat.le_add_right _ _).trans_lt (hall 1 le_rfl), fun j hj ↦ ?_⟩
        rcases j with _ | j
        · have h0 : r - 1 = (r - 2) + 1 := by omega
          have hlen : r - 2 < as.length := by simp only [List.length_cons] at hj; omega
          simp only [Nat.zero_add, List.getElem_cons_zero, h0, List.getElem_cons_succ]
          by_contra! hgt
          have htake_len : (as.take (r - 1)).length = r - 1 := List.length_take_of_le (by omega)
          rcases eq_or_lt_of_le ha1 with rfl | ha2
          · have h1_mem : ∀ x ∈ as.take (r - 1), x = 1 := fun x hx ↦ by
              have := has_pos x (List.mem_of_mem_take hx)
              have := hale x (List.mem_of_mem_take hx); omega
            have h1_len : (as.take (r - 1)).length ≤ (as.take (r - 1)).count 1 := by
              suffices ∀ t : List ℕ, (∀ x ∈ t, x = 1) → t.length ≤ t.count 1 from this _ h1_mem
              intro t ht; induction t with
              | nil => simp
              | cons b bs iht =>
                rw [ht b List.mem_cons_self, List.count_cons_self, List.length_cons]
                have := iht fun x hx ↦ ht x (List.mem_cons_of_mem _ hx); omega
            have hle1 := (List.take_sublist (r - 1) as).count_le 1
            have htop := hall 1 le_rfl; rw [List.count_cons_self] at htop; omega
          · have htake_mem : ∀ x ∈ as.take (r - 1), x = a - 1 ∨ x = a := fun x hx ↦ by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
              rw [List.getElem_take]
              have hidx_lt : idx < r - 1 := by rw [List.length_take] at hidx; omega
              have hup : as[idx]'(by omega) ≤ a := hale _ (List.getElem_mem _)
              have hlo : as[r - 2]'hlen ≤ as[idx]'(by omega) := by
                rcases eq_or_lt_of_le (show idx ≤ r - 2 from by omega) with rfl | hlt'
                · exact le_rfl
                · exact List.pairwise_iff_getElem.mp has_sort idx (r - 2) (by omega) hlen hlt'
              omega
            have htake_sum : (as.take (r - 1)).length ≤
                (as.take (r - 1)).count (a - 1) + (as.take (r - 1)).count a := by
              suffices ∀ t : List ℕ, (∀ x ∈ t, x = a - 1 ∨ x = a) →
                  t.length ≤ t.count (a - 1) + t.count a from this _ htake_mem
              intro t ht; induction t with
              | nil => simp
              | cons b bs iht =>
                have hb := ht b List.mem_cons_self
                have hbs := iht fun x hx ↦ ht x (List.mem_cons_of_mem b hx)
                simp only [List.count_cons, List.length_cons, beq_iff_eq]
                rcases hb with rfl | rfl <;> split_ifs <;> omega
            have hle1 := (List.take_sublist (r - 1) as).count_le (a - 1)
            have hle2 := (List.take_sublist (r - 1) as).count_le a
            have htop := hall (a - 1) (by omega)
            rw [show a - 1 + 1 = a from by omega,
              List.count_cons_of_ne (by omega), List.count_cons_self] at htop
            omega
        · have hj' : j + (r - 1) < as.length := by simp only [List.length_cons] at hj; omega
          simpa only [Nat.succ_add, List.getElem_cons_succ] using has_gordon.2 j hj'

/-- Gordon's $\mathcal{B}_{r,r}$ condition on an integer partition is equivalent, for $r \ge 1$,
to every pair of consecutive positive integers appearing at most $r - 1$ times in total. -/
theorem isGordonB_self_iff_forall_count_add_lt {r n : ℕ} (hr : 1 ≤ r) (p : n.Partition) :
    isGordonB r r p ↔ ∀ v : ℕ, 1 ≤ v → p.parts.count v + p.parts.count (v + 1) < r := by
  rw [isGordonB_iff, isGordonList_self_iff_forall_count_add_lt hr (pairwise_ge_descParts p)
    (fun _ hx ↦ pos_of_mem_descParts hx)]
  simp only [count_descParts]

theorem green_divisible_I_iff {r : ℕ} (hr : 1 ≤ r) (f : ℕ+ →₀ ℕ) :
    (∃ α, (∃ (i : ℕ+) (a : ℕ), a < r ∧
      α = Finsupp.single i (r - a) + Finsupp.single (i + 1) a) ∧ α ≤ f) ↔
      ∃ i : ℕ+, r ≤ f i + f (i + 1) := by
  have hne : ∀ i : ℕ+, i ≠ i + 1 := fun i h ↦ by have := congrArg PNat.val h; simp at this
  constructor
  · rintro ⟨_, ⟨i, a, ha, rfl⟩, hle⟩
    have h1 := hle i; have h2 := hle (i + 1)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (hne i), add_zero] at h1
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hne i).symm, Finsupp.single_eq_same,
      zero_add] at h2
    exact ⟨i, by omega⟩
  · rintro ⟨i, hi⟩
    by_cases hci : 1 ≤ f i
    · refine ⟨_, ⟨i, min (r - 1) (f (i + 1)), by omega, rfl⟩, fun q ↦ ?_⟩
      by_cases hq1 : q = i
      · subst hq1; simp [Finsupp.single_eq_of_ne (hne q)]; omega
      · by_cases hq2 : q = i + 1
        · subst hq2; simp [Finsupp.single_eq_of_ne (hne i).symm]
        · simp [Finsupp.single_eq_of_ne hq1, Finsupp.single_eq_of_ne hq2]
    · refine ⟨_, ⟨i + 1, 0, hr, rfl⟩, fun q ↦ ?_⟩
      by_cases hq : q = i + 1
      · subst hq; simp; omega
      · simp [Finsupp.single_eq_of_ne hq]

/-- A monomial in $\mathcal{S}$ lies outside $I_r$ ($r \ge 1$) if and only if its green
sub-partition belongs to Gordon's class $\mathcal{B}_{r,r}$. -/
theorem monomial_notMem_ideal_I_iff_isGordonB {K : Type*} [CommSemiring K] [Nontrivial K]
    {r n : ℕ} (hr : 1 ≤ r) (c : (ArcColor × ℕ+) →₀ ℕ) (hc : Finsupp.weight arcWeight c = n) :
    monomial c (1 : K) ∉ ideal_I K r ↔
      isGordonB r r (monomialEquivThreeColoredPartition n ⟨c, hc⟩).green := by
  rw [ideal_I_eq_span_monomial, monomial_one_mem_span_monomial_iff,
    isGordonB_self_iff_forall_count_add_lt hr]
  have heqv : (∃ α ∈ exponents_I r, α ≤ c) ↔
      ∃ i : ℕ+, r ≤ colorSlice .green c i + colorSlice .green c (i + 1) := by
    rw [← green_divisible_I_iff hr (colorSlice .green c)]
    simp only [exponents_I, Set.mem_ofPred_eq]
    refine ⟨fun ⟨α, ⟨i, a, ha, hα⟩, hle⟩ ↦ ⟨_, ⟨i, a, ha, rfl⟩, fun j ↦ ?_⟩,
      fun ⟨β, ⟨i, a, ha, hβ⟩, hle⟩ ↦ ⟨_, ⟨i, a, ha, rfl⟩, fun ⟨col, j⟩ ↦ ?_⟩⟩
    · simpa only [hα, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and,
        colorSlice_apply] using hle (.green, j)
    · cases col
      · simp
      · simp
      · simpa only [hβ, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and,
          colorSlice_apply] using hle j
  rw [heqv]
  have hcnt (j : ℕ+) : (monomialEquivThreeColoredPartition n ⟨c, hc⟩).green.parts.count j.1 =
      colorSlice .green c j :=
    (count_green_monomialEquiv ⟨c, hc⟩ j).trans (colorSlice_apply _ _ _).symm
  constructor
  · intro hnot v hv
    let iv : ℕ+ := ⟨v, hv⟩; let iv1 : ℕ+ := ⟨v + 1, by omega⟩
    have hi : ¬ r ≤ colorSlice .green c iv + colorSlice .green c iv1 :=
      (show iv + 1 = iv1 from Subtype.ext rfl) ▸ fun h ↦ hnot ⟨iv, h⟩
    have hc1 : (monomialEquivThreeColoredPartition n ⟨c, hc⟩).green.parts.count v =
        colorSlice .green c iv := hcnt iv
    have hc2 : (monomialEquivThreeColoredPartition n ⟨c, hc⟩).green.parts.count (v + 1) =
        colorSlice .green c iv1 := hcnt iv1
    omega
  · rintro hall ⟨i, hi⟩
    let i1 : ℕ+ := ⟨i.1 + 1, by omega⟩
    rw [show i + 1 = i1 from Subtype.ext rfl] at hi
    have hc1 := hcnt i
    have hc2 : (monomialEquivThreeColoredPartition n ⟨c, hc⟩).green.parts.count (i.1 + 1) =
        colorSlice .green c i1 := hcnt i1
    have := hall i.1 i.2; omega

theorem sum_map_single_pos_apply (l : List ℕ+) (j : ℕ+) :
    (l.map fun i ↦ Finsupp.single i 1).sum j = l.count j := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons]
    by_cases hj : j = a
    · subst hj; simp; omega
    · rw [Finsupp.single_eq_of_ne hj, zero_add]
      simp [Ne.symm hj]

private theorem sum_map_single_apply (col : ArcColor) (l : List ℕ+) (q : ArcColor × ℕ+) :
    (l.map fun i ↦ Finsupp.single (col, i) 1).sum q =
      if q.1 = col then l.count q.2 else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih]
    rcases q with ⟨c', j⟩
    by_cases hc : c' = col
    · subst hc
      simp only [↓reduceIte, List.count_cons]
      by_cases hj : j = a
      · subst hj; simp; omega
      · have hne : (c', j) ≠ (c', a) := fun h ↦ hj (Prod.mk.inj h).2
        rw [Finsupp.single_eq_of_ne hne, zero_add]
        simp [Ne.symm hj]
    · have hne : (c', j) ≠ (col, a) := fun h ↦ hc (Prod.mk.inj h).1
      rw [Finsupp.single_eq_of_ne hne, zero_add]
      simp [hc]

private def liftPNatList : (l : List ℕ) → (∀ x ∈ l, 0 < x) → List ℕ+
  | [], _ => []
  | a :: as, h =>
    ⟨a, h a List.mem_cons_self⟩ :: liftPNatList as (fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem map_val_liftPNatList (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    (liftPNatList l h).map PNat.val = l := by
  induction l with
  | nil => rfl
  | cons a as ih => exact congrArg (a :: ·) (ih _)

private theorem pairwise_liftPNatList {l : List ℕ} (h : ∀ x ∈ l, 0 < x)
    (hp : l.Pairwise (· ≤ ·)) : (liftPNatList l h).Pairwise (· ≤ ·) := by
  have heq := map_val_liftPNatList l h
  rw [← heq, List.pairwise_map] at hp
  exact hp

theorem exists_sorted_list_ge_two_iff {n : ℕ} (p : n.Partition) (m : ℕ) :
    (∃ zs : List ℕ+, zs.length = m ∧ zs.Pairwise (· ≤ ·) ∧ (∀ j ∈ zs, 2 ≤ j.1) ∧
      ∀ j : ℕ+, zs.count j ≤ p.parts.count j.1) ↔
      m ≤ p.parts.card - p.parts.count 1 := by
  have hcard_ge2 : (p.parts.filter (2 ≤ ·)).card = p.parts.card - p.parts.count 1 := by
    have hsplit := Multiset.filter_add_not (2 ≤ ·) p.parts
    have hnot : p.parts.filter (fun x ↦ ¬ 2 ≤ x) = p.parts.filter (1 = ·) :=
      Multiset.filter_congr fun x hx ↦ by have := p.parts_pos hx; omega
    have hc1 : (p.parts.filter (1 = ·)).card = p.parts.count 1 := by
      rw [Multiset.count_eq_card_filter_eq]
    have hsum := congrArg Multiset.card hsplit
    rw [Multiset.card_add, hnot, hc1] at hsum
    omega
  constructor
  · rintro ⟨zs, hlen, _, hj2, hcnt⟩
    have hsub : Multiset.ofList (zs.map PNat.val) ≤ p.parts.filter (2 ≤ ·) := by
      rw [Multiset.le_iff_count]
      intro u
      by_cases hu : 2 ≤ u
      · rw [Multiset.count_filter_of_pos hu, Multiset.coe_count]
        let ju : ℕ+ := ⟨u, by omega⟩
        have hm := List.count_map_of_injective zs PNat.val PNat.coe_injective ju
        change (zs.map PNat.val).count u = zs.count ju at hm
        rw [hm]; exact hcnt ju
      · rw [Multiset.coe_count, List.count_eq_zero.mpr fun hmem ↦ by
          obtain ⟨j, hj, eq⟩ := List.mem_map.mp hmem
          exact hu (eq ▸ hj2 j hj)]
        exact Nat.zero_le _
    have hle := Multiset.card_le_card hsub
    rw [Multiset.coe_card, List.length_map, hlen, hcard_ge2] at hle
    exact hle
  · intro hm
    let s := ((p.parts.filter (2 ≤ ·)).sort (· ≤ ·)).take m
    have hs_len : s.length = m := by simp [s, Multiset.length_sort, hcard_ge2, hm]
    have hs_ge2 : ∀ x ∈ s, 2 ≤ x := fun x hx ↦
      (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).2
    have hs_pos : ∀ x ∈ s, 0 < x := fun x hx ↦ by have := hs_ge2 x hx; omega
    let zs := liftPNatList s hs_pos
    have hmap := map_val_liftPNatList s hs_pos
    refine ⟨zs, ?_, pairwise_liftPNatList hs_pos
      ((Multiset.pairwise_sort _ (· ≤ ·)).sublist (List.take_sublist _ _)), ?_, fun j ↦ ?_⟩
    · rw [← List.length_map PNat.val, hmap, hs_len]
    · intro j hj
      exact hs_ge2 j.1 (hmap ▸ List.mem_map_of_mem hj)
    · have hc := List.count_map_of_injective zs PNat.val PNat.coe_injective j
      change (zs.map PNat.val).count j.1 = zs.count j at hc
      rw [← hc, hmap]
      calc s.count j.1
          ≤ ((p.parts.filter (2 ≤ ·)).sort (· ≤ ·)).count j.1 :=
            (List.take_sublist _ _).count_le j.1
        _ = (p.parts.filter (2 ≤ ·)).count j.1 := by rw [← Multiset.coe_count, Multiset.sort_eq]
        _ ≤ p.parts.count j.1 := Multiset.count_le_of_le j.1 (Multiset.filter_le _ _)

private theorem getD_ascParts_le_of_sorted_list {n : ℕ} (p : n.Partition) {k : ℕ} (hk : 1 ≤ k)
    {ys : List ℕ+} (hlen : ys.length = k) (hp : ys.Pairwise (· ≤ ·))
    (hcnt : ∀ j : ℕ+, ys.count j ≤ p.parts.count j.1) :
    k ≤ p.parts.card ∧
      (ascParts p).getD (k - 1) 0 ≤ (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ hk))).1 := by
  have hsub : Multiset.ofList (ys.map PNat.val) ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Multiset.coe_count, List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
        exact j.2.ne' hj]
      exact Nat.zero_le _
    · rw [Multiset.coe_count]
      let jm : ℕ+ := ⟨m, hm⟩
      have hm_eq := List.count_map_of_injective ys PNat.val PNat.coe_injective jm
      change (ys.map PNat.val).count m = ys.count jm at hm_eq
      rw [hm_eq]; exact hcnt jm
  have hcard : k ≤ p.parts.card := by
    have := Multiset.card_le_card hsub
    rwa [Multiset.coe_card, List.length_map, hlen] at this
  refine ⟨hcard, ?_⟩
  have hlt_asc : k - 1 < (ascParts p).length := by rw [length_ascParts]; omega
  rw [List.getD_eq_getElem _ _ hlt_asc]
  let lastY := (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ hk))).1
  have hall_le : ∀ y ∈ ys, y.1 ≤ lastY := fun y hy ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
    have hlast_eq : ys.getLast (List.ne_nil_of_length_pos (hlen ▸ hk)) =
        ys[ys.length - 1]'(by omega) := List.getLast_eq_getElem _
    rw [show lastY = (ys[ys.length - 1]'(by omega)).1 from congrArg PNat.val hlast_eq]
    rcases eq_or_lt_of_le (by omega : idx ≤ ys.length - 1) with heq | hlt'
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hp idx (ys.length - 1) hidx (by omega) hlt'
  by_contra! hgt
  let asc := ascParts p
  have hasc_sort : asc.Pairwise (· ≤ ·) := pairwise_le_ascParts p
  let filt := asc.filter fun x ↦ decide (x ≤ lastY)
  have hsub_filt : Multiset.ofList (ys.map PNat.val) ≤ Multiset.ofList filt := by
    rw [Multiset.le_iff_count]
    intro m
    rw [Multiset.coe_count, Multiset.coe_count]
    by_cases hm : m ≤ lastY
    · have hcf : filt.count m = asc.count m := by simp [filt, List.count_filter, hm]
      rw [hcf, show asc.count m = (ascParts p).count m from rfl, count_ascParts,
        ← Multiset.coe_count]
      exact (Multiset.le_iff_count.mp hsub) m
    · rw [List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
        exact hm (hall_le y hy)]
      exact Nat.zero_le _
  have hfilt_len : filt.length ≤ k - 1 := by
    have hsplit : asc = asc.take (k - 1) ++ asc.drop (k - 1) :=
      (List.take_append_drop (k - 1) asc).symm
    have hdrop_empty : (asc.drop (k - 1)).filter (fun x ↦ decide (x ≤ lastY)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop, decide_eq_true_eq]
      have hlt_drop : k - 1 + idx < asc.length := by rw [List.length_drop] at hidx; omega
      have hle_el : asc[k - 1]'hlt_asc ≤ asc[k - 1 + idx]'hlt_drop := by
        rcases Nat.eq_zero_or_pos idx with rfl | hpos_i
        · simp
        · exact List.pairwise_iff_getElem.mp hasc_sort (k - 1) (k - 1 + idx) hlt_asc hlt_drop
            (by omega)
      change lastY < asc[k - 1]'hlt_asc at hgt
      omega
    dsimp only [filt]
    rw [hsplit, List.filter_append, hdrop_empty, List.append_nil]
    exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have hk_le := (Multiset.card_le_card hsub_filt).trans (by simpa using hfilt_len)
  rw [Multiset.coe_card, List.length_map, hlen] at hk_le
  omega

private theorem exists_sorted_list_red_of_le {n : ℕ} (p : n.Partition) {k : ℕ} (hk : 1 ≤ k)
    (hcard : k ≤ p.parts.card) :
    ∃ (ys : List ℕ+) (hlen : ys.length = k),
      ys.Pairwise (· ≤ ·) ∧ (∀ j : ℕ+, ys.count j ≤ p.parts.count j.1) ∧
      (ys.getLast (List.ne_nil_of_length_pos (hlen ▸ hk))).1 = (ascParts p).getD (k - 1) 0 := by
  let raw := (ascParts p).take k
  have hraw_len : raw.length = k := by simp [raw, length_ascParts, hcard]
  have hraw_pos : ∀ x ∈ raw, 0 < x := fun x hx ↦ pos_of_mem_ascParts (List.mem_of_mem_take hx)
  let ys := liftPNatList raw hraw_pos
  have hmap : ys.map PNat.val = raw := map_val_liftPNatList raw hraw_pos
  have hlen : ys.length = k := by rw [← List.length_map PNat.val, hmap, hraw_len]
  refine ⟨ys, hlen, pairwise_liftPNatList hraw_pos
    ((pairwise_le_ascParts p).sublist (List.take_sublist _ _)), fun j ↦ ?_, ?_⟩
  · have hc := List.count_map_of_injective ys PNat.val PNat.coe_injective j
    change (ys.map PNat.val).count j.1 = ys.count j at hc
    rw [← hc, hmap, ← count_ascParts]
    exact (List.take_sublist k (ascParts p)).count_le j.1
  · have hlt_asc : k - 1 < (ascParts p).length := by rw [length_ascParts]; omega
    rw [List.getD_eq_getElem _ _ hlt_asc, List.getLast_eq_getElem]
    have hget : (ys[ys.length - 1]'(by omega)).1 =
        (ys.map PNat.val)[ys.length - 1]'(by rw [List.length_map]; omega) :=
      (List.getElem_map PNat.val).symm
    rw [hget]
    have hget2 : (ys.map PNat.val)[ys.length - 1]'(by rw [List.length_map]; omega) =
        raw[k - 1]'(by rw [hraw_len]; omega) := by simp [hmap, hlen]
    rw [hget2]
    exact List.getElem_take

private theorem lenBlack_eq {n : ℕ} (p : ThreeColoredPartition n) :
    p.lenBlack = p.black.parts.card := rfl
private theorem lenRed_eq {n : ℕ} (p : ThreeColoredPartition n) :
    p.lenRed = p.red.parts.card := rfl
private theorem lenGreen_eq {n : ℕ} (p : ThreeColoredPartition n) :
    p.lenGreen = p.green.parts.card := rfl
private theorem smallestBlack_eq {n : ℕ} (p : ThreeColoredPartition n) :
    p.smallestBlack = (ascParts p.black).headD 0 := rfl
private theorem kthSmallestRed_eq {n : ℕ} (p : ThreeColoredPartition n) (k : ℕ) :
    p.kthSmallestRed k = (ascParts p.red).getD (k - 1) 0 := rfl
private theorem greenOnes_eq {n : ℕ} (p : ThreeColoredPartition n) :
    p.greenOnes = p.green.parts.count 1 := rfl
private theorem hasBlack_iff {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasBlack ↔ 0 < p.lenBlack := Iff.rfl
private theorem hasRed_iff {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasRed ↔ 0 < p.lenRed := Iff.rfl
private theorem hasGreen_iff {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasGreen ↔ 0 < p.lenGreen := Iff.rfl

private theorem colorCount_eq {n : ℕ} (p : ThreeColoredPartition n) :
    p.colorCount = (if p.hasBlack then 1 else 0) + (if p.hasRed then 1 else 0) +
      (if p.hasGreen then 1 else 0) := rfl

private theorem inF_intro_iff_def (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) :
    inF_intro r p ↔
      isGordonB r r p.green ∧
        (p.colorCount ≤ 1 ∨ (p.colorCount = 2 ∧ p.hasGreen) ∨
         (p.colorCount = 2 ∧ ¬ p.hasGreen ∧
           (p.lenRed ≤ p.smallestBlack - 1 ∨
             (p.smallestBlack ≤ p.lenRed ∧
               r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack))) ∨
         (p.colorCount = 3 ∧
           (p.lenRed ≤ p.smallestBlack - 1 ∨
             (p.smallestBlack ≤ p.lenRed ∧
               r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack ∧
               p.lenGreen - p.greenOnes <
                 p.smallestBlack + p.kthSmallestRed p.smallestBlack - r + 1)))) := Iff.rfl

private theorem inF_iff_minimal_obstruction {r n : ℕ} (hr : 2 ≤ r) (p : ThreeColoredPartition n) :
    inF r p ↔
      isGordonB r r p.green ∧
        (p.hasBlack → p.smallestBlack ≤ p.lenRed →
          r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack ∧
          p.lenGreen - p.greenOnes <
            p.smallestBlack + p.kthSmallestRed p.smallestBlack - r + 1) := by
  rw [← inF_intro_iff_inF hr, inF_intro_iff_def, colorCount_eq]
  refine and_congr_right fun _ ↦ ?_
  by_cases hb : p.hasBlack
  · have hk_pos : 1 ≤ p.smallestBlack := ThreeColoredPartition.smallestBlack_pos_of_hasBlack hb
    by_cases hred : p.hasRed
    · by_cases hg : p.hasGreen
      · simp only [hb, hred, hg, ↓reduceIte, true_imp_iff]
        refine ⟨fun h hle ↦ ?_, fun h ↦ Or.inr (Or.inr (Or.inr ⟨trivial, ?_⟩))⟩
        · rcases h with h1 | h2 | h3 | ⟨_, hlt | ⟨_, hge, hlt'⟩⟩ <;> omega
        · exact if hlt : p.lenRed < p.smallestBlack then Or.inl (by omega)
            else Or.inr ⟨by omega, h (by omega)⟩
      · have hlg0 : p.lenGreen = 0 := by rw [hasGreen_iff] at hg; omega
        simp only [hb, hred, hg, ↓reduceIte, not_false_eq_true, true_imp_iff, hlg0, Nat.zero_sub]
        refine ⟨fun h hle ↦ ?_, fun h ↦ Or.inr (Or.inr (Or.inl ⟨trivial, trivial, ?_⟩))⟩
        · rcases h with h1 | ⟨_, hf⟩ | ⟨_, _, hlt | ⟨_, hge⟩⟩ | h4 <;> try omega
          exact False.elim hf
        · exact if hlt : p.lenRed < p.smallestBlack then Or.inl (by omega)
            else Or.inr ⟨by omega, (h (by omega)).1⟩
    · have hlr0 : p.lenRed = 0 := by rw [hasRed_iff] at hred; omega
      by_cases hg : p.hasGreen <;> simp [hb, hred, hg, hlr0] <;> omega
  · by_cases hred : p.hasRed <;> by_cases hg : p.hasGreen <;> simp [hb, hred, hg]

private theorem smallestBlack_mem_and_le {n : ℕ} (p : ThreeColoredPartition n) :
    (∀ m ∈ p.black.parts, p.hasBlack ∧ p.smallestBlack ≤ m) ∧
      (p.hasBlack → 1 ≤ p.black.parts.count p.smallestBlack) := by
  rw [smallestBlack_eq, hasBlack_iff, lenBlack_eq]
  cases h : ascParts p.black with
  | nil =>
    have hlen : p.black.parts.card = 0 := by simpa [h] using (length_ascParts p.black).symm
    simp [Multiset.card_eq_zero.mp hlen]
  | cons a as =>
    have hcard : 0 < p.black.parts.card := by
      have := (length_ascParts p.black).symm.trans (congrArg List.length h); simp [this]
    have hsort := pairwise_le_ascParts p.black; rw [h, List.pairwise_cons] at hsort
    have ha_mem : a ∈ p.black.parts :=
      (mem_ascParts_iff (p := p.black)).mp (h ▸ List.mem_cons_self)
    refine ⟨fun m hm ↦ ⟨hcard, ?_⟩, fun _ ↦ Multiset.count_pos.mpr ha_mem⟩
    simp only [List.headD_cons]
    rcases List.mem_cons.mp (h ▸ (mem_ascParts_iff (p := p.black)).mpr hm) with rfl | hmas
    · exact le_rfl
    · exact hsort.1 m hmas

private theorem kthSmallestRed_mono {n : ℕ} (p : ThreeColoredPartition n) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ p.lenRed) :
    p.kthSmallestRed a ≤ p.kthSmallestRed b := by
  rw [kthSmallestRed_eq, kthSmallestRed_eq]
  rw [lenRed_eq] at hb
  have hlta : a - 1 < (ascParts p.red).length := by rw [length_ascParts]; omega
  have hltb : b - 1 < (ascParts p.red).length := by rw [length_ascParts]; omega
  rw [List.getD_eq_getElem _ _ hlta, List.getD_eq_getElem _ _ hltb]
  rcases eq_or_lt_of_le (show a - 1 ≤ b - 1 from by omega) with heq | hlt
  · simp [heq]
  · exact List.pairwise_iff_getElem.mp (pairwise_le_ascParts p.red) (a - 1) (b - 1) hlta hltb hlt

/-- **Exact monomial–partition correspondence**: for $r \ge 2$, a monomial in $\mathcal{S}$ of
weight $n$ lies outside $J_r$ if and only if its associated $3$-colored partition belongs to
$\mathcal{F}_r(n)$. -/
theorem monomial_notMem_ideal_J_iff_inF {K : Type*} [CommSemiring K] [Nontrivial K]
    {r n : ℕ} (hr : 2 ≤ r) (c : (ArcColor × ℕ+) →₀ ℕ) (hc : Finsupp.weight arcWeight c = n) :
    monomial c (1 : K) ∉ ideal_J K r ↔
      inF r (monomialEquivThreeColoredPartition n ⟨c, hc⟩) := by
  let p := monomialEquivThreeColoredPartition n ⟨c, hc⟩
  rw [ideal_J_eq_span_monomial, monomial_one_mem_span_monomial_iff,
    inF_iff_minimal_obstruction hr p]
  have hgen1 : (∃ α ∈ exponents_I r, α ≤ c) ↔ ¬ isGordonB r r p.green := by
    rw [← not_iff_not, not_not, ← monomial_notMem_ideal_I_iff_isGordonB (K := K) (by omega) c hc,
      ideal_I_eq_span_monomial, monomial_one_mem_span_monomial_iff]
  obtain ⟨hmin_le, hmin_cnt⟩ := smallestBlack_mem_and_le p
  constructor
  · intro hnotMem
    refine ⟨?_, fun hb hk0_le ↦ ?_⟩
    · by_contra hg
      obtain ⟨α, hα, hle⟩ := hgen1.mpr hg
      exact hnotMem ⟨α, Or.inl (Or.inl hα), hle⟩
    · by_contra! hfail
      let k0 : ℕ+ := ⟨p.smallestBlack, ThreeColoredPartition.smallestBlack_pos_of_hasBlack hb⟩
      have hbk0 : 1 ≤ p.black.parts.count k0.1 := hmin_cnt hb
      have hrb : ∀ j : ℕ+, ((ArcColor.red, j) : ArcColor × ℕ+) ≠ (.black, k0) :=
        fun _ h ↦ by cases h
      have hgb : ∀ j : ℕ+, ((ArcColor.green, j) : ArcColor × ℕ+) ≠ (.black, k0) :=
        fun _ h ↦ by cases h
      obtain ⟨ys, hlen, hp, hcnt_y, hlast⟩ :=
        exists_sorted_list_red_of_le p.red k0.2 (by rw [← lenRed_eq]; exact hk0_le)
      rw [← kthSmallestRed_eq] at hlast
      by_cases hsum : k0.1 + p.kthSmallestRed k0.1 ≤ r - 1
      · refine hnotMem ⟨_, Or.inl (Or.inr ⟨k0, ys, hlen, hp, hlast.symm ▸ hsum, rfl⟩), ?_⟩
        rintro ⟨col, j⟩
        cases col
        · simp only [Finsupp.add_apply, sum_map_single_apply, reduceCtorEq, ↓reduceIte, add_zero]
          by_cases hj : j = k0
          · subst hj; simpa [p, count_black_monomialEquiv] using hbk0
          · rw [Finsupp.single_eq_of_ne (fun h ↦ hj (Prod.mk.inj h).2)]
            exact Nat.zero_le _
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hrb j), zero_add]
          simpa [p, count_red_monomialEquiv, sum_map_single_apply] using hcnt_y j
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hgb j), zero_add,
            sum_map_single_apply]
          simp
      · have hr_le : r ≤ k0.1 + p.kthSmallestRed k0.1 := by omega
        have hgreen_ge : k0.1 + p.kthSmallestRed k0.1 - r + 1 ≤ p.lenGreen - p.greenOnes := by
          have := hfail hr_le; omega
        rw [lenGreen_eq, greenOnes_eq] at hgreen_ge
        obtain ⟨zs, hzl, hzp, hj2, hcnt_z⟩ :=
          (exists_sorted_list_ge_two_iff p.green _).mpr hgreen_ge
        refine hnotMem ⟨_, Or.inr ⟨k0, ys, hlen, zs, hp, hlast.symm ▸ hr_le,
          by rw [hlast]; exact hzl, hzp, hj2, rfl⟩, ?_⟩
        rintro ⟨col, j⟩
        cases col
        · simp only [Finsupp.add_apply, sum_map_single_apply, reduceCtorEq, ↓reduceIte, add_zero]
          by_cases hj : j = k0
          · subst hj; simpa [p, count_black_monomialEquiv] using hbk0
          · rw [Finsupp.single_eq_of_ne (fun h ↦ hj (Prod.mk.inj h).2)]
            exact Nat.zero_le _
        · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (hrb j), zero_add]
          simpa [p, count_red_monomialEquiv, sum_map_single_apply] using hcnt_y j
        · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (hgb j), zero_add]
          simpa [p, count_green_monomialEquiv, sum_map_single_apply] using hcnt_z j
  · rintro ⟨hgB, hmin⟩ ⟨α, (h1 | ⟨k, ys, hlen, hp, hle, rfl⟩) |
        ⟨k, ys, hlen, zs, hp, hge, hzl, hzp, hj2, rfl⟩, hαc⟩
    · exact hgen1.mp ⟨α, h1, hαc⟩ hgB
    · have hbk : k.1 ∈ p.black.parts := Multiset.count_pos.mp <| Nat.lt_of_lt_of_le Nat.one_pos
        (by simpa [p, count_black_monomialEquiv, sum_map_single_apply] using hαc (.black, k))
      obtain ⟨hb, hk0_le_k⟩ := hmin_le k.1 hbk
      obtain ⟨hk_len, hik_le⟩ := getD_ascParts_le_of_sorted_list p.red k.2 hlen hp fun j ↦ by
        simpa [p, count_red_monomialEquiv, sum_map_single_apply] using hαc (.red, j)
      rw [← lenRed_eq] at hk_len; rw [← kthSmallestRed_eq] at hik_le
      have := kthSmallestRed_mono p
        (ThreeColoredPartition.smallestBlack_pos_of_hasBlack hb) hk0_le_k hk_len
      obtain ⟨hmin_r, _⟩ := hmin hb (hk0_le_k.trans hk_len); omega
    · have hbk : k.1 ∈ p.black.parts := Multiset.count_pos.mp <| Nat.lt_of_lt_of_le Nat.one_pos
        (by simpa [p, count_black_monomialEquiv, sum_map_single_apply] using hαc (.black, k))
      obtain ⟨hb, hk0_le_k⟩ := hmin_le k.1 hbk
      obtain ⟨hk_len, hik_le⟩ := getD_ascParts_le_of_sorted_list p.red k.2 hlen hp fun j ↦ by
        simpa [p, count_red_monomialEquiv, sum_map_single_apply] using hαc (.red, j)
      rw [← lenRed_eq] at hk_len; rw [← kthSmallestRed_eq] at hik_le
      have hgreen_m := (exists_sorted_list_ge_two_iff p.green zs.length).mp
        ⟨zs, rfl, hzp, hj2, fun j ↦ by
          simpa [p, count_green_monomialEquiv, sum_map_single_apply] using hαc (.green, j)⟩
      rw [hzl, ← lenGreen_eq, ← greenOnes_eq] at hgreen_m
      have := kthSmallestRed_mono p
        (ThreeColoredPartition.smallestBlack_pos_of_hasBlack hb) hk0_le_k hk_len
      obtain ⟨hmin_r, hmin_g⟩ := hmin hb (hk0_le_k.trans hk_len); omega

end Papers.arxiv_2601_12048
