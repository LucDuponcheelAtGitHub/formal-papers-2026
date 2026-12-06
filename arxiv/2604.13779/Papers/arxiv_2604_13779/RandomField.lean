

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Angelika Silbernagel, Christian H. Weiß (https://arxiv.org/abs/2604.13779);
   copyright (c) 2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2604_13779.BinomialThinning
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
/-!
# Integer-Valued Moving-Average Random Fields: Marginal Laws and Spatial Dependence
This module formalizes unilateral and multilateral integer-valued moving-average
($\mathrm{INMA}(q_1, q_2)$) count random fields on $\mathbb{Z} \times \mathbb{Z}$, their
rectangular-grid $\{0, 1\}$-matrix representation, canonical infinite-product probability-space
realization, strict stationarity, marginal moments and probability-generating functions, and
closed-form spatial bivariate generating functions, autocovariances, and finite-range spatial
independence (`arXiv:2604.13779v3`).
## Main declarations
* `Papers.arxiv_2604_13779.inmaThinVec`, `Papers.arxiv_2604_13779.inmaField`,
  `multilateralInmaField`: per-innovation thinning vector $\mathbf{Y}_{s,t}$,
  unilateral $\mathrm{INMA}(q_1, q_2)$ random field $X_{s,t}$, and multilateral extension.
* `Papers.arxiv_2604_13779.inmaGridObs`, `Papers.arxiv_2604_13779.inmaGridThinVec`,
  `inmaGridMatrix`, `mulVec_inmaGridMatrix`: $\{0, 1\}$-matrix
  representation $\mathbf{X} = \mathbf{B}\mathbf{Y}$ on an $n_1 \times n_2$ grid, with explicit
  verification of the $2 \times 2$ first-order ($4 \times 36$) block pattern.
* `Papers.arxiv_2604_13779.IsINMARandomField`, `Papers.arxiv_2604_13779.inmaSampleMeasure`,
  `isINMARandomField_inmaSampleMeasure`: measure-theoretic specification of a
  stationary $\mathrm{INMA}(q_1, q_2)$ random field with arbitrary cross-thinning law $\zeta$ and
  its canonical infinite-product realization.
* `Papers.arxiv_2604_13779.IsINMARandomField.identDistrib_shift_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.identDistrib_inmaField`,
  `IsINMARandomField.identDistrib_lag_inmaField`: full-field, single-site, and
  lag-pair strict stationarity.
* `inmaBetaSum`, `IsINMARandomField.integral_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.pgf_inmaField`,
  `IsINMARandomField.jointPGF_inmaThinVec`: marginal moments, marginal PGF, and
  joint thinning-vector PGF.
* `Papers.arxiv_2604_13779.inmaBetaAt`, `Papers.arxiv_2604_13779.inmaTrialAt`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField`,
  `IsINMARandomField.indepFun_inmaField_of_lt_natAbs`: five-region bivariate PGF,
  spatial autocovariance, and finite-range spatial independence.
## Source correspondence
* Section 1 (Eqs. (1.1)–(1.2)):
  `Papers.arxiv_2604_13779.inmaThinVec`, `Papers.arxiv_2604_13779.inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField`, `Papers.arxiv_2604_13779.inmaSampleMeasure`,
  `Papers.arxiv_2604_13779.isINMARandomField_inmaSampleMeasure`.
* Section 2 (Proposition 2.1, Remark 2.2, Eqs. (2.1)–(2.2), Appendix A.1):
  `Papers.arxiv_2604_13779.inmaBetaSumNNReal`, `Papers.arxiv_2604_13779.inmaBetaSum`,
  `Papers.arxiv_2604_13779.IsINMARandomField.integral_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_inmaField_eq_mul_add`,
  `Papers.arxiv_2604_13779.IsINMARandomField.pgf_inmaField`,
  `multilateralInmaField`, `multilateralInmaField_zero_zero`.
* Section 3 (Eqs. (3.1)–(3.3), Theorem 3.1, Figure 1, Appendix A.2):
  `Papers.arxiv_2604_13779.inmaGridObs`, `Papers.arxiv_2604_13779.inmaGridThinVec`,
  `Papers.arxiv_2604_13779.inmaGridMatrix`, `Papers.arxiv_2604_13779.mulVec_inmaGridMatrix`,
  `Papers.arxiv_2604_13779.inmaGridMatrix_one_one_two_two_center`,
  `Papers.arxiv_2604_13779.sum_center_inmaGridMatrix_one_one_two_two`,
  `Papers.arxiv_2604_13779.inmaGridMatrix_one_one_two_two_zero_zero_eq_one_iff`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_inmaThinVec`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_inmaTrialAt_coe_eq`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField_zero_zero`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_zero_zero`,
  `Papers.arxiv_2604_13779.IsINMARandomField.indepFun_inmaField_of_lt_natAbs`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField_of_lt_natAbs`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_eq_zero_of_lt_natAbs`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory unitInterval

namespace Papers.arxiv_2604_13779

/-! ### INMA random field carriers and rectangular-grid matrix representation -/

section INMACarriers

variable {Ω : Type*} {q₁ q₂ : ℕ}

/-- Vector $\mathbf{Y}_p(\omega) = \sum_{r=1}^{\varepsilon_p(\omega)} \mathbf{Z}_{p;r}(\omega)$ of
all $(q_1 + 1)(q_2 + 1)$ thinnings applied to $\varepsilon_p$ at site $p \in \mathbb{Z}^2$. -/
@[nolint defsWithUnderscore]
def inmaThinVec (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (p : ℤ × ℤ) (ω : Ω) : Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ :=
  thinSum (ε p) (Z p) ω

/-- Unfolded definition of `inmaThinVec`. -/
theorem inmaThinVec_def (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) :
    inmaThinVec ε Z = fun p ω ↦ thinSum (ε p) (Z p) ω := (rfl)

@[simp, grind =]
theorem inmaThinVec_apply (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    inmaThinVec ε Z p ω = thinSum (ε p) (Z p) ω := (rfl)

/-- Evaluating `inmaThinVec` at lag index `ij` gives the scalar `thinSum` of the `ij`-th trials. -/
theorem inmaThinVec_coord (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) (ω : Ω)
    (ij : Fin (q₁ + 1) × Fin (q₂ + 1)) :
    inmaThinVec ε Z p ω ij = thinSum (ε p) (fun r ω' ↦ Z p r ω' ij) ω := by
  simp only [inmaThinVec_apply, thinSum_apply, Finset.sum_apply]

/-- Unilateral $\mathrm{INMA}(q_1, q_2)$ count random field
$X_{s,t}(\omega) = \sum_{i=0}^{q_1} \sum_{j=0}^{q_2} Y_{s-i, t-j}^{(i,j)}(\omega)$. -/
@[nolint defsWithUnderscore]
def inmaField (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (p : ℤ × ℤ) (ω : Ω) : ℕ :=
  ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1),
    inmaThinVec ε Z (p.1 - (i : ℤ), p.2 - (j : ℤ)) ω (i, j)

/-- Unfolded definition of `inmaField`. -/
theorem inmaField_def (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) :
    inmaField ε Z = fun p ω ↦ ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1),
      inmaThinVec ε Z (p.1 - (i : ℤ), p.2 - (j : ℤ)) ω (i, j) := (rfl)

@[simp, grind =]
theorem inmaField_apply (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    inmaField ε Z p ω = ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1),
      inmaThinVec ε Z (p.1 - (i : ℤ), p.2 - (j : ℤ)) ω (i, j) := (rfl)

/-- Double-sum scalar `thinSum` representation of `inmaField`. -/
theorem inmaField_eq_sum_thinSum (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    inmaField ε Z p ω = ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1),
      thinSum (ε (p.1 - (i : ℤ), p.2 - (j : ℤ)))
        (fun r ω' ↦ Z (p.1 - (i : ℤ), p.2 - (j : ℤ)) r ω' (i, j)) ω := by
  simp_rw [inmaField_apply, inmaThinVec_coord]

/-- Single-sum representation of `inmaField` over `Fin (q₁ + 1) × Fin (q₂ + 1)`. -/
theorem inmaField_eq_sum_prod (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    inmaField ε Z p ω = ∑ ij : Fin (q₁ + 1) × Fin (q₂ + 1),
      thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
        (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω := by
  rw [inmaField_eq_sum_thinSum, ← Fintype.sum_prod_type']

/-- Zero-extended thinning parameter at integer lag `(i, j) ∈ ℤ × ℤ`. -/
@[nolint defsWithUnderscore]
def inmaBetaAt (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) (i j : ℤ) : unitInterval :=
  if h : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ) then
    β (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) else 0

/-- Unfolded definition of `inmaBetaAt`. -/
theorem inmaBetaAt_def (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) (i j : ℤ) :
    inmaBetaAt β i j = if h : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ) then
      β (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) else 0 := (rfl)

@[simp, grind =]
theorem inmaBetaAt_coe (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (i : Fin (q₁ + 1)) (j : Fin (q₂ + 1)) : inmaBetaAt β (i : ℤ) (j : ℤ) = β (i, j) := by
  have hc : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (q₁ : ℤ) ∧ 0 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (q₂ : ℤ) := by omega
  rw [inmaBetaAt_def, dite_eq_left_of_eq_true (eq_true hc)]; rfl

/-- Outside `[0, q₁] × [0, q₂]`, `inmaBetaAt` vanishes. -/
theorem inmaBetaAt_of_not_mem (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) {i j : ℤ}
    (h : ¬ (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ))) : inmaBetaAt β i j = 0 := by
  rw [inmaBetaAt_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Zero-extended trial indicator `Z_{p; r}^{(i, j)}(\omega)` at integer lag `(i, j) ∈ ℤ × ℤ`. -/
@[nolint defsWithUnderscore]
def inmaTrialAt (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (p : ℤ × ℤ) (r : ℕ) (i j : ℤ) (ω : Ω) : ℕ :=
  if h : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ) then
    Z p r ω (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) else 0

/-- Unfolded definition of `inmaTrialAt`. -/
theorem inmaTrialAt_def (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (p : ℤ × ℤ) (r : ℕ) (i j : ℤ) (ω : Ω) :
    inmaTrialAt Z p r i j ω = if h : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ) then
      Z p r ω (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) else 0 := (rfl)

@[simp, grind =]
theorem inmaTrialAt_coe (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (p : ℤ × ℤ) (r : ℕ) (i : Fin (q₁ + 1)) (j : Fin (q₂ + 1)) (ω : Ω) :
    inmaTrialAt Z p r (i : ℤ) (j : ℤ) ω = Z p r ω (i, j) := by
  have hc : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (q₁ : ℤ) ∧ 0 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (q₂ : ℤ) := by omega
  rw [inmaTrialAt_def, dite_eq_left_of_eq_true (eq_true hc)]; rfl

/-- Outside `[0, q₁] × [0, q₂]`, `inmaTrialAt` vanishes identically. -/
theorem inmaTrialAt_of_not_mem (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (p : ℤ × ℤ) (r : ℕ) {i j : ℤ} (h : ¬ (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)))
    (ω : Ω) : inmaTrialAt Z p r i j ω = 0 := by
  rw [inmaTrialAt_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Multilateral integer-valued moving-average random field over `[-p₁, q₁] × [-p₂, q₂]`. -/
@[nolint defsWithUnderscore]
def multilateralInmaField (p₁ q₁ p₂ q₂ : ℕ) (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) (p : ℤ × ℤ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
    thinSum (ε (p.1 - i, p.2 - j)) (fun r ω' ↦ Z (p.1 - i, p.2 - j) r ω' (i, j)) ω

/-- Unfolded definition of `multilateralInmaField`. -/
theorem multilateralInmaField_def (p₁ q₁ p₂ q₂ : ℕ) (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) :
    multilateralInmaField p₁ q₁ p₂ q₂ ε Z = fun p ω ↦
      ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        thinSum (ε (p.1 - i, p.2 - j)) (fun r ω' ↦ Z (p.1 - i, p.2 - j) r ω' (i, j)) ω := (rfl)

@[simp, grind =]
theorem multilateralInmaField_apply (p₁ q₁ p₂ q₂ : ℕ) (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω =
      ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        thinSum (ε (p.1 - i, p.2 - j)) (fun r ω' ↦ Z (p.1 - i, p.2 - j) r ω' (i, j)) ω := (rfl)

private lemma sum_Icc_zero_natCast {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℤ → M) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (q : ℤ), f i = ∑ i : Fin (q + 1), f (i : ℤ) :=
  (Finset.sum_bij (fun (i : Fin (q + 1)) _ ↦ (i : ℤ))
    (fun _ _ ↦ by simp only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact ⟨⟨i.toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩)
    fun _ _ ↦ rfl).symm

/-- When `p₁ = 0` and `p₂ = 0`, `multilateralInmaField` reduces to `inmaField`. -/
theorem multilateralInmaField_zero_zero (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    multilateralInmaField 0 q₁ 0 q₂ ε Z p ω =
      inmaField ε (fun p' r ω' (ij : Fin (q₁ + 1) × Fin (q₂ + 1)) ↦
        Z p' r ω' (ij.1, ij.2)) p ω := by
  rw [multilateralInmaField_apply, inmaField_eq_sum_thinSum, Nat.cast_zero, neg_zero,
    sum_Icc_zero_natCast]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_Icc_zero_natCast q₂ _

/-- Evaluating `multilateralInmaField` on `inmaTrialAt Z` at `p₁ = p₂ = 0` recovers `inmaField`. -/
theorem multilateralInmaField_zero_zero_inmaTrialAt (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) (ω : Ω) :
    multilateralInmaField 0 q₁ 0 q₂ ε (fun p' r ω' ij ↦ inmaTrialAt Z p' r ij.1 ij.2 ω') p ω =
      inmaField ε Z p ω := by
  rw [multilateralInmaField_zero_zero, inmaField_eq_sum_thinSum, inmaField_eq_sum_thinSum]
  simp_rw [inmaTrialAt_coe]

/-- Observation vector $\mathbf{X} = (X_{1,1}, \dots, X_{n_1, n_2})$ on a 1-based $n_1 \times n_2$
rectangular lattice grid. -/
@[nolint defsWithUnderscore]
def inmaGridObs (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (n₁ n₂ : ℕ) (ω : Ω) : Fin n₁ × Fin n₂ → ℕ :=
  fun ab ↦ inmaField ε Z ((ab.1 : ℤ) + 1, (ab.2 : ℤ) + 1) ω

/-- Unfolded definition of `inmaGridObs`. -/
theorem inmaGridObs_def (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (n₁ n₂ : ℕ) (ω : Ω) :
    inmaGridObs ε Z n₁ n₂ ω = fun ab ↦ inmaField ε Z ((ab.1 : ℤ) + 1, (ab.2 : ℤ) + 1) ω := (rfl)

@[simp, grind =]
theorem inmaGridObs_apply (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (n₁ n₂ : ℕ) (ω : Ω) (ab : Fin n₁ × Fin n₂) :
    inmaGridObs ε Z n₁ n₂ ω ab = inmaField ε Z ((ab.1 : ℤ) + 1, (ab.2 : ℤ) + 1) ω := (rfl)

/-- Merged thinning vector $\mathbf{Y} = (\mathbf{Y}_{1-q_1, 1-q_2}, \dots, \mathbf{Y}_{n_1, n_2})$
needed to generate an $n_1 \times n_2$ observation grid. -/
@[nolint defsWithUnderscore] def inmaGridThinVec (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (n₁ n₂ : ℕ) (ω : Ω) :
    (Fin (n₁ + q₁) × Fin (n₂ + q₂)) × (Fin (q₁ + 1) × Fin (q₂ + 1)) → ℕ :=
  fun idx ↦ inmaThinVec ε Z
    ((idx.1.1 : ℤ) + 1 - (q₁ : ℤ), (idx.1.2 : ℤ) + 1 - (q₂ : ℤ)) ω idx.2

/-- Unfolded definition of `inmaGridThinVec`. -/
theorem inmaGridThinVec_def (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (n₁ n₂ : ℕ) (ω : Ω) :
    inmaGridThinVec ε Z n₁ n₂ ω = fun idx ↦ inmaThinVec ε Z
      ((idx.1.1 : ℤ) + 1 - (q₁ : ℤ), (idx.1.2 : ℤ) + 1 - (q₂ : ℤ)) ω idx.2 := (rfl)

@[simp, grind =]
theorem inmaGridThinVec_apply (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (n₁ n₂ : ℕ) (ω : Ω)
    (idx : (Fin (n₁ + q₁) × Fin (n₂ + q₂)) × (Fin (q₁ + 1) × Fin (q₂ + 1))) :
    inmaGridThinVec ε Z n₁ n₂ ω idx = inmaThinVec ε Z
      ((idx.1.1 : ℤ) + 1 - (q₁ : ℤ), (idx.1.2 : ℤ) + 1 - (q₂ : ℤ)) ω idx.2 := (rfl)

/-- The $\{0, 1\}$-valued incidence matrix $\mathbf{B}$ selecting the thinnings that sum to each
observation on an $n_1 \times n_2$ grid. -/
@[nolint defsWithUnderscore] def inmaGridMatrix (q₁ q₂ n₁ n₂ : ℕ) :
    Matrix (Fin n₁ × Fin n₂)
      ((Fin (n₁ + q₁) × Fin (n₂ + q₂)) × (Fin (q₁ + 1) × Fin (q₂ + 1))) ℕ :=
  Matrix.of fun ab idx ↦
    if (idx.1.1 : ℕ) + (idx.2.1 : ℕ) = (ab.1 : ℕ) + q₁ ∧
        (idx.1.2 : ℕ) + (idx.2.2 : ℕ) = (ab.2 : ℕ) + q₂ then 1 else 0

/-- Unfolded definition of `inmaGridMatrix`. -/
theorem inmaGridMatrix_def (q₁ q₂ n₁ n₂ : ℕ) :
    inmaGridMatrix q₁ q₂ n₁ n₂ = Matrix.of fun ab idx ↦
      if (idx.1.1 : ℕ) + (idx.2.1 : ℕ) = (ab.1 : ℕ) + q₁ ∧
          (idx.1.2 : ℕ) + (idx.2.2 : ℕ) = (ab.2 : ℕ) + q₂ then 1 else 0 := (rfl)

@[simp, grind =]
theorem inmaGridMatrix_apply (q₁ q₂ n₁ n₂ : ℕ) (ab : Fin n₁ × Fin n₂)
    (idx : (Fin (n₁ + q₁) × Fin (n₂ + q₂)) × (Fin (q₁ + 1) × Fin (q₂ + 1))) :
    inmaGridMatrix q₁ q₂ n₁ n₂ ab idx =
      if (idx.1.1 : ℕ) + (idx.2.1 : ℕ) = (ab.1 : ℕ) + q₁ ∧
          (idx.1.2 : ℕ) + (idx.2.2 : ℕ) = (ab.2 : ℕ) + q₂ then 1 else 0 := (rfl)

/-- Every entry of `inmaGridMatrix` is `0` or `1`. -/
theorem inmaGridMatrix_eq_zero_or_one (q₁ q₂ n₁ n₂ : ℕ) (ab : Fin n₁ × Fin n₂)
    (idx : (Fin (n₁ + q₁) × Fin (n₂ + q₂)) × (Fin (q₁ + 1) × Fin (q₂ + 1))) :
    inmaGridMatrix q₁ q₂ n₁ n₂ ab idx = 0 ∨ inmaGridMatrix q₁ q₂ n₁ n₂ ab idx = 1 := by
  rw [inmaGridMatrix_apply]; split_ifs <;> simp

/-- Rectangular-grid linear representation $\mathbf{X} = \mathbf{B} \cdot \mathbf{Y}$. -/
theorem mulVec_inmaGridMatrix (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (n₁ n₂ : ℕ) (ω : Ω) :
    Matrix.mulVec (inmaGridMatrix q₁ q₂ n₁ n₂) (inmaGridThinVec ε Z n₁ n₂ ω) =
      inmaGridObs ε Z n₁ n₂ ω := by
  ext ⟨a, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm, inmaGridObs_apply,
    inmaField_eq_sum_prod]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  let u₀ : Fin (n₁ + q₁) := ⟨(a : ℕ) + q₁ - (i : ℕ), by omega⟩
  let v₀ : Fin (n₂ + q₂) := ⟨(b : ℕ) + q₂ - (j : ℕ), by omega⟩
  rw [Finset.sum_eq_single (u₀, v₀)]
  · have hc : (u₀ : ℕ) + (i : ℕ) = (a : ℕ) + q₁ ∧ (v₀ : ℕ) + (j : ℕ) = (b : ℕ) + q₂ := by
      dsimp [u₀, v₀]; omega
    rw [inmaGridMatrix_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot hc).elim,
      one_mul, inmaGridThinVec_apply, inmaThinVec_coord]
    have hs : ((u₀ : ℤ) + 1 - (q₁ : ℤ), (v₀ : ℤ) + 1 - (q₂ : ℤ)) =
        ((a : ℤ) + 1 - (i : ℤ), (b : ℤ) + 1 - (j : ℤ)) := by ext <;> dsimp [u₀, v₀] <;> omega
    rw [hs]
  · intro ⟨u, v⟩ _ huv
    have hnot : ¬ ((u : ℕ) + (i : ℕ) = (a : ℕ) + q₁ ∧ (v : ℕ) + (j : ℕ) = (b : ℕ) + q₂) := by
      rintro ⟨hu, hv⟩; apply huv; ext <;> dsimp [u₀, v₀] <;> omega
    rw [inmaGridMatrix_apply, ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim, zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- In the $2 \times 2$ first-order grid ($n_1 = n_2 = 2$, $q_1 = q_2 = 1$, size $4 \times 36$),
the central block `uv = (1, 1)` corresponding to $\mathbf{Y}_{1,1}$ is the $4 \times 4$ identity. -/
theorem inmaGridMatrix_one_one_two_two_center (ab ij : Fin 2 × Fin 2) :
    inmaGridMatrix 1 1 2 2 ab (((1 : Fin 3), (1 : Fin 3)), ij) = if ij = ab then 1 else 0 := by
  rcases ab with ⟨a, b⟩; rcases ij with ⟨i, j⟩
  rw [inmaGridMatrix_apply]; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp

/-- In the $2 \times 2$ first-order grid, $\mathbf{Y}_{1,1}$ contributes weight `1` to each of the
four observations $(X_{1,1}, X_{1,2}, X_{2,1}, X_{2,2})$. -/
theorem sum_center_inmaGridMatrix_one_one_two_two (ab : Fin 2 × Fin 2) :
    ∑ ij : Fin 2 × Fin 2, inmaGridMatrix 1 1 2 2 ab (((1 : Fin 3), (1 : Fin 3)), ij) = 1 := by
  simp_rw [inmaGridMatrix_one_one_two_two_center]; simp

/-- Active columns of the $X_{1,1}$ row (`ab = (0, 0)`) in the $4 \times 36$ matrix
`inmaGridMatrix 1 1 2 2`. -/
theorem inmaGridMatrix_one_one_two_two_zero_zero_eq_one_iff
    (idx : (Fin 3 × Fin 3) × (Fin 2 × Fin 2)) :
    inmaGridMatrix 1 1 2 2 ((0 : Fin 2), (0 : Fin 2)) idx = 1 ↔
      idx = (((0 : Fin 3), (0 : Fin 3)), ((1 : Fin 2), (1 : Fin 2))) ∨
      idx = (((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 2), (0 : Fin 2))) ∨
      idx = (((1 : Fin 3), (0 : Fin 3)), ((0 : Fin 2), (1 : Fin 2))) ∨
      idx = (((1 : Fin 3), (1 : Fin 3)), ((0 : Fin 2), (0 : Fin 2))) := by
  rcases idx with ⟨⟨u, v⟩, ⟨i, j⟩⟩
  rw [inmaGridMatrix_apply]; fin_cases u <;> fin_cases v <;> fin_cases i <;> fin_cases j <;> simp

end INMACarriers

/-! ### Measure-theoretic INMA specification, canonical realization, and strict stationarity -/

section MeasureSpecification

/-- Measure-theoretic specification of a stationary $\mathrm{INMA}(q_1, q_2)$ count random field
with innovation law `ρ` and single-trial cross-thinning law `ζ` having `Ber(β ij)` marginals. -/
structure IsINMARandomField {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ}
    (P : Measure Ω) (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (ρ : Measure ℕ) (ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ))
    (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) : Prop where
  /-- Mutual independence of the joint innovation-and-trials packages across lattice sites. -/
  indep_sites : iIndepFun (fun p : ℤ × ℤ ↦ fun ω ↦ (ε p ω, fun r : ℕ ↦ Z p (r + 1) ω)) P
  /-- Common marginal law `ρ` of the count innovation `ε p` at every site `p`. -/
  hasLaw_innov : ∀ p : ℤ × ℤ, HasLaw (ε p) ρ P
  /-- Mutual independence of the positive-index trial vectors `r ↦ Z p (r + 1)` at each site `p`. -/
  indep_trials : ∀ p : ℤ × ℤ, iIndepFun (fun r : ℕ ↦ Z p (r + 1)) P
  /-- Common joint law `ζ` of each positive-index trial vector `Z p r` (`1 ≤ r`). -/
  hasLaw_trials : ∀ (p : ℤ × ℤ) (r : ℕ), 1 ≤ r → HasLaw (Z p r) ζ P
  /-- Independence between the innovation `ε p` and its trial sequence at each site `p`. -/
  indep_innov_trials : ∀ p : ℤ × ℤ, IndepFun (ε p) (fun ω (r : ℕ) ↦ Z p (r + 1) ω) P
  /-- Each coordinate `(i, j)` of the trial law `ζ` has Bernoulli law `Ber(β (i, j))`. -/
  map_eval_trials :
    ∀ ij : Fin (q₁ + 1) × Fin (q₂ + 1), ζ.map (fun z ↦ z ij) = Ber((1 : ℕ), 0, β ij)

@[simp, grind =]
theorem isINMARandomField_iff {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ}
    (P : Measure Ω) (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (ρ : Measure ℕ) (ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ))
    (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) :
    IsINMARandomField P β ρ ζ ε Z ↔
      iIndepFun (fun p : ℤ × ℤ ↦ fun ω ↦ (ε p ω, fun r : ℕ ↦ Z p (r + 1) ω)) P ∧
      (∀ p : ℤ × ℤ, HasLaw (ε p) ρ P) ∧
      (∀ p : ℤ × ℤ, iIndepFun (fun r : ℕ ↦ Z p (r + 1)) P) ∧
      (∀ (p : ℤ × ℤ) (r : ℕ), 1 ≤ r → HasLaw (Z p r) ζ P) ∧
      (∀ p : ℤ × ℤ, IndepFun (ε p) (fun ω (r : ℕ) ↦ Z p (r + 1) ω) P) ∧
      (∀ ij : Fin (q₁ + 1) × Fin (q₂ + 1), ζ.map (fun z ↦ z ij) = Ber((1 : ℕ), 0, β ij)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- Canonical infinite-product probability measure realizing an $\mathrm{INMA}(q_1, q_2)$ random
field with innovation law `ρ` and single-trial cross-thinning law `ζ`. -/
@[nolint defsWithUnderscore] def inmaSampleMeasure {q₁ q₂ : ℕ} (ρ : Measure ℕ)
    (ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) :
    Measure ((ℤ × ℤ) → ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) :=
  Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ζ)

/-- Unfolded definition of `inmaSampleMeasure`. -/
theorem inmaSampleMeasure_def {q₁ q₂ : ℕ} (ρ : Measure ℕ)
    (ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) :
    inmaSampleMeasure ρ ζ =
      Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ζ) := (rfl)

/-- For probability measures `ρ` and `ζ`, `inmaSampleMeasure ρ ζ` is a probability measure. -/
instance instIsProbabilityMeasureInmaSampleMeasure {q₁ q₂ : ℕ} (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ))
    [IsProbabilityMeasure ζ] : IsProbabilityMeasure (inmaSampleMeasure ρ ζ) := by
  rw [inmaSampleMeasure_def]; infer_instance

/-- Innovation coordinate extractor `ω ↦ (ω p).1` on the canonical INMA sample space. -/
@[nolint defsWithUnderscore] def inmaSampleInnov {q₁ q₂ : ℕ} (p : ℤ × ℤ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) : ℕ := (ω p).1

/-- Unfolded definition of `inmaSampleInnov`. -/
theorem inmaSampleInnov_def {q₁ q₂ : ℕ} (p : ℤ × ℤ) :
    inmaSampleInnov (q₁ := q₁) (q₂ := q₂) p = fun ω ↦ (ω p).1 := (rfl)

@[simp, grind =]
theorem inmaSampleInnov_apply {q₁ q₂ : ℕ} (p : ℤ × ℤ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) :
    inmaSampleInnov p ω = (ω p).1 := (rfl)

/-- 1-based trial vector extractor `ω ↦ (ω p).2 (r - 1)` on the canonical INMA sample space. -/
@[nolint defsWithUnderscore] def inmaSampleTrials {q₁ q₂ : ℕ} (p : ℤ × ℤ) (r : ℕ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) :
    Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ := (ω p).2 (r - 1)

/-- Unfolded definition of `inmaSampleTrials`. -/
theorem inmaSampleTrials_def {q₁ q₂ : ℕ} (p : ℤ × ℤ) (r : ℕ) :
    inmaSampleTrials (q₁ := q₁) (q₂ := q₂) p r = fun ω ↦ (ω p).2 (r - 1) := (rfl)

@[simp, grind =]
theorem inmaSampleTrials_apply {q₁ q₂ : ℕ} (p : ℤ × ℤ) (r : ℕ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) :
    inmaSampleTrials p r ω = (ω p).2 (r - 1) := (rfl)

/-- Canonical realization theorem: `inmaSampleMeasure ρ ζ` satisfies `IsINMARandomField` for every
count probability measure `ρ` and every trial law `ζ` with `Ber(β ij)` marginals. -/
theorem isINMARandomField_inmaSampleMeasure {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ))
    (hζ : ∀ ij : Fin (q₁ + 1) × Fin (q₂ + 1), ζ.map (fun z ↦ z ij) = Ber((1 : ℕ), 0, β ij)) :
    IsINMARandomField (inmaSampleMeasure ρ ζ) β ρ ζ inmaSampleInnov inmaSampleTrials := by
  have : IsProbabilityMeasure ζ := by
    constructor
    have hmap := congrArg (fun μ : Measure ℕ ↦ μ Set.univ) (hζ (0, 0))
    simpa [Measure.map_apply (measurable_pi_apply ((0 : Fin (q₁ + 1)), (0 : Fin (q₂ + 1))))
      MeasurableSet.univ] using hmap
  set π : Measure (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ζ
  set ν : Measure (ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)) := ρ.prod π
  have hmp_site (p : ℤ × ℤ) :
      MeasurePreserving (Function.eval p) (inmaSampleMeasure ρ ζ) ν := by
    rw [inmaSampleMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ ↦ ν) p
  have hlaw_innov (p : ℤ × ℤ) :
      HasLaw (inmaSampleInnov p) ρ (inmaSampleMeasure ρ ζ) :=
    ((measurePreserving_fst (μ := ρ) (ν := π)).comp (hmp_site p)).hasLaw
  have hmp_snd (p : ℤ × ℤ) :
      MeasurePreserving (fun ω ↦ (ω p).2) (inmaSampleMeasure ρ ζ) π :=
    (measurePreserving_snd (μ := ρ) (ν := π)).comp (hmp_site p)
  have hlaw_trial (p : ℤ × ℤ) (r : ℕ) :
      HasLaw (inmaSampleTrials p r) ζ (inmaSampleMeasure ρ ζ) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ζ) (r - 1)).comp (hmp_snd p)).hasLaw
  refine ⟨?_, hlaw_innov, fun p ↦ ?_, fun p r _ ↦ hlaw_trial p r, fun p ↦ ?_, hζ⟩
  · rw [inmaSampleMeasure_def]
    simpa only [inmaSampleInnov_apply, inmaSampleTrials_apply, Nat.add_sub_cancel, Prod.mk.eta,
      id_eq] using iIndepFun_infinitePi (P := fun _ : ℤ × ℤ ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi (fun r ↦ hlaw_trial p (r + 1))
      (hmp_snd p).measurable.aemeasurable).mpr (hmp_snd p).hasLaw
  · exact (indepFun_iff_hasLaw_prodMk_prod (hlaw_innov p) (hmp_snd p).hasLaw).mpr
      (hmp_site p).hasLaw

/-- Unconditional realization of `IsINMARandomField` via independent Bernoulli trial coordinates. -/
theorem isINMARandomField_inmaSampleMeasure_pi {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsINMARandomField (inmaSampleMeasure ρ (Measure.pi fun ij ↦ Ber((1 : ℕ), 0, β ij)))
      β ρ (Measure.pi fun ij ↦ Ber((1 : ℕ), 0, β ij)) inmaSampleInnov inmaSampleTrials :=
  isINMARandomField_inmaSampleMeasure β ρ _ fun ij ↦
    (MeasureTheory.measurePreserving_eval (fun k ↦ Ber((1 : ℕ), 0, β k)) ij).map_eq

section StructuralLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ}
  {P : Measure Ω} {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval}
  {ρ : Measure ℕ} {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

/-- The underlying measure `P` of an INMA random field is a probability measure. -/
theorem IsINMARandomField.isProbabilityMeasure (h : IsINMARandomField P β ρ ζ ε Z) :
    IsProbabilityMeasure P := h.indep_sites.isProbabilityMeasure

/-- The innovation distribution `ρ` of an INMA random field is a probability measure. -/
theorem IsINMARandomField.isProbabilityMeasure_innov (h : IsINMARandomField P β ρ ζ ε Z) :
    IsProbabilityMeasure ρ := by
  have := h.isProbabilityMeasure
  exact (h.hasLaw_innov (0, 0)).isProbabilityMeasure_iff.mp inferInstance

/-- The single-trial cross-thinning law `ζ` of an INMA random field is a probability measure. -/
theorem IsINMARandomField.isProbabilityMeasure_trials (h : IsINMARandomField P β ρ ζ ε Z) :
    IsProbabilityMeasure ζ := by
  have := h.isProbabilityMeasure
  exact (h.hasLaw_trials (0, 0) 1 le_rfl).isProbabilityMeasure_iff.mp inferInstance

/-- The innovations `ε` of an INMA random field are mutually independent across lattice sites. -/
theorem IsINMARandomField.iIndepFun_innov (h : IsINMARandomField P β ρ ζ ε Z) :
    iIndepFun ε P := by
  simpa only [Function.comp_def] using
    h.indep_sites.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

/-- Each positive-index trial coordinate `ω ↦ Z p r ω ij` has law `Ber(β ij)`. -/
theorem IsINMARandomField.hasLaw_trial_coord (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) (ij : Fin (q₁ + 1) × Fin (q₂ + 1)) :
    HasLaw (fun ω ↦ Z p r ω ij) Ber((1 : ℕ), 0, β ij) P :=
  HasLaw.comp ⟨(measurable_pi_apply ij).aemeasurable, h.map_eval_trials ij⟩
    (h.hasLaw_trials p r hr)

/-- Under `ζ`, almost every vector has `{0, 1}`-valued coordinates. -/
theorem IsINMARandomField.ae_le_one_trials (h : IsINMARandomField P β ρ ζ ε Z) :
    ∀ᵐ z ∂ζ, ∀ ij : Fin (q₁ + 1) × Fin (q₂ + 1), z ij ≤ 1 := by
  rw [ae_all_iff]; intro ij; rw [ae_iff]
  have hcompl : Ber((1 : ℕ), 0, β ij) {k : ℕ | k ≤ 1}ᶜ = 0 := by
    rw [bernoulliMeasure_apply_of_notMem_of_notMem (β ij) MeasurableSet.of_discrete] <;> simp
  change ζ ((fun z : Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ ↦ z ij) ⁻¹' {k : ℕ | k ≤ 1}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply ij) MeasurableSet.of_discrete,
    h.map_eval_trials ij, hcompl]

/-- At every site `p` and lag index `ij`, `ε p` and `fun r ω ↦ Z p r ω ij` form a binomial thinning
with parameter `β ij`. -/
theorem IsINMARandomField.isBinomialThinning_coord (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (ij : Fin (q₁ + 1) × Fin (q₂ + 1)) :
    IsBinomialThinning P (β ij) (ε p) (fun r ω ↦ Z p r ω ij) := by
  rw [isBinomialThinning_iff]
  refine ⟨(h.hasLaw_innov p).aemeasurable, ?_, fun r hr ↦ h.hasLaw_trial_coord p hr ij, ?_⟩
  · simpa only [Function.comp_def] using
      (h.indep_trials p).comp (fun _ z ↦ z ij) (fun _ ↦ measurable_pi_apply ij)
  · have hm : Measurable fun (f : ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (r : ℕ) ↦ f r ij :=
      measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply ij).comp (measurable_pi_apply r)
    simpa only [Function.comp_def, id_eq] using (h.indep_innov_trials p).comp measurable_id hm

/-- The thinning vectors `inmaThinVec ε Z p` are mutually independent across `p : ℤ × ℤ`. -/
theorem IsINMARandomField.iIndepFun_inmaThinVec (h : IsINMARandomField P β ρ ζ ε Z) :
    iIndepFun (inmaThinVec ε Z) P := by
  let g : ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ :=
    fun x ↦ ∑ r ∈ Finset.range x.1, x.2 r
  have hm : Measurable g := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun r _ ↦ measurable_pi_apply r
  have hfun : inmaThinVec ε Z = fun p ω ↦ g (ε p ω, fun r : ℕ ↦ Z p (r + 1) ω) := by
    ext p ω ij; simp only [g, inmaThinVec_apply, thinSum_eq_sum_range]
  rw [hfun]; exact h.indep_sites.comp _ fun _ ↦ hm

/-- At every site `p`, `inmaThinVec ε Z p` has mixture law `ρ.bind ζ.convolutionPower`. -/
theorem IsINMARandomField.hasLaw_inmaThinVec (h : IsINMARandomField P β ρ ζ ε Z) (p : ℤ × ℤ) :
    HasLaw (inmaThinVec ε Z p) (ρ.bind ζ.convolutionPower) P := by
  rw [inmaThinVec_def]
  exact iIndepFun.hasLaw_thinSum (h.indep_trials p) (h.hasLaw_trials p) (h.hasLaw_innov p)
    (h.indep_innov_trials p)

/-- At a fixed site `p`, the $(q_1 + 1)(q_2 + 1)$ thinned summands of `inmaField ε Z p` are
mutually independent. -/
theorem IsINMARandomField.iIndepFun_thinCoord (h : IsINMARandomField P β ρ ζ ε Z) (p : ℤ × ℤ) :
    iIndepFun (fun ij : Fin (q₁ + 1) × Fin (q₂ + 1) ↦ fun ω ↦
      thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
        (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω) P := by
  have hinj : Function.Injective
      (fun ij : Fin (q₁ + 1) × Fin (q₂ + 1) ↦ (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ))) := by
    intro ij₁ ij₂ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
  simpa only [Function.comp_def, inmaThinVec_coord] using
    (h.iIndepFun_inmaThinVec.precomp hinj).comp
      (fun ij (y : Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) ↦ y ij) (fun ij ↦ measurable_pi_apply ij)

/-- At every site `p`, `inmaField ε Z p` is almost-everywhere measurable under `P`. -/
theorem IsINMARandomField.aemeasurable_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) : AEMeasurable (inmaField ε Z p) P := by
  have hfun : inmaField ε Z p = ∑ ij : Fin (q₁ + 1) × Fin (q₂ + 1),
      thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
        (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) := by
    ext ω; rw [Finset.sum_apply, inmaField_eq_sum_prod]
  rw [hfun]
  exact Finset.aemeasurable_sum Finset.univ fun ij _ ↦
    (h.isBinomialThinning_coord _ ij).aemeasurable_thinSum

private def fieldFromThinVec (q₁ q₂ : ℕ)
    (Y : (ℤ × ℤ) → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (p : ℤ × ℤ) : ℕ :=
  ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), Y (p.1 - (i : ℤ), p.2 - (j : ℤ)) (i, j)

private lemma hasLaw_shift_inmaField (h : IsINMARandomField P β ρ ζ ε Z) (d : ℤ × ℤ) :
    HasLaw (fun ω (p : ℤ × ℤ) ↦ inmaField ε Z (p + d) ω)
      ((Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ.bind ζ.convolutionPower).map
        (fieldFromThinVec q₁ q₂)) P := by
  have hmF : Measurable (fieldFromThinVec q₁ q₂) := measurable_pi_iff.mpr fun p ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply (i, j)).comp (measurable_pi_apply (p.1 - (i : ℤ), p.2 - (j : ℤ)))
  have hY : HasLaw (fun ω (p : ℤ × ℤ) ↦ inmaThinVec ε Z (p + d) ω)
      (Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ.bind ζ.convolutionPower) P :=
    (h.iIndepFun_inmaThinVec.precomp (add_left_injective d)).hasLaw_infinitePi
      (fun p ↦ h.hasLaw_inmaThinVec (p + d))
      (aemeasurable_pi_iff.mpr fun p ↦ (h.hasLaw_inmaThinVec (p + d)).aemeasurable)
  have hcomp : fieldFromThinVec q₁ q₂ ∘ (fun ω (p : ℤ × ℤ) ↦ inmaThinVec ε Z (p + d) ω) =
      fun ω (p : ℤ × ℤ) ↦ inmaField ε Z (p + d) ω := by
    ext ω p
    simp only [Function.comp_apply, fieldFromThinVec, inmaField_apply, Prod.fst_add, Prod.snd_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : (p.1 + d.1 - (i : ℤ), p.2 + d.2 - (j : ℤ)) = (p.1 - (i : ℤ), p.2 - (j : ℤ)) + d := by
      ext <;> dsimp <;> omega
    rw [hp]
  rw [← hcomp]
  exact HasLaw.comp ⟨hmF.aemeasurable, rfl⟩ hY

/-- Full-field strict stationarity under any lattice translation `d ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.identDistrib_shift_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (d : ℤ × ℤ) :
    IdentDistrib (fun ω (p : ℤ × ℤ) ↦ inmaField ε Z (p + d) ω)
      (fun ω (p : ℤ × ℤ) ↦ inmaField ε Z p ω) P P := by
  have hd := hasLaw_shift_inmaField h d
  have h0 := hasLaw_shift_inmaField h 0
  simp only [add_zero] at h0
  exact ⟨hd.aemeasurable, h0.aemeasurable, hd.map_eq.trans h0.map_eq.symm⟩

/-- Single-site strict stationarity: `inmaField ε Z p` and `inmaField ε Z q` have the same law. -/
theorem IsINMARandomField.identDistrib_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p q : ℤ × ℤ) : IdentDistrib (inmaField ε Z p) (inmaField ε Z q) P P := by
  simpa only [Function.comp_def, add_sub_cancel] using
    (h.identDistrib_shift_inmaField (p - q)).comp (measurable_pi_apply q)

/-- Two-site shift stationarity under any translation `d ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.identDistrib_pair_shift_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p q d : ℤ × ℤ) :
    IdentDistrib (fun ω ↦ (inmaField ε Z (p + d) ω, inmaField ε Z (q + d) ω))
      (fun ω ↦ (inmaField ε Z p ω, inmaField ε Z q ω)) P P := by
  simpa only [Function.comp_def] using
    (h.identDistrib_shift_inmaField d).comp ((measurable_pi_apply p).prodMk (measurable_pi_apply q))

/-- Spatial-lag bivariate stationarity: `(X_p, X_{p - l})` and `(X_q, X_{q - l})` are identically
distributed for all `p, q, l ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.identDistrib_lag_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p q l : ℤ × ℤ) :
    IdentDistrib (fun ω ↦ (inmaField ε Z p ω, inmaField ε Z (p - l) ω))
      (fun ω ↦ (inmaField ε Z q ω, inmaField ε Z (q - l) ω)) P P := by
  have hp₂ : q - l + (p - q) = p - l := by abel
  simpa only [add_sub_cancel q p, hp₂] using h.identDistrib_pair_shift_inmaField q (q - l) (p - q)

end StructuralLemmas

end MeasureSpecification

/-! ### Marginal moments, marginal PGF, and joint thinning-vector PGF -/

section MarginalProperties

/-- Total thinning weight $\beta_\bullet = \sum_{i=0}^{q_1}\sum_{j=0}^{q_2}\beta_{i,j}$ in `ℝ≥0`. -/
@[nolint defsWithUnderscore]
def inmaBetaSumNNReal {q₁ q₂ : ℕ} (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) : ℝ≥0 :=
  ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), ⟨(β (i, j) : ℝ), (β (i, j)).2.1⟩

/-- Unfolded definition of `inmaBetaSumNNReal`. -/
theorem inmaBetaSumNNReal_def {q₁ q₂ : ℕ} (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) :
    inmaBetaSumNNReal β =
      ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), ⟨(β (i, j) : ℝ), (β (i, j)).2.1⟩ := (rfl)

/-- Total thinning weight $\beta_\bullet = \sum_{i=0}^{q_1}\sum_{j=0}^{q_2}\beta_{i,j}$ in `ℝ`. -/
@[nolint defsWithUnderscore]
def inmaBetaSum {q₁ q₂ : ℕ} (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) : ℝ :=
  ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ)

/-- Unfolded definition of `inmaBetaSum`. -/
theorem inmaBetaSum_def {q₁ q₂ : ℕ} (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) :
    inmaBetaSum β = ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) := (rfl)

@[simp]
theorem coe_inmaBetaSumNNReal {q₁ q₂ : ℕ} (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) :
    ((inmaBetaSumNNReal β : ℝ≥0) : ℝ) = inmaBetaSum β := by
  rw [inmaBetaSumNNReal_def, inmaBetaSum_def, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ NNReal.coe_sum _ _

/-- The total thinning weight `inmaBetaSum β` is nonnegative. -/
theorem inmaBetaSum_nonneg {q₁ q₂ : ℕ} (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) :
    0 ≤ inmaBetaSum β := by rw [← coe_inmaBetaSumNNReal]; exact NNReal.coe_nonneg _

section MomentsAndPGF

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ}
  {P : Measure Ω} {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval}
  {ρ : Measure ℕ} {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

private lemma integral_innov (h : IsINMARandomField P β ρ ζ ε Z) (q : ℤ × ℤ) :
    ∫ ω, (ε q ω : ℝ) ∂P = ∫ n : ℕ, (n : ℝ) ∂ρ :=
  (h.hasLaw_innov q).integral_comp Measurable.of_discrete.aestronglyMeasurable

private lemma variance_innov (h : IsINMARandomField P β ρ ζ ε Z) (q : ℤ × ℤ) :
    Var[fun ω ↦ (ε q ω : ℝ); P] = Var[fun n : ℕ ↦ (n : ℝ); ρ] := by
  rw [← (h.hasLaw_innov q).map_eq,
    variance_map Measurable.of_discrete.aemeasurable (h.hasLaw_innov q).aemeasurable]; rfl

omit [MeasurableSpace Ω] in
private lemma cast_inmaField_eq_sum (p : ℤ × ℤ) :
    (fun ω ↦ (inmaField ε Z p ω : ℝ)) =
      ∑ ij ∈ (Finset.univ : Finset (Fin (q₁ + 1) × Fin (q₂ + 1))),
        fun ω ↦ (Nat.cast (thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
          (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω) : ℝ) := by
  ext ω; rw [Finset.sum_apply, inmaField_eq_sum_prod, Nat.cast_sum]

/-- If `ρ` has a finite first moment, then `inmaField ε Z p` is integrable. -/
theorem IsINMARandomField.integrable_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) ρ) :
    Integrable (fun ω ↦ (inmaField ε Z p ω : ℝ)) P := by
  rw [cast_inmaField_eq_sum]
  exact integrable_finsetSum' Finset.univ fun ij _ ↦
    (h.isBinomialThinning_coord _ ij).integrable_thinSum
      ((h.hasLaw_innov _).integrable_fun_comp hInt)

/-- Marginal expectation formula $\mathbb{E}[X_p] = \mu_\varepsilon\,\beta_\bullet$. -/
theorem IsINMARandomField.integral_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) ρ) :
    ∫ ω, (inmaField ε Z p ω : ℝ) ∂P = (∫ n : ℕ, (n : ℝ) ∂ρ) * inmaBetaSum β := by
  have hcast : (fun ω ↦ (inmaField ε Z p ω : ℝ)) = fun ω ↦ ∑ ij : Fin (q₁ + 1) × Fin (q₂ + 1),
      (Nat.cast (thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
        (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω) : ℝ) := by
    ext ω; rw [inmaField_eq_sum_prod, Nat.cast_sum]
  rw [hcast, integral_finsetSum Finset.univ fun ij _ ↦
    (h.isBinomialThinning_coord _ ij).integrable_thinSum
      ((h.hasLaw_innov _).integrable_fun_comp hInt)]
  have hterm (ij : Fin (q₁ + 1) × Fin (q₂ + 1)) :
      ∫ ω, (Nat.cast (thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
        (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω) : ℝ) ∂P =
        (β ij : ℝ) * ∫ n : ℕ, (n : ℝ) ∂ρ := by
    rw [(h.isBinomialThinning_coord _ ij).integral_thinSum
      ((h.hasLaw_innov _).integrable_fun_comp hInt), integral_innov h]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, inmaBetaSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- If `ρ` is square-integrable, then `inmaField ε Z p` is square-integrable. -/
theorem IsINMARandomField.memLp_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) :
    MemLp (fun ω ↦ (inmaField ε Z p ω : ℝ)) 2 P := by
  rw [cast_inmaField_eq_sum]
  exact memLp_finsetSum' Finset.univ fun ij _ ↦
    (h.isBinomialThinning_coord _ ij).memLp_thinSum ((h.hasLaw_innov _).memLp_fun_comp hMem)

/-- Marginal variance in terms of innovation moments:
$\mathrm{Var}(X_p) = \mu_\varepsilon \beta_\bullet + (\sigma_\varepsilon^2 - \mu_\varepsilon)
\sum_{i=0}^{q_1} \sum_{j=0}^{q_2} \beta_{i,j}^2$. -/
theorem IsINMARandomField.variance_inmaField_eq_mul_add (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) :
    Var[fun ω ↦ (inmaField ε Z p ω : ℝ); P] =
      (∫ n : ℕ, (n : ℝ) ∂ρ) * inmaBetaSum β +
        (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
          ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) ^ 2 := by
  let T : Fin (q₁ + 1) × Fin (q₂ + 1) → Ω → ℝ := fun ij ω ↦
    (Nat.cast (thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
      (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω) : ℝ)
  have hT_indep : iIndepFun T P := by
    simpa only [T, Function.comp_def] using
      (h.iIndepFun_thinCoord p).comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hT_mem : ∀ ij ∈ (Finset.univ : Finset (Fin (q₁ + 1) × Fin (q₂ + 1))), MemLp (T ij) 2 P :=
    fun ij _ ↦ (h.isBinomialThinning_coord _ ij).memLp_thinSum
      ((h.hasLaw_innov _).memLp_fun_comp hMem)
  rw [cast_inmaField_eq_sum, IndepFun.variance_sum hT_mem fun i _ j _ hij ↦ hT_indep.indepFun hij]
  have hterm (ij : Fin (q₁ + 1) × Fin (q₂ + 1)) : Var[T ij; P] =
      (∫ n : ℕ, (n : ℝ) ∂ρ) * (β ij : ℝ) +
        (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) * (β ij : ℝ) ^ 2 := by
    dsimp only [T]
    rw [(h.isBinomialThinning_coord _ ij).variance_thinSum
      ((h.hasLaw_innov _).memLp_fun_comp hMem), variance_innov h, integral_innov h]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, inmaBetaSum_def,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

/-- Marginal variance in terms of $\mathbb{E}[X_p]$:
$\mathrm{Var}(X_p) = \mathbb{E}[X_p] + (\sigma_\varepsilon^2 - \mu_\varepsilon)
\sum_{i=0}^{q_1} \sum_{j=0}^{q_2} \beta_{i,j}^2$. -/
theorem IsINMARandomField.variance_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) :
    Var[fun ω ↦ (inmaField ε Z p ω : ℝ); P] =
      (∫ ω, (inmaField ε Z p ω : ℝ) ∂P) +
        (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
          ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) ^ 2 := by
  have := h.isProbabilityMeasure_innov
  rw [h.variance_inmaField_eq_mul_add p hMem,
    h.integral_inmaField p (hMem.integrable one_le_two)]

/-- Marginal probability-generating function of `inmaField` on `[-1, 1]`. -/
theorem IsINMARandomField.pgf_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (inmaField ε Z p) P u =
      ∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1),
        TauCeti.Probability.pgf id ρ (1 + (β (i, j) : ℝ) * (u - 1)) := by
  let F : Fin (q₁ + 1) × Fin (q₂ + 1) → Ω → ℝ := fun ij ω ↦
    u ^ thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
      (fun r ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) r ω' ij) ω
  have hF_indep : iIndepFun F P := by
    simpa only [F, Function.comp_def] using
      (h.iIndepFun_thinCoord p).comp (fun _ k ↦ u ^ k) (fun _ ↦ Measurable.of_discrete)
  have hF_meas : ∀ ij, AEStronglyMeasurable (F ij) P := fun ij ↦
    (Measurable.of_discrete.comp_aemeasurable
      (h.isBinomialThinning_coord _ ij).aemeasurable_thinSum).aestronglyMeasurable
  calc
    TauCeti.Probability.pgf (inmaField ε Z p) P u = ∫ ω, ∏ ij, F ij ω ∂P := by
      rw [TauCeti.Probability.pgf_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp only [F, inmaField_eq_sum_prod, Finset.prod_pow_eq_pow_sum])
    _ = ∏ ij, ∫ ω, F ij ω ∂P := hF_indep.integral_fun_prod_eq_prod_integral hF_meas
    _ = _ := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [F]
      rw [← TauCeti.Probability.pgf_def, (h.isBinomialThinning_coord _ (i, j)).pgf_thinSum hu,
        TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_innov _)]

/-- Random-variable multivariate PGF composition for `inmaThinVec ε Z p` on
`[-1, 1]^{(q₁ + 1) × (q₂ + 1)}`. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_eq_pgf_innov (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) {u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ} (hu : ∀ ij, |u ij| ≤ 1) :
    jointPGF (inmaThinVec ε Z p) P u =
      TauCeti.Probability.pgf (ε p) P (jointPGF (Z p 1) P u) := by
  rw [inmaThinVec_def]
  exact iIndepFun.jointPGF_thinSum_of_abs_le_one (h.indep_trials p) (h.hasLaw_innov p).aemeasurable
    (h.hasLaw_trials p) (h.indep_innov_trials p) hu

/-- Law-level multivariate PGF composition $\mathrm{pgf}_{\mathbf{Y}_p}(u) =
\mathrm{pgf}_\rho(\mathrm{pgf}_\zeta(u))$ on `[-1, 1]^{(q₁ + 1) × (q₂ + 1)}`. -/
theorem IsINMARandomField.jointPGF_inmaThinVec (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) {u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ} (hu : ∀ ij, |u ij| ≤ 1) :
    jointPGF (inmaThinVec ε Z p) P u = TauCeti.Probability.pgf id ρ (jointPGF id ζ u) := by
  rw [h.jointPGF_inmaThinVec_eq_pgf_innov p hu,
    TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_innov p),
    HasLaw.jointPGF_eq (h.hasLaw_trials p 1 le_rfl)]

/-- All-`u` multivariate PGF of `inmaThinVec ε Z p` for Poisson innovations `poissonMeasure r`. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_of_poissonMeasure {r : ℝ≥0}
    (h : IsINMARandomField P β (poissonMeasure r) ζ ε Z)
    (p : ℤ × ℤ) (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (inmaThinVec ε Z p) P u = Real.exp ((r : ℝ) * (jointPGF id ζ u - 1)) := by
  rw [inmaThinVec_def,
    iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure (h.indep_trials p) (h.hasLaw_innov p)
      (h.hasLaw_trials p) (h.indep_innov_trials p) h.ae_le_one_trials u,
    HasLaw.jointPGF_eq (h.hasLaw_trials p 1 le_rfl)]

end MomentsAndPGF

end MarginalProperties

/-! ### Spatial bivariate PGF, autocovariance, and finite-range independence -/

section SpatialDependence

private def evalTrialAt (q₁ q₂ : ℕ) (i j : ℤ) (z : Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) : ℕ :=
  if h : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ) then
    z (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) else 0

private lemma measurable_evalTrialAt (q₁ q₂ : ℕ) (i j : ℤ) :
    Measurable (evalTrialAt q₁ q₂ i j) := by
  by_cases h : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)
  · have hfn : evalTrialAt q₁ q₂ i j = fun z ↦ z (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) := by
      ext z; exact dite_eq_left_of_eq_true (eq_true h)
    rw [hfn]; exact measurable_pi_apply _
  · have hfn : evalTrialAt q₁ q₂ i j = fun _ ↦ 0 := by
      ext z; exact dite_eq_right_of_eq_false (eq_false h)
    rw [hfn]; exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ}
  {P : Measure Ω} {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval}
  {ρ : Measure ℕ} {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

omit [MeasurableSpace Ω] in
@[simp]
private lemma evalTrialAt_apply (p : ℤ × ℤ) (r : ℕ) (i j : ℤ) (ω : Ω) :
    evalTrialAt q₁ q₂ i j (Z p r ω) = inmaTrialAt Z p r i j ω := rfl

/-- Every positive-index zero-extended trial `inmaTrialAt Z p r i j` (`1 ≤ r`) has law
`Ber(inmaBetaAt β i j)`. -/
theorem IsINMARandomField.hasLaw_inmaTrialAt (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) (i j : ℤ) :
    HasLaw (inmaTrialAt Z p r i j) Ber((1 : ℕ), 0, inmaBetaAt β i j) P := by
  by_cases hmem : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)
  · let ij : Fin (q₁ + 1) × Fin (q₂ + 1) := (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
    have hZ : inmaTrialAt Z p r i j = fun ω ↦ Z p r ω ij := by
      ext ω; exact dite_eq_left_of_eq_true (eq_true hmem)
    have hB : inmaBetaAt β i j = β ij := dite_eq_left_of_eq_true (eq_true hmem)
    rw [hZ, hB]; exact h.hasLaw_trial_coord p hr ij
  · have := h.isProbabilityMeasure
    have hZ : inmaTrialAt Z p r i j = fun _ ↦ 0 := by
      ext ω; exact inmaTrialAt_of_not_mem Z p r hmem ω
    rw [hZ, inmaBetaAt_of_not_mem β hmem, bernoulliMeasure_zero]
    exact ⟨measurable_const.aemeasurable, by simp⟩

/-- Single-trial success probability $\mathbb{P}(Z_{p; 1}^{(i, j)} = 1) = \beta_{i,j}$. -/
theorem IsINMARandomField.measureReal_inmaTrialAt_eq_one (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (i j : ℤ) :
    P.real {ω | inmaTrialAt Z p 1 i j ω = 1} = (inmaBetaAt β i j : ℝ) := by
  have := h.isProbabilityMeasure
  have hlaw := h.hasLaw_inmaTrialAt p le_rfl i j
  have hreal := (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure
    (inmaBetaAt β i j)).fun_comp hlaw
  have hcov := covariance_natCast_of_hasLaw_bernoulli hlaw hlaw
  rw [covariance_self hreal.aemeasurable,
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hreal] at hcov
  have hand : {ω | inmaTrialAt Z p 1 i j ω = 1 ∧ inmaTrialAt Z p 1 i j ω = 1} =
      {ω | inmaTrialAt Z p 1 i j ω = 1} := by ext ω; simp
  rw [hand] at hcov; linarith

/-- Spatial invariance of the joint single-trial success probability across sites `p, q ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.measureReal_inmaTrialAt_eq_one_and_congr
    (h : IsINMARandomField P β ρ ζ ε Z) (p q : ℤ × ℤ) (i₁ j₁ i₂ j₂ : ℤ) :
    P.real {ω | inmaTrialAt Z p 1 i₁ j₁ ω = 1 ∧ inmaTrialAt Z p 1 i₂ j₂ ω = 1} =
      P.real {ω | inmaTrialAt Z q 1 i₁ j₁ ω = 1 ∧ inmaTrialAt Z q 1 i₂ j₂ ω = 1} := by
  have hs : MeasurableSet {z : Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ |
      evalTrialAt q₁ q₂ i₁ j₁ z = 1 ∧ evalTrialAt q₁ q₂ i₂ j₂ z = 1} :=
    (measurable_evalTrialAt q₁ q₂ i₁ j₁ (measurableSet_singleton 1)).inter
      (measurable_evalTrialAt q₁ q₂ i₂ j₂ (measurableSet_singleton 1))
  exact ((h.hasLaw_trials p 1 le_rfl).measureReal_eq hs).trans
    ((h.hasLaw_trials q 1 le_rfl).measureReal_eq hs).symm

/-- For in-window lag indices `ij₁, ij₂ : Fin (q₁ + 1) × Fin (q₂ + 1)`, the joint single-trial
success probability equals `ζ.real {z | z ij₁ = 1 ∧ z ij₂ = 1}`. -/
theorem IsINMARandomField.measureReal_inmaTrialAt_coe_eq
    (h : IsINMARandomField P β ρ ζ ε Z) (p : ℤ × ℤ) (ij₁ ij₂ : Fin (q₁ + 1) × Fin (q₂ + 1)) :
    P.real {ω | inmaTrialAt Z p 1 (ij₁.1 : ℤ) (ij₁.2 : ℤ) ω = 1 ∧
        inmaTrialAt Z p 1 (ij₂.1 : ℤ) (ij₂.2 : ℤ) ω = 1} =
      ζ.real {z | z ij₁ = 1 ∧ z ij₂ = 1} := by
  simp only [inmaTrialAt_coe]
  have hs : MeasurableSet {z : Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ | z ij₁ = 1 ∧ z ij₂ = 1} :=
    (measurable_pi_apply ij₁ (measurableSet_singleton 1)).inter
      (measurable_pi_apply ij₂ (measurableSet_singleton 1))
  exact (h.hasLaw_trials p 1 le_rfl).measureReal_eq hs

private lemma measureReal_inmaTrialAt_eq_zero_left
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (P : Measure Ω) (p : ℤ × ℤ)
    {i₁ j₁ : ℤ} (i₂ j₂ : ℤ) (h₁ : ¬ (0 ≤ i₁ ∧ i₁ ≤ (q₁ : ℤ) ∧ 0 ≤ j₁ ∧ j₁ ≤ (q₂ : ℤ))) :
    P.real {ω | inmaTrialAt Z p 1 i₁ j₁ ω = 1 ∧ inmaTrialAt Z p 1 i₂ j₂ ω = 1} = 0 := by
  have hempty : {ω | inmaTrialAt Z p 1 i₁ j₁ ω = 1 ∧ inmaTrialAt Z p 1 i₂ j₂ ω = 1} = ∅ := by
    ext ω; simp [inmaTrialAt_of_not_mem Z p 1 h₁ ω]
  simp [hempty]

private lemma measureReal_inmaTrialAt_eq_zero_right
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) (P : Measure Ω) (p : ℤ × ℤ)
    (i₁ j₁ : ℤ) {i₂ j₂ : ℤ} (h₂ : ¬ (0 ≤ i₂ ∧ i₂ ≤ (q₁ : ℤ) ∧ 0 ≤ j₂ ∧ j₂ ≤ (q₂ : ℤ))) :
    P.real {ω | inmaTrialAt Z p 1 i₁ j₁ ω = 1 ∧ inmaTrialAt Z p 1 i₂ j₂ ω = 1} = 0 := by
  have hempty : {ω | inmaTrialAt Z p 1 i₁ j₁ ω = 1 ∧ inmaTrialAt Z p 1 i₂ j₂ ω = 1} = ∅ := by
    ext ω; simp [inmaTrialAt_of_not_mem Z p 1 h₂ ω]
  simp [hempty]

private def lagBox (q₁ q₂ : ℕ) (k l : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (min 0 k) (max (q₁ : ℤ) ((q₁ : ℤ) + k)) ×ˢ
    Finset.Icc (min 0 l) (max (q₂ : ℤ) ((q₂ : ℤ) + l))

omit [MeasurableSpace Ω] in
private lemma inmaField_eq_sum_box {B : Finset (ℤ × ℤ)}
    (hB : Finset.Icc (0 : ℤ) (q₁ : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂ : ℤ) ⊆ B)
    (p : ℤ × ℤ) (ω : Ω) :
    inmaField ε Z p ω = ∑ ij ∈ B, thinSum (ε (p.1 - ij.1, p.2 - ij.2))
      (fun r ω' ↦ inmaTrialAt Z (p.1 - ij.1, p.2 - ij.2) r ij.1 ij.2 ω') ω := by
  rw [← Finset.sum_subset hB]
  · rw [Finset.sum_product, sum_Icc_zero_natCast, inmaField_eq_sum_thinSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_Icc_zero_natCast]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [inmaTrialAt_coe]
  · intro ⟨i, j⟩ _ hnot
    simp only [Finset.mem_product, Finset.mem_Icc] at hnot
    have hzero : (fun r ω' ↦ inmaTrialAt Z (p.1 - i, p.2 - j) r i j ω') = 0 := by
      ext r ω'; exact inmaTrialAt_of_not_mem Z _ r (by omega) ω'
    simp [hzero, thinSum_apply]

omit [MeasurableSpace Ω] in
private lemma inmaField_lag_eq_sum_shift_box {B : Finset (ℤ × ℤ)} (s t k l : ℤ)
    (hB : Finset.Icc k ((q₁ : ℤ) + k) ×ˢ Finset.Icc l ((q₂ : ℤ) + l) ⊆ B) (ω : Ω) :
    inmaField ε Z (s - k, t - l) ω = ∑ ij ∈ B,
      thinSum (ε (s - ij.1, t - ij.2))
        (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω := by
  rw [← Finset.sum_subset hB]
  · rw [inmaField_eq_sum_box (ε := ε) (Z := Z) Finset.Subset.rfl (s - k, t - l) ω]
    refine Finset.sum_bij (fun (ij : ℤ × ℤ) _ ↦ (ij.1 + k, ij.2 + l))
      (fun ⟨i, j⟩ hij ↦ by simp only [Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega)
      (fun ij₁ _ ij₂ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
      (fun ⟨i, j⟩ hij ↦ ⟨(i - k, j - l),
        by simp only [Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega,
        by ext <;> dsimp <;> omega⟩)
      fun ⟨i, j⟩ _ ↦ ?_
    dsimp only
    have hs : (s - k - i, t - l - j) = (s - (i + k), t - (j + l)) := by ext <;> dsimp <;> omega
    have hi : i + k - k = i := by omega
    have hj : j + l - l = j := by omega
    rw [hs, hi, hj]
  · intro ⟨i, j⟩ _ hnot
    simp only [Finset.mem_product, Finset.mem_Icc] at hnot
    have hzero : (fun r ω' ↦ inmaTrialAt Z (s - i, t - j) r (i - k) (j - l) ω') = 0 := by
      ext r ω'; exact inmaTrialAt_of_not_mem Z _ r (by omega) ω'
    simp [hzero, thinSum_apply]

omit [MeasurableSpace Ω] in
private lemma inmaField_orig_eq_sum_lagBox (s t k l : ℤ) (ω : Ω) :
    inmaField ε Z (s, t) ω = ∑ ij ∈ lagBox q₁ q₂ k l,
      thinSum (ε (s - ij.1, t - ij.2))
        (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r ij.1 ij.2 ω') ω :=
  inmaField_eq_sum_box (fun ⟨i, j⟩ hij ↦ by
    simp only [lagBox, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega) (s, t) ω

omit [MeasurableSpace Ω] in
private lemma inmaField_lag_eq_sum_lagBox (s t k l : ℤ) (ω : Ω) :
    inmaField ε Z (s - k, t - l) ω = ∑ ij ∈ lagBox q₁ q₂ k l,
      thinSum (ε (s - ij.1, t - ij.2))
        (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω :=
  inmaField_lag_eq_sum_shift_box s t k l (fun ⟨i, j⟩ hij ↦ by
    simp only [lagBox, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega) ω

private lemma iIndepFun_lagSitePair (h : IsINMARandomField P β ρ ζ ε Z) (s t k l : ℤ) :
    iIndepFun (fun ij : ℤ × ℤ ↦ fun ω ↦
      (thinSum (ε (s - ij.1, t - ij.2))
         (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r ij.1 ij.2 ω') ω,
       thinSum (ε (s - ij.1, t - ij.2))
         (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω)) P := by
  have hinj : Function.Injective (fun ij : ℤ × ℤ ↦ (s - ij.1, t - ij.2)) := by
    intro ij₁ ij₂ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
  have hm (i₁ j₁ i₂ j₂ : ℤ) :
      Measurable fun x : ℕ × (ℕ → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) ↦
        (∑ r ∈ Finset.range x.1, evalTrialAt q₁ q₂ i₁ j₁ (x.2 r),
         ∑ r ∈ Finset.range x.1, evalTrialAt q₁ q₂ i₂ j₂ (x.2 r)) :=
    measurable_from_prod_countable_right fun n ↦
      (Finset.measurable_sum (Finset.range n) fun r _ ↦
        (measurable_evalTrialAt q₁ q₂ i₁ j₁).comp (measurable_pi_apply r)).prodMk
      (Finset.measurable_sum (Finset.range n) fun r _ ↦
        (measurable_evalTrialAt q₁ q₂ i₂ j₂).comp (measurable_pi_apply r))
  simpa only [Function.comp_def, thinSum_eq_sum_range, evalTrialAt_apply] using
    (h.indep_sites.precomp hinj).comp
      (fun ij x ↦ (∑ r ∈ Finset.range x.1, evalTrialAt q₁ q₂ ij.1 ij.2 (x.2 r),
        ∑ r ∈ Finset.range x.1, evalTrialAt q₁ q₂ (ij.1 - k) (ij.2 - l) (x.2 r)))
      (fun ij ↦ hm ij.1 ij.2 (ij.1 - k) (ij.2 - l))

private lemma bivariate_trial_setup (h : IsINMARandomField P β ρ ζ ε Z)
    (q : ℤ × ℤ) (i₁ j₁ i₂ j₂ : ℤ) :
    iIndepFun (fun r : ℕ ↦ fun ω ↦
      (inmaTrialAt Z q (r + 1) i₁ j₁ ω, inmaTrialAt Z q (r + 1) i₂ j₂ ω)) P ∧
    (∀ r, 1 ≤ r → IdentDistrib
      (fun ω ↦ (inmaTrialAt Z q r i₁ j₁ ω, inmaTrialAt Z q r i₂ j₂ ω))
      (fun ω ↦ (inmaTrialAt Z q 1 i₁ j₁ ω, inmaTrialAt Z q 1 i₂ j₂ ω)) P P) ∧
    IndepFun (ε q) (fun ω (r : ℕ) ↦
      (inmaTrialAt Z q (r + 1) i₁ j₁ ω, inmaTrialAt Z q (r + 1) i₂ j₂ ω)) P := by
  let evalPair : (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ) → ℕ × ℕ :=
    fun z ↦ (evalTrialAt q₁ q₂ i₁ j₁ z, evalTrialAt q₁ q₂ i₂ j₂ z)
  have hmPair : Measurable evalPair :=
    (measurable_evalTrialAt q₁ q₂ i₁ j₁).prodMk (measurable_evalTrialAt q₁ q₂ i₂ j₂)
  refine ⟨?_, fun r hr ↦ ?_, ?_⟩
  · simpa only [evalPair, evalTrialAt_apply, Function.comp_def] using
      (h.indep_trials q).comp (fun _ ↦ evalPair) (fun _ ↦ hmPair)
  · exact (IdentDistrib.mk (h.hasLaw_trials q r hr).aemeasurable
      (h.hasLaw_trials q 1 le_rfl).aemeasurable
      ((h.hasLaw_trials q r hr).map_eq.trans (h.hasLaw_trials q 1 le_rfl).map_eq.symm)).comp hmPair
  · have hInd := (h.indep_innov_trials q).comp measurable_id
      (measurable_pi_iff.mpr fun r ↦ hmPair.comp (measurable_pi_apply r))
    exact hInd

private lemma ite_five_mul_eq {G : Type*} [CommMonoid G] (P₁ P₂ P₃ P₄ P₅ : Prop)
    [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄] [Decidable P₅] (x : G)
    (h : (P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨
         (¬ P₁ ∧ ¬ P₂ ∧ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨ (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ P₄ ∧ ¬ P₅) ∨
         (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ P₅)) :
    (if P₁ then x else 1) * (if P₂ then x else 1) * (if P₃ then x else 1) *
      (if P₄ then x else 1) * (if P₅ then x else 1) = x := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ |
    ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ <;>
    simp only [h₁, h₂, h₃, h₄, h₅, ↓reduceIte, one_mul, mul_one]

private lemma prod_five_regions_eq (q₁ q₂ : ℕ) (k l : ℤ) (g : ℤ × ℤ → ℝ)
    (hg_out : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)) →
      ¬ (k ≤ i ∧ i ≤ (q₁ : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂ : ℤ) + l) → g (i, j) = 1) :
    (∏ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ), g (i, j)) *
    (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (l - 1), g (i, j)) *
    (∏ i ∈ Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k),
       ∏ j ∈ Finset.Icc l ((q₂ : ℤ) + l), g (i, j)) *
    (∏ i ∈ Finset.Icc k (q₁ : ℤ),
       ∏ j ∈ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l), g (i, j)) *
    (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc l (q₂ : ℤ), g (i, j)) =
      ∏ ij ∈ lagBox q₁ q₂ k l, g ij := by
  let B := lagBox q₁ q₂ k l
  let A₁ := Finset.Icc (0 : ℤ) (k - 1) ×ˢ Finset.Icc (0 : ℤ) (q₂ : ℤ)
  let A₂ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc (0 : ℤ) (l - 1)
  let A₃ := Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k) ×ˢ Finset.Icc l ((q₂ : ℤ) + l)
  let A₄ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l)
  let A₅ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc l (q₂ : ℤ)
  have hexpand {A : Finset (ℤ × ℤ)} (hAB : A ⊆ B) :
      ∏ ij ∈ A, g ij = ∏ ij ∈ B, if ij ∈ A then g ij else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hAB]
  simp_rw [← Finset.prod_product']
  change (∏ ij ∈ A₁, g ij) * (∏ ij ∈ A₂, g ij) * (∏ ij ∈ A₃, g ij) *
    (∏ ij ∈ A₄, g ij) * (∏ ij ∈ A₅, g ij) = ∏ ij ∈ B, g ij
  rw [hexpand (fun ⟨i, j⟩ h ↦ by
        simp only [A₁, B, lagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
      hexpand (fun ⟨i, j⟩ h ↦ by
        simp only [A₂, B, lagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
      hexpand (fun ⟨i, j⟩ h ↦ by
        simp only [A₃, B, lagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
      hexpand (fun ⟨i, j⟩ h ↦ by
        simp only [A₄, B, lagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
      hexpand (fun ⟨i, j⟩ h ↦ by
        simp only [A₅, B, lagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega)]
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  by_cases hR : (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)) ∨
      (k ≤ i ∧ i ≤ (q₁ : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂ : ℤ) + l)
  · refine ite_five_mul_eq _ _ _ _ _ _ ?_
    simp only [A₁, A₂, A₃, A₄, A₅, Finset.mem_product, Finset.mem_Icc]; omega
  · rw [hg_out i j (fun h ↦ hR (Or.inl h)) (fun h ↦ hR (Or.inr h))]
    simp only [ite_self, mul_one]

private lemma integral_bivariate_eq_prod_lagBox (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
      ∏ ij ∈ lagBox q₁ q₂ k l,
        ∫ ω, u₁ ^ thinSum (ε (s - ij.1, t - ij.2))
            (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r ij.1 ij.2 ω') ω *
          u₂ ^ thinSum (ε (s - ij.1, t - ij.2))
            (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω ∂P := by
  let B := lagBox q₁ q₂ k l
  let U : ℤ × ℤ → Ω → ℕ := fun ij ω ↦ thinSum (ε (s - ij.1, t - ij.2))
    (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r ij.1 ij.2 ω') ω
  let V : ℤ × ℤ → Ω → ℕ := fun ij ω ↦ thinSum (ε (s - ij.1, t - ij.2))
    (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω
  let F : B → Ω → ℝ := fun ij ω ↦ u₁ ^ U ij ω * u₂ ^ V ij ω
  have hF_indep : iIndepFun F P := by
    have hpre := (iIndepFun_lagSitePair h s t k l).precomp (Subtype.val_injective (p := (· ∈ B)))
    simpa only [F, U, V, Function.comp_def] using
      hpre.comp (fun _ (ab : ℕ × ℕ) ↦ u₁ ^ ab.1 * u₂ ^ ab.2) (fun _ ↦ Measurable.of_discrete)
  have hF_meas : ∀ ij : B, AEStronglyMeasurable (F ij) P := fun ij ↦ by
    let p₀ : ℤ × ℤ := (s - ij.1.1, t - ij.1.2)
    have hm₁ := AEMeasurable.thinSum (h.hasLaw_innov p₀).aemeasurable
      fun r hr ↦ (h.hasLaw_inmaTrialAt p₀ hr ij.1.1 ij.1.2).aemeasurable
    have hm₂ := AEMeasurable.thinSum (h.hasLaw_innov p₀).aemeasurable
      fun r hr ↦ (h.hasLaw_inmaTrialAt p₀ hr (ij.1.1 - k) (ij.1.2 - l)).aemeasurable
    exact ((Measurable.of_discrete.comp_aemeasurable hm₁).mul
      (Measurable.of_discrete.comp_aemeasurable hm₂)).aestronglyMeasurable
  calc
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
        ∫ ω, ∏ ij : B, F ij ω ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [F]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        Finset.sum_coe_sort B (fun ij ↦ U ij ω), Finset.sum_coe_sort B (fun ij ↦ V ij ω),
        inmaField_orig_eq_sum_lagBox s t k l ω, inmaField_lag_eq_sum_lagBox s t k l ω]
    _ = ∏ ij : B, ∫ ω, F ij ω ∂P := hF_indep.integral_fun_prod_eq_prod_integral hF_meas
    _ = _ := Finset.prod_coe_sort B (fun ij ↦ ∫ ω, u₁ ^ U ij ω * u₂ ^ V ij ω ∂P)

private lemma five_product_eq_prod_lagBox (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) (u₁ u₂ : ℝ) :
    (∏ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
    (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (l - 1),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
    (∏ i ∈ Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k),
       ∏ j ∈ Finset.Icc l ((q₂ : ℤ) + l),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1))) *
    (∏ i ∈ Finset.Icc k (q₁ : ℤ),
       ∏ j ∈ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1))) *
    (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc l (q₂ : ℤ),
      TauCeti.Probability.pgf id ρ
        (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1) +
          (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1) +
          P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
            inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} * (u₁ - 1) * (u₂ - 1))) =
      ∏ ij ∈ lagBox q₁ q₂ k l,
        TauCeti.Probability.pgf id ρ
          (1 + (inmaBetaAt β ij.1 ij.2 : ℝ) * (u₁ - 1) +
            (inmaBetaAt β (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1) +
            P.real {ω | inmaTrialAt Z (s, t) 1 ij.1 ij.2 ω = 1 ∧
              inmaTrialAt Z (s, t) 1 (ij.1 - k) (ij.2 - l) ω = 1} * (u₁ - 1) * (u₂ - 1)) := by
  have := h.isProbabilityMeasure_innov
  let g : ℤ × ℤ → ℝ := fun ij ↦ TauCeti.Probability.pgf id ρ
    (1 + (inmaBetaAt β ij.1 ij.2 : ℝ) * (u₁ - 1) +
      (inmaBetaAt β (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1) +
      P.real {ω | inmaTrialAt Z (s, t) 1 ij.1 ij.2 ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (ij.1 - k) (ij.2 - l) ω = 1} * (u₁ - 1) * (u₂ - 1))
  have hg_not_R₂ (i j : ℤ)
      (hnot : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ))) :
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1)) = g (i, j) := by
    simp only [g, inmaBetaAt_of_not_mem β hnot,
      measureReal_inmaTrialAt_eq_zero_right Z P (s, t) i j hnot, Set.Icc.coe_zero, zero_mul,
      add_zero]
  have hg_not_R₁ (i j : ℤ) (hnot : ¬ (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ))) :
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1)) =
        g (i, j) := by
    simp only [g, inmaBetaAt_of_not_mem β hnot,
      measureReal_inmaTrialAt_eq_zero_left Z P (s, t) (i - k) (j - l) hnot,
      Set.Icc.coe_zero, zero_mul, add_zero]
  have hp₁ := Finset.prod_congr (s₁ := Finset.Icc (0 : ℤ) (k - 1)) rfl fun i hi ↦
    Finset.prod_congr (s₁ := Finset.Icc (0 : ℤ) (q₂ : ℤ)) rfl fun j _ ↦
      hg_not_R₂ i j (by have := Finset.mem_Icc.mp hi; omega)
  have hp₂ := Finset.prod_congr (s₁ := Finset.Icc k (q₁ : ℤ)) rfl fun i _ ↦
    Finset.prod_congr (s₁ := Finset.Icc (0 : ℤ) (l - 1)) rfl fun j hj ↦
      hg_not_R₂ i j (by have := Finset.mem_Icc.mp hj; omega)
  have hp₃ := Finset.prod_congr (s₁ := Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k)) rfl fun i hi ↦
    Finset.prod_congr (s₁ := Finset.Icc l ((q₂ : ℤ) + l)) rfl fun j _ ↦
      hg_not_R₁ i j (by have := Finset.mem_Icc.mp hi; omega)
  have hp₄ := Finset.prod_congr (s₁ := Finset.Icc k (q₁ : ℤ)) rfl fun i _ ↦
    Finset.prod_congr (s₁ := Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l)) rfl fun j hj ↦
      hg_not_R₁ i j (by have := Finset.mem_Icc.mp hj; omega)
  rw [hp₁, hp₂, hp₃, hp₄]
  refine prod_five_regions_eq q₁ q₂ k l g fun i j h₁ h₂ ↦ ?_
  have h₂' : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ)) := by omega
  simp only [g, inmaBetaAt_of_not_mem β h₁, inmaBetaAt_of_not_mem β h₂',
    measureReal_inmaTrialAt_eq_zero_left Z P (s, t) (i - k) (j - l) h₁,
    Set.Icc.coe_zero, zero_mul, add_zero, TauCeti.Probability.pgf_one, probReal_univ]

/-- Five-region bivariate probability-generating function formula for a stationary
$\mathrm{INMA}(q_1, q_2)$ random field at lag `(k, l) ∈ ℤ × ℤ` and `u₁, u₂ ∈ [-1, 1]`. -/
theorem IsINMARandomField.bivariatePGF_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
      (∏ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (l - 1),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
      (∏ i ∈ Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k), ∏ j ∈ Finset.Icc l ((q₂ : ℤ) + l),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc l (q₂ : ℤ), TauCeti.Probability.pgf id ρ
        (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1) + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1) +
          P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
            inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} * (u₁ - 1) * (u₂ - 1))) := by
  rw [integral_bivariate_eq_prod_lagBox h s t k l u₁ u₂,
    five_product_eq_prod_lagBox h s t k l u₁ u₂]
  refine Finset.prod_congr rfl fun ij _ ↦ ?_
  rcases bivariate_trial_setup h (s - ij.1, t - ij.2) ij.1 ij.2 (ij.1 - k) (ij.2 - l) with
    ⟨hInd, hId, hCnt⟩
  rw [integral_pow_thinSum_mul_pow_thinSum_of_abs_le_one (h.hasLaw_innov _).aemeasurable hInd hId
      (h.hasLaw_inmaTrialAt _ le_rfl ij.1 ij.2)
      (h.hasLaw_inmaTrialAt _ le_rfl (ij.1 - k) (ij.2 - l)) hCnt hu₁ hu₂,
    TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_innov _),
    h.measureReal_inmaTrialAt_eq_one_and_congr (s - ij.1, t - ij.2) (s, t)]

/-- All-`(u₁, u₂)` five-region bivariate PGF formula for Poisson innovations `poissonMeasure r`. -/
theorem IsINMARandomField.bivariatePGF_inmaField_of_poissonMeasure {r : ℝ≥0}
    (h : IsINMARandomField P β (poissonMeasure r) ζ ε Z) (s t k l : ℤ) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
      (∏ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
        TauCeti.Probability.pgf id (poissonMeasure r) (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (l - 1),
        TauCeti.Probability.pgf id (poissonMeasure r) (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
      (∏ i ∈ Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k), ∏ j ∈ Finset.Icc l ((q₂ : ℤ) + l),
        TauCeti.Probability.pgf id (poissonMeasure r)
          (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l),
        TauCeti.Probability.pgf id (poissonMeasure r)
          (1 + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁ : ℤ), ∏ j ∈ Finset.Icc l (q₂ : ℤ),
        TauCeti.Probability.pgf id (poissonMeasure r)
          (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1) + (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1) +
            P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
              inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} * (u₁ - 1) * (u₂ - 1))) := by
  rw [integral_bivariate_eq_prod_lagBox h s t k l u₁ u₂,
    five_product_eq_prod_lagBox h s t k l u₁ u₂]
  refine Finset.prod_congr rfl fun ij _ ↦ ?_
  rcases bivariate_trial_setup h (s - ij.1, t - ij.2) ij.1 ij.2 (ij.1 - k) (ij.2 - l) with
    ⟨hInd, hId, hCnt⟩
  rw [integral_pow_thinSum_mul_pow_thinSum_of_hasLaw_poissonMeasure (h.hasLaw_innov _) hInd hId
      (h.hasLaw_inmaTrialAt _ le_rfl ij.1 ij.2)
      (h.hasLaw_inmaTrialAt _ le_rfl (ij.1 - k) (ij.2 - l)) hCnt u₁ u₂,
    TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_innov _),
    h.measureReal_inmaTrialAt_eq_one_and_congr (s - ij.1, t - ij.2) (s, t)]

/-- At zero spatial lag `(k, l) = (0, 0)`, the five-region bivariate PGF expression simplifies to
the marginal PGF evaluated at `u₁ * u₂`. -/
theorem IsINMARandomField.bivariatePGF_inmaField_zero_zero (h : IsINMARandomField P β ρ ζ ε Z)
    (s t : ℤ) {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    (∏ i ∈ Finset.Icc (0 : ℤ) ((0 : ℤ) - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
    (∏ i ∈ Finset.Icc (0 : ℤ) (q₁ : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) ((0 : ℤ) - 1),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1))) *
    (∏ i ∈ Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + 0), ∏ j ∈ Finset.Icc (0 : ℤ) ((q₂ : ℤ) + 0),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - 0) (j - 0) : ℝ) * (u₂ - 1))) *
    (∏ i ∈ Finset.Icc (0 : ℤ) (q₁ : ℤ), ∏ j ∈ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + 0),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β (i - 0) (j - 0) : ℝ) * (u₂ - 1))) *
    (∏ i ∈ Finset.Icc (0 : ℤ) (q₁ : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
      TauCeti.Probability.pgf id ρ
        (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1) + (inmaBetaAt β (i - 0) (j - 0) : ℝ) * (u₂ - 1) +
          P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
            inmaTrialAt Z (s, t) 1 (i - 0) (j - 0) ω = 1} * (u₁ - 1) * (u₂ - 1))) =
      TauCeti.Probability.pgf (inmaField ε Z (s, t)) P (u₁ * u₂) := by
  rw [← h.bivariatePGF_inmaField s t 0 0 hu₁ hu₂, TauCeti.Probability.pgf_def]
  simp only [sub_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_pow u₁ u₂ _).symm)

/-- Spatial autocovariance function of a square-integrable stationary $\mathrm{INMA}(q_1, q_2)$
random field at arbitrary integer lag `(k, l) ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.covariance_inmaField (h : IsINMARandomField P β ρ ζ ε Z)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t k l : ℤ) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ),
        fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] =
      (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
        (∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
          (inmaBetaAt β i j : ℝ) * (inmaBetaAt β (i - k) (j - l) : ℝ)) +
      (∫ n : ℕ, (n : ℝ) ∂ρ) *
        (∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
          P.real {ω | inmaTrialAt Z (s - i, t - j) 1 i j ω = 1 ∧
            inmaTrialAt Z (s - i, t - j) 1 (i - k) (j - l) ω = 1}) := by
  have := h.isProbabilityMeasure
  let B := lagBox q₁ q₂ k l
  let U : ℤ × ℤ → Ω → ℝ := fun ij ω ↦
    (Nat.cast (thinSum (ε (s - ij.1, t - ij.2))
      (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r ij.1 ij.2 ω') ω) : ℝ)
  let V : ℤ × ℤ → Ω → ℝ := fun ij ω ↦
    (Nat.cast (thinSum (ε (s - ij.1, t - ij.2))
      (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω) : ℝ)
  have hU_mem : ∀ ij ∈ B, MemLp (U ij) 2 P := fun ij _ ↦ by
    rcases bivariate_trial_setup h (s - ij.1, t - ij.2) ij.1 ij.2 (ij.1 - k) (ij.2 - l) with
      ⟨hInd, hId, hCnt⟩
    exact (isBinomialThinning_left_of_bivariate (h.hasLaw_innov _).aemeasurable hInd hId
      (h.hasLaw_inmaTrialAt _ le_rfl ij.1 ij.2) hCnt).memLp_thinSum
      ((h.hasLaw_innov _).memLp_fun_comp hMem)
  have hV_mem : ∀ ij ∈ B, MemLp (V ij) 2 P := fun ij _ ↦ by
    rcases bivariate_trial_setup h (s - ij.1, t - ij.2) ij.1 ij.2 (ij.1 - k) (ij.2 - l) with
      ⟨hInd, hId, hCnt⟩
    exact (isBinomialThinning_right_of_bivariate (h.hasLaw_innov _).aemeasurable hInd hId
      (h.hasLaw_inmaTrialAt _ le_rfl (ij.1 - k) (ij.2 - l)) hCnt).memLp_thinSum
      ((h.hasLaw_innov _).memLp_fun_comp hMem)
  have hX₁ : (fun ω ↦ (inmaField ε Z (s, t) ω : ℝ)) = ∑ ij ∈ B, U ij := by
    ext ω; rw [Finset.sum_apply, inmaField_orig_eq_sum_lagBox s t k l ω, Nat.cast_sum]
  have hX₂ : (fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ)) = ∑ ij ∈ B, V ij := by
    ext ω; rw [Finset.sum_apply, inmaField_lag_eq_sum_lagBox s t k l ω, Nat.cast_sum]
  have hPair_indep := iIndepFun_lagSitePair h s t k l
  rw [hX₁, hX₂, covariance_sum_sum' hU_mem hV_mem]
  have hdiag : ∀ ij ∈ B, ∑ ij' ∈ B, cov[U ij, V ij'; P] = cov[U ij, V ij; P] := by
    intro ij hij
    refine Finset.sum_eq_single ij (fun ij' hij' hne ↦ ?_) (fun hnot ↦ (hnot hij).elim)
    have hind_UV : IndepFun (U ij) (V ij') P :=
      (hPair_indep.indepFun hne.symm).comp
        (Measurable.of_discrete (f := fun ab : ℕ × ℕ ↦ (ab.1 : ℝ)))
        (Measurable.of_discrete (f := fun ab : ℕ × ℕ ↦ (ab.2 : ℝ)))
    exact hind_UV.covariance_eq_zero (hU_mem ij hij) (hV_mem ij' hij')
  rw [Finset.sum_congr rfl hdiag]
  let A₅ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc l (q₂ : ℤ)
  have hsub₅ : A₅ ⊆ B := fun ⟨i, j⟩ hij ↦ by
    simp only [A₅, B, lagBox, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega
  have hcov_eval (ij : ℤ × ℤ) : cov[U ij, V ij; P] =
      (∫ n : ℕ, (n : ℝ) ∂ρ) *
        P.real {ω | inmaTrialAt Z (s - ij.1, t - ij.2) 1 ij.1 ij.2 ω = 1 ∧
          inmaTrialAt Z (s - ij.1, t - ij.2) 1 (ij.1 - k) (ij.2 - l) ω = 1} +
      (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
        (inmaBetaAt β ij.1 ij.2 : ℝ) * (inmaBetaAt β (ij.1 - k) (ij.2 - l) : ℝ) := by
    rcases bivariate_trial_setup h (s - ij.1, t - ij.2) ij.1 ij.2 (ij.1 - k) (ij.2 - l) with
      ⟨hInd, hId, hCnt⟩
    dsimp only [U, V]
    rw [covariance_thinSum_eq_add_sub_mul hInd hId (h.hasLaw_inmaTrialAt _ le_rfl ij.1 ij.2)
        (h.hasLaw_inmaTrialAt _ le_rfl (ij.1 - k) (ij.2 - l)) hCnt
        ((h.hasLaw_innov _).memLp_fun_comp hMem),
      integral_innov h, variance_innov h]
  rw [← Finset.sum_subset hsub₅]
  · simp_rw [hcov_eval]
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  · intro ⟨i, j⟩ _ hnotA₅
    rw [hcov_eval]
    simp only [A₅, Finset.mem_product, Finset.mem_Icc] at hnotA₅
    by_cases h₁ : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)
    · have h₂ : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ)) := by omega
      simp [inmaBetaAt_of_not_mem β h₂,
        measureReal_inmaTrialAt_eq_zero_right Z P (s - i, t - j) i j h₂]
    · simp [inmaBetaAt_of_not_mem β h₁,
        measureReal_inmaTrialAt_eq_zero_left Z P (s - i, t - j) (i - k) (j - l) h₁]

/-- Sign-symmetry of the spatial autocovariance under forward versus backward lag. -/
theorem IsINMARandomField.covariance_inmaField_add_eq_sub (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ),
        fun ω ↦ (inmaField ε Z (s + k, t + l) ω : ℝ); P] =
      cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ),
          fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] := by
  have hid := h.identDistrib_pair_shift_inmaField (s - k, t - l) (s, t) (k, l)
  have hs₁ : (s - k, t - l) + (k, l) = (s, t) := by ext <;> dsimp <;> omega
  rw [hs₁] at hid
  let μ := P.map fun ω ↦ (inmaField ε Z (s - k, t - l) ω, inmaField ε Z (s, t) ω)
  have hL₁ : HasLaw (fun ω ↦ (inmaField ε Z (s, t) ω, inmaField ε Z (s + k, t + l) ω)) μ P :=
    ⟨hid.aemeasurable_fst, hid.map_eq⟩
  have hL₂ : HasLaw (fun ω ↦ (inmaField ε Z (s - k, t - l) ω, inmaField ε Z (s, t) ω)) μ P :=
    ⟨hid.aemeasurable_snd, rfl⟩
  have heq := (hL₁.covariance_fun_comp (f := fun ab : ℕ × ℕ ↦ (ab.1 : ℝ))
    (g := fun ab : ℕ × ℕ ↦ (ab.2 : ℝ)) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).trans
    (hL₂.covariance_fun_comp Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).symm
  dsimp only at heq
  rw [heq, covariance_comm]

/-- At zero spatial lag `(k, l) = (0, 0)`, the spatial autocovariance formula reduces to the
marginal variance. -/
theorem IsINMARandomField.covariance_inmaField_zero_zero (h : IsINMARandomField P β ρ ζ ε Z)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t : ℤ) :
    (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
      (∑ i ∈ Finset.Icc (0 : ℤ) (q₁ : ℤ), ∑ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
        (inmaBetaAt β i j : ℝ) * (inmaBetaAt β (i - 0) (j - 0) : ℝ)) +
    (∫ n : ℕ, (n : ℝ) ∂ρ) *
      (∑ i ∈ Finset.Icc (0 : ℤ) (q₁ : ℤ), ∑ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ),
        P.real {ω | inmaTrialAt Z (s - i, t - j) 1 i j ω = 1 ∧
          inmaTrialAt Z (s - i, t - j) 1 (i - 0) (j - 0) ω = 1}) =
      Var[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ); P] := by
  rw [← h.covariance_inmaField hMem s t 0 0]
  simp only [sub_zero]
  exact covariance_self (Measurable.of_discrete.comp_aemeasurable (h.aemeasurable_inmaField (s, t)))

/-- Finite-range spatial independence: if `q₁ < |k|` or `q₂ < |l|`, then `X_{s, t}` and
`X_{s - k, t - l}` are independent. -/
theorem IsINMARandomField.indepFun_inmaField_of_lt_natAbs (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) (hLag : q₁ < k.natAbs ∨ q₂ < l.natAbs) :
    IndepFun (inmaField ε Z (s, t)) (inmaField ε Z (s - k, t - l)) P := by
  let R₁ : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (q₁ : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂ : ℤ)
  let R₂ : Finset (ℤ × ℤ) := Finset.Icc k ((q₁ : ℤ) + k) ×ˢ Finset.Icc l ((q₂ : ℤ) + l)
  have hDisj : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ by
    simp only [R₁, R₂, Finset.mem_product, Finset.mem_Icc] at h₁ h₂; omega
  let U : ℤ × ℤ → Ω → ℕ := fun ij ω ↦ thinSum (ε (s - ij.1, t - ij.2))
    (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r ij.1 ij.2 ω') ω
  let V : ℤ × ℤ → Ω → ℕ := fun ij ω ↦ thinSum (ε (s - ij.1, t - ij.2))
    (fun r ω' ↦ inmaTrialAt Z (s - ij.1, t - ij.2) r (ij.1 - k) (ij.2 - l) ω') ω
  let W : ℤ × ℤ → Ω → ℕ × ℕ := fun ij ω ↦ (U ij ω, V ij ω)
  have hW_meas (ij : ℤ × ℤ) : AEMeasurable (W ij) P := by
    let p₀ : ℤ × ℤ := (s - ij.1, t - ij.2)
    exact (AEMeasurable.thinSum (h.hasLaw_innov p₀).aemeasurable fun _ hr ↦
        (h.hasLaw_inmaTrialAt p₀ hr ij.1 ij.2).aemeasurable).prodMk
      (AEMeasurable.thinSum (h.hasLaw_innov p₀).aemeasurable fun _ hr ↦
        (h.hasLaw_inmaTrialAt p₀ hr (ij.1 - k) (ij.2 - l)).aemeasurable)
  let sum₁ : (R₁ → ℕ × ℕ) → ℕ := fun f ↦ ∑ x : R₁, (f x).1
  let sum₂ : (R₂ → ℕ × ℕ) → ℕ := fun f ↦ ∑ x : R₂, (f x).2
  have hm₁ : Measurable sum₁ :=
    Finset.measurable_sum Finset.univ fun x _ ↦ measurable_fst.comp (measurable_pi_apply x)
  have hm₂ : Measurable sum₂ :=
    Finset.measurable_sum Finset.univ fun x _ ↦ measurable_snd.comp (measurable_pi_apply x)
  have hind_sum :=
    ((iIndepFun_lagSitePair h s t k l).indepFun_finset₀ R₁ R₂ hDisj hW_meas).comp hm₁ hm₂
  have hsum₁ : (sum₁ ∘ fun ω (x : R₁) ↦ W x ω) = inmaField ε Z (s, t) := by
    ext ω; simp only [sum₁, Function.comp_apply, W]
    rw [Finset.sum_coe_sort R₁ (fun ij ↦ U ij ω),
      inmaField_eq_sum_box Finset.Subset.rfl (s, t) ω]
  have hsum₂ : (sum₂ ∘ fun ω (x : R₂) ↦ W x ω) = inmaField ε Z (s - k, t - l) := by
    ext ω; simp only [sum₂, Function.comp_apply, W]
    rw [Finset.sum_coe_sort R₂ (fun ij ↦ V ij ω),
      inmaField_lag_eq_sum_shift_box s t k l Finset.Subset.rfl ω]
  rwa [hsum₁, hsum₂] at hind_sum

/-- Outside the moving-average window (`q₁ < |k|` or `q₂ < |l|`), the bivariate PGF factors into
the product of the marginal PGFs. -/
theorem IsINMARandomField.bivariatePGF_inmaField_of_lt_natAbs (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) (hLag : q₁ < k.natAbs ∨ q₂ < l.natAbs) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
      TauCeti.Probability.pgf (inmaField ε Z (s, t)) P u₁ *
        TauCeti.Probability.pgf (inmaField ε Z (s - k, t - l)) P u₂ := by
  have hind := (h.indepFun_inmaField_of_lt_natAbs s t k l hLag).comp
    (Measurable.of_discrete (f := fun n : ℕ ↦ u₁ ^ n))
    (Measurable.of_discrete (f := fun n : ℕ ↦ u₂ ^ n))
  have hm₁ : AEStronglyMeasurable (fun ω ↦ u₁ ^ inmaField ε Z (s, t) ω) P :=
    (Measurable.of_discrete.comp_aemeasurable
      (h.aemeasurable_inmaField (s, t))).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun ω ↦ u₂ ^ inmaField ε Z (s - k, t - l) ω) P :=
    (Measurable.of_discrete.comp_aemeasurable
      (h.aemeasurable_inmaField (s - k, t - l))).aestronglyMeasurable
  simpa only [Function.comp_def, Pi.mul_apply, TauCeti.Probability.pgf_def] using
    hind.integral_mul_eq_mul_integral hm₁ hm₂

/-- Outside the moving-average window (`q₁ < |k|` or `q₂ < |l|`), the spatial autocovariance of a
square-integrable $\mathrm{INMA}(q_1, q_2)$ random field vanishes. -/
theorem IsINMARandomField.covariance_inmaField_eq_zero_of_lt_natAbs
    (h : IsINMARandomField P β ρ ζ ε Z) (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ)
    (s t k l : ℤ) (hLag : q₁ < k.natAbs ∨ q₂ < l.natAbs) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ),
        fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] = 0 := by
  have hind := (h.indepFun_inmaField_of_lt_natAbs s t k l hLag).comp
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
  exact hind.covariance_eq_zero (h.memLp_inmaField (s, t) hMem)
    (h.memLp_inmaField (s - k, t - l) hMem)

end SpatialDependence

end Papers.arxiv_2604_13779
