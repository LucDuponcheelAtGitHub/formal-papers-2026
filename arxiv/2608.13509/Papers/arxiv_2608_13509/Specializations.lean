module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509, https://arxiv.org/abs/2608.13509. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13509.Defs

import Papers.arxiv_2608_13509.GaloisAndRatModulus
import Papers.arxiv_2608_13509.MainTheorem

/-!
# Specializations to $k$-Free Ideals in Ray Classes, Class Groups, and Arithmetic Progressions

This module derives the specialized asymptotic formulas for $k$-free ideals ($r = 1$) in ray
classes modulo an arbitrary modulus $\mathfrak{m}$, in arithmetic progressions and positive
integers over $\mathbb{Q}$, in ordinary and narrow ideal class groups of number fields of degree
$d \ge 2$, and for unrestricted $k$-free integral ideals of number fields (`arXiv:2608.13509`).

To preserve exact axiom hygiene:
* The general-modulus ray-class asymptotics (`thm_kFree_rayClass_deg_two_sq`,
  `thm_kFree_rayClass_deg_two_ge_three`, `thm_kFree_rayClass_deg_ge_three`,
  `thm_kFree_rayClass_deg_one`, `thm_kFree_rayClass_rat`) and the classical formulas of
  Gegenbauer and Cohen--Robinson (`cor_gegenbauer`, `cor_cohen_robinson`,
  `rem_gegenbauer_rat_ideals`, `rem_gegenbauer_rat_dedekindZeta`) are derived from the
  Lang-exponent specialization `isBigO_relKFreeRayClassTupleCount_inv_finrank` ($\delta = 1/d$),
  and therefore depend strictly on standard Lean axioms.
* The improved error-term specializations for the ordinary ideal class group $\mathrm{Cl}_K$
  (`thm_kFree_classGroup` and its six explicit regime theorems), the narrow ideal class group
  $\mathrm{Cl}_K^+$ (`thm_kFree_narrowClassGroup` and its six explicit regime theorems), and the
  number-field Gegenbauer formula (`cor_gegenbauer_numberField` and its six explicit regime
  corollaries) are derived from `thm_main_theorem` with Landau's exponent
  $\delta_d(\mathfrak{m}) = 2 / (d + 1)$, invoking the Landau--Narkiewicz theorem
  `PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub` under standard Lean
  axioms.

## Main declarations

* `tupleMainTermCoeff_one`: simplification of `tupleMainTermCoeff 𝔪 k 1` to
  $\rho_K^{\mathfrak{m}} \zeta_K(k)^{-1} \prod_{\mathfrak{p} \mid \mathfrak{m}_0}
  (1 - \mathbf{N}(\mathfrak{p})^{-k})^{-1}$.
* `thm_kFree_rayClass_deg_two_sq`, `thm_kFree_rayClass_deg_two_ge_three`,
  `thm_kFree_rayClass_deg_ge_three`, `thm_kFree_rayClass_deg_one`, `thm_kFree_rayClass_rat`:
  asymptotic distribution of $k$-free integral ideals in a ray class modulo $\mathfrak{m}$ across
  all degree and exponent regimes, proved under standard Lean axioms.
* `cor_gegenbauer`, `cor_cohen_robinson`, `rem_gegenbauer_rat_ideals`,
  `rem_gegenbauer_rat_dedekindZeta`: Gegenbauer's formula for $k$-free positive integers and
  integral ideals of $\mathbb{Q}$ and the Cohen--Robinson formula for $k$-free integers in
  coprime arithmetic progressions, proved under standard Lean axioms.
* `classGroupErrorRate`, `classGroupErrorRate_def`, and six regime evaluation lemmas: the
  six-regime Landau error-rate function for $r = 1$ and $\delta = 2 / (d + 1)$ when $d \ge 2$ and
  $k \ge 2$.
* `thm_kFree_classGroup`, `thm_kFree_narrowClassGroup`, and their twelve explicit regime
  specializations: improved asymptotic formulas for $k$-free ideals in ordinary ideal classes
  $\mathfrak{C} \in \mathrm{Cl}_K$ and narrow ideal classes $\mathfrak{C}^+ \in \mathrm{Cl}_K^+$.
* `cor_gegenbauer_numberField` and its six explicit regime specializations: the number-field
  analogue of Gegenbauer's formula obtained by summing over $\mathrm{Cl}_K$.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`):
  * Section 1.2, Theorem 1.4 (`\label{thm:k-free-ideals-in-ray-classes}`,
    `\label{eqn:k-free-ideals-ray-class-asymptotic}`, lines 496--557) & Section 3.2.1
    (lines 2253--2307): `tupleMainTermCoeff_one`, `thm_kFree_rayClass_deg_two_sq`,
    `thm_kFree_rayClass_deg_two_ge_three`, `thm_kFree_rayClass_deg_ge_three`,
    `thm_kFree_rayClass_deg_one`, `thm_kFree_rayClass_rat`.
  * Section 1.2, Corollary 1.5 (`\label{cor:gegenbauer-cohen-robinson}`, lines 572--593) &
    Section 3.2.2 (lines 2309--2358): `cor_gegenbauer`, `cor_cohen_robinson`.
  * Section 1.2, Theorem 1.6 (`\label{thm:k-free-ideals-class-and-narrow-class-groups}`,
    lines 603--692) & Section 3.2.3 (lines 2360--2445): `classGroupErrorRate`,
    `thm_kFree_classGroup`, `thm_kFree_classGroup_deg_two_sq`,
    `thm_kFree_classGroup_deg_two_cube`, `thm_kFree_classGroup_deg_two_ge_four`,
    `thm_kFree_classGroup_deg_three_sq`, `thm_kFree_classGroup_deg_three_ge_three`,
    `thm_kFree_classGroup_deg_ge_four`, `thm_kFree_narrowClassGroup`,
    `thm_kFree_narrowClassGroup_deg_two_sq`, `thm_kFree_narrowClassGroup_deg_two_cube`,
    `thm_kFree_narrowClassGroup_deg_two_ge_four`, `thm_kFree_narrowClassGroup_deg_three_sq`,
    `thm_kFree_narrowClassGroup_deg_three_ge_three`, `thm_kFree_narrowClassGroup_deg_ge_four`.
  * Section 1.2, Corollary 1.7 (`\label{cor:gegenbauer-number-field}`, lines 700--735) &
    Section 3.2.4 (lines 2446--2463): `cor_gegenbauer_numberField`,
    `cor_gegenbauer_numberField_deg_two_sq`, `cor_gegenbauer_numberField_deg_two_cube`,
    `cor_gegenbauer_numberField_deg_two_ge_four`, `cor_gegenbauer_numberField_deg_three_sq`,
    `cor_gegenbauer_numberField_deg_three_ge_three`, `cor_gegenbauer_numberField_deg_ge_four`.
  * Section 1.2, compatibility with $K = \mathbb{Q}$ (commented remark after Corollary 1.7,
    lines 741--746): `rem_gegenbauer_rat_ideals`, `rem_gegenbauer_rat_dedekindZeta`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Asymptotics Filter IsDedekindDomain NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

private theorem isBigO_congr_forall {f₁ f₂ g₁ g₂ : ℝ → ℝ} (h : f₁ =O[atTop] g₁)
    (hf : ∀ X, f₁ X = f₂ X) (hg : ∀ X, g₁ X = g₂ X) : f₂ =O[atTop] g₂ :=
  h.congr' (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hg)

/-! ### 1. Main-Term Specialization at $r = 1$ and Ray-Class Asymptotics ($\delta = 1/d$) -/

/-- For $r = 1$, `tupleMainTermCoeff 𝔪 k 1` simplifies to
$\rho_K^{\mathfrak{m}} / \zeta_K(k) \cdot \prod_{\mathfrak{p} \mid \mathfrak{m}_0}
(1 - \mathbf{N}(\mathfrak{p})^{-k})^{-1}$. -/
@[simp]
theorem tupleMainTermCoeff_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (k : ℕ) :
    tupleMainTermCoeff 𝔪 k 1 =
      rayResidue 𝔪 / dedekindZetaReal K k * eulerFactorModulus 𝔪 k := by
  rw [tupleMainTermCoeff_def, pow_one, Nat.cast_one, one_mul]

private theorem isBigO_kFreeRayClassCount_inv_finrank {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k : ℕ} (hk : 2 ≤ k) (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) -
      rayResidue 𝔪 / dedekindZetaReal K k * eulerFactorModulus 𝔪 k * X)
      =O[atTop] tupleErrorRateOfDelta ((Module.finrank ℚ K : ℝ)⁻¹) k 1 := by
  refine isBigO_congr_forall (isBigO_relKFreeRayClassTupleCount_inv_finrank 𝔪 (by omega : 1 ≤ k)
    le_rfl (by omega : 1 < k * 1) (fun _ : Fin 1 ↦ 𝔄)) (fun X ↦ ?_) (fun _ ↦ rfl)
  rw [relKFreeRayClassTupleCount_one, tupleMainTermCoeff_one, pow_one]

/-- Asymptotic formula for squarefree ($k = 2$) integral ideals in a ray class modulo
$\mathfrak{m}$ over a quadratic number field ($[K : \mathbb{Q}] = 2$), with critical error term
$O(X^{1/2} \log X)$, proved under standard Lean axioms. -/
theorem thm_kFree_rayClass_deg_two_sq {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (hd : Module.finrank ℚ K = 2) (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 2 X 𝔄 : ℝ) -
      rayResidue 𝔪 / dedekindZetaReal K 2 * eulerFactorModulus 𝔪 2 * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X := by
  have hreg : ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ)⁻¹) = 1 := by
    rw [hd]; norm_num
  have hexp : ((1 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ)⁻¹ = (1 : ℝ) / 2 := by rw [hd]; norm_num
  refine isBigO_congr_forall (isBigO_kFreeRayClassCount_inv_finrank 𝔪 (le_refl 2) 𝔄)
    (fun _ ↦ by norm_num) fun X ↦ ?_
  rw [tupleErrorRateOfDelta_of_eq_one hreg, hexp]

/-- Asymptotic formula for $k$-free ($k \ge 3$) integral ideals in a ray class modulo
$\mathfrak{m}$ over a quadratic number field ($[K : \mathbb{Q}] = 2$), with supercritical error
term $O(X^{1/2})$, proved under standard Lean axioms. -/
theorem thm_kFree_rayClass_deg_two_ge_three {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 3 ≤ k)
    (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) -
      rayResidue 𝔪 / dedekindZetaReal K k * eulerFactorModulus 𝔪 k * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hreg : 1 < (k : ℝ) * (((1 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ)⁻¹) := by
    rw [hd]; norm_num; linarith
  have hexp : ((1 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ)⁻¹ = (1 : ℝ) / 2 := by rw [hd]; norm_num
  refine isBigO_congr_forall (isBigO_kFreeRayClassCount_inv_finrank 𝔪 (by omega) 𝔄)
    (fun _ ↦ rfl) fun X ↦ ?_
  rw [tupleErrorRateOfDelta_of_gt_one hreg, hexp]

/-- Asymptotic formula for $k$-free ($k \ge 2$) integral ideals in a ray class modulo
$\mathfrak{m}$ over a number field of degree $[K : \mathbb{Q}] \ge 3$, with supercritical error
term $O(X^{1 - 1/d})$, proved under standard Lean axioms. -/
theorem thm_kFree_rayClass_deg_ge_three {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (hd : 3 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k)
    (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) -
      rayResidue 𝔪 / dedekindZetaReal K k * eulerFactorModulus 𝔪 k * X)
      =O[atTop] fun X : ℝ ↦ X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hd' : (3 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv : (Module.finrank ℚ K : ℝ)⁻¹ ≤ (1 : ℝ) / 3 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
  have hreg : 1 < (k : ℝ) * (((1 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ)⁻¹) := by
    rw [Nat.cast_one]; nlinarith
  refine isBigO_congr_forall (isBigO_kFreeRayClassCount_inv_finrank 𝔪 hk 𝔄)
    (fun _ ↦ rfl) fun X ↦ ?_
  rw [tupleErrorRateOfDelta_of_gt_one hreg, Nat.cast_one]

/-- Asymptotic formula for $k$-free ($k \ge 2$) integral ideals in a ray class modulo
$\mathfrak{m}$ over a number field of degree $[K : \mathbb{Q}] = 1$, with subcritical error term
$O(X^{1/k})$, proved under standard Lean axioms. -/
theorem thm_kFree_rayClass_deg_one {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (hd : Module.finrank ℚ K = 1) {k : ℕ} (hk : 2 ≤ k)
    (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) -
      rayResidue 𝔪 / dedekindZetaReal K k * eulerFactorModulus 𝔪 k * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) := by
  have hreg : (k : ℝ) * (((1 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ)⁻¹) < 1 := by rw [hd]; norm_num
  refine isBigO_congr_forall (isBigO_kFreeRayClassCount_inv_finrank 𝔪 hk 𝔄)
    (fun _ ↦ rfl) fun X ↦ ?_
  rw [tupleErrorRateOfDelta_of_lt_one hreg, one_div]

/-- Specialization of the general ray-class $k$-free ideal asymptotic formula to $K = \mathbb{Q}$
for any modulus $\mathfrak{m}$ of $\mathbb{Q}$ and any $k \ge 2$, with error term $O(X^{1/k})$,
proved under standard Lean axioms. -/
theorem thm_kFree_rayClass_rat (𝔪 : Modulus ℚ) {k : ℕ} (hk : 2 ≤ k) (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) -
      rayResidue 𝔪 / dedekindZetaReal ℚ k * eulerFactorModulus 𝔪 k * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) :=
  thm_kFree_rayClass_deg_one 𝔪 (Module.finrank_self ℚ) hk 𝔄

/-! ### 2. Classical Gegenbauer and Cohen--Robinson Formulas over $\mathbb{Q}$ -/

/-- The Cohen--Robinson asymptotic formula for $k$-free positive integers ($k \ge 2$) in a coprime
arithmetic progression $n \equiv a \pmod{q}$ ($q \ge 1$, $\gcd(a, q) = 1$), derived by
specializing `thm_kFree_rayClass_rat` to $\mathfrak{m} = (q) \cdot \infty$ under standard Lean
axioms. -/
theorem cor_cohen_robinson {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) {a : ℤ}
    (hcop : IsCoprime a (q : ℤ)) :
    (fun X : ℝ ↦
      (kFreeArithProgCount k q a X : ℝ) -
        ((q : ℝ) * (riemannZeta (k : ℂ)).re)⁻¹ *
          (∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ k)⁻¹)⁻¹) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  refine isBigO_congr_forall
    (thm_kFree_rayClass_rat (ratModulus q hq0) hk (ratArithProgRayClass q hq a hcop))
    (fun X ↦ ?_) (fun _ ↦ rfl)
  rw [← kFreeArithProgCount_eq_kFreeRayClassCount q hq a hcop k X, rayResidue_ratModulus hq0,
    dedekindZetaReal_rat hk1, Complex.ofReal_natCast, eulerFactorModulus_ratModulus hq0,
    div_eq_mul_inv, mul_comm (q : ℝ)⁻¹, ← mul_inv_rev]
  congr 3
  exact Finset.prod_congr rfl fun p _ ↦ by rw [Real.rpow_natCast]

private theorem kFreeArithProgCount_one (k : ℕ) (X : ℝ) :
    kFreeArithProgCount k 1 1 X = kFreeIntCount k X := by
  rw [kFreeArithProgCount_def, kFreeIntCount_def]
  congr 1; ext n; simp [Int.modEq_one]

/-- Gegenbauer's classical asymptotic formula for the number of $k$-free positive integers
$n \le X$ ($k \ge 2$): $Q(X) = \zeta(k)^{-1} X + O(X^{1/k})$, proved under standard Lean
axioms. -/
theorem cor_gegenbauer {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (kFreeIntCount k X : ℝ) - ((riemannZeta (k : ℂ)).re)⁻¹ * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) := by
  have hcop : IsCoprime (1 : ℤ) ((1 : ℕ) : ℤ) := by simpa using isCoprime_one_left
  refine isBigO_congr_forall (cor_cohen_robinson hk le_rfl hcop) (fun X ↦ ?_) (fun _ ↦ rfl)
  rw [kFreeArithProgCount_one, Nat.primeFactors_one, Finset.prod_empty, mul_one, Nat.cast_one,
    one_mul]

/-- Gegenbauer's asymptotic formula stated for $k$-free integral ideals of
$\mathcal{O}_{\mathbb{Q}}$ ($k \ge 2$): $Q_{\mathbb{Q}}^k(X) = \zeta(k)^{-1} X + O(X^{1/k})$,
proved under standard Lean axioms. -/
theorem rem_gegenbauer_rat_ideals {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (kFreeIdealCount ℚ k X : ℝ) - ((riemannZeta (k : ℂ)).re)⁻¹ * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) :=
  isBigO_congr_forall (cor_gegenbauer hk)
    (fun X ↦ by rw [kFreeIntCount_eq_kFreeIdealCount_rat]) (fun _ ↦ rfl)

/-- Compatibility of the number-field Gegenbauer main term
$\rho_{\mathbb{Q}} / \zeta_{\mathbb{Q}}(k)$ at $K = \mathbb{Q}$ ($\rho_{\mathbb{Q}} = 1$,
$\zeta_{\mathbb{Q}} = \zeta$) with error term $O(X^{1/k})$ for $k \ge 2$, proved under standard
Lean axioms. -/
theorem rem_gegenbauer_rat_dedekindZeta {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (kFreeIdealCount ℚ k X : ℝ) -
      NumberField.dedekindZeta_residue ℚ / dedekindZetaReal ℚ k * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  refine isBigO_congr_forall (rem_gegenbauer_rat_ideals hk) (fun X ↦ ?_) (fun _ ↦ rfl)
  rw [dedekindZeta_residue_rat, dedekindZetaReal_rat hk1, Complex.ofReal_natCast, one_div]

/-! ### 3. Landau Error-Rate Function for Ordinary and Narrow Class Groups -/

/-- The six-regime asymptotic error-rate function for $k$-free ideals ($r = 1$) in ordinary and
narrow ideal class groups of a number field $K$ of degree $d = [K : \mathbb{Q}] \ge 2$,
corresponding to Landau's ideal-counting exponent $\delta_d(\mathfrak{m}) = 2 / (d + 1)$. -/
noncomputable def classGroupErrorRate (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ) : ℝ :=
  if Module.finrank ℚ K = 2 then
    if k = 2 then X ^ ((1 : ℝ) / 2)
    else if k = 3 then X ^ ((1 : ℝ) / 3) * Real.log X
    else X ^ ((1 : ℝ) / 3)
  else if Module.finrank ℚ K = 3 then
    if k = 2 then X ^ ((1 : ℝ) / 2) * Real.log X
    else X ^ ((1 : ℝ) / 2)
  else X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1))

/-- Defining equation for `classGroupErrorRate`. -/
theorem classGroupErrorRate_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ) :
    classGroupErrorRate K k X =
      if Module.finrank ℚ K = 2 then
        if k = 2 then X ^ ((1 : ℝ) / 2)
        else if k = 3 then X ^ ((1 : ℝ) / 3) * Real.log X
        else X ^ ((1 : ℝ) / 3)
      else if Module.finrank ℚ K = 3 then
        if k = 2 then X ^ ((1 : ℝ) / 2) * Real.log X
        else X ^ ((1 : ℝ) / 2)
      else X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  rw [classGroupErrorRate]

/-- Evaluation of `classGroupErrorRate` when $[K : \mathbb{Q}] = 2$ and $k = 2$. -/
theorem classGroupErrorRate_deg_two_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (X : ℝ) :
    classGroupErrorRate K 2 X = X ^ ((1 : ℝ) / 2) := by
  rw [classGroupErrorRate_def, hd]; simp

/-- Evaluation of `classGroupErrorRate` when $[K : \mathbb{Q}] = 2$ and $k = 3$. -/
theorem classGroupErrorRate_deg_two_cube {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (X : ℝ) :
    classGroupErrorRate K 3 X = X ^ ((1 : ℝ) / 3) * Real.log X := by
  rw [classGroupErrorRate_def, hd]; simp

/-- Evaluation of `classGroupErrorRate` when $[K : \mathbb{Q}] = 2$ and $k \ge 4$. -/
theorem classGroupErrorRate_deg_two_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 4 ≤ k) (X : ℝ) :
    classGroupErrorRate K k X = X ^ ((1 : ℝ) / 3) := by
  rw [classGroupErrorRate_def, hd]; simp [show k ≠ 2 by omega, show k ≠ 3 by omega]

/-- Evaluation of `classGroupErrorRate` when $[K : \mathbb{Q}] = 3$ and $k = 2$. -/
theorem classGroupErrorRate_deg_three_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) (X : ℝ) :
    classGroupErrorRate K 2 X = X ^ ((1 : ℝ) / 2) * Real.log X := by
  rw [classGroupErrorRate_def, hd]; simp

/-- Evaluation of `classGroupErrorRate` when $[K : \mathbb{Q}] = 3$ and $k \ge 3$. -/
theorem classGroupErrorRate_deg_three_ge_three {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) {k : ℕ} (hk : 3 ≤ k) (X : ℝ) :
    classGroupErrorRate K k X = X ^ ((1 : ℝ) / 2) := by
  rw [classGroupErrorRate_def, hd]; simp [show k ≠ 2 by omega]

/-- Evaluation of `classGroupErrorRate` when $[K : \mathbb{Q}] \ge 4$. -/
theorem classGroupErrorRate_deg_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : 4 ≤ Module.finrank ℚ K) (k : ℕ) (X : ℝ) :
    classGroupErrorRate K k X = X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  rw [classGroupErrorRate_def]
  simp [show Module.finrank ℚ K ≠ 2 by omega, show Module.finrank ℚ K ≠ 3 by omega]

private theorem tupleErrorRate_eq_classGroupErrorRate {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (hδ : deltaModulus 𝔪 = 2 / ((Module.finrank ℚ K : ℝ) + 1))
    (hd : 2 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) (X : ℝ) :
    tupleErrorRate 𝔪 k 1 X = classGroupErrorRate K k X := by
  rw [tupleErrorRate_eq_tupleErrorRateOfDelta, hδ]
  by_cases hd2 : Module.finrank ℚ K = 2
  · have hexp : ((1 : ℕ) : ℝ) - 2 / ((Module.finrank ℚ K : ℝ) + 1) = (1 : ℝ) / 3 := by
      rw [hd2]; norm_num
    by_cases hk2 : k = 2
    · subst hk2
      rw [classGroupErrorRate_deg_two_sq hd2,
        tupleErrorRateOfDelta_of_lt_one (by rw [hd2]; norm_num)]
      norm_num
    · by_cases hk3 : k = 3
      · subst hk3
        rw [classGroupErrorRate_deg_two_cube hd2,
          tupleErrorRateOfDelta_of_eq_one (by rw [hd2]; norm_num), hexp]
      · have hk4 : 4 ≤ k := by omega
        have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        rw [classGroupErrorRate_deg_two_ge_four hd2 hk4,
          tupleErrorRateOfDelta_of_gt_one (by rw [hd2]; norm_num; linarith), hexp]
  · by_cases hd3 : Module.finrank ℚ K = 3
    · have hexp : ((1 : ℕ) : ℝ) - 2 / ((Module.finrank ℚ K : ℝ) + 1) = (1 : ℝ) / 2 := by
        rw [hd3]; norm_num
      by_cases hk2 : k = 2
      · subst hk2
        rw [classGroupErrorRate_deg_three_sq hd3,
          tupleErrorRateOfDelta_of_eq_one (by rw [hd3]; norm_num), hexp]
      · have hk3 : 3 ≤ k := by omega
        have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        rw [classGroupErrorRate_deg_three_ge_three hd3 hk3,
          tupleErrorRateOfDelta_of_gt_one (by rw [hd3]; norm_num; linarith), hexp]
    · have hd4 : 4 ≤ Module.finrank ℚ K := by omega
      have hd4' : (4 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd4
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hdiv : 2 / ((Module.finrank ℚ K : ℝ) + 1) ≤ (2 : ℝ) / 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hgt : 1 < (k : ℝ) * (((1 : ℕ) : ℝ) - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
        rw [Nat.cast_one]; nlinarith
      rw [classGroupErrorRate_deg_ge_four hd4, tupleErrorRateOfDelta_of_gt_one hgt, Nat.cast_one]

/-! ### 4. $k$-Free Ideals in Ordinary Ideal Class Groups ($\mathrm{Cl}_K$) -/

/-- Unified asymptotic formula for $k$-free ($k \ge 2$) integral ideals in a fixed ordinary ideal
class $\mathfrak{C} \in \mathrm{Cl}_K$ of a number field $K$ of degree $[K : \mathbb{Q}] \ge 2$:
$Q_K^k(X; \mathfrak{C}) = \frac{\rho_K}{h_K \zeta_K(k)} X + O(E_{K,k}(X))$. -/
theorem thm_kFree_classGroup {K : Type*} [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] classGroupErrorRate K k := by
  refine isBigO_congr_forall
    (thm_main_theorem (Modulus.one K) (by omega : 1 ≤ k) le_rfl (by omega : 1 < k * 1)
      (fun _ : Fin 1 ↦ oneEquivClassGroup.symm ℭ))
    (fun X ↦ ?_) (tupleErrorRate_eq_classGroupErrorRate (deltaModulus_one K) hd hk)
  rw [relKFreeRayClassTupleCount_one, ← kFreeClassCount_eq_kFreeRayClassCount_one,
    tupleMainTermCoeff_one, rayResidue_one, eulerFactorModulus_one, mul_one, pow_one, div_div]

/-- Squarefree ($k = 2$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ for $[K : \mathbb{Q}] = 2$, with error term $O(X^{1/2})$. -/
theorem thm_kFree_classGroup_deg_two_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K 2 X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K 2) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall (thm_kFree_classGroup (by omega) (le_refl 2) ℭ)
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_two_sq hd)

/-- Cubefree ($k = 3$) integral ideals in an ordinary ideal class $\mathfrak{C} \in \mathrm{Cl}_K$
for $[K : \mathbb{Q}] = 2$, with error term $O(X^{1/3} \log X)$. -/
theorem thm_kFree_classGroup_deg_two_cube {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K 3 X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K 3) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 3) * Real.log X :=
  isBigO_congr_forall (thm_kFree_classGroup (by omega) (by omega : 2 ≤ 3) ℭ)
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_two_cube hd)

/-- $k$-free ($k \ge 4$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ for $[K : \mathbb{Q}] = 2$, with error term $O(X^{1/3})$. -/
theorem thm_kFree_classGroup_deg_two_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 4 ≤ k) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 3) :=
  isBigO_congr_forall (thm_kFree_classGroup (by omega) (by omega) ℭ) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_two_ge_four hd hk)

/-- Squarefree ($k = 2$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ for $[K : \mathbb{Q}] = 3$, with error term
$O(X^{1/2} \log X)$. -/
theorem thm_kFree_classGroup_deg_three_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K 2 X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K 2) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  isBigO_congr_forall (thm_kFree_classGroup (by omega) (le_refl 2) ℭ)
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_three_sq hd)

/-- $k$-free ($k \ge 3$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ for $[K : \mathbb{Q}] = 3$, with error term $O(X^{1/2})$. -/
theorem thm_kFree_classGroup_deg_three_ge_three {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) {k : ℕ} (hk : 3 ≤ k) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall (thm_kFree_classGroup (by omega) (by omega) ℭ) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_three_ge_three hd hk)

/-- $k$-free ($k \ge 2$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ for $[K : \mathbb{Q}] \ge 4$, with error term
$O(X^{1 - 2/(d + 1)})$. -/
theorem thm_kFree_classGroup_deg_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : 4 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦ (kFreeClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((NumberField.classNumber K : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] fun X : ℝ ↦ X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) :=
  isBigO_congr_forall (thm_kFree_classGroup (by omega) hk ℭ) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_ge_four hd k)

/-! ### 5. $k$-Free Ideals in Narrow Ideal Class Groups ($\mathrm{Cl}_K^+$) -/

/-- Unified asymptotic formula for $k$-free ($k \ge 2$) integral ideals in a fixed narrow ideal
class $\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ of a number field $K$ of degree
$[K : \mathbb{Q}] \ge 2$:
$Q_K^k(X; \mathfrak{C}^+) = \frac{\rho_K}{h_K^+ \zeta_K(k)} X + O(E_{K,k}(X))$. -/
theorem thm_kFree_narrowClassGroup {K : Type*} [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] classGroupErrorRate K k := by
  refine isBigO_congr_forall
    (thm_main_theorem (narrowModulus K) (by omega : 1 ≤ k) le_rfl (by omega : 1 < k * 1)
      (fun _ : Fin 1 ↦ narrowEquivNarrowClassGroup.symm ℭ))
    (fun X ↦ ?_) (tupleErrorRate_eq_classGroupErrorRate (deltaModulus_narrowModulus K) hd hk)
  rw [relKFreeRayClassTupleCount_one, ← kFreeNarrowClassCount_eq_kFreeRayClassCount_narrowModulus,
    tupleMainTermCoeff_one, rayResidue_narrowModulus, eulerFactorModulus_narrowModulus, mul_one,
    pow_one, div_div]

/-- Squarefree ($k = 2$) integral ideals in a narrow ideal class
$\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ for $[K : \mathbb{Q}] = 2$, with error term $O(X^{1/2})$. -/
theorem thm_kFree_narrowClassGroup_deg_two_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K 2 X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K 2) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall (thm_kFree_narrowClassGroup (by omega) (le_refl 2) ℭ)
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_two_sq hd)

/-- Cubefree ($k = 3$) integral ideals in a narrow ideal class
$\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ for $[K : \mathbb{Q}] = 2$, with error term
$O(X^{1/3} \log X)$. -/
theorem thm_kFree_narrowClassGroup_deg_two_cube {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K 3 X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K 3) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 3) * Real.log X :=
  isBigO_congr_forall (thm_kFree_narrowClassGroup (by omega) (by omega : 2 ≤ 3) ℭ)
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_two_cube hd)

/-- $k$-free ($k \ge 4$) integral ideals in a narrow ideal class
$\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ for $[K : \mathbb{Q}] = 2$, with error term $O(X^{1/3})$. -/
theorem thm_kFree_narrowClassGroup_deg_two_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 4 ≤ k) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 3) :=
  isBigO_congr_forall (thm_kFree_narrowClassGroup (by omega) (by omega) ℭ) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_two_ge_four hd hk)

/-- Squarefree ($k = 2$) integral ideals in a narrow ideal class
$\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ for $[K : \mathbb{Q}] = 3$, with error term
$O(X^{1/2} \log X)$. -/
theorem thm_kFree_narrowClassGroup_deg_three_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K 2 X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K 2) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  isBigO_congr_forall (thm_kFree_narrowClassGroup (by omega) (le_refl 2) ℭ)
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_three_sq hd)

/-- $k$-free ($k \ge 3$) integral ideals in a narrow ideal class
$\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ for $[K : \mathbb{Q}] = 3$, with error term $O(X^{1/2})$. -/
theorem thm_kFree_narrowClassGroup_deg_three_ge_three {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) {k : ℕ} (hk : 3 ≤ k) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall (thm_kFree_narrowClassGroup (by omega) (by omega) ℭ) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_three_ge_three hd hk)

/-- $k$-free ($k \ge 2$) integral ideals in a narrow ideal class
$\mathfrak{C}^+ \in \mathrm{Cl}_K^+$ for $[K : \mathbb{Q}] \ge 4$, with error term
$O(X^{1 - 2/(d + 1)})$. -/
theorem thm_kFree_narrowClassGroup_deg_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : 4 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) (ℭ : NarrowClassGroup K) :
    (fun X : ℝ ↦ (kFreeNarrowClassCount K k X ℭ : ℝ) - NumberField.dedekindZeta_residue K /
      ((Nat.card (NarrowClassGroup K) : ℝ) * dedekindZetaReal K k) * X)
      =O[atTop] fun X : ℝ ↦ X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) :=
  isBigO_congr_forall (thm_kFree_narrowClassGroup (by omega) hk ℭ) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_ge_four hd k)

/-! ### 6. Number-Field Analogue of Gegenbauer's Formula -/

/-- Number-field analogue of Gegenbauer's asymptotic formula for unrestricted $k$-free ($k \ge 2$)
integral ideals of $\mathcal{O}_K$ for $[K : \mathbb{Q}] \ge 2$, derived by summing
`thm_kFree_classGroup` over the $h_K$ ordinary ideal classes in $\mathrm{Cl}_K$:
$Q_K^k(X) = \frac{\rho_K}{\zeta_K(k)} X + O(E_{K,k}(X))$. -/
theorem cor_gegenbauer_numberField {K : Type*} [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (kFreeIdealCount K k X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K k * X)
      =O[atTop] classGroupErrorRate K k := by
  have hh_pos : (0 : ℝ) < NumberField.classNumber K :=
    Nat.cast_pos.mpr (rayClassNumber_one K ▸ rayClassNumber_pos (Modulus.one K))
  have hh_card : Fintype.card (ClassGroup (𝓞 K)) = NumberField.classNumber K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr oneEquivClassGroup.toEquiv,
      ← rayClassNumber_def, rayClassNumber_one]
  refine isBigO_congr_forall (IsBigO.fun_sum (s := Finset.univ) fun ℭ _ ↦
    thm_kFree_classGroup hd hk ℭ) (fun X ↦ ?_) (fun _ ↦ rfl)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_kFreeClassCount K k X, Finset.sum_const,
    Finset.card_univ, hh_card, nsmul_eq_mul]
  congr 1
  have hh_ne : (NumberField.classNumber K : ℝ) ≠ 0 := hh_pos.ne'
  field_simp [hh_ne]

/-- Number-field Gegenbauer formula for squarefree ($k = 2$) integral ideals when
$[K : \mathbb{Q}] = 2$, with error term $O(X^{1/2})$. -/
theorem cor_gegenbauer_numberField_deg_two_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    (fun X : ℝ ↦ (kFreeIdealCount K 2 X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K 2 * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall (cor_gegenbauer_numberField (by omega) (le_refl 2))
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_two_sq hd)

/-- Number-field Gegenbauer formula for cubefree ($k = 3$) integral ideals when
$[K : \mathbb{Q}] = 2$, with error term $O(X^{1/3} \log X)$. -/
theorem cor_gegenbauer_numberField_deg_two_cube {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    (fun X : ℝ ↦ (kFreeIdealCount K 3 X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K 3 * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 3) * Real.log X :=
  isBigO_congr_forall (cor_gegenbauer_numberField (by omega) (by omega : 2 ≤ 3))
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_two_cube hd)

/-- Number-field Gegenbauer formula for $k$-free ($k \ge 4$) integral ideals when
$[K : \mathbb{Q}] = 2$, with error term $O(X^{1/3})$. -/
theorem cor_gegenbauer_numberField_deg_two_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 4 ≤ k) :
    (fun X : ℝ ↦ (kFreeIdealCount K k X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K k * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 3) :=
  isBigO_congr_forall (cor_gegenbauer_numberField (by omega) (by omega)) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_two_ge_four hd hk)

/-- Number-field Gegenbauer formula for squarefree ($k = 2$) integral ideals when
$[K : \mathbb{Q}] = 3$, with error term $O(X^{1/2} \log X)$. -/
theorem cor_gegenbauer_numberField_deg_three_sq {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) :
    (fun X : ℝ ↦ (kFreeIdealCount K 2 X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K 2 * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  isBigO_congr_forall (cor_gegenbauer_numberField (by omega) (le_refl 2))
    (fun _ ↦ by norm_num) (classGroupErrorRate_deg_three_sq hd)

/-- Number-field Gegenbauer formula for $k$-free ($k \ge 3$) integral ideals when
$[K : \mathbb{Q}] = 3$, with error term $O(X^{1/2})$. -/
theorem cor_gegenbauer_numberField_deg_three_ge_three {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) {k : ℕ} (hk : 3 ≤ k) :
    (fun X : ℝ ↦ (kFreeIdealCount K k X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K k * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall (cor_gegenbauer_numberField (by omega) (by omega)) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_three_ge_three hd hk)

/-- Number-field Gegenbauer formula for $k$-free ($k \ge 2$) integral ideals when
$[K : \mathbb{Q}] \ge 4$, with error term $O(X^{1 - 2/(d + 1)})$. -/
theorem cor_gegenbauer_numberField_deg_ge_four {K : Type*} [Field K] [NumberField K]
    (hd : 4 ≤ Module.finrank ℚ K) {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (kFreeIdealCount K k X : ℝ) -
      NumberField.dedekindZeta_residue K / dedekindZetaReal K k * X)
      =O[atTop] fun X : ℝ ↦ X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) :=
  isBigO_congr_forall (cor_gegenbauer_numberField (by omega) hk) (fun _ ↦ rfl)
    (classGroupErrorRate_deg_ge_four hd k)

end Papers.arxiv_2608_13509

end
