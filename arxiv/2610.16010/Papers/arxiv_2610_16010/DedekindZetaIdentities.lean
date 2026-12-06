module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2610_16010.DedekindZetaZeros

import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HadamardProduct
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HadamardDeriv
import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# Completed Zeta Function, Hadamard Product, and Landau–Stark–Stechkin Identities

This module formalizes §2.1–§2.2 of Trudgian and Zuniga-Alterman (`arXiv:2610.16010v2`): the
paper's completed Dedekind zeta function $\Lambda_K(s)$ and entire function $\xi_K(s)$, the
conjugate-grouped Hadamard product and logarithmic derivative (Lemma 2.2), and the Landau–Stark
(Theorem 2.3) and Landau–Stark–Stechkin (Theorem 2.4) identities under standard Lean axioms.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §2.1 (`\label{Lambda}`, `\label{functional}`): `paperLambda`, `paperLambda_eq_of_one_lt_re`,
  `paperLambda_one_sub`.
* §2.2 (`\label{Hadamard}`, Lemma 2.2 `\label{Hadamard:grouped}` / `\label{pound}` /
  `\label{stone}`): `paperXi`, `paperXi_eq_grouped_tprod`, `logDeriv_paperXi_eq_grouped_tsum`,
  `deriv_logDeriv_paperXi_eq_grouped_tsum`.
* §2.2 Theorem 2.3 (`\label{Landau-Stark}`): `landau_stark`, `landau_stark_deriv`,
  `landau_stark_real`, `landau_stark_deriv_real`.
* §2.2 Theorem 2.4 (`\label{Landau-Stark-Stechkin-Derivative}`): `landau_stark_stechkin`,
  `landau_stark_stechkin_deriv`, `landau_stark_stechkin_real`, `landau_stark_stechkin_deriv_real`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.Hecke
  NumberField.InfinitePlace Set TauCeti TauCeti.LFunctions Topology
open scoped ComplexConjugate NumberField

namespace Papers.arxiv_2610_16010

/-! ### 3. Completed Zeta $\Lambda_K$, $\xi_K$, Functional Equation, and Lemma 2.2 -/

section HadamardGrouped


/-- The paper's completed Dedekind zeta function $\Lambda_K(s)$ (`\label{Lambda}`), differing from
`NumberField.Hecke.completedDedekindZeta K s` by $2^{-r_2}$. -/
def paperLambda (K : Type*) [Field K] [NumberField K]
    (s : ℂ) : ℂ := ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * completedDedekindZeta K s

/-- Definitional unfolding of `paperLambda`. -/
theorem paperLambda_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    paperLambda K s = ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * completedDedekindZeta K s := by rfl

/-- Explicit archimedean-factor formula (`\label{Lambda}`) for $\Lambda_K(s)$ on
$\mathrm{Re}\,s > 1$. -/
theorem paperLambda_eq_of_one_lt_re {K : Type*} [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    paperLambda K s =
      (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        (Complex.Gamma (s / 2) / (Real.pi : ℂ) ^ (s / 2)) ^ nrRealPlaces K *
        (Complex.Gamma s / ((2 : ℂ) * Real.pi) ^ s) ^ nrComplexPlaces K *
        dedekindZeta K s := by
  rw [paperLambda_def, completedDedekindZeta_eq_of_one_lt_re hs,
    show Gammaℝ s = Complex.Gamma (s / 2) / (Real.pi : ℂ) ^ (s / 2) by
      rw [Gammaℝ_def, show -s / 2 = -(s / 2) by ring, Complex.cpow_neg, mul_comm, ← div_eq_mul_inv],
    show Gammaℂ s = 2 * (Complex.Gamma s / ((2 : ℂ) * Real.pi) ^ s) by
      rw [Gammaℂ_def, Complex.cpow_neg, div_eq_mul_inv]; ring, mul_pow]
  field_simp [pow_ne_zero (nrComplexPlaces K) (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- Functional equation $\Lambda_K(1 - s) = \Lambda_K(s)$ (`\label{functional}`). -/
theorem paperLambda_one_sub {K : Type*} [Field K] [NumberField K] (s : ℂ) :
    paperLambda K (1 - s) = paperLambda K s := by
  rw [paperLambda_def, paperLambda_def, completedDedekindZeta_one_sub]

/-- The paper's entire completed function $\xi_K(s) = s(s - 1)\Lambda_K(s)$ (`\label{Hadamard}`). -/
def paperXi (K : Type*) [Field K] [NumberField K]
    (s : ℂ) : ℂ := (2 : ℂ) * ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * dedekindXi K s

/-- Definitional unfolding of `paperXi`. -/
theorem paperXi_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    paperXi K s = (2 : ℂ) * ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * dedekindXi K s := by rfl

variable {K}

private lemma paperXi_scale_ne_zero {K : Type*} [Field K] [NumberField K]
    : (2 : ℂ) * ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ ≠ 0 :=
  mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero))

/-- Factorization $\xi_K(s) = s(s - 1)\Lambda_K(s)$ away from $s = 0, 1$ (`\label{Hadamard}`). -/
theorem paperXi_eq_mul_paperLambda (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    paperXi K s = s * (s - 1) * paperLambda K s := by
  rw [paperXi_def, paperLambda_def, dedekindXi_eq_mul_completedDedekindZeta hs0 hs1]; ring

/-- `paperXi K` is entire. -/
theorem differentiable_paperXi {K : Type*} [Field K] [NumberField K]
    : Differentiable ℂ (paperXi K) := by
  rw [funext (paperXi_def K)]; exact differentiable_dedekindXi.const_mul _

/-- `paperXi K` has growth order at most $1$. -/
theorem orderLE_paperXi_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.OrderLE (paperXi K) 1 := by
  rw [funext (paperXi_def K)]; exact (orderLE_dedekindXi_one K).const_mul _

/-- Functional equation $\xi_K(1 - s) = \xi_K(s)$. -/
theorem paperXi_one_sub (K : Type*) [Field K] [NumberField K]
    (s : ℂ) : paperXi K (1 - s) = paperXi K s := by
  rw [paperXi_def, paperXi_def, dedekindXi_one_sub]

/-- Schwarz reflection $\xi_K(\bar{s}) = \overline{\xi_K(s)}$. -/
theorem paperXi_conj (K : Type*) [Field K] [NumberField K]
    (s : ℂ) : paperXi K (starRingEnd ℂ s) = starRingEnd ℂ (paperXi K s) := by
  rw [paperXi_def, paperXi_def, dedekindXi_conj, map_mul, map_mul, map_inv₀, map_pow, map_ofNat]

/-- Positivity and reality of $\xi_K(0)$. -/
theorem paperXi_zero_pos {K : Type*} [Field K] [NumberField K]
    : 0 < (paperXi K 0).re ∧ (paperXi K 0).im = 0 := by
  rw [show paperXi K 0 = ((2 * ((2 : ℝ) ^ nrComplexPlaces K)⁻¹ * zetaKernelConst K : ℝ) : ℂ) by
      rw [paperXi_def, dedekindXi_zero]; push_cast; rfl,
    Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (mul_pos zero_lt_two (inv_pos.mpr (pow_pos zero_lt_two _)))
    (zetaKernelConst_pos (K := K)), rfl⟩

/-- Nonvanishing of $\xi_K$ at $s = 0$. -/
theorem paperXi_zero_ne_zero (K : Type*) [Field K] [NumberField K] : paperXi K 0 ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [paperXi_zero_pos (K := K).1]

/-- Zeros of `paperXi K` coincide with `nontrivialZeros K`. -/
theorem paperXi_eq_zero_iff (K : Type*) [Field K] [NumberField K]
    {ρ : ℂ} : paperXi K ρ = 0 ↔ ρ ∈ nontrivialZeros K := by
  rw [paperXi_def, mul_eq_zero, or_iff_right paperXi_scale_ne_zero,
    mem_nontrivialZeros_iff_dedekindXi_eq_zero]

/-- Zero multiplicities of `paperXi K` coincide with `zeroMult K`. -/
theorem analyticOrderNatAt_paperXi (K : Type*) [Field K] [NumberField K]
    (ρ : ℂ) : analyticOrderNatAt (paperXi K) ρ = zeroMult K ρ := by
  rw [zeroMult_def, analyticOrderNatAt, analyticOrderNatAt]; congr 1
  rw [show paperXi K = (fun _ : ℂ ↦ (2 : ℂ) * ((2 : ℂ) ^ nrComplexPlaces K)⁻¹) * dedekindXi K from
    funext (paperXi_def K),
    analyticOrderAt_mul analyticAt_const (differentiable_dedekindXi.analyticAt ρ),
    analyticAt_const.analyticOrderAt_eq_zero.mpr paperXi_scale_ne_zero, zero_add]

/-- Logarithmic derivatives of `paperXi K` and `NumberField.dedekindXi K` agree everywhere. -/
theorem logDeriv_paperXi_eq_logDeriv_dedekindXi (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    logDeriv (paperXi K) s = logDeriv (dedekindXi K) s := by
  rw [funext (paperXi_def K)]; exact logDeriv_const_mul s _ paperXi_scale_ne_zero

private def lowerNontrivialZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ nontrivialZeros K | ρ.im < 0}

private def equivUpperLower (K : Type*) [Field K] [NumberField K] :
    upperNontrivialZeros K ≃ lowerNontrivialZeros K where
  toFun ρ := ⟨starRingEnd ℂ ρ.1,
    mem_nontrivialZeros_conj_iff.mpr (mem_upperNontrivialZeros_iff.mp ρ.2).1,
    by simpa using neg_lt_zero.mpr (mem_upperNontrivialZeros_iff.mp ρ.2).2⟩
  invFun ρ := ⟨starRingEnd ℂ ρ.1, mem_upperNontrivialZeros_iff.mpr
    ⟨mem_nontrivialZeros_conj_iff.mpr ρ.2.1, by simpa using neg_pos.mpr ρ.2.2⟩⟩
  left_inv _ := Subtype.ext (Complex.conj_conj _)
  right_inv _ := Subtype.ext (Complex.conj_conj _)

private lemma nontrivialZeros_eq_union (K : Type*) [Field K] [NumberField K] :
    nontrivialZeros K =
      realNontrivialZeros K ∪ (upperNontrivialZeros K ∪ lowerNontrivialZeros K) := by
  ext ρ; simp only [mem_union, mem_realNontrivialZeros_iff, mem_upperNontrivialZeros_iff,
    lowerNontrivialZeros, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  rcases lt_trichotomy ρ.im 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr ⟨h, hlt⟩)
  · exact Or.inl ⟨h, heq⟩
  · exact Or.inr (Or.inl ⟨h, hgt⟩)

private lemma disjoint_upper_lower (K : Type*) [Field K] [NumberField K]
    : Disjoint (upperNontrivialZeros K) (lowerNontrivialZeros K) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [(mem_upperNontrivialZeros_iff.mp h1).2, h2.2]

private lemma disjoint_real_upper_union_lower (K : Type*) [Field K] [NumberField K] :
    Disjoint (realNontrivialZeros K) (upperNontrivialZeros K ∪ lowerNontrivialZeros K) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have hr := (mem_realNontrivialZeros_iff.mp h1).2
    rcases h2 with h2 | h2
    · linarith [hr, (mem_upperNontrivialZeros_iff.mp h2).2]
    · linarith [hr, h2.2]

private lemma summable_zeroMult_div_norm_sq (K : Type*) [Field K] [NumberField K] :
    Summable fun ρ : ℂ ↦ (zeroMult K ρ : ℝ) / ‖ρ‖ ^ 2 := by
  simpa only [Real.rpow_two, ← zeroMult_def] using
    TauCeti.summable_analyticOrderNatAt_div_norm_rpow (f := dedekindXi K)
      differentiable_dedekindXi (orderLE_dedekindXi_one K) dedekindXi_zero_ne_zero
      (α := (2 : ℝ)) (by norm_num)

private lemma summable_upper_inv_pair (K : Type*) [Field K] [NumberField K] :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹) := by
  refine Summable.of_norm_bounded
    (((summable_zeroMult_div_norm_sq (K := K)).comp_injective Subtype.val_injective).mul_left 2)
    fun ρ ↦ ?_
  have hre := mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.2).1
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hre
  have hsum : (ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹ =
      ((2 * (ρ : ℂ).re : ℝ) : ℂ) / ((ρ : ℂ) * starRingEnd ℂ (ρ : ℂ)) := by
    have hadd : (ρ : ℂ) + starRingEnd ℂ (ρ : ℂ) = ((2 * (ρ : ℂ).re : ℝ) : ℂ) := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hρ0, (map_ne_zero _).mpr hρ0]; linear_combination hadd
  rw [hsum, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hre.1] : 0 ≤ 2 * (ρ : ℂ).re), norm_mul, Complex.norm_conj,
    ← sq]
  calc _ ≤ (zeroMult K ρ : ℝ) * (2 / ‖(ρ : ℂ)‖ ^ 2) := by gcongr; linarith [hre.2.1]
    _ = 2 * ((zeroMult K ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring

private lemma tsum_split_zeros (K : Type*) [Field K] [NumberField K] {f : ℂ → ℂ} (hf : Summable f)
    (hsupp : ∀ ρ : ℂ, ρ ∉ nontrivialZeros K → f ρ = 0) :
    Summable (fun ρ : upperNontrivialZeros K ↦ f ρ + f (starRingEnd ℂ ρ)) ∧
    ∑' ρ : ℂ, f ρ =
      (∑' ρ : realNontrivialZeros K, f ρ) +
      (∑' ρ : upperNontrivialZeros K, (f ρ + f (starRingEnd ℂ ρ))) := by
  have hreal : Summable (f ∘ (Subtype.val : realNontrivialZeros K → ℂ)) :=
    hf.comp_injective Subtype.val_injective
  have hup : Summable (f ∘ (Subtype.val : upperNontrivialZeros K → ℂ)) :=
    hf.comp_injective Subtype.val_injective
  have hlo : Summable (f ∘ (Subtype.val : lowerNontrivialZeros K → ℂ)) :=
    hf.comp_injective Subtype.val_injective
  have hulo : Summable (f ∘ (Subtype.val :
      (upperNontrivialZeros K ∪ lowerNontrivialZeros K : Set ℂ) → ℂ)) :=
    hf.comp_injective Subtype.val_injective
  have hconj : Summable fun ρ : upperNontrivialZeros K ↦ f (starRingEnd ℂ ρ) :=
    hlo.comp_injective (equivUpperLower K).injective
  have hup' : Summable fun ρ : upperNontrivialZeros K ↦ f ρ := hup
  refine ⟨hup'.add hconj, ?_⟩
  rw [(tsum_subtype_eq_of_support_subset fun ρ hρ ↦ by_contra fun h ↦ hρ (hsupp ρ h)).symm,
    nontrivialZeros_eq_union,
    Summable.tsum_union_of_disjoint (disjoint_real_upper_union_lower (K := K)) hreal hulo,
    Summable.tsum_union_of_disjoint (disjoint_upper_lower (K := K)) hup hlo,
    ((equivUpperLower K).tsum_eq fun ρ : lowerNontrivialZeros K ↦ f ρ.1).symm,
    hup'.tsum_add hconj]; rfl

private lemma hadamard_constant_cancel (K : Type*) [Field K] [NumberField K] :
    logDeriv (dedekindXi K) 0 +
      (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (ρ : ℂ)⁻¹) +
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹)) = 0 := by
  classical
  set S_real : ℂ := ∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (ρ : ℂ)⁻¹
  set S_up : ℂ := ∑' ρ : upperNontrivialZeros K,
    (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹)
  have hld1 : logDeriv (dedekindXi K) 1 = -logDeriv (dedekindXi K) 0 := by
    have hd1 : HasDerivAt (dedekindXi K) (deriv (dedekindXi K) 1) (1 - 0) := by
      simpa using (differentiable_dedekindXi (K := K) 1).hasDerivAt
    have hcomp : HasDerivAt (fun z : ℂ ↦ dedekindXi K (1 - z)) (-deriv (dedekindXi K) 1) 0 := by
      simpa [Function.comp_def] using hd1.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ))
    have hcomp' : HasDerivAt (fun z : ℂ ↦ dedekindXi K (1 - z)) (deriv (dedekindXi K) 0) 0 := by
      simpa only [dedekindXi_one_sub] using (differentiable_dedekindXi (K := K) 0).hasDerivAt
    have hd_eq := hcomp.unique hcomp'
    rw [logDeriv_apply, logDeriv_apply, dedekindXi_one, dedekindXi_zero,
      show deriv (dedekindXi K) 1 = -deriv (dedekindXi K) 0 by linear_combination -hd_eq, neg_div]
  have hhad1 := TauCeti.logDeriv_eq_hadamard_tsum (f := dedekindXi K)
    differentiable_dedekindXi (orderLE_dedekindXi_one K) dedekindXi_zero_ne_zero
    (z := 1) dedekindXi_one_ne_zero
  obtain ⟨_, hsplit⟩ := tsum_split_zeros (K := K) (TauCeti.summable_hadamard_logDeriv_term
    (f := dedekindXi K) differentiable_dedekindXi (orderLE_dedekindXi_one K)
    dedekindXi_zero_ne_zero (z := 1) dedekindXi_one_ne_zero)
    fun ρ hρ ↦ by rw [← zeroMult_def, zeroMult_eq_zero_of_notMem hρ]; simp
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  let eR : realNontrivialZeros K ≃ realNontrivialZeros K :=
    Equiv.mk (fun ρ ↦ ⟨1 - ρ.1, mem_realNontrivialZeros_iff.mpr
        ⟨mem_nontrivialZeros_one_sub_iff.mpr (mem_realNontrivialZeros_iff.mp ρ.2).1,
          by simp [(mem_realNontrivialZeros_iff.mp ρ.2).2]⟩⟩)
      (fun ρ ↦ ⟨1 - ρ.1, mem_realNontrivialZeros_iff.mpr
        ⟨mem_nontrivialZeros_one_sub_iff.mpr (mem_realNontrivialZeros_iff.mp ρ.2).1,
          by simp [(mem_realNontrivialZeros_iff.mp ρ.2).2]⟩⟩)
      (fun _ ↦ Subtype.ext (by ring)) (fun _ ↦ Subtype.ext (by ring))
  have hreal1 : ∑' ρ : realNontrivialZeros K,
      (zeroMult K ρ : ℂ) * (((1 : ℂ) - ρ)⁻¹ + (ρ : ℂ)⁻¹) = 2 * S_real := by
    have hsym : ∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * ((1 : ℂ) - ρ)⁻¹ = S_real := by
      rw [← eR.tsum_eq]
      exact tsum_congr fun ρ ↦ by dsimp [eR]; rw [zeroMult_one_sub, sub_sub_cancel]
    rw [tsum_congr fun _ ↦ mul_add _ _ _, Summable.of_finite.tsum_add Summable.of_finite, hsym]
    ring
  let eU : upperNontrivialZeros K ≃ upperNontrivialZeros K :=
    Equiv.mk (fun ρ ↦ ⟨1 - starRingEnd ℂ ρ.1, mem_upperNontrivialZeros_iff.mpr
        ⟨mem_nontrivialZeros_one_sub_iff.mpr
          (mem_nontrivialZeros_conj_iff.mpr (mem_upperNontrivialZeros_iff.mp ρ.2).1),
          by simpa using (mem_upperNontrivialZeros_iff.mp ρ.2).2⟩⟩)
      (fun ρ ↦ ⟨1 - starRingEnd ℂ ρ.1, mem_upperNontrivialZeros_iff.mpr
        ⟨mem_nontrivialZeros_one_sub_iff.mpr
          (mem_nontrivialZeros_conj_iff.mpr (mem_upperNontrivialZeros_iff.mp ρ.2).1),
          by simpa using (mem_upperNontrivialZeros_iff.mp ρ.2).2⟩⟩)
      (fun _ ↦ Subtype.ext (by simp)) (fun _ ↦ Subtype.ext (by simp))
  have hinv_up := summable_upper_inv_pair (K := K)
  have h1sub_up : Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℂ) * (((1 : ℂ) - ρ)⁻¹ + ((1 : ℂ) - starRingEnd ℂ ρ)⁻¹) :=
    (hinv_up.comp_injective eU.injective).congr fun ρ ↦ by
      dsimp [eU]; rw [zeroMult_one_sub, zeroMult_conj, map_sub, map_one, Complex.conj_conj,
        add_comm]
  have hup1 : ∑' ρ : upperNontrivialZeros K,
      ((zeroMult K ρ : ℂ) * (((1 : ℂ) - ρ)⁻¹ + (ρ : ℂ)⁻¹) +
       (zeroMult K (starRingEnd ℂ ρ) : ℂ) *
         (((1 : ℂ) - starRingEnd ℂ ρ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹)) = 2 * S_up := by
    have hsym : ∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * (((1 : ℂ) - ρ)⁻¹ + ((1 : ℂ) - starRingEnd ℂ ρ)⁻¹) = S_up := by
      rw [← eU.tsum_eq]; exact tsum_congr fun ρ ↦ by
        dsimp [eU]; rw [zeroMult_one_sub, zeroMult_conj, map_sub, map_one, Complex.conj_conj,
          sub_sub_cancel, sub_sub_cancel, add_comm]
    have hrew : (∑' ρ : upperNontrivialZeros K,
        ((zeroMult K ρ : ℂ) * (((1 : ℂ) - ρ)⁻¹ + (ρ : ℂ)⁻¹) +
          (zeroMult K (starRingEnd ℂ ρ) : ℂ) *
            (((1 : ℂ) - starRingEnd ℂ ρ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹))) =
        ∑' ρ : upperNontrivialZeros K,
          ((zeroMult K ρ : ℂ) * (((1 : ℂ) - ρ)⁻¹ + ((1 : ℂ) - starRingEnd ℂ ρ)⁻¹) +
            (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹)) :=
      tsum_congr fun ρ ↦ by rw [zeroMult_conj]; ring
    rw [hrew, h1sub_up.tsum_add hinv_up, hsym]; ring
  simp only [← zeroMult_def] at hhad1 hsplit
  rw [hhad1, hsplit, hreal1, hup1] at hld1; linear_combination (1 / 2 : ℂ) * hld1

/-- **Lemma 2.2 (grouped logarithmic derivative, `\label{stone}`)** for $\xi_K(s) \ne 0$. -/
theorem logDeriv_paperXi_eq_grouped_tsum (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : paperXi K s ≠ 0) :
    Summable (fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (s - starRingEnd ℂ ρ)⁻¹)) ∧
    logDeriv (paperXi K) s =
      (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (s - ρ)⁻¹) +
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (s - starRingEnd ℂ ρ)⁻¹)) := by
  classical
  have hξs : dedekindXi K s ≠ 0 := fun h ↦ hs (by rw [paperXi_def, h, mul_zero])
  have hhad := TauCeti.logDeriv_eq_hadamard_tsum (f := dedekindXi K)
    differentiable_dedekindXi (orderLE_dedekindXi_one K) dedekindXi_zero_ne_zero hξs
  obtain ⟨hup_pair, hsplit⟩ := tsum_split_zeros (K := K) (TauCeti.summable_hadamard_logDeriv_term
    (f := dedekindXi K) differentiable_dedekindXi (orderLE_dedekindXi_one K)
    dedekindXi_zero_ne_zero hξs) fun ρ hρ ↦ by
      rw [← zeroMult_def, zeroMult_eq_zero_of_notMem hρ]; simp
  simp only [← zeroMult_def] at hhad hup_pair hsplit
  have hinv_up := summable_upper_inv_pair (K := K)
  have hup_s : Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (s - starRingEnd ℂ ρ)⁻¹) :=
    (hup_pair.sub hinv_up).congr fun ρ ↦ by rw [zeroMult_conj]; ring
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  refine ⟨hup_s, ?_⟩
  have hup_rew : (∑' ρ : upperNontrivialZeros K,
      ((zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (ρ : ℂ)⁻¹) +
        (zeroMult K (starRingEnd ℂ ρ) : ℂ) *
          ((s - starRingEnd ℂ ρ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹))) =
      ∑' ρ : upperNontrivialZeros K,
        ((zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (s - starRingEnd ℂ ρ)⁻¹) +
          (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹)) :=
    tsum_congr fun ρ ↦ by rw [zeroMult_conj]; ring
  rw [logDeriv_paperXi_eq_logDeriv_dedekindXi, hhad, hsplit,
    tsum_congr fun _ ↦ mul_add _ _ _, Summable.of_finite.tsum_add Summable.of_finite, hup_rew,
    hup_s.tsum_add hinv_up]
  linear_combination hadamard_constant_cancel (K := K)

private lemma multipliable_weierstrass_on (K : Type*) [Field K] [NumberField K]
    (s : ℂ) (A : Set ℂ) :
    Multipliable ((fun ρ : ℂ ↦ Complex.weierstrassFactor 1 (s / ρ) ^ zeroMult K ρ) ∘
      (Subtype.val : A → ℂ)) := by
  classical
  set R : ℝ := ‖s‖ + 1
  let F : Finset A :=
    ((nontrivialZeros_norm_le_finite K (2 * R)).preimage Subtype.val_injective.injOn).toFinset
  let g : A → ℂ := fun ρ ↦ Complex.weierstrassFactor 1 (s / ρ) ^ zeroMult K ρ
  have hp_fin : HasProd (g ∘ (Subtype.val : ↥(F : Set A) → A)) (∏ ρ : ↥(F : Set A), g ρ.1) :=
    hasProd_fintype _
  have hquot {ρ : ↥((F : Set A)ᶜ)} (hm : zeroMult K ρ.1 ≠ 0) : ‖s / (ρ.1 : ℂ)‖ ≤ 1 / 2 := by
    have hgt : 2 * R < ‖(ρ.1 : ℂ)‖ := by
      by_contra hle; push Not at hle
      exact ρ.2 ((Set.Finite.mem_toFinset _).mpr ⟨zeroMult_ne_zero_iff.mp hm, hle⟩)
    have hR : 0 < R := by dsimp [R]; positivity
    rw [norm_div, div_le_iff₀ (by linarith)]; dsimp [R] at *; linarith
  have hsum_log : Summable fun ρ : ↥((F : Set A)ᶜ) ↦
      (zeroMult K ρ.1 : ℂ) * (Complex.log (1 - s / ρ.1) + s / ρ.1) := by
    refine Summable.of_norm_bounded ((((summable_zeroMult_div_norm_sq (K := K)).comp_injective
      Subtype.val_injective).comp_injective Subtype.val_injective).mul_left (R ^ 2)) fun ρ ↦ ?_
    by_cases hm : zeroMult K ρ.1 = 0
    · simp [hm]
    · have hq := hquot hm
      have hlog_le : ‖Complex.log (1 - s / ρ.1) + s / ρ.1‖ ≤ ‖s / ρ.1‖ ^ 2 := by
        have h := Complex.norm_log_one_add_sub_self_le
          (by rw [norm_neg]; linarith : ‖-(s / ρ.1)‖ < 1)
        rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
        have hinv : (1 - ‖s / (ρ.1 : ℂ)‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
        have : ‖s / (ρ.1 : ℂ)‖ ^ 2 * (1 - ‖s / (ρ.1 : ℂ)‖)⁻¹ / 2 ≤
            ‖s / (ρ.1 : ℂ)‖ ^ 2 * 2 / 2 := by gcongr
        linarith
      rw [norm_mul, Complex.norm_natCast]
      calc (zeroMult K ρ.1 : ℝ) * ‖Complex.log (1 - s / ρ.1) + s / ρ.1‖
          ≤ (zeroMult K ρ.1 : ℝ) * (R ^ 2 / ‖(ρ.1 : ℂ)‖ ^ 2) :=
            (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)).trans <| by
              rw [norm_div, div_pow]; gcongr; dsimp [R]; linarith
        _ = R ^ 2 * ((zeroMult K ρ.1 : ℝ) / ‖(ρ.1 : ℂ)‖ ^ 2) := by ring
  have hp_compl : HasProd (g ∘ (Subtype.val : ↥((F : Set A)ᶜ) → A))
      (Complex.exp (∑' ρ : ↥((F : Set A)ᶜ),
        (zeroMult K ρ.1 : ℂ) * (Complex.log (1 - s / ρ.1) + s / ρ.1))) := by
    convert hsum_log.hasSum.cexp using 1
    funext ρ; simp only [Function.comp_apply, g]
    by_cases hm : zeroMult K ρ.1 = 0
    · simp [hm]
    · have hq := hquot hm
      have hne : (1 : ℂ) - s / ρ.1 ≠ 0 := fun h ↦ by
        rw [(sub_eq_zero.mp h).symm, norm_one] at hq; linarith
      rw [Complex.weierstrassFactor_one_left]
      calc ((1 - s / (ρ.1 : ℂ)) * Complex.exp (s / ρ.1)) ^ zeroMult K ρ.1
          = (Complex.exp (Complex.log (1 - s / (ρ.1 : ℂ))) *
              Complex.exp (s / ρ.1)) ^ zeroMult K ρ.1 := by rw [Complex.exp_log hne]
        _ = Complex.exp ((zeroMult K ρ.1 : ℂ) * (Complex.log (1 - s / ρ.1) + s / ρ.1)) := by
              rw [← Complex.exp_add, ← Complex.exp_nat_mul]
  exact (hp_fin.mul_compl hp_compl).multipliable

private lemma weierstrass_pair_mul {K : Type*} [Field K] [NumberField K]
    (s : ℂ) (ρ : upperNontrivialZeros K) :
    Complex.weierstrassFactor 1 (s / ρ) ^ zeroMult K ρ *
      Complex.weierstrassFactor 1 (s / starRingEnd ℂ ρ) ^ zeroMult K (starRingEnd ℂ ρ) =
    ((1 - s / (ρ : ℂ)) * (1 - s / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ *
      Complex.exp ((zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹) * s) := by
  rw [zeroMult_conj, Complex.weierstrassFactor_one_left, Complex.weierstrassFactor_one_left,
    mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹) * s =
      (zeroMult K ρ : ℂ) * (s / ρ) + (zeroMult K ρ : ℂ) * (s / starRingEnd ℂ ρ) by
      simp only [div_eq_mul_inv]; ring, Complex.exp_add]; ring

/-- Multipliability of the conjugate-paired Hadamard product over `upperNontrivialZeros K`. -/
theorem multipliable_upperZeros_pair (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    Multipliable fun ρ : upperNontrivialZeros K ↦
      ((1 - s / (ρ : ℂ)) * (1 - s / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ := by
  have hup := multipliable_weierstrass_on (K := K) s (upperNontrivialZeros K)
  have hconj : Multipliable fun ρ : upperNontrivialZeros K ↦
      Complex.weierstrassFactor 1 (s / starRingEnd ℂ ρ) ^ zeroMult K (starRingEnd ℂ ρ) :=
    (equivUpperLower K).multipliable_iff.mpr
      (multipliable_weierstrass_on (K := K) s (lowerNontrivialZeros K))
  have hexp := (((summable_upper_inv_pair (K := K)).mul_right s).neg).hasSum.cexp.multipliable
  refine ((hup.hasProd.mul hconj.hasProd).mul hexp.hasProd).multipliable.congr fun ρ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [weierstrass_pair_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    mul_one]

/-- **Lemma 2.2 (grouped Hadamard product, `\label{pound}`)**: there exists $C > 0$ such that for
all $s \in \mathbb{C}$, $\xi_K(s) = C \prod_{\rho = \beta} (1 - s/\rho) \prod_{\gamma > 0}
(1 - s/\rho)(1 - s/\bar{\rho})$, counted with multiplicity. -/
theorem paperXi_eq_grouped_tprod (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      paperXi K s =
        (C : ℂ) *
          (∏' ρ : realNontrivialZeros K, (1 - s / (ρ : ℂ)) ^ zeroMult K ρ) *
          (∏' ρ : upperNontrivialZeros K,
            ((1 - s / (ρ : ℂ)) * (1 - s / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ) := by
  classical
  refine ⟨(paperXi K 0).re, paperXi_zero_pos.1, fun s ↦ ?_⟩
  rw [show ((paperXi K 0).re : ℂ) = paperXi K 0 from Complex.ext rfl paperXi_zero_pos.2.symm,
    paperXi_def, paperXi_def,
    TauCeti.hadamard_factorization_orderLE_one (f := dedekindXi K)
      differentiable_dedekindXi (orderLE_dedekindXi_one K) dedekindXi_zero_ne_zero s,
    TauCeti.canonicalProd_def]
  simp only [← zeroMult_def]
  let g : ℂ → ℂ := fun ρ ↦ Complex.weierstrassFactor 1 (s / ρ) ^ zeroMult K ρ
  have hsupp : Function.mulSupport g ⊆ nontrivialZeros K := fun ρ hρ ↦
    by_contra fun h ↦ hρ (by dsimp [g]; rw [zeroMult_eq_zero_of_notMem h, pow_zero])
  have hreal_m := multipliable_weierstrass_on (K := K) s (realNontrivialZeros K)
  have hup_m := multipliable_weierstrass_on (K := K) s (upperNontrivialZeros K)
  have hlo_m := multipliable_weierstrass_on (K := K) s (lowerNontrivialZeros K)
  have hulo_m := multipliable_weierstrass_on (K := K) s
    (upperNontrivialZeros K ∪ lowerNontrivialZeros K)
  have hsplit : ∏' ρ : ℂ, g ρ =
      (∏' ρ : realNontrivialZeros K, g ρ) *
      ((∏' ρ : upperNontrivialZeros K, g ρ) * (∏' ρ : lowerNontrivialZeros K, g ρ)) := by
    rw [← tprod_subtype_eq_of_mulSupport_subset hsupp, nontrivialZeros_eq_union,
      Multipliable.tprod_union_of_disjoint (disjoint_real_upper_union_lower (K := K)) hreal_m
        hulo_m,
      Multipliable.tprod_union_of_disjoint (disjoint_upper_lower (K := K)) hup_m hlo_m]
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  set S_real : ℂ := ∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (ρ : ℂ)⁻¹
  set S_up : ℂ := ∑' ρ : upperNontrivialZeros K,
    (zeroMult K ρ : ℂ) * ((ρ : ℂ)⁻¹ + (starRingEnd ℂ (ρ : ℂ))⁻¹)
  have hreal_eq : ∏' ρ : realNontrivialZeros K, g ρ =
      (∏' ρ : realNontrivialZeros K, (1 - s / (ρ : ℂ)) ^ zeroMult K ρ) *
      Complex.exp (S_real * s) := by
    refine ((Multipliable.of_finite.hasProd.mul
      ((Summable.of_finite.hasSum.mul_right s).cexp)).congr_fun fun ρ ↦ ?_).tprod_eq
    dsimp [g]; rw [Complex.weierstrassFactor_one_left, mul_pow, ← Complex.exp_nat_mul]
    congr 2; simp only [div_eq_mul_inv]; ring
  have hup_eq : (∏' ρ : upperNontrivialZeros K, g ρ) * (∏' ρ : lowerNontrivialZeros K, g ρ) =
      (∏' ρ : upperNontrivialZeros K,
        ((1 - s / (ρ : ℂ)) * (1 - s / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ) *
      Complex.exp (S_up * s) := by
    have hp_lhs : HasProd (fun ρ : upperNontrivialZeros K ↦ g ρ * g (starRingEnd ℂ ρ))
        ((∏' ρ : upperNontrivialZeros K, g ρ) * (∏' ρ : lowerNontrivialZeros K, g ρ)) := by
      rw [((equivUpperLower K).tprod_eq fun ρ : lowerNontrivialZeros K ↦ g ρ.1).symm]
      exact hup_m.hasProd.mul ((equivUpperLower K).multipliable_iff.mpr hlo_m).hasProd
    exact hp_lhs.unique (((multipliable_upperZeros_pair (K := K) s).hasProd.mul
      (((summable_upper_inv_pair (K := K)).hasSum.mul_right s).cexp)).congr_fun
        fun ρ ↦ weierstrass_pair_mul s ρ)
  change (2 : ℂ) * ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ *
    (dedekindXi K 0 * Complex.exp (logDeriv (dedekindXi K) 0 * s) * ∏' ρ : ℂ, g ρ) = _
  rw [hsplit, hreal_eq, hup_eq]
  have hexp0 : Complex.exp (logDeriv (dedekindXi K) 0 * s) *
      Complex.exp (S_real * s) * Complex.exp (S_up * s) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add,
      show logDeriv (dedekindXi K) 0 * s + S_real * s + S_up * s =
        (logDeriv (dedekindXi K) 0 + S_real + S_up) * s by ring,
      hadamard_constant_cancel (K := K), zero_mul, Complex.exp_zero]
  linear_combination
    ((2 : ℂ) * ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * dedekindXi K 0 *
      (∏' ρ : realNontrivialZeros K, (1 - s / (ρ : ℂ)) ^ zeroMult K ρ) *
      (∏' ρ : upperNontrivialZeros K,
        ((1 - s / (ρ : ℂ)) * (1 - s / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ)) * hexp0

private lemma tsum_realZeros_eq_sum (K : Type*) [Field K] [NumberField K] (h : ℂ → ℂ) :
    (∑' ρ : realNontrivialZeros K, h ρ) =
      ∑ ρ ∈ (realNontrivialZeros_finite K).toFinset, h ρ := by
  let F := (realNontrivialZeros_finite K).toFinset
  let e : realNontrivialZeros K ≃ F :=
    Equiv.mk (fun ρ ↦ ⟨ρ.1, (Set.Finite.mem_toFinset _).mpr ρ.2⟩)
      (fun ρ ↦ ⟨ρ.1, (Set.Finite.mem_toFinset _).mp ρ.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [← e.symm.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort F]; rfl

/-- **Differentiated grouped logarithmic derivative of $\xi_K$** for $\xi_K(s) \ne 0$. -/
theorem deriv_logDeriv_paperXi_eq_grouped_tsum (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : paperXi K s ≠ 0) :
    Summable (fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ ^ 2 + (s - starRingEnd ℂ ρ)⁻¹ ^ 2)) ∧
    deriv (logDeriv (paperXi K)) s =
      -(∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (s - ρ)⁻¹ ^ 2) -
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ ^ 2 + (s - starRingEnd ℂ ρ)⁻¹ ^ 2)) := by
  classical
  have hξs : dedekindXi K s ≠ 0 := fun h ↦ hs (by rw [paperXi_def, h, mul_zero])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (continuous_dedekindXi.continuousAt.eventually_ne hξs)
  set r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hcb_pne {z : ℂ} (hz : z ∈ closedBall s r) : paperXi K z ≠ 0 := by
    rw [paperXi_def]; exact mul_ne_zero paperXi_scale_ne_zero
      (hball (lt_of_le_of_lt (mem_closedBall.mp hz) (by dsimp [r]; linarith)))
  have hdist_ge {z : ℂ} (hz : z ∈ closedBall s r) {ρ : ℂ} (hρ : ρ ∈ nontrivialZeros K) :
      r ≤ ‖z - ρ‖ := by
    have hρ_out : δ ≤ ‖s - ρ‖ := by
      by_contra hlt; push Not at hlt; rw [norm_sub_rev, ← dist_eq_norm] at hlt
      exact hball hlt (mem_nontrivialZeros_iff_dedekindXi_eq_zero.mp hρ)
    have hzs : ‖z - s‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have htri := norm_add_le (s - z) (z - ρ)
    rw [sub_add_sub_cancel, norm_sub_rev s z] at htri; dsimp [r] at *; linarith
  let realF : ℂ → ℂ := fun z ↦ ∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (z - ρ)⁻¹
  have hreal_hasDeriv (z : ℂ) (hz : z ∈ closedBall s r) :
      HasDerivAt realF
        (-(∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (z - ρ)⁻¹ ^ 2)) z := by
    rw [show realF = fun w ↦ ∑ ρ ∈ (realNontrivialZeros_finite K).toFinset,
          (zeroMult K ρ : ℂ) * (w - ρ)⁻¹ from
        funext fun w ↦ tsum_realZeros_eq_sum (K := K) (fun ρ ↦ (zeroMult K ρ : ℂ) * (w - ρ)⁻¹),
      tsum_realZeros_eq_sum (K := K) (fun ρ ↦ (zeroMult K ρ : ℂ) * (z - ρ)⁻¹ ^ 2),
      ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun ρ hρ ↦ ?_
    have hne : z - ρ ≠ 0 := norm_pos_iff.mp (hr.trans_le (hdist_ge hz
      (mem_realNontrivialZeros_iff.mp ((Set.Finite.mem_toFinset _).mp hρ)).1))
    exact ((((hasDerivAt_id' z).sub_const ρ).inv hne).const_mul (zeroMult K ρ : ℂ)).congr_deriv
      (by rw [neg_div, inv_pow, one_div]; ring)
  let f : ℂ → ℂ := fun z ↦ logDeriv (paperXi K) z - realF z
  let g : upperNontrivialZeros K → ℂ → ℂ := fun ρ z ↦
    (zeroMult K ρ : ℂ) * ((z - ρ)⁻¹ + (z - starRingEnd ℂ ρ)⁻¹)
  have hld_diff_on {z : ℂ} (hz : paperXi K z ≠ 0) :
      DifferentiableAt ℂ (logDeriv (paperXi K)) z := by
    rw [show logDeriv (paperXi K) = fun w ↦ deriv (paperXi K) w / paperXi K w from
      funext fun _ ↦ logDeriv_apply _ _]
    exact ((differentiable_paperXi.analyticAt z).deriv.div
      (differentiable_paperXi.analyticAt z) hz).differentiableAt
  have hg_hasDeriv (ρ : upperNontrivialZeros K) (z : ℂ) (hz : z ∈ closedBall s r) :
      HasDerivAt (g ρ)
        (-((zeroMult K ρ : ℂ) * ((z - ρ)⁻¹ ^ 2 + (z - starRingEnd ℂ ρ)⁻¹ ^ 2))) z := by
    have hρnt := (mem_upperNontrivialZeros_iff.mp ρ.2).1
    have hne1 : z - ρ ≠ 0 := norm_pos_iff.mp (hr.trans_le (hdist_ge hz hρnt))
    have hne2 : z - starRingEnd ℂ ρ ≠ 0 :=
      norm_pos_iff.mp (hr.trans_le (hdist_ge hz (mem_nontrivialZeros_conj_iff.mpr hρnt)))
    exact (((((hasDerivAt_id' z).sub_const (ρ : ℂ)).inv hne1).add
      (((hasDerivAt_id' z).sub_const (starRingEnd ℂ (ρ : ℂ))).inv hne2)).const_mul
        (zeroMult K ρ : ℂ)).congr_deriv (by simp only [neg_div, one_div, inv_pow]; ring)
  set R : ℝ := ‖s‖ + r + 1; have hR_pos : 0 < R := by positivity
  set c : ℝ := min (1 / 2) (r / (2 * R))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hM_bd (ρ : upperNontrivialZeros K) (z : ℂ) (hz : z ∈ sphere s r) :
      ‖g ρ z‖ ≤ ((2 * R + 2) / c ^ 2) * ((zeroMult K ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    have hz_cb := sphere_subset_closedBall hz
    have hzn : ‖z‖ ≤ R := by
      have h1 : ‖z - s‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz_cb
      have h2 := norm_add_le (z - s) s; rw [sub_add_cancel] at h2; dsimp [R]; linarith
    have hlb {w : ℂ} (hw : w ∈ nontrivialZeros K) : c * ‖w‖ ≤ ‖z - w‖ := by
      by_cases hbig : 2 * R ≤ ‖w‖
      · have := norm_sub_norm_le w z; rw [norm_sub_rev] at this
        nlinarith [min_le_left (1 / 2 : ℝ) (r / (2 * R)), norm_nonneg w]
      · exact (mul_le_mul (min_le_right _ _) (le_of_not_ge hbig) (norm_nonneg _)
          (by positivity)).trans (by
            rw [div_mul_cancel₀ r (by positivity)]
            exact hdist_ge hz_cb hw)
    have hρnt := (mem_upperNontrivialZeros_iff.mp ρ.2).1
    have hρre := mem_nontrivialZeros_iff.mp hρnt
    have hne1 : z - ρ ≠ 0 := norm_pos_iff.mp (hr.trans_le (hdist_ge hz_cb hρnt))
    have hne2 : z - starRingEnd ℂ ρ ≠ 0 :=
      norm_pos_iff.mp (hr.trans_le (hdist_ge hz_cb (mem_nontrivialZeros_conj_iff.mpr hρnt)))
    have hcomb : (z - (ρ : ℂ))⁻¹ + (z - starRingEnd ℂ (ρ : ℂ))⁻¹ =
        (2 * z - ((2 * (ρ : ℂ).re : ℝ) : ℂ)) / ((z - ρ) * (z - starRingEnd ℂ ρ)) := by
      have hadd : (ρ : ℂ) + starRingEnd ℂ (ρ : ℂ) = ((2 * (ρ : ℂ).re : ℝ) : ℂ) := by
        rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hne1, hne2]; linear_combination -hadd
    have hnum : ‖2 * z - ((2 * (ρ : ℂ).re : ℝ) : ℂ)‖ ≤ 2 * R + 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_two, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hρre.1] : 0 ≤ 2 * (ρ : ℂ).re)]; linarith [hρre.2.1])
    have hden : c ^ 2 * ‖(ρ : ℂ)‖ ^ 2 ≤ ‖(z - ρ) * (z - starRingEnd ℂ ρ)‖ := by
      rw [norm_mul]; have h1 := hlb hρnt; have h2 := hlb (mem_nontrivialZeros_conj_iff.mpr hρnt)
      rw [Complex.norm_conj] at h2
      calc c ^ 2 * ‖(ρ : ℂ)‖ ^ 2 = (c * ‖(ρ : ℂ)‖) * (c * ‖(ρ : ℂ)‖) := by ring
        _ ≤ ‖z - ρ‖ * ‖z - starRingEnd ℂ ρ‖ := by gcongr
    have hρ_pos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr fun h ↦ by have := hρre.1; simp [h] at this
    dsimp [g]; rw [hcomb, norm_mul, norm_div, Complex.norm_natCast]
    calc _ ≤ (zeroMult K ρ : ℝ) * ((2 * R + 2) / (c ^ 2 * ‖(ρ : ℂ)‖ ^ 2)) := by gcongr
      _ = ((2 * R + 2) / c ^ 2) * ((zeroMult K ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  obtain ⟨hsum_d, htsum_d⟩ := TauCeti.LFunctions.iteratedDeriv_div_factorial_tsum_eq hr 1
    (fun z hz ↦ ((hld_diff_on (hcb_pne hz)).sub (hreal_hasDeriv z hz).differentiableAt
      ).differentiableWithinAt)
    (fun ρ z hz ↦ (hg_hasDeriv ρ z hz).differentiableAt.differentiableWithinAt)
    (((summable_zeroMult_div_norm_sq (K := K)).comp_injective Subtype.val_injective).mul_left _)
    hM_bd (fun z hz ↦ by
      have hlg := (logDeriv_paperXi_eq_grouped_tsum (K := K)
        (hcb_pne (sphere_subset_closedBall hz))).2
      dsimp [f, realF, g]; rw [hlg]; ring)
  have hterm (ρ : upperNontrivialZeros K) :
      iteratedDeriv 1 (g ρ) s / ((Nat.factorial 1 : ℕ) : ℂ) =
      -((zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ ^ 2 + (s - starRingEnd ℂ ρ)⁻¹ ^ 2)) := by
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
      (hg_hasDeriv ρ s (mem_closedBall_self hr.le)).deriv]
  refine ⟨(hsum_d.of_norm.congr hterm).neg.congr fun _ ↦ neg_neg _, ?_⟩
  rw [tsum_congr hterm, tsum_neg, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
    div_one] at htsum_d
  linear_combination htsum_d - ((hld_diff_on hs).hasDerivAt.sub
    (hreal_hasDeriv s (mem_closedBall_self hr.le))).deriv

end HadamardGrouped

/-! ### 4. Landau–Stark (Theorem 2.3) and Landau–Stark–Stechkin (Theorem 2.4) -/

section LandauStarkStechkin

variable {K : Type*} [Field K] [NumberField K]

private lemma logDeriv_pow_eq {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s) (hne : f s ≠ 0)
    (n : ℕ) : logDeriv (fun z : ℂ ↦ f z ^ n) s = (n : ℂ) * logDeriv f s := by
  rw [logDeriv_apply, logDeriv_apply, (hf.hasDerivAt.fun_pow n).deriv]
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hne, pow_ne_zero m hne]

private lemma analyticAt_dedekindZetaC {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (dedekindZetaC K) s :=
  (analyticOnNhd_dedekindZetaCont_re_pos_ne_one s ⟨hs0, hs1⟩).congr (by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds
      ⟨hs0, hs1⟩] with z hz
    exact (dedekindZetaC_eq_dedekindZetaCont hz.1 hz.2).symm)

private lemma paperXi_ne_zero_of_dedekindZetaC {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1)
    (hz : dedekindZetaC K s ≠ 0) : paperXi K s ≠ 0 := by
  rw [paperXi_def, mul_ne_zero_iff]
  exact ⟨paperXi_scale_ne_zero, mt (dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 hs1).mp hz⟩

private lemma dedekindZetaC_ofReal_ne_zero {σ : ℝ} (hσ : 1 < σ) : dedekindZetaC K σ ≠ 0 := by
  rw [dedekindZetaC_eq_dedekindZetaCont (by simpa using zero_lt_one.trans hσ)
      (by exact_mod_cast hσ.ne'),
    dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (by simpa using hσ)]
  exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by simpa using hσ)

private lemma logDeriv_paperXi_eq_arch_terms {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1)
    (hz : dedekindZetaC K s ≠ 0) :
    logDeriv (paperXi K) s =
      1 / s + 1 / (s - 1) + ((Real.log ((discr K).natAbs : ℝ) : ℝ) : ℂ) / 2 +
      (nrRealPlaces K : ℂ) * (Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (nrComplexPlaces K : ℂ) * (Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)) +
      logDeriv (dedekindZetaC K) s := by
  have hev : dedekindXi K =ᶠ[𝓝 s] fun z : ℂ ↦
      ((1 / 2 : ℂ) * (z * (z - 1)) * (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2) *
        (Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K)) * dedekindZetaC K z := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds
      ⟨hs0, hs1⟩] with z hzu
    rw [dedekindXi_eq_mul_dedekindZetaC hzu.1 hzu.2]; ring
  rw [logDeriv_paperXi_eq_logDeriv_dedekindXi, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds,
    ← logDeriv_apply]
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs1_ne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hD_pos : (0 : ℝ) < (discr K).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD_ne : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hDpow_ne : (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hD_ne)
  have hGR_ne := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hGC_ne := Complex.Gammaℂ_ne_zero_of_re_pos hs0
  have hGR_diff : DifferentiableAt ℂ Gammaℝ s := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hGR_ne)
    rw [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext fun _ ↦ inv_inv _] at h
    exact h.differentiableAt
  have hGC_diff : DifferentiableAt ℂ Gammaℂ s := by
    have h := (Complex.differentiable_Gammaℂ_inv.analyticAt s).inv (inv_ne_zero hGC_ne)
    rw [show (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ from funext fun _ ↦ inv_inv _] at h
    exact h.differentiableAt
  have hDpow_hd : HasDerivAt (fun z : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2))
      ((((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Complex.log (((discr K).natAbs : ℝ) : ℂ) * (1 / 2)) s := by
    simpa [one_div] using ((hasDerivAt_id' s).div_const 2).const_cpow (Or.inl hD_ne)
  have hDpow_ld : logDeriv (fun z : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)) s =
      ((Real.log (discr K).natAbs : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, hDpow_hd.deriv, ← Complex.ofReal_log hD_pos.le]; field_simp [hDpow_ne]
  have hid_d : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := (hasDerivAt_id' s).differentiableAt
  have hld_poly : logDeriv (fun z : ℂ ↦ z * (z - 1)) s = 1 / s + 1 / (s - 1) := by
    rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s hs_ne0 hs1_ne0
        hid_d (hid_d.sub_const 1), logDeriv_id', logDeriv_apply,
      ((hasDerivAt_id' s).sub_const 1).deriv, one_div]
  have hld_GR := Complex.logDeriv_Gammaℝ (s := s) fun n hn ↦ by
    have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hld_GC := Complex.logDeriv_Gammaℂ (s := s) fun n hn ↦ by
    have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  let f₁ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (z * (z - 1))
  let f₂ : ℂ → ℂ := fun z ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)
  let f₃ : ℂ → ℂ := fun z ↦ Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K
  have hf₁_d : DifferentiableAt ℂ f₁ s := (hid_d.mul (hid_d.sub_const 1)).const_mul _
  have hf₃_d : DifferentiableAt ℂ f₃ s := (hGR_diff.pow _).mul (hGC_diff.pow _)
  have hf₁_ne : f₁ s ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hs_ne0 hs1_ne0)
  have hf₃_ne : f₃ s ≠ 0 := mul_ne_zero (pow_ne_zero _ hGR_ne) (pow_ne_zero _ hGC_ne)
  change logDeriv (fun z ↦ (f₁ z * f₂ z * f₃ z) * dedekindZetaC K z) s = _
  rw [logDeriv_fun_mul (f := fun z ↦ f₁ z * f₂ z * f₃ z) (g := dedekindZetaC K) s
      (mul_ne_zero (mul_ne_zero hf₁_ne hDpow_ne) hf₃_ne) hz
      ((hf₁_d.mul hDpow_hd.differentiableAt).mul hf₃_d)
      (analyticAt_dedekindZetaC hs0 hs1).differentiableAt,
    logDeriv_fun_mul (f := fun z ↦ f₁ z * f₂ z) (g := f₃) s
      (mul_ne_zero hf₁_ne hDpow_ne) hf₃_ne (hf₁_d.mul hDpow_hd.differentiableAt) hf₃_d,
    logDeriv_fun_mul (f := f₁) (g := f₂) s hf₁_ne hDpow_ne hf₁_d hDpow_hd.differentiableAt,
    logDeriv_const_mul (f := fun z : ℂ ↦ z * (z - 1)) s (1 / 2 : ℂ) (by norm_num),
    logDeriv_fun_mul (f := fun z ↦ Gammaℝ z ^ nrRealPlaces K)
      (g := fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s (pow_ne_zero _ hGR_ne) (pow_ne_zero _ hGC_ne)
      (hGR_diff.pow _) (hGC_diff.pow _),
    hld_poly, hDpow_ld, logDeriv_pow_eq hGR_diff hGR_ne, logDeriv_pow_eq hGC_diff hGC_ne,
    hld_GR, hld_GC]; ring

/-- **Theorem 2.3 (Landau–Stark identity, `\label{Landau-Stark}`)** for $\mathrm{Re}\,s > 0$,
$s \neq 1$, $\zeta_K(s) \neq 0$. -/
theorem landau_stark {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : dedekindZetaC K s ≠ 0) :
    ((Real.log ((discr K).natAbs : ℝ) : ℝ) : ℂ) =
      (nrRealPlaces K : ℂ) * ((Real.log Real.pi : ℂ) - Complex.digamma (s / 2)) +
      2 * (nrComplexPlaces K : ℂ) * ((Real.log (2 * Real.pi) : ℂ) - Complex.digamma s) -
      2 / s - 2 / (s - 1) - 2 * logDeriv (dedekindZetaC K) s +
      2 * (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (s - ρ)⁻¹) +
      2 * (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (s - starRingEnd ℂ ρ)⁻¹)) := by
  have h1 := logDeriv_paperXi_eq_arch_terms (K := K) hs0 hs1 hz
  have h2 := (logDeriv_paperXi_eq_grouped_tsum (K := K)
    (paperXi_ne_zero_of_dedekindZetaC hs0 hs1 hz)).2
  linear_combination 2 * (h2 - h1)

/-- **Theorem 2.3 (differentiated Landau–Stark identity)** for $\mathrm{Re}\,s > 0$, $s \neq 1$,
$\zeta_K(s) \neq 0$. -/
theorem landau_stark_deriv {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : dedekindZetaC K s ≠ 0) :
    (0 : ℂ) =
      -(nrRealPlaces K : ℂ) / 4 * Complex.polygamma 1 (s / 2) -
      (nrComplexPlaces K : ℂ) * Complex.polygamma 1 s +
      1 / s ^ 2 + 1 / (s - 1) ^ 2 - deriv (logDeriv (dedekindZetaC K)) s -
      (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * (s - ρ)⁻¹ ^ 2) -
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ ^ 2 + (s - starRingEnd ℂ ρ)⁻¹ ^ 2)) := by
  have hana_z := analyticAt_dedekindZetaC (K := K) hs0 hs1
  have hev : logDeriv (paperXi K) =ᶠ[𝓝 s] fun z : ℂ ↦
      1 / z + 1 / (z - 1) + ((Real.log ((discr K).natAbs : ℝ) : ℝ) : ℂ) / 2 +
      (nrRealPlaces K : ℂ) * (Complex.digamma (z / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (nrComplexPlaces K : ℂ) * (Complex.digamma z - (Real.log (2 * Real.pi) : ℂ)) +
      logDeriv (dedekindZetaC K) z := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds
      ⟨hs0, hs1⟩, hana_z.continuousAt.eventually_ne hz] with z hzu hzne
    exact logDeriv_paperXi_eq_arch_terms hzu.1 hzu.2 hzne
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hd_digamma {w : ℂ} (hw : 0 < w.re) :
      HasDerivAt Complex.digamma (Complex.polygamma 1 w) w := by
    rw [Complex.polygamma_one]
    simpa only [funext Complex.polygamma_zero] using
      (Complex.differentiableAt_polygamma 0 fun k hk ↦
      by have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      ).hasDerivAt
  have hd_psi1 : HasDerivAt (fun z : ℂ ↦ Complex.digamma (z / 2))
      (Complex.polygamma 1 (s / 2) / 2) s :=
    ((hd_digamma (by simp only [div_ofNat_re]; positivity : 0 < (s / 2).re)).comp s
      ((hasDerivAt_id' s).div_const 2)).congr_deriv (by ring)
  have hd_inv1 : HasDerivAt (fun z : ℂ ↦ 1 / z) (-(1 / s ^ 2)) s := by
    simpa only [one_div, neg_div] using (hasDerivAt_id' s).fun_inv hs_ne0
  have hd_inv2 : HasDerivAt (fun z : ℂ ↦ 1 / (z - 1)) (-(1 / (s - 1) ^ 2)) s := by
    simpa only [one_div, neg_div] using
      ((hasDerivAt_id' s).sub_const 1).fun_inv (sub_ne_zero.mpr hs1)
  have hd_ldz : DifferentiableAt ℂ (logDeriv (dedekindZetaC K)) s := by
    rw [show logDeriv (dedekindZetaC K) = fun w ↦ deriv (dedekindZetaC K) w / dedekindZetaC K w
      from funext fun _ ↦ logDeriv_apply _ _]
    exact (hana_z.deriv.div hana_z hz).differentiableAt
  have hd_rhs := (((((hd_inv1.fun_add hd_inv2).fun_add
    (hasDerivAt_const s (((Real.log ((discr K).natAbs : ℝ) : ℝ) : ℂ) / 2))).fun_add
    (((hd_psi1.div_const 2).sub_const ((Real.log Real.pi : ℂ) / 2)).const_mul
      (nrRealPlaces K : ℂ))).fun_add
    (((hd_digamma hs0).sub_const (Real.log (2 * Real.pi) : ℂ)).const_mul
      (nrComplexPlaces K : ℂ))).fun_add hd_ldz.hasDerivAt)
  have hderiv_arch : deriv (logDeriv (paperXi K)) s =
      -(1 / s ^ 2) + -(1 / (s - 1) ^ 2) + 0 +
      (nrRealPlaces K : ℂ) * (Complex.polygamma 1 (s / 2) / 2 / 2) +
      (nrComplexPlaces K : ℂ) * Complex.polygamma 1 s +
      deriv (logDeriv (dedekindZetaC K)) s := by rw [hev.deriv_eq, hd_rhs.deriv]
  have hderiv_grp := (deriv_logDeriv_paperXi_eq_grouped_tsum (K := K)
    (paperXi_ne_zero_of_dedekindZetaC hs0 hs1 hz)).2
  linear_combination hderiv_grp - hderiv_arch

private lemma pair_mul_conj_ofReal (σ : ℝ) (ρ : ℂ) :
    ((σ : ℂ) - ρ) * ((σ : ℂ) - starRingEnd ℂ ρ) =
      (((σ - ρ.re) ^ 2 + ρ.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;> ring

private lemma pair_inv_ofReal {σ : ℝ} (hσ : 1 < σ) (ρ : upperNontrivialZeros K) :
    ((σ : ℂ) - ρ)⁻¹ + ((σ : ℂ) - starRingEnd ℂ ρ)⁻¹ =
      ((2 * (σ - ρ.1.re) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) : ℝ) : ℂ) := by
  have hre := (mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.2).1).2.1
  have him := (mem_upperNontrivialZeros_iff.mp ρ.2).2
  have h1 : (σ : ℂ) - ρ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have h2 : (σ : ℂ) - starRingEnd ℂ ρ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hden : (((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hadd : ((σ : ℂ) - starRingEnd ℂ ρ) + ((σ : ℂ) - ρ) = ((2 * (σ - ρ.1.re) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;> ring
  rw [Complex.ofReal_div]; field_simp [h1, h2, hden]
  rw [← pair_mul_conj_ofReal σ ρ.1, ← hadd]; ring

private lemma pair_inv_sq_ofReal {σ : ℝ} (hσ : 1 < σ) (ρ : upperNontrivialZeros K) :
    ((σ : ℂ) - ρ)⁻¹ ^ 2 + ((σ : ℂ) - starRingEnd ℂ ρ)⁻¹ ^ 2 =
      ((2 * ((σ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hre := (mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.2).1).2.1
  have him := (mem_upperNontrivialZeros_iff.mp ρ.2).2
  have h1 : (σ : ℂ) - ρ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have h2 : (σ : ℂ) - starRingEnd ℂ ρ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hden : (((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hadd : ((σ : ℂ) - starRingEnd ℂ ρ) ^ 2 + ((σ : ℂ) - ρ) ^ 2 =
      ((2 * ((σ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im] <;> ring
  rw [Complex.ofReal_div, Complex.ofReal_pow]; field_simp [h1, h2, hden]
  rw [← pair_mul_conj_ofReal σ ρ.1, ← hadd]; ring

/-- Summability of the real conjugate-paired reciprocal zero sum for real $\sigma > 1$. -/
theorem summable_upper_real_zero_inv {σ : ℝ} (hσ : 1 < σ) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) * (2 * (σ - ρ.1.re) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) := by
  have hne := paperXi_ne_zero_of_dedekindZetaC (K := K) (by simpa using zero_lt_one.trans hσ)
    (by exact_mod_cast hσ.ne') (dedekindZetaC_ofReal_ne_zero hσ)
  refine (Complex.reCLM.summable (logDeriv_paperXi_eq_grouped_tsum (K := K) hne).1).congr fun ρ ↦ ?_
  simp only [Complex.reCLM_apply, pair_inv_ofReal hσ ρ, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Summability of the real conjugate-paired inverse-square zero sum for real $\sigma > 1$. -/
theorem summable_upper_real_zero_inv_sq {σ : ℝ} (hσ : 1 < σ) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) *
        (2 * ((σ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2) := by
  have hne := paperXi_ne_zero_of_dedekindZetaC (K := K) (by simpa using zero_lt_one.trans hσ)
    (by exact_mod_cast hσ.ne') (dedekindZetaC_ofReal_ne_zero hσ)
  refine (Complex.reCLM.summable (deriv_logDeriv_paperXi_eq_grouped_tsum (K := K) hne).1).congr
    fun ρ ↦ ?_
  simp only [Complex.reCLM_apply, pair_inv_sq_ofReal hσ ρ, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Real Landau–Stark identity** on $(1, \infty)$. -/
theorem landau_stark_real {σ : ℝ} (hσ : 1 < σ) :
    Real.log ((discr K).natAbs : ℝ) =
      (nrRealPlaces K : ℝ) * (Real.log Real.pi - Real.digamma (σ / 2)) +
      2 * (nrComplexPlaces K : ℝ) * (Real.log (2 * Real.pi) - Real.digamma σ) -
      2 / σ - 2 / (σ - 1) - 2 * (logDeriv (dedekindZeta K) σ).re +
      2 * (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℝ) * (σ - ρ.1.re)⁻¹) +
      2 * (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) * (2 * (σ - ρ.1.re) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by
  have hC := landau_stark (K := K) (by simpa using zero_lt_one.trans hσ)
    (by exact_mod_cast hσ.ne') (dedekindZetaC_ofReal_ne_zero hσ)
  rw [logDeriv_dedekindZetaC_eq_of_one_lt_re (by simpa using hσ),
    show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.digamma_ofReal, Complex.digamma_ofReal,
    show (2 : ℂ) / (σ : ℂ) = ((2 / σ : ℝ) : ℂ) by push_cast; rfl,
    show (2 : ℂ) / ((σ : ℂ) - 1) = ((2 / (σ - 1) : ℝ) : ℂ) by push_cast; rfl,
    show (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * ((σ : ℂ) - ρ)⁻¹) =
      ((∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℝ) * (σ - ρ.1.re)⁻¹ : ℝ) : ℂ) by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun ρ ↦ by
        rw [show (ρ : ℂ) = (ρ.1.re : ℂ) from
          Complex.ext rfl (by simp [(mem_realNontrivialZeros_iff.mp ρ.2).2])]; push_cast; rfl,
    show (∑' ρ : upperNontrivialZeros K,
      (zeroMult K ρ : ℂ) * (((σ : ℂ) - ρ)⁻¹ + ((σ : ℂ) - starRingEnd ℂ ρ)⁻¹)) =
      ((∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
        (2 * (σ - ρ.1.re) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) : ℝ) : ℂ) by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun ρ ↦ by
        rw [pair_inv_ofReal hσ ρ, Complex.ofReal_mul, Complex.ofReal_natCast]] at hC
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, mul_zero, sub_zero, add_zero] using congrArg Complex.re hC

/-- **Real differentiated Landau–Stark identity** on $(1, \infty)$. -/
theorem landau_stark_deriv_real {σ : ℝ} (hσ : 1 < σ) :
    (0 : ℝ) =
      -(nrRealPlaces K : ℝ) / 4 * Real.polygamma 1 (σ / 2) -
      (nrComplexPlaces K : ℝ) * Real.polygamma 1 σ +
      1 / σ ^ 2 + 1 / (σ - 1) ^ 2 - (deriv (logDeriv (dedekindZeta K)) σ).re -
      (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℝ) * (σ - ρ.1.re)⁻¹ ^ 2) -
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (2 * ((σ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2)) := by
  have hC := landau_stark_deriv (K := K) (by simpa using zero_lt_one.trans hσ)
    (by exact_mod_cast hσ.ne') (dedekindZetaC_ofReal_ne_zero hσ)
  rw [deriv_logDeriv_dedekindZetaC_eq_of_one_lt_re (by simpa using hσ),
    show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.ofReal_polygamma_of_pos 1 (by linarith : 0 < σ / 2),
    ← Real.ofReal_polygamma_of_pos 1 (zero_lt_one.trans hσ),
    show -(nrRealPlaces K : ℂ) / 4 = ((-(nrRealPlaces K : ℝ) / 4 : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) / (σ : ℂ) ^ 2 = ((1 / σ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) / ((σ : ℂ) - 1) ^ 2 = ((1 / (σ - 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℂ) * ((σ : ℂ) - ρ)⁻¹ ^ 2) =
      ((∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℝ) * (σ - ρ.1.re)⁻¹ ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun ρ ↦ by
        rw [show (ρ : ℂ) = (ρ.1.re : ℂ) from
          Complex.ext rfl (by simp [(mem_realNontrivialZeros_iff.mp ρ.2).2])]; push_cast; rfl,
    show (∑' ρ : upperNontrivialZeros K,
      (zeroMult K ρ : ℂ) * (((σ : ℂ) - ρ)⁻¹ ^ 2 + ((σ : ℂ) - starRingEnd ℂ ρ)⁻¹ ^ 2)) =
      ((∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
        (2 * ((σ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((σ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2) : ℝ) : ℂ) by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun ρ ↦ by
        rw [pair_inv_sq_ofReal hσ ρ, Complex.ofReal_mul, Complex.ofReal_natCast]] at hC
  simpa only [Complex.zero_re, Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero,
    sub_zero, add_zero] using congrArg Complex.re hC

private lemma tsum_mul_sub {α 𝕜 : Type*} [NormedField 𝕜]
    {m f g : α → 𝕜} {c : 𝕜} (hf : Summable fun x ↦ m x * f x) (hg : Summable fun x ↦ m x * g x) :
    (∑' x, m x * (f x - c * g x)) = (∑' x, m x * f x) - c * (∑' x, m x * g x) := by
  rw [← tsum_mul_left, ← hf.tsum_sub (hg.mul_left c)]; exact tsum_congr fun _ ↦ by ring

private lemma tsum_mul_pair_sub {α 𝕜 : Type*} [NormedField 𝕜]
    {m f₁ f₂ g₁ g₂ : α → 𝕜} {c : 𝕜} (hf : Summable fun x ↦ m x * (f₁ x + f₂ x))
    (hg : Summable fun x ↦ m x * (g₁ x + g₂ x)) :
    (∑' x, m x * (f₁ x + f₂ x - c * g₁ x - c * g₂ x)) =
      (∑' x, m x * (f₁ x + f₂ x)) - c * (∑' x, m x * (g₁ x + g₂ x)) := by
  rw [← tsum_mul_left, ← hf.tsum_sub (hg.mul_left c)]; exact tsum_congr fun _ ↦ by ring

/-- **Theorem 2.4 (Landau–Stark–Stechkin identity, complex form)**; setting $\eta = 0$ recovers
`landau_stark`. -/
theorem landau_stark_stechkin {η : ℝ} {s sStar : ℂ}
    (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : dedekindZetaC K s ≠ 0)
    (hsStar0 : 0 < sStar.re) (hsStar1 : sStar ≠ 1) (hzStar : dedekindZetaC K sStar ≠ 0) :
    ((1 - η : ℝ) : ℂ) * ((Real.log ((discr K).natAbs : ℝ) : ℝ) : ℂ) =
      (nrRealPlaces K : ℂ) * (((1 - η : ℝ) : ℂ) * (Real.log Real.pi : ℂ) -
        Complex.digamma (s / 2) + (η : ℂ) * Complex.digamma (sStar / 2)) -
      2 / s - 2 / (s - 1) + 2 * (η : ℂ) / sStar + 2 * (η : ℂ) / (sStar - 1) +
      2 * (nrComplexPlaces K : ℂ) * (((1 - η : ℝ) : ℂ) * (Real.log (2 * Real.pi) : ℂ) -
        Complex.digamma s + (η : ℂ) * Complex.digamma sStar) -
      2 * logDeriv (dedekindZetaC K) s + 2 * (η : ℂ) * logDeriv (dedekindZetaC K) sStar +
      2 * (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ - (η : ℂ) * (sStar - ρ)⁻¹)) +
      2 * (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ + (s - starRingEnd ℂ ρ)⁻¹ -
          (η : ℂ) * (sStar - ρ)⁻¹ - (η : ℂ) * (sStar - starRingEnd ℂ ρ)⁻¹)) := by
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  rw [tsum_mul_sub Summable.of_finite Summable.of_finite,
    tsum_mul_pair_sub
      (logDeriv_paperXi_eq_grouped_tsum (K := K) (paperXi_ne_zero_of_dedekindZetaC hs0 hs1 hz)).1
      (logDeriv_paperXi_eq_grouped_tsum (K := K)
        (paperXi_ne_zero_of_dedekindZetaC hsStar0 hsStar1 hzStar)).1,
    Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination landau_stark (K := K) hs0 hs1 hz -
    (η : ℂ) * landau_stark (K := K) hsStar0 hsStar1 hzStar

/-- **Theorem 2.4 (differentiated Landau–Stark–Stechkin identity, complex form,
`\label{Landau-Stark-Stechkin-Derivative}`)**; setting $\eta = 0$ recovers `landau_stark_deriv`. -/
theorem landau_stark_stechkin_deriv {η : ℝ} {s sStar : ℂ}
    (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : dedekindZetaC K s ≠ 0)
    (hsStar0 : 0 < sStar.re) (hsStar1 : sStar ≠ 1) (hzStar : dedekindZetaC K sStar ≠ 0) :
    (0 : ℂ) =
      -(nrRealPlaces K : ℂ) / 4 *
        (Complex.polygamma 1 (s / 2) - (η : ℂ) * Complex.polygamma 1 (sStar / 2)) -
      (nrComplexPlaces K : ℂ) * (Complex.polygamma 1 s - (η : ℂ) * Complex.polygamma 1 sStar) +
      1 / s ^ 2 + 1 / (s - 1) ^ 2 - (η : ℂ) / sStar ^ 2 - (η : ℂ) / (sStar - 1) ^ 2 -
      deriv (logDeriv (dedekindZetaC K)) s + (η : ℂ) * deriv (logDeriv (dedekindZetaC K)) sStar -
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ ^ 2 - (η : ℂ) * (sStar - ρ)⁻¹ ^ 2)) -
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℂ) * ((s - ρ)⁻¹ ^ 2 + (s - starRingEnd ℂ ρ)⁻¹ ^ 2 -
          (η : ℂ) * (sStar - ρ)⁻¹ ^ 2 - (η : ℂ) * (sStar - starRingEnd ℂ ρ)⁻¹ ^ 2)) := by
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  rw [tsum_mul_sub Summable.of_finite Summable.of_finite,
    tsum_mul_pair_sub
      (deriv_logDeriv_paperXi_eq_grouped_tsum (K := K)
        (paperXi_ne_zero_of_dedekindZetaC hs0 hs1 hz)).1
      (deriv_logDeriv_paperXi_eq_grouped_tsum (K := K)
        (paperXi_ne_zero_of_dedekindZetaC hsStar0 hsStar1 hzStar)).1]
  linear_combination landau_stark_deriv (K := K) hs0 hs1 hz -
    (η : ℂ) * landau_stark_deriv (K := K) hsStar0 hsStar1 hzStar

/-- **Theorem 2.4 (Landau–Stark–Stechkin identity, real form for $s, s^* > 1$)**; setting
$\eta = 0$ recovers `landau_stark_real`. -/
theorem landau_stark_stechkin_real {η s sStar : ℝ} (hs : 1 < s) (hsStar : 1 < sStar) :
    (1 - η) * Real.log ((discr K).natAbs : ℝ) =
      (nrRealPlaces K : ℝ) *
        ((1 - η) * Real.log Real.pi - Real.digamma (s / 2) + η * Real.digamma (sStar / 2)) -
      2 / s - 2 / (s - 1) + 2 * η / sStar + 2 * η / (sStar - 1) +
      2 * (nrComplexPlaces K : ℝ) *
        ((1 - η) * Real.log (2 * Real.pi) - Real.digamma s + η * Real.digamma sStar) -
      2 * (logDeriv (dedekindZeta K) s).re + 2 * η * (logDeriv (dedekindZeta K) sStar).re +
      2 * (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) * ((s - ρ.1.re)⁻¹ - η * (sStar - ρ.1.re)⁻¹)) +
      2 * (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (2 * (s - ρ.1.re) / ((s - ρ.1.re) ^ 2 + ρ.1.im ^ 2) -
            2 * η * (sStar - ρ.1.re) / ((sStar - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  have hup_rew : (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
      (2 * (s - ρ.1.re) / ((s - ρ.1.re) ^ 2 + ρ.1.im ^ 2) -
        2 * η * (sStar - ρ.1.re) / ((sStar - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) =
      (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
        (2 * (s - ρ.1.re) / ((s - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) -
      η * (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
        (2 * (sStar - ρ.1.re) / ((sStar - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by
    rw [← tsum_mul_sub (summable_upper_real_zero_inv (K := K) hs)
      (summable_upper_real_zero_inv (K := K) hsStar)]
    exact tsum_congr fun _ ↦ by ring
  rw [tsum_mul_sub Summable.of_finite Summable.of_finite, hup_rew]
  linear_combination landau_stark_real (K := K) hs - η * landau_stark_real (K := K) hsStar

/-- **Theorem 2.4 (differentiated Landau–Stark–Stechkin identity, real form for $s, s^* > 1$)**;
setting $\eta = 0$ recovers `landau_stark_deriv_real`. -/
theorem landau_stark_stechkin_deriv_real {η s sStar : ℝ} (hs : 1 < s) (hsStar : 1 < sStar) :
    (0 : ℝ) =
      -(nrRealPlaces K : ℝ) / 4 *
        (Real.polygamma 1 (s / 2) - η * Real.polygamma 1 (sStar / 2)) -
      (nrComplexPlaces K : ℝ) * (Real.polygamma 1 s - η * Real.polygamma 1 sStar) +
      1 / s ^ 2 + 1 / (s - 1) ^ 2 - η / sStar ^ 2 - η / (sStar - 1) ^ 2 -
      (deriv (logDeriv (dedekindZeta K)) s).re +
      η * (deriv (logDeriv (dedekindZeta K)) sStar).re -
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) * ((s - ρ.1.re)⁻¹ ^ 2 - η * (sStar - ρ.1.re)⁻¹ ^ 2)) -
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (2 * ((s - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((s - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2 -
            2 * η * ((sStar - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
              ((sStar - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2)) := by
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  have hup_rew : (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
      (2 * ((s - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((s - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2 -
        2 * η * ((sStar - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
          ((sStar - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2)) =
      (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
        (2 * ((s - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / ((s - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2)) -
      η * (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) *
        (2 * ((sStar - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
          ((sStar - ρ.1.re) ^ 2 + ρ.1.im ^ 2) ^ 2)) := by
    rw [← tsum_mul_sub (summable_upper_real_zero_inv_sq (K := K) hs)
      (summable_upper_real_zero_inv_sq (K := K) hsStar)]
    exact tsum_congr fun _ ↦ by ring
  rw [tsum_mul_sub Summable.of_finite Summable.of_finite, hup_rew]
  linear_combination landau_stark_deriv_real (K := K) hs -
    η * landau_stark_deriv_real (K := K) hsStar

end LandauStarkStechkin

end Papers.arxiv_2610_16010
