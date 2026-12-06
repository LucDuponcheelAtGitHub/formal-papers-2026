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

public import Papers.arxiv_2610_16010.ComparisonWeight
public import Papers.arxiv_2610_16010.PrimeKernelCalculus
public import Papers.arxiv_2610_16010.OptimisationProblems

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic

/-!
# Symmetrised Identity, Low-Zero Arguments, and Problem A Bridge

Formalizes the symmetrised identity (`\label{eq:Phi-sym-identity}`), the low-zero and
positive-proportion arguments (§4.1–§4.2), and the §5 archimedean/prime decomposition and
`ProblemA` consequences in Trudgian and Zuniga-Alterman (`arXiv:2610.16010v2`) under standard
Lean axioms.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §4 (`\label{eq:Phi-sym-identity}`): `upperRightZeros`, `upperHalfZeros`, `realRightZeros`,
  `realHalfZeros`, `identity_phi_sym`.
* §4.1–§4.2 (`\label{Argument:1}`, `\label{Hoffstein:negative}`, `\label{Hoffstein:positive}`):
  `high_zero_contrib_nonpos`, `firstZeroHeight_lt_of_low_zero_argument`,
  `nonnegZeroCount_ge_of_combinedF_ge`, `exists_pos_proportion_nonnegZeroCount`.
* §5 (`\label{expression}`, `\label{def:P}`): `primeContribP`, `combinedF_eq_arch_plus_prime`,
  `primeContribP_eq_tsum_primeTermXi`, `primeContribP_nonneg_of_xi_nonneg`,
  `firstZeroHeight_lt_of_problemA`, `exists_degree_bound_of_problemA`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Module NumberField NumberField.Hecke
  NumberField.InfinitePlace Set TauCeti Topology
open scoped ComplexConjugate NumberField

namespace Papers.arxiv_2610_16010

/-! ### 1. Symmetrised Weight Identity (§4) -/

section SymmetrisedIdentities

/-- Non-trivial zeros in the upper half-plane with $1/2 < \beta < 1$. -/
def upperRightZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ upperNontrivialZeros K | 1 / 2 < ρ.re}

/-- Definitional unfolding of `upperRightZeros`. -/
theorem upperRightZeros_def (K : Type*) [Field K] [NumberField K] :
    upperRightZeros K = {ρ ∈ upperNontrivialZeros K | 1 / 2 < ρ.re} := by rfl

/-- Membership characterization for `upperRightZeros`. -/
@[simp] theorem mem_upperRightZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ upperRightZeros K ↔ ρ ∈ upperNontrivialZeros K ∧ 1 / 2 < ρ.re := by rfl

/-- Non-trivial zeros on the upper critical line $\rho = 1/2 + i \gamma$, $\gamma > 0$. -/
def upperHalfZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ upperNontrivialZeros K | ρ.re = 1 / 2}

/-- Definitional unfolding of `upperHalfZeros`. -/
theorem upperHalfZeros_def (K : Type*) [Field K] [NumberField K] :
    upperHalfZeros K = {ρ ∈ upperNontrivialZeros K | ρ.re = 1 / 2} := by rfl

/-- Membership characterization for `upperHalfZeros`. -/
@[simp] theorem mem_upperHalfZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ upperHalfZeros K ↔ ρ ∈ upperNontrivialZeros K ∧ ρ.re = 1 / 2 := by rfl

/-- Real non-trivial zeros strictly to the right of $1/2$: $\rho = \beta \in (1/2, 1)$. -/
def realRightZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ realNontrivialZeros K | 1 / 2 < ρ.re}

/-- Definitional unfolding of `realRightZeros`. -/
theorem realRightZeros_def (K : Type*) [Field K] [NumberField K] :
    realRightZeros K = {ρ ∈ realNontrivialZeros K | 1 / 2 < ρ.re} := by rfl

/-- Membership characterization for `realRightZeros`. -/
@[simp] theorem mem_realRightZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ realRightZeros K ↔ ρ ∈ realNontrivialZeros K ∧ 1 / 2 < ρ.re := by rfl

/-- Real non-trivial zeros at the central point $\rho = 1/2$. -/
def realHalfZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ realNontrivialZeros K | ρ.re = 1 / 2}

/-- Definitional unfolding of `realHalfZeros`. -/
theorem realHalfZeros_def (K : Type*) [Field K] [NumberField K] :
    realHalfZeros K = {ρ ∈ realNontrivialZeros K | ρ.re = 1 / 2} := by rfl

/-- Membership characterization for `realHalfZeros`. -/
@[simp] theorem mem_realHalfZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ realHalfZeros K ↔ ρ ∈ realNontrivialZeros K ∧ ρ.re = 1 / 2 := by rfl

private def upperLeftZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ upperNontrivialZeros K | ρ.re < 1 / 2}

private def realLeftZeros (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {ρ ∈ realNontrivialZeros K | ρ.re < 1 / 2}

private def equivUpperRightLeft (K : Type*) [Field K] [NumberField K] :
    upperRightZeros K ≃ upperLeftZeros K where
  toFun ρ := ⟨1 - starRingEnd ℂ ρ.1, by
    have hmem := mem_upperRightZeros_iff.mp ρ.2
    have hup := mem_upperNontrivialZeros_iff.mp hmem.1
    exact ⟨mem_upperNontrivialZeros_iff.mpr
      ⟨mem_nontrivialZeros_one_sub_iff.mpr (mem_nontrivialZeros_conj_iff.mpr hup.1),
        by simp [hup.2]⟩, by simp; linarith [hmem.2]⟩⟩
  invFun ρ := ⟨1 - starRingEnd ℂ ρ.1, by
    have hup := mem_upperNontrivialZeros_iff.mp ρ.2.1
    exact mem_upperRightZeros_iff.mpr ⟨mem_upperNontrivialZeros_iff.mpr
      ⟨mem_nontrivialZeros_one_sub_iff.mpr (mem_nontrivialZeros_conj_iff.mpr hup.1),
        by simp [hup.2]⟩, by simp; linarith [ρ.2.2]⟩⟩
  left_inv ρ := by ext; simp [map_sub, map_one]
  right_inv ρ := by ext; simp [map_sub, map_one]

private def equivRealRightLeft (K : Type*) [Field K] [NumberField K] :
    realRightZeros K ≃ realLeftZeros K where
  toFun ρ := ⟨1 - ρ.1, by
    have hmem := mem_realRightZeros_iff.mp ρ.2
    have hre := mem_realNontrivialZeros_iff.mp hmem.1
    exact ⟨mem_realNontrivialZeros_iff.mpr
      ⟨mem_nontrivialZeros_one_sub_iff.mpr hre.1, by simp [hre.2]⟩, by simp; linarith [hmem.2]⟩⟩
  invFun ρ := ⟨1 - ρ.1, by
    have hre := mem_realNontrivialZeros_iff.mp ρ.2.1
    exact mem_realRightZeros_iff.mpr ⟨mem_realNontrivialZeros_iff.mpr
      ⟨mem_nontrivialZeros_one_sub_iff.mpr hre.1, by simp [hre.2]⟩, by simp; linarith [ρ.2.2]⟩⟩
  left_inv ρ := by ext; simp
  right_inv ρ := by ext; simp

private lemma summable_subtype_of_subset (f : ℂ → ℝ) {S T : Set ℂ}
    (hST : S ⊆ T) (hT : Summable fun x : T ↦ f x) :
    Summable fun x : S ↦ f x :=
  hT.comp_injective (i := fun x : S ↦ (⟨x.1, hST x.2⟩ : T))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → ℂ) h))

/-- Summability of the symmetrised weight $\Omega_{\boldsymbol{\sigma}}$ over
`upperRightZeros K`. -/
theorem summable_upperRight_omegaWeight {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    Summable fun ρ : upperRightZeros K ↦
      (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re ρ.1.im h η := by
  let f : ℂ → ℝ := fun ρ ↦ (zeroMult K ρ : ℝ) * phiWeight σ ρ.re ρ.im h η
  have hup : Summable fun ρ : upperNontrivialZeros K ↦ f ρ :=
    summable_upper_phiWeight (K := K) (η := η) h0 h01 h2 hh
  have hR := summable_subtype_of_subset f (fun _ hρ ↦ (mem_upperRightZeros_iff.mp hρ).1) hup
  have hL := summable_subtype_of_subset f (S := upperLeftZeros K) (fun _ hρ ↦ hρ.1) hup
  have hL' : Summable fun ρ : upperRightZeros K ↦
      (zeroMult K ρ : ℝ) * phiWeight σ (1 - ρ.1.re) ρ.1.im h η := by
    refine ((equivUpperRightLeft K).summable_iff.mpr hL).congr fun ρ ↦ ?_
    simp only [Function.comp_apply, f, equivUpperRightLeft, Equiv.coe_fn_mk, zeroMult_one_sub,
      zeroMult_conj, Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im,
      Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
  exact (hR.add hL').congr fun _ ↦ by dsimp [f]; rw [omegaWeight_def]; ring

/-- Summability of the symmetrised weight $\Omega_{\boldsymbol{\sigma}}$ over
`upperHalfZeros K`. -/
theorem summable_upperHalf_omegaWeight {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    Summable fun ρ : upperHalfZeros K ↦
      (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.1.im h η := by
  let f : ℂ → ℝ := fun ρ ↦ (zeroMult K ρ : ℝ) * phiWeight σ ρ.re ρ.im h η
  have hH := summable_subtype_of_subset f (fun _ hρ ↦ (mem_upperHalfZeros_iff.mp hρ).1)
    (summable_upper_phiWeight (K := K) (η := η) h0 h01 h2 hh)
  exact (hH.mul_left 2).congr fun ρ ↦ by
    dsimp [f]; rw [omegaWeight_half, (mem_upperHalfZeros_iff.mp ρ.2).2]; ring

private lemma tsum_split_three_re (f : ℂ → ℝ) {A : Set ℂ}
    (hA : Summable fun x : A ↦ f x) :
    (∑' x : A, f x) =
      (∑' x : {z ∈ A | 1 / 2 < z.re}, f x) +
      (∑' x : {z ∈ A | z.re < 1 / 2}, f x) +
      (∑' x : {z ∈ A | z.re = 1 / 2}, f x) := by
  let R : Set ℂ := {z ∈ A | 1 / 2 < z.re}
  let L : Set ℂ := {z ∈ A | z.re < 1 / 2}
  let H : Set ℂ := {z ∈ A | z.re = 1 / 2}
  have hRL : Disjoint R L := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  have hRLH : Disjoint (R ∪ L) H := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with h1 | h1 <;> linarith [h1.2, h2.2]
  have hU : A = (R ∪ L) ∪ H := by
    ext z; constructor
    · intro hz
      rcases lt_trichotomy z.re (1 / 2) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hz, hlt⟩)
      · exact Or.inr ⟨hz, heq⟩
      · exact Or.inl (Or.inl ⟨hz, hgt⟩)
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  have hR := summable_subtype_of_subset f (S := R) (fun _ h ↦ h.1) hA
  have hL := summable_subtype_of_subset f (S := L) (fun _ h ↦ h.1) hA
  have hH := summable_subtype_of_subset f (S := H) (fun _ h ↦ h.1) hA
  have hRL_sum := summable_subtype_of_subset f (S := R ∪ L) (by rintro _ (h | h) <;> exact h.1) hA
  calc (∑' x : A, f x)
      = ∑' x : ((R ∪ L) ∪ H : Set ℂ), f x := by conv_lhs => rw [hU]
    _ = (∑' x : (R ∪ L : Set ℂ), f x) + (∑' x : H, f x) :=
        Summable.tsum_union_of_disjoint hRLH hRL_sum hH
    _ = (∑' x : R, f x) + (∑' x : L, f x) + (∑' x : H, f x) := by
        rw [Summable.tsum_union_of_disjoint hRL hR hL]

/-- **Symmetrised comparison-weight identity (`\label{eq:Phi-sym-identity}`)**: grouping zeros
into functional-equation pairs $\rho$ and $1 - \bar{\rho}$ (and $\rho$ and $1 - \rho$ on the real
axis) yields the 4-term $\Omega_{\boldsymbol{\sigma}}$ identity. -/
theorem identity_phi_sym {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    (∑' ρ : upperRightZeros K, (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re ρ.1.im h η) +
      (1 / 2) * (∑' ρ : upperHalfZeros K,
        (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.1.im h η) +
      (1 / 2) * (∑' ρ : realRightZeros K,
        (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re 0 h η) +
      (1 / 4) * (∑' ρ : realHalfZeros K,
        (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) 0 h η) =
      combinedF K σ h η := by
  rw [← identity_five (K := K) (η := η) h0 h01 h2 hh]
  let f : ℂ → ℝ := fun ρ ↦ (zeroMult K ρ : ℝ) * phiWeight σ ρ.re ρ.im h η
  let g : ℂ → ℝ := fun ρ ↦ (zeroMult K ρ : ℝ) * phiWeight σ ρ.re 0 h η
  have hup : Summable fun ρ : upperNontrivialZeros K ↦ f ρ :=
    summable_upper_phiWeight (K := K) (η := η) h0 h01 h2 hh
  have hup_split := tsum_split_three_re f hup
  have hR_up := summable_subtype_of_subset f (fun _ hρ ↦ (mem_upperRightZeros_iff.mp hρ).1) hup
  have hL_up := summable_subtype_of_subset f (S := upperLeftZeros K) (fun _ hρ ↦ hρ.1) hup
  have hL_up_eq : (∑' ρ : upperLeftZeros K, f ρ) =
      ∑' ρ : upperRightZeros K, (zeroMult K ρ : ℝ) * phiWeight σ (1 - ρ.1.re) ρ.1.im h η := by
    rw [← (equivUpperRightLeft K).tsum_eq]
    exact tsum_congr fun ρ ↦ by
      simp only [f, equivUpperRightLeft, Equiv.coe_fn_mk, zeroMult_one_sub, zeroMult_conj,
        Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im, Complex.one_im,
        Complex.conj_im, zero_sub, neg_neg]
  have hL_up_sum : Summable fun ρ : upperRightZeros K ↦
      (zeroMult K ρ : ℝ) * phiWeight σ (1 - ρ.1.re) ρ.1.im h η :=
    ((equivUpperRightLeft K).summable_iff.mpr hL_up).congr fun _ ↦ by
      simp only [Function.comp_apply, f, equivUpperRightLeft, Equiv.coe_fn_mk, zeroMult_one_sub,
        zeroMult_conj, Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im,
        Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
  have hup_right : (∑' ρ : upperRightZeros K, f ρ) + (∑' ρ : upperLeftZeros K, f ρ) =
      ∑' ρ : upperRightZeros K, (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re ρ.1.im h η := by
    rw [hL_up_eq, ← hR_up.tsum_add hL_up_sum]
    exact tsum_congr fun _ ↦ by dsimp [f]; rw [omegaWeight_def]; ring
  have hup_half : (∑' ρ : upperHalfZeros K, f ρ) =
      (1 / 2) * (∑' ρ : upperHalfZeros K,
        (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.1.im h η) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ ↦ by
      dsimp [f]; rw [(mem_upperHalfZeros_iff.mp ρ.2).2, omegaWeight_half]; ring
  have hre_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  have hre_sum : Summable fun ρ : realNontrivialZeros K ↦ g ρ := Summable.of_finite
  have hre_split := tsum_split_three_re g hre_sum
  have hR_re := summable_subtype_of_subset g (fun _ hρ ↦ (mem_realRightZeros_iff.mp hρ).1) hre_sum
  have hL_re := summable_subtype_of_subset g (S := realLeftZeros K) (fun _ hρ ↦ hρ.1) hre_sum
  have hL_re_eq : (∑' ρ : realLeftZeros K, g ρ) =
      ∑' ρ : realRightZeros K, (zeroMult K ρ : ℝ) * phiWeight σ (1 - ρ.1.re) 0 h η := by
    rw [← (equivRealRightLeft K).tsum_eq]
    exact tsum_congr fun _ ↦ by
      simp only [g, equivRealRightLeft, Equiv.coe_fn_mk, zeroMult_one_sub, Complex.sub_re,
        Complex.one_re]
  have hL_re_sum : Summable fun ρ : realRightZeros K ↦
      (zeroMult K ρ : ℝ) * phiWeight σ (1 - ρ.1.re) 0 h η :=
    ((equivRealRightLeft K).summable_iff.mpr hL_re).congr fun _ ↦ by
      simp only [Function.comp_apply, g, equivRealRightLeft, Equiv.coe_fn_mk, zeroMult_one_sub,
        Complex.sub_re, Complex.one_re]
  have hre_right : (∑' ρ : realRightZeros K, g ρ) + (∑' ρ : realLeftZeros K, g ρ) =
      ∑' ρ : realRightZeros K, (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re 0 h η := by
    rw [hL_re_eq, ← hR_re.tsum_add hL_re_sum]
    exact tsum_congr fun _ ↦ by dsimp [g]; rw [omegaWeight_def]; ring
  have hre_half : (∑' ρ : realHalfZeros K, g ρ) =
      (1 / 2) * (∑' ρ : realHalfZeros K,
        (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) 0 h η) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ ↦ by
      dsimp [g]; rw [(mem_realHalfZeros_iff.mp ρ.2).2, omegaWeight_half]; ring
  change _ = (∑' ρ : upperNontrivialZeros K, f ρ) + (1 / 2) * (∑' ρ : realNontrivialZeros K, g ρ)
  rw [hup_split, hre_split]
  change _ = ((∑' ρ : upperRightZeros K, f ρ) + (∑' ρ : upperLeftZeros K, f ρ) +
      (∑' ρ : upperHalfZeros K, f ρ)) +
    (1 / 2) * ((∑' ρ : realRightZeros K, g ρ) + (∑' ρ : realLeftZeros K, g ρ) +
      (∑' ρ : realHalfZeros K, g ρ))
  rw [hup_right, hup_half, hre_right, hre_half]; ring

end SymmetrisedIdentities

/-! ### 6. Low-Zero Argument and Qualitative Bound (§4.1–§4.2) -/

section LowZeroArguments

/-- **High-zero non-positivity (`\label{Hoffstein:negative}`)**: pointwise non-positivity of
$\Omega_{\boldsymbol{\sigma}}$ on $[1/2, 1) \times [T, \infty)$ implies that zeros with
$\gamma \ge T$ contribute non-positively to the symmetrised identity. -/
theorem high_zero_contrib_nonpos {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (homega : ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0) :
    (∑' ρ : {ρ ∈ upperRightZeros K | T ≤ ρ.im},
        (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re ρ.1.im h η) +
      (1 / 2) * (∑' ρ : {ρ ∈ upperHalfZeros K | T ≤ ρ.im},
        (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.1.im h η) ≤ 0 := by
  have h1 : (∑' ρ : {ρ ∈ upperRightZeros K | T ≤ ρ.im},
      (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re ρ.1.im h η) ≤ 0 :=
    tsum_nonpos fun ρ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (homega ρ.1.re ⟨(mem_upperRightZeros_iff.mp ρ.2.1).2.le,
        (mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp
          (mem_upperRightZeros_iff.mp ρ.2.1).1).1).2.1⟩ ρ.1.im ρ.2.2)
  have h2 : (∑' ρ : {ρ ∈ upperHalfZeros K | T ≤ ρ.im},
      (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.1.im h η) ≤ 0 :=
    tsum_nonpos fun ρ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (homega (1 / 2) ⟨le_rfl, by norm_num⟩ ρ.1.im ρ.2.2)
  linarith

/-- **Low-zero existence (§4.1, `\label{Argument:1}`)**: if $\Omega_{\boldsymbol{\sigma}} \le 0$
above height $T > 0$ and the combined functional is strictly positive, then $\zeta_K$ has a
non-trivial zero $\rho$ with $|\mathrm{Im}\,\rho| < T$. -/
theorem exists_nontrivialZero_abs_im_lt_of_low_zero_argument
    {K : Type*} [Field K] [NumberField K] {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) (hT : 0 < T)
    (homega : ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0)
    (hF : 0 < combinedF K σ h η) :
    ∃ ρ ∈ nontrivialZeros K, |ρ.im| < T := by
  by_contra hno
  push Not at hno
  have hsym := identity_phi_sym (K := K) (η := η) h0 h01 h2 hh
  have hUR : (∑' ρ : upperRightZeros K,
      (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re ρ.1.im h η) ≤ 0 := by
    refine tsum_nonpos fun ρ ↦ ?_
    have hmem := mem_upperRightZeros_iff.mp ρ.2
    have hup := mem_upperNontrivialZeros_iff.mp hmem.1
    have hγ : T ≤ ρ.1.im := by have := hno ρ.1 hup.1; rwa [abs_of_pos hup.2] at this
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (homega ρ.1.re ⟨hmem.2.le, (mem_nontrivialZeros_iff.mp hup.1).2.1⟩ ρ.1.im hγ)
  have hUH : (∑' ρ : upperHalfZeros K,
      (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.1.im h η) ≤ 0 := by
    refine tsum_nonpos fun ρ ↦ ?_
    have hup := mem_upperNontrivialZeros_iff.mp (mem_upperHalfZeros_iff.mp ρ.2).1
    have hγ : T ≤ ρ.1.im := by have := hno ρ.1 hup.1; rwa [abs_of_pos hup.2] at this
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (homega (1 / 2) ⟨le_rfl, by norm_num⟩ ρ.1.im hγ)
  have hRR : (∑' ρ : realRightZeros K,
      (zeroMult K ρ : ℝ) * omegaWeight σ ρ.1.re 0 h η) = 0 := by
    have : IsEmpty (realRightZeros K) := ⟨fun ρ ↦ by
      have hre := mem_realNontrivialZeros_iff.mp (mem_realRightZeros_iff.mp ρ.2).1
      have := hno ρ.1 hre.1; rw [hre.2, abs_zero] at this; linarith⟩
    exact tsum_empty
  have hRH : (∑' ρ : realHalfZeros K,
      (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) 0 h η) = 0 := by
    have : IsEmpty (realHalfZeros K) := ⟨fun ρ ↦ by
      have hre := mem_realNontrivialZeros_iff.mp (mem_realHalfZeros_iff.mp ρ.2).1
      have := hno ρ.1 hre.1; rw [hre.2, abs_zero] at this; linarith⟩
    exact tsum_empty
  linarith

/-- **Low-zero height bound (§4.1)**: under `\label{Hoffstein:negative}` and
`\label{Hoffstein:positive}`, the lowest zero height satisfies $h(K) < T$. -/
theorem firstZeroHeight_lt_of_low_zero_argument
    {K : Type*} [Field K] [NumberField K] {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) (hT : 0 < T)
    (homega : ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0)
    (hF : 0 < combinedF K σ h η) :
    firstZeroHeight K < T := by
  obtain ⟨ρ, hρ, hlt⟩ :=
    exists_nontrivialZero_abs_im_lt_of_low_zero_argument h0 h01 h2 hh hT homega hF
  exact lt_of_le_of_lt ((isLeast_firstZeroHeight K).2 ⟨ρ, hρ, rfl⟩) hlt

/-- Compactness bound (§4.2): there exists $c_T(\boldsymbol{\sigma}; h, \eta) > 0$ bounding
$|\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)|$ uniformly on
$[1/2, 1] \times [0, T]$. -/
theorem exists_pos_bound_omegaWeight {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    ∃ c > 0, ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc (0 : ℝ) T,
      |omegaWeight σ β γ h η| ≤ c := by
  have hcomp : IsCompact (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ omegaWeight σ p.1 p.2 h η)
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T) :=
    (continuousOn_omegaWeight h0 h01 h2 hh).mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun β hβ γ hγ ↦ ?_⟩
  have hbd := hM (β, γ) ⟨hβ, hγ⟩
  rw [Real.norm_eq_abs] at hbd
  exact hbd.trans (le_max_left M 1)

private lemma low_zero_split_le (f : ℂ → ℝ) {S : Set ℂ} {T : ℝ}
    (hsum : Summable fun ρ : S ↦ f ρ)
    (hhigh : ∀ ρ ∈ S, T ≤ ρ.im → f ρ ≤ 0) :
    (∑' ρ : S, f ρ) ≤ ∑' ρ : {ρ ∈ S | ρ.im < T}, f ρ := by
  have hdisj : Disjoint {ρ ∈ S | ρ.im < T} {ρ ∈ S | T ≤ ρ.im} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2
  have hunion : S = {ρ ∈ S | ρ.im < T} ∪ {ρ ∈ S | T ≤ ρ.im} := by
    ext ρ; constructor
    · intro hρ
      rcases lt_or_ge ρ.im T with hlt | hge
      · exact Or.inl ⟨hρ, hlt⟩
      · exact Or.inr ⟨hρ, hge⟩
    · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
  have hlow := summable_subtype_of_subset f (S := {ρ ∈ S | ρ.im < T}) (fun _ h ↦ h.1) hsum
  have hhi := summable_subtype_of_subset f (S := {ρ ∈ S | T ≤ ρ.im}) (fun _ h ↦ h.1) hsum
  calc (∑' ρ : S, f ρ)
      = ∑' ρ : ({ρ ∈ S | ρ.im < T} ∪ {ρ ∈ S | T ≤ ρ.im} : Set ℂ), f ρ := by
          conv_lhs => rw [hunion]
    _ = (∑' ρ : {ρ ∈ S | ρ.im < T}, f ρ) + (∑' ρ : {ρ ∈ S | T ≤ ρ.im}, f ρ) :=
        Summable.tsum_union_of_disjoint hdisj hlow hhi
    _ ≤ ∑' ρ : {ρ ∈ S | ρ.im < T}, f ρ :=
        add_le_of_nonpos_right (tsum_nonpos fun ρ ↦ hhigh ρ.1 ρ.2.1 ρ.2.2)

private lemma scaled_tsum_le_finset_sum {S : Set ℂ} (hfin : S.Finite)
    (f g : ℂ → ℝ) {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c)
    (hg : ∀ ρ ∈ S, 0 ≤ g ρ) (hbd : ∀ ρ ∈ S, f ρ ≤ c * g ρ) :
    a * (∑' ρ : S, f ρ) ≤ c * ∑ ρ ∈ hfin.toFinset, g ρ := by
  classical
  have : Fintype S := hfin.fintype
  rw [tsum_fintype]
  have heq : (∑ ρ : S, f ρ) = ∑ ρ ∈ hfin.toFinset, f ρ :=
    Finset.sum_nbij (fun ρ : S ↦ (ρ : ℂ)) (fun ρ _ ↦ hfin.mem_toFinset.mpr ρ.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ρ hρ ↦ ⟨⟨ρ, hfin.mem_toFinset.mp hρ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [heq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  have hρS := hfin.mem_toFinset.mp hρ
  have h1 := hbd ρ hρS
  have h2 := mul_nonneg hc (hg ρ hρS)
  nlinarith

/-- **Qualitative low-zero bound (§4.2)**: counting zeros with $0 \le \gamma \le T$
(`nonnegZeroCount K T`, which includes any real zeros $\gamma = 0$), any uniform bound $c_T$ on
$|\Omega_{\boldsymbol{\sigma}}|$ over $[1/2, 1] \times [0, T]$ yields
$\mathrm{combinedF}_K(\boldsymbol{\sigma}; h, \eta) \le c_T \cdot N_K^{\ge 0}(T)$. -/
theorem nonnegZeroCount_ge_of_combinedF_ge {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η T c_T : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) (hT : 0 < T)
    (homega : ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0)
    (hc_nn : 0 ≤ c_T)
    (hc_bound : ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc (0 : ℝ) T,
      |omegaWeight σ β γ h η| ≤ c_T) :
    combinedF K σ h η ≤ c_T * (nonnegZeroCount K T : ℝ) := by
  classical
  rw [← identity_phi_sym (K := K) (η := η) h0 h01 h2 hh]
  let S₁ : Set ℂ := {ρ ∈ upperRightZeros K | ρ.im < T}
  let S₂ : Set ℂ := {ρ ∈ upperHalfZeros K | ρ.im < T}
  let S₃ : Set ℂ := realRightZeros K
  let S₄ : Set ℂ := realHalfZeros K
  have hUR_le := low_zero_split_le (fun ρ ↦ (zeroMult K ρ : ℝ) * omegaWeight σ ρ.re ρ.im h η)
    (S := upperRightZeros K) (T := T)
    (summable_upperRight_omegaWeight (K := K) (η := η) h0 h01 h2 hh)
    (fun ρ hρ hγ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (homega ρ.re
        ⟨hρ.2.le, (mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp hρ.1).1).2.1⟩
        ρ.im hγ))
  have hUH_le := low_zero_split_le (fun ρ ↦ (zeroMult K ρ : ℝ) * omegaWeight σ (1 / 2) ρ.im h η)
    (S := upperHalfZeros K) (T := T)
    (summable_upperHalf_omegaWeight (K := K) (η := η) h0 h01 h2 hh)
    (fun ρ _ hγ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (homega (1 / 2) ⟨le_rfl, by norm_num⟩ ρ.im hγ))
  have hS₁_sub : S₁ ⊆ nonnegZerosLE K T := fun ρ hρ ↦ by
    have hup := mem_upperNontrivialZeros_iff.mp (mem_upperRightZeros_iff.mp hρ.1).1
    exact mem_nonnegZerosLE_iff.mpr ⟨hup.1, hup.2.le, hρ.2.le⟩
  have hS₂_sub : S₂ ⊆ nonnegZerosLE K T := fun ρ hρ ↦ by
    have hup := mem_upperNontrivialZeros_iff.mp (mem_upperHalfZeros_iff.mp hρ.1).1
    exact mem_nonnegZerosLE_iff.mpr ⟨hup.1, hup.2.le, hρ.2.le⟩
  have hS₃_sub : S₃ ⊆ nonnegZerosLE K T := fun ρ hρ ↦ by
    have hre := mem_realNontrivialZeros_iff.mp (mem_realRightZeros_iff.mp hρ).1
    exact mem_nonnegZerosLE_iff.mpr ⟨hre.1, hre.2.ge, hre.2.le.trans hT.le⟩
  have hS₄_sub : S₄ ⊆ nonnegZerosLE K T := fun ρ hρ ↦ by
    have hre := mem_realNontrivialZeros_iff.mp (mem_realHalfZeros_iff.mp hρ).1
    exact mem_nonnegZerosLE_iff.mpr ⟨hre.1, hre.2.ge, hre.2.le.trans hT.le⟩
  have hfin_all := nonnegZerosLE_finite K T
  have hfin₁ : S₁.Finite := hfin_all.subset hS₁_sub
  have hfin₂ : S₂.Finite := hfin_all.subset hS₂_sub
  have hfin₃ : S₃.Finite := hfin_all.subset hS₃_sub
  have hfin₄ : S₄.Finite := hfin_all.subset hS₄_sub
  let m : ℂ → ℝ := fun ρ ↦ (zeroMult K ρ : ℝ)
  have hm : ∀ (S : Set ℂ), ∀ ρ ∈ S, 0 ≤ m ρ := fun _ _ _ ↦ Nat.cast_nonneg _
  have hb₁ := scaled_tsum_le_finset_sum hfin₁
    (fun ρ ↦ m ρ * omegaWeight σ ρ.re ρ.im h η) m zero_le_one le_rfl hc_nn (hm S₁) fun ρ hρ ↦ by
      have hmem := mem_upperRightZeros_iff.mp hρ.1
      have hup := mem_upperNontrivialZeros_iff.mp hmem.1
      have hw := (le_abs_self _).trans
        (hc_bound ρ.re ⟨hmem.2.le, (mem_nontrivialZeros_iff.mp hup.1).2.1.le⟩
          ρ.im ⟨hup.2.le, hρ.2.le⟩)
      nlinarith [hm S₁ ρ hρ]
  have hb₂ := scaled_tsum_le_finset_sum hfin₂
    (fun ρ ↦ m ρ * omegaWeight σ (1 / 2) ρ.im h η) m (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hc_nn (hm S₂) fun ρ hρ ↦ by
      have hup := mem_upperNontrivialZeros_iff.mp (mem_upperHalfZeros_iff.mp hρ.1).1
      have hw := (le_abs_self _).trans
        (hc_bound (1 / 2) ⟨le_rfl, by norm_num⟩ ρ.im ⟨hup.2.le, hρ.2.le⟩)
      nlinarith [hm S₂ ρ hρ]
  have hb₃ := scaled_tsum_le_finset_sum hfin₃
    (fun ρ ↦ m ρ * omegaWeight σ ρ.re 0 h η) m (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hc_nn (hm S₃) fun ρ hρ ↦ by
      have hmem := mem_realRightZeros_iff.mp hρ
      have hw := (le_abs_self _).trans
        (hc_bound ρ.re ⟨hmem.2.le, (mem_nontrivialZeros_iff.mp
          (mem_realNontrivialZeros_iff.mp hmem.1).1).2.1.le⟩ 0 ⟨le_rfl, hT.le⟩)
      nlinarith [hm S₃ ρ hρ]
  have hb₄ := scaled_tsum_le_finset_sum hfin₄
    (fun ρ ↦ m ρ * omegaWeight σ (1 / 2) 0 h η) m (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num) hc_nn (hm S₄) fun ρ hρ ↦ by
      have hw := (le_abs_self _).trans (hc_bound (1 / 2) ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, hT.le⟩)
      nlinarith [hm S₄ ρ hρ]
  have hd12 : Disjoint hfin₁.toFinset hfin₂.toFinset := by
    rw [Finset.disjoint_left]; intro ρ h1 h2
    linarith [(mem_upperRightZeros_iff.mp (hfin₁.mem_toFinset.mp h1).1).2,
      (mem_upperHalfZeros_iff.mp (hfin₂.mem_toFinset.mp h2).1).2]
  have hd12_3 : Disjoint (hfin₁.toFinset ∪ hfin₂.toFinset) hfin₃.toFinset := by
    rw [Finset.disjoint_left]; intro ρ h12 h3
    have h3' := (mem_realNontrivialZeros_iff.mp
      (mem_realRightZeros_iff.mp (hfin₃.mem_toFinset.mp h3)).1).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · linarith [(mem_upperNontrivialZeros_iff.mp
        (mem_upperRightZeros_iff.mp (hfin₁.mem_toFinset.mp h1).1).1).2]
    · linarith [(mem_upperNontrivialZeros_iff.mp
        (mem_upperHalfZeros_iff.mp (hfin₂.mem_toFinset.mp h2).1).1).2]
  have hd123_4 : Disjoint (hfin₁.toFinset ∪ hfin₂.toFinset ∪ hfin₃.toFinset) hfin₄.toFinset := by
    rw [Finset.disjoint_left]; intro ρ h123 h4
    have h4m := mem_realHalfZeros_iff.mp (hfin₄.mem_toFinset.mp h4)
    have h4im := (mem_realNontrivialZeros_iff.mp h4m.1).2
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · linarith [(mem_upperNontrivialZeros_iff.mp
          (mem_upperRightZeros_iff.mp (hfin₁.mem_toFinset.mp h1).1).1).2]
      · linarith [(mem_upperNontrivialZeros_iff.mp
          (mem_upperHalfZeros_iff.mp (hfin₂.mem_toFinset.mp h2).1).1).2]
    · linarith [(mem_realRightZeros_iff.mp (hfin₃.mem_toFinset.mp h3)).2, h4m.2]
  have hsub_all :
      hfin₁.toFinset ∪ hfin₂.toFinset ∪ hfin₃.toFinset ∪ hfin₄.toFinset ⊆ hfin_all.toFinset := by
    intro ρ hρ; rw [hfin_all.mem_toFinset]
    simp only [Finset.mem_union] at hρ
    rcases hρ with ((h1 | h2) | h3) | h4
    · exact hS₁_sub (hfin₁.mem_toFinset.mp h1)
    · exact hS₂_sub (hfin₂.mem_toFinset.mp h2)
    · exact hS₃_sub (hfin₃.mem_toFinset.mp h3)
    · exact hS₄_sub (hfin₄.mem_toFinset.mp h4)
  have hcount_sum :
      (∑ ρ ∈ hfin₁.toFinset, m ρ) + (∑ ρ ∈ hfin₂.toFinset, m ρ) +
        (∑ ρ ∈ hfin₃.toFinset, m ρ) + (∑ ρ ∈ hfin₄.toFinset, m ρ) ≤
        (nonnegZeroCount K T : ℝ) := by
    rw [nonnegZeroCount_def, finsum_mem_eq_finite_toFinset_sum _ hfin_all, Nat.cast_sum,
      ← Finset.sum_union hd12, ← Finset.sum_union hd12_3, ← Finset.sum_union hd123_4]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦ Nat.cast_nonneg _
  have hmul_count := mul_le_mul_of_nonneg_left hcount_sum hc_nn
  linarith

/-- **Positive proportion of low-lying zeros (§4.2)**: if $\Omega_{\boldsymbol{\sigma}} \le 0$
above height $T > 0$, then there exists $C > 0$ depending only on $(\boldsymbol{\sigma}, h, \eta,
T)$ such that any linear lower bound $c_0 n_K - B \le \mathrm{combinedF}_K$ implies
$(c_0 n_K - B) / C \le N_K^{\ge 0}(T)$. -/
theorem exists_pos_proportion_nonnegZeroCount.{u} {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) (hT : 0 < T)
    (homega : ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ γ : ℝ, T ≤ γ → omegaWeight σ β γ h η ≤ 0) :
    ∃ C > 0, ∀ (K : Type u) [Field K] [NumberField K] (c₀ B : ℝ),
      c₀ * (finrank ℚ K : ℝ) - B ≤ combinedF K σ h η →
        (c₀ * (finrank ℚ K : ℝ) - B) / C ≤ (nonnegZeroCount K T : ℝ) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_pos_bound_omegaWeight h0 h01 h2 hh
  refine ⟨C, hC_pos, fun K _ _ c₀ B hlow ↦ ?_⟩
  rw [div_le_iff₀ hC_pos, mul_comm _ C]
  exact hlow.trans (nonnegZeroCount_ge_of_combinedF_ge h0 h01 h2 hh hT homega hC_pos.le hC_bd)

end LowZeroArguments

/-! ### 7. §5 Decomposition and Consequences of `ProblemA` -/

section DecompositionAndProblemA

/-- The prime-ideal contribution $P(\boldsymbol{\sigma}; h, \eta)$ to `\label{expression}`
(`\label{def:P}`). -/
def primeContribP (K : Type*) [Field K] [NumberField K]
    (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  -(σ.2.1 - σ.1) *
      ((logDeriv (dedekindZeta K) (σ.1 : ℂ)).re -
        η * (logDeriv (dedekindZeta K) ((σ.1 + h : ℝ) : ℂ)).re) +
    Real.log ((dedekindZeta K (σ.2.1 : ℂ)).re / (dedekindZeta K (σ.1 : ℂ)).re) -
    η * Real.log ((dedekindZeta K ((σ.2.1 + h : ℝ) : ℂ)).re /
      (dedekindZeta K ((σ.1 + h : ℝ) : ℂ)).re) -
    (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
      ((deriv (logDeriv (dedekindZeta K)) (σ.2.2 : ℂ)).re -
        η * (deriv (logDeriv (dedekindZeta K)) ((σ.2.2 + h : ℝ) : ℂ)).re)

/-- Definitional unfolding of `primeContribP`. -/
theorem primeContribP_def (K : Type*) [Field K] [NumberField K]
    (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    primeContribP K σ h η =
      -(σ.2.1 - σ.1) *
          ((logDeriv (dedekindZeta K) (σ.1 : ℂ)).re -
            η * (logDeriv (dedekindZeta K) ((σ.1 + h : ℝ) : ℂ)).re) +
        Real.log ((dedekindZeta K (σ.2.1 : ℂ)).re / (dedekindZeta K (σ.1 : ℂ)).re) -
        η * Real.log ((dedekindZeta K ((σ.2.1 + h : ℝ) : ℂ)).re /
          (dedekindZeta K ((σ.1 + h : ℝ) : ℂ)).re) -
        (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
          ((deriv (logDeriv (dedekindZeta K)) (σ.2.2 : ℂ)).re -
            η * (deriv (logDeriv (dedekindZeta K)) ((σ.2.2 + h : ℝ) : ℂ)).re) := by
  rfl

private lemma log_zeta_pole_split {K : Type*} [Field K] [NumberField K]
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Real.log (((dedekindZeta K (b : ℂ)).re * (b - 1)) /
        ((dedekindZeta K (a : ℂ)).re * (a - 1))) + Real.log (b / a) =
      Real.log ((dedekindZeta K (b : ℂ)).re / (dedekindZeta K (a : ℂ)).re) +
        Real.log (b * (b - 1) / (a * (a - 1))) := by
  have hζa : 0 < (dedekindZeta K (a : ℂ)).re := by
    rw [TauCeti.dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub (K := K) ha, Complex.ofReal_re]
    exact Real.exp_pos _
  have hζb : 0 < (dedekindZeta K (b : ℂ)).re := by
    rw [TauCeti.dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub (K := K) hb, Complex.ofReal_re]
    exact Real.exp_pos _
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  congr 1; field_simp [hζa.ne', ha0.ne', ha1.ne']

/-- **Equation `\label{expression}`**: decomposition of `combinedF` into real-place,
complex-place, polar, and prime-ideal contributions. -/
theorem combinedF_eq_arch_plus_prime {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (hh : 0 ≤ h) :
    combinedF K σ h η =
      (nrRealPlaces K : ℝ) * deltaR σ h η +
        (nrComplexPlaces K : ℝ) * deltaC σ h η +
        deltaO σ h η +
        primeContribP K σ h η := by
  have hs1 := log_zeta_pole_split (K := K) h0 (h0.trans h01)
  have hs2 := log_zeta_pole_split (K := K) (by linarith : 1 < σ.1 + h)
    (by linarith : 1 < σ.2.1 + h)
  rw [combinedF_def, calF1_def, tildeF1_def, tildeF1_def, calF2_def, tildeF2_def, tildeF2_def,
    calF3_def, tildeF3_def, tildeF3_def, deltaR_def, deltaC_def, deltaO_def, primeContribP_def]
  linear_combination hs1 - η * hs2

/-- Prime-ideal series (`HasSum` form) for $P(\boldsymbol{\sigma}; h, \eta)$. -/
theorem hasSum_primeContribP_primeTermXi {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦ primeTermXi σ h η (Ideal.absNorm P.asIdeal))
      (primeContribP K σ h η) := by
  have hasLd : ∀ {a : ℝ}, 1 < a → HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦
        Real.log (Ideal.absNorm P.asIdeal) / ((Ideal.absNorm P.asIdeal : ℝ) ^ a - 1))
      (-(logDeriv (dedekindZeta K) (a : ℂ)).re) := fun {a} ha ↦ by
    have := (summable_log_div_absNorm_rpow_sub_one (K := K) ha).hasSum
    rwa [← neg_logDeriv_dedekindZeta_real_eq_tsum_primes (K := K) ha, Complex.neg_re] at this
  have hasDld : ∀ {a : ℝ}, 1 < a → HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦
        (Ideal.absNorm P.asIdeal : ℝ) ^ a * Real.log (Ideal.absNorm P.asIdeal) ^ 2 /
          ((Ideal.absNorm P.asIdeal : ℝ) ^ a - 1) ^ 2)
      ((deriv (logDeriv (dedekindZeta K)) (a : ℂ)).re) := fun {a} ha ↦ by
    have := (summable_absNorm_rpow_mul_log_sq_div_sq (K := K) ha).hasSum
    rwa [← deriv_logDeriv_dedekindZeta_real_eq_tsum_primes (K := K) ha] at this
  have hcomb :=
    (((hasLd h0).sub ((hasLd (by linarith : 1 < σ.1 + h)).mul_left η)).mul_left (σ.2.1 - σ.1)).add
      (hasSum_log_dedekindZeta_div (K := K) h0 (h0.trans h01)) |>.sub
      ((hasSum_log_dedekindZeta_div (K := K) (by linarith : 1 < σ.1 + h)
        (by linarith : 1 < σ.2.1 + h)).mul_left η) |>.sub
      (((hasDld h2).sub ((hasDld (by linarith : 1 < σ.2.2 + h)).mul_left η)).mul_left
        ((σ.2.1 - σ.1) ^ 2 / 2))
  have hcomb' : HasSum
      (fun P : HeightOneSpectrum (𝓞 K) ↦ primeTermXi σ h η (Ideal.absNorm P.asIdeal)) _ :=
    hcomb.congr_fun fun P ↦ by rw [primeTermXi_def]; ring
  have hval :
      (σ.2.1 - σ.1) * (-(logDeriv (dedekindZeta K) (σ.1 : ℂ)).re -
          η * -(logDeriv (dedekindZeta K) ((σ.1 + h : ℝ) : ℂ)).re) +
        Real.log ((dedekindZeta K (σ.2.1 : ℂ)).re / (dedekindZeta K (σ.1 : ℂ)).re) -
        η * Real.log ((dedekindZeta K ((σ.2.1 + h : ℝ) : ℂ)).re /
          (dedekindZeta K ((σ.1 + h : ℝ) : ℂ)).re) -
        (σ.2.1 - σ.1) ^ 2 / 2 *
          ((deriv (logDeriv (dedekindZeta K)) (σ.2.2 : ℂ)).re -
            η * (deriv (logDeriv (dedekindZeta K)) ((σ.2.2 + h : ℝ) : ℂ)).re) =
      primeContribP K σ h η := by
    rw [primeContribP_def]; ring
  rwa [hval] at hcomb'

/-- Summability of $\Xi_{\boldsymbol{\sigma}, h, \eta}(N\mathfrak{p})$ over non-zero prime ideals
of $\mathcal{O}_K$. -/
theorem summable_primeTermXi {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦ primeTermXi σ h η (Ideal.absNorm P.asIdeal) :=
  (hasSum_primeContribP_primeTermXi h0 h01 h2 hh).summable

/-- **Prime-ideal expansion of $P(\boldsymbol{\sigma}; h, \eta)$ (§5)**:
$P(\boldsymbol{\sigma}; h, \eta) = \sum_{\mathfrak{p}}
\Xi_{\boldsymbol{\sigma}, h, \eta}(N\mathfrak{p})$. -/
theorem primeContribP_eq_tsum_primeTermXi {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    primeContribP K σ h η =
      ∑' P : HeightOneSpectrum (𝓞 K), primeTermXi σ h η (Ideal.absNorm P.asIdeal) :=
  (hasSum_primeContribP_primeTermXi h0 h01 h2 hh).tsum_eq.symm

/-- Non-negativity of $P(\boldsymbol{\sigma}; h, \eta)$ whenever $\Xi_{\boldsymbol{\sigma}, h,
\eta}(u) \ge 0$ for all $u \ge 2$. -/
theorem primeContribP_nonneg_of_xi_nonneg {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h)
    (hxi : ∀ u : ℝ, 2 ≤ u → 0 ≤ primeTermXi σ h η u) :
    0 ≤ primeContribP K σ h η := by
  rw [primeContribP_eq_tsum_primeTermXi h0 h01 h2 hh]
  refine tsum_nonneg fun P ↦ hxi _ ?_
  exact_mod_cast Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm P)

/-- Archimedean lower bound on `combinedF` from `ProblemA` by discarding $P \ge 0$. -/
theorem combinedF_ge_arch_of_problemA {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    (nrRealPlaces K : ℝ) * deltaR σ h η + (nrComplexPlaces K : ℝ) * deltaC σ h η +
        deltaO σ h η ≤ combinedF K σ h η := by
  rw [combinedF_eq_arch_plus_prime hA.sigma0_gt_one hA.sigma1_gt_sigma0 hA.h_nonneg]
  have hP := primeContribP_nonneg_of_xi_nonneg (K := K) hA.sigma0_gt_one hA.sigma1_gt_sigma0
    hA.sigma2_gt_one hA.h_nonneg hA.xi_nonneg
  linarith

/-- Degree-linear lower bound on `combinedF` from `ProblemA`:
$\min(\Delta_{\mathbb{R}}, \Delta_{\mathbb{C}}/2) \cdot n_K + \Delta_O \le \mathrm{combinedF}_K$.
-/
theorem combinedF_ge_of_problemA {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T) :
    min (deltaR σ h η) (deltaC σ h η / 2) * (finrank ℚ K : ℝ) + deltaO σ h η ≤
      combinedF K σ h η := by
  set c₀ : ℝ := min (deltaR σ h η) (deltaC σ h η / 2)
  have h1 : c₀ ≤ deltaR σ h η := min_le_left _ _
  have h2 : 2 * c₀ ≤ deltaC σ h η := by linarith [min_le_right (deltaR σ h η) (deltaC σ h η / 2)]
  have hdeg : (finrank ℚ K : ℝ) = (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) := by
    rw [← card_add_two_mul_card_eq_rank (K := K)]; push_cast; ring
  have harch := combinedF_ge_arch_of_problemA (K := K) hA
  have hr1 : c₀ * (nrRealPlaces K : ℝ) ≤ (nrRealPlaces K : ℝ) * deltaR σ h η := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (nrRealPlaces K)]
  have hr2 : 2 * c₀ * (nrComplexPlaces K : ℝ) ≤ (nrComplexPlaces K : ℝ) * deltaC σ h η := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K)]
  rw [hdeg]; linarith

/-- Explicit degree threshold from `ProblemA`: if
$n_K > \max(0, -\Delta_O / \min(\Delta_{\mathbb{R}}, \Delta_{\mathbb{C}} / 2))$, then
$h(K) < T$. -/
theorem firstZeroHeight_lt_of_problemA {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η T : ℝ} (hA : ProblemA σ h η T)
    (hdeg : max 0 (-deltaO σ h η / min (deltaR σ h η) (deltaC σ h η / 2)) <
      (finrank ℚ K : ℝ)) :
    firstZeroHeight K < T := by
  set c₀ : ℝ := min (deltaR σ h η) (deltaC σ h η / 2)
  have hc₀_pos : 0 < c₀ := lt_min hA.deltaR_pos (half_pos hA.deltaC_pos)
  have hlt : -deltaO σ h η / c₀ < (finrank ℚ K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hdeg
  have hpos : 0 < c₀ * (finrank ℚ K : ℝ) + deltaO σ h η := by
    have := (div_lt_iff₀ hc₀_pos).mp hlt; linarith
  exact firstZeroHeight_lt_of_low_zero_argument hA.sigma0_gt_one hA.sigma1_gt_sigma0
    hA.sigma2_gt_one hA.h_nonneg hA.T_pos hA.omega_nonpos
    (lt_of_lt_of_le hpos (combinedF_ge_of_problemA hA))

/-- Uniform degree threshold and positive-proportion zero count from `ProblemA`: there exist
$N_0 \in \mathbb{N}$, $c > 0$, and $B \in \mathbb{R}$, depending only on $(\boldsymbol{\sigma},
h, \eta, T)$, such that for every number field $K$, $n_K \ge N_0$ implies $h(K) < T$, and
$N_K^{\ge 0}(T) \ge c n_K - B$. -/
theorem exists_degree_bound_of_problemA.{u} {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (hA : ProblemA σ h η T) :
    ∃ N₀ : ℕ, ∃ c > 0, ∃ B : ℝ,
      ∀ (K : Type u) [Field K] [NumberField K],
        (N₀ ≤ finrank ℚ K → firstZeroHeight K < T) ∧
        c * (finrank ℚ K : ℝ) - B ≤ (nonnegZeroCount K T : ℝ) := by
  set c₀ : ℝ := min (deltaR σ h η) (deltaC σ h η / 2)
  have hc₀_pos : 0 < c₀ := lt_min hA.deltaR_pos (half_pos hA.deltaC_pos)
  obtain ⟨C, hC_pos, hprop⟩ := exists_pos_proportion_nonnegZeroCount.{u} hA.sigma0_gt_one
    hA.sigma1_gt_sigma0 hA.sigma2_gt_one hA.h_nonneg hA.T_pos hA.omega_nonpos
  let N₀ : ℕ := Nat.floor (max 0 (-deltaO σ h η / c₀)) + 1
  refine ⟨N₀, c₀ / C, div_pos hc₀_pos hC_pos, -deltaO σ h η / C, fun K _ _ ↦ ⟨?_, ?_⟩⟩
  · intro hN₀
    have hlt : max 0 (-deltaO σ h η / c₀) < (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; exact Nat.lt_floor_add_one _
    exact firstZeroHeight_lt_of_problemA hA (lt_of_lt_of_le hlt (by exact_mod_cast hN₀))
  · have hbound := hprop K c₀ (-deltaO σ h η) (by
      simpa only [sub_neg_eq_add] using combinedF_ge_of_problemA (K := K) hA)
    have hrew : c₀ / C * (finrank ℚ K : ℝ) - -deltaO σ h η / C =
        (c₀ * (finrank ℚ K : ℝ) - -deltaO σ h η) / C := by ring
    rwa [hrew]

/-- **Quantitative positive-proportion zero count from `ProblemA` (§4.2, Theorem 1.2)**: there
exist an absolute constant $c > 0$ and a degree threshold $N_0 \in \mathbb{N}$, depending only on
$(\boldsymbol{\sigma}, h, \eta, T)$, such that every number field $K$ of degree $n_K \ge N_0$
satisfies $N_K(T) \ge c n_K$ (with no additive constant offset). -/
theorem exists_pos_proportion_of_problemA.{u} {σ : ℝ × ℝ × ℝ} {h η T : ℝ}
    (hA : ProblemA σ h η T) :
    ∃ c > 0, ∃ N₀ : ℕ,
      ∀ (K : Type u) [Field K] [NumberField K],
        N₀ ≤ finrank ℚ K → c * (finrank ℚ K : ℝ) ≤ (nonnegZeroCount K T : ℝ) := by
  obtain ⟨N₀, c, hc_pos, B, hbound⟩ := exists_degree_bound_of_problemA.{u} hA
  let N₁ : ℕ := max N₀ (Nat.floor (max 0 (2 * B / c)) + 1)
  refine ⟨c / 2, half_pos hc_pos, N₁, fun K _ _ hdeg ↦ ?_⟩
  have h1 := (hbound K).2
  have hlt : max 0 (2 * B / c) < (finrank ℚ K : ℝ) := by
    have hfl : max 0 (2 * B / c) < ((Nat.floor (max 0 (2 * B / c)) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hle : ((Nat.floor (max 0 (2 * B / c)) + 1 : ℕ) : ℝ) ≤ (finrank ℚ K : ℝ) := by
      exact_mod_cast le_trans (le_max_right N₀ _) hdeg
    exact lt_of_lt_of_le hfl hle
  have hBc : 2 * B / c < (finrank ℚ K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlt
  have h2B : 2 * B < c * (finrank ℚ K : ℝ) := by
    have := (div_lt_iff₀ hc_pos).mp hBc; linarith
  linarith

end DecompositionAndProblemA

end Papers.arxiv_2610_16010
