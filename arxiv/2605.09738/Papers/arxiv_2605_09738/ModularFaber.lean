module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liubomir Chiriac and Andrei Jorza,
"Lacunary recurrences and 2-adic properties of Eisenstein series", arXiv:2605.09738
(2026-06-02), https://arxiv.org/abs/2605.09738v2. Original paper copyright (c) 2026 Liubomir
Chiriac and Andrei Jorza, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.EisensteinBasis
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.Data.Nat.Prime.Factorial
import TauCeti.NumberTheory.NewtonPolygon.Irreducible
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Level-One Faber Polynomials, Rational Structure, and Dumas's 2-Adic Criterion

For every even weight $k \ge 4$, writing $k = 12 D + k'$ with unique $D \ge 0$ and
$k' \in \{0, 4, 6, 8, 10, 14\}$, every level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$
factors uniquely as $f(\tau) = P_f(j(\tau)) \Delta(\tau)^D E_{k'}(\tau)$ (with $E_0 = 1$) for its
associated Faber polynomial $P_f \in \mathbb{C}[X]$ of degree at most $D$. When the $q$-expansion
coefficients of $f$ are rational, $P_f$ descends uniquely to a polynomial in $\mathbb{Q}[X]$. At
weights $k = 12 D$ ($D \ge 1$), this assignment is multiplicative, commutes with positive powers,
and sends the normalized Eisenstein series $E_k$ to a monic polynomial of degree $D$. We also
establish the rationality and dyadic $2$-adic unit property of $\pi^{12 D} / \zeta(12 D)$, together
with Dumas's $2$-adic single-segment Newton polygon irreducibility criterion over $\mathbb{Q}$.

## Main declarations

- `ModularForm.faberQuotientD`, `ModularForm.faberRemWeight`, `ModularForm.faberRemWeight_mem`,
  `ModularForm.twelve_mul_faberQuotientD_add_faberRemWeight`,
  `ModularForm.eq_faberQuotientD_and_faberRemWeight_of_mem`, `ModularForm.faberRemForm`,
  `ModularForm.E_eight_apply`, `ModularForm.E_ten_apply`, `ModularForm.E_fourteen_apply`,
  `ModularForm.E₄_pow_mul_E₆_pow_eq_faberRemForm_mul`: canonical level-one weight decomposition
  $k = 12 D + k'$ and Eisenstein monomial factorization.
- `ModularForm.E₄_pow_three_mul_E₆_pow_two_div_discriminant_pow`,
  `ModularForm.E₄_pow_three_mul_E₆_pow_two_div_discriminant_pow_eq_sum`,
  `ModularForm.coeff_X_pow_mul_X_sub_C_1728_pow`, `ModularForm.levelOneFaberPoly`,
  `ModularForm.levelOneFaberPoly_eval_j_mul`, `ModularForm.eq_levelOneFaberPoly_iff`,
  `ModularForm.levelOneFaberPoly_twelve_mul_eval_j`, `ModularForm.monic_levelOneFaberPoly_E`,
  `ModularForm.natDegree_levelOneFaberPoly_E`: associated Faber polynomial in $\mathbb{C}[X]$,
  uniqueness, linearity, multiplicativity, power compatibility, and monicity for $E_k$.
- `ModularForm.ratModularForms`, `ModularForm.E_mem_ratModularForms`,
  `ModularForm.ratEisensteinRepr`, `ModularForm.ratLevelOneFaberPoly`,
  `ModularForm.map_ratLevelOneFaberPoly`, `ModularForm.aeval_j_ratLevelOneFaberPoly_twelve_mul`:
  $\mathbb{Q}$-rational level-one modular forms and the $\mathbb{Q}$-linear Faber polynomial map.
- `ModularForm.piPowDivZetaTwelve`, `ModularForm.coe_piPowDivZetaTwelve`,
  `ModularForm.piPowDivZetaTwelve_ne_zero`,
  `ModularForm.padicValRat_two_piPowDivZetaTwelve_two_pow`: rational formula for
  $\pi^{12 D} / \zeta(12 D)$ and $2$-adic unit evaluation when $D = 2^m$.
- `Polynomial.irreducible_of_twoAdic_dumas`, `Polynomial.irreducible_C_mul_of_twoAdic_dumas`:
  Dumas's coprime single-segment $2$-adic Newton polygon irreducibility criterion over $\mathbb{Q}$.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 1 (lines 61–65) and Section 5 (`\label{application}`, lines 399–422, 479–490):
    level-one decomposition $k = 12 D + k'$, Faber polynomial $f / (\Delta^D E_{k'})$, binomial
    expansion of $E_4^{3a} E_6^{2(D-a)} / \Delta^D$, and $\mathbb{Q}$-rationality.
  - Section 5 (line 423): rationality of $\pi^k / \zeta(k)$ via $B_k$ and
    $v_2(\pi^k / \zeta(k)) = 0$ for $k = 12 \cdot 2^m$.
  - Section 5 (lines 457–466): single-segment coprime $2$-adic Newton polygon / Dumas
    irreducibility criterion over $\mathbb{Q}$.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane EisensteinSeries _root_.ModularForm
open Polynomial hiding bernoulli
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

/-- $\mathbb{Q}$-vector space structure on `ModularForm Γ k` when `Γ.HasDetOne`. -/
scoped instance instModuleRat {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} :
    Module ℚ (ModularForm Γ k) := FunLike.module

/-- Scalar-tower compatibility between $\mathbb{Q}$ and $\mathbb{C}$ on `ModularForm Γ k`. -/
scoped instance instIsScalarTowerRatComplex {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] {k : ℤ} :
    IsScalarTower ℚ ℂ (ModularForm Γ k) where
  smul_assoc q c f := by ext τ; simp [Algebra.smul_def, mul_assoc]

open scoped Papers.arxiv_2605_09738

namespace ModularForm

/-! ### 1. Level-One Weight Decomposition and Remainder Eisenstein Forms -/

/-- Quotient $D \ge 0$ in $k = 12 D + k'$ ($k' \in \{0, 4, 6, 8, 10, 14\}$) for even $k \ge 4$. -/
def faberQuotientD (k : ℕ) : ℕ := if k % 12 = 2 then k / 12 - 1 else k / 12

theorem faberQuotientD_def (k : ℕ) :
    faberQuotientD k = if k % 12 = 2 then k / 12 - 1 else k / 12 := by rw [faberQuotientD]

/-- Remainder weight $k' \in \{0, 4, 6, 8, 10, 14\}$ in $k = 12 D + k'$ for even $k \ge 4$. -/
def faberRemWeight (k : ℕ) : ℕ := if k % 12 = 2 ∧ 14 ≤ k then 14 else k % 12

theorem faberRemWeight_def (k : ℕ) :
    faberRemWeight k = if k % 12 = 2 ∧ 14 ≤ k then 14 else k % 12 := by rw [faberRemWeight]

@[simp, grind =]
theorem faberQuotientD_twelve_mul (D : ℕ) : faberQuotientD (12 * D) = D := by
  rw [faberQuotientD_def]; split_ifs <;> omega

@[simp, grind =]
theorem faberRemWeight_twelve_mul (D : ℕ) : faberRemWeight (12 * D) = 0 := by
  rw [faberRemWeight_def]; split_ifs <;> omega

/-- For every even $k \ge 4$, `faberRemWeight k` belongs to `{0, 4, 6, 8, 10, 14}`. -/
theorem faberRemWeight_mem {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    faberRemWeight k ∈ ({0, 4, 6, 8, 10, 14} : Finset ℕ) := by
  rcases hk with ⟨m, rfl⟩
  simp only [faberRemWeight_def, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> omega

/-- Canonical decomposition $12 D + k' = k$ for every even weight $k \ge 4$. -/
theorem twelve_mul_faberQuotientD_add_faberRemWeight {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    12 * faberQuotientD k + faberRemWeight k = k := by
  rcases hk with ⟨m, rfl⟩
  simp only [faberQuotientD_def, faberRemWeight_def]; split_ifs <;> omega

/-- Uniqueness of $12 D + k' = k$ with $k' \in \{0, 4, 6, 8, 10, 14\}$. -/
theorem eq_faberQuotientD_and_faberRemWeight_of_mem {k D k' : ℕ}
    (hk : 12 * D + k' = k) (hk' : k' ∈ ({0, 4, 6, 8, 10, 14} : Finset ℕ)) :
    D = faberQuotientD k ∧ k' = faberRemWeight k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  simp only [faberQuotientD_def, faberRemWeight_def]
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

/-- Remainder level-one Eisenstein modular form of weight `faberRemWeight k`: equal to `1` when
`faberRemWeight k = 0`, `ModularForm.E hk'` when `3 ≤ faberRemWeight k`, and `0` otherwise. -/
def faberRemForm (k : ℕ) : ModularForm 𝒮ℒ (faberRemWeight k) :=
  if h0 : faberRemWeight k = 0 then ModularForm.mcast (by omega) (1 : ModularForm 𝒮ℒ 0)
  else if h3 : 3 ≤ faberRemWeight k then ModularForm.E h3 else 0

theorem faberRemForm_def (k : ℕ) :
    faberRemForm k =
      if h0 : faberRemWeight k = 0 then ModularForm.mcast (by omega) (1 : ModularForm 𝒮ℒ 0)
      else if h3 : 3 ≤ faberRemWeight k then ModularForm.E h3 else 0 := by rw [faberRemForm]

/-- When `faberRemWeight k = 0`, `faberRemForm k` evaluates constantly to `1`. -/
theorem faberRemForm_apply_of_rem_eq_zero {k : ℕ} (h0 : faberRemWeight k = 0) (τ : ℍ) :
    faberRemForm k τ = 1 := by simp [faberRemForm_def, h0]

@[simp, grind =]
theorem faberRemForm_twelve_mul_apply (D : ℕ) (τ : ℍ) : faberRemForm (12 * D) τ = 1 :=
  faberRemForm_apply_of_rem_eq_zero (faberRemWeight_twelve_mul D) τ

/-- When `3 ≤ faberRemWeight k`, `faberRemForm k` equals `ModularForm.E h3`. -/
theorem faberRemForm_eq_E {k : ℕ} (h3 : 3 ≤ faberRemWeight k) :
    faberRemForm k = ModularForm.E h3 := by
  have h0 : faberRemWeight k ≠ 0 := by omega
  simp [faberRemForm_def, h0, h3]

private lemma eisensteinBasis_qExpansion_coeff_zero (k : ℕ) (ab : monomialBasisFinset k) :
    (qExpansion 1 (eisensteinBasis k ab)).coeff 0 = 1 := by
  have hm : (eisensteinBasis k ab : ℍ → ℂ) = ⇑(E₄.pow ab.1.1) * ⇑(E₆.pow ab.1.2) := by
    ext τ; rw [coe_eisensteinBasis_apply, mcast_apply, coe_eisensteinMonomial]; simp
  rw [hm, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  simp

private lemma qExpansion_coeff_zero_eq_sum_repr (k : ℕ) (f : ModularForm 𝒮ℒ k) :
    (qExpansion 1 f).coeff 0 = ∑ ab : monomialBasisFinset k, (eisensteinBasis k).repr f ab := by
  conv_lhs => rw [← eisensteinBasis_repr_sum k f]
  have hsum : ∀ s : Finset (monomialBasisFinset k),
      (qExpansion 1 (⇑(∑ ab ∈ s, (eisensteinBasis k).repr f ab • eisensteinBasis k ab))).coeff 0 =
        ∑ ab ∈ s, (eisensteinBasis k).repr f ab := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [UpperHalfPlane.qExpansion_zero]
    | cons ab s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add,
        ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add, FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
        eisensteinBasis_qExpansion_coeff_zero, smul_eq_mul, mul_one, ih]
  exact hsum Finset.univ

private lemma E_apply_of_unique_monomial {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (a₀ b₀ : ℕ)
    (hab₀ : 4 * a₀ + 6 * b₀ = k)
    (huniq : ∀ a b : ℕ, 4 * a + 6 * b = k → a = a₀ ∧ b = b₀) (τ : ℍ) :
    ModularForm.E hk τ = E₄ τ ^ a₀ * E₆ τ ^ b₀ := by
  let ab₀ : monomialBasisFinset k := ⟨(a₀, b₀), mem_monomialBasisFinset_iff.mpr hab₀⟩
  have hsub : ∀ ab : monomialBasisFinset k, ab = ab₀ := fun ab ↦ by
    obtain ⟨ha, hb⟩ := huniq ab.1.1 ab.1.2 (mem_monomialBasisFinset_iff.mp ab.2)
    exact Subtype.ext (Prod.ext ha hb)
  have h1 := qExpansion_coeff_zero_eq_sum_repr k (ModularForm.E hk)
  rw [E_qExpansion_coeff_zero hk hk2, Finset.sum_eq_single ab₀
    (fun ab _ hab ↦ absurd (hsub ab) hab) (fun h ↦ absurd (Finset.mem_univ ab₀) h)] at h1
  rw [eisensteinBasis_repr_sum_apply k (ModularForm.E hk) τ, Finset.sum_eq_single ab₀
    (fun ab _ hab ↦ absurd (hsub ab) hab) (fun h ↦ absurd (Finset.mem_univ ab₀) h), ← h1, one_mul]

/-- At weight $8$, the normalized Eisenstein series satisfies $E_8 = E_4^2$. -/
theorem E_eight_apply (hk : 3 ≤ 8 := by decide) (τ : ℍ) : ModularForm.E hk τ = E₄ τ ^ 2 := by
  simpa using E_apply_of_unique_monomial hk ⟨4, rfl⟩ 2 0 (by omega) (fun a b h ↦ by omega) τ

/-- At weight $10$, the normalized Eisenstein series satisfies $E_{10} = E_4 E_6$. -/
theorem E_ten_apply (hk : 3 ≤ 10 := by decide) (τ : ℍ) : ModularForm.E hk τ = E₄ τ * E₆ τ := by
  simpa using E_apply_of_unique_monomial hk ⟨5, rfl⟩ 1 1 (by omega) (fun a b h ↦ by omega) τ

/-- At weight $14$, the normalized Eisenstein series satisfies $E_{14} = E_4^2 E_6$. -/
theorem E_fourteen_apply (hk : 3 ≤ 14 := by decide) (τ : ℍ) :
    ModularForm.E hk τ = E₄ τ ^ 2 * E₆ τ := by
  simpa using E_apply_of_unique_monomial hk ⟨7, rfl⟩ 2 1 (by omega) (fun a b h ↦ by omega) τ

/-- For even $k \ge 4$ and $(a, b) \in \mathrm{monomialBasisFinset}(k)$, $a / 3 \le D$. -/
theorem div_three_le_faberQuotientD {k a b : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (hab : (a, b) ∈ monomialBasisFinset k) : a / 3 ≤ faberQuotientD k := by
  have h46 := mem_monomialBasisFinset_iff.mp hab
  have hdecomp := twelve_mul_faberQuotientD_add_faberRemWeight hk hk4
  have hmem := faberRemWeight_mem hk hk4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | h4 | h6 | h8 | h10 | h14 <;> omega

private lemma E_apply_congr {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) (hkm : k = m) (τ : ℍ) :
    ModularForm.E hk τ = ModularForm.E hm τ := by subst hkm; rfl

private lemma faberRemForm_eval_cases {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (τ : ℍ) :
    (faberRemWeight k = 0 ∧ faberRemForm k τ = 1) ∨
      (faberRemWeight k = 4 ∧ faberRemForm k τ = E₄ τ) ∨
      (faberRemWeight k = 6 ∧ faberRemForm k τ = E₆ τ) ∨
      (faberRemWeight k = 8 ∧ faberRemForm k τ = E₄ τ ^ 2) ∨
      (faberRemWeight k = 10 ∧ faberRemForm k τ = E₄ τ * E₆ τ) ∨
      (faberRemWeight k = 14 ∧ faberRemForm k τ = E₄ τ ^ 2 * E₆ τ) := by
  have hmem := faberRemWeight_mem hk hk4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | h4 | h6 | h8 | h10 | h14
  · exact Or.inl ⟨h0, faberRemForm_apply_of_rem_eq_zero h0 τ⟩
  · exact Or.inr <| Or.inl ⟨h4, by
      rw [faberRemForm_eq_E (by omega), E_apply_congr _ (by simp) h4]⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h6, by
      rw [faberRemForm_eq_E (by omega), E_apply_congr _ (by simp) h6]⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h8, by
      rw [faberRemForm_eq_E (by omega), E_apply_congr _ (by decide) h8, E_eight_apply]⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h10, by
      rw [faberRemForm_eq_E (by omega), E_apply_congr _ (by decide) h10, E_ten_apply]⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨h14, by
      rw [faberRemForm_eq_E (by omega), E_apply_congr _ (by decide) h14, E_fourteen_apply]⟩

/-- Every level-one Eisenstein monomial $E_4^a E_6^b$ of even weight $k \ge 4$ factors as
`faberRemForm k` times $E_4^{3u} E_6^{2(D - u)}$ with $u = a / 3$ and
$D = \mathrm{faberQuotientD}(k)$. -/
theorem E₄_pow_mul_E₆_pow_eq_faberRemForm_mul {k a b : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (hab : (a, b) ∈ monomialBasisFinset k) (τ : ℍ) :
    E₄ τ ^ a * E₆ τ ^ b =
      faberRemForm k τ * (E₄ τ ^ (3 * (a / 3)) * E₆ τ ^ (2 * (faberQuotientD k - a / 3))) := by
  have h46 : 4 * a + 6 * b = k := mem_monomialBasisFinset_iff.mp hab
  have hdecomp := twelve_mul_faberQuotientD_add_faberRemWeight hk hk4
  have hstep : ∀ (a' b' : ℕ), faberRemForm k τ = E₄ τ ^ a' * E₆ τ ^ b' →
      a = 3 * (a / 3) + a' → b = 2 * (faberQuotientD k - a / 3) + b' →
      E₄ τ ^ a * E₆ τ ^ b =
        faberRemForm k τ * (E₄ τ ^ (3 * (a / 3)) * E₆ τ ^ (2 * (faberQuotientD k - a / 3))) := by
    intro a' b' hrem ha hb; conv_lhs => rw [ha, hb]
    rw [hrem, pow_add, pow_add]; ring
  rcases faberRemForm_eval_cases hk hk4 τ with
    ⟨h, hF⟩ | ⟨h, hF⟩ | ⟨h, hF⟩ | ⟨h, hF⟩ | ⟨h, hF⟩ | ⟨h, hF⟩
  · exact hstep 0 0 (by simp [hF]) (by omega) (by omega)
  · exact hstep 1 0 (by simp [hF]) (by omega) (by omega)
  · exact hstep 0 1 (by simp [hF]) (by omega) (by omega)
  · exact hstep 2 0 (by simp [hF]) (by omega) (by omega)
  · exact hstep 1 1 (by simp [hF]) (by omega) (by omega)
  · exact hstep 2 1 (by simp [hF]) (by omega) (by omega)

/-! ### 2. Associated Faber Polynomial and $\mathbb{Q}$-Rationality -/

/-- Quotient identity $E_4(\tau)^{3a} E_6(\tau)^{2(D - a)} / \Delta(\tau)^D =
j(\tau)^a (j(\tau) - 1728)^{D - a}$ for $a \le D$. -/
theorem E₄_pow_three_mul_E₆_pow_two_div_discriminant_pow (D a : ℕ) (ha : a ≤ D) (τ : ℍ) :
    (E₄ τ ^ (3 * a) * E₆ τ ^ (2 * (D - a))) / discriminant τ ^ D =
      TauCeti.ModularForm.j τ ^ a * (TauCeti.ModularForm.j τ - 1728) ^ (D - a) := by
  rw [TauCeti.ModularForm.j_sub_1728, TauCeti.ModularForm.j_apply, div_pow, div_pow,
    div_mul_div_comm, ← pow_mul, ← pow_mul, ← pow_add, Nat.add_sub_cancel' ha]

private def faberBasisPoly (R : Type*) [CommRing R] (D u : ℕ) : R[X] :=
  X ^ u * (X - C 1728) ^ (D - u)

private lemma natDegree_faberBasisPoly_le {R : Type*} [CommRing R] {D u : ℕ} (hu : u ≤ D) :
    (faberBasisPoly R D u).natDegree ≤ D := by
  have h1 : ((X : R[X]) - C 1728).natDegree ≤ 1 := by compute_degree!
  calc (faberBasisPoly R D u).natDegree
    _ ≤ ((X : R[X]) ^ u).natDegree + (((X : R[X]) - C 1728) ^ (D - u)).natDegree :=
      natDegree_mul_le
    _ ≤ u + (D - u) * ((X : R[X]) - C 1728).natDegree :=
      Nat.add_le_add (natDegree_X_pow_le u) natDegree_pow_le
    _ ≤ u + (D - u) * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) u
    _ = D := by omega

/-- Explicit coefficient of $X^r$ in $X^a (X - 1728)^{D - a}$ over any commutative ring. -/
theorem coeff_X_pow_mul_X_sub_C_1728_pow {R : Type*} [CommRing R] {D a : ℕ} (ha : a ≤ D)
    (r : ℕ) :
    ((X : R[X]) ^ a * (X - C 1728) ^ (D - a)).coeff r =
      if a ≤ r ∧ r ≤ D then ((D - a).choose (D - r) : R) * (-1728 : R) ^ (D - r) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2
  · have hr_le : r - a ≤ D - a := by omega
    have hsub : D - a - (r - a) = D - r := by omega
    rw [sub_eq_add_neg, ← C_neg, add_pow, finsetSum_coeff, Finset.sum_eq_single (r - a)]
    · simp only [← C_pow, ← C_eq_natCast, mul_comm (X ^ _), mul_assoc, coeff_C_mul,
        coeff_X_pow_self, mul_one]
      rw [← Nat.choose_symm hr_le, hsub]; ring
    · intro i _ hi
      have hne : r - a ≠ i := hi.symm
      rw [← C_pow, ← C_eq_natCast, mul_comm (X ^ i), mul_assoc, coeff_C_mul, mul_comm (X ^ i),
        coeff_C_mul, coeff_X_pow]
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show D - a < r - a by omega))
    have hdeg1 : ((X : R[X]) - C 1728).natDegree ≤ 1 := by compute_degree!
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (D - a) hdeg1)
  · omega
  · rfl

private lemma coeff_top_faberBasisPoly {R : Type*} [CommRing R] {D u : ℕ} (hu : u ≤ D) :
    (faberBasisPoly R D u).coeff D = 1 := by
  rw [faberBasisPoly, coeff_X_pow_mul_X_sub_C_1728_pow hu D]; simp [hu]

private lemma map_faberBasisPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (D u : ℕ) :
    (faberBasisPoly R D u).map φ = faberBasisPoly S D u := by
  simp [faberBasisPoly, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, map_ofNat]

/-- Binomial expansion of $E_4(\tau)^{3a} E_6(\tau)^{2(D - a)} / \Delta(\tau)^D$ in powers of
$j(\tau)$. -/
theorem E₄_pow_three_mul_E₆_pow_two_div_discriminant_pow_eq_sum (D a : ℕ) (ha : a ≤ D) (τ : ℍ) :
    (E₄ τ ^ (3 * a) * E₆ τ ^ (2 * (D - a))) / discriminant τ ^ D =
      ∑ r ∈ Finset.Icc a D,
        ((D - a).choose (D - r) : ℂ) * (-1728 : ℂ) ^ (D - r) *
          TauCeti.ModularForm.j τ ^ r := by
  rw [E₄_pow_three_mul_E₆_pow_two_div_discriminant_pow D a ha τ]
  let P : ℂ[X] := faberBasisPoly ℂ D a
  have hev : P.eval (TauCeti.ModularForm.j τ) =
      TauCeti.ModularForm.j τ ^ a * (TauCeti.ModularForm.j τ - 1728) ^ (D - a) := by
    simp [P, faberBasisPoly]
  rw [← hev, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_faberBasisPoly_le ha))]
  have hsub : Finset.Icc a D ⊆ Finset.range (D + 1) := fun r hr ↦
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    simp [faberBasisPoly, coeff_X_pow_mul_X_sub_C_1728_pow ha r, hr.1, hr.2]
  · intro r hr hnot
    rw [Finset.mem_Icc, not_and_or] at hnot
    have hrD : r ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hnot' : ¬ (a ≤ r ∧ r ≤ D) := fun h ↦ by rcases hnot with h1 | h2 <;> omega
    simp [faberBasisPoly, coeff_X_pow_mul_X_sub_C_1728_pow ha r, hnot']

private lemma faberRemForm_ne_zero_of_j {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {τ : ℍ}
    (hj0 : TauCeti.ModularForm.j τ ≠ 0) (hj1728 : TauCeti.ModularForm.j τ ≠ 1728) :
    faberRemForm k τ ≠ 0 := by
  have hE₄ : E₄ τ ≠ 0 := mt (TauCeti.ModularForm.j_eq_zero_iff τ).mpr hj0
  have hE₆ : E₆ τ ≠ 0 := mt (TauCeti.ModularForm.j_eq_1728_iff τ).mpr hj1728
  rcases faberRemForm_eval_cases hk hk4 τ with
    ⟨_, hF⟩ | ⟨_, hF⟩ | ⟨_, hF⟩ | ⟨_, hF⟩ | ⟨_, hF⟩ | ⟨_, hF⟩ <;> rw [hF]
  · exact one_ne_zero
  · exact hE₄
  · exact hE₆
  · exact pow_ne_zero 2 hE₄
  · exact mul_ne_zero hE₄ hE₆
  · exact mul_ne_zero (pow_ne_zero 2 hE₄) hE₆

private lemma faberExplicit_eval_j_mul {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    (∑ ab : monomialBasisFinset k,
      C ((eisensteinBasis k).repr f ab) *
        faberBasisPoly ℂ (faberQuotientD k) (ab.1.1 / 3)).eval (TauCeti.ModularForm.j τ) *
      (discriminant τ ^ faberQuotientD k * faberRemForm k τ) = f τ := by
  have hev_eq : ∀ P : ℂ[X], P.eval (TauCeti.ModularForm.j τ) = aeval (TauCeti.ModularForm.j τ) P :=
    fun P ↦ by simp [aeval_def]
  rw [eisensteinBasis_repr_sum_apply k f τ, hev_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp only [faberBasisPoly, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_pow,
    aeval_X, map_sub, map_ofNat]
  have hdiv := E₄_pow_three_mul_E₆_pow_two_div_discriminant_pow (faberQuotientD k) (ab.1.1 / 3)
    (div_three_le_faberQuotientD hk hk4 ab.2) τ
  have hmul := ((div_eq_iff (pow_ne_zero _ (discriminant_ne_zero τ))).mp hdiv).symm
  rw [E₄_pow_mul_E₆_pow_eq_faberRemForm_mul hk hk4 ab.2 τ]
  linear_combination (eisensteinBasis k).repr f ab * faberRemForm k τ * hmul

private lemma eq_of_eval_j_mul_faberRemForm_eq {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {P Q : ℂ[X]}
    (hPQ : ∀ τ : ℍ,
      P.eval (TauCeti.ModularForm.j τ) * (discriminant τ ^ faberQuotientD k * faberRemForm k τ) =
        Q.eval (TauCeti.ModularForm.j τ) *
          (discriminant τ ^ faberQuotientD k * faberRemForm k τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot (P - Q) ?_)
  refine (TauCeti.ModularForm.infinite_range_j.sdiff (Set.toFinite ({0, 1728} : Set ℂ))).mono ?_
  rintro x ⟨⟨τ, rfl⟩, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  have hnz : discriminant τ ^ faberQuotientD k * faberRemForm k τ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ))
      (faberRemForm_ne_zero_of_j hk hk4 hx.1 hx.2)
  simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, sub_eq_zero]
  exact mul_right_cancel₀ hnz (hPQ τ)

/-- Existence and uniqueness of the Faber polynomial associated to any
$f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ of even weight $k \ge 4$. -/
theorem exists_unique_levelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ModularForm 𝒮ℒ k) :
    ∃! P : ℂ[X], ∀ τ : ℍ,
      P.eval (TauCeti.ModularForm.j τ) *
        (discriminant τ ^ faberQuotientD k * faberRemForm k τ) = f τ :=
  ⟨_, faberExplicit_eval_j_mul hk hk4 f, fun _ hP ↦
    eq_of_eval_j_mul_faberRemForm_eq hk hk4 fun τ ↦
      (hP τ).trans (faberExplicit_eval_j_mul hk hk4 f τ).symm⟩

/-- The unique Faber polynomial $P_f \in \mathbb{C}[X]$ associated to a level-one modular form
$f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ of even weight $k \ge 4$, satisfying
$P_f(j(\tau)) \Delta(\tau)^D E_{k'}(\tau) = f(\tau)$. -/
def levelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f : ModularForm 𝒮ℒ k) : ℂ[X] :=
  (exists_unique_levelOneFaberPoly hk hk4 f).choose

theorem levelOneFaberPoly_def {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f : ModularForm 𝒮ℒ k) :
    levelOneFaberPoly hk hk4 f = (exists_unique_levelOneFaberPoly hk hk4 f).choose := by
  rw [levelOneFaberPoly]

/-- Pointwise defining identity $P_f(j(\tau)) (\Delta(\tau)^D E_{k'}(\tau)) = f(\tau)$ on
$\mathbb{H}$. -/
@[simp]
theorem levelOneFaberPoly_eval_j_mul {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    (levelOneFaberPoly hk hk4 f).eval (TauCeti.ModularForm.j τ) *
      (discriminant τ ^ faberQuotientD k * faberRemForm k τ) = f τ :=
  (exists_unique_levelOneFaberPoly hk hk4 f).choose_spec.1 τ

/-- Uniqueness characterization of `ModularForm.levelOneFaberPoly`. -/
theorem eq_levelOneFaberPoly_iff {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {f : ModularForm 𝒮ℒ k}
    {P : ℂ[X]} :
    P = levelOneFaberPoly hk hk4 f ↔
      ∀ τ : ℍ, P.eval (TauCeti.ModularForm.j τ) *
        (discriminant τ ^ faberQuotientD k * faberRemForm k τ) = f τ :=
  ⟨fun h ↦ h ▸ levelOneFaberPoly_eval_j_mul hk hk4 f,
    (exists_unique_levelOneFaberPoly hk hk4 f).choose_spec.2 P⟩

/-- Explicit expansion of `ModularForm.levelOneFaberPoly` in `ModularForm.eisensteinBasis`. -/
theorem levelOneFaberPoly_eq_sum {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f : ModularForm 𝒮ℒ k) :
    levelOneFaberPoly hk hk4 f =
      ∑ ab : monomialBasisFinset k, C ((eisensteinBasis k).repr f ab) *
        (X ^ (ab.1.1 / 3) * (X - C 1728) ^ (faberQuotientD k - ab.1.1 / 3)) :=
  ((eq_levelOneFaberPoly_iff hk hk4).mpr (faberExplicit_eval_j_mul hk hk4 f)).symm

/-- Degree bound $\deg(P_f) \le \mathrm{faberQuotientD}(k)$ for `levelOneFaberPoly`. -/
theorem natDegree_levelOneFaberPoly_le {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ModularForm 𝒮ℒ k) : (levelOneFaberPoly hk hk4 f).natDegree ≤ faberQuotientD k := by
  rw [levelOneFaberPoly_eq_sum hk hk4 f]
  exact natDegree_sum_le_of_forall_le _ _ fun ab _ ↦ (natDegree_C_mul_le _ _).trans
    (natDegree_faberBasisPoly_le (div_three_le_faberQuotientD hk hk4 ab.2))

/-- The degree-`faberQuotientD k` coefficient of `levelOneFaberPoly hk hk4 f` equals the constant
$q$-expansion coefficient of $f$. -/
theorem coeff_faberQuotientD_levelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ModularForm 𝒮ℒ k) :
    (levelOneFaberPoly hk hk4 f).coeff (faberQuotientD k) = (qExpansion 1 f).coeff 0 := by
  rw [levelOneFaberPoly_eq_sum hk hk4 f, finsetSum_coeff, qExpansion_coeff_zero_eq_sum_repr]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have htop := coeff_top_faberBasisPoly (R := ℂ) (div_three_le_faberQuotientD hk hk4 ab.2)
  rw [coeff_C_mul]; simpa [faberBasisPoly] using congrArg ((eisensteinBasis k).repr f ab * ·) htop

@[simp]
theorem levelOneFaberPoly_zero {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    levelOneFaberPoly hk hk4 0 = 0 := by symm; rw [eq_levelOneFaberPoly_iff]; simp

@[simp]
theorem levelOneFaberPoly_add {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f g : ModularForm 𝒮ℒ k) :
    levelOneFaberPoly hk hk4 (f + g) = levelOneFaberPoly hk hk4 f + levelOneFaberPoly hk hk4 g := by
  symm; rw [eq_levelOneFaberPoly_iff]; intro τ
  rw [eval_add, add_mul, levelOneFaberPoly_eval_j_mul, levelOneFaberPoly_eval_j_mul, add_apply]

@[simp]
theorem levelOneFaberPoly_smul {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (c : ℂ)
    (f : ModularForm 𝒮ℒ k) :
    levelOneFaberPoly hk hk4 (c • f) = c • levelOneFaberPoly hk hk4 f := by
  symm; rw [eq_levelOneFaberPoly_iff]; intro τ
  rw [eval_smul, smul_eq_mul, mul_assoc, levelOneFaberPoly_eval_j_mul, smul_apply, smul_eq_mul]

/-- Finite-sum linearity of `ModularForm.levelOneFaberPoly`. -/
theorem levelOneFaberPoly_sum {ι : Type*} {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (s : Finset ι)
    (g : ι → ModularForm 𝒮ℒ k) :
    levelOneFaberPoly hk hk4 (∑ i ∈ s, g i) = ∑ i ∈ s, levelOneFaberPoly hk hk4 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, levelOneFaberPoly_add, ih, Finset.sum_insert ha]

/-- Compatibility of `ModularForm.levelOneFaberPoly` with `ModularForm.mcast`. -/
theorem levelOneFaberPoly_mcast {k₁ k₂ : ℕ} (h : (k₁ : ℤ) = (k₂ : ℤ))
    (hk₁ : Even k₁) (hk4₁ : 4 ≤ k₁) (hk₂ : Even k₂) (hk4₂ : 4 ≤ k₂) (f : ModularForm 𝒮ℒ k₁) :
    levelOneFaberPoly hk₂ hk4₂ (ModularForm.mcast h f) = levelOneFaberPoly hk₁ hk4₁ f := by
  have hk_eq : k₁ = k₂ := Int.ofNat.inj h; subst hk_eq; rfl

/-- At weight $k = 12 D$ ($D \ge 1$), `levelOneFaberPoly` evaluates at $j(\tau)$ directly to the
quotient $f(\tau) / \Delta(\tau)^D$ for every $\tau \in \mathbb{H}$. -/
@[simp]
theorem levelOneFaberPoly_twelve_mul_eval_j {D : ℕ} (hk : Even (12 * D)) (hk4 : 4 ≤ 12 * D)
    (f : ModularForm 𝒮ℒ (12 * D : ℕ)) (τ : ℍ) :
    (levelOneFaberPoly hk hk4 f).eval (TauCeti.ModularForm.j τ) = f τ / discriminant τ ^ D := by
  rw [eq_div_iff (pow_ne_zero D (discriminant_ne_zero τ))]
  have h := levelOneFaberPoly_eval_j_mul hk hk4 f τ
  rwa [faberQuotientD_twelve_mul, faberRemForm_twelve_mul_apply, mul_one] at h

/-- Degree bound $\deg(P_f) \le D$ at weight $12 D$. -/
theorem natDegree_levelOneFaberPoly_twelve_mul_le {D : ℕ} (hk : Even (12 * D))
    (hk4 : 4 ≤ 12 * D) (f : ModularForm 𝒮ℒ (12 * D : ℕ)) :
    (levelOneFaberPoly hk hk4 f).natDegree ≤ D := by
  simpa using natDegree_levelOneFaberPoly_le hk hk4 f

/-- Multiplicativity of `levelOneFaberPoly` across weights $12 D_1$ and $12 D_2$. -/
theorem levelOneFaberPoly_twelve_mul_mul {D₁ D₂ : ℕ}
    (hk₁ : Even (12 * D₁)) (hk4₁ : 4 ≤ 12 * D₁) (hk₂ : Even (12 * D₂)) (hk4₂ : 4 ≤ 12 * D₂)
    (hk₁₂ : Even (12 * (D₁ + D₂))) (hk4₁₂ : 4 ≤ 12 * (D₁ + D₂))
    (hcast : ((12 * D₁ : ℕ) : ℤ) + ((12 * D₂ : ℕ) : ℤ) = ((12 * (D₁ + D₂) : ℕ) : ℤ))
    (f : ModularForm 𝒮ℒ (12 * D₁ : ℕ)) (g : ModularForm 𝒮ℒ (12 * D₂ : ℕ)) :
    levelOneFaberPoly hk₁₂ hk4₁₂ (ModularForm.mcast hcast (f.mul g)) =
      levelOneFaberPoly hk₁ hk4₁ f * levelOneFaberPoly hk₂ hk4₂ g := by
  symm; rw [eq_levelOneFaberPoly_iff]; intro τ
  rw [faberQuotientD_twelve_mul, faberRemForm_twelve_mul_apply, mul_one, eval_mul,
    levelOneFaberPoly_twelve_mul_eval_j, levelOneFaberPoly_twelve_mul_eval_j, pow_add,
    div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ))
      (pow_ne_zero _ (discriminant_ne_zero τ))), mcast_apply]
  simp

/-- Power compatibility of `levelOneFaberPoly` at weights $12 D \mapsto 12 d$ ($d = N D$). -/
theorem levelOneFaberPoly_twelve_mul_pow {D N d : ℕ} (hd : N * D = d)
    (hk : Even (12 * D)) (hk4 : 4 ≤ 12 * D) (hkd : Even (12 * d)) (hk4d : 4 ≤ 12 * d)
    (hcast : (N : ℤ) * ((12 * D : ℕ) : ℤ) = ((12 * d : ℕ) : ℤ))
    (f : ModularForm 𝒮ℒ (12 * D : ℕ)) :
    levelOneFaberPoly hkd hk4d (ModularForm.mcast hcast (f.pow N)) =
      levelOneFaberPoly hk hk4 f ^ N := by
  subst hd; symm; rw [eq_levelOneFaberPoly_iff]; intro τ
  rw [faberQuotientD_twelve_mul, faberRemForm_twelve_mul_apply, mul_one, eval_pow,
    levelOneFaberPoly_twelve_mul_eval_j, div_pow, ← pow_mul, mul_comm D N,
    div_mul_cancel₀ _ (pow_ne_zero _ (discriminant_ne_zero τ)), mcast_apply,
    _root_.ModularForm.coe_pow, Pi.pow_apply]

/-- For every even weight $k \ge 4$, the Faber polynomial of $E_k$ is monic. -/
theorem monic_levelOneFaberPoly_E {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (hk3 : 3 ≤ k := by omega) :
    (levelOneFaberPoly hk hk4 (ModularForm.E hk3)).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one (faberQuotientD k)
    (natDegree_levelOneFaberPoly_le hk hk4 _) ?_
  rw [coeff_faberQuotientD_levelOneFaberPoly, E_qExpansion_coeff_zero hk3 hk]

/-- For every even weight $k \ge 4$, the Faber polynomial of $E_k$ has degree `faberQuotientD k`. -/
theorem natDegree_levelOneFaberPoly_E {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (hk3 : 3 ≤ k := by omega) :
    (levelOneFaberPoly hk hk4 (ModularForm.E hk3)).natDegree = faberQuotientD k := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_levelOneFaberPoly_le hk hk4 _) ?_
  rw [coeff_faberQuotientD_levelOneFaberPoly, E_qExpansion_coeff_zero hk3 hk]; exact one_ne_zero

@[simp]
theorem natDegree_levelOneFaberPoly_twelve_mul_E {D : ℕ} (hk : Even (12 * D)) (hk4 : 4 ≤ 12 * D)
    (hk3 : 3 ≤ 12 * D := by omega) :
    (levelOneFaberPoly hk hk4 (ModularForm.E hk3)).natDegree = D := by
  simpa using natDegree_levelOneFaberPoly_E hk hk4 hk3

/-! ### $\mathbb{Q}$-Rational Level-One Modular Forms and Rational Faber Polynomials -/

/-- The $\mathbb{Q}$-submodule of weight-$k$ level-one modular forms whose $q$-expansion
coefficients at $\infty$ all lie in $\mathbb{Q} \subset \mathbb{C}$. -/
def ratModularForms (k : ℕ) : Submodule ℚ (ModularForm 𝒮ℒ k) where
  carrier := {f : ModularForm 𝒮ℒ k | ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Set.range (algebraMap ℚ ℂ)}
  zero_mem' n := by
    rw [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]; exact ⟨0, map_zero _⟩
  add_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n; obtain ⟨b, hb⟩ := hg n
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
      map_add, ← ha, ← hb]
    exact ⟨a + b, map_add _ a b⟩
  smul_mem' c {f} hf n := by
    obtain ⟨a, ha⟩ := hf n
    have hcoe : (⇑(c • f) : ℍ → ℂ) = (algebraMap ℚ ℂ c) • ⇑f := by ext τ; simp [Algebra.smul_def]
    rw [hcoe, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, ← ha]
    exact ⟨c * a, map_mul _ c a⟩

theorem ratModularForms_def (k : ℕ) :
    (ratModularForms k : Set (ModularForm 𝒮ℒ k)) =
      {f : ModularForm 𝒮ℒ k | ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Set.range (algebraMap ℚ ℂ)} := by
  rw [ratModularForms]; rfl

@[simp, grind =]
theorem mem_ratModularForms_iff {k : ℕ} {f : ModularForm 𝒮ℒ k} :
    f ∈ ratModularForms k ↔ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Set.range (algebraMap ℚ ℂ) :=
  Iff.rfl

/-- The constant form $1 \in M_0(\mathrm{SL}_2(\mathbb{Z}))$ belongs to `ratModularForms 0`. -/
theorem const_one_mem_ratModularForms : ModularForm.const 1 ∈ ratModularForms 0 := fun n ↦ by
  have h1 : (⇑(ModularForm.const 1 : ModularForm 𝒮ℒ (0 : ℕ)) : ℍ → ℂ) = (1 : ℍ → ℂ) := by
    ext τ; simp
  rw [h1, UpperHalfPlane.qExpansion_one, PowerSeries.coeff_one]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

/-- Every normalized Eisenstein series $E_k$ of even weight $k \ge 3$ belongs to
`ratModularForms k`. -/
theorem E_mem_ratModularForms {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    ModularForm.E hk ∈ ratModularForms k := fun n ↦ by
  rw [E_qExpansion_coeff hk hk2 n]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨-(2 * (k : ℚ) / bernoulli k) * (σ (k - 1) n : ℚ), by simp⟩

/-- `E₄` belongs to `ratModularForms 4`. -/
theorem E₄_mem_ratModularForms : E₄ ∈ ratModularForms 4 :=
  E_mem_ratModularForms (by decide) ⟨2, rfl⟩

/-- `E₆` belongs to `ratModularForms 6`. -/
theorem E₆_mem_ratModularForms : E₆ ∈ ratModularForms 6 :=
  E_mem_ratModularForms (by decide) ⟨3, rfl⟩

/-- `ModularForm.ratModularForms` is preserved by `ModularForm.mcast`. -/
theorem mcast_mem_ratModularForms {k₁ k₂ : ℕ} (h : (k₁ : ℤ) = (k₂ : ℤ))
    {f : ModularForm 𝒮ℒ k₁} (hf : f ∈ ratModularForms k₁) :
    ModularForm.mcast h f ∈ ratModularForms k₂ := fun n ↦ by simpa [coe_mcast] using hf n

/-- `ModularForm.ratModularForms` is closed under multiplication of modular forms. -/
theorem mul_mem_ratModularForms {k₁ k₂ k₃ : ℕ} (h : (k₁ : ℤ) + (k₂ : ℤ) = (k₃ : ℤ))
    {f : ModularForm 𝒮ℒ k₁} {g : ModularForm 𝒮ℒ k₂}
    (hf : f ∈ ratModularForms k₁) (hg : g ∈ ratModularForms k₂) :
    ModularForm.mcast h (f.mul g) ∈ ratModularForms k₃ := fun n ↦ by
  rw [coe_mcast, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul]
  exact (algebraMap ℚ ℂ).range.sum_mem fun ij _ ↦
    (algebraMap ℚ ℂ).range.mul_mem (hf ij.1) (hg ij.2)

/-- `ModularForm.ratModularForms` is closed under nonnegative powers of modular forms. -/
theorem pow_mem_ratModularForms {k k' : ℕ} (N : ℕ) (h : (N : ℤ) * (k : ℤ) = (k' : ℤ))
    {f : ModularForm 𝒮ℒ k} (hf : f ∈ ratModularForms k) :
    ModularForm.mcast h (f.pow N) ∈ ratModularForms k' := by
  induction N generalizing k' with
  | zero =>
    have hk' : k' = 0 := by omega
    subst hk'
    have heq : ModularForm.mcast h (f.pow 0) = ModularForm.const 1 := by
      ext τ; rw [mcast_apply]; exact congrFun (ModularForm.coe_pow f 0) τ
    rw [heq]; exact const_one_mem_ratModularForms
  | succ N ih =>
    have hprev := ih (k' := N * k) (by push_cast; rfl)
    have hadd : ((N * k : ℕ) : ℤ) + (k : ℤ) = (k' : ℤ) := by push_cast at h ⊢; linarith
    have heq : ModularForm.mcast h (f.pow (N + 1)) =
        ModularForm.mcast hadd ((ModularForm.mcast (by push_cast; rfl) (f.pow N)).mul f) := by
      ext τ
      have hp1 := congrFun (ModularForm.coe_pow f (N + 1)) τ
      have hpN := congrFun (ModularForm.coe_pow f N) τ
      have hmul_τ := congrFun (ModularForm.coe_mul (ModularForm.mcast rfl (f.pow N)) f) τ
      simp only [mcast_apply, Pi.pow_apply, Pi.mul_apply] at hp1 hpN hmul_τ ⊢
      rw [hp1, hmul_τ, hpN, pow_succ]
    rw [heq]; exact mul_mem_ratModularForms hadd hprev hf

/-- `ModularForm.ratModularForms` is closed under $\mathbb{Z}$-scalar multiplication. -/
theorem zsmul_mem_ratModularForms {k : ℕ} (m : ℤ) {f : ModularForm 𝒮ℒ k}
    (hf : f ∈ ratModularForms k) : m • f ∈ ratModularForms k := by
  have heq : m • f = (m : ℚ) • f := by ext τ; simp [Algebra.smul_def]
  rw [heq]; exact (ratModularForms k).smul_mem (m : ℚ) hf

/-- `ModularForm.ratModularForms` is closed under finite sums. -/
theorem sum_mem_ratModularForms {ι : Type*} {k : ℕ} (s : Finset ι)
    {g : ι → ModularForm 𝒮ℒ k} (hg : ∀ i ∈ s, g i ∈ ratModularForms k) :
    ∑ i ∈ s, g i ∈ ratModularForms k := (ratModularForms k).sum_mem hg

private lemma eisensteinBasis_mem_ratModularForms (k : ℕ) (ab : monomialBasisFinset k) :
    eisensteinBasis k ab ∈ ratModularForms k := by
  have h1 := pow_mem_ratModularForms ab.1.1 (k' := ab.1.1 * 4) (by push_cast; rfl)
    E₄_mem_ratModularForms
  have h2 := pow_mem_ratModularForms ab.1.2 (k' := ab.1.2 * 6) (by push_cast; rfl)
    E₆_mem_ratModularForms
  have hadd : ((ab.1.1 * 4 : ℕ) : ℤ) + ((ab.1.2 * 6 : ℕ) : ℤ) = (k : ℤ) := by
    have := mem_monomialBasisFinset_iff.mp ab.2; omega
  have heq : eisensteinBasis k ab = ModularForm.mcast hadd
      ((ModularForm.mcast rfl (E₄.pow ab.1.1)).mul (ModularForm.mcast rfl (E₆.pow ab.1.2))) := by
    ext τ; rw [coe_eisensteinBasis_apply, mcast_apply, coe_eisensteinMonomial]; simp
  rw [heq]; exact mul_mem_ratModularForms hadd h1 h2

private lemma ratModularForms_le_span_eisensteinBasis (k : ℕ) :
    ratModularForms k ≤ Submodule.span ℚ (Set.range (eisensteinBasis k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    by_cases hodd : Odd k
    · rw [levelOne_odd_weight_eq_zero hodd.natCast f]; exact Submodule.zero_mem _
    have hk_even : Even k := Nat.not_odd_iff_even.mp hodd
    rcases eq_or_ne k 2 with rfl | hk2
    · rw [rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]; exact Submodule.zero_mem _
    have hab₀ : (k / 4 - k % 4 / 2, k % 4 / 2) ∈ monomialBasisFinset k := by
      rw [mem_monomialBasisFinset_iff]; rcases hk_even with ⟨m, rfl⟩; omega
    let ab₀ : monomialBasisFinset k := ⟨(k / 4 - k % 4 / 2, k % 4 / 2), hab₀⟩
    let m : ModularForm 𝒮ℒ k := eisensteinBasis k ab₀
    obtain ⟨c₀, hc₀⟩ := hf 0
    let f₁ : ModularForm 𝒮ℒ k := f - c₀ • m
    have hf₁_rat : f₁ ∈ ratModularForms k := (ratModularForms k).sub_mem hf
      ((ratModularForms k).smul_mem c₀ (eisensteinBasis_mem_ratModularForms k ab₀))
    have hcusp : (qExpansion 1 f₁).coeff 0 = 0 := by
      have hm_smul : (⇑(c₀ • m) : ℍ → ℂ) = (algebraMap ℚ ℂ c₀) • ⇑m := by
        ext τ; simp [Algebra.smul_def]
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, hm_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_smul, eisensteinBasis_qExpansion_coeff_zero, smul_eq_mul, mul_one,
        ← hc₀, sub_self]
    rw [show f = c₀ • m + f₁ by simp [f₁]]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨ab₀, rfl⟩)) ?_
    by_cases hk12 : k < 12
    · have hc0 : toCuspForm f₁ hcusp = 0 := rank_zero_iff_forall_zero.mp
        (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := (k : ℤ)) (by omega)) _
      have hf₁0 : f₁ = 0 := by ext τ; exact congrArg (fun g : CuspForm 𝒮ℒ k ↦ g τ) hc0
      rw [hf₁0]; exact Submodule.zero_mem _
    · push Not at hk12
      let g₀ : ModularForm 𝒮ℒ ((k : ℤ) - 12) := CuspForm.discriminantEquiv (toCuspForm f₁ hcusp)
      let g : ModularForm 𝒮ℒ (k - 12 : ℕ) := ModularForm.mcast (by omega) g₀
      have hq_eq : qExpansion 1 g * qExpansion 1 discriminant = qExpansion 1 f₁ := by
        rw [mul_comm]
        simpa [g, g₀, coe_mcast] using (qExpansion_eq_qExpansion_discriminant_mul f₁ hcusp).symm
      have hg_rat : g ∈ ratModularForms (k - 12) := fun n ↦
        PowerSeries.coeff_mem_of_coeff_mul_mem (R := (algebraMap ℚ ℂ).range) (m := 1)
          (D := qExpansion 1 discriminant)
          (fun i hi ↦ by
            obtain rfl : i = 0 := by omega
            exact TauCeti.ModularForm.discriminant_qExpansion_coeff_zero)
          discriminant_qExpansion_coeff_one
          (fun i ↦ by
            obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast i
            exact ⟨z, by simpa using hz.symm⟩)
          (fun i ↦ by rw [hq_eq]; exact hf₁_rat i) n
      let mulDelta : ModularForm 𝒮ℒ (k - 12 : ℕ) →ₗ[ℚ] ModularForm 𝒮ℒ k :=
        { toFun := fun h ↦ CuspForm.toModularFormₗ
            (CuspForm.discriminantEquiv.symm (ModularForm.mcast (by omega) h))
          map_add' := fun _ _ ↦ by ext τ; simp [CuspForm.discriminantEquiv, mul_add]
          map_smul' := fun _ _ ↦ by
            ext τ; simp [CuspForm.discriminantEquiv, Algebra.smul_def, mul_left_comm] }
      have hf₁_eq : mulDelta g = f₁ := by
        ext τ; change CuspForm.ofMulDiscriminant (ModularForm.mcast _ g) τ = f₁ τ
        rw [CuspForm.ofMulDiscriminant_apply, mcast_apply]; simp [g, g₀]
      rw [← hf₁_eq]
      refine Submodule.span_induction (p := fun h _ ↦
        mulDelta h ∈ Submodule.span ℚ (Set.range (eisensteinBasis k)))
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun q _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ q hx)
        (ih (k - 12) (by omega) hg_rat)
      rintro _ ⟨ab, rfl⟩
      have hab_mem := mem_monomialBasisFinset_iff.mp ab.2
      let ab₁ : monomialBasisFinset k :=
        ⟨(ab.1.1 + 3, ab.1.2), mem_monomialBasisFinset_iff.mpr (by omega)⟩
      let ab₂ : monomialBasisFinset k :=
        ⟨(ab.1.1, ab.1.2 + 2), mem_monomialBasisFinset_iff.mpr (by omega)⟩
      have hrel : mulDelta (eisensteinBasis (k - 12) ab) =
          (1 / 1728 : ℚ) • eisensteinBasis k ab₁ - (1 / 1728 : ℚ) • eisensteinBasis k ab₂ := by
        ext τ; change CuspForm.ofMulDiscriminant _ τ = _
        rw [CuspForm.ofMulDiscriminant_apply, mcast_apply, sub_apply, smul_apply, smul_apply,
          coe_eisensteinBasis_apply, coe_eisensteinBasis_apply, coe_eisensteinBasis_apply,
          mcast_apply, mcast_apply, mcast_apply, coe_eisensteinMonomial, coe_eisensteinMonomial,
          coe_eisensteinMonomial, discriminant_eq_E₄_cube_sub_E₆_sq]
        simp only [ab₁, ab₂, Algebra.smul_def, map_div₀, map_one, map_ofNat]; ring
      rw [hrel]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab₁, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab₂, rfl⟩))

/-- Every $f \in \mathrm{ratModularForms}(k)$ has rational coordinates in
`ModularForm.eisensteinBasis k`. -/
theorem eisensteinBasis_repr_mem_range_rat {k : ℕ} (f : ratModularForms k)
    (ab : monomialBasisFinset k) :
    (eisensteinBasis k).repr f.1 ab ∈ Set.range (algebraMap ℚ ℂ) := by
  refine Submodule.span_induction
    (p := fun g _ ↦ (eisensteinBasis k).repr g ab ∈ Set.range (algebraMap ℚ ℂ))
    ?_ (⟨0, by simp⟩) (fun _ _ _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩ ↦ ⟨qx + qy, by simp [← hqx, ← hqy]⟩) ?_
    (ratModularForms_le_span_eisensteinBasis k f.2)
  · rintro _ ⟨ab', rfl⟩
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  · intro q x _ ⟨qx, hqx⟩
    have hsmul : q • x = (algebraMap ℚ ℂ q) • x := by ext τ; simp [Algebra.smul_def]
    rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hqx]
    exact ⟨q * qx, map_mul _ q qx⟩

/-- The $\mathbb{Q}$-linear coordinate map extracting the $(a, b)$-th Eisenstein monomial
coefficient in $\mathbb{Q}$ of $f \in \mathrm{ratModularForms}(k)$. -/
def ratEisensteinRepr (k : ℕ) (ab : monomialBasisFinset k) : ratModularForms k →ₗ[ℚ] ℚ where
  toFun f := (eisensteinBasis_repr_mem_range_rat f ab).choose
  map_add' f g := by
    apply (algebraMap ℚ ℂ).injective
    rw [map_add, (eisensteinBasis_repr_mem_range_rat (f + g) ab).choose_spec,
      (eisensteinBasis_repr_mem_range_rat f ab).choose_spec,
      (eisensteinBasis_repr_mem_range_rat g ab).choose_spec, Submodule.coe_add, map_add,
      Finsupp.coe_add, Pi.add_apply]
  map_smul' q f := by
    apply (algebraMap ℚ ℂ).injective
    have hsmul : (q • f).1 = (algebraMap ℚ ℂ q) • f.1 := by ext τ; simp [Algebra.smul_def]
    rw [RingHom.id_apply, smul_eq_mul, map_mul,
      (eisensteinBasis_repr_mem_range_rat (q • f) ab).choose_spec,
      (eisensteinBasis_repr_mem_range_rat f ab).choose_spec, hsmul, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]

theorem ratEisensteinRepr_def (k : ℕ) (ab : monomialBasisFinset k) (f : ratModularForms k) :
    ratEisensteinRepr k ab f = (eisensteinBasis_repr_mem_range_rat f ab).choose := by
  rw [ratEisensteinRepr]; rfl

/-- `algebraMap ℚ ℂ` sends `ratEisensteinRepr k ab f` to `(eisensteinBasis k).repr f.1 ab`. -/
theorem coe_ratEisensteinRepr (k : ℕ) (ab : monomialBasisFinset k) (f : ratModularForms k) :
    algebraMap ℚ ℂ (ratEisensteinRepr k ab f) = (eisensteinBasis k).repr f.1 ab :=
  (eisensteinBasis_repr_mem_range_rat f ab).choose_spec

/-- Coercion of `ratEisensteinRepr k ab f` to $\mathbb{C}$ equals
`(eisensteinBasis k).repr f.1 ab`. -/
@[simp]
theorem ratCast_ratEisensteinRepr (k : ℕ) (ab : monomialBasisFinset k) (f : ratModularForms k) :
    ((ratEisensteinRepr k ab f : ℚ) : ℂ) = (eisensteinBasis k).repr f.1 ab := by
  simpa using coe_ratEisensteinRepr k ab f

/-- Existence and uniqueness of $P \in \mathbb{Q}[X]$ lifting `levelOneFaberPoly hk hk4 f.1`. -/
theorem exists_unique_map_eq_levelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ratModularForms k) :
    ∃! P : ℚ[X], P.map (algebraMap ℚ ℂ) = levelOneFaberPoly hk hk4 f.1 := by
  let P₀ : ℚ[X] := ∑ ab : monomialBasisFinset k,
    C (ratEisensteinRepr k ab f) * faberBasisPoly ℚ (faberQuotientD k) (ab.1.1 / 3)
  have hP₀ : P₀.map (algebraMap ℚ ℂ) = levelOneFaberPoly hk hk4 f.1 := by
    rw [levelOneFaberPoly_eq_sum]
    simp only [P₀, Polynomial.map_sum, Polynomial.map_mul, map_C, coe_ratEisensteinRepr,
      map_faberBasisPoly]
    rfl
  exact ⟨P₀, hP₀, fun P hP ↦
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective (hP.trans hP₀.symm)⟩

/-- The $\mathbb{Q}$-linear Faber polynomial map `ratModularForms k →ₗ[ℚ] ℚ[X]` ($k \ge 4$ even). -/
def ratLevelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) : ratModularForms k →ₗ[ℚ] ℚ[X] where
  toFun f := (exists_unique_map_eq_levelOneFaberPoly hk hk4 f).choose
  map_add' f g := by
    apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [Polynomial.map_add, (exists_unique_map_eq_levelOneFaberPoly hk hk4 (f + g)).choose_spec.1,
      (exists_unique_map_eq_levelOneFaberPoly hk hk4 f).choose_spec.1,
      (exists_unique_map_eq_levelOneFaberPoly hk hk4 g).choose_spec.1, Submodule.coe_add,
      levelOneFaberPoly_add]
  map_smul' q f := by
    apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    have hsmul : (q • f).1 = (algebraMap ℚ ℂ q) • f.1 := by ext τ; simp [Algebra.smul_def]
    rw [RingHom.id_apply, Polynomial.map_smul,
      (exists_unique_map_eq_levelOneFaberPoly hk hk4 (q • f)).choose_spec.1,
      (exists_unique_map_eq_levelOneFaberPoly hk hk4 f).choose_spec.1, hsmul,
      levelOneFaberPoly_smul, Algebra.smul_def]

theorem ratLevelOneFaberPoly_def {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f : ratModularForms k) :
    ratLevelOneFaberPoly hk hk4 f = (exists_unique_map_eq_levelOneFaberPoly hk hk4 f).choose := by
  rw [ratLevelOneFaberPoly]; rfl

@[simp]
theorem map_ratLevelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f : ratModularForms k) :
    (ratLevelOneFaberPoly hk hk4 f).map (algebraMap ℚ ℂ) = levelOneFaberPoly hk hk4 f.1 :=
  (exists_unique_map_eq_levelOneFaberPoly hk hk4 f).choose_spec.1

/-- Uniqueness characterization of `ModularForm.ratLevelOneFaberPoly`. -/
theorem eq_ratLevelOneFaberPoly_iff {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {f : ratModularForms k}
    {P : ℚ[X]} :
    P = ratLevelOneFaberPoly hk hk4 f ↔ P.map (algebraMap ℚ ℂ) = levelOneFaberPoly hk hk4 f.1 :=
  ⟨fun h ↦ h ▸ map_ratLevelOneFaberPoly hk hk4 f,
    (exists_unique_map_eq_levelOneFaberPoly hk hk4 f).choose_spec.2 P⟩

/-- Explicit expansion of `ModularForm.ratLevelOneFaberPoly` over $\mathbb{Q}[X]$ via
`ModularForm.ratEisensteinRepr`. -/
theorem ratLevelOneFaberPoly_eq_sum {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (f : ratModularForms k) :
    ratLevelOneFaberPoly hk hk4 f =
      ∑ ab : monomialBasisFinset k, C (ratEisensteinRepr k ab f) *
        (X ^ (ab.1.1 / 3) * (X - C 1728) ^ (faberQuotientD k - ab.1.1 / 3)) := by
  symm; rw [eq_ratLevelOneFaberPoly_iff, levelOneFaberPoly_eq_sum]
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, coe_ratEisensteinRepr,
    Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_ofNat, map_ofNat]

@[simp]
theorem aeval_j_ratLevelOneFaberPoly_mul {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ratModularForms k) (τ : ℍ) :
    aeval (TauCeti.ModularForm.j τ) (ratLevelOneFaberPoly hk hk4 f) *
      (discriminant τ ^ faberQuotientD k * faberRemForm k τ) = f.1 τ := by
  rw [← eval_map_algebraMap, map_ratLevelOneFaberPoly, levelOneFaberPoly_eval_j_mul]

/-- At weight $k = 12 D$ ($D \ge 1$), evaluating `ratLevelOneFaberPoly` at $j(\tau)$ equals
$f(\tau) / \Delta(\tau)^D$ for every $\tau \in \mathbb{H}$. -/
theorem aeval_j_ratLevelOneFaberPoly_twelve_mul {D : ℕ} (hk : Even (12 * D)) (hk4 : 4 ≤ 12 * D)
    (f : ratModularForms (12 * D)) (τ : ℍ) :
    aeval (TauCeti.ModularForm.j τ) (ratLevelOneFaberPoly hk hk4 f) =
      f.1 τ / discriminant τ ^ D := by
  rw [← eval_map_algebraMap, map_ratLevelOneFaberPoly, levelOneFaberPoly_twelve_mul_eval_j]

/-- Degree bound $\deg(P_f) \le \mathrm{faberQuotientD}(k)$ for `ratLevelOneFaberPoly`. -/
theorem natDegree_ratLevelOneFaberPoly_le {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ratModularForms k) : (ratLevelOneFaberPoly hk hk4 f).natDegree ≤ faberQuotientD k := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, map_ratLevelOneFaberPoly]
  exact natDegree_levelOneFaberPoly_le hk hk4 f.1

/-- Degree bound $\deg(P_f) \le D$ for `ratLevelOneFaberPoly` at weight $12 D$. -/
theorem natDegree_ratLevelOneFaberPoly_twelve_mul_le {D : ℕ} (hk : Even (12 * D))
    (hk4 : 4 ≤ 12 * D) (f : ratModularForms (12 * D)) :
    (ratLevelOneFaberPoly hk hk4 f).natDegree ≤ D := by
  simpa using natDegree_ratLevelOneFaberPoly_le hk hk4 f

/-- Casting the degree-`faberQuotientD k` coefficient of `ratLevelOneFaberPoly hk hk4 f` to
$\mathbb{C}$ recovers `(qExpansion 1 f.1).coeff 0`. -/
theorem coeff_faberQuotientD_ratLevelOneFaberPoly {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (f : ratModularForms k) :
    algebraMap ℚ ℂ ((ratLevelOneFaberPoly hk hk4 f).coeff (faberQuotientD k)) =
      (qExpansion 1 f.1).coeff 0 := by
  rw [← coeff_map, map_ratLevelOneFaberPoly, coeff_faberQuotientD_levelOneFaberPoly]

/-- For even weight $k \ge 4$, the rational Faber polynomial of $E_k$ has degree
`faberQuotientD k`. -/
theorem natDegree_ratLevelOneFaberPoly_E {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (hk3 : 3 ≤ k := by omega) :
    (ratLevelOneFaberPoly hk hk4 ⟨ModularForm.E hk3, E_mem_ratModularForms hk3 hk⟩).natDegree =
      faberQuotientD k := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, map_ratLevelOneFaberPoly]
  exact natDegree_levelOneFaberPoly_E hk hk4 hk3

/-- At weight $12 D$ ($D \ge 1$), the rational Faber polynomial of $E_{12 D}$ has degree $D$. -/
theorem natDegree_ratLevelOneFaberPoly_twelve_mul_E {D : ℕ} (hk : Even (12 * D))
    (hk4 : 4 ≤ 12 * D) (hk3 : 3 ≤ 12 * D := by omega) :
    (ratLevelOneFaberPoly hk hk4 ⟨ModularForm.E hk3, E_mem_ratModularForms hk3 hk⟩).natDegree =
      D := by simpa using natDegree_ratLevelOneFaberPoly_E hk hk4 hk3

/-- For even $k \ge 4$, the rational Faber polynomial of $E_k$ is monic in $\mathbb{Q}[X]$. -/
theorem monic_ratLevelOneFaberPoly_E {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (hk3 : 3 ≤ k := by omega) :
    (ratLevelOneFaberPoly hk hk4 ⟨ModularForm.E hk3, E_mem_ratModularForms hk3 hk⟩).Monic := by
  rw [Monic, leadingCoeff, natDegree_ratLevelOneFaberPoly_E hk hk4 hk3]
  apply (algebraMap ℚ ℂ).injective
  rw [coeff_faberQuotientD_ratLevelOneFaberPoly, E_qExpansion_coeff_zero hk3 hk, map_one]

@[simp]
theorem ratLevelOneFaberPoly_zsmul_mk {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (m : ℤ)
    {f : ModularForm 𝒮ℒ k} (hf : f ∈ ratModularForms k) :
    ratLevelOneFaberPoly hk hk4 ⟨m • f, zsmul_mem_ratModularForms m hf⟩ =
      m • ratLevelOneFaberPoly hk hk4 ⟨f, hf⟩ :=
  map_zsmul (ratLevelOneFaberPoly hk hk4) m ⟨f, hf⟩

/-- Finite-sum compatibility of `ratLevelOneFaberPoly` on subtype constructors. -/
theorem ratLevelOneFaberPoly_sum_mk {ι : Type*} {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (s : Finset ι) (g : ι → ModularForm 𝒮ℒ k) (hg : ∀ i, g i ∈ ratModularForms k) :
    ratLevelOneFaberPoly hk hk4 ⟨∑ i ∈ s, g i, sum_mem_ratModularForms s fun i _ ↦ hg i⟩ =
      ∑ i ∈ s, ratLevelOneFaberPoly hk hk4 ⟨g i, hg i⟩ := by
  have hsub : (⟨∑ i ∈ s, g i, sum_mem_ratModularForms s fun i _ ↦ hg i⟩ : ratModularForms k) =
      ∑ i ∈ s, ⟨g i, hg i⟩ := Subtype.ext (by simp)
  rw [hsub, map_sum]

/-- Compatibility of `ratLevelOneFaberPoly` with `ModularForm.mcast`. -/
theorem ratLevelOneFaberPoly_mcast {k₁ k₂ : ℕ} (h : (k₁ : ℤ) = (k₂ : ℤ))
    (hk₁ : Even k₁) (hk4₁ : 4 ≤ k₁) (hk₂ : Even k₂) (hk4₂ : 4 ≤ k₂) (f : ratModularForms k₁) :
    ratLevelOneFaberPoly hk₂ hk4₂ ⟨ModularForm.mcast h f.1, mcast_mem_ratModularForms h f.2⟩ =
      ratLevelOneFaberPoly hk₁ hk4₁ f := by
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [map_ratLevelOneFaberPoly, map_ratLevelOneFaberPoly, levelOneFaberPoly_mcast]

/-- Multiplicativity of `ratLevelOneFaberPoly` across weights $12 D_1$ and $12 D_2$. -/
theorem ratLevelOneFaberPoly_twelve_mul_mul {D₁ D₂ : ℕ}
    (hk₁ : Even (12 * D₁)) (hk4₁ : 4 ≤ 12 * D₁) (hk₂ : Even (12 * D₂)) (hk4₂ : 4 ≤ 12 * D₂)
    (hk₁₂ : Even (12 * (D₁ + D₂))) (hk4₁₂ : 4 ≤ 12 * (D₁ + D₂))
    (hcast : ((12 * D₁ : ℕ) : ℤ) + ((12 * D₂ : ℕ) : ℤ) = ((12 * (D₁ + D₂) : ℕ) : ℤ))
    (f : ratModularForms (12 * D₁)) (g : ratModularForms (12 * D₂)) :
    ratLevelOneFaberPoly hk₁₂ hk4₁₂
        ⟨ModularForm.mcast hcast (f.1.mul g.1), mul_mem_ratModularForms hcast f.2 g.2⟩ =
      ratLevelOneFaberPoly hk₁ hk4₁ f * ratLevelOneFaberPoly hk₂ hk4₂ g := by
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [map_ratLevelOneFaberPoly, Polynomial.map_mul, map_ratLevelOneFaberPoly,
    map_ratLevelOneFaberPoly, levelOneFaberPoly_twelve_mul_mul]

/-- Power compatibility of `ratLevelOneFaberPoly` at weights $12 D \mapsto 12 d$ ($d = N D$). -/
theorem ratLevelOneFaberPoly_twelve_mul_pow {D N d : ℕ} (hd : N * D = d)
    (hk : Even (12 * D)) (hk4 : 4 ≤ 12 * D) (hkd : Even (12 * d)) (hk4d : 4 ≤ 12 * d)
    (hcast : (N : ℤ) * ((12 * D : ℕ) : ℤ) = ((12 * d : ℕ) : ℤ))
    (f : ratModularForms (12 * D)) :
    ratLevelOneFaberPoly hkd hk4d
        ⟨ModularForm.mcast hcast (f.1.pow N), pow_mem_ratModularForms N hcast f.2⟩ =
      ratLevelOneFaberPoly hk hk4 f ^ N := by
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [map_ratLevelOneFaberPoly, Polynomial.map_pow, map_ratLevelOneFaberPoly,
    levelOneFaberPoly_twelve_mul_pow hd]

/-! ### 3. Rationality and Dyadic 2-Adic Unit Property of $\pi^{12 D} / \zeta(12 D)$ -/

/-- The rational number $-(12 D)! / (2^{12 D - 1} B_{12 D})$, equal for $D \ge 1$ to
$\pi^{12 D} / \zeta(12 D)$. -/
def piPowDivZetaTwelve (D : ℕ) : ℚ :=
  -(((12 * D).factorial : ℚ) / (2 ^ (12 * D - 1) * bernoulli (12 * D)))

theorem piPowDivZetaTwelve_def (D : ℕ) :
    piPowDivZetaTwelve D =
      -(((12 * D).factorial : ℚ) / (2 ^ (12 * D - 1) * bernoulli (12 * D))) := by
  rw [piPowDivZetaTwelve]

private lemma bernoulli_twelve_mul_ne_zero (D : ℕ) : bernoulli (12 * D) ≠ 0 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · intro h0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ∣ (bernoulli (2 * (6 * D))).den :=
      Bernoulli.dvd_den_bernoulli (by omega) (one_dvd _)
    rw [show 2 * (6 * D) = 12 * D by ring, h0, Rat.den_zero] at hdvd; omega

/-- `ModularForm.piPowDivZetaTwelve D` is nonzero for every $D \in \mathbb{N}$. -/
theorem piPowDivZetaTwelve_ne_zero (D : ℕ) : piPowDivZetaTwelve D ≠ 0 := by
  rw [piPowDivZetaTwelve_def, neg_ne_zero]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (bernoulli_twelve_mul_ne_zero D))

/-- Euler identity casting `piPowDivZetaTwelve D` ($D \ge 1$) to $\pi^{12 D} / \zeta(12 D)$ in
$\mathbb{C}$. -/
theorem coe_piPowDivZetaTwelve {D : ℕ} (hD : 1 ≤ D) :
    ((piPowDivZetaTwelve D : ℚ) : ℂ) = (Real.pi : ℂ) ^ (12 * D) / riemannZeta (12 * D) := by
  set m : ℕ := 12 * D with hm_def
  have hzeta := riemannZeta_two_mul_nat (k := 6 * D) (by omega)
  have harg : (2 * ((6 * D : ℕ) : ℂ)) = (12 * (D : ℂ)) := by push_cast; ring
  have hsign : (-1 : ℂ) ^ (6 * D + 1) = -1 := Odd.neg_one_pow ⟨3 * D, by omega⟩
  rw [harg, hsign, show 2 * (6 * D) = m by omega] at hzeta
  have hB : (bernoulli m : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (bernoulli_twelve_mul_ne_zero D)
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : (Real.pi : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2 : (2 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [piPowDivZetaTwelve_def, ← hm_def, hzeta]
  push_cast; field_simp [hB, hfac, hpi, h2]

private lemma digits_two_sum_twelve_mul_two_pow (m : ℕ) :
    (Nat.digits 2 (12 * 2 ^ m)).sum = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 12 * 2 ^ (m + 1) = 2 * (12 * 2 ^ m) by ring,
      Nat.digits_def' (by decide : 1 < 2) (by positivity),
      Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2), List.sum_cons, zero_add, ih]

/-- When $D = 2^m$, $\pi^{12 D} / \zeta(12 D) \in \mathbb{Q}$ is a $2$-adic unit:
$v_2(\mathrm{piPowDivZetaTwelve}(2^m)) = 0$. -/
theorem padicValRat_two_piPowDivZetaTwelve_two_pow (m : ℕ) :
    padicValRat 2 (piPowDivZetaTwelve (2 ^ m)) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k : ℕ := 12 * 2 ^ m
  have hk_pos : 12 ≤ k := by have := Nat.one_le_pow m 2 (by decide); omega
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow_ne : (2 : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hB_ne : bernoulli k ≠ 0 := bernoulli_twelve_mul_ne_zero (2 ^ m)
  rw [piPowDivZetaTwelve_def, show 12 * 2 ^ m = k from rfl, padicValRat.neg,
    padicValRat.div hfac_ne (mul_ne_zero hpow_ne hB_ne), padicValRat.mul hpow_ne hB_ne,
    padicValRat.of_nat, padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.self one_lt_two, mul_one]
  have hlegendre : multiplicity 2 k.factorial = k - 2 := by
    have h := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := k)
    rwa [show 2 - 1 = 1 from rfl, one_mul, digits_two_sum_twelve_mul_two_pow m] at h
  have hbern : padicValRat 2 (bernoulli k) = -1 := by
    have hb := Bernoulli.padicValRat_bernoulli (p := 2) (k := 6 * 2 ^ m) (by positivity) (one_dvd _)
    rwa [show 2 * (6 * 2 ^ m) = k by ring] at hb
  rw [hlegendre, hbern]; omega

end ModularForm

namespace Polynomial

/-! ### 4. Dumas's Single-Segment Coprime 2-Adic Irreducibility Criterion over $\mathbb{Q}$ -/

private def twoAdicAddVal : AddValuation ℚ (WithTop ℝ) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  AddValuation.of
    (fun q : ℚ ↦ if q = 0 then (⊤ : WithTop ℝ) else ((padicValRat 2 q : ℝ) : WithTop ℝ))
    (by simp) (by simp)
    (fun x y ↦ by
      by_cases hxy : x + y = 0; · simp [hxy]
      by_cases hx : x = 0; · simp [hx]
      by_cases hy : y = 0; · simp [hy]
      simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact_mod_cast padicValRat.min_le_padicValRat_add (p := 2) hxy)
    (fun x y ↦ by
      by_cases hx : x = 0; · simp [hx]
      by_cases hy : y = 0; · simp [hy]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte, padicValRat.mul hx hy, Int.cast_add, WithTop.coe_add])

private lemma twoAdicAddVal_apply (q : ℚ) :
    twoAdicAddVal q = if q = 0 then (⊤ : WithTop ℝ) else ((padicValRat 2 q : ℝ) : WithTop ℝ) := rfl

/-- **Dumas's 2-adic irreducibility criterion over $\mathbb{Q}$**: if $P \in \mathbb{Q}[X]$ is
monic of degree $d \ge 1$ with $P(0) \ne 0$, $\gcd(|v_2(P(0))|, d) = 1$, and
$v_2(P_r) \ge v_2(P(0)) (d - r) / d$ for every $0 < r < d$ with $P_r \ne 0$, then $P$ is
irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_of_twoAdic_dumas {P : ℚ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree)
    (hc0 : P.coeff 0 ≠ 0) (hcop : (padicValRat 2 (P.coeff 0)).natAbs.Coprime P.natDegree)
    (hbound : ∀ r : ℕ, 0 < r → r < P.natDegree → P.coeff r ≠ 0 →
      ((padicValRat 2 (P.coeff 0) : ℚ) * ((P.natDegree - r : ℕ) : ℚ)) / (P.natDegree : ℚ) ≤
        (padicValRat 2 (P.coeff r) : ℚ)) :
    Irreducible P := by
  have hint : ∀ x : ℚ, x ≠ 0 → ∃ n : ℤ, twoAdicAddVal x = ((n : ℝ) : WithTop ℝ) :=
    fun x hx ↦ ⟨padicValRat 2 x, by simp [twoAdicAddVal_apply, hx]⟩
  have ha : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hc0
  have htr_val : twoAdicAddVal P.trailingCoeff = ((padicValRat 2 (P.coeff 0) : ℝ) : WithTop ℝ) := by
    rw [trailingCoeff, ha, twoAdicAddVal_apply]; simp [hc0]
  have hld_val : twoAdicAddVal P.leadingCoeff = 0 := by rw [hP.leadingCoeff, twoAdicAddVal.map_one]
  have htr : twoAdicAddVal P.trailingCoeff ≠ ⊤ := htr_val ▸ WithTop.coe_ne_top
  have hld : twoAdicAddVal P.leadingCoeff ≠ ⊤ := hld_val ▸ WithTop.zero_ne_top
  refine irreducible_of_forall_mem_newtonSlopes_eq_div hint hc0 (by omega)
    (a := -padicValRat 2 (P.coeff 0)) (by simpa using hcop) ?_
  refine (forall_mem_newtonSlopes_eq_iff htr hld).mpr ⟨?_, fun r ↦ ?_⟩
  · have hd_ne : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [htr_val, hld_val, ha, WithTop.untop₀_zero, WithTop.untop₀_coe]
    push_cast; field_simp [hd_ne]; ring
  · by_cases hcr : P.coeff r = 0
    · rw [hcr, twoAdicAddVal.map_zero]; exact le_top
    have hr_le : r ≤ P.natDegree := le_natDegree_of_ne_zero hcr
    rw [htr_val, ha, WithTop.untop₀_coe, Nat.cast_zero, sub_zero, twoAdicAddVal_apply]
    simp only [hcr, ↓reduceIte, WithTop.coe_le_coe]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp
    rcases lt_or_eq_of_le hr_le with hr_lt | rfl
    · have hq := Rat.cast_le (K := ℝ).mpr (hbound r hr_pos hr_lt hcr)
      have hd_ne : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast [Nat.cast_sub hr_lt.le] at hq ⊢
      have hlin : (padicValRat 2 (P.coeff 0) : ℝ) +
          -(padicValRat 2 (P.coeff 0) : ℝ) / (P.natDegree : ℝ) * (r : ℝ) =
          (padicValRat 2 (P.coeff 0) : ℝ) * ((P.natDegree : ℝ) - (r : ℝ)) /
            (P.natDegree : ℝ) := by field_simp [hd_ne]; ring
      linarith
    · have hc_top : P.coeff P.natDegree = 1 := hP.coeff_natDegree
      have hd_ne : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hc_top, padicValRat.one]; push_cast; field_simp [hd_ne]; linarith

/-- Scaled corollary of `Polynomial.irreducible_of_twoAdic_dumas`: for any nonzero scalar
$c \in \mathbb{Q}$ and monic $P \in \mathbb{Q}[X]$ satisfying Dumas's $2$-adic conditions,
$C(c) \cdot P$ is irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_C_mul_of_twoAdic_dumas {c : ℚ} (hc : c ≠ 0) {P : ℚ[X]}
    (hP : P.Monic) (hd : 1 ≤ P.natDegree) (hc0 : P.coeff 0 ≠ 0)
    (hcop : (padicValRat 2 (P.coeff 0)).natAbs.Coprime P.natDegree)
    (hbound : ∀ r : ℕ, 0 < r → r < P.natDegree → P.coeff r ≠ 0 →
      ((padicValRat 2 (P.coeff 0) : ℚ) * ((P.natDegree - r : ℕ) : ℚ)) / (P.natDegree : ℚ) ≤
        (padicValRat 2 (P.coeff r) : ℚ)) :
    Irreducible (C c * P) := by
  let u : (ℚ[X])ˣ := ⟨C c, C c⁻¹, by rw [← C_mul, mul_inv_cancel₀ hc, C_1],
    by rw [← C_mul, inv_mul_cancel₀ hc, C_1]⟩
  have hassoc : Associated P (C c * P) := ⟨u, by simp [u, mul_comm]⟩
  exact hassoc.irreducible_iff.mp (irreducible_of_twoAdic_dumas hP hd hc0 hcop hbound)

end Polynomial

end Papers.arxiv_2605_09738

end
