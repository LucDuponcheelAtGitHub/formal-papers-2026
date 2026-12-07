module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.AbelianKroneckerFactor
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Papers.arxiv_2610_39637.ThmKBasic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Harmonic Analysis, Kronecker Maps, and Disintegrations on the Kronecker Factor

This module formalizes the Kronecker-map lemmas and disintegration theory from Subsection 2.3
(`sections/thmK.tex`, lines 342–434) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. Characters, trigonometric polynomials, Stone–Weierstrass uniform/$L^2$ density, Parseval's
   identity, $L^1$/$L^2$ continuity of translation, and the $L^2$ mean ergodic theorem on
   `MeasureTheory.AbelianKroneckerGroup α`.
2. Existence and eigenfunction factorization of Kronecker maps (`lem_kron_a`, `lem_kron_b`,
   `lem_kron_b_unique`).
3. Disintegrations `dis μ κ` and fiberwise conditional expectations `tilde μ κ F` over rotation
   factors `IsRotationFactor`, establishing product reconstruction, fiber concentration, the
   conditional-expectation identification `IsRotationFactor.ae_eq_condExp_tilde`, the defining
   projection identity, and almost-everywhere equivariance.
4. Full $L^2$ Kronecker conditional expectation and spectral/weak-mixing characterization
   (`lem_kron_c`, `lem_kron_c_tilde`, `lem_kron_c_weaklyMixing`,
   `isWeaklyMixingFunction_sub_tilde`, `IsWeaklyMixingFunction.tilde_ae_eq_zero`) and pullback
   under factor maps.

## Main declarations

* `Papers.arxiv_2610_39637.kroneckerChar`, `Papers.arxiv_2610_39637.kroneckerCharSet`,
  `Papers.arxiv_2610_39637.IsKroneckerCharacter`, `Papers.arxiv_2610_39637.IsTrigPoly`.
* `Papers.arxiv_2610_39637.exists_isTrigPoly_memLp_approx`,
  `Papers.arxiv_2610_39637.eventually_integral_norm_translate_sub_lt`,
  `Papers.arxiv_2610_39637.tendsto_rotation_folnerSumAvg_l2`.
* `Papers.arxiv_2610_39637.lem_kron_a`, `Papers.arxiv_2610_39637.lem_kron_b_unique`,
  `Papers.arxiv_2610_39637.lem_kron_b`.
* `Papers.arxiv_2610_39637.IsRotationFactor`, `Papers.arxiv_2610_39637.dis`,
  `Papers.arxiv_2610_39637.tilde`, `Papers.arxiv_2610_39637.IsRotationFactor.ae_eq_condExp_tilde`,
  `Papers.arxiv_2610_39637.lem_kron_c`, `Papers.arxiv_2610_39637.lem_kron_c_tilde`,
  `Papers.arxiv_2610_39637.lem_kron_c_weaklyMixing`.

## Source correspondence

* `sections/thmK.tex`:
  * Definition 2.7 (lines 350–360): `MeasureTheory.IsAbelianKroneckerMap`,
    `IsRotationFactor`.
  * Lemma 2.8 (a)–(c) (lines 362–412): `lem_kron_a`, `lem_kron_b_unique`,
    `lem_kron_b`, `lem_kron_c`, `lem_kron_c_tilde`, `lem_kron_c_weaklyMixing`,
    `isWeaklyMixingFunction_sub_tilde`, `IsWeaklyMixingFunction.tilde_ae_eq_zero`.
  * Disintegrations (lines 414–434): `dis`, `tilde`,
    `IsRotationFactor.map_prodMk_eq_compProd`, `IsRotationFactor.ae_dis_preimage_singleton`,
    `IsRotationFactor.ae_eq_condExp_tilde`, `IsRotationFactor.integral_comp_mul_tilde`,
    `IsRotationFactor.ae_tilde_vadd`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Characters, trigonometric polynomials, and translation on the Kronecker group -/

section TorusAndKroneckerChars

/-- Multiplicative character `z ↦ exp(2πi ∑_j n_j z_j)` on `CountableTorus`. -/
noncomputable def torusChar (n : ℕ →₀ ℤ) (z : CountableTorus) : ℂ :=
  (AddCircle.toCircle (n.sum fun j k ↦ k • z j) : ℂ)

lemma torusChar_def (n : ℕ →₀ ℤ) (z : CountableTorus) :
    torusChar n z = (AddCircle.toCircle (n.sum fun j k ↦ k • z j) : ℂ) := by rfl

private lemma continuous_torusChar (n : ℕ →₀ ℤ) : Continuous (torusChar n) := by
  refine continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp ?_)
  simp only [Finsupp.sum]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_zsmul _).comp (continuous_apply j)

private lemma torusChar_add (n : ℕ →₀ ℤ) (z w : CountableTorus) :
    torusChar n (z + w) = torusChar n z * torusChar n w := by
  simp only [torusChar, Pi.add_apply, smul_add, Finsupp.sum_add, AddCircle.toCircle_add,
    Circle.coe_mul]

private lemma torusChar_zero_arg (n : ℕ →₀ ℤ) : torusChar n 0 = 1 := by
  simp [torusChar]

private lemma torusChar_add_index (n n' : ℕ →₀ ℤ) (z : CountableTorus) :
    torusChar (n + n') z = torusChar n z * torusChar n' z := by
  have hsum : ((n + n').sum fun j k ↦ k • z j) =
      (n.sum fun j k ↦ k • z j) + n'.sum fun j k ↦ k • z j :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
  simp only [torusChar, hsum, AddCircle.toCircle_add, Circle.coe_mul]

private lemma torusChar_zero_index (z : CountableTorus) : torusChar 0 z = 1 := by
  simp [torusChar]

private lemma torusChar_neg_index (n : ℕ →₀ ℤ) (z : CountableTorus) :
    torusChar (-n) z = conj (torusChar n z) := by
  have hneg : ((-n).sum fun j k ↦ k • z j) = -(n.sum fun j k ↦ k • z j) := by
    rw [Finsupp.sum_neg_index (h := fun j k ↦ k • z j) (fun _ ↦ zero_smul _ _)]
    simp only [neg_smul, Finsupp.sum_neg]
  simp only [torusChar, hneg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private lemma norm_torusChar (n : ℕ →₀ ℤ) (z : CountableTorus) : ‖torusChar n z‖ = 1 :=
  Circle.norm_coe _

private lemma torusChar_single (j : ℕ) (z : CountableTorus) :
    torusChar (Finsupp.single j 1) z = (AddCircle.toCircle (z j) : ℂ) := by
  simp [torusChar, Finsupp.sum_single_index]

variable {Γ : Type*} [AddCommGroup Γ]

/-- Restriction of `torusChar n` to a continuous map on `AbelianKroneckerGroup α`. -/
noncomputable def kroneckerChar (α : Γ →+ CountableTorus) (n : ℕ →₀ ℤ) :
    C(AbelianKroneckerGroup α, ℂ) :=
  ⟨fun z ↦ torusChar n z.1, (continuous_torusChar n).comp continuous_subtype_val⟩

@[simp, grind =]
lemma kroneckerChar_apply (α : Γ →+ CountableTorus) (n : ℕ →₀ ℤ) (z : AbelianKroneckerGroup α) :
    kroneckerChar α n z = torusChar n z.1 := by rfl

/-- The family of continuous characters on `AbelianKroneckerGroup α` restricted from
`CountableTorus`. -/
noncomputable def kroneckerCharSet (α : Γ →+ CountableTorus) : Set C(AbelianKroneckerGroup α, ℂ) :=
  Set.range (kroneckerChar α)

lemma kroneckerCharSet_def (α : Γ →+ CountableTorus) :
    kroneckerCharSet α = Set.range (kroneckerChar α) := by rfl

@[simp, grind =]
lemma mem_kroneckerCharSet_iff {α : Γ →+ CountableTorus} {χ : C(AbelianKroneckerGroup α, ℂ)} :
    χ ∈ kroneckerCharSet α ↔ ∃ n : ℕ →₀ ℤ, kroneckerChar α n = χ := by rfl

/-- A continuous unit-circle character `φ : C(K, ℂ)` on an additive topological group `K`. -/
def IsKroneckerCharacter {K : Type*} [AddCommGroup K] [TopologicalSpace K] (φ : C(K, ℂ)) : Prop :=
  φ 0 = 1 ∧ (∀ z w : K, φ (z + w) = φ z * φ w) ∧ ∀ z : K, ‖φ z‖ = 1

lemma isKroneckerCharacter_def {K : Type*} [AddCommGroup K] [TopologicalSpace K] (φ : C(K, ℂ)) :
    IsKroneckerCharacter φ =
      (φ 0 = 1 ∧ (∀ z w : K, φ (z + w) = φ z * φ w) ∧ ∀ z : K, ‖φ z‖ = 1) := by rfl

@[simp, grind =]
lemma isKroneckerCharacter_iff {K : Type*} [AddCommGroup K] [TopologicalSpace K] {φ : C(K, ℂ)} :
    IsKroneckerCharacter φ ↔
      φ 0 = 1 ∧ (∀ z w : K, φ (z + w) = φ z * φ w) ∧ ∀ z : K, ‖φ z‖ = 1 := by rfl

/-- Every restricted torus character in `kroneckerCharSet α` is a continuous unit-circle
character. -/
theorem isKroneckerCharacter_of_mem_kroneckerCharSet {α : Γ →+ CountableTorus}
    {χ : C(AbelianKroneckerGroup α, ℂ)} (hχ : χ ∈ kroneckerCharSet α) :
    IsKroneckerCharacter χ := by
  rcases hχ with ⟨n, rfl⟩
  exact ⟨torusChar_zero_arg n, fun z w ↦ torusChar_add n z.1 w.1, fun z ↦ norm_torusChar n z.1⟩

/-- The constant map `1` is a continuous character. -/
theorem isKroneckerCharacter_one {K : Type*} [AddCommGroup K] [TopologicalSpace K] :
    IsKroneckerCharacter (1 : C(K, ℂ)) :=
  ⟨rfl, fun _ _ ↦ (one_mul 1).symm, fun _ ↦ norm_one⟩

lemma kroneckerCharSet_map_add {α : Γ →+ CountableTorus} {χ : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) (z w : AbelianKroneckerGroup α) : χ (z + w) = χ z * χ w :=
  (isKroneckerCharacter_of_mem_kroneckerCharSet hχ).2.1 z w

lemma kroneckerCharSet_map_zero {α : Γ →+ CountableTorus} {χ : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) : χ 0 = 1 :=
  (isKroneckerCharacter_of_mem_kroneckerCharSet hχ).1

lemma kroneckerCharSet_norm_eq {α : Γ →+ CountableTorus} {χ : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) (z : AbelianKroneckerGroup α) : ‖χ z‖ = 1 :=
  (isKroneckerCharacter_of_mem_kroneckerCharSet hχ).2.2 z

lemma kroneckerCharSet_mul_mem {α : Γ →+ CountableTorus} {χ χ' : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) (hχ' : χ' ∈ kroneckerCharSet α) :
    χ * χ' ∈ kroneckerCharSet α := by
  rcases hχ with ⟨n, rfl⟩
  rcases hχ' with ⟨n', rfl⟩
  exact ⟨n + n', by ext z; simp [torusChar_add_index]⟩

lemma kroneckerCharSet_star_mem {α : Γ →+ CountableTorus} {χ : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) : star χ ∈ kroneckerCharSet α := by
  rcases hχ with ⟨n, rfl⟩
  exact ⟨-n, by ext z; simp [torusChar_neg_index]⟩

lemma kroneckerCharSet_one_mem {α : Γ →+ CountableTorus} :
    (1 : C(AbelianKroneckerGroup α, ℂ)) ∈ kroneckerCharSet α :=
  ⟨0, by ext z; simp [torusChar_zero_index]⟩

lemma kroneckerCharSet_mul_conj_self {α : Γ →+ CountableTorus}
    {χ : C(AbelianKroneckerGroup α, ℂ)} (hχ : χ ∈ kroneckerCharSet α)
    (z : AbelianKroneckerGroup α) : χ z * conj (χ z) = 1 := by
  rw [Complex.mul_conj', kroneckerCharSet_norm_eq hχ z]; simp

lemma kroneckerCharSet_conj_eq_neg {α : Γ →+ CountableTorus}
    {χ : C(AbelianKroneckerGroup α, ℂ)} (hχ : χ ∈ kroneckerCharSet α)
    (z : AbelianKroneckerGroup α) : conj (χ z) = χ (-z) := by
  have h1 := kroneckerCharSet_map_add hχ z (-z)
  rw [add_neg_cancel, kroneckerCharSet_map_zero hχ] at h1
  have h2 := kroneckerCharSet_mul_conj_self hχ z
  have hz : χ z ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h1; exact h1)
  exact mul_left_cancel₀ hz (h2.trans h1)

private noncomputable def trigStarSubalgebra (α : Γ →+ CountableTorus) :
    StarSubalgebra ℂ C(AbelianKroneckerGroup α, ℂ) where
  carrier := Submodule.span ℂ (kroneckerCharSet α)
  mul_mem' {a b} ha hb := by
    have hmul : a * b ∈
        Submodule.span ℂ (kroneckerCharSet α) * Submodule.span ℂ (kroneckerCharSet α) :=
      Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_mono ?_ hmul
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact kroneckerCharSet_mul_mem hx hy
  one_mem' := Submodule.subset_span kroneckerCharSet_one_mem
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span kroneckerCharSet_one_mem)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (kroneckerCharSet_star_mem hx)
    | zero => simp
    | add _ _ _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

private lemma trigStarSubalgebra_separatesPoints (α : Γ →+ CountableTorus) :
    (trigStarSubalgebra α).SeparatesPoints := by
  intro z w hzw
  have hne : (z : CountableTorus) ≠ w := fun h ↦ hzw (Subtype.ext h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine ⟨_, ⟨kroneckerChar α (Finsupp.single j 1), Submodule.subset_span ⟨_, rfl⟩, rfl⟩, ?_⟩
  simp only [kroneckerChar_apply, torusChar_single]
  intro heq
  exact hj (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))

/-- A trigonometric polynomial on `AbelianKroneckerGroup α`: a finite `ℂ`-linear combination of
characters from `kroneckerCharSet α`. -/
def IsTrigPoly (α : Γ →+ CountableTorus) (P : AbelianKroneckerGroup α → ℂ) : Prop :=
  ∃ (t : Finset C(AbelianKroneckerGroup α, ℂ)) (c : C(AbelianKroneckerGroup α, ℂ) → ℂ),
    (↑t ⊆ kroneckerCharSet α) ∧ P = fun z ↦ ∑ χ ∈ t, c χ * χ z

lemma isTrigPoly_def (α : Γ →+ CountableTorus) (P : AbelianKroneckerGroup α → ℂ) :
    IsTrigPoly α P =
      ∃ (t : Finset C(AbelianKroneckerGroup α, ℂ)) (c : C(AbelianKroneckerGroup α, ℂ) → ℂ),
        (↑t ⊆ kroneckerCharSet α) ∧ P = fun z ↦ ∑ χ ∈ t, c χ * χ z := by rfl

@[simp, grind =]
lemma isTrigPoly_iff {α : Γ →+ CountableTorus} {P : AbelianKroneckerGroup α → ℂ} :
    IsTrigPoly α P ↔
      ∃ (t : Finset C(AbelianKroneckerGroup α, ℂ)) (c : C(AbelianKroneckerGroup α, ℂ) → ℂ),
        (↑t ⊆ kroneckerCharSet α) ∧ P = fun z ↦ ∑ χ ∈ t, c χ * χ z := by rfl

/-- Uniform Stone–Weierstrass density of trigonometric polynomials in
`C(AbelianKroneckerGroup α, ℂ)`. -/
theorem exists_isTrigPoly_uniform_approx (α : Γ →+ CountableTorus)
    (f : C(AbelianKroneckerGroup α, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsTrigPoly α P ∧ ∀ z, ‖f z - P z‖ < ε := by
  classical
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (trigStarSubalgebra α) (trigStarSubalgebra_separatesPoints α)
  have hf : f ∈ (trigStarSubalgebra α).topologicalClosure := by rw [hdense]; trivial
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨c, t, ht, -, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hP
  refine ⟨fun z ↦ ∑ χ ∈ t, c χ * χ z, ⟨t, c, ht, rfl⟩, fun z ↦ ?_⟩
  have hlt := (ContinuousMap.dist_apply_le_dist (f := f) (g := ∑ a ∈ t, c a • a) z).trans_lt hdist
  rw [dist_eq_norm] at hlt
  simpa [ContinuousMap.coe_sum, Finset.sum_apply] using hlt

/-- Continuity of any trigonometric polynomial on `AbelianKroneckerGroup α`. -/
theorem IsTrigPoly.continuous {α : Γ →+ CountableTorus} {P : AbelianKroneckerGroup α → ℂ}
    (hP : IsTrigPoly α P) : Continuous P := by
  rcases hP with ⟨t, c, -, rfl⟩
  exact continuous_finsetSum _ fun χ _ ↦ continuous_const.mul χ.continuous

/-- Every trigonometric polynomial on `AbelianKroneckerGroup α` is bounded measurable. -/
theorem IsTrigPoly.isBoundedMeasurable {α : Γ →+ CountableTorus} {P : AbelianKroneckerGroup α → ℂ}
    (hP : IsTrigPoly α P) : IsBoundedMeasurable P :=
  IsBoundedMeasurable.of_continuous ⟨P, hP.continuous⟩

end TorusAndKroneckerChars

/-! ### 2. Orthogonality, Parseval, $L^2$ density, and $L^1$/$L^2$ translation continuity -/

section HaarAnalysis

variable {Γ : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}

/-- Integral of a character in `kroneckerCharSet α` against normalized Haar measure. -/
theorem kroneckerCharSet_integral_eq {χ : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) [Decidable (χ = 1)] :
    ∫ z, χ z ∂abelianKroneckerHaar α = if χ = 1 then 1 else 0 := by
  split_ifs with h1
  · subst h1; simp
  · obtain ⟨k, hk⟩ : ∃ k, χ k ≠ 1 := by
      by_contra hc; push Not at hc; exact h1 (ContinuousMap.ext hc)
    have hinv := integral_add_right_abelianKroneckerHaar α (fun z ↦ χ z) k
    simp only [kroneckerCharSet_map_add hχ] at hinv
    rw [integral_mul_const] at hinv
    have hmul : (∫ z, χ z ∂abelianKroneckerHaar α) * (χ k - 1) = 0 := by
      rw [mul_sub, mul_one, hinv, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hk)

/-- Orthonormality of distinct characters in `Lp ℂ 2 (abelianKroneckerHaar α)`. -/
theorem kroneckerCharSet_integral_mul_conj {χ χ' : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) (hχ' : χ' ∈ kroneckerCharSet α) [Decidable (χ = χ')] :
    ∫ z, χ z * conj (χ' z) ∂abelianKroneckerHaar α = if χ = χ' then 1 else 0 := by
  classical
  have h := kroneckerCharSet_integral_eq
    (kroneckerCharSet_mul_mem hχ (kroneckerCharSet_star_mem hχ'))
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def] at h
  rw [h]
  congr 1
  apply propext
  constructor
  · intro heq
    ext z
    have hz := congrArg (fun f : C(AbelianKroneckerGroup α, ℂ) ↦ f z * χ' z) heq
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def,
      ContinuousMap.one_apply, one_mul, mul_assoc] at hz
    rwa [mul_comm (conj _), kroneckerCharSet_mul_conj_self hχ', mul_one] at hz
  · rintro rfl
    ext z
    simp [kroneckerCharSet_mul_conj_self hχ]

/-- Parseval identity for finite linear combinations of characters in `kroneckerCharSet α`. -/
theorem integral_norm_sum_kroneckerCharSet_sq {t : Finset C(AbelianKroneckerGroup α, ℂ)}
    (ht : ↑t ⊆ kroneckerCharSet α) (c : C(AbelianKroneckerGroup α, ℂ) → ℂ) :
    ∫ z, ‖∑ χ ∈ t, c χ * χ z‖ ^ 2 ∂abelianKroneckerHaar α = ∑ χ ∈ t, ‖c χ‖ ^ 2 := by
  classical
  have hb : ∀ χ ∈ t, IsBoundedMeasurable fun z : AbelianKroneckerGroup α ↦ χ z := fun χ _ ↦
    IsBoundedMeasurable.of_continuous χ
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hexp : (fun z ↦ ((‖∑ χ ∈ t, c χ * χ z‖ ^ 2 : ℝ) : ℂ)) =
      fun z ↦ ∑ χ ∈ t, ∑ χ' ∈ t, c χ * conj (c χ') * (χ z * conj (χ' z)) := by
    funext z
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring
  rw [hexp, integral_finsetSum _ fun χ hχ ↦ integrable_finsetSum _ fun χ' hχ' ↦
    (((hb χ hχ).mul (hb χ' hχ').conj).integrable).const_mul _]
  push_cast
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  rw [integral_finsetSum _ fun χ' hχ' ↦ (((hb χ hχ).mul (hb χ' hχ').conj).integrable).const_mul _]
  have hterm : ∀ χ' ∈ t, ∫ z, c χ * conj (c χ') * (χ z * conj (χ' z)) ∂abelianKroneckerHaar α =
      if χ = χ' then c χ * conj (c χ) else 0 := fun χ' hχ' ↦ by
    rw [integral_const_mul, kroneckerCharSet_integral_mul_conj (ht hχ) (ht hχ')]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq t χ]
  simp [hχ, Complex.mul_conj']

private lemma tendsto_zero_of_forall_eventually_le {a : ℕ → ℝ} (h0 : ∀ N, 0 ≤ a N)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, a N ≤ ε) : Tendsto a atTop (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ hb ↦ Eventually.of_forall fun N ↦ hb.trans_le (h0 N),
    fun b hb ↦ (h (b / 2) (half_pos hb)).mono fun _ hN ↦ hN.trans_lt (half_lt_self hb)⟩

/-- A continuous map on `AbelianKroneckerGroup α` trivial on the dense subgroup
`abelianKroneckerHom α` is identically `1`. -/
theorem eq_one_of_forall_abelianKroneckerHom {χ : C(AbelianKroneckerGroup α, ℂ)}
    (h : ∀ γ : Γ, χ (abelianKroneckerHom α γ) = 1) : χ = 1 := by
  have heq : (χ : AbelianKroneckerGroup α → ℂ) = fun _ ↦ 1 :=
    (denseRange_abelianKroneckerHom α).equalizer χ.continuous continuous_const (funext h)
  ext z; simpa using congrFun heq z

/-- Følner averages of `γ ↦ χ (abelianKroneckerHom α γ)` converge to `1` if `χ = 1` and `0`
otherwise. -/
theorem kroneckerCharSet_tendsto_folnerSumAvg {χ : C(AbelianKroneckerGroup α, ℂ)}
    (hχ : χ ∈ kroneckerCharSet α) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    [Decidable (χ = 1)] :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) fun γ ↦ χ (abelianKroneckerHom α γ))
      atTop (𝓝 (if χ = 1 then 1 else 0)) := by
  split_ifs with h1
  · subst h1
    simp only [ContinuousMap.one_apply]
    exact tendsto_const_nhds.congr fun N ↦ (folnerSumAvg_const (hΦ.nonempty N) _).symm
  · obtain ⟨γ, hγ⟩ : ∃ γ, χ (abelianKroneckerHom α γ) ≠ 1 := by
      by_contra hc; push Not at hc; exact h1 (eq_one_of_forall_abelianKroneckerHom hc)
    exact tendsto_folnerSumAvg_character hΦ (fun γ ↦ χ (abelianKroneckerHom α γ))
      (fun a b ↦ by rw [(abelianKroneckerHom α).map_add, kroneckerCharSet_map_add hχ])
      (fun _ ↦ kroneckerCharSet_norm_eq hχ _) hγ

/-- Density of trigonometric polynomials in `L²(abelianKroneckerHaar α)` for arbitrary `MemLp`
functions. -/
theorem exists_isTrigPoly_memLp_approx {G : AbelianKroneckerGroup α → ℂ}
    (hG : MemLp G 2 (abelianKroneckerHaar α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsTrigPoly α P ∧ ∫ z, ‖G z - P z‖ ^ 2 ∂abelianKroneckerHaar α < ε := by
  have hG' : MemLp G (ENNReal.ofReal 2) (abelianKroneckerHaar α) := by simpa using hG
  obtain ⟨g, hg, -⟩ :=
    hG'.exists_boundedContinuous_integral_rpow_sub_le two_pos (ε := ε / 8) (by positivity)
  simp only [Real.rpow_two] at hg
  have hδ : 0 < Real.sqrt (ε / 8) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨P, hP, hgP⟩ := exists_isTrigPoly_uniform_approx α g.toContinuousMap hδ
  refine ⟨P, hP, ?_⟩
  have hgb : IsBoundedMeasurable fun z ↦ g z :=
    ⟨g.continuous.measurable, ‖g‖, fun z ↦ g.norm_coe_le_norm z⟩
  have h1 : ∫ z, ‖g z - P z‖ ^ 2 ∂abelianKroneckerHaar α ≤ ε / 8 := by
    calc ∫ z, ‖g z - P z‖ ^ 2 ∂abelianKroneckerHaar α
        ≤ ∫ _, Real.sqrt (ε / 8) ^ 2 ∂abelianKroneckerHaar α :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hgP z).le 2)
      _ = ε / 8 := by rw [Real.sq_sqrt (by positivity)]; simp
  have h2 := integral_norm_add_sq_le (μ := abelianKroneckerHaar α)
    (hG.sub (hgb.memLp 2)) ((hgb.sub hP.isBoundedMeasurable).memLp 2)
  simp only [Pi.sub_apply, sub_add_sub_cancel] at h2
  linarith

/-- Density of trigonometric polynomials in `L²(abelianKroneckerHaar α)` for bounded measurable
functions. -/
theorem exists_isTrigPoly_l2_approx {G : AbelianKroneckerGroup α → ℂ} (hG : IsBoundedMeasurable G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsTrigPoly α P ∧ ∫ z, ‖G z - P z‖ ^ 2 ∂abelianKroneckerHaar α < ε :=
  exists_isTrigPoly_memLp_approx (hG.memLp 2) hε

/-- Continuity of translation in `L¹(abelianKroneckerHaar α)`. -/
theorem eventually_integral_norm_translate_sub_lt {G : AbelianKroneckerGroup α → ℂ}
    (hG : IsBoundedMeasurable G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 (0 : AbelianKroneckerGroup α),
      ∫ z, ‖G (z + k) - G z‖ ∂abelianKroneckerHaar α < ε := by
  have hG_int : Integrable G (abelianKroneckerHaar α) := hG.integrable
  obtain ⟨g, hg, -⟩ :=
    hG_int.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  have hgb : IsBoundedMeasurable fun z ↦ g z :=
    ⟨g.continuous.measurable, ‖g‖, fun z ↦ g.norm_coe_le_norm z⟩
  have htube : ∀ᶠ k in 𝓝 (0 : AbelianKroneckerGroup α),
      ∀ z ∈ (Set.univ : Set (AbelianKroneckerGroup α)), ‖g (z + k) - g z‖ < ε / 4 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ ↦ ?_
    have hc : Continuous fun p : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        ‖g (p.2 + p.1) - g p.2‖ :=
      ((g.continuous.comp (continuous_snd.add continuous_fst)).sub
        (g.continuous.comp continuous_snd)).norm
    have hca := hc.continuousAt (x := ((0 : AbelianKroneckerGroup α), z))
    have h0 : ‖g (z + 0) - g z‖ = 0 := by simp
    rw [ContinuousAt, h0] at hca
    exact hca.eventually (gt_mem_nhds (by positivity))
  filter_upwards [htube] with k hk
  have hGk : IsBoundedMeasurable fun z ↦ G (z + k) := hG.comp (measurable_add_const k)
  have hgk : IsBoundedMeasurable fun z ↦ g (z + k) := hgb.comp (measurable_add_const k)
  have e1 : ∫ z, ‖G (z + k) - g (z + k)‖ ∂abelianKroneckerHaar α =
      ∫ z, ‖G z - g z‖ ∂abelianKroneckerHaar α :=
    integral_add_right_abelianKroneckerHaar α (fun z ↦ ‖G z - g z‖) k
  have e2 : ∫ z, ‖g (z + k) - g z‖ ∂abelianKroneckerHaar α ≤ ε / 4 := by
    calc ∫ z, ‖g (z + k) - g z‖ ∂abelianKroneckerHaar α
        ≤ ∫ _, ε / 4 ∂abelianKroneckerHaar α :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun z ↦ (hk z trivial).le)
      _ = ε / 4 := by simp
  have e3 : ∫ z, ‖g z - G z‖ ∂abelianKroneckerHaar α =
      ∫ z, ‖G z - g z‖ ∂abelianKroneckerHaar α := by
    congr 1; funext z; rw [norm_sub_rev]
  have i1 : Integrable (fun z ↦ ‖G (z + k) - g (z + k)‖) (abelianKroneckerHaar α) :=
    (hGk.sub hgk).integrable.norm
  have i2 : Integrable (fun z ↦ ‖g (z + k) - g z‖) (abelianKroneckerHaar α) :=
    (hgk.sub hgb).integrable.norm
  have i3 : Integrable (fun z ↦ ‖g z - G z‖) (abelianKroneckerHaar α) :=
    (hgb.sub hG).integrable.norm
  have i12 : Integrable (fun z ↦ ‖G (z + k) - g (z + k)‖ + ‖g (z + k) - g z‖)
      (abelianKroneckerHaar α) := i1.add i2
  have hle : ∫ z, ‖G (z + k) - G z‖ ∂abelianKroneckerHaar α ≤
      ∫ z, (‖G (z + k) - g (z + k)‖ + ‖g (z + k) - g z‖ + ‖g z - G z‖)
        ∂abelianKroneckerHaar α := by
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (i12.add i3)
      (.of_forall fun z ↦ ?_)
    calc ‖G (z + k) - G z‖ = ‖(G (z + k) - g (z + k)) + (g (z + k) - g z) + (g z - G z)‖ := by
          congr 1; ring
      _ ≤ _ := norm_add₃_le
  rw [integral_add i12 i3, integral_add i1 i2, e1, e3] at hle
  linarith

/-- Continuity of translation in `L²(abelianKroneckerHaar α)` for bounded measurable observables. -/
theorem eventually_integral_norm_translate_sub_sq_lt {G : AbelianKroneckerGroup α → ℂ}
    (hG : IsBoundedMeasurable G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 (0 : AbelianKroneckerGroup α),
      ∫ z, ‖G (z + k) - G z‖ ^ 2 ∂abelianKroneckerHaar α < ε := by
  obtain ⟨C, _, hC⟩ := hG.exists_bound_nonneg
  have hδ : 0 < ε / (2 * C + 1) := by positivity
  filter_upwards [eventually_integral_norm_translate_sub_lt hG hδ] with k hk
  have hdiff : IsBoundedMeasurable fun z ↦ G (z + k) - G z :=
    (hG.comp (measurable_add_const k)).sub hG
  have hle : ∫ z, ‖G (z + k) - G z‖ ^ 2 ∂abelianKroneckerHaar α ≤
      (2 * C + 1) * ∫ z, ‖G (z + k) - G z‖ ∂abelianKroneckerHaar α := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (hdiff.integrable.norm.const_mul _) (.of_forall fun z ↦ ?_)
    have hnorm : ‖G (z + k) - G z‖ ≤ 2 * C + 1 := by
      have hsub := norm_sub_le (G (z + k)) (G z)
      linarith [hC (z + k), hC z]
    dsimp only
    rw [sq, mul_comm (2 * C + 1)]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  have hlt : (2 * C + 1) * ∫ z, ‖G (z + k) - G z‖ ∂abelianKroneckerHaar α < ε := by
    calc (2 * C + 1) * ∫ z, ‖G (z + k) - G z‖ ∂abelianKroneckerHaar α
        < (2 * C + 1) * (ε / (2 * C + 1)) := mul_lt_mul_of_pos_left hk (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hle.trans_lt hlt

/-- $L^2$ mean ergodic theorem for the dense rotation `z ↦ z + abelianKroneckerHom α γ` on
`AbelianKroneckerGroup α`. -/
theorem tendsto_rotation_folnerSumAvg_l2 {G : AbelianKroneckerGroup α → ℂ}
    (hG : IsBoundedMeasurable G) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ G (z + abelianKroneckerHom α γ)) -
      ∫ u, G u ∂abelianKroneckerHaar α‖ ^ 2 ∂abelianKroneckerHaar α) atTop (𝓝 0) := by
  classical
  refine tendsto_zero_of_forall_eventually_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    fun ε hε ↦ ?_
  obtain ⟨P, hP, hGP⟩ := exists_isTrigPoly_l2_approx hG (ε := ε / 16) (by positivity)
  rcases hP with ⟨t, c, ht, rfl⟩
  set P : AbelianKroneckerGroup α → ℂ := fun z ↦ ∑ χ ∈ t, c χ * χ z with hPdef
  have hPb : IsBoundedMeasurable P := IsTrigPoly.isBoundedMeasurable ⟨t, c, ht, rfl⟩
  set H : AbelianKroneckerGroup α → ℂ := fun z ↦ G z - P z with hHdef
  have hHb : IsBoundedMeasurable H := hG.sub hPb
  set e : ℕ → ℝ := fun N ↦ ∑ χ ∈ t, ‖c χ‖ *
    ‖(folnerSumAvg (Φ N) fun γ ↦ χ (abelianKroneckerHom α γ)) - if χ = 1 then 1 else 0‖
  have he : Tendsto e atTop (𝓝 0) := by
    have hsum : Tendsto e atTop (𝓝 (∑ χ ∈ t, ‖c χ‖ *
        ‖(if χ = 1 then (1 : ℂ) else 0) - if χ = 1 then 1 else 0‖)) :=
      tendsto_finsetSum _ fun χ hχ ↦ tendsto_const_nhds.mul
        ((kroneckerCharSet_tendsto_folnerSumAvg (ht hχ) hΦ).sub tendsto_const_nhds).norm
    simpa using hsum
  have hPint : ∫ u, P u ∂abelianKroneckerHaar α = ∑ χ ∈ t, c χ * if χ = 1 then 1 else 0 := by
    rw [hPdef, integral_finsetSum _ fun χ _ ↦
      ((IsBoundedMeasurable.of_continuous χ).const_mul (c χ)).integrable]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    rw [integral_const_mul, kroneckerCharSet_integral_eq (ht hχ)]
  have hbN : ∀ N z, ‖folnerSumAvg (Φ N) (fun γ ↦ P (z + abelianKroneckerHom α γ)) -
      ∫ u, P u ∂abelianKroneckerHaar α‖ ≤ e N := fun N z ↦ by
    have hrew : folnerSumAvg (Φ N) (fun γ ↦ P (z + abelianKroneckerHom α γ)) -
        ∫ u, P u ∂abelianKroneckerHaar α =
        ∑ χ ∈ t, c χ * χ z *
          ((folnerSumAvg (Φ N) fun γ ↦ χ (abelianKroneckerHom α γ)) - if χ = 1 then 1 else 0) := by
      rw [hPint]
      simp only [hPdef, folnerSumAvg_def, Finset.smul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ hχ ↦ ?_
        simp only [kroneckerCharSet_map_add (ht hχ), Finset.mul_sum, Complex.real_smul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun χ _ ↦ ?_
        split_ifs with h1 <;> simp [h1]
    rw [hrew]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ ↦ ?_)
    rw [norm_mul, norm_mul, kroneckerCharSet_norm_eq (ht hχ), mul_one]
  have hHN : ∀ N, ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ H (z + abelianKroneckerHom α γ)) -
      ∫ u, H u ∂abelianKroneckerHaar α‖ ^ 2 ∂abelianKroneckerHaar α ≤
      4 * ∫ u, ‖H u‖ ^ 2 ∂abelianKroneckerHaar α := fun N ↦ by
    have hHk : ∀ γ, IsBoundedMeasurable fun z ↦ H (z + abelianKroneckerHom α γ) :=
      fun γ ↦ hHb.comp (measurable_add_const _)
    have hint1 : ‖∫ u, H u ∂abelianKroneckerHaar α‖ ^ 2 ≤
        ∫ u, ‖H u‖ ^ 2 ∂abelianKroneckerHaar α := by
      simpa using norm_integral_mul_conj_sq_le (μ := abelianKroneckerHaar α) (hHb.memLp 2)
        ((IsBoundedMeasurable.const 1).memLp 2)
    have hpt : ∀ z, ‖folnerSumAvg (Φ N) (fun γ ↦ H (z + abelianKroneckerHom α γ)) -
        ∫ u, H u ∂abelianKroneckerHaar α‖ ^ 2 ≤
        2 * (folnerSumAvg (Φ N) fun γ ↦ ‖H (z + abelianKroneckerHom α γ)‖ ^ 2) +
          2 * ∫ u, ‖H u‖ ^ 2 ∂abelianKroneckerHaar α := fun z ↦ by
      have h1 := norm_folnerSumAvg_sq_le (Φ N) fun γ ↦ H (z + abelianKroneckerHom α γ)
      have h2 := norm_sub_le (folnerSumAvg (Φ N) fun γ ↦ H (z + abelianKroneckerHom α γ))
        (∫ u, H u ∂abelianKroneckerHaar α)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖folnerSumAvg (Φ N) fun γ ↦ H (z + abelianKroneckerHom α γ)‖ -
        ‖∫ u, H u ∂abelianKroneckerHaar α‖)]
    have hb1 : IsBoundedMeasurable fun z ↦ folnerSumAvg (Φ N)
        fun γ ↦ ((‖H (z + abelianKroneckerHom α γ)‖ ^ 2 : ℝ) : ℂ) :=
      IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
        ⟨Complex.continuous_ofReal.measurable.comp ((hHk γ).meas.norm.pow_const 2), by
          obtain ⟨C, _, hC⟩ := hHb.exists_bound_nonneg
          exact ⟨C ^ 2, fun z ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2⟩⟩
    have hint2 : ∫ z, (folnerSumAvg (Φ N) fun γ ↦ ‖H (z + abelianKroneckerHom α γ)‖ ^ 2)
        ∂abelianKroneckerHaar α = ∫ u, ‖H u‖ ^ 2 ∂abelianKroneckerHaar α := by
      simp only [folnerSumAvg_def, smul_eq_mul]
      rw [integral_const_mul, integral_finsetSum _ fun γ _ ↦
        (memLp_two_iff_integrable_sq_norm (hHk γ).meas.aestronglyMeasurable).mp ((hHk γ).memLp 2)]
      simp only [integral_add_right_abelianKroneckerHaar α (fun z ↦ ‖H z‖ ^ 2)]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr (hΦ.nonempty N).card_pos).ne', one_mul]
    have hint3 : Integrable (fun z ↦ folnerSumAvg (Φ N)
        fun γ ↦ ‖H (z + abelianKroneckerHom α γ)‖ ^ 2) (abelianKroneckerHaar α) := by
      refine (hb1.integrable (μ := abelianKroneckerHaar α)).re.congr (.of_forall fun z ↦ ?_)
      simp only [folnerSumAvg_def, Complex.real_smul, RCLike.re_to_complex, ← Complex.ofReal_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul]
    calc _ ≤ ∫ z, (2 * (folnerSumAvg (Φ N) fun γ ↦ ‖H (z + abelianKroneckerHom α γ)‖ ^ 2) +
          2 * ∫ u, ‖H u‖ ^ 2 ∂abelianKroneckerHaar α) ∂abelianKroneckerHaar α :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            ((hint3.const_mul 2).add (integrable_const _)) (.of_forall hpt)
      _ = 4 * ∫ u, ‖H u‖ ^ 2 ∂abelianKroneckerHaar α := by
          rw [integral_add (hint3.const_mul 2) (integrable_const _), integral_const_mul, hint2]
          simp; ring
  have hevent : ∀ᶠ N in atTop, 2 * e N ^ 2 ≤ ε / 2 := by
    have h2 : Tendsto (fun N ↦ 2 * e N ^ 2) atTop (𝓝 0) := by simpa using (he.pow 2).const_mul 2
    exact h2.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hevent] with N hN
  have hsplit : ∀ z, folnerSumAvg (Φ N) (fun γ ↦ G (z + abelianKroneckerHom α γ)) -
      ∫ u, G u ∂abelianKroneckerHaar α =
      (folnerSumAvg (Φ N) (fun γ ↦ H (z + abelianKroneckerHom α γ)) -
        ∫ u, H u ∂abelianKroneckerHaar α) +
        (folnerSumAvg (Φ N) (fun γ ↦ P (z + abelianKroneckerHom α γ)) -
          ∫ u, P u ∂abelianKroneckerHaar α) := fun z ↦ by
    have hGint : ∫ u, G u ∂abelianKroneckerHaar α =
        ∫ u, H u ∂abelianKroneckerHaar α + ∫ u, P u ∂abelianKroneckerHaar α := by
      rw [← integral_add hHb.integrable hPb.integrable]; congr 1; funext u; simp [hHdef]
    rw [hGint]
    have hsum : (fun γ ↦ G (z + abelianKroneckerHom α γ)) =
        fun γ ↦ H (z + abelianKroneckerHom α γ) + P (z + abelianKroneckerHom α γ) := by
      funext γ; simp [hHdef]
    rw [hsum, folnerSumAvg_add]; ring
  have hmeasH : IsBoundedMeasurable fun z ↦
      folnerSumAvg (Φ N) (fun γ ↦ H (z + abelianKroneckerHom α γ)) -
        ∫ u, H u ∂abelianKroneckerHaar α :=
    (IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
      hHb.comp (measurable_add_const _)).sub (IsBoundedMeasurable.const _)
  have hmeasP : IsBoundedMeasurable fun z ↦
      folnerSumAvg (Φ N) (fun γ ↦ P (z + abelianKroneckerHom α γ)) -
        ∫ u, P u ∂abelianKroneckerHaar α :=
    (IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
      hPb.comp (measurable_add_const _)).sub (IsBoundedMeasurable.const _)
  have hadd := integral_norm_add_sq_le (μ := abelianKroneckerHaar α)
    (hmeasH.memLp 2) (hmeasP.memLp 2)
  simp only [← hsplit] at hadd
  have hP2 : ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ P (z + abelianKroneckerHom α γ)) -
      ∫ u, P u ∂abelianKroneckerHaar α‖ ^ 2 ∂abelianKroneckerHaar α ≤ e N ^ 2 := by
    calc _ ≤ ∫ _, e N ^ 2 ∂abelianKroneckerHaar α :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hbN N z) 2)
      _ = e N ^ 2 := by simp
  linarith [hHN N, hGP]

end HaarAnalysis

/-! ### 3. Existence and eigenfunction factorization of Kronecker maps -/

section KroneckerMaps

variable {Γ Y : Type*} [AddCommGroup Γ]

/-- Existence of a Kronecker map (`lem_kron_a`) for any continuous ergodic Borel probability
`Γ`-system on a compact metrizable space, proved unconditionally via the Halmos–von Neumann
theorem. -/
theorem lem_kron_a [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] [ErgodicVAdd Γ Y μ] :
    ∃ (α : Γ →+ CountableTorus) (κ : Y → AbelianKroneckerGroup α),
      IsAbelianKroneckerMap μ α κ :=
  MeasureTheory.exists_isAbelianKroneckerMap μ

private lemma memLp_ae_zero_of_ortho_kroneckerCharSet {α : Γ →+ CountableTorus}
    {g : AbelianKroneckerGroup α → ℂ} (hg : MemLp g 2 (abelianKroneckerHaar α))
    (horth : ∀ χ ∈ kroneckerCharSet α,
      ∫ z, g z * conj (χ z) ∂abelianKroneckerHaar α = 0) :
    g =ᵐ[abelianKroneckerHaar α] 0 := by
  have horthP : ∀ P, IsTrigPoly α P →
      ∫ z, g z * conj (P z) ∂abelianKroneckerHaar α = 0 := by
    rintro _ ⟨t, c, ht, rfl⟩
    simp only [map_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun χ _ ↦ by
      have hχ2 : MemLp (fun z ↦ c χ * χ z) 2 (abelianKroneckerHaar α) :=
        ((IsBoundedMeasurable.of_continuous χ).const_mul (c χ)).memLp 2
      exact integrable_mul_conj hg hχ2]
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    simp only [map_mul]
    have heq : (fun z ↦ g z * (conj (c χ) * conj (χ z))) =
        fun z ↦ conj (c χ) * (g z * conj (χ z)) := funext fun _ ↦ by ring
    rw [heq, integral_const_mul, horth χ (ht hχ), mul_zero]
  set A := ∫ z, ‖g z‖ ^ 2 ∂abelianKroneckerHaar α
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_eq : A = 0 := by
    by_contra hne
    have hpos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
    obtain ⟨P, hP, hgP⟩ := exists_isTrigPoly_memLp_approx hg (half_pos hpos)
    have hP2 : MemLp P 2 (abelianKroneckerHaar α) := hP.isBoundedMeasurable.memLp 2
    have hgP2 : MemLp (fun z ↦ g z - P z) 2 (abelianKroneckerHaar α) := hg.sub hP2
    have e1 : ((A : ℝ) : ℂ) = ∫ z, g z * conj (g z - P z) ∂abelianKroneckerHaar α := by
      rw [← integral_complex_ofReal]
      have hsub : (fun z ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ)) =
          fun z ↦ g z * conj (g z - P z) + g z * conj (P z) := by
        funext z; rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]; ring
      rw [hsub, integral_add (integrable_mul_conj hg hgP2) (integrable_mul_conj hg hP2),
        horthP P hP, add_zero]
    have hcs := norm_integral_mul_conj_sq_le hg hgP2
    rw [← e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcs
    nlinarith
  have hint2 : Integrable (fun z ↦ ‖g z‖ ^ 2) (abelianKroneckerHaar α) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2).mp hA_eq] with z hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Every non-zero `L²(μ)` eigenfunction `h` with eigenvalue `ψ` under an `IsAbelianKroneckerMap`
factors almost everywhere as `c * (φ ∘ κ)` for a continuous character `φ ∈ kroneckerCharSet α`
uniquely determined among all continuous maps `C(AbelianKroneckerGroup α, ℂ)` by
`φ ∘ abelianKroneckerHom α = ψ`. -/
theorem lem_kron_b_unique [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    {μ : Measure Y} [VAddInvariantMeasure Γ Y μ]
    {α : Γ →+ CountableTorus} {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) {h : Y → ℂ} (hh : MemLp h 2 μ) (hne : ¬ (h =ᵐ[μ] 0))
    {ψ : Γ → ℂ} (heig : ∀ γ : Γ, (fun y ↦ h (γ +ᵥ y)) =ᵐ[μ] fun y ↦ ψ γ * h y) :
    ∃ (c : ℂ) (φ : C(AbelianKroneckerGroup α, ℂ)),
      φ ∈ kroneckerCharSet α ∧ IsKroneckerCharacter φ ∧
      (∀ γ : Γ, φ (abelianKroneckerHom α γ) = ψ γ) ∧
      (∀ φ' : C(AbelianKroneckerGroup α, ℂ),
        (∀ γ : Γ, φ' (abelianKroneckerHom α γ) = ψ γ) → φ' = φ) ∧
      h =ᵐ[μ] fun y ↦ c * φ (κ y) := by
  obtain ⟨g, hgm, hhg⟩ := hκ.eigen h hh ⟨ψ, heig⟩
  have hg2 : MemLp g 2 (abelianKroneckerHaar α) := by
    rw [← hκ.map_eq]
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable hκ.measurable.aemeasurable).mpr
      (hh.ae_eq hhg)
  have hg_ne : ¬ (g =ᵐ[abelianKroneckerHaar α] 0) := fun hg0 ↦ by
    have hg0' : ∀ᵐ y ∂μ, g (κ y) = 0 := by
      rw [← hκ.map_eq] at hg0
      exact ae_of_ae_map hκ.measurable.aemeasurable hg0
    exact hne (hhg.trans hg0')
  have hg_eig : ∀ γ : Γ, ∀ᵐ z ∂abelianKroneckerHaar α,
      g (z + abelianKroneckerHom α γ) = ψ γ * g z := fun γ ↦ by
    have hS : MeasurableSet {z : AbelianKroneckerGroup α |
        g (z + abelianKroneckerHom α γ) = ψ γ * g z} :=
      measurableSet_eq_fun (hgm.comp (measurable_add_const _)) (hgm.const_mul _)
    rw [← hκ.map_eq, ae_map_iff hκ.measurable.aemeasurable hS]
    have hshift : ∀ᵐ y ∂μ, h (γ +ᵥ y) = g (κ (γ +ᵥ y)) :=
      (measurePreserving_vadd γ μ).quasiMeasurePreserving.ae hhg
    filter_upwards [hshift, hhg, heig γ, hκ.ae_equivariant γ] with y hy1 hy2 hy3 hy4
    dsimp only [Function.comp_apply] at hy2
    rw [← hy4, ← hy1, hy3, hy2]
  have hex_χ : ∃ χ ∈ kroneckerCharSet α,
      ∫ z, g z * conj (χ z) ∂abelianKroneckerHaar α ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg_ne (memLp_ae_zero_of_ortho_kroneckerCharSet hg2 hall)
  obtain ⟨φ, hφ_set, ha_ne⟩ := hex_χ
  have hφ_char : IsKroneckerCharacter φ := isKroneckerCharacter_of_mem_kroneckerCharSet hφ_set
  have hφ_comp : ∀ γ : Γ, φ (abelianKroneckerHom α γ) = ψ γ := fun γ ↦ by
    set I := ∫ z, g z * conj (φ z) ∂abelianKroneckerHaar α
    have hinv := integral_add_right_abelianKroneckerHaar α (fun z ↦ g z * conj (φ z))
      (abelianKroneckerHom α γ)
    have hcongr : ∫ z, g (z + abelianKroneckerHom α γ) *
        conj (φ (z + abelianKroneckerHom α γ)) ∂abelianKroneckerHaar α =
        (ψ γ * conj (φ (abelianKroneckerHom α γ))) * I := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((hg_eig γ).mono fun z hz ↦ ?_)
      dsimp only
      rw [hz, kroneckerCharSet_map_add hφ_set, map_mul]
      ring
    have hmul1 : ψ γ * conj (φ (abelianKroneckerHom α γ)) = 1 :=
      mul_right_cancel₀ ha_ne (hcongr.symm.trans (hinv.trans (one_mul I).symm))
    calc φ (abelianKroneckerHom α γ)
        = (ψ γ * conj (φ (abelianKroneckerHom α γ))) * φ (abelianKroneckerHom α γ) := by
          rw [hmul1, one_mul]
      _ = ψ γ * (φ (abelianKroneckerHom α γ) * conj (φ (abelianKroneckerHom α γ))) := by ring
      _ = ψ γ := by rw [kroneckerCharSet_mul_conj_self hφ_set, mul_one]
  have huniq : ∀ φ' : C(AbelianKroneckerGroup α, ℂ),
      (∀ γ : Γ, φ' (abelianKroneckerHom α γ) = ψ γ) → φ' = φ := fun φ' hφ' ↦ by
    have heq : (φ' : AbelianKroneckerGroup α → ℂ) = φ :=
      (denseRange_abelianKroneckerHom α).equalizer φ'.continuous φ.continuous
        (funext fun γ ↦ (hφ' γ).trans (hφ_comp γ).symm)
    ext z; exact congrFun heq z
  let q : AbelianKroneckerGroup α → ℂ := fun z ↦ g z * conj (φ z)
  have hq_meas : Measurable q :=
    hgm.mul (Complex.continuous_conj.measurable.comp φ.continuous.measurable)
  have hq_inv : ∀ γ : Γ,
      q ∘ (· + abelianKroneckerHom α γ) =ᵐ[abelianKroneckerHaar α] q := fun γ ↦ by
    filter_upwards [hg_eig γ] with z hz
    dsimp only [q, Function.comp_apply]
    rw [hz, ← hφ_comp γ, kroneckerCharSet_map_add hφ_set, map_mul]
    calc φ (abelianKroneckerHom α γ) * g z * (conj (φ z) * conj (φ (abelianKroneckerHom α γ)))
        = (φ (abelianKroneckerHom α γ) * conj (φ (abelianKroneckerHom α γ))) *
            (g z * conj (φ z)) := by ring
      _ = g z * conj (φ z) := by rw [kroneckerCharSet_mul_conj_self hφ_set, one_mul]
  obtain ⟨c, hc⟩ :=
    (isFamilyErgodic_add_abelianKroneckerHom α).ae_const_of_invariant_aestronglyMeasurable
      hq_meas.aestronglyMeasurable hq_inv
  have hg_eq : g =ᵐ[abelianKroneckerHaar α] fun z ↦ c * φ z := by
    filter_upwards [hc] with z hz
    dsimp only [q, Function.const] at hz
    calc g z = g z * (φ z * conj (φ z)) := by rw [kroneckerCharSet_mul_conj_self hφ_set, mul_one]
      _ = (g z * conj (φ z)) * φ z := by ring
      _ = c * φ z := by rw [hz]
  have hmeas_eq : MeasurableSet {z : AbelianKroneckerGroup α | g z = c * φ z} :=
    measurableSet_eq_fun hgm (φ.continuous.measurable.const_mul c)
  have hg_eq' : ∀ᵐ z ∂abelianKroneckerHaar α, g z = c * φ z := hg_eq
  have hgκ : ∀ᵐ y ∂μ, g (κ y) = c * φ (κ y) := by
    rw [← hκ.map_eq, ae_map_iff hκ.measurable.aemeasurable hmeas_eq] at hg_eq'
    exact hg_eq'
  exact ⟨c, φ, hφ_set, hφ_char, hφ_comp, huniq, hhg.trans hgκ⟩

/-- General eigenfunction factorization (`lem_kron_b`, including the zero eigenfunction): every
`L²(μ)` eigenfunction `h` is almost everywhere of the form `c * (φ ∘ κ)` for a constant `c : ℂ`
and a continuous character `φ ∈ kroneckerCharSet α`. -/
theorem lem_kron_b [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    {μ : Measure Y} [VAddInvariantMeasure Γ Y μ]
    {α : Γ →+ CountableTorus} {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) {h : Y → ℂ} (hh : MemLp h 2 μ)
    (heig : IsGroupEigenfunction (Γ := Γ) μ h) :
    ∃ (c : ℂ) (φ : C(AbelianKroneckerGroup α, ℂ)),
      φ ∈ kroneckerCharSet α ∧ IsKroneckerCharacter φ ∧ h =ᵐ[μ] fun y ↦ c * φ (κ y) := by
  by_cases hh0 : h =ᵐ[μ] 0
  · refine ⟨0, 1, kroneckerCharSet_one_mem, isKroneckerCharacter_one, hh0.mono fun y hy ↦ ?_⟩
    simp [hy]
  · rcases heig with ⟨ψ, hψ⟩
    obtain ⟨c, φ, hφ_set, hφ_char, -, -, h_ae⟩ := lem_kron_b_unique hκ hh hh0 hψ
    exact ⟨c, φ, hφ_set, hφ_char, h_ae⟩

end KroneckerMaps

/-! ### 4. Rotation factors and conditional kernel disintegrations -/

section Disintegrations

private lemma ae_eq_of_forall_integral_mul_eq {K : Type*} [MeasurableSpace K] {m : Measure K}
    [IsFiniteMeasure m] {h1 h2 : K → ℂ} (hb1 : IsBoundedMeasurable h1)
    (hb2 : IsBoundedMeasurable h2)
    (h : ∀ G : K → ℂ, IsBoundedMeasurable G → ∫ z, G z * h1 z ∂m = ∫ z, G z * h2 z ∂m) :
    h1 =ᵐ[m] h2 := by
  have hd := hb1.sub hb2
  have h0 := h (fun z ↦ conj (h1 z - h2 z)) hd.conj
  have hint : ∫ z, ((‖h1 z - h2 z‖ ^ 2 : ℝ) : ℂ) ∂m = 0 := by
    have heq : (fun z ↦ ((‖h1 z - h2 z‖ ^ 2 : ℝ) : ℂ)) =
        fun z ↦ conj (h1 z - h2 z) * h1 z - conj (h1 z - h2 z) * h2 z := by
      funext z; rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, mul_sub]
    rw [heq, integral_sub (hd.conj.mul hb1).integrable (hd.conj.mul hb2).integrable, h0, sub_self]
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hint
  have hint2 : Integrable (fun z ↦ ‖h1 z - h2 z‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm hd.meas.aestronglyMeasurable).mp (hd.memLp 2)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint2).mp hint] with z hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra! h
  exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)

section KernelDefs

variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] {α : Γ →+ CountableTorus}

/-- Conditional kernel disintegration `z ↦ μ_z` of a probability measure `μ` on a standard Borel
space `Y` over a map `κ : Y → AbelianKroneckerGroup α`. -/
noncomputable def dis [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) : Kernel (AbelianKroneckerGroup α) Y :=
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  (μ.map fun y ↦ (κ y, y)).condKernel

lemma dis_def [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) :
    dis μ κ =
      @MeasureTheory.Measure.condKernel _ _ _ _ _ (nonempty_of_isProbabilityMeasure μ)
        (μ.map fun y ↦ (κ y, y)) inferInstance := by rfl

/-- The disintegration kernel `dis μ κ` is a Markov kernel (`dis μ κ z` is a probability measure
for every `z : AbelianKroneckerGroup α`). -/
instance instIsMarkovKernelDis [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) : IsMarkovKernel (dis μ κ) := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  rw [dis_def]; infer_instance

/-- Fiberwise expectation `f̃(z) = ∫ y, F y ∂(dis μ κ z)` of `F : Y → ℂ` along `dis μ κ`. -/
noncomputable def tilde [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (F : Y → ℂ) (z : AbelianKroneckerGroup α) : ℂ :=
  ∫ y, F y ∂(dis μ κ z)

lemma tilde_def [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (F : Y → ℂ) (z : AbelianKroneckerGroup α) :
    tilde μ κ F z = ∫ y, F y ∂(dis μ κ z) := by rfl

@[simp, grind =]
lemma tilde_apply [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (F : Y → ℂ) (z : AbelianKroneckerGroup α) :
    tilde μ κ F z = ∫ y, F y ∂(dis μ κ z) := by rfl

/-- If `F : Y → ℂ` is bounded measurable, then `tilde μ κ F` is bounded measurable on
`AbelianKroneckerGroup α`. -/
theorem IsBoundedMeasurable.tilde [StandardBorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {F : Y → ℂ} (hF : IsBoundedMeasurable F) :
    IsBoundedMeasurable (tilde μ κ F) := by
  obtain ⟨C, hC⟩ := hF.bound
  exact ⟨(hF.meas.stronglyMeasurable.integral_kernel (κ := dis μ κ)).measurable, C,
    fun z ↦ IsBoundedMeasurable.norm_integral_le (μ := dis μ κ z) hC⟩

lemma tilde_add [StandardBorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {F G : Y → ℂ} (hF : IsBoundedMeasurable F)
    (hG : IsBoundedMeasurable G) (z : AbelianKroneckerGroup α) :
    tilde μ κ (fun y ↦ F y + G y) z = tilde μ κ F z + tilde μ κ G z :=
  integral_add hF.integrable hG.integrable

lemma tilde_sub [StandardBorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {F G : Y → ℂ} (hF : IsBoundedMeasurable F)
    (hG : IsBoundedMeasurable G) (z : AbelianKroneckerGroup α) :
    tilde μ κ (fun y ↦ F y - G y) z = tilde μ κ F z - tilde μ κ G z :=
  integral_sub hF.integrable hG.integrable

lemma tilde_one [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (z : AbelianKroneckerGroup α) :
    tilde μ κ (fun _ ↦ (1 : ℂ)) z = 1 := by simp

lemma tilde_indicator_univ [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (z : AbelianKroneckerGroup α) :
    tilde μ κ ((Set.univ : Set Y).indicator fun _ ↦ (1 : ℂ)) z = 1 := by simp

end KernelDefs

variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [AddAction Γ Y]
  {α : Γ →+ CountableTorus}

/-- A measurable factor map `κ : Y → AbelianKroneckerGroup α` pushing `μ` forward to normalized
Haar measure `abelianKroneckerHaar α` and intertwining the `Γ`-action almost everywhere with
rotation by `abelianKroneckerHom α`. -/
structure IsRotationFactor (μ : Measure Y) (α : Γ →+ CountableTorus)
    (κ : Y → AbelianKroneckerGroup α) : Prop where
  /-- Measurability of `κ`. -/
  measurable : Measurable κ
  /-- Pushforward of `μ` along `κ` equals `abelianKroneckerHaar α`. -/
  map_eq : μ.map κ = abelianKroneckerHaar α
  /-- Almost-everywhere equivariance under `Γ`. -/
  ae_equivariant : ∀ γ : Γ, ∀ᵐ y ∂μ, κ (γ +ᵥ y) = κ y + abelianKroneckerHom α γ

/-- Every `IsAbelianKroneckerMap` is in particular an `IsRotationFactor`. -/
theorem isRotationFactor_of_isAbelianKroneckerMap {μ : Measure Y}
    {κ : Y → AbelianKroneckerGroup α} (hκ : IsAbelianKroneckerMap μ α κ) :
    IsRotationFactor μ α κ :=
  ⟨hκ.measurable, hκ.map_eq, hκ.ae_equivariant⟩

/-- Every character in `kroneckerCharSet α` pulls back along an `IsRotationFactor` to an
almost-everywhere Koopman eigenfunction. -/
theorem IsRotationFactor.isGroupEigenfunction_kroneckerChar {μ : Measure Y}
    {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {χ : C(AbelianKroneckerGroup α, ℂ)} (hχ : χ ∈ kroneckerCharSet α) :
    IsGroupEigenfunction (Γ := Γ) μ (fun y ↦ χ (κ y)) :=
  ⟨fun γ ↦ χ (abelianKroneckerHom α γ), fun γ ↦ (h.ae_equivariant γ).mono fun _ hy ↦ by
    simp only [hy, kroneckerCharSet_map_add hχ, mul_comm]⟩

/-- Disintegration property (i): the joint law `(κ, id)_* μ` equals
`abelianKroneckerHaar α ⊗ₘ dis μ κ`. -/
theorem IsRotationFactor.map_prodMk_eq_compProd [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) :
    μ.map (fun y ↦ (κ y, y)) = abelianKroneckerHaar α ⊗ₘ dis μ κ := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  have hfst : (μ.map fun y ↦ (κ y, y)).fst = abelianKroneckerHaar α := by
    rw [Measure.fst, Measure.map_map measurable_fst (h.measurable.prodMk measurable_id')]
    exact h.map_eq
  have hd := Measure.disintegrate (μ.map fun y ↦ (κ y, y)) ((μ.map fun y ↦ (κ y, y)).condKernel)
  rw [hfst] at hd
  exact hd.symm

/-- Integrating the disintegration fibers `dis μ κ z` against `abelianKroneckerHaar α` recovers
`μ`. -/
theorem IsRotationFactor.bind_dis [StandardBorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) :
    (abelianKroneckerHaar α).bind (dis μ κ) = μ := by
  have h1 : (μ.map fun y ↦ (κ y, y)).snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd (h.measurable.prodMk measurable_id')]
    exact Measure.map_id
  rwa [h.map_prodMk_eq_compProd, Measure.snd_compProd] at h1

/-- Disintegration property (ii), pointwise a.e. form: for `abelianKroneckerHaar α`-a.e. `z`,
`κ y = z` holds for `dis μ κ z`-a.e. `y`. -/
theorem IsRotationFactor.ae_ae_fiber [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) :
    ∀ᵐ z ∂abelianKroneckerHaar α, ∀ᵐ y ∂(dis μ κ z), κ y = z := by
  have hmeas : MeasurableSet {p : AbelianKroneckerGroup α × Y | κ p.2 = p.1} :=
    (isClosed_diagonal (X := AbelianKroneckerGroup α)).measurableSet.preimage
      ((h.measurable.comp measurable_snd).prodMk measurable_fst)
  have h1 : ∀ᵐ p ∂(μ.map fun y ↦ (κ y, y)), κ p.2 = p.1 := by
    rw [ae_map_iff (h.measurable.prodMk measurable_id').aemeasurable hmeas]
    exact .of_forall fun _ ↦ rfl
  rw [h.map_prodMk_eq_compProd] at h1
  exact Measure.ae_ae_of_ae_compProd h1

/-- Disintegration property (ii), fiber mass form: `(dis μ κ z) (κ ⁻¹' {z}) = 1` for
`abelianKroneckerHaar α`-a.e. `z`. -/
theorem IsRotationFactor.ae_dis_preimage_singleton [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) :
    ∀ᵐ z ∂abelianKroneckerHaar α, dis μ κ z (κ ⁻¹' {z}) = 1 := by
  filter_upwards [h.ae_ae_fiber] with z hz
  have hmeas : MeasurableSet (κ ⁻¹' ({z} : Set (AbelianKroneckerGroup α))) :=
    isClosed_singleton.measurableSet.preimage h.measurable
  have h0 : dis μ κ z (κ ⁻¹' {z})ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hz.mono fun y hy hnot ↦ hnot hy)
  exact prob_compl_eq_zero_iff hmeas |>.mp h0

/-- Disintegration property (iii): `∫ y, G (κ y) * F y ∂μ = ∫ z, G z * tilde μ κ F z ∂m_K`. -/
theorem IsRotationFactor.integral_comp_mul_tilde [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {G : AbelianKroneckerGroup α → ℂ} (hGm : Measurable G)
    (hG : Integrable G (abelianKroneckerHaar α)) {F : Y → ℂ} (hF : IsBoundedMeasurable F) :
    ∫ y, G (κ y) * F y ∂μ = ∫ z, G z * tilde μ κ F z ∂abelianKroneckerHaar α := by
  have hm : Measurable fun p : AbelianKroneckerGroup α × Y ↦ G p.1 * F p.2 :=
    (hGm.comp measurable_fst).mul (hF.meas.comp measurable_snd)
  have e1 : ∫ y, G (κ y) * F y ∂μ = ∫ p, G p.1 * F p.2 ∂(μ.map fun y ↦ (κ y, y)) :=
    (integral_map (h.measurable.prodMk measurable_id').aemeasurable
      hm.aestronglyMeasurable).symm
  obtain ⟨C, _, hC⟩ := hF.exists_bound_nonneg
  have hint : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ G p.1 * F p.2)
      (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
    have h1 : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ G p.1)
        (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
      have hfst : (abelianKroneckerHaar α ⊗ₘ dis μ κ).map Prod.fst = abelianKroneckerHaar α :=
        Measure.fst_compProd _ _
      rw [← hfst] at hG
      exact (integrable_map_measure hGm.aestronglyMeasurable measurable_fst.aemeasurable).mp hG
    refine (h1.norm.const_mul C).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  rw [e1, h.map_prodMk_eq_compProd, Measure.integral_compProd hint]
  simp only [integral_const_mul, tilde_def]

theorem IsRotationFactor.integral_comp {μ : Measure Y} {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) {G : AbelianKroneckerGroup α → ℂ} (hGm : Measurable G) :
    ∫ y, G (κ y) ∂μ = ∫ z, G z ∂abelianKroneckerHaar α := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hGm.aestronglyMeasurable]

theorem IsRotationFactor.integral_tilde [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {F : Y → ℂ} (hF : IsBoundedMeasurable F) :
    ∫ z, tilde μ κ F z ∂abelianKroneckerHaar α = ∫ y, F y ∂μ := by
  simpa using (h.integral_comp_mul_tilde (G := fun _ ↦ 1) measurable_const
    (integrable_const _) hF).symm

/-- Disintegration property (iv): almost-everywhere equivariance
`tilde μ κ (F ∘ T^γ) =ᵐ fun z ↦ tilde μ κ F (z + abelianKroneckerHom α γ)`. -/
theorem IsRotationFactor.ae_tilde_vadd [StandardBorelSpace Y] [MeasurableConstVAdd Γ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) {F : Y → ℂ}
    (hF : IsBoundedMeasurable F) (γ : Γ) :
    tilde μ κ (fun y ↦ F (γ +ᵥ y)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde μ κ F (z + abelianKroneckerHom α γ) := by
  have hFγ : IsBoundedMeasurable fun y ↦ F (γ +ᵥ y) := hF.comp (measurable_const_vadd γ)
  refine ae_eq_of_forall_integral_mul_eq hFγ.tilde (hF.tilde.comp (measurable_add_const _))
    fun G hG ↦ ?_
  rw [← h.integral_comp_mul_tilde hG.meas hG.integrable hFγ]
  have e1 : ∫ z, G z * tilde μ κ F (z + abelianKroneckerHom α γ) ∂abelianKroneckerHaar α =
      ∫ z, G (z - abelianKroneckerHom α γ) * tilde μ κ F z ∂abelianKroneckerHaar α := by
    rw [← integral_add_right_abelianKroneckerHaar α
      (fun z ↦ G (z - abelianKroneckerHom α γ) * tilde μ κ F z) (abelianKroneckerHom α γ)]
    simp
  rw [e1, ← h.integral_comp_mul_tilde (G := fun z ↦ G (z - abelianKroneckerHom α γ))
    (hG.meas.comp (measurable_sub_const _)) (hG.comp (measurable_sub_const _)).integrable hF]
  rw [← integral_vadd_eq_self (μ := μ) (fun y ↦ G (κ y - abelianKroneckerHom α γ) * F y) (g := γ)]
  exact integral_congr_ae ((h.ae_equivariant γ).mono fun y hy ↦ by simp [hy])

/-- Pulling back a function `H : AbelianKroneckerGroup α → ℂ` along `κ` and taking `tilde μ κ`
recovers `H` almost everywhere. -/
theorem IsRotationFactor.tilde_comp [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    (H : AbelianKroneckerGroup α → ℂ) :
    tilde μ κ (fun y ↦ H (κ y)) =ᵐ[abelianKroneckerHaar α] H := by
  filter_upwards [h.ae_ae_fiber] with z hz
  rw [tilde_def, integral_congr_ae (hz.mono fun _ hy ↦ by rw [hy])]
  simp

/-- `tilde μ κ F` depends only on the `μ`-a.e. equivalence class of measurable `F`. -/
theorem IsRotationFactor.tilde_congr_ae [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {F G : Y → ℂ} (hF : Measurable F) (hG : Measurable G) (hFG : F =ᵐ[μ] G) :
    tilde μ κ F =ᵐ[abelianKroneckerHaar α] tilde μ κ G := by
  have hmeas : MeasurableSet {p : AbelianKroneckerGroup α × Y | F p.2 = G p.2} :=
    measurableSet_eq_fun (hF.comp measurable_snd) (hG.comp measurable_snd)
  have h1 : ∀ᵐ p ∂(μ.map fun y ↦ (κ y, y)), F p.2 = G p.2 := by
    rw [ae_map_iff (h.measurable.prodMk measurable_id').aemeasurable hmeas]; exact hFG
  rw [h.map_prodMk_eq_compProd] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with z hz
  exact integral_congr_ae hz

/-- Subtracting `tilde μ κ F ∘ κ` annihilates the conditional expectation `tilde μ κ`. -/
theorem IsRotationFactor.tilde_sub_tilde [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {F : Y → ℂ} (hF : IsBoundedMeasurable F) :
    tilde μ κ (fun y ↦ F y - tilde μ κ F (κ y)) =ᵐ[abelianKroneckerHaar α] 0 := by
  have hG : IsBoundedMeasurable (fun y ↦ tilde μ κ F (κ y)) := hF.tilde.comp h.measurable
  filter_upwards [h.tilde_comp (tilde μ κ F)] with z hz
  change tilde μ κ (fun y ↦ F y - tilde μ κ F (κ y)) z = 0
  rw [tilde_sub hF hG, hz, sub_self]

private lemma IsRotationFactor.tilde_congr_ae_general [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {F G : Y → ℂ} (hFG : F =ᵐ[μ] G) :
    tilde μ κ F =ᵐ[abelianKroneckerHaar α] tilde μ κ G := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hFG
  have hmeas : MeasurableSet {p : AbelianKroneckerGroup α × Y | p.2 ∉ N} :=
    (hNm.preimage measurable_snd).compl
  have h1 : ∀ᵐ p ∂(μ.map fun y ↦ (κ y, y)), p.2 ∉ N := by
    rw [ae_map_iff (h.measurable.prodMk measurable_id').aemeasurable hmeas]
    exact measure_eq_zero_iff_ae_notMem.mp hN0
  rw [h.map_prodMk_eq_compProd] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with z hz
  refine integral_congr_ae (hz.mono fun y hy ↦ ?_)
  by_contra hne
  exact hy (hsub hne)

/-- Conditional expectation identification for arbitrary `F ∈ L¹(μ)`:
`μ[F | comap κ _] =ᵐ[μ] tilde μ κ F ∘ κ`. -/
theorem IsRotationFactor.ae_eq_condExp_tilde [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {F : Y → ℂ} (hF : Integrable F μ) :
    μ[F | MeasurableSpace.comap κ inferInstance] =ᵐ[μ] fun y ↦ tilde μ κ F (κ y) := by
  have hm : MeasurableSpace.comap κ inferInstance ≤ ‹MeasurableSpace Y› := h.measurable.comap_le
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  set F₀ : Y → ℂ := hF.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hFF₀ : F =ᵐ[μ] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_int : Integrable F₀ μ := hF.congr hFF₀
  have ht0_sm : StronglyMeasurable (tilde μ κ F₀) := hF₀_sm.integral_kernel (κ := dis μ κ)
  have ht0_comp_sm :
      StronglyMeasurable[MeasurableSpace.comap κ inferInstance] (fun y ↦ tilde μ κ F₀ (κ y)) :=
    ht0_sm.comp_measurable (comap_measurable κ)
  have hsnd_eq : (abelianKroneckerHaar α ⊗ₘ dis μ κ).map Prod.snd = μ := by
    rw [← h.map_prodMk_eq_compProd,
      Measure.map_map measurable_snd (h.measurable.prodMk measurable_id')]
    exact Measure.map_id
  have hF₀_snd : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ F₀ p.2)
      (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
    rw [← hsnd_eq] at hF₀_int
    exact (integrable_map_measure hF₀_sm.aestronglyMeasurable measurable_snd.aemeasurable).mp
      hF₀_int
  have ht0_int : Integrable (tilde μ κ F₀) (abelianKroneckerHaar α) := by
    have hnorm : Integrable (fun z ↦ ∫ y, ‖F₀ y‖ ∂dis μ κ z) (abelianKroneckerHaar α) :=
      ((Measure.integrable_compProd_iff hF₀_snd.aestronglyMeasurable).mp hF₀_snd).2
    refine hnorm.mono' ht0_sm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    exact norm_integral_le_integral_norm _
  have ht0_comp_int : Integrable (fun y ↦ tilde μ κ F₀ (κ y)) μ := by
    rw [← h.map_eq] at ht0_int
    exact (integrable_map_measure ht0_sm.aestronglyMeasurable h.measurable.aemeasurable).mp ht0_int
  have hce0 : (fun y ↦ tilde μ κ F₀ (κ y)) =ᵐ[μ] μ[F | MeasurableSpace.comap κ inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hF
      (fun s _ _ ↦ ht0_comp_int.integrableOn) (fun s hs _ ↦ ?_) ht0_comp_sm.aestronglyMeasurable
    rcases hs with ⟨t, ht, rfl⟩
    have e1 : ∫ y in κ ⁻¹' t, tilde μ κ F₀ (κ y) ∂μ =
        ∫ z in t, tilde μ κ F₀ z ∂abelianKroneckerHaar α := by
      rw [← h.map_eq]
      exact (setIntegral_map ht ht0_sm.aestronglyMeasurable h.measurable.aemeasurable).symm
    have e2 : ∫ z in t, tilde μ κ F₀ z ∂abelianKroneckerHaar α =
        ∫ p in t ×ˢ (Set.univ : Set Y), F₀ p.2 ∂(abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
      rw [Measure.setIntegral_compProd ht MeasurableSet.univ hF₀_snd.integrableOn]
      simp
    have e3 : ∫ p in t ×ˢ (Set.univ : Set Y), F₀ p.2 ∂(abelianKroneckerHaar α ⊗ₘ dis μ κ) =
        ∫ y in κ ⁻¹' t, F₀ y ∂μ := by
      rw [← h.map_prodMk_eq_compProd]
      have hsm_snd : AEStronglyMeasurable (fun p : AbelianKroneckerGroup α × Y ↦ F₀ p.2)
          (μ.map fun y ↦ (κ y, y)) :=
        (hF₀_sm.comp_measurable measurable_snd).aestronglyMeasurable
      rw [setIntegral_map (ht.prod MeasurableSet.univ) hsm_snd
        (h.measurable.prodMk measurable_id').aemeasurable]
      have hpre : (fun y ↦ (κ y, y)) ⁻¹' (t ×ˢ (Set.univ : Set Y)) = κ ⁻¹' t := by
        ext y; simp
      rw [hpre]
    have e4 : ∫ y in κ ⁻¹' t, F₀ y ∂μ = ∫ y in κ ⁻¹' t, F y ∂μ :=
      setIntegral_congr_ae (h.measurable ht) (hFF₀.symm.mono fun _ hy _ ↦ hy)
    exact e1.trans (e2.trans (e3.trans e4))
  have ht_eq : tilde μ κ F₀ =ᵐ[abelianKroneckerHaar α] tilde μ κ F :=
    h.tilde_congr_ae_general hFF₀.symm
  have ht_pull : (fun y ↦ tilde μ κ F₀ (κ y)) =ᵐ[μ] fun y ↦ tilde μ κ F (κ y) := by
    rw [← h.map_eq] at ht_eq
    exact ae_of_ae_map h.measurable.aemeasurable ht_eq
  exact hce0.symm.trans ht_pull

/-- For any `F ∈ L²(μ)`, its disintegration expectation `tilde μ κ F` lies in
`L²(abelianKroneckerHaar α)`. -/
theorem IsRotationFactor.memLp_tilde [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {F : Y → ℂ} (hF : MemLp F 2 μ) :
    MemLp (tilde μ κ F) 2 (abelianKroneckerHaar α) := by
  have hce : MemLp (μ[F | MeasurableSpace.comap κ inferInstance]) 2 μ := hF.condExp one_le_two
  have hcomp : MemLp (fun y ↦ tilde μ κ F (κ y)) 2 μ :=
    hce.ae_eq (h.ae_eq_condExp_tilde (hF.integrable one_le_two))
  have hsm : AEStronglyMeasurable (tilde μ κ F) (abelianKroneckerHaar α) := by
    have hF₀_sm : StronglyMeasurable (hF.aestronglyMeasurable.mk F) :=
      hF.aestronglyMeasurable.stronglyMeasurable_mk
    exact (hF₀_sm.integral_kernel (κ := dis μ κ)).aestronglyMeasurable.congr
      (h.tilde_congr_ae_general hF.aestronglyMeasurable.ae_eq_mk.symm)
  rw [← h.map_eq] at hsm ⊢
  exact (memLp_map_measure_iff hsm h.measurable.aemeasurable).mpr hcomp

/-- Disintegration projection identity for arbitrary `L²` functions `G ∈ L²(m_K)` and
`F ∈ L²(μ)`: `∫ y, G (κ y) * F y ∂μ = ∫ z, G z * tilde μ κ F z ∂m_K`. -/
theorem IsRotationFactor.integral_comp_mul_tilde_memLp [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {G : AbelianKroneckerGroup α → ℂ} (hG : MemLp G 2 (abelianKroneckerHaar α))
    {F : Y → ℂ} (hF : MemLp F 2 μ) :
    ∫ y, G (κ y) * F y ∂μ = ∫ z, G z * tilde μ κ F z ∂abelianKroneckerHaar α := by
  set G₀ : AbelianKroneckerGroup α → ℂ := hG.aestronglyMeasurable.mk G
  have hG₀_sm : StronglyMeasurable G₀ := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hGG₀ : G =ᵐ[abelianKroneckerHaar α] G₀ := hG.aestronglyMeasurable.ae_eq_mk
  have hG₀_l2 : MemLp G₀ 2 (abelianKroneckerHaar α) := hG.ae_eq hGG₀
  set F₀ : Y → ℂ := hF.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hFF₀ : F =ᵐ[μ] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_l2 : MemLp F₀ 2 μ := hF.ae_eq hFF₀
  have hG_pull : (fun y ↦ G (κ y)) =ᵐ[μ] fun y ↦ G₀ (κ y) := by
    rw [← h.map_eq] at hGG₀
    exact ae_of_ae_map h.measurable.aemeasurable hGG₀
  have hlhs : ∫ y, G (κ y) * F y ∂μ = ∫ y, G₀ (κ y) * F₀ y ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hG_pull, hFF₀] with y hy1 hy2
    rw [hy1, hy2]
  have hrhs : ∫ z, G z * tilde μ κ F z ∂abelianKroneckerHaar α =
      ∫ z, G₀ z * tilde μ κ F₀ z ∂abelianKroneckerHaar α := by
    refine integral_congr_ae ?_
    filter_upwards [hGG₀, h.tilde_congr_ae_general hFF₀] with z hz1 hz2
    rw [hz1, hz2]
  rw [hlhs, hrhs]
  have hm : Measurable fun p : AbelianKroneckerGroup α × Y ↦ G₀ p.1 * F₀ p.2 :=
    (hG₀_sm.measurable.comp measurable_fst).mul (hF₀_sm.measurable.comp measurable_snd)
  have e1 : ∫ y, G₀ (κ y) * F₀ y ∂μ = ∫ p, G₀ p.1 * F₀ p.2 ∂(μ.map fun y ↦ (κ y, y)) :=
    (integral_map (h.measurable.prodMk measurable_id').aemeasurable
      hm.aestronglyMeasurable).symm
  have hfst_l2 : MemLp (fun p : AbelianKroneckerGroup α × Y ↦ G₀ p.1) 2
      (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
    have hfst : (abelianKroneckerHaar α ⊗ₘ dis μ κ).map Prod.fst = abelianKroneckerHaar α :=
      Measure.fst_compProd _ _
    rw [← hfst] at hG₀_l2
    exact (memLp_map_measure_iff hG₀_sm.aestronglyMeasurable measurable_fst.aemeasurable).mp hG₀_l2
  have hsnd_l2 : MemLp (fun p : AbelianKroneckerGroup α × Y ↦ conj (F₀ p.2)) 2
      (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
    have hsnd : (abelianKroneckerHaar α ⊗ₘ dis μ κ).map Prod.snd = μ := by
      rw [← h.map_prodMk_eq_compProd,
        Measure.map_map measurable_snd (h.measurable.prodMk measurable_id')]
      exact Measure.map_id
    have hF₀_conj : MemLp (fun y ↦ conj (F₀ y)) 2 μ :=
      hF₀_l2.mono (Complex.continuous_conj.comp_aestronglyMeasurable hF₀_sm.aestronglyMeasurable)
        (.of_forall fun _ ↦ by simp)
    rw [← hsnd] at hF₀_conj
    exact (memLp_map_measure_iff
      (Complex.continuous_conj.comp_aestronglyMeasurable hF₀_sm.aestronglyMeasurable)
      measurable_snd.aemeasurable).mp hF₀_conj
  have hint : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ G₀ p.1 * F₀ p.2)
      (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
    simpa [starRingEnd_self_apply] using integrable_mul_conj hfst_l2 hsnd_l2
  rw [e1, h.map_prodMk_eq_compProd, Measure.integral_compProd hint]
  simp only [integral_const_mul, tilde_def]

end Disintegrations

/-! ### 5. Kronecker conditional expectation and weak mixing (`lem_kron_c`) -/

section WeakMixingAndKronecker

variable {Γ Y : Type*} [AddCommGroup Γ]

/-- Unconditional weak-mixing projection (`lem_kron_c`, forward direction): for any Kronecker map
`κ` of `μ` and bounded measurable `F : Y → ℂ`, the orthogonal complement component
`y ↦ F y - tilde μ κ F (κ y)` is weakly mixing under `Γ`. -/
theorem isWeaklyMixingFunction_sub_tilde [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsAbelianKroneckerMap μ α κ) {F : Y → ℂ}
    (hF : IsBoundedMeasurable F) :
    IsWeaklyMixingFunction Γ μ (fun y ↦ F y - tilde μ κ F (κ y)) := by
  have hv : IsBoundedMeasurable fun y ↦ F y - tilde μ κ F (κ y) :=
    hF.sub (hF.tilde.comp h.measurable)
  refine isWeaklyMixingFunction_of_ortho_eigenfunction μ (hv.memLp 2) fun g hg he ↦ ?_
  obtain ⟨G, hGm, hgG⟩ := h.eigen g hg he
  have hGl2 : MemLp G 2 (abelianKroneckerHaar α) := by
    rw [← h.map_eq]
    exact (memLp_map_measure_iff hGm.aestronglyMeasurable h.measurable.aemeasurable).mpr
      (hg.ae_eq hgG)
  have hGint : Integrable (fun z ↦ conj (G z)) (abelianKroneckerHaar α) :=
    (hGl2.integrable one_le_two).norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable hGm.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  rw [integral_congr_ae (hgG.mono fun _ hy ↦ by dsimp only [Function.comp_apply] at hy; rw [hy])]
  have hrot := isRotationFactor_of_isAbelianKroneckerMap h
  have hproj := hrot.integral_comp_mul_tilde (G := fun z ↦ conj (G z))
    (Complex.continuous_conj.measurable.comp hGm) hGint hv
  rw [show (fun y ↦ (F y - tilde μ κ F (κ y)) * conj (G (κ y))) =
      fun y ↦ conj (G (κ y)) * (F y - tilde μ κ F (κ y)) from funext fun _ ↦ mul_comm _ _, hproj]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hrot.tilde_sub_tilde hF] with z hz
  dsimp only [Pi.zero_apply] at hz ⊢
  rw [hz, mul_zero]

/-- Converse weak-mixing characterization (`lem_kron_c`, converse direction): any bounded
measurable weakly mixing observable `v` has vanishing conditional expectation `tilde μ κ v =ᵐ 0`
over every rotation factor `κ`. -/
theorem IsWeaklyMixingFunction.tilde_ae_eq_zero [Countable Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} {v : Y → ℂ} (hv : IsBoundedMeasurable v)
    (hwm : IsWeaklyMixingFunction Γ μ v) (h : IsRotationFactor μ α κ) :
    tilde μ κ v =ᵐ[abelianKroneckerHaar α] 0 := by
  have hwb : IsBoundedMeasurable (tilde μ κ v) := hv.tilde
  refine memLp_ae_zero_of_ortho_kroneckerCharSet (hwb.memLp 2) fun χ hχ ↦ ?_
  have hχb : IsBoundedMeasurable fun z : AbelianKroneckerGroup α ↦ χ z :=
    IsBoundedMeasurable.of_continuous χ
  have h1 := hwm.ortho_eigenfunction (hv.memLp 2) ((hχb.comp h.measurable).memLp 2)
    (h.isGroupEigenfunction_kroneckerChar hχ)
  have h2 := h.integral_comp_mul_tilde (G := fun z ↦ conj (χ z))
    (Complex.continuous_conj.measurable.comp χ.continuous.measurable) hχb.conj.integrable hv
  rw [show (fun z ↦ tilde μ κ v z * conj (χ z)) = fun z ↦ conj (χ z) * tilde μ κ v z from
      funext fun _ ↦ mul_comm _ _, ← h2, ← h1]
  congr 1; funext y; exact mul_comm _ _

/-- Fiberwise form of Lemma 2.8(c) for arbitrary `F ∈ L²(μ)`: `tilde μ κ F =ᵐ 0` if and only if
the Bochner–Herglotz spectral measure `spectralMeasure μ F` has no atoms. -/
theorem lem_kron_c_tilde [Countable Γ] [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y]
    [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) {F : Y → ℂ} (hF : MemLp F 2 μ) :
    tilde μ κ F =ᵐ[abelianKroneckerHaar α] 0 ↔
      ∀ ψ : DualGroup Γ, spectralMeasure (Γ := Γ) μ F {ψ} = 0 := by
  rw [lem_wiener_c_spectral_no_atoms_iff (Γ := Γ) μ hF]
  have hrot := isRotationFactor_of_isAbelianKroneckerMap hκ
  constructor
  · intro h0 g hg he
    obtain ⟨G, hGm, hgG⟩ := hκ.eigen g hg he
    have hGl2 : MemLp G 2 (abelianKroneckerHaar α) := by
      rw [← hκ.map_eq]
      exact (memLp_map_measure_iff hGm.aestronglyMeasurable hκ.measurable.aemeasurable).mpr
        (hg.ae_eq hgG)
    have hGconj : MemLp (fun z ↦ conj (G z)) 2 (abelianKroneckerHaar α) :=
      hGl2.mono (Complex.continuous_conj.comp_aestronglyMeasurable hGm.aestronglyMeasurable)
        (.of_forall fun _ ↦ by simp)
    rw [integral_congr_ae (hgG.mono fun _ hy ↦ by dsimp only [Function.comp_apply] at hy; rw [hy])]
    rw [show (fun y ↦ F y * conj (G (κ y))) = fun y ↦ conj (G (κ y)) * F y from
      funext fun _ ↦ mul_comm _ _, hrot.integral_comp_mul_tilde_memLp hGconj hF]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with z hz
    dsimp only [Pi.zero_apply] at hz ⊢
    rw [hz, mul_zero]
  · intro horth
    refine memLp_ae_zero_of_ortho_kroneckerCharSet (hrot.memLp_tilde hF) fun χ hχ ↦ ?_
    have hχb : IsBoundedMeasurable fun z : AbelianKroneckerGroup α ↦ χ z :=
      IsBoundedMeasurable.of_continuous χ
    have h1 := horth (fun y ↦ χ (κ y)) ((hχb.comp hκ.measurable).memLp 2)
      (hrot.isGroupEigenfunction_kroneckerChar hχ)
    have h2 := hrot.integral_comp_mul_tilde_memLp (hχb.conj.memLp 2) hF
    rw [show (fun z ↦ tilde μ κ F z * conj (χ z)) = fun z ↦ conj (χ z) * tilde μ κ F z from
      funext fun _ ↦ mul_comm _ _, ← h2, ← h1]
    congr 1; funext y; exact mul_comm _ _

/-- Lemma 2.8(c) (`lem_kron_c`): for any Kronecker map `κ` and any `F ∈ L²(μ)`, the conditional
expectation `μ[F | comap κ _]` vanishes almost everywhere if and only if the Bochner–Herglotz
spectral measure `spectralMeasure μ F` has no atoms. -/
theorem lem_kron_c [Countable Γ] [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y]
    [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) {F : Y → ℂ} (hF : MemLp F 2 μ) :
    μ[F | MeasurableSpace.comap κ inferInstance] =ᵐ[μ] 0 ↔
      ∀ ψ : DualGroup Γ, spectralMeasure (Γ := Γ) μ F {ψ} = 0 := by
  have hrot := isRotationFactor_of_isAbelianKroneckerMap hκ
  rw [← lem_kron_c_tilde hκ hF]
  have hce := hrot.ae_eq_condExp_tilde (hF.integrable one_le_two)
  have hce_iff : μ[F | MeasurableSpace.comap κ inferInstance] =ᵐ[μ] 0 ↔
      (fun y ↦ tilde μ κ F (κ y)) =ᵐ[μ] 0 :=
    ⟨fun h0 ↦ hce.symm.trans h0, fun h0 ↦ hce.trans h0⟩
  rw [hce_iff]
  set F₀ : Y → ℂ := hF.aestronglyMeasurable.mk F
  have ht0_m : Measurable (tilde μ κ F₀) :=
    (hF.aestronglyMeasurable.stronglyMeasurable_mk.integral_kernel (κ := dis μ κ)).measurable
  have ht_eq : tilde μ κ F =ᵐ[abelianKroneckerHaar α] tilde μ κ F₀ :=
    hrot.tilde_congr_ae_general hF.aestronglyMeasurable.ae_eq_mk
  have ht_pull : (fun y ↦ tilde μ κ F (κ y)) =ᵐ[μ] fun y ↦ tilde μ κ F₀ (κ y) := by
    rw [← hκ.map_eq] at ht_eq
    exact ae_of_ae_map hκ.measurable.aemeasurable ht_eq
  have hmeas0 : MeasurableSet {z : AbelianKroneckerGroup α | tilde μ κ F₀ z = 0} :=
    measurableSet_eq_fun ht0_m measurable_const
  constructor
  · intro h0
    have h0' : ∀ᵐ y ∂μ, tilde μ κ F₀ (κ y) = 0 := ht_pull.symm.trans h0
    have h0z : tilde μ κ F₀ =ᵐ[abelianKroneckerHaar α] 0 := by
      change ∀ᵐ z ∂abelianKroneckerHaar α, tilde μ κ F₀ z = 0
      rw [← hκ.map_eq, ae_map_iff hκ.measurable.aemeasurable hmeas0]
      exact h0'
    exact ht_eq.trans h0z
  · intro h0
    have h0' : ∀ᵐ z ∂abelianKroneckerHaar α, tilde μ κ F z = 0 := h0
    rw [← hκ.map_eq] at h0'
    exact ae_of_ae_map hκ.measurable.aemeasurable h0'

/-- Weak-mixing form of Lemma 2.8(c) for arbitrary `F ∈ L²(μ)`:
`μ[F | comap κ _] =ᵐ[μ] 0 ↔ IsWeaklyMixingFunction Γ μ F`. -/
theorem lem_kron_c_weaklyMixing [Countable Γ] [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) {F : Y → ℂ} (hF : MemLp F 2 μ) :
    μ[F | MeasurableSpace.comap κ inferInstance] =ᵐ[μ] 0 ↔ IsWeaklyMixingFunction Γ μ F := by
  rw [lem_kron_c hκ hF, lem_wiener_c_spectral_no_atoms_iff (Γ := Γ) μ hF]
  exact ⟨fun horth ↦ isWeaklyMixingFunction_of_ortho_eigenfunction μ hF horth,
    fun hwm g hg he ↦ hwm.ortho_eigenfunction hF hg he⟩

/-- Pullback of `IsWeaklyMixingFunction` along an almost-everywhere equivariant measurable map. -/
theorem IsWeaklyMixingFunction.comp_ae {Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [AddAction Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z] {μ : Measure Y} {P : Y → Z}
    (hP : Measurable P) (hPe : ∀ γ : Γ, ∀ᵐ y ∂μ, P (γ +ᵥ y) = γ +ᵥ P y) {v : Z → ℂ}
    (hv : Measurable v) (hwm : IsWeaklyMixingFunction Γ (μ.map P) v) :
    IsWeaklyMixingFunction Γ μ (fun y ↦ v (P y)) := fun Θ hΘ ↦
  (hwm Θ hΘ).congr fun _ ↦ folnerSumAvg_congr fun β _ ↦ congrArg Norm.norm <| by
    have hm : Measurable (fun z : Z ↦ v (β +ᵥ z) * conj (v z)) :=
      (hv.comp (measurable_const_vadd β)).mul (Complex.continuous_conj.measurable.comp hv)
    change ∫ z, (fun z ↦ v (β +ᵥ z) * conj (v z)) z ∂(μ.map P) = _
    rw [integral_map hP.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae ((hPe β).mono fun y hy ↦ by dsimp only; rw [hy])

end WeakMixingAndKronecker

end Papers.arxiv_2610_39637
