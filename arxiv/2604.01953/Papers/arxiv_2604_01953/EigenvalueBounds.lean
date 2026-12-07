module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.CayleyEigenvalues
public import Papers.arxiv_2604_01953.CharacterSums

/-!
# Eigenvalues of the Scaled Derangement Cayley Graphs $\Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4$

This module formalizes Lemma `\label{eigenvalue}` and its accompanying Remark from Section 4.3 of
the paper, evaluating the eigenvalues of the four scaled Cayley graphs
$\Gamma_i := m^{-1} \cdot \mathrm{Cay}(\mathrm{GL}_2(q), \mathfrak{C}_i)$ ($i = 1, 2, 3, 4$) on
all four families (**O**, **S**, **P**, **W**) of irreducible representations of $\mathrm{GL}_2(q)$,
including both the 14 nonzero-case rows and the complementary zero-eigenvalue regimes.

## Main declarations

- `scaledCayleyEigenvalue`, `gammaEigenvalueTuple`.
- **O-rows (`linear`)**: `gammaEigenvalues_linear_case1`..`gammaEigenvalues_linear_case4`,
  `gammaEigenvalues_linear_zero`.
- **S-rows (`steinbergTwist`)**: `gammaEigenvalues_steinbergTwist_case1`..`4`,
  `gammaEigenvalues_steinbergTwist_zero`.
- **P-rows (`principalSeries`)**: `gammaEigenvalues_principalSeries_case1`..`4`,
  `gammaEigenvalues_principalSeries_zero`.
- **W-rows (`cuspidal`)**: `gammaEigenvalues_cuspidal_case1`, `gammaEigenvalues_cuspidal_case2`,
  `gammaEigenvalues_cuspidal_zero`.
- **Row proportionality Remark**: `gammaEigenvalues_odd_row_eq_neg_ell_sub_one_smul`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.3, Lemma `\label{eigenvalue}` (lines 677–724).
  - Section 4.3, Remark (lines 726–730): odd-numbered rows equal $-(\ell - 1)$ times the next row.
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

section ScaledCayleyEigenvalues

/-- Eigenvalue `(m : ℂ)⁻¹ * SimpleGraph.normalCayleySetEigenvalue S ρ` of the scaled Cayley
graph `m⁻¹ • mulCayley S` on a complex representation `ρ`. -/
noncomputable def scaledCayleyEigenvalue {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (m : ℕ) (S : Set G) (ρ : Representation ℂ G V) : ℂ :=
  (m : ℂ)⁻¹ * SimpleGraph.normalCayleySetEigenvalue S ρ

theorem scaledCayleyEigenvalue_def {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (m : ℕ) (S : Set G) (ρ : Representation ℂ G V) :
    scaledCayleyEigenvalue m S ρ = (m : ℂ)⁻¹ * SimpleGraph.normalCayleySetEigenvalue S ρ :=
  rfl

/-- Quadruple of eigenvalues of the four scaled derangement Cayley graphs
`Γ_i = m⁻¹ • Cay(GL₂(q), C_i)` (`i = 1, 2, 3, 4`) on a representation `ρ`. -/
noncomputable def gammaEigenvalueTuple (F : Type) [Field F] [Fintype F] [DecidableEq F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (ℓ m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) F) V) : ℂ × ℂ × ℂ × ℂ :=
  (scaledCayleyEigenvalue m (derangementClass1 F hε ℓ) ρ,
   scaledCayleyEigenvalue m (derangementClass2 F hε ℓ) ρ,
   scaledCayleyEigenvalue m (derangementClass3 F hε ℓ) ρ,
   scaledCayleyEigenvalue m (derangementClass4 F ε hω ℓ) ρ)

theorem gammaEigenvalueTuple_def (F : Type) [Field F] [Fintype F] [DecidableEq F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (ℓ m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) F) V) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (scaledCayleyEigenvalue m (derangementClass1 F hε ℓ) ρ,
       scaledCayleyEigenvalue m (derangementClass2 F hε ℓ) ρ,
       scaledCayleyEigenvalue m (derangementClass3 F hε ℓ) ρ,
       scaledCayleyEigenvalue m (derangementClass4 F ε hω ℓ) ρ) :=
  rfl

section DivisibilityHelpers

private lemma two_dvd_m_of_odd_card {F : Type*} [Fintype F] {ℓ m : ℕ}
    (hF : Odd (Fintype.card F)) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) : 2 ∣ m := by
  obtain ⟨k, hk⟩ := hF
  have h2q : 2 ∣ Fintype.card F - 1 := ⟨k, by omega⟩
  rw [hfactor] at h2q
  have hcop : Nat.Coprime 2 ℓ := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    obtain ⟨t, ht⟩ := hℓ_odd
    omega
  exact hcop.dvd_of_dvd_mul_left h2q

private lemma m_ne_zero_of_factor {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) : (m : ℂ) ≠ 0 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfactor
    omega
  exact Nat.cast_ne_zero.mpr hm

private lemma not_ell_dvd_two_mul {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    {r : ℤ} (hℓr : ¬ (ℓ : ℤ) ∣ r) : ¬ (ℓ : ℤ) ∣ 2 * r := by
  intro h
  have hcop : IsCoprime (ℓ : ℤ) 2 :=
    Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr fun hd ↦ by
      obtain ⟨t, ht⟩ := hℓ_odd
      have hle := Nat.le_of_dvd (by decide) hd
      have h2 := hℓ_prime.two_le
      omega)
  exact hℓr (hcop.dvd_of_dvd_mul_left h)

private lemma m_dvd_of_half_m_dvd {m : ℕ} (h2m : 2 ∣ m) {r : ℤ}
    (hhm : ((m / 2 : ℕ) : ℤ) ∣ r) : (m : ℤ) ∣ 2 * r := by
  have hmeq : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' h2m).symm
  rw [hmeq]
  exact mul_dvd_mul_left 2 hhm

private lemma card_sub_one_dvd_two_mul_of_half_dvd {F : Type*} [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {r : ℤ}
    (hhq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) :
    (Fintype.card F - 1 : ℤ) ∣ 2 * r := by
  obtain ⟨k, hk⟩ := hF
  have h2q : 2 ∣ Fintype.card F - 1 := ⟨k, by omega⟩
  have hqeq : (Fintype.card F - 1 : ℤ) = 2 * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
    have hnat : ((Fintype.card F - 1 : ℕ) : ℤ) = 2 * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h2q).symm
    rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hnat
  rw [hqeq]
  exact mul_dvd_mul_left 2 hhq

private lemma not_m_dvd_two_mul_of_not_half_m_dvd {m : ℕ} (h2m : 2 ∣ m) {r : ℤ}
    (hhm : ¬ ((m / 2 : ℕ) : ℤ) ∣ r) : ¬ (m : ℤ) ∣ 2 * r := by
  intro hm
  apply hhm
  have hmeq : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' h2m).symm
  rw [hmeq] at hm
  exact (Int.mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hm

end DivisibilityHelpers

section LinearAndSteinbergRows

private lemma gammaEigenvalueTuple_linear_eq (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((m : ℂ)⁻¹ * sigmaC F hε ℓ (2 * r),
       (m : ℂ)⁻¹ * (((Fintype.card F : ℂ) ^ 2 - 1) * sigmaC F hε ℓ (2 * r)),
       (m : ℂ)⁻¹ * (((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) *
         sigmaD F hε ℓ r r),
       (m : ℂ)⁻¹ * (((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) *
         sigmaE2 F hε hω ℓ r)) := by
  rw [gammaEigenvalueTuple_def]
  simp only [scaledCayleyEigenvalue_def,
    normalCayleySetEigenvalue_derangementClass1_linear F hε ℓ r hchar,
    normalCayleySetEigenvalue_derangementClass2_linear F hε ℓ r hchar,
    normalCayleySetEigenvalue_derangementClass3_linear F hε ℓ r hchar,
    normalCayleySetEigenvalue_derangementClass4_linear F hε hω hfactor r hchar]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on a linear character `μ_r ∘ det` when `q - 1 ∣ r`. -/
theorem gammaEigenvalues_linear_case1 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) (hr : (Fintype.card F - 1 : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       ((Fintype.card F : ℂ) ^ 2 - 1) * ((ℓ : ℂ) - 1),
       ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) *
         ((ℓ : ℂ) - 1) * ((m : ℂ) - 1),
       ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) *
         (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have h2r : (Fintype.card F - 1 : ℤ) ∣ 2 * r := dvd_mul_of_dvd_right hr 2
  have hmr : (m : ℤ) ∣ r := (hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans hr
  have hℓ2r : (ℓ : ℤ) ∣ r + r := by
    rw [← two_mul]
    exact dvd_mul_of_dvd_right ((hq1_eq ▸ dvd_mul_right (ℓ : ℤ) (m : ℤ)).trans hr) 2
  rw [gammaEigenvalueTuple_linear_eq F hε hω hfactor r hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor h2r,
    sigmaD_of_m_dvd_m_dvd_ell_dvd F hε hℓ_prime hℓm_not hfactor hmr hmr hℓ2r,
    sigmaE2_of_q_sub_one_dvd F hF hε hω hωε hℓ_prime hℓ_odd hfactor hr]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `μ_r ∘ det` when `m ∣ r` and `ℓ ∤ r`. -/
theorem gammaEigenvalues_linear_case2 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) (hm : (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       -((Fintype.card F : ℂ) ^ 2 - 1),
       -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) * ((m : ℂ) - 1),
       -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * (Fintype.card F : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hℓ2r : ¬ (ℓ : ℤ) ∣ 2 * r := not_ell_dvd_two_mul hℓ_prime hℓ_odd hℓ
  have hℓrr : ¬ (ℓ : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_linear_eq F hε hω hfactor r hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor (dvd_mul_of_dvd_right hm 2) hℓ2r,
    sigmaD_of_m_dvd_m_dvd_not_ell F hε hfactor hm hm hℓrr,
    sigmaE2_of_m_dvd_not_ell F hF hε hω hωε hℓ_prime hℓ_odd hfactor hm hℓ]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `μ_r ∘ det` when `(q - 1) / 2 ∣ r` and `m ∤ r`. -/
theorem gammaEigenvalues_linear_case3 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hhq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) (hm : ¬ (m : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       ((Fintype.card F : ℂ) ^ 2 - 1) * ((ℓ : ℂ) - 1),
       -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) * ((ℓ : ℂ) - 1),
       -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * ((ℓ : ℂ) - 1)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have h2r : (Fintype.card F - 1 : ℤ) ∣ 2 * r := card_sub_one_dvd_two_mul_of_half_dvd hF hhq
  have hrr : (Fintype.card F - 1 : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_linear_eq F hε hω hfactor r hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor h2r,
    sigmaD_of_not_m_dvd_q_sub_one_dvd F hε hfactor hm hrr,
    sigmaE2_of_half_q_sub_one_dvd_not_m_dvd F hF hε hω hωε hℓ_prime hℓ_odd hfactor hhq hm]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `μ_r ∘ det` when `m / 2 ∣ r`, `m ∤ r`, and `ℓ ∤ r`. -/
theorem gammaEigenvalues_linear_case4 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hhm : ((m / 2 : ℕ) : ℤ) ∣ r) (hm : ¬ (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       -((Fintype.card F : ℂ) ^ 2 - 1),
       (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2,
       (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have h2m : 2 ∣ m := two_dvd_m_of_odd_card hF hℓ_odd hfactor
  have hm2r : (m : ℤ) ∣ 2 * r := m_dvd_of_half_m_dvd h2m hhm
  have hmrr : (m : ℤ) ∣ r + r := by rwa [← two_mul]
  have hℓ2r : ¬ (ℓ : ℤ) ∣ 2 * r := not_ell_dvd_two_mul hℓ_prime hℓ_odd hℓ
  have hℓrr : ¬ (ℓ : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_linear_eq F hε hω hfactor r hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor hm2r hℓ2r,
    sigmaD_of_not_m_dvd_m_dvd_not_ell F hε hfactor hm hmrr hℓrr,
    sigmaE2_of_half_m_dvd_not_m_not_ell F hF hε hω hωε hℓ_prime hℓ_odd hfactor hhm hm hℓ]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `μ_r ∘ det` when `m / 2 ∤ r`: all four vanish. -/
theorem gammaEigenvalues_linear_zero (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) (hhm : ¬ ((m / 2 : ℕ) : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ = (0, 0, 0, 0) := by
  have h2m : 2 ∣ m := two_dvd_m_of_odd_card hF hℓ_odd hfactor
  have hm2r : ¬ (m : ℤ) ∣ 2 * r := not_m_dvd_two_mul_of_not_half_m_dvd h2m hhm
  have hmrr : ¬ (m : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_linear_eq F hε hω hfactor r hchar,
    sigmaC_of_not_m_dvd F hε hfactor hm2r,
    sigmaD_of_not_m_dvd_add F hε hfactor hmrr,
    sigmaE2_of_not_half_m_dvd F hF hε hω hωε hℓ_prime hℓ_odd hfactor hhm]
  simp only [mul_zero]

private lemma gammaEigenvalueTuple_steinbergTwist_eq (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((m : ℂ)⁻¹ * sigmaC F hε ℓ (2 * r),
       0,
       (m : ℂ)⁻¹ * ((((Fintype.card F : ℂ) + 1) / 2) * sigmaD F hε ℓ r r),
       (m : ℂ)⁻¹ * (-(((Fintype.card F : ℂ) - 1) / 2) *
         sigmaE2 F hε hω ℓ r)) := by
  rw [gammaEigenvalueTuple_def]
  simp only [scaledCayleyEigenvalue_def,
    normalCayleySetEigenvalue_derangementClass1_steinbergTwist F hε ℓ r hchar,
    normalCayleySetEigenvalue_derangementClass2_steinbergTwist F hε ℓ r hchar,
    normalCayleySetEigenvalue_derangementClass3_steinbergTwist F hε ℓ r hchar,
    normalCayleySetEigenvalue_derangementClass4_steinbergTwist F hε hω hfactor r hchar,
    mul_zero]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `(μ_r ∘ det) ⊗ St` when `q - 1 ∣ r`. -/
theorem gammaEigenvalues_steinbergTwist_case1 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) (hr : (Fintype.card F - 1 : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       0,
       (((Fintype.card F : ℂ) + 1) / 2) * ((ℓ : ℂ) - 1) * ((m : ℂ) - 1),
       -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * ((ℓ : ℂ) - 1)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have h2r : (Fintype.card F - 1 : ℤ) ∣ 2 * r := dvd_mul_of_dvd_right hr 2
  have hmr : (m : ℤ) ∣ r := (hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans hr
  have hℓ2r : (ℓ : ℤ) ∣ r + r := by
    rw [← two_mul]
    exact dvd_mul_of_dvd_right ((hq1_eq ▸ dvd_mul_right (ℓ : ℤ) (m : ℤ)).trans hr) 2
  rw [gammaEigenvalueTuple_steinbergTwist_eq F hε hω hfactor r hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor h2r,
    sigmaD_of_m_dvd_m_dvd_ell_dvd F hε hℓ_prime hℓm_not hfactor hmr hmr hℓ2r,
    sigmaE2_of_q_sub_one_dvd F hF hε hω hωε hℓ_prime hℓ_odd hfactor hr]
  simp only [Prod.mk.injEq]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `(μ_r ∘ det) ⊗ St` when `m ∣ r` and `ℓ ∤ r`. -/
theorem gammaEigenvalues_steinbergTwist_case2 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) (hm : (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       0,
       -(((Fintype.card F : ℂ) + 1) / 2) * ((m : ℂ) - 1),
       (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hℓ2r : ¬ (ℓ : ℤ) ∣ 2 * r := not_ell_dvd_two_mul hℓ_prime hℓ_odd hℓ
  have hℓrr : ¬ (ℓ : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_steinbergTwist_eq F hε hω hfactor r hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor (dvd_mul_of_dvd_right hm 2) hℓ2r,
    sigmaD_of_m_dvd_m_dvd_not_ell F hε hfactor hm hm hℓrr,
    sigmaE2_of_m_dvd_not_ell F hF hε hω hωε hℓ_prime hℓ_odd hfactor hm hℓ]
  simp only [Prod.mk.injEq]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `(μ_r ∘ det) ⊗ St` when `(q - 1) / 2 ∣ r` and `m ∤ r`. -/
theorem gammaEigenvalues_steinbergTwist_case3 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hhq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) (hm : ¬ (m : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       0,
       -(((Fintype.card F : ℂ) + 1) / 2) * ((ℓ : ℂ) - 1),
       (((Fintype.card F : ℂ) - 1) / 2) * ((ℓ : ℂ) - 1)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have h2r : (Fintype.card F - 1 : ℤ) ∣ 2 * r := card_sub_one_dvd_two_mul_of_half_dvd hF hhq
  have hrr : (Fintype.card F - 1 : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_steinbergTwist_eq F hε hω hfactor r hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor h2r,
    sigmaD_of_not_m_dvd_q_sub_one_dvd F hε hfactor hm hrr,
    sigmaE2_of_half_q_sub_one_dvd_not_m_dvd F hF hε hω hωε hℓ_prime hℓ_odd hfactor hhq hm]
  simp only [Prod.mk.injEq]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `(μ_r ∘ det) ⊗ St` when `m / 2 ∣ r`, `m ∤ r`, and
`ℓ ∤ r`. -/
theorem gammaEigenvalues_steinbergTwist_case4 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hhm : ((m / 2 : ℕ) : ℤ) ∣ r) (hm : ¬ (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       0,
       ((Fintype.card F : ℂ) + 1) / 2,
       -(((Fintype.card F : ℂ) - 1) / 2)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have h2m : 2 ∣ m := two_dvd_m_of_odd_card hF hℓ_odd hfactor
  have hm2r : (m : ℤ) ∣ 2 * r := m_dvd_of_half_m_dvd h2m hhm
  have hmrr : (m : ℤ) ∣ r + r := by rwa [← two_mul]
  have hℓ2r : ¬ (ℓ : ℤ) ∣ 2 * r := not_ell_dvd_two_mul hℓ_prime hℓ_odd hℓ
  have hℓrr : ¬ (ℓ : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_steinbergTwist_eq F hε hω hfactor r hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor hm2r hℓ2r,
    sigmaD_of_not_m_dvd_m_dvd_not_ell F hε hfactor hm hmrr hℓrr,
    sigmaE2_of_half_m_dvd_not_m_not_ell F hF hε hω hωε hℓ_prime hℓ_odd hfactor hhm hm hℓ]
  simp only [Prod.mk.injEq]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `(μ_r ∘ det) ⊗ St` when `m / 2 ∤ r`: all four vanish. -/
theorem gammaEigenvalues_steinbergTwist_zero (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) (hhm : ¬ ((m / 2 : ℕ) : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ = (0, 0, 0, 0) := by
  have h2m : 2 ∣ m := two_dvd_m_of_odd_card hF hℓ_odd hfactor
  have hm2r : ¬ (m : ℤ) ∣ 2 * r := not_m_dvd_two_mul_of_not_half_m_dvd h2m hhm
  have hmrr : ¬ (m : ℤ) ∣ r + r := by rwa [← two_mul]
  rw [gammaEigenvalueTuple_steinbergTwist_eq F hε hω hfactor r hchar,
    sigmaC_of_not_m_dvd F hε hfactor hm2r,
    sigmaD_of_not_m_dvd_add F hε hfactor hmrr,
    sigmaE2_of_not_half_m_dvd F hF hε hω hωε hℓ_prime hℓ_odd hfactor hhm]
  simp only [mul_zero]

end LinearAndSteinbergRows

section PrincipalSeriesAndCuspidalRows

private lemma gammaEigenvalueTuple_principalSeries_eq (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((m : ℂ)⁻¹ * sigmaC F hε ℓ (r + s),
       (m : ℂ)⁻¹ * (((Fintype.card F : ℂ) - 1) * sigmaC F hε ℓ (r + s)),
       (m : ℂ)⁻¹ * ((Fintype.card F : ℂ) * sigmaD F hε ℓ r s),
       0) := by
  rw [gammaEigenvalueTuple_def]
  simp only [scaledCayleyEigenvalue_def,
    normalCayleySetEigenvalue_derangementClass1_principalSeries F hε ℓ r s hrs hchar,
    normalCayleySetEigenvalue_derangementClass2_principalSeries F hε ℓ r s hrs hchar,
    normalCayleySetEigenvalue_derangementClass3_principalSeries F hε ℓ r s hrs hchar,
    normalCayleySetEigenvalue_derangementClass4_principalSeries F hε hω hfactor r s hrs hchar,
    mul_zero]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `Ind(μ_r ⊗ μ_s)` when `m ∣ r, s` and `ℓ ∣ r + s`. -/
theorem gammaEigenvalues_principalSeries_case1 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    (hr : (m : ℤ) ∣ r) (hs : (m : ℤ) ∣ s) (hℓu : (ℓ : ℤ) ∣ r + s)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       ((Fintype.card F : ℂ) - 1) * ((ℓ : ℂ) - 1),
       (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1) * ((m : ℂ) - 1),
       0) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have hcop : IsCoprime (ℓ : ℤ) (m : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not)
  have hqu : (Fintype.card F - 1 : ℤ) ∣ r + s :=
    hq1_eq ▸ hcop.mul_dvd hℓu (dvd_add hr hs)
  rw [gammaEigenvalueTuple_principalSeries_eq F hε hω hfactor r s hrs hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor hqu,
    sigmaD_of_m_dvd_m_dvd_ell_dvd F hε hℓ_prime hℓm_not hfactor hr hs hℓu]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `Ind(μ_r ⊗ μ_s)` when `m ∣ r, s` and `ℓ ∤ r + s`. -/
theorem gammaEigenvalues_principalSeries_case2 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    (hr : (m : ℤ) ∣ r) (hs : (m : ℤ) ∣ s) (hℓu : ¬ (ℓ : ℤ) ∣ r + s)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       -((Fintype.card F : ℂ) - 1),
       -(Fintype.card F : ℂ) * ((m : ℂ) - 1),
       0) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  rw [gammaEigenvalueTuple_principalSeries_eq F hε hω hfactor r s hrs hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor (dvd_add hr hs) hℓu,
    sigmaD_of_m_dvd_m_dvd_not_ell F hε hfactor hr hs hℓu]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `Ind(μ_r ⊗ μ_s)` when `m ∤ s` and `q - 1 ∣ r + s`. -/
theorem gammaEigenvalues_principalSeries_case3 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    (hs : ¬ (m : ℤ) ∣ s) (hqu : (Fintype.card F - 1 : ℤ) ∣ r + s)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       ((Fintype.card F : ℂ) - 1) * ((ℓ : ℂ) - 1),
       -(Fintype.card F : ℂ) * ((ℓ : ℂ) - 1),
       0) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  rw [gammaEigenvalueTuple_principalSeries_eq F hε hω hfactor r s hrs hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor hqu,
    sigmaD_of_not_m_dvd_q_sub_one_dvd F hε hfactor hs hqu]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `Ind(μ_r ⊗ μ_s)` when `m ∤ s`, `m ∣ r + s`, and
`ℓ ∤ r + s`. -/
theorem gammaEigenvalues_principalSeries_case4 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    (hs : ¬ (m : ℤ) ∣ s) (hmu : (m : ℤ) ∣ r + s) (hℓu : ¬ (ℓ : ℤ) ∣ r + s)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       -((Fintype.card F : ℂ) - 1),
       (Fintype.card F : ℂ),
       0) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  rw [gammaEigenvalueTuple_principalSeries_eq F hε hω hfactor r s hrs hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor hmu hℓu,
    sigmaD_of_not_m_dvd_m_dvd_not_ell F hε hfactor hs hmu hℓu]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on `Ind(μ_r ⊗ μ_s)` when `m ∤ r + s`: all four vanish. -/
theorem gammaEigenvalues_principalSeries_zero (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag) (hmu : ¬ (m : ℤ) ∣ r + s)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ = (0, 0, 0, 0) := by
  rw [gammaEigenvalueTuple_principalSeries_eq F hε hω hfactor r s hrs hchar,
    sigmaC_of_not_m_dvd F hε hfactor hmu,
    sigmaD_of_not_m_dvd_add F hε hfactor hmu]
  simp only [mul_zero]

private lemma gammaEigenvalueTuple_cuspidal_eq (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hr_cusp : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr_cusp⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((m : ℂ)⁻¹ * sigmaC F hε ℓ r,
       (m : ℂ)⁻¹ * (-((Fintype.card F : ℂ) + 1) * sigmaC F hε ℓ r),
       0,
       (m : ℂ)⁻¹ * (-(Fintype.card F : ℂ) * sigmaE1 F ε hω ℓ r)) := by
  rw [gammaEigenvalueTuple_def]
  simp only [scaledCayleyEigenvalue_def,
    normalCayleySetEigenvalue_derangementClass1_cuspidal F hε hω hωε ℓ r hr_cusp hchar,
    normalCayleySetEigenvalue_derangementClass2_cuspidal F hε hω hωε ℓ r hr_cusp hchar,
    normalCayleySetEigenvalue_derangementClass3_cuspidal F hε hω ℓ r hr_cusp hchar,
    normalCayleySetEigenvalue_derangementClass4_cuspidal F hω hfactor r hr_cusp hchar,
    mul_zero]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on cuspidal representations when `q - 1 ∣ r` and
`q + 1 ∤ r`. -/
theorem gammaEigenvalues_cuspidal_case1 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hr_cusp : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    (hdvd : (Fintype.card F - 1 : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr_cusp⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      ((ℓ : ℂ) - 1,
       -((Fintype.card F : ℂ) + 1) * ((ℓ : ℂ) - 1),
       0,
       (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hnot_q1 : ¬ ((Fintype.card F : ℤ) + 1 ∣ r) :=
    (lambdaChar_comp_pow_ne_iff hω r).mp hr_cusp
  rw [gammaEigenvalueTuple_cuspidal_eq F hε hω hωε hfactor r hr_cusp hchar,
    sigmaC_of_q_sub_one_dvd F hε hfactor hdvd,
    sigmaE1_of_q_sub_one_dvd F hε hω hℓ_prime hℓ_odd hfactor hnot_q1 hdvd]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, trivial, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on cuspidal representations when `m ∣ r`, `ℓ ∤ r`, and
`q + 1 ∤ r`. -/
theorem gammaEigenvalues_cuspidal_case2 (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hr_cusp : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    (hm : (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr_cusp⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ =
      (-1,
       (Fintype.card F : ℂ) + 1,
       0,
       -(Fintype.card F : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := m_ne_zero_of_factor hfactor
  have hnot_q1 : ¬ ((Fintype.card F : ℤ) + 1 ∣ r) :=
    (lambdaChar_comp_pow_ne_iff hω r).mp hr_cusp
  rw [gammaEigenvalueTuple_cuspidal_eq F hε hω hωε hfactor r hr_cusp hchar,
    sigmaC_of_m_dvd_not_ell F hε hfactor hm hℓ,
    sigmaE1_of_m_dvd_not_ell F hε hω hℓ_prime hℓ_odd hfactor hnot_q1 hm hℓ]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, trivial, ?_⟩ <;> field_simp [hm_ne]

/-- Eigenvalues of `Γ₁, Γ₂, Γ₃, Γ₄` on cuspidal representations when `m ∤ r`: all four vanish. -/
theorem gammaEigenvalues_cuspidal_zero (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hr_cusp : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    (hm : ¬ (m : ℤ) ∣ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr_cusp⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    gammaEigenvalueTuple F hε hω ℓ m ρ = (0, 0, 0, 0) := by
  have hnot_q1 : ¬ ((Fintype.card F : ℤ) + 1 ∣ r) :=
    (lambdaChar_comp_pow_ne_iff hω r).mp hr_cusp
  rw [gammaEigenvalueTuple_cuspidal_eq F hε hω hωε hfactor r hr_cusp hchar,
    sigmaC_of_not_m_dvd F hε hfactor hm,
    sigmaE1_of_not_m_dvd F hε hω hℓ_prime hℓ_odd hfactor hnot_q1 hm]
  simp only [mul_zero]

end PrincipalSeriesAndCuspidalRows

section RowProportionalityRemark

/-- In each of the seven nonzero odd/even eigenvalue pairs `(2k - 1, 2k)` (`k = 1, …, 7`) for
`Γ₁, Γ₂, Γ₃, Γ₄`, the odd-indexed quadruple equals `-((ℓ : ℂ) - 1)` times the even-indexed
quadruple. -/
theorem gammaEigenvalues_odd_row_eq_neg_ell_sub_one_smul (q ℓ m : ℂ) :
    let c := -(ℓ - 1)
    ((ℓ - 1, (q ^ 2 - 1) * (ℓ - 1),
        (q * (q + 1) / 2) * (ℓ - 1) * (m - 1),
        (q * (q - 1) / 2) * q * (ℓ - 1)) =
      (c * (-1), c * (-(q ^ 2 - 1)),
        c * (-(q * (q + 1) / 2) * (m - 1)),
        c * (-(q * (q - 1) / 2) * q))) ∧
    ((ℓ - 1, (q ^ 2 - 1) * (ℓ - 1),
        -(q * (q + 1) / 2) * (ℓ - 1),
        -(q * (q - 1) / 2) * (ℓ - 1)) =
      (c * (-1), c * (-(q ^ 2 - 1)),
        c * (q * (q + 1) / 2),
        c * (q * (q - 1) / 2))) ∧
    ((ℓ - 1, (0 : ℂ),
        ((q + 1) / 2) * (ℓ - 1) * (m - 1),
        -(q * (q - 1) / 2) * (ℓ - 1)) =
      (c * (-1), c * 0,
        c * (-((q + 1) / 2) * (m - 1)),
        c * (q * (q - 1) / 2))) ∧
    ((ℓ - 1, (0 : ℂ),
        -((q + 1) / 2) * (ℓ - 1),
        ((q - 1) / 2) * (ℓ - 1)) =
      (c * (-1), c * 0,
        c * ((q + 1) / 2),
        c * (-((q - 1) / 2)))) ∧
    ((ℓ - 1, (q - 1) * (ℓ - 1), q * (ℓ - 1) * (m - 1), (0 : ℂ)) =
      (c * (-1), c * (-(q - 1)), c * (-q * (m - 1)), c * 0)) ∧
    ((ℓ - 1, (q - 1) * (ℓ - 1), -q * (ℓ - 1), (0 : ℂ)) =
      (c * (-1), c * (-(q - 1)), c * q, c * 0)) ∧
    ((ℓ - 1, -(q + 1) * (ℓ - 1), (0 : ℂ), q * (ℓ - 1)) =
      (c * (-1), c * (q + 1), c * 0, c * (-q))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end RowProportionalityRemark

end ScaledCayleyEigenvalues

end Papers.arxiv_2604_01953
