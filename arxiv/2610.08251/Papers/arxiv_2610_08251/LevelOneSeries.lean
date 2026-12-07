module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2610_08251.Defs
public import Papers.arxiv_2610_08251.QSeries

/-!
# Level-One Explicit Formulas and Algebraic Identities for $B_2^{(1)}$

This module constructs the explicit generating series $F(\mathbf{z}, q) \in
\mathbb{Z}[z_1, z_2, z_3][[q]]$ and the three level-one candidate series from Section 5 of
`Character_recurrences_and_level_one_formulas_for_B2.tex`
(`arXiv:2610.08251v1`), and proves all algebraic identities required for the level-one
character formulas:

1. **The series $F(\mathbf{z}, q)$**: the quadratic $q$-exponent `seriesFQExp`, the univariate
   coefficient series `seriesFCoeff` (and its integer-indexed extension `seriesFCoeffInt`), and the
   multigraded power series `seriesF` in `PowerSeries (MvPolynomial (Fin 3) ℤ)` with `zCoeff`
   evaluation and constant term $1$.
2. **Level-one candidate series**: the shift tuples `levelOneShift101` and `levelOneShift212`
   together with the three candidate series `levelOneCand100`, `levelOneCand010`, and
   `levelOneCand001`, each having `PowerSeries.constantCoeff = 1`
   and `zCoeff 0 = 1`.
3. **Ratio, Euler-sum, and recurrence identities**: the cleared ratio identity
   `seriesFCoeff_sub_ratio`, the Euler-sum expansion `seriesFLevelOneSum`
   and `levelOneCand001_eq_sum`, and the three level-one
   recurrences `levelOneCand010_rel`, `levelOneCand001_sub_010`, and `levelOneCand100_sub_010`.

## Main declarations

- `Papers.arxiv_2610_08251.seriesFQExp`, `Papers.arxiv_2610_08251.seriesFCoeff`,
  `Papers.arxiv_2610_08251.seriesFCoeffInt`, `Papers.arxiv_2610_08251.seriesF`: exponent,
  coefficient series, and explicit series $F(\mathbf{z}, q)$.
- `Papers.arxiv_2610_08251.levelOneShift101`, `Papers.arxiv_2610_08251.levelOneShift212`,
  `Papers.arxiv_2610_08251.levelOneCand100`, `Papers.arxiv_2610_08251.levelOneCand010`,
  `Papers.arxiv_2610_08251.levelOneCand001`: the three level-one candidate series.
- `Papers.arxiv_2610_08251.seriesFCoeff_sub_ratio`: cleared ratio identity for `seriesFCoeff`.
- `Papers.arxiv_2610_08251.seriesFLevelOneTerm`, `Papers.arxiv_2610_08251.seriesFLevelOneSum`,
  `Papers.arxiv_2610_08251.levelOneCand001_eq_sum`: Euler-sum decomposition of
  `levelOneCand001`.
- `Papers.arxiv_2610_08251.levelOneCand010_rel`,
  `Papers.arxiv_2610_08251.levelOneCand001_sub_010`,
  `Papers.arxiv_2610_08251.levelOneCand100_sub_010`: the three level-one recurrence identities.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`, Section 5):
  - Definition of $F(\mathbf{z}, q)$ and $f_{n_1,n_2,n_3}$: `seriesFQExp`, `seriesFCoeff`,
    `seriesFCoeffInt`, `seriesF`.
  - Candidate level-one series: `levelOneShift101`,
    `levelOneShift212`, `levelOneCand100`, `levelOneCand010`, `levelOneCand001`.
  - Equation (5.5): `seriesFCoeff_sub_ratio`, `seriesFCoeffInt_sub_ratio`.
  - Equation (5.6): `seriesFLevelOneSum`, `levelOneCand001_eq_sum`.
  - Equation (5.1): `levelOneCand100_sub_010`.
  - Equation (5.2): `levelOneCand001_sub_010`.
  - Equation (5.3): `levelOneCand010_rel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08251

/-! ### Exponent and coefficients of $F(\mathbf{z}, q)$ -/

/-- The leading $q$-exponent $n_1^2 + n_3^2 + \binom{n_2 + 1}{2} + n_1 n_2 + n_2 n_3$ of the
$z_1^{n_1} z_2^{n_2} z_3^{n_3}$-coefficient in $F(\mathbf{z}, q)$. -/
@[expose] def seriesFQExp (n₁ n₂ n₃ : ℕ) : ℕ :=
  n₁ ^ 2 + n₃ ^ 2 + (n₂ + 1).choose 2 + n₁ * n₂ + n₂ * n₃

/-- Definitional unfolding of `seriesFQExp`. -/
lemma seriesFQExp_def (n₁ n₂ n₃ : ℕ) :
    seriesFQExp n₁ n₂ n₃ = n₁ ^ 2 + n₃ ^ 2 + (n₂ + 1).choose 2 + n₁ * n₂ + n₂ * n₃ :=
  rfl

@[simp, grind =]
lemma seriesFQExp_zero : seriesFQExp 0 0 0 = 0 := by
  simp [seriesFQExp_def]

/-- Linear lower bound $n_1 + n_2 + n_3 \le \mathrm{seriesFQExp}(n_1, n_2, n_3)$. -/
lemma add_le_seriesFQExp (n₁ n₂ n₃ : ℕ) :
    n₁ + n₂ + n₃ ≤ seriesFQExp n₁ n₂ n₃ := by
  have h1 : n₁ ≤ n₁ ^ 2 := by
    rcases n₁ with _ | k
    · simp
    · rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have h3 : n₃ ≤ n₃ ^ 2 := by
    rcases n₃ with _ | k
    · simp
    · rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have h2 : n₂ ≤ (n₂ + 1).choose 2 := by
    rcases n₂ with _ | k
    · simp
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  rw [seriesFQExp_def]
  omega

/-- The univariate $q$-series coefficient $f_{n_1, n_2, n_3} \in \mathbb{Z}[[q]]$ of
$z_1^{n_1} z_2^{n_2} z_3^{n_3}$ in $F(\mathbf{z}, q)$ for $n_1, n_2, n_3 \in \mathbb{N}$. -/
@[expose] noncomputable def seriesFCoeff (n₁ n₂ n₃ : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ seriesFQExp n₁ n₂ n₃ * qPochhammerXInv n₂ * qPochhammerXInv (n₁ + n₃) *
    q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)

/-- Definitional unfolding of `seriesFCoeff`. -/
lemma seriesFCoeff_def (n₁ n₂ n₃ : ℕ) :
    seriesFCoeff n₁ n₂ n₃ =
      PowerSeries.X ^ seriesFQExp n₁ n₂ n₃ * qPochhammerXInv n₂ * qPochhammerXInv (n₁ + n₃) *
        q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) :=
  rfl

/-- Base coefficient $f_{0, 0, 0} = 1$ in `PowerSeries ℤ`. -/
@[simp, grind =]
lemma seriesFCoeff_zero_zero_zero : seriesFCoeff 0 0 0 = 1 := by
  simp [seriesFCoeff_def]

/-- Vanishing of the $q^d$-coefficient of `seriesFCoeff n₁ n₂ n₃` when
$d < \mathrm{seriesFQExp}(n_1, n_2, n_3)$. -/
lemma coeff_seriesFCoeff_eq_zero_of_lt {n₁ n₂ n₃ d : ℕ} (hd : d < seriesFQExp n₁ n₂ n₃) :
    PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃) = 0 := by
  rw [seriesFCoeff_def, mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by omega)]

/-- Vanishing of the $q^d$-coefficient of `seriesFCoeff n₁ n₂ n₃` when
$d < n_1 + n_2 + n_3$. -/
lemma coeff_seriesFCoeff_eq_zero_of_add_lt {n₁ n₂ n₃ d : ℕ} (hd : d < n₁ + n₂ + n₃) :
    PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃) = 0 :=
  coeff_seriesFCoeff_eq_zero_of_lt (lt_of_lt_of_le hd (add_le_seriesFQExp n₁ n₂ n₃))

/-- Integer-indexed extension of `seriesFCoeff`, equal to `0` whenever any coordinate is
negative. -/
@[expose] noncomputable def seriesFCoeffInt (n₁ n₂ n₃ : ℤ) : PowerSeries ℤ :=
  if 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ n₃ then seriesFCoeff n₁.toNat n₂.toNat n₃.toNat else 0

/-- Definitional unfolding of `seriesFCoeffInt`. -/
lemma seriesFCoeffInt_def (n₁ n₂ n₃ : ℤ) :
    seriesFCoeffInt n₁ n₂ n₃ =
      if 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ n₃ then seriesFCoeff n₁.toNat n₂.toNat n₃.toNat else 0 :=
  rfl

@[simp]
lemma seriesFCoeffInt_of_neg_left {n₁ : ℤ} (h : n₁ < 0) (n₂ n₃ : ℤ) :
    seriesFCoeffInt n₁ n₂ n₃ = 0 := by
  rw [seriesFCoeffInt_def, ite_eq_right (by omega)]

@[simp]
lemma seriesFCoeffInt_of_neg_mid (n₁ : ℤ) {n₂ : ℤ} (h : n₂ < 0) (n₃ : ℤ) :
    seriesFCoeffInt n₁ n₂ n₃ = 0 := by
  rw [seriesFCoeffInt_def, ite_eq_right (by omega)]

@[simp]
lemma seriesFCoeffInt_of_neg_right (n₁ n₂ : ℤ) {n₃ : ℤ} (h : n₃ < 0) :
    seriesFCoeffInt n₁ n₂ n₃ = 0 := by
  rw [seriesFCoeffInt_def, ite_eq_right (by omega)]

@[simp]
lemma seriesFCoeffInt_natCast (n₁ n₂ n₃ : ℕ) :
    seriesFCoeffInt (n₁ : ℤ) (n₂ : ℤ) (n₃ : ℤ) = seriesFCoeff n₁ n₂ n₃ := by
  rw [seriesFCoeffInt_def,
    ite_eq_left ⟨Int.natCast_nonneg n₁, Int.natCast_nonneg n₂, Int.natCast_nonneg n₃⟩,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

lemma seriesFCoeffInt_of_nonneg {n₁ n₂ n₃ : ℤ} (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (h₃ : 0 ≤ n₃) :
    seriesFCoeffInt n₁ n₂ n₃ = seriesFCoeff n₁.toNat n₂.toNat n₃.toNat := by
  rw [seriesFCoeffInt_def, ite_eq_left ⟨h₁, h₂, h₃⟩]

/-! ### The explicit power series $F(\mathbf{z}, q)$ -/

/-- The explicit generating series $F(\mathbf{z}, q) \in \mathbb{Z}[z_1, z_2, z_3][[q]]$ defined
coefficientwise in $q$-degree $d$ by summing over $0 \le n_1, n_2, n_3 \le d$. -/
@[expose] noncomputable def seriesF : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  PowerSeries.mk fun d ↦
    ∑ n₁ ∈ Finset.range (d + 1), ∑ n₂ ∈ Finset.range (d + 1), ∑ n₃ ∈ Finset.range (d + 1),
      (PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃)) •
        (zVar 0 ^ n₁ * zVar 1 ^ n₂ * zVar 2 ^ n₃)

/-- Definitional unfolding of `seriesF`. -/
lemma seriesF_def :
    seriesF = PowerSeries.mk fun d ↦
      ∑ n₁ ∈ Finset.range (d + 1), ∑ n₂ ∈ Finset.range (d + 1), ∑ n₃ ∈ Finset.range (d + 1),
        (PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃)) •
          (zVar 0 ^ n₁ * zVar 1 ^ n₂ * zVar 2 ^ n₃) :=
  rfl

private lemma zVar_pow_mul_eq_monomial (n₁ n₂ n₃ : ℕ) :
    zVar 0 ^ n₁ * zVar 1 ^ n₂ * zVar 2 ^ n₃ =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i ↦ match i with | 0 => n₁ | 1 => n₂ | 2 => n₃) 1 := by
  let e₀ : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ match i with | 0 => n₁ | 1 => n₂ | 2 => n₃
  have h0 : e₀ 0 = n₁ := rfl
  have h1 : e₀ 1 = n₂ := rfl
  have h2 : e₀ 2 = n₃ := rfl
  change zVar 0 ^ n₁ * zVar 1 ^ n₂ * zVar 2 ^ n₃ = MvPolynomial.monomial e₀ 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    e₀.prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp [h0, h1, h2, zVar_def]

private lemma coeff_zVar_pow_mul (e : Fin 3 →₀ ℕ) (n₁ n₂ n₃ : ℕ) :
    (zVar 0 ^ n₁ * zVar 1 ^ n₂ * zVar 2 ^ n₃).coeff e =
      if e 0 = n₁ ∧ e 1 = n₂ ∧ e 2 = n₃ then 1 else 0 := by
  let e₀ : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ match i with | 0 => n₁ | 1 => n₂ | 2 => n₃
  have h0 : e₀ 0 = n₁ := rfl
  have h1 : e₀ 1 = n₂ := rfl
  have h2 : e₀ 2 = n₃ := rfl
  rw [zVar_pow_mul_eq_monomial, MvPolynomial.coeff_monomial]
  have heq : e₀ = e ↔ e 0 = n₁ ∧ e 1 = n₂ ∧ e 2 = n₃ := by
    rw [Finsupp.ext_iff]
    constructor
    · intro h
      exact ⟨(h 0).symm.trans h0, (h 1).symm.trans h1, (h 2).symm.trans h2⟩
    · rintro ⟨ha, hb, hc⟩ i
      fin_cases i
      · exact h0.trans ha.symm
      · exact h1.trans hb.symm
      · exact h2.trans hc.symm
  by_cases h : e₀ = e
  · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt heq.mpr h)]

/-- The coefficient of $\mathbf{z}^e$ in `seriesF` equals `seriesFCoeff (e 0) (e 1) (e 2)`. -/
@[simp]
theorem zCoeff_seriesF (e : Fin 3 →₀ ℕ) :
    zCoeff e seriesF = seriesFCoeff (e 0) (e 1) (e 2) := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, seriesF_def, PowerSeries.coeff_mk]
  have hterm (n₁ n₂ n₃ : ℕ) :
      ((PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃)) •
          (zVar 0 ^ n₁ * zVar 1 ^ n₂ * zVar 2 ^ n₃)).coeff e =
        if e 0 = n₁ ∧ e 1 = n₂ ∧ e 2 = n₃ then
          PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃) else 0 := by
    rw [MvPolynomial.coeff_smul, coeff_zVar_pow_mul, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [MvPolynomial.coeff_sum, hterm]
  by_cases hd : e 0 ≤ d ∧ e 1 ≤ d ∧ e 2 ≤ d
  · have h3 (n₁ n₂ : ℕ) :
        (∑ n₃ ∈ Finset.range (d + 1),
          if e 0 = n₁ ∧ e 1 = n₂ ∧ e 2 = n₃ then
            PowerSeries.coeff d (seriesFCoeff n₁ n₂ n₃) else 0) =
          if e 0 = n₁ ∧ e 1 = n₂ then
            PowerSeries.coeff d (seriesFCoeff n₁ n₂ (e 2)) else 0 := by
      by_cases h12 : e 0 = n₁ ∧ e 1 = n₂
      · rw [ite_eq_left h12, Finset.sum_eq_single (e 2)]
        · rw [ite_eq_left ⟨h12.1, h12.2, rfl⟩]
        · intro n₃ _ hne; exact ite_eq_right fun h ↦ hne h.2.2.symm
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hd.2.2))).elim
      · rw [ite_eq_right h12]
        exact Finset.sum_eq_zero fun n₃ _ ↦ ite_eq_right fun h ↦ h12 ⟨h.1, h.2.1⟩
    simp_rw [h3]
    have h2 (n₁ : ℕ) :
        (∑ n₂ ∈ Finset.range (d + 1),
          if e 0 = n₁ ∧ e 1 = n₂ then
            PowerSeries.coeff d (seriesFCoeff n₁ n₂ (e 2)) else 0) =
          if e 0 = n₁ then PowerSeries.coeff d (seriesFCoeff n₁ (e 1) (e 2)) else 0 := by
      by_cases h1 : e 0 = n₁
      · rw [ite_eq_left h1, Finset.sum_eq_single (e 1)]
        · rw [ite_eq_left ⟨h1, rfl⟩]
        · intro n₂ _ hne; exact ite_eq_right fun h ↦ hne h.2.symm
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hd.2.1))).elim
      · rw [ite_eq_right h1]
        exact Finset.sum_eq_zero fun n₂ _ ↦ ite_eq_right fun h ↦ h1 h.1
    simp_rw [h2]
    rw [Finset.sum_eq_single (e 0)]
    · rw [ite_eq_left rfl]
    · intro n₁ _ hne; exact ite_eq_right fun h ↦ hne h.symm
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hd.1))).elim
  · have hlt : d < e 0 + e 1 + e 2 := by omega
    rw [coeff_seriesFCoeff_eq_zero_of_add_lt hlt]
    refine Finset.sum_eq_zero fun n₁ hn₁ ↦ Finset.sum_eq_zero fun n₂ hn₂ ↦
      Finset.sum_eq_zero fun n₃ hn₃ ↦ ?_
    simp only [Finset.mem_range] at hn₁ hn₂ hn₃
    exact ite_eq_right fun h ↦ by omega

/-- The $q$-constant term of `seriesF` is $1$. -/
@[simp]
theorem constantCoeff_seriesF : PowerSeries.constantCoeff seriesF = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, seriesF_def, PowerSeries.coeff_mk]
  simp

/-- The $\mathbf{z}^0$-coefficient of `seriesF` is $1$. -/
theorem zCoeff_seriesF_zero : zCoeff 0 seriesF = 1 := by
  rw [zCoeff_seriesF]
  simp

/-! ### Auxiliary `zCoeff` and `constantCoeff` evaluation lemmas -/

private lemma zCoeff_X_mul (e : Fin 3 →₀ ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (PowerSeries.X * f) = PowerSeries.X * zCoeff e f := by
  simpa using zCoeff_X_pow_mul e 1 f

private lemma zCoeff_C_zVar_pow_mul (e : Fin 3 →₀ ℕ) (i : Fin 3) (m : ℕ)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (PowerSeries.C (zVar i ^ m) * f) =
      if m ≤ e i then zCoeff (e - Finsupp.single i m) f else 0 := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, PowerSeries.coeff_C_mul, zVar_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial_mul']
  have hle : Finsupp.single i m ≤ e ↔ m ≤ e i := by
    constructor
    · intro h; simpa using h i
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
  by_cases hm : m ≤ e i
  · rw [ite_eq_left (hle.mpr hm), ite_eq_left hm, one_mul, coeff_zCoeff]
  · rw [ite_eq_right (mt hle.mp hm), ite_eq_right hm, map_zero]

private lemma zCoeff_C_zVar_mul (e : Fin 3 →₀ ℕ) (i : Fin 3)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (PowerSeries.C (zVar i) * f) =
      if 0 < e i then zCoeff (e - Finsupp.single i 1) f else 0 := by
  simpa [Nat.succ_le_iff] using zCoeff_C_zVar_pow_mul e i 1 f

private lemma zCoeff_shiftZ_seriesF (e : Fin 3 →₀ ℕ) (m : Fin 3 → ℕ) :
    zCoeff e (shiftZ m seriesF) =
      PowerSeries.X ^ (m 0 * e 0 + m 1 * e 1 + m 2 * e 2) *
        seriesFCoeff (e 0) (e 1) (e 2) := by
  rw [zCoeff_shiftZ, zCoeff_seriesF, Fin.sum_univ_three, add_assoc]

private lemma constantCoeff_shiftZ_of_eq_one {m : Fin 3 → ℕ}
    {f : PowerSeries (MvPolynomial (Fin 3) ℤ)} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff (shiftZ m f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hf ⊢
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftZ]
  by_cases he : e = 0
  · subst he; simp [hf]
  · have hcoeff : (1 : MvPolynomial (Fin 3) ℤ).coeff e = 0 := by
      rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm he)]
    rw [hcoeff]
    split_ifs with hle
    · rw [Nat.zero_sub, hf, hcoeff]
    · rfl

/-! ### The three level-one candidate series -/

/-- The shift vector `(1, 0, 1)` corresponding to $(z_1 q, z_2, z_3 q)$. -/
@[expose] def levelOneShift101 : Fin 3 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 1

/-- Definitional unfolding of `levelOneShift101`. -/
lemma levelOneShift101_def :
    levelOneShift101 = fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 1 :=
  rfl

@[simp, grind =] lemma levelOneShift101_zero : levelOneShift101 0 = 1 := rfl
@[simp, grind =] lemma levelOneShift101_one : levelOneShift101 1 = 0 := rfl
@[simp, grind =] lemma levelOneShift101_two : levelOneShift101 2 = 1 := rfl

/-- The shift vector `(2, 1, 2)` corresponding to $(z_1 q^2, z_2 q, z_3 q^2)$. -/
@[expose] def levelOneShift212 : Fin 3 → ℕ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 2

/-- Definitional unfolding of `levelOneShift212`. -/
lemma levelOneShift212_def :
    levelOneShift212 = fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 2 :=
  rfl

@[simp, grind =] lemma levelOneShift212_zero : levelOneShift212 0 = 2 := rfl
@[simp, grind =] lemma levelOneShift212_one : levelOneShift212 1 = 1 := rfl
@[simp, grind =] lemma levelOneShift212_two : levelOneShift212 2 = 2 := rfl

/-- The candidate series for $\chi_{1, 0, 0}(\mathbf{z}, q)$, given by $F(\mathbf{z}, q)$. -/
@[expose] noncomputable def levelOneCand100 : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  seriesF

/-- Definitional unfolding of `levelOneCand100`. -/
lemma levelOneCand100_def : levelOneCand100 = seriesF := rfl

/-- The candidate series for $\chi_{0, 1, 0}(\mathbf{z}, q)$, given by $F(\mathbf{z} q, q)$. -/
@[expose] noncomputable def levelOneCand010 : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  shiftQ seriesF

/-- Definitional unfolding of `levelOneCand010`. -/
lemma levelOneCand010_def : levelOneCand010 = shiftQ seriesF := rfl

/-- The candidate series for $\chi_{0, 0, 1}(\mathbf{z}, q)$, given by
$F((z_1 q, z_2, z_3 q), q) + q z_3 F((z_1 q^2, z_2 q, z_3 q^2), q)$. -/
@[expose] noncomputable def levelOneCand001 : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  shiftZ levelOneShift101 seriesF +
    PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF

/-- Definitional unfolding of `levelOneCand001`. -/
lemma levelOneCand001_def :
    levelOneCand001 =
      shiftZ levelOneShift101 seriesF +
        PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF :=
  rfl

/-- The $q$-constant term of `levelOneCand100` is $1$. -/
@[simp]
theorem constantCoeff_levelOneCand100 : PowerSeries.constantCoeff levelOneCand100 = 1 :=
  constantCoeff_seriesF

/-- The $q$-constant term of `levelOneCand010` is $1$. -/
@[simp]
theorem constantCoeff_levelOneCand010 : PowerSeries.constantCoeff levelOneCand010 = 1 := by
  rw [levelOneCand010_def, shiftQ_def]
  exact constantCoeff_shiftZ_of_eq_one constantCoeff_seriesF

/-- The $q$-constant term of `levelOneCand001` is $1$. -/
@[simp]
theorem constantCoeff_levelOneCand001 : PowerSeries.constantCoeff levelOneCand001 = 1 := by
  rw [levelOneCand001_def, map_add, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero,
    zero_mul, add_zero]
  exact constantCoeff_shiftZ_of_eq_one constantCoeff_seriesF

/-- The $\mathbf{z}^0$-coefficient of `levelOneCand100` is $1$. -/
@[simp]
theorem zCoeff_levelOneCand100_zero : zCoeff 0 levelOneCand100 = 1 :=
  zCoeff_seriesF_zero

/-- The $\mathbf{z}^0$-coefficient of `levelOneCand010` is $1$. -/
@[simp]
theorem zCoeff_levelOneCand010_zero : zCoeff 0 levelOneCand010 = 1 := by
  rw [levelOneCand010_def, zCoeff_shiftQ]
  simp

/-- The $\mathbf{z}^0$-coefficient of `levelOneCand001` is $1$. -/
@[simp]
theorem zCoeff_levelOneCand001_zero : zCoeff 0 levelOneCand001 = 1 := by
  rw [levelOneCand001_def, map_add, zCoeff_shiftZ, mul_assoc, zCoeff_C_zVar_mul]
  simp

/-! ### Ratio identity -/

private lemma seriesFQExp_sub_ratio (n₁ k m n₃ : ℕ) :
    m * (n₁ + (k + m) + n₃) + seriesFQExp n₁ k n₃ =
      m.choose 2 + seriesFQExp n₁ (k + m) n₃ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc : k + (m + 1) = (k + m) + 1 := by omega
    have hchoose1 : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hchoose2 : (k + (m + 1) + 1).choose 2 = (k + m + 1).choose 2 + (k + m + 1) := by
      rw [hsucc, Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hdiff : seriesFQExp n₁ (k + (m + 1)) n₃ =
        seriesFQExp n₁ (k + m) n₃ + (k + m + 1) + n₁ + n₃ := by
      rw [seriesFQExp_def, seriesFQExp_def, hchoose2]; ring
    rw [hdiff]
    calc
      (m + 1) * (n₁ + (k + (m + 1)) + n₃) + seriesFQExp n₁ k n₃
        = (m * (n₁ + (k + m) + n₃) + seriesFQExp n₁ k n₃) + m + (k + m + 1) + n₁ + n₃ := by
          ring
      _ = (m.choose 2 + seriesFQExp n₁ (k + m) n₃) + m + (k + m + 1) + n₁ + n₃ := by rw [ih]
      _ = (m + 1).choose 2 + (seriesFQExp n₁ (k + m) n₃ + (k + m + 1) + n₁ + n₃) := by
          rw [hchoose1]; ring

/-- Cleared ratio identity for `seriesFCoeff`: for $m \le n_2$,
$q^{m(n_1 + n_2 + n_3)} f_{n_1, n_2 - m, n_3}
= q^{\binom{m}{2}} \frac{(q)_{n_2}}{(q)_{n_2 - m}} f_{n_1, n_2, n_3}$. -/
theorem seriesFCoeff_sub_ratio {n₁ n₂ n₃ m : ℕ} (hm : m ≤ n₂) :
    PowerSeries.X ^ (m * (n₁ + n₂ + n₃)) * seriesFCoeff n₁ (n₂ - m) n₃ =
      PowerSeries.X ^ (m.choose 2) * (qPochhammerX n₂ * qPochhammerXInv (n₂ - m)) *
        seriesFCoeff n₁ n₂ n₃ := by
  obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + m := ⟨n₂ - m, by omega⟩
  rw [Nat.add_sub_cancel, seriesFCoeff_def, seriesFCoeff_def]
  have hc : qPochhammerX (k + m) * qPochhammerXInv k * qPochhammerXInv (k + m) =
      qPochhammerXInv k := by
    calc qPochhammerX (k + m) * qPochhammerXInv k * qPochhammerXInv (k + m)
        = qPochhammerXInv k * (qPochhammerX (k + m) * qPochhammerXInv (k + m)) := by ring
      _ = qPochhammerXInv k := by rw [qPochhammerX_mul_qPochhammerXInv, mul_one]
  calc
    PowerSeries.X ^ (m * (n₁ + (k + m) + n₃)) *
        (PowerSeries.X ^ seriesFQExp n₁ k n₃ * qPochhammerXInv k * qPochhammerXInv (n₁ + n₃) *
          q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ))
      = PowerSeries.X ^ (m * (n₁ + (k + m) + n₃) + seriesFQExp n₁ k n₃) * qPochhammerXInv k *
          qPochhammerXInv (n₁ + n₃) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
        rw [pow_add]; ring
    _ = PowerSeries.X ^ (m.choose 2 + seriesFQExp n₁ (k + m) n₃) *
          (qPochhammerX (k + m) * qPochhammerXInv k * qPochhammerXInv (k + m)) *
          qPochhammerXInv (n₁ + n₃) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
        rw [seriesFQExp_sub_ratio, hc]
    _ = PowerSeries.X ^ m.choose 2 * (qPochhammerX (k + m) * qPochhammerXInv k) *
          (PowerSeries.X ^ seriesFQExp n₁ (k + m) n₃ * qPochhammerXInv (k + m) *
            qPochhammerXInv (n₁ + n₃) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) := by
        rw [pow_add]; ring

/-- Integer-indexed cleared ratio identity for `seriesFCoeffInt`. -/
theorem seriesFCoeffInt_sub_ratio {n₁ n₂ n₃ m : ℕ} (hm : m ≤ n₂) :
    PowerSeries.X ^ (m * (n₁ + n₂ + n₃)) *
        seriesFCoeffInt (n₁ : ℤ) ((n₂ : ℤ) - m) (n₃ : ℤ) =
      PowerSeries.X ^ (m.choose 2) * (qPochhammerX n₂ * qPochhammerXInv (n₂ - m)) *
        seriesFCoeffInt (n₁ : ℤ) (n₂ : ℤ) (n₃ : ℤ) := by
  have hsub : (n₂ : ℤ) - m = ((n₂ - m : ℕ) : ℤ) := by omega
  rw [hsub, seriesFCoeffInt_natCast, seriesFCoeffInt_natCast]
  exact seriesFCoeff_sub_ratio hm

/-- The $m = 1$ ratio identity for `seriesFCoeff` when $n_2 > 0$. -/
lemma seriesFCoeff_sub_one_ratio {n₁ n₂ n₃ : ℕ} (h₂ : 0 < n₂) :
    PowerSeries.X ^ (n₁ + n₂ + n₃) * seriesFCoeff n₁ (n₂ - 1) n₃ =
      (1 - PowerSeries.X ^ n₂) * seriesFCoeff n₁ n₂ n₃ := by
  obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + 1 := ⟨n₂ - 1, by omega⟩
  have h := seriesFCoeff_sub_ratio (n₁ := n₁) (n₂ := k + 1) (n₃ := n₃) (m := 1) (by omega)
  simpa [qPochhammerX_succ_mul_qPochhammerXInv] using h

/-- The $m = 1$ ratio identity for `seriesFCoeffInt`, valid for all $n_1, n_2, n_3 \in \mathbb{N}$
without assuming $n_2 > 0$. -/
lemma seriesFCoeffInt_sub_one_ratio (n₁ n₂ n₃ : ℕ) :
    PowerSeries.X ^ (n₁ + n₂ + n₃) * seriesFCoeffInt (n₁ : ℤ) ((n₂ : ℤ) - 1) (n₃ : ℤ) =
      (1 - PowerSeries.X ^ n₂) * seriesFCoeff n₁ n₂ n₃ := by
  rcases Nat.eq_zero_or_pos n₂ with rfl | h₂
  · simp
  · have hsub : ((n₂ : ℤ) - 1) = ((n₂ - 1 : ℕ) : ℤ) := by omega
    rw [hsub, seriesFCoeffInt_natCast]
    exact seriesFCoeff_sub_one_ratio h₂

/-! ### Euler-sum representation of `levelOneCand001` -/

/-- The $m$-th summand
$q^{\binom{m + 1}{2}} z_2^m (F(\mathbf{z} q^{m + 1}, q) + q^{m + 1} z_3 F(\mathbf{z} q^{m + 2}, q))$
in the Euler-sum expansion of `levelOneCand001`. -/
@[expose] noncomputable def seriesFLevelOneTerm (m : ℕ) : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  PowerSeries.X ^ (m + 1).choose 2 * PowerSeries.C (zVar 1 ^ m) *
    (shiftZ (fun _ ↦ m + 1) seriesF +
      PowerSeries.X ^ (m + 1) * PowerSeries.C (zVar 2) * shiftZ (fun _ ↦ m + 2) seriesF)

/-- Definitional unfolding of `seriesFLevelOneTerm`. -/
lemma seriesFLevelOneTerm_def (m : ℕ) :
    seriesFLevelOneTerm m =
      PowerSeries.X ^ (m + 1).choose 2 * PowerSeries.C (zVar 1 ^ m) *
        (shiftZ (fun _ ↦ m + 1) seriesF +
          PowerSeries.X ^ (m + 1) * PowerSeries.C (zVar 2) * shiftZ (fun _ ↦ m + 2) seriesF) :=
  rfl

/-- The formal sum $\sum_{m \ge 0} q^{\binom{m + 1}{2}} z_2^m
(F(\mathbf{z} q^{m + 1}, q) + q^{m + 1} z_3 F(\mathbf{z} q^{m + 2}, q))$
in `PowerSeries (MvPolynomial (Fin 3) ℤ)`. -/
@[expose] noncomputable def seriesFLevelOneSum : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  PowerSeries.mk fun d ↦
    ∑ m ∈ Finset.range (d + 2), PowerSeries.coeff d (seriesFLevelOneTerm m)

/-- Definitional unfolding of `seriesFLevelOneSum`. -/
lemma seriesFLevelOneSum_def :
    seriesFLevelOneSum = PowerSeries.mk fun d ↦
      ∑ m ∈ Finset.range (d + 2), PowerSeries.coeff d (seriesFLevelOneTerm m) :=
  rfl

private lemma le_choose_two_succ (m : ℕ) : m ≤ (m + 1).choose 2 := by
  rcases m with _ | k
  · simp
  · rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega

private lemma choose_two_add_succ_choose_two (m : ℕ) :
    m.choose 2 + (m + 1).choose 2 = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have h2 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [h2]
    calc
      (m + 1).choose 2 + ((m + 1).choose 2 + (m + 1))
        = (m.choose 2 + (m + 1).choose 2) + 2 * m + 1 := by rw [h1]; ring
      _ = m * m + 2 * m + 1 := by rw [ih]
      _ = (m + 1) * (m + 1) := by ring

private lemma coeff_seriesFLevelOneTerm_eq_zero_of_lt {m d : ℕ} (hd : d < m) :
    PowerSeries.coeff d (seriesFLevelOneTerm m) = 0 := by
  rw [seriesFLevelOneTerm_def, mul_assoc, PowerSeries.coeff_X_pow_mul']
  have hlt : d < (m + 1).choose 2 := lt_of_lt_of_le hd (le_choose_two_succ m)
  rw [ite_eq_right (by omega)]

/-- Any truncation `Finset.range N` with $N \ge d + 1$ yields the $q^d$-coefficient of
`seriesFLevelOneSum`. -/
lemma coeff_seriesFLevelOneSum_eq_sum (d N : ℕ) (hN : d + 1 ≤ N) :
    PowerSeries.coeff d seriesFLevelOneSum =
      ∑ m ∈ Finset.range N, PowerSeries.coeff d (seriesFLevelOneTerm m) := by
  rw [seriesFLevelOneSum_def, PowerSeries.coeff_mk]
  have heq : ∀ K, d + 1 ≤ K →
      (∑ m ∈ Finset.range K, PowerSeries.coeff d (seriesFLevelOneTerm m)) =
        ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (seriesFLevelOneTerm m) := by
    intro K hK
    rw [← Finset.sum_subset (Finset.range_mono hK)]
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    exact coeff_seriesFLevelOneTerm_eq_zero_of_lt (Nat.lt_of_succ_le hm)
  rw [heq (d + 2) (by omega), heq N hN]

private lemma zCoeff_seriesFLevelOneTerm (e : Fin 3 →₀ ℕ) (m : ℕ) :
    zCoeff e (seriesFLevelOneTerm m) =
      if m ≤ e 1 then
        PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) * (e 0 + (e 1 - m) + e 2)) *
            seriesFCoeff (e 0) (e 1 - m) (e 2) +
          if 0 < e 2 then
            PowerSeries.X ^
                ((m + 1).choose 2 + (m + 1) + (m + 2) * (e 0 + (e 1 - m) + (e 2 - 1))) *
              seriesFCoeff (e 0) (e 1 - m) (e 2 - 1)
          else 0
      else 0 := by
  rw [seriesFLevelOneTerm_def, mul_assoc, zCoeff_X_pow_mul, zCoeff_C_zVar_pow_mul]
  by_cases hm : m ≤ e 1
  · rw [ite_eq_left hm, ite_eq_left hm]
    set e' : Fin 3 →₀ ℕ := e - Finsupp.single 1 m
    have he'0 : e' 0 = e 0 := by simp [e']
    have he'1 : e' 1 = e 1 - m := by simp [e']
    have he'2 : e' 2 = e 2 := by simp [e']
    have hpart2 :
        zCoeff e' (PowerSeries.X ^ (m + 1) * PowerSeries.C (zVar 2) *
            shiftZ (fun _ ↦ m + 2) seriesF) =
          if 0 < e 2 then
            PowerSeries.X ^ ((m + 1) + (m + 2) * (e 0 + (e 1 - m) + (e 2 - 1))) *
              seriesFCoeff (e 0) (e 1 - m) (e 2 - 1)
          else 0 := by
      rw [mul_assoc, zCoeff_X_pow_mul, zCoeff_C_zVar_mul, he'2]
      by_cases h3 : 0 < e 2
      · rw [ite_eq_left h3, ite_eq_left h3, zCoeff_shiftZ_seriesF]
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero,
          show (2 : Fin 3) ≠ 1 by decide, he'0, he'1, he'2, ← mul_assoc, ← pow_add]
        have hsum2 :
            (m + 1) + ((m + 2) * e 0 + (m + 2) * (e 1 - m) + (m + 2) * (e 2 - 1)) =
              (m + 1) + (m + 2) * (e 0 + (e 1 - m) + (e 2 - 1)) := by ring
        rw [hsum2]
      · rw [ite_eq_right h3, ite_eq_right h3, mul_zero]
    have hsum1 :
        (m + 1) * e 0 + (m + 1) * (e 1 - m) + (m + 1) * e 2 =
          (m + 1) * (e 0 + (e 1 - m) + e 2) := by ring
    rw [map_add, zCoeff_shiftZ_seriesF, he'0, he'1, he'2, hsum1, hpart2, mul_add,
      ← mul_assoc, ← pow_add]
    congr 1
    by_cases h3 : 0 < e 2
    · rw [ite_eq_left h3, ite_eq_left h3, ← mul_assoc, ← pow_add]
      have hexp2 :
          (m + 1).choose 2 + (m + 1 + (m + 2) * (e 0 + (e 1 - m) + (e 2 - 1))) =
            (m + 1).choose 2 + (m + 1) + (m + 2) * (e 0 + (e 1 - m) + (e 2 - 1)) := by ring
      rw [hexp2]
    · rw [ite_eq_right h3, ite_eq_right h3, mul_zero]
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]

private lemma seriesFLevelOneTerm_part1 {n₁ n₂ n₃ m : ℕ} (hm : m ≤ n₂) :
    PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) * (n₁ + (n₂ - m) + n₃)) *
        seriesFCoeff n₁ (n₂ - m) n₃ =
      PowerSeries.X ^ (n₁ + n₃) * qPochhammerX n₂ * seriesFCoeff n₁ n₂ n₃ *
        (PowerSeries.X ^ (n₂ - m) * qPochhammerXInv (n₂ - m)) := by
  apply mul_left_cancel₀ (pow_ne_zero (m.choose 2) PowerSeries.X_ne_zero)
  have hexp : m.choose 2 + ((m + 1).choose 2 + (m + 1) * (n₁ + (n₂ - m) + n₃)) =
      (n₁ + n₃ + (n₂ - m)) + m * (n₁ + n₂ + n₃) := by
    obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + m := ⟨n₂ - m, by omega⟩
    rw [Nat.add_sub_cancel]
    calc
      m.choose 2 + ((m + 1).choose 2 + (m + 1) * (n₁ + k + n₃))
        = (m.choose 2 + (m + 1).choose 2) + (m + 1) * (n₁ + k + n₃) := by ring
      _ = m * m + (m + 1) * (n₁ + k + n₃) := by rw [choose_two_add_succ_choose_two]
      _ = (n₁ + n₃ + k) + m * (n₁ + (k + m) + n₃) := by ring
  calc
    PowerSeries.X ^ m.choose 2 *
        (PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) * (n₁ + (n₂ - m) + n₃)) *
          seriesFCoeff n₁ (n₂ - m) n₃)
      = PowerSeries.X ^ (n₁ + n₃ + (n₂ - m)) *
          (PowerSeries.X ^ (m * (n₁ + n₂ + n₃)) * seriesFCoeff n₁ (n₂ - m) n₃) := by
        rw [← mul_assoc, ← pow_add, hexp, pow_add, mul_assoc]
    _ = PowerSeries.X ^ (n₁ + n₃ + (n₂ - m)) *
          (PowerSeries.X ^ m.choose 2 * (qPochhammerX n₂ * qPochhammerXInv (n₂ - m)) *
            seriesFCoeff n₁ n₂ n₃) := by
        rw [seriesFCoeff_sub_ratio hm]
    _ = PowerSeries.X ^ m.choose 2 *
          (PowerSeries.X ^ (n₁ + n₃) * qPochhammerX n₂ * seriesFCoeff n₁ n₂ n₃ *
            (PowerSeries.X ^ (n₂ - m) * qPochhammerXInv (n₂ - m))) := by
        rw [pow_add]; ring

private lemma seriesFLevelOneTerm_part2 {n₁ n₂ n₃ m : ℕ} (hm : m ≤ n₂) (h₃ : 0 < n₃) :
    PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) + (m + 2) * (n₁ + (n₂ - m) + (n₃ - 1))) *
        seriesFCoeff n₁ (n₂ - m) (n₃ - 1) =
      PowerSeries.X ^ (2 * n₁ + n₂ + 2 * (n₃ - 1) + 1) * qPochhammerX n₂ *
          seriesFCoeff n₁ n₂ (n₃ - 1) *
        (PowerSeries.X ^ (n₂ - m) * qPochhammerXInv (n₂ - m)) := by
  have h1 := seriesFLevelOneTerm_part1 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃ - 1) hm
  have hexp1 : (m + 1).choose 2 + (m + 1) + (m + 2) * (n₁ + (n₂ - m) + (n₃ - 1)) =
      (n₁ + (n₂ - m) + (n₃ - 1) + (m + 1)) +
        ((m + 1).choose 2 + (m + 1) * (n₁ + (n₂ - m) + (n₃ - 1))) := by ring
  have hexp2 : (n₁ + (n₂ - m) + (n₃ - 1) + (m + 1)) + (n₁ + (n₃ - 1)) =
      2 * n₁ + n₂ + 2 * (n₃ - 1) + 1 := by omega
  calc
    PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) + (m + 2) * (n₁ + (n₂ - m) + (n₃ - 1))) *
        seriesFCoeff n₁ (n₂ - m) (n₃ - 1)
      = PowerSeries.X ^ (n₁ + (n₂ - m) + (n₃ - 1) + (m + 1)) *
          (PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) * (n₁ + (n₂ - m) + (n₃ - 1))) *
            seriesFCoeff n₁ (n₂ - m) (n₃ - 1)) := by
        rw [hexp1, pow_add, mul_assoc]
    _ = PowerSeries.X ^ (n₁ + (n₂ - m) + (n₃ - 1) + (m + 1)) *
          (PowerSeries.X ^ (n₁ + (n₃ - 1)) * qPochhammerX n₂ * seriesFCoeff n₁ n₂ (n₃ - 1) *
            (PowerSeries.X ^ (n₂ - m) * qPochhammerXInv (n₂ - m))) := by
        rw [h1]
    _ = PowerSeries.X ^ (2 * n₁ + n₂ + 2 * (n₃ - 1) + 1) * qPochhammerX n₂ *
          seriesFCoeff n₁ n₂ (n₃ - 1) *
          (PowerSeries.X ^ (n₂ - m) * qPochhammerXInv (n₂ - m)) := by
        have hmul : (PowerSeries.X ^ (n₁ + (n₂ - m) + (n₃ - 1) + (m + 1)) : PowerSeries ℤ) *
            PowerSeries.X ^ (n₁ + (n₃ - 1)) =
            PowerSeries.X ^ (2 * n₁ + n₂ + 2 * (n₃ - 1) + 1) := by
          rw [← pow_add, hexp2]
        calc
          _ = (PowerSeries.X ^ (n₁ + (n₂ - m) + (n₃ - 1) + (m + 1)) *
                  PowerSeries.X ^ (n₁ + (n₃ - 1))) *
                qPochhammerX n₂ * seriesFCoeff n₁ n₂ (n₃ - 1) *
                (PowerSeries.X ^ (n₂ - m) * qPochhammerXInv (n₂ - m)) := by ring
          _ = _ := by rw [hmul]

private lemma zCoeff_levelOneCand001 (e : Fin 3 →₀ ℕ) :
    zCoeff e levelOneCand001 =
      PowerSeries.X ^ (e 0 + e 2) * seriesFCoeff (e 0) (e 1) (e 2) +
        if 0 < e 2 then
          PowerSeries.X ^ (2 * e 0 + e 1 + 2 * (e 2 - 1) + 1) *
            seriesFCoeff (e 0) (e 1) (e 2 - 1)
        else 0 := by
  rw [levelOneCand001_def, map_add, zCoeff_shiftZ_seriesF, mul_assoc, zCoeff_C_zVar_mul]
  simp only [levelOneShift101_zero, one_mul, levelOneShift101_one, zero_mul, add_zero,
    levelOneShift101_two]
  congr 1
  by_cases h3 : 0 < e 2
  · rw [ite_eq_left h3, ite_eq_left h3, zCoeff_X_mul, zCoeff_shiftZ_seriesF]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
      show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero,
      show (2 : Fin 3) ≠ 1 by decide, levelOneShift212_zero, levelOneShift212_one,
      levelOneShift212_two, ← mul_assoc]
    rw [← pow_succ']
    have hexp : 2 * e 0 + 1 * e 1 + 2 * (e 2 - 1) + 1 = 2 * e 0 + e 1 + 2 * (e 2 - 1) + 1 := by
      ring
    rw [hexp]
  · rw [ite_eq_right h3, ite_eq_right h3]

private lemma coeff_eq_zero_of_X_pow_lt {a d : ℕ} {g : PowerSeries ℤ} (h : d < a) :
    PowerSeries.coeff d (PowerSeries.X ^ a * g) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Euler-sum identity for `levelOneCand001`:
$\chi_{0,0,1} = \sum_{m \ge 0} q^{\binom{m+1}{2}} z_2^m
(F(\mathbf{z} q^{m + 1}, q) + q^{m + 1} z_3 F(\mathbf{z} q^{m + 2}, q))$. -/
theorem levelOneCand001_eq_sum : levelOneCand001 = seriesFLevelOneSum := by
  refine ext_zCoeff fun e ↦ PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, coeff_zCoeff, coeff_seriesFLevelOneSum_eq_sum d (d + 2) (by omega),
    MvPolynomial.coeff_sum]
  simp_rw [← coeff_zCoeff]
  by_cases hn₂ : e 1 ≤ d
  · have hrange :
        (∑ m ∈ Finset.range (d + 2), PowerSeries.coeff d (zCoeff e (seriesFLevelOneTerm m))) =
          PowerSeries.coeff d
            (∑ m ∈ Finset.range (e 1 + 1), zCoeff e (seriesFLevelOneTerm m)) := by
      rw [map_sum, ← Finset.sum_subset (Finset.range_mono (by omega : e 1 + 1 ≤ d + 2))]
      intro m _ hm
      simp only [Finset.mem_range, not_lt] at hm
      rw [zCoeff_seriesFLevelOneTerm, ite_eq_right (by omega), map_zero]
    rw [hrange]
    congr 1
    have hsum_terms :
        (∑ m ∈ Finset.range (e 1 + 1), zCoeff e (seriesFLevelOneTerm m)) =
          (∑ m ∈ Finset.range (e 1 + 1),
            PowerSeries.X ^ (e 0 + e 2) * qPochhammerX (e 1) *
              seriesFCoeff (e 0) (e 1) (e 2) *
              (PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m))) +
          (if 0 < e 2 then
            ∑ m ∈ Finset.range (e 1 + 1),
              PowerSeries.X ^ (2 * e 0 + e 1 + 2 * (e 2 - 1) + 1) * qPochhammerX (e 1) *
                seriesFCoeff (e 0) (e 1) (e 2 - 1) *
                (PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m))
          else 0) := by
      have hcongr :
          (∑ m ∈ Finset.range (e 1 + 1), zCoeff e (seriesFLevelOneTerm m)) =
            ∑ m ∈ Finset.range (e 1 + 1),
              (PowerSeries.X ^ (e 0 + e 2) * qPochhammerX (e 1) *
                  seriesFCoeff (e 0) (e 1) (e 2) *
                  (PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m)) +
                if 0 < e 2 then
                  PowerSeries.X ^ (2 * e 0 + e 1 + 2 * (e 2 - 1) + 1) * qPochhammerX (e 1) *
                    seriesFCoeff (e 0) (e 1) (e 2 - 1) *
                    (PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m))
                else 0) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmle : m ≤ e 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [zCoeff_seriesFLevelOneTerm, ite_eq_left hmle, seriesFLevelOneTerm_part1 hmle]
        congr 1
        split_ifs with h3
        · exact seriesFLevelOneTerm_part2 hmle h3
        · rfl
      rw [hcongr, Finset.sum_add_distrib]
      congr 1
      split_ifs <;> simp
    rw [hsum_terms, zCoeff_levelOneCand001]
    have heuler :
        (∑ m ∈ Finset.range (e 1 + 1), PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m)) =
          qPochhammerXInv (e 1) := by
      have href :
          (∑ m ∈ Finset.range (e 1 + 1), PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m)) =
            ∑ m ∈ Finset.range (e 1 + 1), PowerSeries.X ^ m * qPochhammerXInv m := by
        simpa using Finset.sum_range_reflect
          (fun m ↦ PowerSeries.X ^ m * qPochhammerXInv m) (e 1 + 1)
      rw [href, euler_sum_qPochhammerXInv]
    have hcancel (a : ℕ) (g : PowerSeries ℤ) :
        (∑ m ∈ Finset.range (e 1 + 1), PowerSeries.X ^ a * qPochhammerX (e 1) * g *
            (PowerSeries.X ^ (e 1 - m) * qPochhammerXInv (e 1 - m))) =
          PowerSeries.X ^ a * g := by
      rw [← Finset.mul_sum, heuler]
      calc PowerSeries.X ^ a * qPochhammerX (e 1) * g * qPochhammerXInv (e 1)
          = PowerSeries.X ^ a * (qPochhammerX (e 1) * qPochhammerXInv (e 1)) * g := by ring
        _ = PowerSeries.X ^ a * g := by rw [qPochhammerX_mul_qPochhammerXInv, mul_one]
    rw [hcancel (e 0 + e 2) (seriesFCoeff (e 0) (e 1) (e 2))]
    congr 1
    by_cases h3 : 0 < e 2
    · rw [ite_eq_left h3, ite_eq_left h3,
        hcancel (2 * e 0 + e 1 + 2 * (e 2 - 1) + 1) (seriesFCoeff (e 0) (e 1) (e 2 - 1))]
    · rw [ite_eq_right h3, ite_eq_right h3]
  · have hd_lt : d < e 1 := by omega
    rw [zCoeff_levelOneCand001, map_add]
    have hL1 : PowerSeries.coeff d (PowerSeries.X ^ (e 0 + e 2) *
        seriesFCoeff (e 0) (e 1) (e 2)) = 0 := by
      rw [seriesFCoeff_def, mul_assoc, mul_assoc, ← mul_assoc (PowerSeries.X ^ (e 0 + e 2)),
        ← pow_add]
      have hle := add_le_seriesFQExp (e 0) (e 1) (e 2)
      exact coeff_eq_zero_of_X_pow_lt (by omega)
    have hL2 : PowerSeries.coeff d (if 0 < e 2 then
        PowerSeries.X ^ (2 * e 0 + e 1 + 2 * (e 2 - 1) + 1) *
          seriesFCoeff (e 0) (e 1) (e 2 - 1) else 0) = 0 := by
      split_ifs
      · exact coeff_eq_zero_of_X_pow_lt (by omega)
      · simp
    rw [hL1, hL2, add_zero]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ e 1 := by
      simp only [Finset.mem_range] at hm; omega
    rw [zCoeff_seriesFLevelOneTerm, ite_eq_left hm_le, map_add]
    have hR1 : PowerSeries.coeff d
        (PowerSeries.X ^ ((m + 1).choose 2 + (m + 1) * (e 0 + (e 1 - m) + e 2)) *
          seriesFCoeff (e 0) (e 1 - m) (e 2)) = 0 := by
      rw [seriesFCoeff_def, mul_assoc, mul_assoc, ← mul_assoc (PowerSeries.X ^ _), ← pow_add]
      have hm1 := le_choose_two_succ m
      have hle := add_le_seriesFQExp (e 0) (e 1 - m) (e 2)
      exact coeff_eq_zero_of_X_pow_lt (by omega)
    have hR2 : PowerSeries.coeff d (if 0 < e 2 then
        PowerSeries.X ^
            ((m + 1).choose 2 + (m + 1) + (m + 2) * (e 0 + (e 1 - m) + (e 2 - 1))) *
          seriesFCoeff (e 0) (e 1 - m) (e 2 - 1) else 0) = 0 := by
      split_ifs
      · rw [seriesFCoeff_def, mul_assoc, mul_assoc, ← mul_assoc (PowerSeries.X ^ _), ← pow_add]
        have hle := add_le_seriesFQExp (e 0) (e 1 - m) (e 2 - 1)
        exact coeff_eq_zero_of_X_pow_lt (by omega)
      · simp
    rw [hR1, hR2, add_zero]

/-! ### Level-one recurrences (Equations (5.1)–(5.3)) -/

/-- Third level-one recurrence: $\chi_{0,1,0} = \chi^+_{1,0,0}$. -/
theorem levelOneCand010_rel : levelOneCand010 = shiftQ levelOneCand100 := rfl

private lemma seriesFLevelOneTerm_zero :
    seriesFLevelOneTerm 0 =
      levelOneCand010 + PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010 := by
  rw [seriesFLevelOneTerm_def, levelOneCand010_def]
  have hch : Nat.choose 1 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [zero_add, hch, pow_zero, map_one, mul_one, pow_one, one_mul]
  have h1 : shiftZ (fun _ ↦ 1) seriesF = shiftQ seriesF := by rw [shiftQ_def]
  have hfun : (fun _ : Fin 3 ↦ (2 : ℕ)) = (fun _ ↦ 1) + (fun _ ↦ 1) := by funext i; rfl
  have h2 : shiftZ (fun _ ↦ 2) seriesF = shiftQ (shiftQ seriesF) := by
    rw [shiftQ_def, shiftZ_shiftZ, hfun]
  rw [h1, h2]
  ring

private lemma C_zVar_one_mul_X_mul_shiftQ_seriesFLevelOneTerm (m : ℕ) :
    PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ (seriesFLevelOneTerm m) =
      seriesFLevelOneTerm (m + 1) := by
  rw [seriesFLevelOneTerm_def, seriesFLevelOneTerm_def]
  have hs1 : shiftQ (PowerSeries.X ^ (m + 1).choose 2) = PowerSeries.X ^ (m + 1).choose 2 := by
    rw [map_pow, shiftQ_def, shiftZ_X]
  have hs2 : shiftQ (PowerSeries.C (zVar 1 ^ m)) =
      PowerSeries.C (zVar 1 ^ m) * PowerSeries.X ^ m := by
    rw [map_pow, map_pow, shiftQ_def, shiftZ_C_zVar, mul_pow, ← pow_mul, one_mul]
  have hfun1 : (fun _ : Fin 3 ↦ 1) + (fun _ : Fin 3 ↦ m + 1) = fun _ : Fin 3 ↦ m + 2 := by
    funext i; simp only [Pi.add_apply]; omega
  have hs3 : shiftQ (shiftZ (fun _ ↦ m + 1) seriesF) = shiftZ (fun _ ↦ m + 2) seriesF := by
    rw [shiftQ_def, shiftZ_shiftZ, hfun1]
  have hfun2 : (fun _ : Fin 3 ↦ 1) + (fun _ : Fin 3 ↦ m + 2) = fun _ : Fin 3 ↦ m + 3 := by
    funext i; simp only [Pi.add_apply]; omega
  have hs4 : shiftQ (PowerSeries.X ^ (m + 1) * PowerSeries.C (zVar 2) *
      shiftZ (fun _ ↦ m + 2) seriesF) =
      PowerSeries.X ^ (m + 2) * PowerSeries.C (zVar 2) * shiftZ (fun _ ↦ m + 3) seriesF := by
    rw [map_mul, map_mul, map_pow, shiftQ_def, shiftZ_X, shiftZ_C_zVar, shiftZ_shiftZ, hfun2]
    ring
  rw [map_mul, map_mul, map_add, hs1, hs2, hs3, hs4]
  have hchoose : (m + 1 + 1).choose 2 = (m + 1).choose 2 + m + 1 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hz : (PowerSeries.C (zVar 1) * PowerSeries.C (zVar 1 ^ m) :
      PowerSeries (MvPolynomial (Fin 3) ℤ)) = PowerSeries.C (zVar 1 ^ (m + 1)) := by
    rw [← map_mul, pow_succ']
  rw [hchoose, ← hz]
  calc
    PowerSeries.C (zVar 1) * PowerSeries.X *
        (PowerSeries.X ^ (m + 1).choose 2 * (PowerSeries.C (zVar 1 ^ m) * PowerSeries.X ^ m) *
          (shiftZ (fun _ ↦ m + 2) seriesF +
            PowerSeries.X ^ (m + 2) * PowerSeries.C (zVar 2) * shiftZ (fun _ ↦ m + 3) seriesF))
      = (PowerSeries.X ^ (m + 1).choose 2 * PowerSeries.X ^ m * PowerSeries.X ^ 1) *
          (PowerSeries.C (zVar 1) * PowerSeries.C (zVar 1 ^ m)) *
          (shiftZ (fun _ ↦ m + 2) seriesF +
            PowerSeries.X ^ (m + 2) * PowerSeries.C (zVar 2) *
              shiftZ (fun _ ↦ m + 3) seriesF) := by
        rw [pow_one]; ring
    _ = PowerSeries.X ^ ((m + 1).choose 2 + m + 1) *
          (PowerSeries.C (zVar 1) * PowerSeries.C (zVar 1 ^ m)) *
          (shiftZ (fun _ ↦ m + 2) seriesF +
            PowerSeries.X ^ (m + 2) * PowerSeries.C (zVar 2) *
              shiftZ (fun _ ↦ m + 3) seriesF) := by
        rw [← pow_add, ← pow_add]

private lemma coeff_shiftQ_congr {f g : PowerSeries (MvPolynomial (Fin 3) ℤ)} {D : ℕ}
    (h : ∀ d ≤ D, PowerSeries.coeff d f = PowerSeries.coeff d g) :
    PowerSeries.coeff D (shiftQ f) = PowerSeries.coeff D (shiftQ g) := by
  rw [shiftQ_def, coeff_shiftZ, coeff_shiftZ]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [h d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]

private lemma coeff_X_mul_congr {f g : PowerSeries (MvPolynomial (Fin 3) ℤ)} {D : ℕ}
    (h : ∀ d ≤ D, PowerSeries.coeff d f = PowerSeries.coeff d g) :
    PowerSeries.coeff D (PowerSeries.X * f) = PowerSeries.coeff D (PowerSeries.X * g) := by
  rcases D with _ | D
  · simp
  · simp [h D (Nat.le_succ D)]

/-- Second level-one recurrence:
$\chi_{0,0,1} - \chi_{0,1,0} = q z_2 \chi^+_{0,0,1} + q z_3 \chi^+_{0,1,0}$. -/
theorem levelOneCand001_sub_010 :
    levelOneCand001 - levelOneCand010 =
      PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ levelOneCand001 +
        PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010 := by
  rw [sub_eq_iff_eq_add, levelOneCand001_eq_sum]
  refine PowerSeries.ext fun D ↦ ?_
  let S : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
    ∑ m ∈ Finset.range (D + 2), seriesFLevelOneTerm m
  have hagree : ∀ d ≤ D, PowerSeries.coeff d seriesFLevelOneSum = PowerSeries.coeff d S := by
    intro d hd
    rw [coeff_seriesFLevelOneSum_eq_sum d (D + 2) (by omega), map_sum]
  have hshift :
      PowerSeries.coeff D (PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ seriesFLevelOneSum) =
        PowerSeries.coeff D (PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ S) := by
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    congr 1
    exact coeff_X_mul_congr fun d hd ↦ coeff_shiftQ_congr fun k hk ↦ hagree k (le_trans hk hd)
  have hrhs :
      PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ seriesFLevelOneSum +
          PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010 +
          levelOneCand010 =
        (levelOneCand010 + PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010) +
          PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ seriesFLevelOneSum := by ring
  rw [hrhs, ← seriesFLevelOneTerm_zero, map_add, hshift]
  have hS :
      PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ S =
        ∑ m ∈ Finset.range (D + 2), seriesFLevelOneTerm (m + 1) := by
    simp only [S, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ C_zVar_one_mul_X_mul_shiftQ_seriesFLevelOneTerm m
  rw [hS, ← map_add, add_comm (seriesFLevelOneTerm 0),
    ← Finset.sum_range_succ' seriesFLevelOneTerm (D + 2), Finset.sum_range_succ, map_add,
    coeff_seriesFLevelOneTerm_eq_zero_of_lt (by omega), add_zero, hagree D le_rfl]

/-! ### First level-one recurrence -/

private lemma seriesFQExp_n1_pred (k n₂ n₃ : ℕ) :
    2 * (k + 1) + n₂ - 1 + seriesFQExp k n₂ n₃ = seriesFQExp (k + 1) n₂ n₃ := by
  have h : 2 * (k + 1) + n₂ - 1 = 2 * k + 1 + n₂ := by omega
  rw [h]; simp only [seriesFQExp_def]; ring

private lemma seriesFQExp_n3_pred (n₁ n₂ k : ℕ) :
    n₂ + 2 * (k + 1) - 1 + seriesFQExp n₁ n₂ k = seriesFQExp n₁ n₂ (k + 1) := by
  have h : n₂ + 2 * (k + 1) - 1 = n₂ + 2 * k + 1 := by omega
  rw [h]; simp only [seriesFQExp_def]; ring

private lemma seriesFQExp_n1_n3_pred (k₁ n₂ k₃ : ℕ) :
    2 * (k₁ + 1) + 2 * n₂ + 2 * (k₃ + 1) - 2 + seriesFQExp k₁ n₂ k₃ =
      seriesFQExp (k₁ + 1) n₂ (k₃ + 1) := by
  have h : 2 * (k₁ + 1) + 2 * n₂ + 2 * (k₃ + 1) - 2 = 2 * k₁ + 2 * n₂ + 2 * k₃ + 2 := by omega
  rw [h]; simp only [seriesFQExp_def]; ring

private lemma seriesFCoeff_n1_pred {n₁ n₂ n₃ : ℕ} (h₁ : 0 < n₁) :
    PowerSeries.X ^ (2 * n₁ + n₂ - 1) * seriesFCoeff (n₁ - 1) n₂ n₃ =
      (1 - PowerSeries.X ^ (2 * n₁)) * oneAddXPowInv (n₁ + n₃) (Nat.add_pos_left h₁ n₃) *
        seriesFCoeff n₁ n₂ n₃ := by
  obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by omega⟩
  have hrel := q2Binom_rel1 (n₁ := k + 1) (n₃ := n₃) h₁
  simp only [Nat.add_sub_cancel] at hrel ⊢
  have hq : qPochhammerXInv (k + n₃) = qPochhammerXInv (k + 1 + n₃) *
      (qPochhammerX (k + 1 + n₃) * qPochhammerXInv (k + n₃)) := by
    rw [← mul_assoc, qPochhammerXInv_mul_qPochhammerX, one_mul]
  rw [seriesFCoeff_def, seriesFCoeff_def, hq]
  calc
    PowerSeries.X ^ (2 * (k + 1) + n₂ - 1) *
        (PowerSeries.X ^ seriesFQExp k n₂ n₃ * qPochhammerXInv n₂ *
          (qPochhammerXInv (k + 1 + n₃) *
            (qPochhammerX (k + 1 + n₃) * qPochhammerXInv (k + n₃))) *
          q2Binom (k + n₃ : ℕ) (k : ℕ))
      = PowerSeries.X ^ (2 * (k + 1) + n₂ - 1 + seriesFQExp k n₂ n₃) * qPochhammerXInv n₂ *
          qPochhammerXInv (k + 1 + n₃) *
          (qPochhammerX (k + 1 + n₃) * qPochhammerXInv (k + n₃) *
            q2Binom (k + n₃ : ℕ) (k : ℕ)) := by
        rw [pow_add]; ring
    _ = (1 - PowerSeries.X ^ (2 * (k + 1))) *
          oneAddXPowInv (k + 1 + n₃) (Nat.add_pos_left h₁ n₃) *
          (PowerSeries.X ^ seriesFQExp (k + 1) n₂ n₃ * qPochhammerXInv n₂ *
            qPochhammerXInv (k + 1 + n₃) * q2Binom (k + 1 + n₃ : ℕ) (k + 1 : ℕ)) := by
        rw [seriesFQExp_n1_pred, show k + 1 + n₃ - 1 = k + n₃ by omega] at *; rw [hrel]; ring

private lemma seriesFCoeff_n3_pred {n₁ n₂ n₃ : ℕ} (h₃ : 0 < n₃) :
    PowerSeries.X ^ (n₂ + 2 * n₃ - 1) * seriesFCoeff n₁ n₂ (n₃ - 1) =
      (1 - PowerSeries.X ^ (2 * n₃)) * oneAddXPowInv (n₁ + n₃) (Nat.add_pos_right n₁ h₃) *
        seriesFCoeff n₁ n₂ n₃ := by
  obtain ⟨k, rfl⟩ : ∃ k, n₃ = k + 1 := ⟨n₃ - 1, by omega⟩
  have hrel := q2Binom_rel2 (n₁ := n₁) (n₃ := k + 1) h₃
  rw [show n₁ + (k + 1) - 1 = n₁ + k by omega] at hrel
  rw [Nat.add_sub_cancel, seriesFCoeff_def, seriesFCoeff_def]
  have hq : qPochhammerXInv (n₁ + k) = qPochhammerXInv (n₁ + (k + 1)) *
      (qPochhammerX (n₁ + (k + 1)) * qPochhammerXInv (n₁ + k)) := by
    rw [← mul_assoc, qPochhammerXInv_mul_qPochhammerX, one_mul]
  rw [hq]
  calc
    PowerSeries.X ^ (n₂ + 2 * (k + 1) - 1) *
        (PowerSeries.X ^ seriesFQExp n₁ n₂ k * qPochhammerXInv n₂ *
          (qPochhammerXInv (n₁ + (k + 1)) *
            (qPochhammerX (n₁ + (k + 1)) * qPochhammerXInv (n₁ + k))) *
          q2Binom (n₁ + k : ℕ) (n₁ : ℕ))
      = PowerSeries.X ^ (n₂ + 2 * (k + 1) - 1 + seriesFQExp n₁ n₂ k) * qPochhammerXInv n₂ *
          qPochhammerXInv (n₁ + (k + 1)) *
          (qPochhammerX (n₁ + (k + 1)) * qPochhammerXInv (n₁ + k) *
            q2Binom (n₁ + k : ℕ) (n₁ : ℕ)) := by
        rw [pow_add]; ring
    _ = (1 - PowerSeries.X ^ (2 * (k + 1))) *
          oneAddXPowInv (n₁ + (k + 1)) (Nat.add_pos_right n₁ h₃) *
          (PowerSeries.X ^ seriesFQExp n₁ n₂ (k + 1) * qPochhammerXInv n₂ *
            qPochhammerXInv (n₁ + (k + 1)) * q2Binom (n₁ + (k + 1) : ℕ) (n₁ : ℕ)) := by
        rw [seriesFQExp_n3_pred, hrel]; ring

private lemma seriesFCoeff_n1_n3_pred {n₁ n₂ n₃ : ℕ} (h₁ : 0 < n₁) (h₃ : 0 < n₃) :
    (1 + PowerSeries.X ^ (n₁ + n₃ - 1)) * PowerSeries.X ^ (2 * n₁ + 2 * n₂ + 2 * n₃ - 2) *
        seriesFCoeff (n₁ - 1) n₂ (n₃ - 1) =
      (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) *
        oneAddXPowInv (n₁ + n₃) (Nat.add_pos_left h₁ n₃) * seriesFCoeff n₁ n₂ n₃ := by
  obtain ⟨k₁, rfl⟩ : ∃ k₁, n₁ = k₁ + 1 := ⟨n₁ - 1, by omega⟩
  obtain ⟨k₃, rfl⟩ : ∃ k₃, n₃ = k₃ + 1 := ⟨n₃ - 1, by omega⟩
  have hrel := q2Binom_rel3 (n₁ := k₁ + 1) (n₃ := k₃ + 1) h₁ h₃
  rw [show k₁ + 1 + (k₃ + 1) - 2 = k₁ + k₃ by omega, Nat.add_sub_cancel] at hrel
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, seriesFCoeff_def, seriesFCoeff_def]
  have hq : qPochhammerXInv (k₁ + k₃) = qPochhammerXInv (k₁ + 1 + (k₃ + 1)) *
      (qPochhammerX (k₁ + 1 + (k₃ + 1)) * qPochhammerXInv (k₁ + k₃)) := by
    rw [← mul_assoc, qPochhammerXInv_mul_qPochhammerX, one_mul]
  rw [hq]
  calc
    (1 + PowerSeries.X ^ (k₁ + 1 + (k₃ + 1) - 1)) *
        PowerSeries.X ^ (2 * (k₁ + 1) + 2 * n₂ + 2 * (k₃ + 1) - 2) *
        (PowerSeries.X ^ seriesFQExp k₁ n₂ k₃ * qPochhammerXInv n₂ *
          (qPochhammerXInv (k₁ + 1 + (k₃ + 1)) *
            (qPochhammerX (k₁ + 1 + (k₃ + 1)) * qPochhammerXInv (k₁ + k₃))) *
          q2Binom (k₁ + k₃ : ℕ) (k₁ : ℕ))
      = PowerSeries.X ^ (2 * (k₁ + 1) + 2 * n₂ + 2 * (k₃ + 1) - 2 + seriesFQExp k₁ n₂ k₃) *
          qPochhammerXInv n₂ * qPochhammerXInv (k₁ + 1 + (k₃ + 1)) *
          ((1 + PowerSeries.X ^ (k₁ + 1 + (k₃ + 1) - 1)) *
            qPochhammerX (k₁ + 1 + (k₃ + 1)) * qPochhammerXInv (k₁ + k₃) *
            q2Binom (k₁ + k₃ : ℕ) (k₁ : ℕ)) := by
        rw [pow_add]; ring
    _ = (1 - PowerSeries.X ^ (2 * (k₁ + 1))) * (1 - PowerSeries.X ^ (2 * (k₃ + 1))) *
          oneAddXPowInv (k₁ + 1 + (k₃ + 1)) (Nat.add_pos_left h₁ (k₃ + 1)) *
          (PowerSeries.X ^ seriesFQExp (k₁ + 1) n₂ (k₃ + 1) * qPochhammerXInv n₂ *
            qPochhammerXInv (k₁ + 1 + (k₃ + 1)) *
            q2Binom (k₁ + 1 + (k₃ + 1) : ℕ) (k₁ + 1 : ℕ)) := by
        rw [seriesFQExp_n1_n3_pred, hrel]; ring

private lemma one_add_levelOneShift101 :
    (fun _ : Fin 3 ↦ 1) + levelOneShift101 = levelOneShift212 := by
  ext i; fin_cases i <;> rfl

private lemma one_add_levelOneShift212 :
    (fun _ : Fin 3 ↦ 1) + levelOneShift212 =
      fun i : Fin 3 ↦ match i with | 0 => 3 | 1 => 2 | 2 => 3 := by
  ext i; fin_cases i <;> rfl

private lemma one_add_one_fun :
    (fun _ : Fin 3 ↦ (1 : ℕ)) + (fun _ : Fin 3 ↦ 1) = fun _ ↦ 2 := by
  ext i; rfl

private lemma shiftQ_C_zVar2_mul_X_mul_shiftZ :
    shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF) =
      PowerSeries.C (zVar 2) * (PowerSeries.X ^ 2 *
        shiftZ ((fun _ : Fin 3 ↦ 1) + levelOneShift212) seriesF) := by
  rw [map_mul, map_mul, shiftQ_def, shiftZ_C_zVar, shiftZ_X, shiftZ_shiftZ, pow_one, pow_two]
  ring

private lemma zCoeff_lvl1_z2_part1 (e : Fin 3 →₀ ℕ) :
    zCoeff e (PowerSeries.C (zVar 1) * PowerSeries.X *
        shiftQ (shiftZ levelOneShift101 seriesF)) =
      PowerSeries.X ^ (e 0 + e 2) * (1 - PowerSeries.X ^ e 1) *
        seriesFCoeff (e 0) (e 1) (e 2) := by
  rw [mul_assoc, zCoeff_C_zVar_mul]
  by_cases h₂ : 0 < e 1
  · rw [ite_eq_left h₂, zCoeff_X_mul, shiftQ_def, shiftZ_shiftZ, one_add_levelOneShift101,
      zCoeff_shiftZ_seriesF]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero,
      show (1 : Fin 3) ≠ 2 by decide, levelOneShift212_zero, levelOneShift212_one,
      levelOneShift212_two, one_mul, ← mul_assoc]
    have hexp : 2 * e 0 + (e 1 - 1) + 2 * e 2 + 1 = (e 0 + e 2) + (e 0 + e 1 + e 2) := by omega
    rw [← pow_succ', hexp, pow_add, mul_assoc, seriesFCoeff_sub_one_ratio h₂]
    ring
  · have hz : e 1 = 0 := by omega
    rw [ite_eq_right h₂, hz]; simp

private lemma zCoeff_lvl1_z1_part1 (e : Fin 3 →₀ ℕ) (hm : 0 < e 0 + e 2) :
    zCoeff e (PowerSeries.C (zVar 0) * PowerSeries.X *
        shiftQ (shiftZ levelOneShift101 seriesF)) =
      PowerSeries.X ^ (2 * e 2) * (1 - PowerSeries.X ^ (2 * e 0)) *
        oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) := by
  rw [mul_assoc, zCoeff_C_zVar_mul]
  by_cases h₁ : 0 < e 0
  · rw [ite_eq_left h₁, zCoeff_X_mul, shiftQ_def, shiftZ_shiftZ, one_add_levelOneShift101,
      zCoeff_shiftZ_seriesF]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, tsub_zero, show (0 : Fin 3) ≠ 2 by decide,
      levelOneShift212_zero, levelOneShift212_one, levelOneShift212_two, one_mul, ← mul_assoc]
    have hexp : 2 * (e 0 - 1) + e 1 + 2 * e 2 + 1 = 2 * e 2 + (2 * e 0 + e 1 - 1) := by omega
    rw [← pow_succ', hexp, pow_add, mul_assoc, seriesFCoeff_n1_pred h₁]
    ring
  · have hz : e 0 = 0 := by omega
    have hzero : (1 - PowerSeries.X ^ (2 * e 0) : PowerSeries ℤ) = 0 := by simp [hz]
    rw [ite_eq_right h₁, hzero]
    ring

private lemma zCoeff_lvl1_z2_part2 (e : Fin 3 →₀ ℕ) (hm : 0 < e 0 + e 2) :
    zCoeff e (PowerSeries.C (zVar 1) * PowerSeries.X *
        shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF)) =
      PowerSeries.X ^ (2 * e 0) * (1 - PowerSeries.X ^ e 1) * (1 - PowerSeries.X ^ (2 * e 2)) *
        oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) := by
  rw [mul_assoc, zCoeff_C_zVar_mul]
  by_cases h₂ : 0 < e 1
  · rw [ite_eq_left h₂, zCoeff_X_mul, shiftQ_C_zVar2_mul_X_mul_shiftZ, zCoeff_C_zVar_mul]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
      show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, tsub_zero]
    by_cases h₃ : 0 < e 2
    · rw [ite_eq_left h₃, zCoeff_X_pow_mul, one_add_levelOneShift212, zCoeff_shiftZ_seriesF]
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ← mul_assoc, ← pow_add]
      have hexp : 2 + (3 * e 0 + 2 * (e 1 - 1) + 3 * (e 2 - 1)) + 1 =
          2 * e 0 + (e 1 + 2 * e 2 - 1) + (e 0 + e 1 + (e 2 - 1)) := by omega
      rw [← pow_succ', hexp, pow_add, mul_assoc, seriesFCoeff_sub_one_ratio h₂]
      calc PowerSeries.X ^ (2 * e 0 + (e 1 + 2 * e 2 - 1)) *
            ((1 - PowerSeries.X ^ e 1) * seriesFCoeff (e 0) (e 1) (e 2 - 1))
          = (1 - PowerSeries.X ^ e 1) * PowerSeries.X ^ (2 * e 0) *
              (PowerSeries.X ^ (e 1 + 2 * e 2 - 1) * seriesFCoeff (e 0) (e 1) (e 2 - 1)) := by
            rw [pow_add]; ring
        _ = PowerSeries.X ^ (2 * e 0) * (1 - PowerSeries.X ^ e 1) *
              (1 - PowerSeries.X ^ (2 * e 2)) * oneAddXPowInv (e 0 + e 2) hm *
              seriesFCoeff (e 0) (e 1) (e 2) := by
            rw [seriesFCoeff_n3_pred h₃]; ring
    · have hz : e 2 = 0 := by omega
      have hzero : (1 - PowerSeries.X ^ (2 * e 2) : PowerSeries ℤ) = 0 := by simp [hz]
      rw [ite_eq_right h₃, mul_zero, hzero]
      ring
  · have hz : e 1 = 0 := by omega
    rw [ite_eq_right h₂, hz]; simp

private lemma zCoeff_lvl1_z3 (e : Fin 3 →₀ ℕ) (hm : 0 < e 0 + e 2) :
    zCoeff e (PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010) =
      PowerSeries.X ^ (2 * e 0 + e 1) * (1 - PowerSeries.X ^ (2 * e 2)) *
        oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) := by
  rw [mul_assoc, zCoeff_C_zVar_mul]
  by_cases h₃ : 0 < e 2
  · rw [ite_eq_left h₃, zCoeff_X_mul, levelOneCand010_def, shiftQ_def, shiftZ_shiftZ,
      one_add_one_fun, zCoeff_shiftZ_seriesF]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
      show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero,
      show (2 : Fin 3) ≠ 1 by decide, ← mul_assoc]
    have hexp : 2 * e 0 + 2 * e 1 + 2 * (e 2 - 1) + 1 =
        (2 * e 0 + e 1) + (e 1 + 2 * e 2 - 1) := by omega
    rw [← pow_succ', hexp, pow_add, mul_assoc, seriesFCoeff_n3_pred h₃]
    ring
  · have hz : e 2 = 0 := by omega
    have hzero : (1 - PowerSeries.X ^ (2 * e 2) : PowerSeries ℤ) = 0 := by simp [hz]
    rw [ite_eq_right h₃, hzero]
    ring

private lemma zCoeff_lvl1_z1_part2_add_z1z3 (e : Fin 3 →₀ ℕ) (hm : 0 < e 0 + e 2) :
    zCoeff e (PowerSeries.C (zVar 0) * PowerSeries.X *
        shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF)) +
      zCoeff e (PowerSeries.C (zVar 2) * PowerSeries.X * (PowerSeries.C (zVar 0) * PowerSeries.X) *
        shiftQ levelOneCand010) =
      (1 - PowerSeries.X ^ (2 * e 0)) * (1 - PowerSeries.X ^ (2 * e 2)) *
        oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) := by
  have hterm1 :
      zCoeff e (PowerSeries.C (zVar 0) * PowerSeries.X *
          shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF)) =
        if 0 < e 0 ∧ 0 < e 2 then
          PowerSeries.X ^ (3 * e 0 + 2 * e 1 + 3 * e 2 - 3) *
            seriesFCoeff (e 0 - 1) (e 1) (e 2 - 1)
        else 0 := by
    rw [mul_assoc, zCoeff_C_zVar_mul]
    by_cases h₁ : 0 < e 0
    · rw [ite_eq_left h₁, zCoeff_X_mul, shiftQ_C_zVar2_mul_X_mul_shiftZ, zCoeff_C_zVar_mul]
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
        show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, tsub_zero]
      by_cases h₃ : 0 < e 2
      · rw [ite_eq_left h₃, ite_eq_left ⟨h₁, h₃⟩, zCoeff_X_pow_mul, one_add_levelOneShift212,
          zCoeff_shiftZ_seriesF]
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, ← mul_assoc, ← pow_add]
        have hexp : 2 + (3 * (e 0 - 1) + 2 * e 1 + 3 * (e 2 - 1)) + 1 =
            3 * e 0 + 2 * e 1 + 3 * e 2 - 3 := by omega
        rw [← pow_succ', hexp]
      · rw [ite_eq_right h₃, mul_zero, ite_eq_right (by omega)]
    · rw [ite_eq_right h₁, ite_eq_right (by omega)]
  have hterm2 :
      zCoeff e (PowerSeries.C (zVar 2) * PowerSeries.X * (PowerSeries.C (zVar 0) * PowerSeries.X) *
          shiftQ levelOneCand010) =
        if 0 < e 0 ∧ 0 < e 2 then
          PowerSeries.X ^ (2 * e 0 + 2 * e 1 + 2 * e 2 - 2) *
            seriesFCoeff (e 0 - 1) (e 1) (e 2 - 1)
        else 0 := by
    have hrw2 :
        PowerSeries.C (zVar 2) * PowerSeries.X * (PowerSeries.C (zVar 0) * PowerSeries.X) *
            shiftQ levelOneCand010 =
          PowerSeries.C (zVar 2) * (PowerSeries.X * (PowerSeries.C (zVar 0) *
            (PowerSeries.X * shiftQ levelOneCand010))) := by
      ring
    rw [hrw2, zCoeff_C_zVar_mul]
    by_cases h₃ : 0 < e 2
    · rw [ite_eq_left h₃, zCoeff_X_mul, zCoeff_C_zVar_mul]
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, tsub_zero]
      by_cases h₁ : 0 < e 0
      · rw [ite_eq_left h₁, ite_eq_left ⟨h₁, h₃⟩, zCoeff_X_mul, levelOneCand010_def,
          shiftQ_def, shiftZ_shiftZ, one_add_one_fun, zCoeff_shiftZ_seriesF]
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
          show (0 : Fin 3) ≠ 1 by decide, tsub_zero, show (2 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, ← mul_assoc]
        have hexp : 2 * (e 0 - 1) + 2 * e 1 + 2 * (e 2 - 1) + 1 + 1 =
            2 * e 0 + 2 * e 1 + 2 * e 2 - 2 := by omega
        rw [mul_assoc PowerSeries.X PowerSeries.X, ← pow_succ', ← pow_succ', hexp]
      · rw [ite_eq_right h₁, mul_zero, ite_eq_right (by omega)]
    · rw [ite_eq_right h₃, ite_eq_right (by omega)]
  rw [hterm1, hterm2]
  split_ifs with h₁₃
  · have hexp : 3 * e 0 + 2 * e 1 + 3 * e 2 - 3 =
        (e 0 + e 2 - 1) + (2 * e 0 + 2 * e 1 + 2 * e 2 - 2) := by omega
    calc
      PowerSeries.X ^ (3 * e 0 + 2 * e 1 + 3 * e 2 - 3) * seriesFCoeff (e 0 - 1) (e 1) (e 2 - 1) +
          PowerSeries.X ^ (2 * e 0 + 2 * e 1 + 2 * e 2 - 2) *
            seriesFCoeff (e 0 - 1) (e 1) (e 2 - 1)
        = (1 + PowerSeries.X ^ (e 0 + e 2 - 1)) *
            PowerSeries.X ^ (2 * e 0 + 2 * e 1 + 2 * e 2 - 2) *
            seriesFCoeff (e 0 - 1) (e 1) (e 2 - 1) := by
          rw [hexp, pow_add]; ring
      _ = (1 - PowerSeries.X ^ (2 * e 0)) * (1 - PowerSeries.X ^ (2 * e 2)) *
            oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) :=
          seriesFCoeff_n1_n3_pred h₁₃.1 h₁₃.2
  · rw [add_zero]
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · simp [h0]
    · have h2 : e 2 = 0 := by omega
      simp [h2]

private lemma levelOne_num_id (n₁ n₂ n₃ : ℕ) :
    (PowerSeries.X ^ (2 * n₃) : PowerSeries ℤ) * (1 - PowerSeries.X ^ (2 * n₁)) +
      PowerSeries.X ^ (2 * n₁) * (1 - PowerSeries.X ^ n₂) * (1 - PowerSeries.X ^ (2 * n₃)) +
      (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) +
      PowerSeries.X ^ (2 * n₁ + n₂) * (1 - PowerSeries.X ^ (2 * n₃)) =
      (1 + PowerSeries.X ^ (n₁ + n₃)) * (1 - PowerSeries.X ^ (n₁ + n₃)) := by
  have hsq : (PowerSeries.X ^ (2 * n₁) : PowerSeries ℤ) * PowerSeries.X ^ (2 * n₃) =
      PowerSeries.X ^ (n₁ + n₃) * PowerSeries.X ^ (n₁ + n₃) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow : (PowerSeries.X ^ (2 * n₁ + n₂) : PowerSeries ℤ) =
      PowerSeries.X ^ (2 * n₁) * PowerSeries.X ^ n₂ := pow_add _ _ _
  rw [hpow]
  calc
    (PowerSeries.X ^ (2 * n₃) : PowerSeries ℤ) * (1 - PowerSeries.X ^ (2 * n₁)) +
        PowerSeries.X ^ (2 * n₁) * (1 - PowerSeries.X ^ n₂) * (1 - PowerSeries.X ^ (2 * n₃)) +
        (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) +
        PowerSeries.X ^ (2 * n₁) * PowerSeries.X ^ n₂ * (1 - PowerSeries.X ^ (2 * n₃))
      = 1 - PowerSeries.X ^ (2 * n₁) * PowerSeries.X ^ (2 * n₃) := by ring
    _ = 1 - PowerSeries.X ^ (n₁ + n₃) * PowerSeries.X ^ (n₁ + n₃) := by rw [hsq]
    _ = (1 + PowerSeries.X ^ (n₁ + n₃)) * (1 - PowerSeries.X ^ (n₁ + n₃)) := by ring

/-- First level-one recurrence:
$\chi_{1,0,0} - \chi_{0,1,0} = q (z_2 + z_1) \chi^+_{0,0,1} + q z_3 (1 + z_1 q) \chi^+_{0,1,0}$. -/
theorem levelOneCand100_sub_010 :
    levelOneCand100 - levelOneCand010 =
      (PowerSeries.C (zVar 1 + zVar 0) * PowerSeries.X) * shiftQ levelOneCand001 +
        (PowerSeries.C (zVar 2) * PowerSeries.X *
            (1 + PowerSeries.C (zVar 0) * PowerSeries.X)) *
          shiftQ levelOneCand010 := by
  refine ext_zCoeff fun e ↦ ?_
  have hLHS :
      zCoeff e (levelOneCand100 - levelOneCand010) =
        (1 - PowerSeries.X ^ (e 0 + e 1 + e 2)) * seriesFCoeff (e 0) (e 1) (e 2) := by
    rw [map_sub, levelOneCand100_def, levelOneCand010_def, zCoeff_shiftQ, zCoeff_seriesF]; ring
  have hRHS_expand :
      (PowerSeries.C (zVar 1 + zVar 0) * PowerSeries.X) * shiftQ levelOneCand001 +
        (PowerSeries.C (zVar 2) * PowerSeries.X *
            (1 + PowerSeries.C (zVar 0) * PowerSeries.X)) *
          shiftQ levelOneCand010 =
      PowerSeries.C (zVar 1) * PowerSeries.X * shiftQ (shiftZ levelOneShift101 seriesF) +
        PowerSeries.C (zVar 0) * PowerSeries.X * shiftQ (shiftZ levelOneShift101 seriesF) +
        PowerSeries.C (zVar 1) * PowerSeries.X *
          shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF) +
        (PowerSeries.C (zVar 0) * PowerSeries.X *
            shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF) +
          PowerSeries.C (zVar 2) * PowerSeries.X *
            (PowerSeries.C (zVar 0) * PowerSeries.X) * shiftQ levelOneCand010) +
        PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010 := by
    rw [levelOneCand001_def, map_add, map_add]; ring
  rw [hLHS, hRHS_expand, map_add, map_add, map_add, map_add, map_add]
  by_cases hm : 0 < e 0 + e 2
  · rw [zCoeff_lvl1_z2_part1, zCoeff_lvl1_z1_part1 e hm, zCoeff_lvl1_z2_part2 e hm,
      zCoeff_lvl1_z1_part2_add_z1z3 e hm, zCoeff_lvl1_z3 e hm]
    symm
    calc
      PowerSeries.X ^ (e 0 + e 2) * (1 - PowerSeries.X ^ e 1) * seriesFCoeff (e 0) (e 1) (e 2) +
          PowerSeries.X ^ (2 * e 2) * (1 - PowerSeries.X ^ (2 * e 0)) *
            oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) +
          PowerSeries.X ^ (2 * e 0) * (1 - PowerSeries.X ^ e 1) *
            (1 - PowerSeries.X ^ (2 * e 2)) * oneAddXPowInv (e 0 + e 2) hm *
            seriesFCoeff (e 0) (e 1) (e 2) +
          (1 - PowerSeries.X ^ (2 * e 0)) * (1 - PowerSeries.X ^ (2 * e 2)) *
            oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2) +
          PowerSeries.X ^ (2 * e 0 + e 1) * (1 - PowerSeries.X ^ (2 * e 2)) *
            oneAddXPowInv (e 0 + e 2) hm * seriesFCoeff (e 0) (e 1) (e 2)
        = (PowerSeries.X ^ (e 0 + e 2) * (1 - PowerSeries.X ^ e 1) +
            (PowerSeries.X ^ (2 * e 2) * (1 - PowerSeries.X ^ (2 * e 0)) +
              PowerSeries.X ^ (2 * e 0) * (1 - PowerSeries.X ^ e 1) *
                (1 - PowerSeries.X ^ (2 * e 2)) +
              (1 - PowerSeries.X ^ (2 * e 0)) * (1 - PowerSeries.X ^ (2 * e 2)) +
              PowerSeries.X ^ (2 * e 0 + e 1) * (1 - PowerSeries.X ^ (2 * e 2))) *
              oneAddXPowInv (e 0 + e 2) hm) * seriesFCoeff (e 0) (e 1) (e 2) := by ring
      _ = (PowerSeries.X ^ (e 0 + e 2) * (1 - PowerSeries.X ^ e 1) +
            ((1 + PowerSeries.X ^ (e 0 + e 2)) * oneAddXPowInv (e 0 + e 2) hm) *
              (1 - PowerSeries.X ^ (e 0 + e 2))) * seriesFCoeff (e 0) (e 1) (e 2) := by
          rw [levelOne_num_id]; ring
      _ = (PowerSeries.X ^ (e 0 + e 2) * (1 - PowerSeries.X ^ e 1) +
            (1 - PowerSeries.X ^ (e 0 + e 2))) * seriesFCoeff (e 0) (e 1) (e 2) := by
          rw [one_add_X_pow_mul_oneAddXPowInv, one_mul]
      _ = (1 - PowerSeries.X ^ (e 0 + e 2) * PowerSeries.X ^ e 1) *
            seriesFCoeff (e 0) (e 1) (e 2) := by ring
      _ = (1 - PowerSeries.X ^ (e 0 + e 1 + e 2)) * seriesFCoeff (e 0) (e 1) (e 2) := by
          rw [← pow_add, Nat.add_right_comm]
  · have h0 : e 0 = 0 := by omega
    have h2 : e 2 = 0 := by omega
    have hz0 : ∀ g, zCoeff e (PowerSeries.C (zVar 0) * g) = 0 := fun g ↦ by
      rw [zCoeff_C_zVar_mul, h0]; simp
    have hz2 : ∀ g, zCoeff e (PowerSeries.C (zVar 2) * g) = 0 := fun g ↦ by
      rw [zCoeff_C_zVar_mul, h2]; simp
    have ht1 : zCoeff e (PowerSeries.C (zVar 1) * PowerSeries.X *
        shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF)) = 0 := by
      rw [mul_assoc, zCoeff_C_zVar_mul]
      split_ifs
      · rw [zCoeff_X_mul, shiftQ_C_zVar2_mul_X_mul_shiftZ, zCoeff_C_zVar_mul]; simp [h2]
      · rfl
    have ht2a : zCoeff e (PowerSeries.C (zVar 0) * PowerSeries.X *
        shiftQ (shiftZ levelOneShift101 seriesF)) = 0 := by rw [mul_assoc, hz0]
    have ht2b : zCoeff e (PowerSeries.C (zVar 0) * PowerSeries.X *
        shiftQ (PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF)) = 0 := by
      rw [mul_assoc, hz0]
    have ht3 : zCoeff e (PowerSeries.C (zVar 2) * PowerSeries.X * shiftQ levelOneCand010) = 0 := by
      rw [mul_assoc, hz2]
    have ht4 : zCoeff e (PowerSeries.C (zVar 2) * PowerSeries.X *
        (PowerSeries.C (zVar 0) * PowerSeries.X) * shiftQ levelOneCand010) = 0 := by
      rw [mul_assoc (PowerSeries.C (zVar 2)), mul_assoc (PowerSeries.C (zVar 2)), hz2]
    rw [zCoeff_lvl1_z2_part1, ht2a, ht1, ht2b, ht4, ht3, h0, h2]
    simp

end Papers.arxiv_2610_08251
