module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation

/-!
# Truncations, Real Approximations, and Pair Approximations of Puiseux Series

Formalizes Subsection 2.2 (`\label{real-approx}`) of Phi-Dung Hoang and Hong-Duc Nguyen,
*On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`):

1. **Order, coefficients, and reality of Puiseux series**: `puiseuxOrder` (via
   `TauCeti.puiseuxField.addVal ℂ`), `puiseuxCoeff`, `IsRealPuiseux`, and complex conjugation
   `conjPuiseux` on `TauCeti.puiseuxField ℂ`.
2. **Finite strict-below truncations (`truncLt`)**: for any `ϕ : TauCeti.puiseuxField ℂ` and
   `ρ : ℚ`, `truncLt ϕ ρ` sums all terms `a_q y^q` with `q < ρ` (using the finite set of
   exponents in `ϕ.support` strictly below `ρ`, since `ϕ.support` is well-ordered).
3. **$\rho$-approximations (`rhoApprox`, Definition 2.5)**: `truncLt ϕ ρ + single ℂ ρ c` for a
   real parameter `c : ℝ`.
4. **Real approximations (`realApprox`, Equation (4) and Remark 2.6)**: replacing the first
   non-real coefficient of `γ` with a real parameter `g : ℝ`, or keeping `γ` unchanged when all
   coefficients are real; proved equal to `rhoApprox` at the smallest non-real exponent.
5. **Pair approximations (`pairApprox`, Definition 2.7 `\label{approximation}`)**: the
   $\rho$-approximation at `ρ = ord(ϕ₁ - ϕ₂)` of two distinct Puiseux series `ϕ₁ ≠ ϕ₂`, the
   sets `realApproxFinset` ($\mathcal{V}_{\mathbb{R}}$) and `realPairApproxFinset`
   ($\mathcal{V}_a$), the inclusion $\mathcal{V}_{\mathbb{R}}(f) \subseteq \mathcal{V}_a(f)$ for
   conjugate-closed root families, and the explicit calculation in Example 2.8.

## Main declarations

* `Papers.«arxiv-2603.15532».puiseuxOrder`, `Papers.«arxiv-2603.15532».puiseuxCoeff`,
  `Papers.«arxiv-2603.15532».IsRealPuiseux`, `Papers.«arxiv-2603.15532».conjPuiseux`
* `Papers.«arxiv-2603.15532».truncLt`, `Papers.«arxiv-2603.15532».rhoApprox`
* `Papers.«arxiv-2603.15532».firstNonRealExp`, `Papers.«arxiv-2603.15532».realApprox`,
  `Papers.«arxiv-2603.15532».realApprox_eq_rhoApprox_of_not_isRealPuiseux`
* `Papers.«arxiv-2603.15532».pairApprox`, `Papers.«arxiv-2603.15532».IsRealPairApprox`,
  `Papers.«arxiv-2603.15532».realApproxFinset`, `Papers.«arxiv-2603.15532».realPairApproxFinset`,
  `Papers.«arxiv-2603.15532».realApprox_mem_realPairApproxFinset_of_not_isRealPuiseux`
* `Papers.«arxiv-2603.15532».example_pairApprox_seven_halves`

## Source correspondence

* `Separation_Loj_8.tex`, Subsection `\label{real-approx}`
  (lines 238–269):
  - Eq. `\label{real-approximation}`: `firstNonRealExp`, `realApprox`.
  - Definition 2.5 (`\rho`-approximation): `rhoApprox`.
  - Remark 2.6: `realApprox_eq_rhoApprox_of_not_isRealPuiseux`.
  - Definition `\label{approximation}`: `pairApprox`, `IsRealPairApprox`,
    `realApproxFinset`, `realPairApproxFinset`,
    `realApprox_mem_realPairApproxFinset_of_not_isRealPuiseux`.
  - Example 2.7: `example_pairApprox_seven_halves`.
-/

@[expose] public section

open Filter HahnSeries Set
open scoped ComplexConjugate

namespace Papers.arxiv_2603_15532

/-- A complex Puiseux series in `TauCeti.puiseuxField ℂ`. -/
noncomputable abbrev PuiseuxSeries := TauCeti.puiseuxField ℂ

/-! ### 1. Order, Coefficients, Reality, and Conjugation -/

/-- The order `ord ϕ ∈ WithTop ℚ` of a Puiseux series `ϕ` (`⊤` when `ϕ = 0`). -/
noncomputable def puiseuxOrder (ϕ : PuiseuxSeries) : WithTop ℚ :=
  TauCeti.puiseuxField.addVal ℂ ϕ

/-- Defining equation of `puiseuxOrder`. -/
theorem puiseuxOrder_def (ϕ : PuiseuxSeries) :
    puiseuxOrder ϕ = TauCeti.puiseuxField.addVal ℂ ϕ := rfl

/-- The coefficient of `y ^ q` in a Puiseux series `ϕ`. -/
noncomputable def puiseuxCoeff (ϕ : PuiseuxSeries) (q : ℚ) : ℂ :=
  (ϕ : HahnSeries ℚ ℂ).coeff q

/-- Defining equation of `puiseuxCoeff`. -/
theorem puiseuxCoeff_def (ϕ : PuiseuxSeries) (q : ℚ) :
    puiseuxCoeff ϕ q = (ϕ : HahnSeries ℚ ℂ).coeff q := rfl

@[simp]
theorem puiseuxCoeff_zero (q : ℚ) : puiseuxCoeff 0 q = 0 := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_add (ϕ ψ : PuiseuxSeries) (q : ℚ) :
    puiseuxCoeff (ϕ + ψ) q = puiseuxCoeff ϕ q + puiseuxCoeff ψ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_sub (ϕ ψ : PuiseuxSeries) (q : ℚ) :
    puiseuxCoeff (ϕ - ψ) q = puiseuxCoeff ϕ q - puiseuxCoeff ψ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_neg (ϕ : PuiseuxSeries) (q : ℚ) :
    puiseuxCoeff (-ϕ) q = -puiseuxCoeff ϕ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_single (p q : ℚ) (a : ℂ) :
    puiseuxCoeff (TauCeti.puiseuxField.single ℂ p a) q = if p = q then a else 0 := by
  simp [puiseuxCoeff_def, HahnSeries.coeff_single, eq_comm]

/-- Extensionality for `PuiseuxSeries` via coefficients. -/
@[scoped ext]
theorem puiseuxSeries_ext {ϕ ψ : PuiseuxSeries}
    (h : ∀ q : ℚ, puiseuxCoeff ϕ q = puiseuxCoeff ψ q) : ϕ = ψ := by
  apply Subtype.ext
  ext q
  exact h q

/-- The order of `0` is `⊤`. -/
@[simp]
theorem puiseuxOrder_zero : puiseuxOrder 0 = ⊤ := by
  simp [puiseuxOrder_def]

/-- `puiseuxOrder ϕ = ⊤` if and only if `ϕ = 0`. -/
@[simp]
theorem puiseuxOrder_eq_top_iff {ϕ : PuiseuxSeries} : puiseuxOrder ϕ = ⊤ ↔ ϕ = 0 := by
  rw [puiseuxOrder_def, TauCeti.puiseuxField.addVal_apply, HahnSeries.orderTop_eq_top,
    ZeroMemClass.coe_eq_zero]

/-- The order of a nonzero monomial `a y ^ q` is `q`. -/
theorem puiseuxOrder_single (q : ℚ) {a : ℂ} (ha : a ≠ 0) :
    puiseuxOrder (TauCeti.puiseuxField.single ℂ q a) = q :=
  TauCeti.puiseuxField.addVal_single q ha

/-- A rational bound `q ≤ puiseuxOrder ϕ` holds iff all coefficients strictly below `q` vanish. -/
theorem coe_le_puiseuxOrder_iff {q : ℚ} {ϕ : PuiseuxSeries} :
    (q : WithTop ℚ) ≤ puiseuxOrder ϕ ↔ ∀ r < q, puiseuxCoeff ϕ r = 0 := by
  constructor
  · intro h r hr
    rw [puiseuxOrder_def, TauCeti.puiseuxField.addVal_apply] at h
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hr).trans_le h)
  · intro h
    by_cases hϕ : ϕ = 0
    · simp [hϕ]
    · have hne : (ϕ : HahnSeries ℚ ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hϕ
      rw [puiseuxOrder_def, TauCeti.puiseuxField.addVal_apply,
        HahnSeries.orderTop_of_ne_zero hne, WithTop.coe_le_coe]
      by_contra hlt
      push Not at hlt
      exact (ϕ : HahnSeries ℚ ℂ).isWF_support.min_mem
        (HahnSeries.support_nonempty_iff.mpr hne) (h _ hlt)

/-- Strict rational bound `q < puiseuxOrder ϕ` holds iff all coefficients `≤ q` vanish. -/
theorem coe_lt_puiseuxOrder_iff {q : ℚ} {ϕ : PuiseuxSeries} :
    (q : WithTop ℚ) < puiseuxOrder ϕ ↔ ∀ r ≤ q, puiseuxCoeff ϕ r = 0 := by
  constructor
  · intro h r hr
    rw [puiseuxOrder_def, TauCeti.puiseuxField.addVal_apply] at h
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_le_coe.mpr hr).trans_lt h)
  · intro h
    by_cases hϕ : ϕ = 0
    · simp [hϕ]
    · have hne : (ϕ : HahnSeries ℚ ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hϕ
      rw [puiseuxOrder_def, TauCeti.puiseuxField.addVal_apply,
        HahnSeries.orderTop_of_ne_zero hne, WithTop.coe_lt_coe]
      by_contra hle
      push Not at hle
      exact (ϕ : HahnSeries ℚ ℂ).isWF_support.min_mem
        (HahnSeries.support_nonempty_iff.mpr hne) (h _ hle)

/-- If `puiseuxOrder ϕ = q`, then `puiseuxCoeff ϕ q ≠ 0` and `puiseuxCoeff ϕ r = 0` for `r < q`. -/
theorem puiseuxOrder_eq_coe_iff {ϕ : PuiseuxSeries} {q : ℚ} :
    puiseuxOrder ϕ = q ↔ puiseuxCoeff ϕ q ≠ 0 ∧ ∀ r < q, puiseuxCoeff ϕ r = 0 := by
  constructor
  · intro h
    refine ⟨?_, (coe_le_puiseuxOrder_iff.mp h.ge)⟩
    intro hq0
    have hlt : (q : WithTop ℚ) < puiseuxOrder ϕ := by
      rw [coe_lt_puiseuxOrder_iff]
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hlt'
      · exact hq0
      · exact (coe_le_puiseuxOrder_iff.mp h.ge) r hlt'
    exact lt_irrefl _ (h ▸ hlt)
  · rintro ⟨hq, hlt⟩
    refine le_antisymm ?_ (coe_le_puiseuxOrder_iff.mpr hlt)
    by_contra hnot
    push Not at hnot
    exact hq ((coe_lt_puiseuxOrder_iff.mp hnot) q le_rfl)

/-- For a nonzero Puiseux series `ϕ ≠ 0`, `puiseuxOrder ϕ` is a rational number `q : ℚ`. -/
theorem exists_puiseuxOrder_eq_coe {ϕ : PuiseuxSeries} (hϕ : ϕ ≠ 0) :
    ∃ q : ℚ, puiseuxOrder ϕ = q := by
  cases h : puiseuxOrder ϕ with
  | top => exact absurd (puiseuxOrder_eq_top_iff.mp h) hϕ
  | coe q => exact ⟨q, rfl⟩

/-- A Puiseux series `ϕ` is *real* if all of its coefficients are real (`im = 0`). -/
def IsRealPuiseux (ϕ : PuiseuxSeries) : Prop :=
  ∀ q : ℚ, (puiseuxCoeff ϕ q).im = 0

/-- Defining equivalence for `IsRealPuiseux`. -/
theorem isRealPuiseux_def (ϕ : PuiseuxSeries) :
    IsRealPuiseux ϕ ↔ ∀ q : ℚ, (puiseuxCoeff ϕ q).im = 0 := Iff.rfl

@[simp]
theorem isRealPuiseux_zero : IsRealPuiseux 0 := fun _ ↦ by simp

theorem IsRealPuiseux.add {ϕ ψ : PuiseuxSeries} (hϕ : IsRealPuiseux ϕ) (hψ : IsRealPuiseux ψ) :
    IsRealPuiseux (ϕ + ψ) := fun q ↦ by
  simp [hϕ q, hψ q]

theorem IsRealPuiseux.sub {ϕ ψ : PuiseuxSeries} (hϕ : IsRealPuiseux ϕ) (hψ : IsRealPuiseux ψ) :
    IsRealPuiseux (ϕ - ψ) := fun q ↦ by
  simp [hϕ q, hψ q]

theorem IsRealPuiseux.neg {ϕ : PuiseuxSeries} (hϕ : IsRealPuiseux ϕ) :
    IsRealPuiseux (-ϕ) := fun q ↦ by
  simp [hϕ q]

theorem isRealPuiseux_single_ofReal (q : ℚ) (c : ℝ) :
    IsRealPuiseux (TauCeti.puiseuxField.single ℂ q (c : ℂ)) := fun r ↦ by
  rw [puiseuxCoeff_single]
  split_ifs <;> simp

/-- Coefficientwise complex conjugation of a Puiseux series. -/
noncomputable def conjPuiseux (ϕ : PuiseuxSeries) : PuiseuxSeries where
  val :=
    { coeff := fun q ↦ starRingEnd ℂ (puiseuxCoeff ϕ q)
      isPWO_support' := by
        have hsupp : Function.support (fun q ↦ starRingEnd ℂ (puiseuxCoeff ϕ q)) =
            (ϕ : HahnSeries ℚ ℂ).support := by
          ext q
          simp [puiseuxCoeff_def]
        rw [hsupp]
        exact (ϕ : HahnSeries ℚ ℂ).isPWO_support }
  property := by
    obtain ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp ϕ.2
    refine TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ hn q ?_⟩
    rw [HahnSeries.mem_support] at hq ⊢
    simpa [puiseuxCoeff_def] using hq

@[simp]
theorem puiseuxCoeff_conjPuiseux (ϕ : PuiseuxSeries) (q : ℚ) :
    puiseuxCoeff (conjPuiseux ϕ) q = starRingEnd ℂ (puiseuxCoeff ϕ q) := rfl

@[simp]
theorem conjPuiseux_conjPuiseux (ϕ : PuiseuxSeries) :
    conjPuiseux (conjPuiseux ϕ) = ϕ := by
  ext q
  simp

@[simp]
theorem conjPuiseux_eq_self_iff {ϕ : PuiseuxSeries} :
    conjPuiseux ϕ = ϕ ↔ IsRealPuiseux ϕ := by
  constructor
  · intro h q
    have hq := congrArg (fun ψ ↦ puiseuxCoeff ψ q) h
    simp only [puiseuxCoeff_conjPuiseux, Complex.conj_eq_iff_im] at hq
    exact hq
  · intro h
    ext q
    simp [Complex.conj_eq_iff_im, h q]

@[simp]
theorem puiseuxOrder_conjPuiseux (ϕ : PuiseuxSeries) :
    puiseuxOrder (conjPuiseux ϕ) = puiseuxOrder ϕ := by
  cases h : puiseuxOrder ϕ with
  | top =>
    have h0 : ϕ = 0 := puiseuxOrder_eq_top_iff.mp h
    subst h0
    have hc0 : conjPuiseux 0 = 0 := by ext q; simp
    rw [hc0, puiseuxOrder_zero]
  | coe q =>
    obtain ⟨hq, hlt⟩ := puiseuxOrder_eq_coe_iff.mp h
    rw [puiseuxOrder_eq_coe_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · simp [hq]
    · simp [hlt r hr]

/-! ### 2. Strict-Below Truncations and $\rho$-Approximations (Definition 2.5) -/

/-- The finite set of exponents in the support of `ϕ` strictly less than `ρ : ℚ`. -/
noncomputable def supportLtFinset (ϕ : PuiseuxSeries) (ρ : ℚ) : Finset ℚ := by
  classical
  have hfin : ((ϕ : HahnSeries ℚ ℂ).support ∩ Set.Iio ρ).Finite := by
    obtain ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp ϕ.2
    by_cases hne : ((ϕ : HahnSeries ℚ ℂ).support ∩ Set.Iio ρ).Nonempty
    · have hwf : ((ϕ : HahnSeries ℚ ℂ).support ∩ Set.Iio ρ).IsWF :=
        (ϕ : HahnSeries ℚ ℂ).isWF_support.mono inter_subset_left
      let q₀ : ℚ := hwf.min hne
      have hsub : (ϕ : HahnSeries ℚ ℂ).support ∩ Set.Iio ρ ⊆
          (fun k : ℤ ↦ (k : ℚ) / (n : ℚ)) '' Set.Icc ⌊q₀ * n⌋ ⌈ρ * n⌉ := by
        intro q ⟨hqsupp, hqlt⟩
        have hdvd : q.den ∣ (n : ℕ) := hn q hqsupp
        obtain ⟨m, hm⟩ := hdvd
        have hn_ne : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
        have hm0 : (m : ℚ) ≠ 0 := by
          intro hm0
          rw [hm] at hn_ne
          push_cast at hn_ne
          simp [hm0] at hn_ne
        have hqeq : ((q.num * (m : ℤ) : ℤ) : ℚ) / (n : ℚ) = q := by
          push_cast
          rw [hm]
          push_cast
          calc (q.num : ℚ) * (m : ℚ) / ((q.den : ℚ) * (m : ℚ))
              = (q.num : ℚ) / (q.den : ℚ) := mul_div_mul_right _ _ hm0
            _ = q := Rat.num_div_den q
        have hq₀_le : q₀ ≤ q := hwf.min_le hne ⟨hqsupp, hqlt⟩
        have hn_pos : (0 : ℚ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
        have hqn : q * (n : ℚ) = ((q.num * (m : ℤ) : ℤ) : ℚ) :=
          calc q * (n : ℚ) = (((q.num * (m : ℤ) : ℤ) : ℚ) / (n : ℚ)) * (n : ℚ) := by rw [hqeq]
            _ = ((q.num * (m : ℤ) : ℤ) : ℚ) := div_mul_cancel₀ _ hn_ne
        refine ⟨q.num * (m : ℤ), ⟨Int.floor_le_iff.mpr ?_, Int.le_ceil_iff.mpr ?_⟩, hqeq⟩
        · have : q₀ * (n : ℚ) ≤ q * (n : ℚ) := mul_le_mul_of_nonneg_right hq₀_le hn_pos.le
          linarith
        · have : q * (n : ℚ) ≤ ρ * (n : ℚ) := mul_le_mul_of_nonneg_right hqlt.le hn_pos.le
          linarith
      exact ((Set.finite_Icc ⌊q₀ * n⌋ ⌈ρ * n⌉).image _).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  exact hfin.toFinset

theorem mem_supportLtFinset_iff {ϕ : PuiseuxSeries} {ρ q : ℚ} :
    q ∈ supportLtFinset ϕ ρ ↔ puiseuxCoeff ϕ q ≠ 0 ∧ q < ρ := by
  classical
  simp [supportLtFinset, puiseuxCoeff_def, HahnSeries.mem_support]

/-- The finite truncation $\sum_{q < \rho} a_q y^q$ of a Puiseux series `ϕ` strictly below `ρ`. -/
noncomputable def truncLt (ϕ : PuiseuxSeries) (ρ : ℚ) : PuiseuxSeries :=
  ∑ q ∈ supportLtFinset ϕ ρ, TauCeti.puiseuxField.single ℂ q (puiseuxCoeff ϕ q)

/-- Coefficient formula for `truncLt ϕ ρ`. -/
@[simp]
theorem puiseuxCoeff_truncLt (ϕ : PuiseuxSeries) (ρ q : ℚ) :
    puiseuxCoeff (truncLt ϕ ρ) q = if q < ρ then puiseuxCoeff ϕ q else 0 := by
  classical
  rw [truncLt, puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
  simp only [TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single]
  simp only [eq_comm (a := q)]
  rw [Finset.sum_ite_eq']
  simp only [mem_supportLtFinset_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · by_cases h0 : puiseuxCoeff ϕ q = 0
    · exact h0.symm
    · exact absurd ⟨h0, h2⟩ h1
  · rfl

/-- The remainder `ϕ - truncLt ϕ ρ` has order at least `ρ`. -/
theorem le_puiseuxOrder_sub_truncLt (ϕ : PuiseuxSeries) (ρ : ℚ) :
    (ρ : WithTop ℚ) ≤ puiseuxOrder (ϕ - truncLt ϕ ρ) := by
  rw [coe_le_puiseuxOrder_iff]
  intro r hr
  simp [hr]

/-- `truncLt` preserves real Puiseux series. -/
theorem IsRealPuiseux.truncLt {ϕ : PuiseuxSeries} (hϕ : IsRealPuiseux ϕ) (ρ : ℚ) :
    IsRealPuiseux (truncLt ϕ ρ) := by
  intro q
  rw [puiseuxCoeff_truncLt]
  split_ifs
  · exact hϕ q
  · simp

/-- If `truncLt ϕ₁ ρ` and `truncLt ϕ₂ ρ` are equal, `ϕ₁` and `ϕ₂` share all coefficients `< ρ`. -/
theorem truncLt_eq_iff {ϕ₁ ϕ₂ : PuiseuxSeries} {ρ : ℚ} :
    truncLt ϕ₁ ρ = truncLt ϕ₂ ρ ↔ ∀ q < ρ, puiseuxCoeff ϕ₁ q = puiseuxCoeff ϕ₂ q := by
  constructor
  · intro h q hq
    have hq' := congrArg (fun ψ ↦ puiseuxCoeff ψ q) h
    simpa [puiseuxCoeff_truncLt, hq] using hq'
  · intro h
    ext q
    simp only [puiseuxCoeff_truncLt]
    split_ifs with hq
    · exact h q hq
    · rfl

/-- **Definition 2.5 (`\rho`-approximation)**: for a Puiseux series `ϕ`, an exponent `ρ : ℚ`,
and a real parameter `c : ℝ`, the $\rho$-approximation of `ϕ` is
$\sum_{\alpha_i < \rho} a_i y^{\alpha_i} + c y^\rho$. -/
noncomputable def rhoApprox (ϕ : PuiseuxSeries) (ρ : ℚ) (c : ℝ) : PuiseuxSeries :=
  truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)

/-- Defining equation of `rhoApprox`. -/
theorem rhoApprox_def (ϕ : PuiseuxSeries) (ρ : ℚ) (c : ℝ) :
    rhoApprox ϕ ρ c = truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := rfl

@[simp]
theorem puiseuxCoeff_rhoApprox (ϕ : PuiseuxSeries) (ρ : ℚ) (c : ℝ) (q : ℚ) :
    puiseuxCoeff (rhoApprox ϕ ρ c) q =
      if q < ρ then puiseuxCoeff ϕ q else if q = ρ then (c : ℂ) else 0 := by
  rw [rhoApprox_def, puiseuxCoeff_add, puiseuxCoeff_truncLt, puiseuxCoeff_single]
  by_cases hlt : q < ρ
  · have hne : ρ ≠ q := ne_of_gt hlt
    simp [hlt, hne]
  · by_cases heq : q = ρ
    · subst heq
      simp
    · have hne : ρ ≠ q := Ne.symm heq
      simp [hlt, heq, hne]

/-- A $\rho$-approximation `rhoApprox ϕ ρ c` is real iff `truncLt ϕ ρ` is real. -/
theorem isRealPuiseux_rhoApprox_iff {ϕ : PuiseuxSeries} {ρ : ℚ} {c : ℝ} :
    IsRealPuiseux (rhoApprox ϕ ρ c) ↔ IsRealPuiseux (truncLt ϕ ρ) := by
  constructor
  · intro h q
    have hq := h q
    rw [puiseuxCoeff_rhoApprox] at hq
    rw [puiseuxCoeff_truncLt]
    split_ifs with hlt
    · simpa [hlt] using hq
    · simp
  · intro h
    exact h.add (isRealPuiseux_single_ofReal ρ c)

/-! ### 3. Real Approximations (Equation (4) and Remark 2.6) -/

/-- The smallest exponent `q : ℚ` at which `γ` has a non-real coefficient, or `none` if `γ` is
real. -/
noncomputable def firstNonRealExp (γ : PuiseuxSeries) : Option ℚ := by
  classical
  exact if h : IsRealPuiseux γ then none
  else
    have hne : ((γ : HahnSeries ℚ ℂ).support ∩ {q | (puiseuxCoeff γ q).im ≠ 0}).Nonempty := by
      rw [isRealPuiseux_def, not_forall] at h
      obtain ⟨q, hq⟩ := h
      refine ⟨q, ?_, hq⟩
      rw [HahnSeries.mem_support]
      intro h0
      exact hq (by simp [puiseuxCoeff_def, h0])
    some (((γ : HahnSeries ℚ ℂ).isWF_support.mono inter_subset_left).min hne)

theorem firstNonRealExp_eq_none_iff {γ : PuiseuxSeries} :
    firstNonRealExp γ = none ↔ IsRealPuiseux γ := by
  classical
  simp only [firstNonRealExp]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem firstNonRealExp_eq_some_spec {γ : PuiseuxSeries} {ρ : ℚ}
    (h : firstNonRealExp γ = some ρ) :
    (puiseuxCoeff γ ρ).im ≠ 0 ∧ ∀ q < ρ, (puiseuxCoeff γ q).im = 0 := by
  classical
  by_cases hreal : IsRealPuiseux γ
  · rw [firstNonRealExp_eq_none_iff.mpr hreal] at h
    cases h
  · have h' : some (((γ : HahnSeries ℚ ℂ).isWF_support.mono inter_subset_left).min (by
        rw [isRealPuiseux_def, not_forall] at hreal
        obtain ⟨q, hq⟩ := hreal
        refine ⟨q, ?_, Set.mem_ofPred.mpr hq⟩
        rw [HahnSeries.mem_support]
        intro h0
        exact hq (by simp [puiseuxCoeff_def, h0]))) = some ρ := by
      simpa [firstNonRealExp, hreal] using h
    injection h' with hρ
    subst hρ
    set S := (γ : HahnSeries ℚ ℂ).support ∩ {q | (puiseuxCoeff γ q).im ≠ 0}
    have hwf : S.IsWF := (γ : HahnSeries ℚ ℂ).isWF_support.mono inter_subset_left
    have hne : S.Nonempty := by
      rw [isRealPuiseux_def, not_forall] at hreal
      obtain ⟨q, hq⟩ := hreal
      refine ⟨q, ?_, (hq : (puiseuxCoeff γ q).im ≠ 0)⟩
      rw [HahnSeries.mem_support]
      intro h0
      exact hq (by simp [puiseuxCoeff_def, h0])
    have hmin_mem : hwf.min hne ∈ S := hwf.min_mem hne
    refine ⟨hmin_mem.2, fun q hq ↦ ?_⟩
    by_contra hqim
    have hqS : q ∈ S := by
      refine ⟨?_, (hqim : (puiseuxCoeff γ q).im ≠ 0)⟩
      rw [HahnSeries.mem_support]
      intro h0
      exact hqim (by simp [puiseuxCoeff_def, h0])
    exact not_lt_of_ge (hwf.min_le hne hqS) hq

/-- **Real approximation $\gamma^{\mathbb{R}}$ (Equation \eqref{real-approximation})**: if `γ` is
real, $\gamma^{\mathbb{R}} = \gamma$; otherwise $\gamma^{\mathbb{R}}$ replaces the first non-real
coefficient of `γ` (at exponent $\rho$) by a generic real number `g : ℝ` and truncates higher
terms. -/
noncomputable def realApprox (γ : PuiseuxSeries) (g : ℝ) : PuiseuxSeries :=
  match firstNonRealExp γ with
  | none => γ
  | some ρ => rhoApprox γ ρ g

theorem realApprox_of_isRealPuiseux {γ : PuiseuxSeries} (hγ : IsRealPuiseux γ) (g : ℝ) :
    realApprox γ g = γ := by
  simp [realApprox, firstNonRealExp_eq_none_iff.mpr hγ]

/-- **Remark 2.6**: if `γ` is a non-real Puiseux series, then its real approximation
`realApprox γ g` is the `ρ`-approximation of `γ`, where `ρ` is the smallest exponent occurring in
`γ` with non-real coefficient. -/
theorem realApprox_eq_rhoApprox_of_not_isRealPuiseux {γ : PuiseuxSeries} (hγ : ¬ IsRealPuiseux γ)
    (g : ℝ) :
    ∃ ρ : ℚ, firstNonRealExp γ = some ρ ∧
      (puiseuxCoeff γ ρ).im ≠ 0 ∧
      (∀ q < ρ, (puiseuxCoeff γ q).im = 0) ∧
      realApprox γ g = rhoApprox γ ρ g := by
  cases h : firstNonRealExp γ with
  | none => exact absurd (firstNonRealExp_eq_none_iff.mp h) hγ
  | some ρ =>
    obtain ⟨him, hlt⟩ := firstNonRealExp_eq_some_spec h
    exact ⟨ρ, rfl, him, hlt, by simp [realApprox, h]⟩

/-- Every real approximation `realApprox γ g` is a real Puiseux series. -/
theorem isRealPuiseux_realApprox (γ : PuiseuxSeries) (g : ℝ) :
    IsRealPuiseux (realApprox γ g) := by
  by_cases hγ : IsRealPuiseux γ
  · rw [realApprox_of_isRealPuiseux hγ]
    exact hγ
  · obtain ⟨ρ, _, _, hlt, heq⟩ := realApprox_eq_rhoApprox_of_not_isRealPuiseux hγ g
    rw [heq, isRealPuiseux_rhoApprox_iff]
    intro q
    rw [puiseuxCoeff_truncLt]
    split_ifs with hq
    · exact hlt q hq
    · simp

/-! ### 4. Pair Approximations and $\mathcal{V}_a(f)$ (Definition 2.7 & Example 2.8) -/

/-- **Definition 2.7 (`\label{approximation}`)**: for two distinct Puiseux series `ϕ₁ ≠ ϕ₂`, the
approximation `pairApprox ϕ₁ ϕ₂ c` is the `ρ`-approximation of `ϕ₁` (equivalently of `ϕ₂`) at
`ρ = ord(ϕ₁ - ϕ₂)`. -/
noncomputable def pairApprox (ϕ₁ ϕ₂ : PuiseuxSeries) (c : ℝ) : PuiseuxSeries :=
  match puiseuxOrder (ϕ₁ - ϕ₂) with
  | ⊤ => ϕ₁
  | (ρ : ℚ) => rhoApprox ϕ₁ ρ c

/-- Defining equation of `pairApprox`. -/
theorem pairApprox_def (ϕ₁ ϕ₂ : PuiseuxSeries) (c : ℝ) :
    pairApprox ϕ₁ ϕ₂ c =
      match puiseuxOrder (ϕ₁ - ϕ₂) with
      | ⊤ => ϕ₁
      | (ρ : ℚ) => rhoApprox ϕ₁ ρ c := rfl

/-- For `ϕ₁ ≠ ϕ₂`, `pairApprox ϕ₁ ϕ₂ c` agrees with `rhoApprox ϕ₂ ρ c` as well. -/
theorem pairApprox_symm {ϕ₁ ϕ₂ : PuiseuxSeries} (hne : ϕ₁ ≠ ϕ₂) (c : ℝ) :
    pairApprox ϕ₁ ϕ₂ c = pairApprox ϕ₂ ϕ₁ c := by
  have hdiff : ϕ₁ - ϕ₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe hdiff
  have hρ' : puiseuxOrder (ϕ₂ - ϕ₁) = ρ := by
    rw [← neg_sub ϕ₁ ϕ₂, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def, hρ]
  simp only [pairApprox, hρ, hρ', rhoApprox_def]
  congr 1
  rw [truncLt_eq_iff]
  intro q hq
  have h0 : puiseuxCoeff (ϕ₁ - ϕ₂) q = 0 := (coe_le_puiseuxOrder_iff.mp hρ.ge) q hq
  rw [puiseuxCoeff_sub, sub_eq_zero] at h0
  exact h0

/-- Predicate asserting that the pair approximation of `ϕ₁` and `ϕ₂` is a real Puiseux series
(equivalently, all coefficients of `ϕ₁` strictly below `ord(ϕ₁ - ϕ₂)` are real). -/
def IsRealPairApprox (ϕ₁ ϕ₂ : PuiseuxSeries) : Prop :=
  ϕ₁ ≠ ϕ₂ ∧ ∀ q : ℚ, (q : WithTop ℚ) < puiseuxOrder (ϕ₁ - ϕ₂) → (puiseuxCoeff ϕ₁ q).im = 0

theorem isRealPairApprox_iff_isRealPuiseux_pairApprox {ϕ₁ ϕ₂ : PuiseuxSeries} (hne : ϕ₁ ≠ ϕ₂)
    (c : ℝ) :
    IsRealPairApprox ϕ₁ ϕ₂ ↔ IsRealPuiseux (pairApprox ϕ₁ ϕ₂ c) := by
  obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hne)
  simp only [IsRealPairApprox, pairApprox, hρ, isRealPuiseux_rhoApprox_iff]
  constructor
  · intro ⟨_, h⟩ q
    rw [puiseuxCoeff_truncLt]
    split_ifs with hq
    · exact h q (WithTop.coe_lt_coe.mpr hq)
    · simp
  · intro h
    refine ⟨hne, fun q hq ↦ ?_⟩
    have hq' : q < ρ := WithTop.coe_lt_coe.mp hq
    have him := h q
    simpa [puiseuxCoeff_truncLt, hq'] using him

/-- The set $\mathcal{V}_{\mathbb{R}}(f)$ of real approximations `realApprox γ g` of a finite
family `roots` of Newton–Puiseux roots of `f`, instantiated at parameter `g : ℝ`. -/
noncomputable def realApproxFinset (roots : Finset PuiseuxSeries) (g : ℝ) :
    Finset PuiseuxSeries := by
  classical
  exact roots.image (fun γ ↦ realApprox γ g)

/-- The set $\mathcal{V}_a(f)$ of real pair approximations `pairApprox ϕ₁ ϕ₂ g` over distinct
pairs `(ϕ₁, ϕ₂)` in `roots` satisfying `IsRealPairApprox ϕ₁ ϕ₂`, instantiated at `g : ℝ`. -/
noncomputable def realPairApproxFinset (roots : Finset PuiseuxSeries) (g : ℝ) :
    Finset PuiseuxSeries := by
  classical
  exact ((roots ×ˢ roots).filter (fun p ↦ IsRealPairApprox p.1 p.2)).image
    (fun p ↦ pairApprox p.1 p.2 g)

/-- Defining equation of `realPairApproxFinset`. -/
theorem realPairApproxFinset_def (roots : Finset PuiseuxSeries) (g : ℝ) :
    realPairApproxFinset roots g = by
      classical
      exact ((roots ×ˢ roots).filter (fun p ↦ IsRealPairApprox p.1 p.2)).image
        (fun p ↦ pairApprox p.1 p.2 g) := by
  classical
  rfl

/-- **Inclusion in Definition 2.7**: for a conjugate-closed finite set of Newton–Puiseux roots
(such as the roots of a real analytic germ $f \in \mathbb{R}\{x, y\}$) whose real roots are
approximated as pair approximations when non-singleton, every non-real root's real approximation
`realApprox γ g` belongs to `realPairApproxFinset roots g` (via the pair `(γ, conjPuiseux γ)`). -/
theorem realApprox_mem_realPairApproxFinset_of_not_isRealPuiseux
    {roots : Finset PuiseuxSeries} (hconj : ∀ γ ∈ roots, conjPuiseux γ ∈ roots)
    {γ : PuiseuxSeries} (hγ : γ ∈ roots) (hnotreal : ¬ IsRealPuiseux γ) (g : ℝ) :
    realApprox γ g ∈ realPairApproxFinset roots g := by
  classical
  obtain ⟨ρ, hρ, him, hlt, heq⟩ := realApprox_eq_rhoApprox_of_not_isRealPuiseux hnotreal g
  have hne : γ ≠ conjPuiseux γ := fun h ↦ hnotreal (conjPuiseux_eq_self_iff.mp h.symm)
  have hord : puiseuxOrder (γ - conjPuiseux γ) = ρ := by
    rw [puiseuxOrder_eq_coe_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [puiseuxCoeff_sub, puiseuxCoeff_conjPuiseux]
      intro h0
      apply him
      have hconj_eq : starRingEnd ℂ (puiseuxCoeff γ ρ) = puiseuxCoeff γ ρ :=
        (sub_eq_zero.mp h0).symm
      exact Complex.conj_eq_iff_im.mp hconj_eq
    · rw [puiseuxCoeff_sub, puiseuxCoeff_conjPuiseux, sub_eq_zero]
      exact (Complex.conj_eq_iff_im.mpr (hlt r hr)).symm
  rw [realPairApproxFinset, Finset.mem_image]
  refine ⟨(γ, conjPuiseux γ), ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hγ, hconj γ hγ⟩, hne, fun q hq ↦ hlt q (WithTop.coe_lt_coe.mp (hord ▸ hq))⟩
  · simp [pairApprox, hord, heq]

/-- **Example 2.8**: for $\phi_1(y) = y^{3/2} - 2 y^{5/2} + 3 i y^{7/2} + o_1(y)$ and
$\phi_2(y) = y^{3/2} - 2 y^{5/2} - 3 y^{7/2} + i y^{9/2} + o_2(y)$ with
$\mathrm{ord}(o_1) > 7/2$ and $\mathrm{ord}(o_2) > 9/2$, we have
$\mathrm{ord}(\phi_1 - \phi_2) = 7/2$ and their approximation is
$\phi_{1, 2}(y) = y^{3/2} - 2 y^{5/2} + g y^{7/2}$. -/
theorem example_pairApprox_seven_halves (g : ℝ) (o₁ o₂ : PuiseuxSeries)
    (ho₁ : ((7 / 2 : ℚ) : WithTop ℚ) < puiseuxOrder o₁)
    (ho₂ : ((9 / 2 : ℚ) : WithTop ℚ) < puiseuxOrder o₂) :
    let s := TauCeti.puiseuxField.single ℂ
    let ϕ₁ : PuiseuxSeries :=
      s (3 / 2) 1 - s (5 / 2) 2 + s (7 / 2) (3 * Complex.I) + o₁
    let ϕ₂ : PuiseuxSeries :=
      s (3 / 2) 1 - s (5 / 2) 2 - s (7 / 2) 3 + s (9 / 2) Complex.I + o₂
    puiseuxOrder (ϕ₁ - ϕ₂) = (7 / 2 : ℚ) ∧
      pairApprox ϕ₁ ϕ₂ g = s (3 / 2) 1 - s (5 / 2) 2 + s (7 / 2) (g : ℂ) := by
  intro s ϕ₁ ϕ₂
  have ho₁_le : ∀ r ≤ (7 / 2 : ℚ), puiseuxCoeff o₁ r = 0 :=
    coe_lt_puiseuxOrder_iff.mp ho₁
  have ho₂_le : ∀ r ≤ (9 / 2 : ℚ), puiseuxCoeff o₂ r = 0 :=
    coe_lt_puiseuxOrder_iff.mp ho₂
  have hord : puiseuxOrder (ϕ₁ - ϕ₂) = (7 / 2 : ℚ) := by
    rw [puiseuxOrder_eq_coe_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · simp only [ϕ₁, ϕ₂, s, puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_single,
        ho₁_le (7 / 2) le_rfl, ho₂_le (7 / 2) (by norm_num)]
      norm_num
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    · simp only [ϕ₁, ϕ₂, s, puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_single,
        ho₁_le r hr.le, ho₂_le r (by linarith)]
      by_cases h1 : (3 / 2 : ℚ) = r
      · subst h1; norm_num
      · by_cases h2 : (5 / 2 : ℚ) = r
        · subst h2; norm_num
        · have h3 : (7 / 2 : ℚ) ≠ r := by linarith
          have h4 : (9 / 2 : ℚ) ≠ r := by linarith
          simp [h1, h2, h3, h4]
  refine ⟨hord, ?_⟩
  simp only [pairApprox, hord]
  ext q
  simp only [puiseuxCoeff_rhoApprox, ϕ₁, s, puiseuxCoeff_add, puiseuxCoeff_sub,
    puiseuxCoeff_single]
  by_cases h1 : (3 / 2 : ℚ) = q
  · subst h1; simp [ho₁_le (3 / 2) (by norm_num)]; norm_num
  · by_cases h2 : (5 / 2 : ℚ) = q
    · subst h2; simp [ho₁_le (5 / 2) (by norm_num)]; norm_num
    · by_cases h3 : (7 / 2 : ℚ) = q
      · subst h3; norm_num
      · have hq3 : q ≠ 7 / 2 := Ne.symm h3
        by_cases hlt : q < 7 / 2
        · simp [h1, h2, h3, hlt, ho₁_le q hlt.le]
        · simp [h1, h2, h3, hq3, hlt]

end Papers.arxiv_2603_15532
