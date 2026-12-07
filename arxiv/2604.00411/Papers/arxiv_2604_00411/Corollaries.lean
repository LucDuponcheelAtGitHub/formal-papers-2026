module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00411.BinaryScheme
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Instantiations and Asymptotic Communication Complexity (Corollaries 1–4)

This module formalizes Table 2 and Corollaries 1–4 of Ke, Zhang, Wang,
and Wang (`arXiv:2604.00411v1`), instantiating `ringEDPIR` with the state-of-the-art itDPF
schemes of Boyle, Gilboa, Ishai, and Kolobov (2022, Theorems 5 & 9) and Li, Ke, and Zhang
(2025, Theorems 6, 7, 8, & 11) and establishing the resulting uniform multi-parameter asymptotic
communication complexity bounds via `Asymptotics.IsBigO` over product filters.

## Main declarations

- `Papers.arxiv_2604_00411.c₁`, `c₁_of_five_le`
- `Papers.arxiv_2604_00411.c₂`, `c₂_of_three_le`
- `Papers.arxiv_2604_00411.subpolyExp`
- `Papers.arxiv_2604_00411.corollary1_boyle2022`
- `Papers.arxiv_2604_00411.corollary1_li2025`
- `Papers.arxiv_2604_00411.corollary2`
- `Papers.arxiv_2604_00411.corollary3`
- `Papers.arxiv_2604_00411.corollary4`
- `Papers.arxiv_2604_00411.itDPF_t_plus_one_card_le`
- `Papers.arxiv_2604_00411.itDPF_t_plus_one_keyBitLen_ge`
- `Papers.arxiv_2604_00411.not_exists_twoServer_itDPF_sublinear`
- `Papers.arxiv_2604_00411.corollary4_d1_t1_itDPF_impossible`

## Source correspondence

- `arxiv_ver.tex` (Section 3.2, Table 1, Table 2, Corollaries 1–4).

## Formalization Notes

- In Corollary 4 (`arxiv_ver.tex:769-774`) and Table 1 (`arxiv_ver.tex:329`, citing
  Li–Ke–Zhang 2025, Theorem 7), the parameter guard `t ≤ 2 * d + 1` is needed to prevent
  `⌊(2d + 1) / t⌋ = 0`. In addition, at `d = 1, t = 1` (`2` servers, `1`-private),
  `⌊(2d + 1) / t⌋ = 3`, whereas `itDPF_t_plus_one_keyBitLen_ge` and
  `corollary4_d1_t1_itDPF_impossible` prove that any `(t + 1)`-server correct perfectly
  `t`-private itDPF over `ZMod p` has key bit-length strictly greater than `n * log₂ p - 1`,
  refuting sublinear `2`-server `1`-private itDPFs. `corollary4` therefore includes both
  `t ≤ 2 * d + 1` and `2 ≤ d ∨ 2 ≤ t`.
-/

namespace Papers.arxiv_2604_00411

public section

/-! ### Exponent Constants and Subpolynomial Factor `s(n)` -/

/-- Prime-dependent exponent constant `c₁(p)` from Corollary 1 and Table 2:
`c₁(2) = 6`, `c₁(3) = 10`, and `c₁(p) = 2p` for `p ≥ 5`. -/
@[expose] def c₁ (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 10 else 2 * p

/-- Prime-dependent exponent constant `c₂(p)` from Corollary 2 and Table 2:
`c₂(2) = 6` and `c₂(p) = 2p` for `p ≥ 3`. -/
@[expose] def c₂ (p : ℕ) : ℕ :=
  if p = 2 then 6 else 2 * p

/-- Subpolynomial growth factor `s(n) = √(log₂ n · log₂(log₂ n))` from Table 2. -/
@[expose] noncomputable def subpolyExp (n : ℕ) : ℝ :=
  Real.sqrt (Real.logb 2 n * Real.logb 2 (Real.logb 2 n))

@[simp]
theorem c₁_two : c₁ 2 = 6 := rfl

@[simp]
theorem c₁_three : c₁ 3 = 10 := rfl

theorem c₁_of_five_le {p : ℕ} (hp : 5 ≤ p) : c₁ p = 2 * p := by
  simp [c₁, show p ≠ 2 by omega, show p ≠ 3 by omega]

@[simp]
theorem c₂_two : c₂ 2 = 6 := rfl

theorem c₂_of_three_le {p : ℕ} (hp : 3 ≤ p) : c₂ p = 2 * p := by
  simp [c₂, show p ≠ 2 by omega]

/-! ### Uniform Logarithmic and Asymptotic Bounds -/

/-- For every `n : ℕ` and `c : ℕ`, `1 ≤ 2 ^ (c * subpolyExp n)` since `subpolyExp n ≥ 0`. -/
private lemma one_le_two_rpow_subpolyExp (c n : ℕ) :
    (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * subpolyExp n) := by
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg c) (Real.sqrt_nonneg _))

/-- For every `p ≥ 2`, `1 ≤ Real.logb 2 p`. -/
private lemma one_le_logb_two_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  rw [Real.logb, one_le_div hlog2_pos]
  exact hle

/-- For every `p ≥ 2`, `(Nat.clog 2 p : ℝ) ≤ 2 * Real.logb 2 p` uniformly in `p`. -/
private lemma clog_two_le_two_mul_logb_two {p : ℕ} (hp : 2 ≤ p) :
    (Nat.clog 2 p : ℝ) ≤ 2 * Real.logb 2 (p : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := one_le_logb_two_of_two_le hp
  by_cases hclog : Nat.clog 2 p ≤ 1
  · have hcast : (Nat.clog 2 p : ℝ) ≤ 1 := by exact_mod_cast hclog
    linarith
  · have hclog_gt1 : 1 < Nat.clog 2 p := Nat.lt_of_not_le hclog
    have hpow_lt : 2 ^ (Nat.clog 2 p - 1) < p := by
      by_contra hle
      have hclog_le := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.le_of_not_lt hle)
      omega
    have hpow_lt_real : (2 : ℝ) ^ (Nat.clog 2 p - 1) < (p : ℝ) := by
      exact_mod_cast hpow_lt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : ((Nat.clog 2 p - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (p : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hpow_lt_real
    have hlogb_lt : ((Nat.clog 2 p - 1 : ℕ) : ℝ) < Real.logb 2 (p : ℝ) := by
      rw [Real.logb, lt_div_iff₀ hlog2_pos]
      exact hlog_lt
    have hsub : ((Nat.clog 2 p - 1 : ℕ) : ℝ) = (Nat.clog 2 p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith

/-- For every `p ≥ 2` and `τ : ℕ`, `(Nat.clog 2 (p ^ τ) : ℝ) ≤ 2 * τ * Real.logb 2 p` uniformly
in `(p, τ)`. -/
private lemma clog_two_pow_le_two_mul_mul_logb_two {p : ℕ} (hp : 2 ≤ p) (τ : ℕ) :
    (Nat.clog 2 (p ^ τ) : ℝ) ≤ 2 * (τ : ℝ) * Real.logb 2 (p : ℝ) := by
  have hnat : Nat.clog 2 (p ^ τ) ≤ τ * Nat.clog 2 p := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc p ^ τ ≤ (2 ^ Nat.clog 2 p) ^ τ :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) p) τ
      _ = 2 ^ (Nat.clog 2 p * τ) := (pow_mul 2 _ τ).symm
      _ = 2 ^ (τ * Nat.clog 2 p) := by rw [mul_comm]
  have hcast : (Nat.clog 2 (p ^ τ) : ℝ) ≤ (τ : ℝ) * (Nat.clog 2 p : ℝ) := by
    exact_mod_cast hnat
  calc (Nat.clog 2 (p ^ τ) : ℝ) ≤ (τ : ℝ) * (Nat.clog 2 p : ℝ) := hcast
    _ ≤ (τ : ℝ) * (2 * Real.logb 2 (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (clog_two_le_two_mul_logb_two hp) (Nat.cast_nonneg τ)
    _ = 2 * (τ : ℝ) * Real.logb 2 (p : ℝ) := by ring

/-- Combining uniform key-size `IsBigO` and uniform answer overhead into total communication
complexity `IsBigO` for `ringEDPIR` over any parameter filter `l`. -/
private lemma ringEDPIR_commComplexity_isBigO_of_keyBitLen {ι : Type*} {l : Filter ι}
    {ℓ : ℕ} (nFn pFn τFn lamFn : ι → ℕ) [hpFn : ∀ x : ι, Fact (pFn x).Prime]
    {Key : ι → Type*} (dpf : ∀ x : ι, ItDPFScheme ℓ (nFn x) (ZMod (pFn x ^ τFn x)) (Key x))
    {g : ι → ℝ}
    (hkey : (fun x : ι ↦ ((dpf x).keyBitLen (lamFn x) : ℝ)) =O[l] g)
    (hans : (fun x : ι ↦ (Nat.clog 2 (pFn x ^ τFn x) : ℝ)) =O[l] g) :
    (fun x : ι ↦ ((ringEDPIR (dpf x)).commComplexity (lamFn x) : ℝ)) =O[l] g := by
  have hbound :
      (fun x : ι ↦ ((ringEDPIR (dpf x)).commComplexity (lamFn x) : ℝ)) =O[l]
        (fun x : ι ↦ (ℓ : ℝ) * (((dpf x).keyBitLen (lamFn x) : ℝ) +
          (Nat.clog 2 (pFn x ^ τFn x) : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    have hle : ((ringEDPIR (dpf x)).commComplexity (lamFn x) : ℝ) ≤
        (ℓ : ℝ) * (((dpf x).keyBitLen (lamFn x) : ℝ) +
          (Nat.clog 2 (pFn x ^ τFn x) : ℝ)) := by
      exact_mod_cast ringEDPIR_commComplexity_le (dpf x) (lamFn x)
    have hnonneg : 0 ≤ (ℓ : ℝ) * (((dpf x).keyBitLen (lamFn x) : ℝ) +
        (Nat.clog 2 (pFn x ^ τFn x) : ℝ)) := by positivity
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg]
    exact hle
  exact hbound.trans ((hkey.add hans).const_mul_left (ℓ : ℝ))

/-- Uniform `IsBigO` bound for the answer bit-length `Nat.clog 2 (p ^ τ)` whenever
`(τ : ℝ) * Real.logb 2 p ≤ g` eventually along filter `l`. -/
private lemma clog_two_pow_isBigO_of_le {ι : Type*} {l : Filter ι}
    (pFn : ι → {p : ℕ // p.Prime}) (τFn : ι → ℕ) (g : ι → ℝ)
    (hg : ∀ᶠ x in l, (τFn x : ℝ) * Real.logb 2 ((pFn x).1 : ℝ) ≤ g x) :
    (fun x : ι ↦ (Nat.clog 2 ((pFn x).1 ^ τFn x) : ℝ)) =O[l] g := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [hg] with x hgx
  have hp2 : 2 ≤ (pFn x).1 := (pFn x).2.two_le
  have hclog := clog_two_pow_le_two_mul_mul_logb_two hp2 (τFn x)
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((pFn x).1 : ℝ) :=
    le_trans zero_le_one (one_le_logb_two_of_two_le hp2)
  have hprod_nonneg : 0 ≤ (τFn x : ℝ) * Real.logb 2 ((pFn x).1 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) hlogb_nonneg
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hprod_nonneg.trans hgx)]
  linarith

/-! ### Corollaries 1–4 -/

/-- **Corollary 1, Part 1 (Boyle–Gilboa–Ishai–Kolobov 2022, Theorem 9)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a family of `3`-server statistically
`1`-private itDPFs of uniform key size `O(λ log₂ p · 2^{c₁(p) s(n)})` yields a family of
`3`-server correct, statistically `1`-private, `(1, (p - 1)⁻¹ + δ(λ))`-verifiable itED-PIR
schemes with uniform multi-parameter total communication complexity
`O(λ log₂ p · 2^{c₁(p) s(n)})` over `(n, p, λ)`. -/
theorem corollary1_boyle2022
    {Key : {p : ℕ // p.Prime} → ℕ → Type*}
    (dpf : ∀ (p : {p : ℕ // p.Prime}) (n : ℕ), ItDPFScheme 3 n (ZMod (p.1 ^ 1)) (Key p n))
    {δ : {p : ℕ // p.Prime} → ℕ → (ℕ → ℝ)} (hδ : ∀ p n, IsNegligible (δ p n))
    (hcorr : ∀ p n, (dpf p n).IsCorrect)
    (hpriv : ∀ p n, (dpf p n).IsStatisticallyPrivateWith 1 (δ p n))
    (hkey :
      (fun x : ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam} ↦
        ((dpf x.2.1 x.1).keyBitLen x.2.2.1 : ℝ))
        =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
          (⊤ : Filter {lam : ℕ // 1 ≤ lam})]
      (fun x ↦ (x.2.2.1 : ℝ) * Real.logb 2 x.2.1.1 *
        (2 : ℝ) ^ ((c₁ x.2.1.1 : ℝ) * subpolyExp x.1))) :
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsCorrect) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsStatisticallyPrivate 1) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsStatisticallyVerifiable 1
        (fun l ↦ ((p.1 - 1 : ℕ) : ℝ)⁻¹ + δ p n l)) ∧
    ((fun x : ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam} ↦
        have : Fact x.2.1.1.Prime := ⟨x.2.1.2⟩
        ((ringEDPIR (dpf x.2.1 x.1)).commComplexity x.2.2.1 : ℝ))
      =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
        (⊤ : Filter {lam : ℕ // 1 ≤ lam})]
      (fun x ↦ (x.2.2.1 : ℝ) * Real.logb 2 x.2.1.1 *
        (2 : ℝ) ^ ((c₁ x.2.1.1 : ℝ) * subpolyExp x.1))) := by
  have : ∀ x : ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam}, Fact x.2.1.1.Prime :=
    fun x ↦ ⟨x.2.1.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr p n)
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isStatisticallyPrivate ⟨δ p n, hδ p n, hpriv p n⟩
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    have hver := ringEDPIR_isVerifiable_of_statisticallyPrivateWith (le_refl 1)
      (hcorr p n) (hpriv p n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hans := clog_two_pow_isBigO_of_le (ι := ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam})
        (l := Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
          (⊤ : Filter {lam : ℕ // 1 ≤ lam}))
        (·.2.1) (fun _ ↦ 1)
        (fun x ↦ (x.2.2.1 : ℝ) * Real.logb 2 x.2.1.1 *
          (2 : ℝ) ^ ((c₁ x.2.1.1 : ℝ) * subpolyExp x.1))
        (Filter.Eventually.of_forall fun ⟨n, p, lam⟩ ↦ by
      have hp2 : 2 ≤ p.1 := p.2.two_le
      have hlogb_nonneg : 0 ≤ Real.logb 2 (p.1 : ℝ) :=
        le_trans zero_le_one (one_le_logb_two_of_two_le hp2)
      have hlam1 : (1 : ℝ) ≤ (lam.1 : ℝ) := by exact_mod_cast lam.2
      have hexp1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c₁ p.1 : ℝ) * subpolyExp n) :=
        one_le_two_rpow_subpolyExp (c₁ p.1) n
      calc ((1 : ℕ) : ℝ) * Real.logb 2 (p.1 : ℝ)
          = 1 * Real.logb 2 (p.1 : ℝ) * 1 := by ring
        _ ≤ (lam.1 : ℝ) * Real.logb 2 (p.1 : ℝ) *
            (2 : ℝ) ^ ((c₁ p.1 : ℝ) * subpolyExp n) := by gcongr)
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen
      (ι := ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam})
      (·.1) (·.2.1.1) (fun _ ↦ 1) (·.2.2.1) (fun x ↦ dpf x.2.1 x.1) hkey hans

/-- **Corollary 1, Part 2 (Li–Ke–Zhang 2025, Theorem 11)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a family of `4`-server statistically
`1`-private itDPFs of uniform key size `O(λ · 2^{10 s(n)} + λ log₂ p)` yields a family of
`4`-server correct, statistically `1`-private, `(1, (p - 1)⁻¹ + δ(λ))`-verifiable itED-PIR
schemes with uniform multi-parameter total communication complexity
`O(λ · 2^{10 s(n)} + λ log₂ p)` over `(n, p, λ)`. -/
theorem corollary1_li2025
    {Key : {p : ℕ // p.Prime} → ℕ → Type*}
    (dpf : ∀ (p : {p : ℕ // p.Prime}) (n : ℕ), ItDPFScheme 4 n (ZMod (p.1 ^ 1)) (Key p n))
    {δ : {p : ℕ // p.Prime} → ℕ → (ℕ → ℝ)} (hδ : ∀ p n, IsNegligible (δ p n))
    (hcorr : ∀ p n, (dpf p n).IsCorrect)
    (hpriv : ∀ p n, (dpf p n).IsStatisticallyPrivateWith 1 (δ p n))
    (hkey :
      (fun x : ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam} ↦
        ((dpf x.2.1 x.1).keyBitLen x.2.2.1 : ℝ))
        =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
          (⊤ : Filter {lam : ℕ // 1 ≤ lam})]
      (fun x ↦ (x.2.2.1 : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp x.1) +
        (x.2.2.1 : ℝ) * Real.logb 2 x.2.1.1)) :
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsCorrect) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsStatisticallyPrivate 1) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsStatisticallyVerifiable 1
        (fun l ↦ ((p.1 - 1 : ℕ) : ℝ)⁻¹ + δ p n l)) ∧
    ((fun x : ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam} ↦
        have : Fact x.2.1.1.Prime := ⟨x.2.1.2⟩
        ((ringEDPIR (dpf x.2.1 x.1)).commComplexity x.2.2.1 : ℝ))
      =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
        (⊤ : Filter {lam : ℕ // 1 ≤ lam})]
      (fun x ↦ (x.2.2.1 : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp x.1) +
        (x.2.2.1 : ℝ) * Real.logb 2 x.2.1.1)) := by
  have : ∀ x : ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam}, Fact x.2.1.1.Prime :=
    fun x ↦ ⟨x.2.1.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr p n)
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isStatisticallyPrivate ⟨δ p n, hδ p n, hpriv p n⟩
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    have hver := ringEDPIR_isVerifiable_of_statisticallyPrivateWith (le_refl 1)
      (hcorr p n) (hpriv p n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hans := clog_two_pow_isBigO_of_le (ι := ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam})
        (l := Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
          (⊤ : Filter {lam : ℕ // 1 ≤ lam}))
        (·.2.1) (fun _ ↦ 1)
        (fun x ↦ (x.2.2.1 : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp x.1) +
          (x.2.2.1 : ℝ) * Real.logb 2 x.2.1.1)
        (Filter.Eventually.of_forall fun ⟨n, p, lam⟩ ↦ by
      have hp2 : 2 ≤ p.1 := p.2.two_le
      have hlogb_nonneg : 0 ≤ Real.logb 2 (p.1 : ℝ) :=
        le_trans zero_le_one (one_le_logb_two_of_two_le hp2)
      have hlam1 : (1 : ℝ) ≤ (lam.1 : ℝ) := by exact_mod_cast lam.2
      have hexp_nonneg : 0 ≤ (lam.1 : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) := by positivity
      calc ((1 : ℕ) : ℝ) * Real.logb 2 (p.1 : ℝ)
          = 1 * Real.logb 2 (p.1 : ℝ) := by ring
        _ ≤ (lam.1 : ℝ) * Real.logb 2 (p.1 : ℝ) := by gcongr
        _ ≤ (lam.1 : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) +
            (lam.1 : ℝ) * Real.logb 2 (p.1 : ℝ) := le_add_of_nonneg_left hexp_nonneg)
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen
      (ι := ℕ × {p : ℕ // p.Prime} × {lam : ℕ // 1 ≤ lam})
      (·.1) (·.2.1.1) (fun _ ↦ 1) (·.2.2.1) (fun x ↦ dpf x.2.1 x.1) hkey hans

/-- **Corollary 2 (Boyle–Gilboa–Ishai–Kolobov 2022 Thm 5 & Li–Ke–Zhang 2025 Thm 6)**:
Instantiating `ringEDPIR` over the prime-power residue ring `ZMod (p ^ τ)` (`τ ≥ 1`) with a
family of `4`-server perfectly `1`-private itDPFs of uniform key size
`O(τ log₂ p · 2^{c₂(p) s(n)})` yields a family of `4`-server correct, perfectly `1`-private,
`(1, (p ^ τ - p ^ (τ - 1))⁻¹)`-verifiable itED-PIR schemes with uniform multi-parameter total
communication complexity `O(τ log₂ p · 2^{c₂(p) s(n)})` over `(n, p, τ, λ)`. -/
theorem corollary2
    {Key : {p : ℕ // p.Prime} → {τ : ℕ // 1 ≤ τ} → ℕ → Type*}
    (dpf : ∀ (p : {p : ℕ // p.Prime}) (τ : {τ : ℕ // 1 ≤ τ}) (n : ℕ),
      ItDPFScheme 4 n (ZMod (p.1 ^ τ.1)) (Key p τ n))
    (hcorr : ∀ p τ n, (dpf p τ n).IsCorrect)
    (hpriv : ∀ p τ n, (dpf p τ n).IsPerfectPrivate 1)
    (hkey :
      (fun x : ℕ × {p : ℕ // p.Prime} × {τ : ℕ // 1 ≤ τ} × ℕ ↦
        ((dpf x.2.1 x.2.2.1 x.1).keyBitLen x.2.2.2 : ℝ))
        =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
          (⊤ : Filter {τ : ℕ // 1 ≤ τ}) ×ˢ (⊤ : Filter ℕ)]
      (fun x ↦ (x.2.2.1.1 : ℝ) * Real.logb 2 x.2.1.1 *
        (2 : ℝ) ^ ((c₂ x.2.1.1 : ℝ) * subpolyExp x.1))) :
    (∀ (p : {p : ℕ // p.Prime}) (τ : {τ : ℕ // 1 ≤ τ}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p τ n)).IsCorrect) ∧
    (∀ (p : {p : ℕ // p.Prime}) (τ : {τ : ℕ // 1 ≤ τ}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p τ n)).IsPerfectPrivate 1) ∧
    (∀ (p : {p : ℕ // p.Prime}) (τ : {τ : ℕ // 1 ≤ τ}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p τ n)).IsVerifiable 1 (((p.1 ^ τ.1 - p.1 ^ (τ.1 - 1) : ℕ) : ℝ)⁻¹)) ∧
    ((fun x : ℕ × {p : ℕ // p.Prime} × {τ : ℕ // 1 ≤ τ} × ℕ ↦
        have : Fact x.2.1.1.Prime := ⟨x.2.1.2⟩
        ((ringEDPIR (dpf x.2.1 x.2.2.1 x.1)).commComplexity x.2.2.2 : ℝ))
      =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
        (⊤ : Filter {τ : ℕ // 1 ≤ τ}) ×ˢ (⊤ : Filter ℕ)]
      (fun x ↦ (x.2.2.1.1 : ℝ) * Real.logb 2 x.2.1.1 *
        (2 : ℝ) ^ ((c₂ x.2.1.1 : ℝ) * subpolyExp x.1))) := by
  have : ∀ x : ℕ × {p : ℕ // p.Prime} × {τ : ℕ // 1 ≤ τ} × ℕ, Fact x.2.1.1.Prime :=
    fun x ↦ ⟨x.2.1.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p τ n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isCorrect τ.2 (hcorr p τ n)
  · intro p τ n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isPerfectPrivate (hpriv p τ n)
  · intro p τ n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isVerifiable_of_perfectPrivate τ.2 (hcorr p τ n) (hpriv p τ n)
  · have hans := clog_two_pow_isBigO_of_le
        (ι := ℕ × {p : ℕ // p.Prime} × {τ : ℕ // 1 ≤ τ} × ℕ)
        (l := Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ
          (⊤ : Filter {τ : ℕ // 1 ≤ τ}) ×ˢ (⊤ : Filter ℕ))
        (·.2.1) (·.2.2.1.1)
        (fun x ↦ (x.2.2.1.1 : ℝ) * Real.logb 2 x.2.1.1 *
          (2 : ℝ) ^ ((c₂ x.2.1.1 : ℝ) * subpolyExp x.1))
        (Filter.Eventually.of_forall fun ⟨n, p, τ, _⟩ ↦ by
      have hp2 : 2 ≤ p.1 := p.2.two_le
      have hlogb_nonneg : 0 ≤ Real.logb 2 (p.1 : ℝ) :=
        le_trans zero_le_one (one_le_logb_two_of_two_le hp2)
      have hexp1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c₂ p.1 : ℝ) * subpolyExp n) :=
        one_le_two_rpow_subpolyExp (c₂ p.1) n
      calc (τ.1 : ℝ) * Real.logb 2 (p.1 : ℝ)
          = (τ.1 : ℝ) * Real.logb 2 (p.1 : ℝ) * 1 := by ring
        _ ≤ (τ.1 : ℝ) * Real.logb 2 (p.1 : ℝ) *
            (2 : ℝ) ^ ((c₂ p.1 : ℝ) * subpolyExp n) := by gcongr)
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen
      (ι := ℕ × {p : ℕ // p.Prime} × {τ : ℕ // 1 ≤ τ} × ℕ)
      (·.1) (·.2.1.1) (·.2.2.1.1) (·.2.2.2) (fun x ↦ dpf x.2.1 x.2.2.1 x.1) hkey hans

/-- **Corollary 3 (Li–Ke–Zhang 2025, Theorem 8)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a family of `8`-server perfectly `1`-private
itDPFs of uniform key size `O(2^{10 s(n)} + log₂ p)` yields a family of `8`-server correct,
perfectly `1`-private, `(1, (p - 1)⁻¹)`-verifiable itED-PIR schemes with uniform multi-parameter
total communication complexity `O(2^{10 s(n)} + log₂ p)` over `(n, p, λ)`. -/
theorem corollary3
    {Key : {p : ℕ // p.Prime} → ℕ → Type*}
    (dpf : ∀ (p : {p : ℕ // p.Prime}) (n : ℕ), ItDPFScheme 8 n (ZMod (p.1 ^ 1)) (Key p n))
    (hcorr : ∀ p n, (dpf p n).IsCorrect)
    (hpriv : ∀ p n, (dpf p n).IsPerfectPrivate 1)
    (hkey :
      (fun x : ℕ × {p : ℕ // p.Prime} × ℕ ↦ ((dpf x.2.1 x.1).keyBitLen x.2.2 : ℝ))
        =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ)]
      (fun x ↦ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp x.1) + Real.logb 2 x.2.1.1)) :
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsCorrect) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsPerfectPrivate 1) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsVerifiable 1 (((p.1 - 1 : ℕ) : ℝ)⁻¹)) ∧
    ((fun x : ℕ × {p : ℕ // p.Prime} × ℕ ↦
        have : Fact x.2.1.1.Prime := ⟨x.2.1.2⟩
        ((ringEDPIR (dpf x.2.1 x.1)).commComplexity x.2.2 : ℝ))
      =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ)]
      (fun x ↦ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp x.1) + Real.logb 2 x.2.1.1)) := by
  have : ∀ x : ℕ × {p : ℕ // p.Prime} × ℕ, Fact x.2.1.1.Prime := fun x ↦ ⟨x.2.1.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr p n)
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isPerfectPrivate (hpriv p n)
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    have hver := ringEDPIR_isVerifiable_of_perfectPrivate (le_refl 1) (hcorr p n) (hpriv p n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hans := clog_two_pow_isBigO_of_le (ι := ℕ × {p : ℕ // p.Prime} × ℕ)
        (l := Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ))
        (·.2.1) (fun _ ↦ 1)
        (fun x ↦ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp x.1) + Real.logb 2 x.2.1.1)
        (Filter.Eventually.of_forall fun ⟨n, p, _⟩ ↦ by
      have hexp_nonneg : 0 ≤ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) := by positivity
      calc ((1 : ℕ) : ℝ) * Real.logb 2 (p.1 : ℝ)
          = Real.logb 2 (p.1 : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + Real.logb 2 (p.1 : ℝ) :=
          le_add_of_nonneg_left hexp_nonneg)
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen
      (ι := ℕ × {p : ℕ // p.Prime} × ℕ)
      (·.1) (·.2.1.1) (fun _ ↦ 1) (·.2.2) (fun x ↦ dpf x.2.1 x.1) hkey hans

/-- **Corollary 4 (Li–Ke–Zhang 2025, Theorem 7)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a family of `d(t + 1)`-server perfectly
`t`-private itDPFs of uniform key size `O(log₂ p · n^{1 / ⌊(2d + 1) / t⌋})` (for `1 ≤ d`,
`1 ≤ t`, `t ≤ 2d + 1` so `1 ≤ ⌊(2d + 1) / t⌋`, and `2 ≤ d ∨ 2 ≤ t` excluding the impossible
`2`-server `1`-private `O(log₂ p · n^{1/3})` itDPF regime at `d = 1, t = 1`) yields a family of
`d(t + 1)`-server correct, perfectly `t`-private, `(t, (p - 1)⁻¹)`-verifiable itED-PIR schemes
with uniform multi-parameter total communication complexity `O(log₂ p · n^{1 / ⌊(2d + 1) / t⌋})`
over `(n, p, λ)`. -/
theorem corollary4 {d t : ℕ} (_hd : 1 ≤ d) (_ht : 1 ≤ t) (_hdt : t ≤ 2 * d + 1)
    (_hdt_nonvac : 2 ≤ d ∨ 2 ≤ t)
    {Key : {p : ℕ // p.Prime} → ℕ → Type*}
    (dpf : ∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      ItDPFScheme (d * (t + 1)) n (ZMod (p.1 ^ 1)) (Key p n))
    (hcorr : ∀ p n, (dpf p n).IsCorrect)
    (hpriv : ∀ p n, (dpf p n).IsPerfectPrivate t)
    (hkey :
      (fun x : ℕ × {p : ℕ // p.Prime} × ℕ ↦ ((dpf x.2.1 x.1).keyBitLen x.2.2 : ℝ))
        =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ)]
      (fun x ↦ Real.logb 2 x.2.1.1 * (x.1 : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)))) :
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsCorrect) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsPerfectPrivate t) ∧
    (∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
      have : Fact p.1.Prime := ⟨p.2⟩
      (ringEDPIR (dpf p n)).IsVerifiable t (((p.1 - 1 : ℕ) : ℝ)⁻¹)) ∧
    ((fun x : ℕ × {p : ℕ // p.Prime} × ℕ ↦
        have : Fact x.2.1.1.Prime := ⟨x.2.1.2⟩
        ((ringEDPIR (dpf x.2.1 x.1)).commComplexity x.2.2 : ℝ))
      =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ)]
      (fun x ↦ Real.logb 2 x.2.1.1 *
        (x.1 : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)))) := by
  have : ∀ x : ℕ × {p : ℕ // p.Prime} × ℕ, Fact x.2.1.1.Prime := fun x ↦ ⟨x.2.1.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr p n)
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    exact ringEDPIR_isPerfectPrivate (hpriv p n)
  · intro p n
    have : Fact p.1.Prime := ⟨p.2⟩
    have hver := ringEDPIR_isVerifiable_of_perfectPrivate (le_refl 1) (hcorr p n) (hpriv p n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hans := clog_two_pow_isBigO_of_le (ι := ℕ × {p : ℕ // p.Prime} × ℕ)
        (l := Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ))
        (·.2.1) (fun _ ↦ 1)
        (fun x ↦ Real.logb 2 x.2.1.1 * (x.1 : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)))
        (by
      rw [Filter.eventually_iff, Filter.mem_prod_iff]
      refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, Set.univ, Filter.univ_mem, ?_⟩
      rintro ⟨n, p, _⟩ ⟨hn, _⟩
      have hlogb_nonneg : 0 ≤ Real.logb 2 (p.1 : ℝ) :=
        le_trans zero_le_one (one_le_logb_two_of_two_le p.2.two_le)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)) :=
        Real.one_le_rpow hn1 (by positivity)
      calc ((1 : ℕ) : ℝ) * Real.logb 2 (p.1 : ℝ)
          = Real.logb 2 (p.1 : ℝ) * 1 := by ring
        _ ≤ Real.logb 2 (p.1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)) := by
          gcongr)
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen
      (ι := ℕ × {p : ℕ // p.Prime} × ℕ)
      (·.1) (·.2.1.1) (fun _ ↦ 1) (·.2.2) (fun x ↦ dpf x.2.1 x.1) hkey hans

/-! ### Lower Bound for `(t + 1)`-Server `t`-Private itDPFs and `d = 1, t = 1` Refutation -/

section LowerBound

private lemma card_sigma_fin_bool (L : ℕ) :
    Fintype.card (Σ m : Fin (L + 1), Fin m.1 → Bool) = 2 ^ (L + 1) - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have ih' : (∑ i : Fin (L + 1), 2 ^ i.1) = 2 ^ (L + 1) - 1 := by
      simpa [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using ih
    have hpow : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
    rw [ih']
    omega

/-- **Key-size lower bound for `(t + 1)`-server perfectly `t`-private itDPFs**:
For any `1 ≤ t`, `n : ℕ`, finite additive commutative group `G`, and `(t + 1)`-server correct
perfectly `t`-private itDPF scheme over `Fin n → G`, the output vector `dpf.eval (Fin.last t) k`
must realize every vector in `Fin n → G` across the support of `gen lam (pointFunction n α₀ 0)`,
forcing `(Fintype.card G) ^ n ≤ 2 ^ (dpf.keyBitLen lam + 1) - 1`. -/
theorem itDPF_t_plus_one_card_le {t n : ℕ} (ht : 1 ≤ t) {G Key : Type*}
    [AddCommGroup G] [Fintype G] (dpf : ItDPFScheme (t + 1) n G Key)
    (hcorr : dpf.IsCorrect) (hpriv : dpf.IsPerfectPrivate t) (lam : ℕ) :
    (Fintype.card G) ^ n ≤ 2 ^ (dpf.keyBitLen lam + 1) - 1 := by
  by_cases hn : n = 0
  · subst hn
    have hpow : 1 ≤ 2 ^ dpf.keyBitLen lam := Nat.one_le_pow _ _ (by omega)
    rw [pow_zero, pow_succ]
    omega
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let α₀ : Fin n := ⟨0, hn_pos⟩
    let jLast : Fin (t + 1) := Fin.last t
    let T : Finset (Fin (t + 1)) := Finset.univ.erase jLast
    let S : Finset (Fin (t + 1)) := {jLast}
    have hT_card : T.card ≤ t := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ jLast), Finset.card_univ, Fintype.card_fin]
      omega
    have hS_card : S.card ≤ t := by simpa [S] using ht
    let U_T : Set (Fin n → G) :=
      { u | ∃ kT ∈ (dpf.genMarginal T lam (pointFunction n α₀ 0)).support,
        u = fun i ↦ ∑ j : T, dpf.eval j.1 (kT j) i }
    let U_S : Set (Fin n → G) :=
      { v | ∃ kS ∈ (dpf.genMarginal S lam (pointFunction n α₀ 0)).support,
        v = fun i ↦ dpf.eval jLast (kS ⟨jLast, Finset.mem_singleton_self jLast⟩) i }
    have hUT_ne : U_T.Nonempty := by
      obtain ⟨kT, hkT⟩ := PMF.support_nonempty (dpf.genMarginal T lam (pointFunction n α₀ 0))
      exact ⟨fun i ↦ ∑ j : T, dpf.eval j.1 (kT j) i, kT, hkT, rfl⟩
    have hUT_neg : ∀ u ∈ U_T, -u ∈ U_S := by
      rintro u ⟨kT, hkT, rfl⟩
      rw [ItDPFScheme.genMarginal_def, PMF.mem_support_map_iff] at hkT
      obtain ⟨k, hk, hk_eq⟩ := hkT
      refine ⟨fun j : S ↦ k j.1, ?_, ?_⟩
      · rw [ItDPFScheme.genMarginal_def, PMF.mem_support_map_iff]
        exact ⟨k, hk, rfl⟩
      · funext i
        have hsum := hcorr lam α₀ 0 k hk i
        rw [pointFunction_def] at hsum
        simp only [ite_self] at hsum
        have hsplit : (∑ j : Fin (t + 1), dpf.eval j (k j) i) =
            dpf.eval jLast (k jLast) i + ∑ j : T, dpf.eval j.1 (kT j) i := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ dpf.eval j (k j) i)
            (Finset.mem_univ jLast)]
          congr 1
          rw [← Finset.sum_coe_sort T]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : k j.1 = kT j := congrFun hk_eq j
          rw [hj]
        rw [hsplit] at hsum
        exact (eq_neg_of_add_eq_zero_left hsum).symm
    have hUS_shift : ∀ v ∈ U_S, ∀ (α : Fin n) (β : G),
        pointFunction n α β - v ∈ U_T := by
      rintro v ⟨kS, hkS, rfl⟩ α β
      have hprivS := hpriv lam α₀ α 0 β S hS_card
      rw [hprivS, ItDPFScheme.genMarginal_def, PMF.mem_support_map_iff] at hkS
      obtain ⟨k, hk, hk_eq⟩ := hkS
      have hkLast : k jLast = kS ⟨jLast, Finset.mem_singleton_self jLast⟩ :=
        congrFun hk_eq ⟨jLast, Finset.mem_singleton_self jLast⟩
      refine ⟨fun j : T ↦ k j.1, ?_, ?_⟩
      · have hprivT := hpriv lam α α₀ β 0 T hT_card
        rw [← hprivT, ItDPFScheme.genMarginal_def, PMF.mem_support_map_iff]
        exact ⟨k, hk, rfl⟩
      · funext i
        have hsum := hcorr lam α β k hk i
        have hsplit : (∑ j : Fin (t + 1), dpf.eval j (k j) i) =
            dpf.eval jLast (k jLast) i + ∑ j : T, dpf.eval j.1 (k j.1) i := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ dpf.eval j (k j) i)
            (Finset.mem_univ jLast)]
          congr 1
          rw [← Finset.sum_coe_sort T]
        rw [hsplit, hkLast] at hsum
        simp only [Pi.sub_apply]
        exact (eq_sub_of_add_eq' hsum).symm
    have hUT_add : ∀ u ∈ U_T, ∀ (α : Fin n) (β : G),
        u + pointFunction n α β ∈ U_T := by
      intro u hu α β
      have h1 := hUS_shift (-u) (hUT_neg u hu) α β
      simpa [sub_neg_eq_add, add_comm] using h1
    obtain ⟨u₀, hu₀⟩ := hUT_ne
    have hUT_prefix : ∀ m : ℕ, m ≤ n → ∀ w : Fin n → G,
        (∀ i : Fin n, m ≤ i.1 → w i = u₀ i) → w ∈ U_T := by
      intro m
      induction m with
      | zero =>
        intro _ w hw
        have hweq : w = u₀ := funext fun i ↦ hw i (Nat.zero_le _)
        simpa [hweq] using hu₀
      | succ m ih =>
        intro hm w hw
        let α : Fin n := ⟨m, hm⟩
        let w' : Fin n → G := fun i ↦ if i = α then u₀ α else w i
        have hw' : w' ∈ U_T := ih (Nat.le_of_lt hm) w' fun i hi ↦ by
          by_cases hia : i = α
          · simp [w', hia]
          · have hne : m ≠ i.1 := fun h ↦ hia (Fin.ext h.symm)
            have hle : m + 1 ≤ i.1 := by omega
            simp [w', hia, hw i hle]
        have hw_eq : w = w' + pointFunction n α (w α - u₀ α) := by
          funext i
          by_cases hia : i = α
          · subst hia
            simp [w']
          · simp [w', hia]
        rw [hw_eq]
        exact hUT_add w' hw' α (w α - u₀ α)
    have hUS_univ : ∀ w : Fin n → G, w ∈ U_S := by
      intro w
      have hw : -w ∈ U_T := hUT_prefix n (le_refl n) (-w) fun i hi ↦ False.elim (by omega)
      simpa using hUT_neg (-w) hw
    let B := Σ m : Fin (dpf.keyBitLen lam + 1), Fin m.1 → Bool
    let f_key : (Fin n → G) → Key := fun w ↦
      let kS := Classical.choose (hUS_univ w)
      kS ⟨jLast, Finset.mem_singleton_self jLast⟩
    have hf_eval : ∀ w : Fin n → G, dpf.eval jLast (f_key w) = w := by
      intro w
      exact (Classical.choose_spec (hUS_univ w)).2.symm
    have hf_len : ∀ w : Fin n → G,
        (dpf.encodeKey (f_key w)).length ≤ dpf.keyBitLen lam := by
      intro w
      have hkS : Classical.choose (hUS_univ w) ∈
          ((dpf.gen lam (pointFunction n α₀ 0)).map (fun k (j : S) ↦ k j.1)).support :=
        (Classical.choose_spec (hUS_univ w)).1
      obtain ⟨k, hk, hk_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hkS
      have hkLast : k jLast = f_key w :=
        congrFun hk_eq ⟨jLast, Finset.mem_singleton_self jLast⟩
      rw [← hkLast]
      exact dpf.encodeKey_length_le_keyBitLen lam α₀ 0 k jLast hk
    let encodeToB : (Fin n → G) → B := fun w ↦
      ⟨⟨(dpf.encodeKey (f_key w)).length, Nat.lt_succ_of_le (hf_len w)⟩,
        fun i ↦ (dpf.encodeKey (f_key w))[i.1]⟩
    have hofFn_encodeToB : ∀ w : Fin n → G,
        List.ofFn (encodeToB w).2 = dpf.encodeKey (f_key w) := by
      intro w
      refine List.ext_getElem (by simp [encodeToB]) fun i hi₁ hi₂ ↦ ?_
      simp [encodeToB]
    have henc_inj : Function.Injective encodeToB := by
      intro w₁ w₂ h
      have hlist : dpf.encodeKey (f_key w₁) = dpf.encodeKey (f_key w₂) := by
        rw [← hofFn_encodeToB w₁, ← hofFn_encodeToB w₂]
        exact congrArg (fun x : B ↦ List.ofFn x.2) h
      have hkey_eq : f_key w₁ = f_key w₂ := dpf.encodeKey_injective hlist
      rw [← hf_eval w₁, ← hf_eval w₂, hkey_eq]
    have hcard := Fintype.card_le_of_injective encodeToB henc_inj
    rw [Fintype.card_fun, Fintype.card_fin, card_sigma_fin_bool] at hcard
    exact hcard

/-- **Logarithmic key-size lower bound for `(t + 1)`-server perfectly `t`-private itDPFs**:
when `2 ≤ Fintype.card G`, any `(t + 1)`-server correct perfectly `t`-private itDPF scheme over
`Fin n → G` satisfies `n * log₂ |G| - 1 < keyBitLen lam`. -/
theorem itDPF_t_plus_one_keyBitLen_ge {t n : ℕ} (ht : 1 ≤ t) {G Key : Type*}
    [AddCommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    (dpf : ItDPFScheme (t + 1) n G Key)
    (hcorr : dpf.IsCorrect) (hpriv : dpf.IsPerfectPrivate t) (lam : ℕ) :
    (n : ℝ) * Real.logb 2 (Fintype.card G : ℝ) - 1 < (dpf.keyBitLen lam : ℝ) := by
  have hnat := itDPF_t_plus_one_card_le ht dpf hcorr hpriv lam
  have hpow_pos : 1 ≤ 2 ^ (dpf.keyBitLen lam + 1) := Nat.one_le_pow _ _ (by omega)
  have hlt_nat : (Fintype.card G) ^ n < 2 ^ (dpf.keyBitLen lam + 1) := by omega
  have hlt_real : ((Fintype.card G : ℝ) ^ n) < (2 : ℝ) ^ ((dpf.keyBitLen lam : ℝ) + 1) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hlt_nat
    push_cast at h
    simpa [← Real.rpow_natCast] using h
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := by omega
    exact_mod_cast this
  have hpow_pos_real : (0 : ℝ) < (Fintype.card G : ℝ) ^ n := pow_pos hG_pos n
  have hlog : Real.logb 2 ((Fintype.card G : ℝ) ^ n) <
      Real.logb 2 ((2 : ℝ) ^ ((dpf.keyBitLen lam : ℝ) + 1)) :=
    Real.logb_lt_logb (by norm_num) hpow_pos_real hlt_real
  have hrhs : Real.logb 2 ((2 : ℝ) ^ ((dpf.keyBitLen lam : ℝ) + 1)) =
      (dpf.keyBitLen lam : ℝ) + 1 := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have hlhs : Real.logb 2 ((Fintype.card G : ℝ) ^ n) =
      (n : ℝ) * Real.logb 2 (Fintype.card G : ℝ) := by
    rw [Real.logb_pow]
  rw [hlhs, hrhs] at hlog
  linarith

/-- **Refutation of sublinear `2`-server `1`-private itDPFs**:
for any prime `p` and any exponent `r < 1`, there is no family of `2`-server correct, perfectly
`1`-private itDPFs over `ZMod p` whose key bit-length at `lam = 0` is `O(n ^ r)`. -/
theorem not_exists_twoServer_itDPF_sublinear (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ¬ ∃ (Key : ℕ → Type*) (dpf : ∀ n, ItDPFScheme 2 n (ZMod p) (Key n)),
      (∀ n, (dpf n).IsCorrect) ∧
      (∀ n, (dpf n).IsPerfectPrivate 1) ∧
      ((fun n : ℕ ↦ ((dpf n).keyBitLen 0 : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ r) := by
  rintro ⟨Key, dpf, hcorr, hpriv, hbig⟩
  obtain ⟨C, hC⟩ := hbig.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have hp2 : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
  have hlogp : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := one_le_logb_two_of_two_le hp2
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) - (n : ℝ)⁻¹ ≤ C * (n : ℝ) ^ (r - 1) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlb := itDPF_t_plus_one_keyBitLen_ge (t := 1) (le_refl 1)
      (G := ZMod p) (by simpa [ZMod.card] using hp2) (dpf n) (hcorr n) (hpriv n) 0
    simp only [ZMod.card] at hlb
    have hlog_le : (n : ℝ) - 1 < ((dpf n).keyBitLen 0 : ℝ) := by
      have : (n : ℝ) * 1 ≤ (n : ℝ) * Real.logb 2 (p : ℝ) := by gcongr
      linarith
    have hub := hN₀ n hn_N0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hub
    have hle : (n : ℝ) - 1 ≤ C * (n : ℝ) ^ r := le_trans (le_of_lt hlog_le) hub
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hn_pos)
    have hlhs : ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by
      field_simp
    have hrhs : (C * (n : ℝ) ^ r) / (n : ℝ) = C * (n : ℝ) ^ (r - 1) := by
      rw [mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
    linarith
  have htend_lhs : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hinv
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (r - 1)) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ ↦ x ^ (r - 1)) Filter.atTop (nhds 0) := by
      simpa using tendsto_rpow_neg_atTop (by linarith : 0 < -(r - 1))
    simpa using tendsto_const_nhds.mul (hneg.comp tendsto_natCast_atTop_atTop)
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto htend_lhs htend_rhs hbound
  norm_num at h10

/-- **Refutation of Li–Ke–Zhang (2025) Theorem 7 / Corollary 4 hypotheses at `d = 1, t = 1`**:
no family of `2`-server (`d * (t + 1) = 1 * (1 + 1) = 2`) perfectly `1`-private itDPFs over
`ZMod p` satisfies the `O(log₂ p · n^{1/3})` key bit-length hypothesis required by
`corollary4` at `d = 1, t = 1`. -/
theorem corollary4_d1_t1_itDPF_impossible :
    ¬ ∃ (Key : {p : ℕ // p.Prime} → ℕ → Type*)
      (dpf : ∀ (p : {p : ℕ // p.Prime}) (n : ℕ),
        ItDPFScheme (1 * (1 + 1)) n (ZMod (p.1 ^ 1)) (Key p n)),
      (∀ p n, (dpf p n).IsCorrect) ∧
      (∀ p n, (dpf p n).IsPerfectPrivate 1) ∧
      ((fun x : ℕ × {p : ℕ // p.Prime} × ℕ ↦ ((dpf x.2.1 x.1).keyBitLen x.2.2 : ℝ))
        =O[Filter.atTop ×ˢ (⊤ : Filter {p : ℕ // p.Prime}) ×ˢ (⊤ : Filter ℕ)]
        (fun x ↦ Real.logb 2 x.2.1.1 * (x.1 : ℝ) ^ ((1 : ℝ) / (((2 * 1 + 1) / 1 : ℕ) : ℝ)))) := by
  rintro ⟨Key, dpf, hcorr, hpriv, hbig⟩
  obtain ⟨C, hC⟩ := hbig.bound
  rw [Filter.eventually_iff, Filter.mem_prod_iff] at hC
  obtain ⟨A, hA, B, hB, hAB⟩ := hC
  let p₂ : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
  have h2_mem : (p₂, (0 : ℕ)) ∈ B := by
    obtain ⟨B₁, hB₁, B₂, hB₂, hBsub⟩ := Filter.mem_prod_iff.mp hB
    rw [Filter.mem_top] at hB₁ hB₂
    exact hBsub ⟨by rw [hB₁]; trivial, by rw [hB₂]; trivial⟩
  have hbig₂ : (fun n : ℕ ↦ ((dpf p₂ n).keyBitLen 0 : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hA] with n hnA
    have hpt := hAB (Set.mk_mem_prod hnA h2_mem)
    have hlog2 : Real.logb 2 (p₂.1 : ℝ) = 1 := by simp [p₂]
    have hdiv : (((2 * 1 + 1) / 1 : ℕ) : ℝ) = 3 := by norm_num
    simpa [hlog2, hdiv] using hpt
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  exact not_exists_twoServer_itDPF_sublinear 2 ((1 : ℝ) / 3) (by norm_num)
    ⟨fun n ↦ Key p₂ n, fun n ↦ dpf p₂ n,
      fun n ↦ hcorr p₂ n, fun n ↦ hpriv p₂ n, hbig₂⟩

end LowerBound

end

end Papers.arxiv_2604_00411
