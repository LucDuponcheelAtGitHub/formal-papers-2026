module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Ho Bae, "A resolution of Erdős Problem
   #190 via Erdős-Lovász, BCT, and Baker-Harman-Pintz", arXiv:2604.20588,
   https://arxiv.org/abs/2604.20588. Original paper copyright (c) 2026 Ji Ho Bae, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import PaperLib.NumberTheory.Sieve.ShortIntervalPrimes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# BCT Recurrence, Van der Waerden Monotonicity, and Baker–Harman–Pintz Prime Existence

This module formalizes the restricted Blankenship–Cummings–Taranchuk (BCT) blow-up recurrence,
color-count monotonicity of van der Waerden numbers, and the short-interval prime existence
consequences of the Baker–Harman–Pintz theorem from Section 2.2 and Section 3.2 of
`arXiv:2604.20588`.

## Main declarations

- `Papers.arxiv_2604_20588.bctBlowupColoring`: the BCT `r`-coloring of `Fin (p * M)` constructed
  from a base `(r - 1)`-coloring of `Fin M`.
- `Papers.arxiv_2604_20588.bct_vanDerWaerden_recurrence`,
  `Papers.arxiv_2604_20588.bct_vanDerWaerden_sub_one_ge`: the restricted BCT recurrence
  `W(r, k) > p * (W(r - 1, k) - 1)` for `p` prime, `2 ≤ r ≤ p`, and `p ≤ k` (proved under standard
  Lean axioms).
- `Papers.arxiv_2604_20588.vanDerWaerden_mono_of_two_le`: monotonicity `W(r, k) ≤ W(r', k)` for
  `2 ≤ r ≤ r'` (proved under standard Lean axioms).
- `Papers.arxiv_2604_20588.xBHP`, `Papers.arxiv_2604_20588.kBHP`,
  `Papers.arxiv_2604_20588.bhp_prime_gap_exists`,
  `Papers.arxiv_2604_20588.exists_prime_sub_one_rpow_of_kBHP_le`: the Baker–Harman–Pintz
  threshold `x_BHP`, `k_BHP := ⌈x_BHP⌉₊ + 1`, and prime `p* ∈ [k - 1 - (k - 1)^0.525, k - 1]` for
  `k ≥ k_BHP` (via `PaperLib.Nat.exists_prime_Ioc_sub_rpow`, derived from the axiomatized
  Baker–Harman–Pintz theorem `PaperLib.Nat.baker_harman_pintz_short_interval_primes`).
- `Papers.arxiv_2604_20588.bct_chain_iter`: iterated BCT product
  `p ^ (p - r₀) * (W(r₀, k) - 1) ≤ W(p, k) - 1` (proved under standard Lean axioms).

## Source correspondence

- `erdos_190_proof.tex` (`arXiv:2604.20588`):
  - `\label{thm:BCT}`, `\label{eq:BCT}`, `\label{eq:decomp}`, `\label{eq:chi}`:
    `bctBlowupColoring`, `bct_vanDerWaerden_recurrence`, `bct_vanDerWaerden_sub_one_ge`.
  - `\label{thm:bhp}`: `xBHP`, `two_le_xBHP`, `bhp_prime_gap_exists`.
  - `\label{cor:bhp}`: `kBHP`, `three_le_kBHP`, `exists_prime_sub_one_rpow_of_kBHP_le`.
  - `\label{thm:monotone}`: `vanDerWaerden_mono_of_two_le`.
  - `\label{subsec:chain}` (`\label{eq:chain1}`): `bct_chain_iter`.
-/

public section

namespace Papers.arxiv_2604_20588

/-! ### 1. Restricted BCT Recurrence -/

/-- The BCT block blow-up `r`-coloring of `Fin (p * M)` constructed from a base `(r - 1)`-coloring
`χ₀ : Fin M → Fin (r - 1)`: writing `i = j * p + s` with `j < M` and `s < p`, block `j` assigns
color `r - 1` at offset `s = χ₀ j` and inherits `χ₀ j` elsewhere. -/
def bctBlowupColoring {p r M : ℕ} (hr : 2 ≤ r) (χ₀ : Fin M → Fin (r - 1))
    (i : Fin (p * M)) : Fin r :=
  let j : Fin M := ⟨i.1 / p, Nat.div_lt_of_lt_mul i.2⟩
  let s : ℕ := i.1 % p
  if s = (χ₀ j).1 then ⟨r - 1, by omega⟩ else Fin.castLE (by omega) (χ₀ j)

private lemma mod_eq_imp_eq_of_not_dvd {p a d : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ d)
    {l₁ l₂ : Fin p} (hle : l₁.1 ≤ l₂.1) (hmod : (a + l₁.1 * d) % p = (a + l₂.1 * d) % p) :
    l₁ = l₂ := by
  set r₁ := a + l₁.1 * d
  set r₂ := a + l₂.1 * d
  have hmul_sub : (l₂.1 - l₁.1) * d = r₂ - r₁ := by
    have h12 : l₁.1 * d ≤ l₂.1 * d := Nat.mul_le_mul_right d hle
    have hadd : r₁ + (l₂.1 - l₁.1) * d = r₂ := by
      calc
        r₁ + (l₂.1 - l₁.1) * d = a + (l₁.1 * d + (l₂.1 - l₁.1) * d) := by ring
        _ = a + (l₁.1 + (l₂.1 - l₁.1)) * d := by rw [← Nat.add_mul]
        _ = a + l₂.1 * d := by rw [Nat.add_sub_cancel' hle]
    omega
  have hr_le : r₁ ≤ r₂ := by
    have := Nat.mul_le_mul_right d hle
    omega
  have hdiv_le : r₁ / p ≤ r₂ / p := Nat.div_le_div_right hr_le
  have hdm1 : p * (r₁ / p) + r₁ % p = r₁ := Nat.div_add_mod r₁ p
  have hdm2 : p * (r₂ / p) + r₂ % p = r₂ := Nat.div_add_mod r₂ p
  have hdvd_diff : p ∣ r₂ - r₁ := by
    refine ⟨r₂ / p - r₁ / p, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hdvd_mul : p ∣ (l₂.1 - l₁.1) * d := hmul_sub ▸ hdvd_diff
  have hdvd_l : p ∣ l₂.1 - l₁.1 := (hp.dvd_mul.mp hdvd_mul).resolve_right hdvd
  have hdiff_zero : l₂.1 - l₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_l (by omega)
  exact Fin.ext (by omega)

private lemma mod_ap_surjective {p a d : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ d) :
    Function.Surjective (fun l : Fin p ↦ (⟨(a + l.1 * d) % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) := by
  refine Finite.injective_iff_surjective.mp fun l₁ l₂ heq ↦ ?_
  have hmod : (a + l₁.1 * d) % p = (a + l₂.1 * d) % p := congrArg Fin.val heq
  rcases le_total l₁.1 l₂.1 with hle | hle
  · exact mod_eq_imp_eq_of_not_dvd hp hdvd hle hmod
  · exact (mod_eq_imp_eq_of_not_dvd hp hdvd hle hmod.symm).symm

private lemma bctBlowupColoring_avoids_mono {p r k M : ℕ} (hp : p.Prime) (hr2 : 2 ≤ r)
    (hrp : r ≤ p) (hpk : p ≤ k) {χ₀ : Fin M → Fin (r - 1)}
    (hχ₀ : ¬ Nat.HasMonoArithProg M (fun _ ↦ k) χ₀) :
    ¬ Nat.HasMonoArithProg (p * M) (fun _ ↦ k) (bctBlowupColoring hr2 χ₀) := by
  rintro ⟨c_star, a, d, hd, hu⟩
  by_cases hdvd : p ∣ d
  · obtain ⟨q, rfl⟩ := hdvd
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    have hk_pos : 0 < k := lt_of_lt_of_le hp.pos hpk
    obtain ⟨h0_lt, h0_col⟩ := hu 0 hk_pos
    have ha_lt : a < p * M := by simpa using h0_lt
    have ha_div_lt : a / p < M := Nat.div_lt_of_lt_mul ha_lt
    have hstep_div : ∀ (u : ℕ) (hu_lt : u < k),
        (a + u * (p * q)) / p = a / p + u * q := fun u _ ↦ by
      have heq : a + u * (p * q) = a + (u * q) * p := by ring
      rw [heq, Nat.add_mul_div_right _ _ hp.pos]
    have hstep_mod : ∀ (u : ℕ), (a + u * (p * q)) % p = a % p := fun u ↦ by
      have heq : a + u * (p * q) = a + (u * q) * p := by ring
      rw [heq, Nat.add_mul_mod_self_right]
    by_cases hc_top : c_star.1 = r - 1
    · apply hχ₀
      refine ⟨χ₀ ⟨a / p, ha_div_lt⟩, a / p, q, hq_pos, fun u hu_lt ↦ ?_⟩
      obtain ⟨h_lt, h_col⟩ := hu u hu_lt
      have h_div_lt : (a + u * (p * q)) / p < M := Nat.div_lt_of_lt_mul h_lt
      have hj_lt : a / p + u * q < M := (hstep_div u hu_lt) ▸ h_div_lt
      have h_col' := h_col
      dsimp only [bctBlowupColoring] at h_col'
      split_ifs at h_col' with h_if
      · rw [hstep_mod] at h_if
        have h0_col' := h0_col
        dsimp only [bctBlowupColoring] at h0_col'
        split_ifs at h0_col' with h0_if
        · have h0_if' : a % p = (χ₀ ⟨a / p, ha_div_lt⟩).1 := by simpa using h0_if
          refine ⟨hj_lt, Fin.ext ?_⟩
          have hj_fin : (⟨a / p + u * q, hj_lt⟩ : Fin M) =
              ⟨(a + u * (p * q)) / p, h_div_lt⟩ := by
            ext; exact (hstep_div u hu_lt).symm
          rw [hj_fin, ← h_if, h0_if']
        · have heq_val := congrArg Fin.val h0_col'
          simp only [Fin.val_castLE] at heq_val
          have hlt_top : (χ₀ ⟨(a + 0 * (p * q)) / p,
              Nat.div_lt_of_lt_mul h0_lt⟩).1 < r - 1 := Fin.isLt _
          omega
      · have heq_val := congrArg Fin.val h_col'
        simp only [Fin.val_castLE] at heq_val
        have hlt_top : (χ₀ ⟨(a + u * (p * q)) / p, h_div_lt⟩).1 < r - 1 := Fin.isLt _
        omega
    · have hc_lt : c_star.1 < r - 1 := by omega
      apply hχ₀
      refine ⟨⟨c_star.1, hc_lt⟩, a / p, q, hq_pos, fun u hu_lt ↦ ?_⟩
      obtain ⟨h_lt, h_col⟩ := hu u hu_lt
      have h_div_lt : (a + u * (p * q)) / p < M := Nat.div_lt_of_lt_mul h_lt
      have hj_lt : a / p + u * q < M := (hstep_div u hu_lt) ▸ h_div_lt
      have h_col' := h_col
      dsimp only [bctBlowupColoring] at h_col'
      split_ifs at h_col' with h_if
      · have heq_val := congrArg Fin.val h_col'
        dsimp only at heq_val
        omega
      · have heq_val := congrArg Fin.val h_col'
        refine ⟨hj_lt, Fin.ext ?_⟩
        have hj_fin : (⟨a / p + u * q, hj_lt⟩ : Fin M) =
            ⟨(a + u * (p * q)) / p, h_div_lt⟩ := by
          ext; exact (hstep_div u hu_lt).symm
        rw [hj_fin]
        exact heq_val
  · have hsurj := mod_ap_surjective (a := a) hp hdvd
    by_cases hc_top : c_star.1 = r - 1
    · obtain ⟨l, hl⟩ := hsurj ⟨p - 1, Nat.sub_lt hp.pos Nat.zero_lt_one⟩
      have hl_mod : (a + l.1 * d) % p = p - 1 := congrArg Fin.val hl
      obtain ⟨h_lt, h_col⟩ := hu l.1 (lt_of_lt_of_le l.2 hpk)
      have h_div_lt : (a + l.1 * d) / p < M := Nat.div_lt_of_lt_mul h_lt
      have h_col' := h_col
      dsimp only [bctBlowupColoring] at h_col'
      split_ifs at h_col' with h_eq
      · have h_bound : (χ₀ ⟨(a + l.1 * d) / p, h_div_lt⟩).1 < r - 1 := Fin.isLt _
        omega
      · have heq_val := congrArg Fin.val h_col'
        simp only [Fin.val_castLE] at heq_val
        have h_bound : (χ₀ ⟨(a + l.1 * d) / p, h_div_lt⟩).1 < r - 1 := Fin.isLt _
        omega
    · have hc_lt : c_star.1 < r - 1 := by omega
      obtain ⟨l, hl⟩ := hsurj ⟨c_star.1, by omega⟩
      have hl_mod : (a + l.1 * d) % p = c_star.1 := congrArg Fin.val hl
      obtain ⟨h_lt, h_col⟩ := hu l.1 (lt_of_lt_of_le l.2 hpk)
      have h_div_lt : (a + l.1 * d) / p < M := Nat.div_lt_of_lt_mul h_lt
      have h_col' := h_col
      dsimp only [bctBlowupColoring] at h_col'
      split_ifs at h_col' with h_eq
      · have heq_val := congrArg Fin.val h_col'
        dsimp only at heq_val
        omega
      · have heq_val := congrArg Fin.val h_col'
        dsimp only [Fin.val_castLE] at heq_val
        omega

/-- **Restricted BCT recurrence** (Blankenship–Cummings–Taranchuk 2018, Theorem 2.1 restricted
form): for every prime `p`, every `r ≥ 2` with `r ≤ p`, and every `k` with `p ≤ k`,
`W(r, k) > p * (W(r - 1, k) - 1)`. Proved under standard Lean axioms. -/
theorem bct_vanDerWaerden_recurrence {p r k : ℕ} (hp : p.Prime) (hr2 : 2 ≤ r) (hrp : r ≤ p)
    (hpk : p ≤ k) :
    p * (Nat.vanDerWaerden (r - 1) k - 1) < Nat.vanDerWaerden r k := by
  set M := Nat.vanDerWaerden (r - 1) k - 1
  have hk2 : 2 ≤ k := le_trans hp.two_le hpk
  have hW_ge : 2 ≤ Nat.vanDerWaerden (r - 1) k :=
    le_trans hk2 (Nat.le_vanDerWaerden (by omega) k)
  have hM_lt : M < Nat.vanDerWaerden (r - 1) k := by omega
  rw [Nat.lt_vanDerWaerden_iff, Nat.not_isArithProgRamsey_iff] at hM_lt
  obtain ⟨χ₀, hχ₀⟩ := hM_lt
  rw [Nat.lt_vanDerWaerden_iff, Nat.not_isArithProgRamsey_iff]
  exact ⟨bctBlowupColoring hr2 χ₀, bctBlowupColoring_avoids_mono hp hr2 hrp hpk hχ₀⟩

/-- Subtracting `1` from the restricted BCT recurrence gives
`p * (W(r - 1, k) - 1) ≤ W(r, k) - 1`. -/
theorem bct_vanDerWaerden_sub_one_ge {p r k : ℕ} (hp : p.Prime) (hr2 : 2 ≤ r) (hrp : r ≤ p)
    (hpk : p ≤ k) :
    p * (Nat.vanDerWaerden (r - 1) k - 1) ≤ Nat.vanDerWaerden r k - 1 :=
  Nat.le_sub_one_of_lt (bct_vanDerWaerden_recurrence hp hr2 hrp hpk)

/-- **Iterated BCT chain**: for every prime `p`, `2 ≤ r₀ ≤ p`, and `p ≤ k`, iterating the
restricted BCT recurrence from `r₀` to `p` gives `p ^ (p - r₀) * (W(r₀, k) - 1) ≤ W(p, k) - 1`. -/
theorem bct_chain_iter {p r₀ k : ℕ} (hp : p.Prime) (hr₀ : 2 ≤ r₀) (hr₀p : r₀ ≤ p)
    (hpk : p ≤ k) :
    p ^ (p - r₀) * (Nat.vanDerWaerden r₀ k - 1) ≤ Nat.vanDerWaerden p k - 1 := by
  have hstep : ∀ d : ℕ, r₀ + d ≤ p →
      p ^ d * (Nat.vanDerWaerden r₀ k - 1) ≤ Nat.vanDerWaerden (r₀ + d) k - 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hle
      have hrec := bct_vanDerWaerden_sub_one_ge (p := p) (r := r₀ + d + 1) (k := k)
        hp (by omega) hle hpk
      have hrec' :
          p * (Nat.vanDerWaerden (r₀ + d) k - 1) ≤ Nat.vanDerWaerden (r₀ + d + 1) k - 1 := by
        simpa [Nat.add_sub_cancel] using hrec
      calc
        p ^ (d + 1) * (Nat.vanDerWaerden r₀ k - 1)
          = p * (p ^ d * (Nat.vanDerWaerden r₀ k - 1)) := by ring
        _ ≤ p * (Nat.vanDerWaerden (r₀ + d) k - 1) :=
            Nat.mul_le_mul_left p (ih (by omega))
        _ ≤ Nat.vanDerWaerden (r₀ + d + 1) k - 1 := hrec'
  have heq : r₀ + (p - r₀) = p := Nat.add_sub_cancel' hr₀p
  simpa [heq] using hstep (p - r₀) (by omega)

/-! ### 2. Monotonicity of van der Waerden Numbers -/

/-- **Monotonicity of `W(r, k)` in `r`**: for `2 ≤ r ≤ r'` and every `k`,
`W(r, k) ≤ W(r', k)`. Proved under standard Lean axioms. -/
theorem vanDerWaerden_mono_of_two_le {r r' : ℕ} (hr : 2 ≤ r) (hrr' : r ≤ r') (k : ℕ) :
    Nat.vanDerWaerden r k ≤ Nat.vanDerWaerden r' k :=
  Nat.vanDerWaerden_mono_left (by omega) hrr' k

/-! ### 3. Baker–Harman–Pintz Short-Interval Primes -/

/-- The Baker–Harman–Pintz threshold `x_BHP ≥ 2` extracted from
`PaperLib.Nat.exists_prime_Ioc_sub_rpow`. -/
noncomputable def xBHP : ℝ := Classical.choose PaperLib.Nat.exists_prime_Ioc_sub_rpow

/-- `2 ≤ xBHP`. -/
theorem two_le_xBHP : 2 ≤ xBHP :=
  (Classical.choose_spec PaperLib.Nat.exists_prime_Ioc_sub_rpow).1

/-- The Baker–Harman–Pintz integer threshold `k_BHP := ⌈x_BHP⌉₊ + 1`. -/
noncomputable def kBHP : ℕ := ⌈xBHP⌉₊ + 1

/-- `3 ≤ kBHP`. -/
theorem three_le_kBHP : 3 ≤ kBHP := by
  have hreal : (2 : ℝ) ≤ (⌈xBHP⌉₊ : ℝ) := two_le_xBHP.trans (Nat.le_ceil xBHP)
  have hceil : 2 ≤ ⌈xBHP⌉₊ := by exact_mod_cast hreal
  dsimp [kBHP]
  omega

/-- **Baker–Harman–Pintz prime-gap theorem**: for every `x ≥ xBHP`, the closed interval
`[x - x^0.525, x]` contains a prime `p`. Uses `PaperLib.Nat.exists_prime_Ioc_sub_rpow`. -/
theorem bhp_prime_gap_exists {x : ℝ} (hx : xBHP ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - x ^ (0.525 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, hgt, hle⟩ :=
    (Classical.choose_spec PaperLib.Nat.exists_prime_Ioc_sub_rpow).2 x hx
  have hexp : (0.525 : ℝ) = (21 : ℝ) / 40 := by norm_num
  exact ⟨p, hp, hexp ▸ hgt.le, hle⟩

/-- **Baker–Harman–Pintz prime existence below `k - 1`**: for every integer `k ≥ kBHP`, there
exists a prime `p*` satisfying `k - 1 - (k - 1)^0.525 ≤ p* ≤ k - 1`. -/
theorem exists_prime_sub_one_rpow_of_kBHP_le {k : ℕ} (hk : kBHP ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (k : ℝ) - 1 - ((k : ℝ) - 1) ^ (0.525 : ℝ) ≤ (p : ℝ) ∧ p ≤ k - 1 := by
  have hk3 : 3 ≤ k := le_trans three_le_kBHP hk
  have hx_ge : xBHP ≤ (k : ℝ) - 1 := by
    have hceil : (⌈xBHP⌉₊ : ℝ) ≤ (k : ℝ) - 1 := by
      have hk1 : ⌈xBHP⌉₊ ≤ k - 1 := by
        dsimp [kBHP] at hk
        omega
      have hcast : (⌈xBHP⌉₊ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
      exact hcast
    exact (Nat.le_ceil xBHP).trans hceil
  obtain ⟨p, hp, hlo, hhi⟩ := bhp_prime_gap_exists hx_ge
  refine ⟨p, hp, hlo, ?_⟩
  have hcast_hi : (p : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    exact hhi
  exact_mod_cast hcast_hi

end Papers.arxiv_2604_20588
