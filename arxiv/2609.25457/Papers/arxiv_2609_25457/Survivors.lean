module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_25457.Capacity
public import Papers.arxiv_2609_25457.PatternDensity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Uncovered Window Counts, Minimum Survivor Count, and Profile Stability

Formalizes the uncovered window finsets and counts $U_u$, the minimum uncovered-point count
$K_{d,r,q}(R)$, uniform window-count polynomial/logarithmic bounds, and the Lipschitz/derivative
stability estimates for $\Phi_s$ and $\Psi_s$ (Lemma 3.4) from Section 3.2 of Francesco Cellarosi,
*Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Uncovered window counts & $K_{d,r,q}(R)$**: `uncoveredFinset`, `uncoveredCount`,
  `minUncoveredCount`, `mem_uncoveredFinset_iff`, `mem_uncoveredFinset_iff_le`,
  `uncoveredFinset_congr`, `uncoveredCount_congr`, `uncoveredCount_anti_cutoff`,
  `minUncoveredCount_le_uncoveredCount`, `exists_uncoveredCount_eq_minUncoveredCount`,
  `prime_le_two_mul_rpow_inv_iff`, `exists_windowCount_asymp`.
- **Profile stability**: `c2Const`, `abs_Phi_add_sub_Phi_le`, `exists_abs_deriv_Psi_le`,
  `exists_abs_Psi_add_sub_Psi_le`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:Kdef}` (lines 1141–1148): `minUncoveredCount`, `minUncoveredCount_le_uncoveredCount`,
  `exists_uncoveredCount_eq_minUncoveredCount`, `prime_le_two_mul_rpow_inv_iff`.
- `\label{eq:sharp-truncated-count}` (lines 1172–1175): `uncoveredFinset`, `uncoveredCount`,
  `exists_windowCount_asymp`.
- `\label{lem:stability}` (`\label{eq:Phi-stability}`,
  lines 1454–1493): `c2Const`, `abs_Phi_add_sub_Phi_le`, `exists_abs_deriv_Psi_le`,
  `exists_abs_Psi_add_sub_Psi_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped BigOperators ENNReal Topology

/-! ### Uncovered window points, minimum uncovered count, and window asymptotics -/

section UncoveredDefs

/-- Membership in `primesUpTo ⌊u⌋₊` holds iff $(p : \mathbb{R}) \le u$ for all real $u$. -/
theorem mem_primesUpTo_floor_iff (p : Nat.Primes) (u : ℝ) :
    p ∈ primesUpTo ⌊u⌋₊ ↔ ((p : ℕ) : ℝ) ≤ u := by
  rw [mem_primesUpTo_iff]
  rcases le_or_gt 0 u with hu | hu
  · exact Nat.le_floor_iff hu
  · rw [Nat.floor_of_nonpos hu.le]
    have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd (hp_pos.trans_le h) (not_lt.mpr hu.le)⟩

/-- Equivalence $(p : \mathbb{R}) \le (2R)^{1/r} \iff p^r \le 2R$ for $r \ge 1$ and $R \ge 0$. -/
theorem prime_le_two_mul_rpow_inv_iff {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 ≤ R)
    (p : Nat.Primes) :
    ((p : ℕ) : ℝ) ≤ (2 * R) ^ (1 / (r : ℝ)) ↔ (((p : ℕ) ^ r : ℕ) : ℝ) ≤ 2 * R := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hp_nn : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2R_nn : 0 ≤ 2 * R := mul_nonneg zero_le_two hR
  rw [← Real.rpow_le_rpow_iff hp_nn (Real.rpow_nonneg h2R_nn _) hr_pos,
    ← Real.rpow_mul h2R_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
    Real.rpow_natCast, Nat.cast_pow]

/-- Window points in $P_{d,q}(R)$ avoiding the residue classes $v_p + (p^r\mathbb{Z})^d$ for all
primes $p \le u$. -/
noncomputable def uncoveredFinset (d r : ℕ) (q : ℝ≥0∞) (R u : ℝ)
    (v : ModelSpace d r) : Finset (Fin d → ℤ) :=
  (windowFinset d q R).filter fun n ↦
    ∀ p ∈ primesUpTo ⌊u⌋₊, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p

/-- Number $U_u$ of window points in $P_{d,q}(R)$ avoiding $v_p + (p^r\mathbb{Z})^d$ for all
primes $p \le u$. -/
noncomputable def uncoveredCount (d r : ℕ) (q : ℝ≥0∞) (R u : ℝ) (v : ModelSpace d r) : ℕ :=
  (uncoveredFinset d r q R u v).card

/-- Minimum number $K_{d,r,q}(R)$ of window points in $P_{d,q}(R)$ left uncovered after choosing
one residue class in $(\mathbb{Z}/p^r\mathbb{Z})^d$ for each prime $p \le (2R)^{1/r}$. -/
noncomputable def minUncoveredCount (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℕ :=
  let z : ℝ := (2 * R) ^ (1 / (r : ℝ))
  let S : Finset Nat.Primes := primesUpTo ⌊z⌋₊
  have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
    (fun w : (∀ p : S, PrimeCoord d r p.1) ↦
      uncoveredCount d r q R z (fun p ↦ if hp : p ∈ S then w ⟨p, hp⟩ else 0))

theorem uncoveredFinset_def (d r : ℕ) (q : ℝ≥0∞) (R u : ℝ) (v : ModelSpace d r) :
    uncoveredFinset d r q R u v = (windowFinset d q R).filter fun n ↦
      ∀ p ∈ primesUpTo ⌊u⌋₊, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by rfl

theorem uncoveredCount_def (d r : ℕ) (q : ℝ≥0∞) (R u : ℝ) (v : ModelSpace d r) :
    uncoveredCount d r q R u v = (uncoveredFinset d r q R u v).card := by rfl

theorem minUncoveredCount_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    minUncoveredCount d r q R =
      let z : ℝ := (2 * R) ^ (1 / (r : ℝ))
      let S : Finset Nat.Primes := primesUpTo ⌊z⌋₊
      have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (fun w : (∀ p : S, PrimeCoord d r p.1) ↦
          uncoveredCount d r q R z (fun p ↦ if hp : p ∈ S then w ⟨p, hp⟩ else 0)) := by rfl

@[simp, grind =]
theorem mem_uncoveredFinset_iff {d r : ℕ} {q : ℝ≥0∞} {R u : ℝ} {v : ModelSpace d r}
    {n : Fin d → ℤ} :
    n ∈ uncoveredFinset d r q R u v ↔
      n ∈ windowFinset d q R ∧
        ∀ p ∈ primesUpTo ⌊u⌋₊, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by
  simp [uncoveredFinset]

/-- Characterization of `uncoveredFinset` directly in terms of $(p : \mathbb{R}) \le u$. -/
theorem mem_uncoveredFinset_iff_le {d r : ℕ} {q : ℝ≥0∞} {R u : ℝ} {v : ModelSpace d r}
    {n : Fin d → ℤ} :
    n ∈ uncoveredFinset d r q R u v ↔
      n ∈ windowFinset d q R ∧
        ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ≤ u →
          (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by
  rw [mem_uncoveredFinset_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun p ↦
    imp_congr_left (mem_primesUpTo_floor_iff p u)

/-- `uncoveredFinset` depends on `v p` only for primes $p \le u$. -/
theorem uncoveredFinset_congr {d r : ℕ} {q : ℝ≥0∞} {R u : ℝ} {v₁ v₂ : ModelSpace d r}
    (hv : ∀ p ∈ primesUpTo ⌊u⌋₊, v₁ p = v₂ p) :
    uncoveredFinset d r q R u v₁ = uncoveredFinset d r q R u v₂ := by
  ext n
  simp only [mem_uncoveredFinset_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun p ↦ imp_congr_right fun hp ↦ by rw [hv p hp]

/-- `uncoveredCount` depends on `v p` only for primes $p \le u$. -/
theorem uncoveredCount_congr {d r : ℕ} {q : ℝ≥0∞} {R u : ℝ} {v₁ v₂ : ModelSpace d r}
    (hv : ∀ p ∈ primesUpTo ⌊u⌋₊, v₁ p = v₂ p) :
    uncoveredCount d r q R u v₁ = uncoveredCount d r q R u v₂ :=
  congrArg Finset.card (uncoveredFinset_congr hv)

/-- Increasing the prime cutoff shrinks the uncovered window finset. -/
theorem uncoveredFinset_anti_cutoff {d r : ℕ} {q : ℝ≥0∞} {R u₁ u₂ : ℝ} (hu : u₁ ≤ u₂)
    (v : ModelSpace d r) :
    uncoveredFinset d r q R u₂ v ⊆ uncoveredFinset d r q R u₁ v := by
  intro n hn
  rw [mem_uncoveredFinset_iff_le] at hn ⊢
  exact ⟨hn.1, fun p hp ↦ hn.2 p (hp.trans hu)⟩

/-- Increasing the prime cutoff decreases the uncovered window count. -/
theorem uncoveredCount_anti_cutoff {d r : ℕ} {q : ℝ≥0∞} {R u₁ u₂ : ℝ} (hu : u₁ ≤ u₂)
    (v : ModelSpace d r) :
    uncoveredCount d r q R u₂ v ≤ uncoveredCount d r q R u₁ v :=
  Finset.card_le_card (uncoveredFinset_anti_cutoff hu v)

/-- `minUncoveredCount` is a lower bound for `uncoveredCount` at cutoff $z = (2R)^{1/r}$. -/
theorem minUncoveredCount_le_uncoveredCount (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (v : ModelSpace d r) :
    minUncoveredCount d r q R ≤ uncoveredCount d r q R ((2 * R) ^ (1 / (r : ℝ))) v := by
  let z : ℝ := (2 * R) ^ (1 / (r : ℝ))
  let S : Finset Nat.Primes := primesUpTo ⌊z⌋₊
  have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  let w : ∀ p : S, PrimeCoord d r p.1 := fun p ↦ v p.1
  have hle : minUncoveredCount d r q R ≤
      uncoveredCount d r q R z (fun p ↦ if hp : p ∈ S then w ⟨p, hp⟩ else 0) :=
    Finset.inf'_le _ (Finset.mem_univ w)
  refine hle.trans_eq (uncoveredCount_congr fun p hp ↦ ?_)
  simp [S, w, hp]

/-- `minUncoveredCount` is attained by some configuration $v \in \Omega_{d,r}$. -/
theorem exists_uncoveredCount_eq_minUncoveredCount (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    ∃ v : ModelSpace d r,
      uncoveredCount d r q R ((2 * R) ^ (1 / (r : ℝ))) v = minUncoveredCount d r q R := by
  let z : ℝ := (2 * R) ^ (1 / (r : ℝ))
  let S : Finset Nat.Primes := primesUpTo ⌊z⌋₊
  have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' ⟨(0 : ∀ p : S, PrimeCoord d r p.1),
    Finset.mem_univ _⟩ (fun w : (∀ p : S, PrimeCoord d r p.1) ↦
      uncoveredCount d r q R z (fun p ↦ if hp : p ∈ S then w ⟨p, hp⟩ else 0))
  exact ⟨fun p ↦ if hp : p ∈ S then w ⟨p, hp⟩ else 0, hw.symm⟩

/-- Uniform polynomial and logarithmic sandwich for $N_{d,q}(R)$ for large $R$, independent of
$1 \le q \le \infty$. -/
theorem exists_windowCount_asymp {d : ℕ} (hd : 1 ≤ d) :
    ∃ (R₁ c_d C_d : ℝ), 3 ≤ R₁ ∧ 0 < c_d ∧ 0 < C_d ∧
      ∀ {R : ℝ}, R₁ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
        c_d * R ^ d ≤ (windowCount d q R : ℝ) ∧
        (windowCount d q R : ℝ) ≤ C_d * R ^ d ∧
        R ≤ (windowCount d q R : ℝ) ∧
        Real.log R ≤ Real.log (windowCount d q R : ℝ) ∧
        Real.log (windowCount d q R : ℝ) ≤ 3 * (d : ℝ) * Real.log R := by
  let R₁ : ℝ := max 3 (d.factorial : ℝ)
  let c_d : ℝ := 1 / (d.factorial : ℝ)
  let C_d : ℝ := (4 : ℝ) ^ d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  refine ⟨R₁, c_d, C_d, le_max_left _ _, by positivity, by positivity, fun {R} hR {q} hq ↦ ?_⟩
  have hR3 : 3 ≤ R := (le_max_left 3 _).trans hR
  have hR0 : 0 ≤ R := by linarith
  have hR_fac : (d.factorial : ℝ) ≤ R := (le_max_right 3 _).trans hR
  have hd_le_fac : (d : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial d
  have hδ_le : deltaConst d q ≤ R / 2 :=
    (deltaConst_le_half_dim hd hq).trans (by linarith)
  have hsand := lattice_sandwich (d := d) hq hR0
  have hlo : c_d * R ^ d ≤ (windowCount d q R : ℝ) := by
    have hhalf_le : R / 2 ≤ max 0 (R - deltaConst d q) :=
      (by linarith : R / 2 ≤ R - deltaConst d q).trans (le_max_right _ _)
    calc c_d * R ^ d
        = ((2 : ℝ) ^ d / (d.factorial : ℝ)) * (R / 2) ^ d := by
            simp only [c_d, div_pow]; field_simp [hfac_pos.ne']
      _ ≤ unitBallVol d q * (max 0 (R - deltaConst d q)) ^ d :=
            mul_le_mul (two_pow_div_factorial_le_unitBallVol d hq)
              (pow_le_pow_left₀ (by positivity) hhalf_le d) (by positivity)
              (unitBallVol_pos d q).le
      _ ≤ (windowCount d q R : ℝ) := hsand.1
  have hhi : (windowCount d q R : ℝ) ≤ C_d * R ^ d := by
    have hadd_le : R + deltaConst d q ≤ 2 * R := by linarith
    calc (windowCount d q R : ℝ)
        ≤ unitBallVol d q * (R + deltaConst d q) ^ d := hsand.2
      _ ≤ (2 : ℝ) ^ d * (2 * R) ^ d :=
            mul_le_mul (unitBallVol_le_two_pow d hq)
              (pow_le_pow_left₀ (add_nonneg hR0 (deltaConst_nonneg d q)) hadd_le d)
              (pow_nonneg (add_nonneg hR0 (deltaConst_nonneg d q)) d) (by positivity)
      _ = C_d * R ^ d := by
            simp only [C_d, ← mul_pow]
            congr 1; ring
  have hR_le_N : R ≤ (windowCount d q R : ℝ) := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simpa [c_d] using hlo
    · have hpow : (d.factorial : ℝ) ≤ R ^ (d - 1) := by
        calc (d.factorial : ℝ) ≤ R ^ 1 := by simpa using hR_fac
          _ ≤ R ^ (d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have hRd : R * (d.factorial : ℝ) ≤ R ^ d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left hpow hR0
      have hR_le_cd : R ≤ c_d * R ^ d := by
        simp only [c_d, one_div]
        rw [inv_mul_eq_div, le_div_iff₀ hfac_pos]
        exact hRd
      exact hR_le_cd.trans hlo
  have hlog_lo : Real.log R ≤ Real.log (windowCount d q R : ℝ) :=
    Real.log_le_log (by linarith) hR_le_N
  have hlog_hi : Real.log (windowCount d q R : ℝ) ≤ 3 * (d : ℝ) * Real.log R := by
    have h4_le : (4 : ℝ) ≤ R ^ 2 := by nlinarith
    have hCd_le : C_d * R ^ d ≤ R ^ (3 * d) := by
      calc C_d * R ^ d = (4 : ℝ) ^ d * R ^ d := rfl
        _ ≤ (R ^ 2) ^ d * R ^ d :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h4_le d) (pow_nonneg hR0 d)
        _ = R ^ (3 * d) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have hN_pos : (0 : ℝ) < (windowCount d q R : ℝ) := by linarith
    calc Real.log (windowCount d q R : ℝ)
        ≤ Real.log (R ^ (3 * d)) := Real.log_le_log hN_pos (hhi.trans hCd_le)
      _ = 3 * (d : ℝ) * Real.log R := by rw [Real.log_pow]; push_cast; ring
  exact ⟨hlo, hhi, hR_le_N, hlog_lo, hlog_hi⟩

end UncoveredDefs

/-! ### Stability of $\Phi_s$ and $\Psi_s$ (Lemma 3.4) -/

section Stability

/-- The Lipschitz constant $C_2(s) = 6s$ in Lemma 3.4. -/
def c2Const (s : ℕ) : ℝ := 6 * (s : ℝ)

theorem c2Const_def (s : ℕ) : c2Const s = 6 * (s : ℝ) := by rfl

private lemma one_third_lt_log_three_halves : (1 / 3 : ℝ) < Real.log (3 / 2) := by
  have hexp : (3 / 2 : ℝ)⁻¹ < Real.exp (-(1 / 3)) := by
    have h := Real.add_one_lt_exp (by norm_num : (-(1 / 3 : ℝ)) ≠ 0)
    linarith
  rw [Real.exp_neg, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)] at hexp
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma hasDerivAt_Phi (s : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (Phi s)
      ((s - 1) * (Real.log x + 1) + s * (Real.log (Real.log x) + 1 / Real.log x)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hd_xlog : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
    have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    field_simp [hx0]
  have hd_xloglog : HasDerivAt (fun y : ℝ ↦ y * Real.log (Real.log y))
      (Real.log (Real.log x) + 1 / Real.log x) x := by
    have hll : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log y)) ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log hlog_pos.ne').comp x (Real.hasDerivAt_log hx0)
    have h := (hasDerivAt_id' x).mul hll
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    field_simp [hx0, hlog_pos.ne']
  have hsum := (hd_xlog.const_mul (s - 1)).add (hd_xloglog.const_mul s)
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  simp only [Phi_def, Pi.add_apply]
  ring

private lemma abs_deriv_Phi_le {s : ℕ} (hs : 2 ≤ s) {K x : ℝ} (hK : 3 ≤ K)
    (hx_lo : K / 2 ≤ x) (hx_hi : x ≤ 3 * K / 2) :
    |( ((s : ℝ) - 1) * (Real.log x + 1) +
        (s : ℝ) * (Real.log (Real.log x) + 1 / Real.log x) )| ≤
      c2Const s * Real.log K := by
  have hx_ge : (3 / 2 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set t : ℝ := Real.log x
  have ht_gt : (1 / 3 : ℝ) < t :=
    one_third_lt_log_three_halves.trans_le (Real.log_le_log (by norm_num) hx_ge)
  have ht_pos : 0 < t := by linarith
  have hlogK_gt : 1 < Real.log K := one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK)
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h_inv_add : 1 ≤ Real.log t + 1 / t := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv, ← one_div] at h
    linarith
  have h_log_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have h_pos : 0 < ((s : ℝ) - 1) * (t + 1) + (s : ℝ) * (Real.log t + 1 / t) := by nlinarith
  have h_upper1 : ((s : ℝ) - 1) * (t + 1) + (s : ℝ) * (Real.log t + 1 / t) ≤
      (s : ℝ) * (2 * t + 1 / t) := by nlinarith
  have h_2t_le : 2 * t ≤ 3 * Real.log K := by
    have hpow : x ^ 2 ≤ K ^ 3 := by
      calc x ^ 2 ≤ (3 * K / 2) ^ 2 := pow_le_pow_left₀ hx0.le hx_hi 2
        _ = (9 / 4 : ℝ) * K ^ 2 := by ring
        _ ≤ K * K ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
        _ = K ^ 3 := by ring
    have hlog_pow := Real.log_le_log (pow_pos hx0 2) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    exact hlog_pow
  have h_inv_le : 1 / t ≤ 3 * Real.log K := by
    have h1 : 1 / t < 3 := (div_lt_iff₀ ht_pos).mpr (by linarith)
    linarith
  rw [abs_of_pos h_pos, c2Const_def]
  nlinarith

/-- Stability of $\Phi_s$ (`eq:Phi-stability` in Lemma 3.4): for $s \ge 2$, $K \ge 3$, and
$|E| \le K / 2$, $|\Phi_s(K + E) - \Phi_s(K)| \le C_2(s) |E| \log K$ with $C_2(s) = 6s$. -/
theorem abs_Phi_add_sub_Phi_le {s : ℕ} (hs : 2 ≤ s) {K E : ℝ} (hK : 3 ≤ K)
    (hE : |E| ≤ K / 2) :
    |Phi (s : ℝ) (K + E) - Phi (s : ℝ) K| ≤ c2Const s * |E| * Real.log K := by
  let I : Set ℝ := Set.Icc (K / 2) (3 * K / 2)
  have hE_bounds := abs_le.mp hE
  have hK_mem : K ∈ I := ⟨by linarith, by linarith⟩
  have hKE_mem : K + E ∈ I := ⟨by linarith, by linarith⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Phi (s : ℝ)) (C := c2Const s * Real.log K) (s := I)
    (fun x hx ↦ (hasDerivAt_Phi (s : ℝ) (by linarith [hx.1])).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_deriv_Phi_le hs hK hx.1 hx.2)
    (convex_Icc _ _) hK_mem hKE_mem
  simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hmvt

private lemma hasDerivAt_Psi (s : ℝ) {x : ℝ} (hx : 1 < x) :
    let c_s := Real.log (Iconst s) + 1 + bconst s
    HasDerivAt (Psi s)
      ((s - 1) * (Real.log x + 1) + s * (Real.log (Real.log x) + 1 / Real.log x) - betaconst s +
        s * ((Real.log (Real.log x) - c_s) / Real.log x +
          (1 - Real.log (Real.log x) + c_s) / (Real.log x) ^ 2)) x := by
  intro c_s
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
  have hd_u : HasDerivAt (fun y : ℝ ↦ y / Real.log y)
      ((Real.log x - 1) / (Real.log x) ^ 2) x := by
    have h := (hasDerivAt_id' x).div (Real.hasDerivAt_log hx0) hlog_ne
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    field_simp [hx0, hlog_ne]
  have hd_v : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log y) - c_s)
      ((Real.log x)⁻¹ * x⁻¹) x := by
    simpa using ((Real.hasDerivAt_log hlog_ne).comp x (Real.hasDerivAt_log hx0)).sub_const c_s
  have hd_prod : HasDerivAt (fun y : ℝ ↦ (y / Real.log y) * (Real.log (Real.log y) - c_s))
      ((Real.log (Real.log x) - c_s) / Real.log x +
        (1 - Real.log (Real.log x) + c_s) / (Real.log x) ^ 2) x := by
    have h := hd_u.mul hd_v
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    field_simp [hx0, hlog_ne]
    ring
  have hd_all := ((hasDerivAt_Phi s hx).sub ((hasDerivAt_id' x).const_mul (betaconst s))).add
    (hd_prod.const_mul s)
  rw [mul_one] at hd_all
  refine hd_all.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  simp only [Psi_def, c_s, Pi.add_apply, Pi.sub_apply]
  ring

private lemma exists_abs_deriv_Psi_le_three_halves {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, (3 / 2 : ℝ) ≤ x →
      DifferentiableAt ℝ (Psi (s : ℝ)) x ∧ |deriv (Psi (s : ℝ)) x| ≤ C * Real.log x := by
  let c_s : ℝ := Real.log (Iconst (s : ℝ)) + 1 + bconst (s : ℝ)
  let C : ℝ := 118 * (s : ℝ) + 3 * |betaconst (s : ℝ)| + 36 * (s : ℝ) * |c_s|
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {x} hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hd := hasDerivAt_Psi (s : ℝ) hx1
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  set t : ℝ := Real.log x
  have ht_gt : (1 / 3 : ℝ) < t :=
    one_third_lt_log_three_halves.trans_le (Real.log_le_log (by norm_num) hx)
  have ht_pos : 0 < t := by linarith
  have hinv_le : 1 / t ≤ 3 := (div_le_iff₀ ht_pos).mpr (by linarith)
  have hinv2_le : 1 / t ^ 2 ≤ 9 := by
    have hsq : (1 / 9 : ℝ) ≤ t ^ 2 := by nlinarith
    exact (div_le_iff₀ (sq_pos_of_pos ht_pos)).mpr (by nlinarith)
  have habs_logt : |Real.log t| ≤ 6 * t := by
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [abs_of_nonneg (Real.log_nonneg ht1)]
      linarith [Real.log_le_sub_one_of_pos ht_pos]
    · rw [abs_of_neg (Real.log_neg ht_pos ht1), ← Real.log_inv]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      have hinv3 : t⁻¹ < 3 := by
        simpa [one_div] using (div_lt_iff₀ ht_pos).mpr (by linarith : 1 < 3 * t)
      linarith
  have ht1 : |((s : ℝ) - 1) * (t + 1)| ≤ 4 * (s : ℝ) * t := by
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have ht2 : |(s : ℝ) * (Real.log t + 1 / t)| ≤ 15 * (s : ℝ) * t := by
    rw [abs_mul, abs_of_pos hs_pos]
    have htri := abs_add_le (Real.log t) (1 / t)
    rw [abs_of_pos (one_div_pos.mpr ht_pos)] at htri
    have hsum : |Real.log t + 1 / t| ≤ 15 * t := by linarith
    nlinarith
  have ht3 : |betaconst (s : ℝ)| ≤ 3 * |betaconst (s : ℝ)| * t := by
    nlinarith [abs_nonneg (betaconst (s : ℝ))]
  have h_div1 : |(Real.log t - c_s) / t| ≤ 18 * t + 9 * |c_s| * t := by
    rw [abs_div, abs_of_pos ht_pos]
    have htri : |Real.log t - c_s| ≤ 6 * t + |c_s| := by
      have h := abs_sub (Real.log t) c_s; linarith
    have h1 : |Real.log t - c_s| / t ≤ 6 + |c_s| * (1 / t) := by
      calc |Real.log t - c_s| / t ≤ (6 * t + |c_s|) / t := div_le_div_of_nonneg_right htri ht_pos.le
        _ = 6 + |c_s| * (1 / t) := by field_simp [ht_pos.ne']
    have h2 : |c_s| * (1 / t) ≤ |c_s| * 3 :=
      mul_le_mul_of_nonneg_left hinv_le (abs_nonneg c_s)
    nlinarith [abs_nonneg c_s]
  have h_div2 : |(1 - Real.log t + c_s) / t ^ 2| ≤ 81 * t + 27 * |c_s| * t := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
    have htri1 := abs_sub (1 : ℝ) (Real.log t)
    have htri2 := abs_add_le (1 - Real.log t) c_s
    rw [abs_one] at htri1
    have hnum : |1 - Real.log t + c_s| ≤ 1 + 6 * t + |c_s| := by linarith
    have h1 : |1 - Real.log t + c_s| / t ^ 2 ≤ (1 + 6 * t + |c_s|) * (1 / t ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    have h2 : (1 + 6 * t + |c_s|) * (1 / t ^ 2) ≤ (1 + 6 * t + |c_s|) * 9 :=
      mul_le_mul_of_nonneg_left hinv2_le (by positivity)
    nlinarith [abs_nonneg c_s]
  have ht4 : |(s : ℝ) * ((Real.log t - c_s) / t + (1 - Real.log t + c_s) / t ^ 2)| ≤
      (99 * (s : ℝ) + 36 * (s : ℝ) * |c_s|) * t := by
    rw [abs_mul, abs_of_pos hs_pos]
    have htri := abs_add_le ((Real.log t - c_s) / t) ((1 - Real.log t + c_s) / t ^ 2)
    have hsum : |(Real.log t - c_s) / t + (1 - Real.log t + c_s) / t ^ 2| ≤
        99 * t + 36 * |c_s| * t := by linarith
    nlinarith
  let A := ((s : ℝ) - 1) * (t + 1)
  let B := (s : ℝ) * (Real.log t + 1 / t)
  let D := (s : ℝ) * ((Real.log t - c_s) / t + (1 - Real.log t + c_s) / t ^ 2)
  have htri_all : |A + B - betaconst (s : ℝ) + D| ≤ |A| + |B| + |betaconst (s : ℝ)| + |D| := by
    have h1 := abs_add_le (A + B - betaconst (s : ℝ)) D
    have h2 := abs_sub (A + B) (betaconst (s : ℝ))
    have h3 := abs_add_le A B
    linarith
  dsimp only [A, B, D, C] at htri_all ⊢
  nlinarith

/-- Derivative bound for $\Psi_s$ (`eq:Psi-derivative` in Lemma 3.4): for $s \ge 2$, there exists
$C > 0$ such that for all $x \ge 3$, $\Psi_s$ is differentiable at $x$ and
$|\Psi_s'(x)| \le C \log x$. -/
theorem exists_abs_deriv_Psi_le {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 3 ≤ x →
      DifferentiableAt ℝ (Psi (s : ℝ)) x ∧ |deriv (Psi (s : ℝ)) x| ≤ C * Real.log x := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_deriv_Psi_le_three_halves hs
  exact ⟨C, hC, fun {x} hx ↦ hbound (by linarith)⟩

/-- Mean-value stability of $\Psi_s$ around $K \ge 3$: for $s \ge 2$, there exists $C > 0$ such
that $|\Psi_s(K + E) - \Psi_s(K)| \le C |E| \log K$ whenever $K \ge 3$ and $|E| \le K / 2$. -/
theorem exists_abs_Psi_add_sub_Psi_le {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K E : ℝ}, 3 ≤ K → |E| ≤ K / 2 →
      |Psi (s : ℝ) (K + E) - Psi (s : ℝ) K| ≤ C * |E| * Real.log K := by
  obtain ⟨C₀, hC₀, hderiv⟩ := exists_abs_deriv_Psi_le_three_halves hs
  refine ⟨2 * C₀, mul_pos two_pos hC₀, fun {K E} hK hE ↦ ?_⟩
  let I : Set ℝ := Set.Icc (K / 2) (3 * K / 2)
  have hE_bounds := abs_le.mp hE
  have hK_mem : K ∈ I := ⟨by linarith, by linarith⟩
  have hKE_mem : K + E ∈ I := ⟨by linarith, by linarith⟩
  have hbound_I : ∀ x ∈ I, |deriv (Psi (s : ℝ)) x| ≤ (2 * C₀ * Real.log K) := by
    intro x hx
    have hx_ge : (3 / 2 : ℝ) ≤ x := by linarith [hx.1]
    have hx0 : 0 < x := by linarith
    have hlogx_le : Real.log x ≤ 2 * Real.log K := by
      have hpow : x ≤ K ^ 2 := by nlinarith [hx.2]
      calc Real.log x ≤ Real.log (K ^ 2) := Real.log_le_log hx0 hpow
        _ = 2 * Real.log K := by rw [Real.log_pow]; push_cast; ring
    calc |deriv (Psi (s : ℝ)) x|
        ≤ C₀ * Real.log x := (hderiv hx_ge).2
      _ ≤ C₀ * (2 * Real.log K) := mul_le_mul_of_nonneg_left hlogx_le hC₀.le
      _ = 2 * C₀ * Real.log K := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Psi (s : ℝ)) (C := 2 * C₀ * Real.log K) (s := I)
    (fun x hx ↦ ((hderiv (by linarith [hx.1])).1.hasDerivAt).hasDerivWithinAt)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hbound_I x hx)
    (convex_Icc _ _) hK_mem hKE_mem
  simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hmvt

end Stability

end Papers.arxiv_2609_25457
