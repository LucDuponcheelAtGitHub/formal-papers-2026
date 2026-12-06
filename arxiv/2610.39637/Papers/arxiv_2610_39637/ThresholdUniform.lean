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

public import PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2610_39637.TwistedDiscrepancy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Super-Logarithmic Twisted Discrepancy and Uniform Threshold Counterexample

This module completes the formalization of Section 6 (`sections/integers_A.tex`) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`):

* **Super-logarithmic twisted discrepancy (`prop_TD`)**: constructs an irrational `α : ℝ` and a
  monotone sequence `1 ≤ N_1 ≤ N_2 ≤ ⋯` such that `S_{α, 1/6}(M) ≥ i log M` for all `i ≥ 1` and all
  `M ≥ N_i`, proved under standard Lean axioms by nested rational perturbations in `𝒬`.
* **Uniform threshold counterexample (`thm_u32a_b`, `thm_u32a`, `rem_u32a_iii`)**: constructs
  `uniformThresholdSet ⊆ posNatSet` and a non-decreasing unbounded `uniformPsi : ℕ → ℝ` with
  `|A ∩ [1, N]| ≥ (3 / 4) N + ψ(N) log N` for all sufficiently large `N` and `B + B ⊈ A` for every
  infinite `B ⊆ posNatSet`, proved under standard Lean axioms, together with the `o(N)` truncation
  `min(ψ(N), log N)`.
* **Exact lower natural density `3 / 4` (`rem_u32a_ii`)**: combines the constructive lower bound
  `d̲(A) ≥ 3 / 4` with the Kousek-Radić unshifted sumset theorem
  (`Nat.kousek_radic_unrestricted_sumset_of_three_quarters_lt`) to prove
  `Dynamics.lowerNaturalDensity uniformThresholdSet = 3 / 4`.

## Source correspondence
* `sections/integers_A.tex`:
  `\label{IA:prop:TD}` (`prop_TD`), `\label{IA:thm:u32a}` and `\label{IA:it:u32a-all}`
  (`thm_u32a_b`, `thm_u32a`), `\label{IA:rem:u32a}` (`rem_u32a_ii`, `rem_u32a_iii`).

## Formalization Notes
None.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2610_39637

/-! ### 1. Inductive Perturbation Step and Irrational Limit (`prop_TD`) -/

/-- Combined inductive step from `lem_TD3` and `lem_TD4`: given `θ ∈ 𝒬` with `G(θ) > c log 2` and
`S_θ(M) ≥ c log M` for `M ≥ N₀`, for any target gain `C'` and step bound `δ > 0` there exists
`θ' ∈ 𝒬` with `2 q ≤ q'`, `θ < θ' ≤ θ + δ`, `C' < G(θ')`, agreement `r_{θ'} = r_θ` on `[0, X₀)`,
and `S_{θ'}(M) ≥ c log M` for `M ≥ N₀`. -/
theorem exists_dyadicThreeRat_step {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) {c : ℝ} (hc : 0 ≤ c)
    {N₀ : ℕ} (X₀ : ℕ) (hG : c * Real.log 2 < dyadicGain θ)
    (hS : ∀ M : ℕ, N₀ ≤ M → c * Real.log (M : ℝ) ≤ twistedSumSix θ M)
    (C' δ : ℝ) (hδ : 0 < δ) :
    ∃ θ' : ℝ, θ' ∈ dyadicThreeRatSet ∧
      2 * dyadicThreeDen θ ≤ dyadicThreeDen θ' ∧
      θ < θ' ∧ θ' ≤ θ + δ ∧
      C' < dyadicGain θ' ∧
      (∀ n : ℤ, 0 ≤ n → n < (X₀ : ℤ) → twistedTerm θ' n = twistedTerm θ n) ∧
      (∀ M : ℕ, N₀ ≤ M → c * Real.log (M : ℝ) ≤ twistedSumSix θ' M) := by
  obtain ⟨hp, -⟩ := dyadicThreeRatSet_spec hθ
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = dyadicThreeDen θ := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h, h = q - dyadicThreeNum θ := ⟨_, rfl⟩
  have hq6 : 6 ≤ q := by
    rw [hq_def, dyadicThreeDen_def, ← hp_def]
    rw [← hp_def] at hp
    have h2p : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  set K : ℝ := max C' (c * Real.log 2)
  set s : ℕ := 2 * (⌈K⌉₊ + h + q + 3)
  obtain ⟨m, hm_def⟩ : ∃ m, m = p + 2 * s := ⟨_, rfl⟩
  have hm : dyadicThreeExp θ ≤ m := by omega
  have hpar : m ≡ dyadicThreeExp θ [MOD 2] := by
    rw [← hp_def, hm_def]
    change (p + 2 * s) % 2 = p % 2
    omega
  have hgain_m : K < ((q : ℝ) * 2 ^ m) / 12 - (h : ℝ) - (q : ℝ) - 2 := by
    have hs_lt : s < 2 ^ m :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := s))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hs_r : (s : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hs_lt
    have hs_def : (s : ℝ) = 2 * ((⌈K⌉₊ : ℝ) + (h : ℝ) + (q : ℝ) + 3) := by
      simp only [s]
      push_cast
      ring
    have hKc := Nat.le_ceil K
    have hq6_r : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq6
    nlinarith
  have hm_gain : c * Real.log 2 ≤
      ((dyadicThreeDen θ : ℝ) * 2 ^ m) / 12 -
        ((dyadicThreeDen θ - dyadicThreeNum θ : ℕ) : ℝ) - (dyadicThreeDen θ : ℝ) - 2 := by
    rw [← hq_def, ← hh_def]
    exact (le_max_right C' (c * Real.log 2)).trans hgain_m.le
  have hev := lem_TD4 hθ hc hG hS hm hpar hm_gain (X₀ := X₀)
  rw [eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  obtain ⟨b, hb_def⟩ : ∃ b, b = dyadicPerturbNum θ m := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁_def⟩ : ∃ T₁, T₁ = max T₀ (⌈(b : ℝ) / ((q : ℝ) * δ)⌉₊ + 1) := ⟨_, rfl⟩
  have hT₁_pos : T₁ ∈ posNatSet := mem_posNatSet_iff.mpr (by omega)
  obtain ⟨hR1, hb_pos, _, hmem', _, hden', _, hgain_eq, hdelta_lb⟩ :=
    lem_TD3 hθ hm hpar hT₁_pos
  obtain ⟨hagree, hS'⟩ := hT₀ T₁ (by rw [hT₁_def]; exact le_max_left _ _)
  obtain ⟨R, hR_def⟩ : ∃ R, R = dyadicPerturbOrder θ m := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = dyadicPerturbExp θ m T₁ := ⟨_, rfl⟩
  rw [← hR_def] at hR1
  rw [← hb_def] at hb_pos
  rw [← hq_def, ← hd_def] at hden'
  rw [← hq_def, ← hh_def] at hdelta_lb
  have hd_formula : d = m + 2 * R * T₁ := by rw [hd_def, dyadicPerturbExp_def, ← hR_def]
  have hT1 : 1 ≤ T₁ := mem_posNatSet_iff.mp hT₁_pos
  have hd1 : 1 ≤ d := by rw [hd_formula]; nlinarith
  obtain ⟨θ', hθ'_def⟩ : ∃ θ', θ' = dyadicPerturb θ m T₁ := ⟨_, rfl⟩
  rw [← hθ'_def] at hmem' hden' hgain_eq hdelta_lb hagree hS'
  have hθ'_shift : θ' = θ + (b : ℝ) / ((q : ℝ) * (2 ^ d : ℝ)) := by
    rw [hθ'_def, dyadicPerturb_eq_add hθ m T₁, ← hb_def, ← hq_def, ← hd_def]
  refine ⟨θ', hmem', ?_, ?_, ?_, ?_, hagree, hS'⟩
  · rw [← hq_def, hden']
    have h2d : 2 ≤ 2 ^ d := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    nlinarith
  · rw [hθ'_shift]
    have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hpos_div : (0 : ℝ) < (b : ℝ) / ((q : ℝ) * (2 ^ d : ℝ)) := by positivity
    linarith
  · rw [hθ'_shift]
    have hd_ge : ⌈(b : ℝ) / ((q : ℝ) * δ)⌉₊ < 2 ^ d := by
      have hT_le : T₁ ≤ d := by rw [hd_formula]; nlinarith
      have hlt_pow := Nat.lt_two_pow_self (n := d)
      have hceil_le : ⌈(b : ℝ) / ((q : ℝ) * δ)⌉₊ < T₁ := by omega
      omega
    have hd_r : (b : ℝ) / ((q : ℝ) * δ) ≤ (2 : ℝ) ^ d := by
      have h1 := Nat.le_ceil ((b : ℝ) / ((q : ℝ) * δ))
      have h2 : (⌈(b : ℝ) / ((q : ℝ) * δ)⌉₊ : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast hd_ge
      linarith
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqδ : (0 : ℝ) < (q : ℝ) * δ := by positivity
    rw [div_le_iff₀ hqδ] at hd_r
    rw [add_le_add_iff_left, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hgain_eq]
    have hCK : C' ≤ K := le_max_left _ _
    linarith

/-- Eventual logarithmic growth of `twistedSumSix θ` whenever `θ ∈ 𝒬` has `G(θ) > c log 2`. -/
theorem eventually_twistedSumSix_ge_log {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) {c : ℝ}
    (hc : 0 ≤ c) (hG : c * Real.log 2 < dyadicGain θ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → c * Real.log (M : ℝ) ≤ twistedSumSix θ M := by
  obtain ⟨_, hD_le, _, hpow, _⟩ := lem_TD0 hθ
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = dyadicThreeDen θ := ⟨_, rfl⟩
  rw [← hp_def] at hpow
  rw [← hq_def] at hD_le
  set g : ℝ := dyadicGain θ - c * Real.log 2
  have hg : 0 < g := by simp only [g]; linarith
  set K : ℝ := c * ((p : ℝ) + 1) * Real.log 2 + (q : ℝ) / 2 - twistedSumSix θ (2 ^ p)
  set j₁ : ℕ := p + ⌈K / g⌉₊
  have hB_nat : ∀ u v : ℕ, |∑ n ∈ Finset.Ico u v, twistedTerm θ (n : ℤ)| ≤ (q : ℝ) / 2 := by
    intro u v
    have hsum : ∑ n ∈ Finset.Ico u v, twistedTerm θ (n : ℤ) =
        ∑ n ∈ Finset.Ico (u : ℤ) (v : ℤ), twistedTerm θ n := by
      rcases le_or_gt u v with huv | hgt
      · obtain ⟨len, rfl⟩ : ∃ len : ℕ, v = u + len := ⟨v - u, by omega⟩
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hint : ∀ (u₀ : ℤ) (m : ℕ),
            ∑ n ∈ Finset.Ico u₀ (u₀ + (m : ℤ)), twistedTerm θ n =
              ∑ i ∈ Finset.range m, twistedTerm θ (u₀ + (i : ℤ)) := by
          intro u₀ m
          induction m with
          | zero => simp
          | succ m ih =>
            have hsp : Finset.Ico u₀ (u₀ + ((m + 1 : ℕ) : ℤ)) =
                insert (u₀ + (m : ℤ)) (Finset.Ico u₀ (u₀ + (m : ℤ))) := by
              ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
        push_cast
        rw [hint]
      · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
          Finset.sum_empty, Finset.sum_empty]
    rw [hsum]
    exact (abs_sum_Ico_le_intervalDiscrepancy hθ u v).trans hD_le
  refine ⟨2 ^ j₁, Nat.one_le_two_pow, fun M hM ↦ ?_⟩
  rw [twistedSumSix_eq_twistedSum]
  refine twistedSum_growth (fun n : ℕ ↦ twistedTerm θ (n : ℤ)) hB_nat j₁
    (fun j hj ↦ ?_) hc hG.le ?_ M hM
  · rw [← twistedSumSix_eq_twistedSum, ← twistedSumSix_eq_twistedSum,
      hpow j (by omega), hpow j₁ (by omega),
      Nat.cast_sub (by omega : p ≤ j), Nat.cast_sub (by omega : p ≤ j₁), Nat.cast_sub hj]
    ring
  · rw [← twistedSumSix_eq_twistedSum, hpow j₁ (by omega), show j₁ - p = ⌈K / g⌉₊ by omega]
    have h1 := Nat.le_ceil (K / g)
    rw [div_le_iff₀ hg] at h1
    have hj₁_r : (j₁ : ℝ) = (p : ℝ) + (⌈K / g⌉₊ : ℝ) := by simp only [j₁]; push_cast; ring
    rw [hj₁_r]
    simp only [K, g] at h1
    nlinarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.exp_one_lt_d9, Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    (by norm_num)]

private lemma dyadicThreeRat_two_one_mem : dyadicThreeRat 2 1 ∈ dyadicThreeRatSet :=
  dyadicThreeRat_mem_dyadicThreeRatSet (by norm_num) (by norm_num) (by norm_num) (by decide)

private lemma dyadicGain_two_one : dyadicGain (dyadicThreeRat 2 1) = 2 := by
  obtain ⟨hexp, -, -⟩ := dyadicThreeExp_num_den_eq (p := 2) (a := 1)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  rw [dyadicGain_def, dyadicDelta_def, hexp]
  have hterm : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ 2) (2 ^ (2 + 1)),
      twistedTerm (dyadicThreeRat 2 1) (n : ℤ) = 1 / 2 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by norm_num at hn1; exact hn1)
    have h7 : (n : ℝ) ≤ 7 := by
      have hn7 : n ≤ 7 := by norm_num at hn2; omega
      exact_mod_cast hn7
    rw [twistedTerm_natCast, dyadicThreeRat_def,
      sawtoothHalf_of_mem_Ico (by norm_num; nlinarith) (by norm_num; nlinarith),
      ite_eq_left ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩]
  rw [Finset.sum_congr rfl hterm]
  norm_num

private structure TDState where
  θ : ℝ
  N : ℕ

private noncomputable def TDState.width (s : TDState) : ℝ :=
  1 / (2 * (dyadicThreeDen s.θ : ℝ) * (s.N : ℝ))

private def TDState.Inv (k : ℕ) (s : TDState) : Prop :=
  s.θ ∈ dyadicThreeRatSet ∧ 1 ≤ s.N ∧
    ((k : ℝ) + 2) * Real.log 2 < dyadicGain s.θ ∧
    ∀ M : ℕ, s.N ≤ M → ((k : ℝ) + 1) * Real.log (M : ℝ) ≤ twistedSumSix s.θ M

private def TDState.Rel (k : ℕ) (s t : TDState) : Prop :=
  2 * dyadicThreeDen s.θ ≤ dyadicThreeDen t.θ ∧
    s.θ < t.θ ∧ t.θ ≤ s.θ + s.width / 2 ∧
    s.N + 1 ≤ t.N ∧
    (∀ n : ℤ, 0 ≤ n → n < (s.N : ℤ) → twistedTerm t.θ n = twistedTerm s.θ n) ∧
    ∀ M : ℕ, s.N ≤ M → ((k : ℝ) + 1) * Real.log (M : ℝ) ≤ twistedSumSix t.θ M

private lemma TDState.width_pos {s : TDState} (hθ : s.θ ∈ dyadicThreeRatSet) (hN : 1 ≤ s.N) :
    0 < s.width := by
  obtain ⟨hp, -⟩ := dyadicThreeRatSet_spec hθ
  rw [TDState.width, dyadicThreeDen_def]
  have hN_r : (0 : ℝ) < (s.N : ℝ) := by exact_mod_cast hN
  positivity

private lemma TDState.exists_init : ∃ s : TDState, s.Inv 0 := by
  have hl2 := log_two_lt_one
  have hmem := dyadicThreeRat_two_one_mem
  obtain ⟨N, hN1, hN⟩ := eventually_twistedSumSix_ge_log hmem (c := 1) zero_le_one
    (by rw [dyadicGain_two_one]; linarith)
  refine ⟨⟨dyadicThreeRat 2 1, N⟩, hmem, hN1, ?_, ?_⟩
  · rw [dyadicGain_two_one]
    push_cast
    linarith
  · intro M hM
    simpa using hN M hM

private lemma TDState.exists_next (k : ℕ) (s : TDState) (h : s.Inv k) :
    ∃ t : TDState, t.Inv (k + 1) ∧ s.Rel k t := by
  obtain ⟨hθ, hN, hG, hS⟩ := h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 < s.width / 2 := half_pos (TDState.width_pos hθ hN)
  obtain ⟨θ', hθ', hden', hlt, hle, hG', hagree, hS'⟩ :=
    exists_dyadicThreeRat_step hθ (c := (k : ℝ) + 1) (by positivity) s.N (by nlinarith) hS
      ((((k + 1 : ℕ) : ℝ) + 2) * Real.log 2) (s.width / 2) hw
  obtain ⟨N', hN'1, hN'⟩ := eventually_twistedSumSix_ge_log hθ'
    (c := ((k + 1 : ℕ) : ℝ) + 1) (by positivity) (by push_cast at hG' ⊢; nlinarith)
  exact ⟨⟨θ', max N' (s.N + 1)⟩,
    ⟨hθ', (Nat.le_add_left 1 s.N).trans (le_max_right _ _), hG',
      fun M hM ↦ hN' M ((le_max_left _ _).trans hM)⟩,
    hden', hlt, hle, le_max_right _ _, hagree, hS'⟩

private noncomputable def tdSeq : (k : ℕ) → {s : TDState // s.Inv k}
  | 0 => ⟨TDState.exists_init.choose, TDState.exists_init.choose_spec⟩
  | k + 1 =>
    ⟨(TDState.exists_next k (tdSeq k).1 (tdSeq k).2).choose,
      (TDState.exists_next k (tdSeq k).1 (tdSeq k).2).choose_spec.1⟩

private lemma tdSeq_rel (k : ℕ) : TDState.Rel k (tdSeq k).1 (tdSeq (k + 1)).1 :=
  (TDState.exists_next k (tdSeq k).1 (tdSeq k).2).choose_spec.2

private noncomputable def thK (k : ℕ) : ℝ := (tdSeq k).1.θ
private noncomputable def wK (k : ℕ) : ℝ := (tdSeq k).1.width
private noncomputable def NK (k : ℕ) : ℕ := (tdSeq k).1.N

private lemma thK_mem (k : ℕ) : thK k ∈ dyadicThreeRatSet := (tdSeq k).2.1
private lemma NK_pos (k : ℕ) : 1 ≤ NK k := (tdSeq k).2.2.1
private lemma wK_pos (k : ℕ) : 0 < wK k := TDState.width_pos (thK_mem k) (NK_pos k)
private lemma NK_succ (k : ℕ) : NK k + 1 ≤ NK (k + 1) := (tdSeq_rel k).2.2.2.1

private lemma NK_mono : Monotone NK :=
  monotone_nat_of_le_succ fun k ↦ by have h := NK_succ k; omega

private lemma NK_ge (k : ℕ) : k + 1 ≤ NK k := by
  induction k with
  | zero => exact NK_pos 0
  | succ k ih => have h := NK_succ k; omega

private lemma wK_succ (k : ℕ) : wK (k + 1) ≤ wK k / 2 := by
  have hden := (tdSeq_rel k).1
  have hN := NK_succ k
  dsimp only [wK, TDState.width]
  have hden_r : 2 * (dyadicThreeDen (tdSeq k).1.θ : ℝ) ≤
      (dyadicThreeDen (tdSeq (k + 1)).1.θ : ℝ) := by exact_mod_cast hden
  have hN_r : ((tdSeq k).1.N : ℝ) ≤ ((tdSeq (k + 1)).1.N : ℝ) := by
    have hle : (tdSeq k).1.N ≤ (tdSeq (k + 1)).1.N := by dsimp only [NK] at hN; omega
    exact_mod_cast hle
  have hN0 : (0 : ℝ) < ((tdSeq k).1.N : ℝ) := by exact_mod_cast NK_pos k
  have hq0 : (0 : ℝ) < (dyadicThreeDen (tdSeq k).1.θ : ℝ) := by
    obtain ⟨hp, -⟩ := dyadicThreeRatSet_spec (thK_mem k)
    rw [dyadicThreeDen_def]
    positivity
  have hN1 : (0 : ℝ) < ((tdSeq (k + 1)).1.N : ℝ) := by linarith
  have hq1 : (0 : ℝ) < (dyadicThreeDen (tdSeq (k + 1)).1.θ : ℝ) := by linarith
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

private lemma thK_succ (k : ℕ) : thK k < thK (k + 1) ∧ thK (k + 1) ≤ thK k + wK k / 2 :=
  ⟨(tdSeq_rel k).2.1, (tdSeq_rel k).2.2.1⟩

private lemma thK_nest {k j : ℕ} (h : k ≤ j) :
    thK k ≤ thK j ∧ thK j + wK j ≤ thK k + wK k := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j hkj ih =>
    have h1 := thK_succ j
    have h2 := wK_succ j
    constructor <;> linarith [ih.1, ih.2, wK_pos j]

private lemma thK_bddAbove : BddAbove (Set.range thK) :=
  ⟨thK 0 + wK 0, by
    rintro _ ⟨j, rfl⟩
    have hn := thK_nest (Nat.zero_le j)
    linarith [wK_pos j]⟩

/-- Irrational limit `α = sup_k θ_k` witnessing super-logarithmic twisted discrepancy
(`prop_TD`). -/
noncomputable def uniformAlpha : ℝ := ⨆ k : ℕ, thK k

/-- Cutoff sequence `N_i` associated with `uniformAlpha` in `prop_TD`. -/
noncomputable def uniformCutoffSeq (i : ℕ) : ℕ := NK (i - 1)

private lemma thK_le_uniformAlpha (k : ℕ) : thK k ≤ uniformAlpha :=
  le_ciSup thK_bddAbove k

private lemma uniformAlpha_le (k : ℕ) : uniformAlpha ≤ thK k + wK k := by
  refine ciSup_le fun j ↦ ?_
  rcases le_total k j with h | h
  · have hn := thK_nest h
    linarith [wK_pos j]
  · have hn := (thK_nest h).1
    linarith [wK_pos k]

private lemma twistedTerm_uniformAlpha (k : ℕ) :
    ∀ n : ℕ, n < NK k → twistedTerm uniformAlpha (n : ℤ) = twistedTerm (thK k) (n : ℤ) := by
  intro n hn
  refine lem_TD2 (thK_mem k) (thK_le_uniformAlpha k) (Int.natCast_nonneg n) ?_
  have hN0 : (0 : ℝ) < (NK k : ℝ) := by exact_mod_cast NK_pos k
  have hn' : (n : ℝ) < (NK k : ℝ) := by exact_mod_cast hn
  have hw := wK_pos k
  have hq0 : (0 : ℝ) < (dyadicThreeDen (thK k) : ℝ) := by
    obtain ⟨hp, -⟩ := dyadicThreeRatSet_spec (thK_mem k)
    rw [dyadicThreeDen_def]
    positivity
  have h1 : (n : ℝ) * (uniformAlpha - thK k) ≤ (n : ℝ) * wK k :=
    mul_le_mul_of_nonneg_left (by linarith [uniformAlpha_le k]) (Nat.cast_nonneg n)
  have h2 : (n : ℝ) * wK k < (NK k : ℝ) * wK k := mul_lt_mul_of_pos_right hn' hw
  have h3 : (NK k : ℝ) * wK k = 1 / (2 * (dyadicThreeDen (thK k) : ℝ)) := by
    dsimp only [wK, TDState.width, NK, thK] at hN0 ⊢
    field_simp
  have h4 : 1 / (2 * (dyadicThreeDen (thK k) : ℝ)) < 1 / (dyadicThreeDen (thK k) : ℝ) :=
    one_div_lt_one_div_of_lt hq0 (by linarith)
  push_cast
  linarith

/-- `uniformAlpha` is irrational. -/
theorem irrational_uniformAlpha : Irrational uniformAlpha := by
  rintro ⟨r, hr⟩
  have hα : uniformAlpha = (r.num : ℝ) / (r.den : ℝ) := by rw [← hr, Rat.cast_def]
  set k := r.den
  obtain ⟨hp, -, -, -, -, hθ_eq⟩ := dyadicThreeRatSet_spec (thK_mem k)
  obtain ⟨q, hq_def⟩ : ∃ q, q = dyadicThreeDen (thK k) := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = dyadicThreeNum (thK k) := ⟨_, rfl⟩
  have hθ_qa : thK k = (a : ℝ) / (q : ℝ) := by
    rw [hθ_eq, ← ha_def, hq_def, dyadicThreeDen_def, dyadicThreeRat_def]
  have hD : (0 : ℝ) < (k : ℝ) := by exact_mod_cast r.den_pos
  have hq : (0 : ℝ) < (q : ℝ) := by
    rw [hq_def, dyadicThreeDen_def]
    positivity
  have hpos : 0 < uniformAlpha - thK k := by
    linarith [(thK_succ k).1, thK_le_uniformAlpha (k + 1)]
  have hN0 : (0 : ℝ) < (NK k : ℝ) := by exact_mod_cast NK_pos k
  have hX : ((r.num * (q : ℤ) - (a : ℤ) * (k : ℤ) : ℤ) : ℝ) =
      (uniformAlpha - thK k) * (k : ℝ) * (q : ℝ) := by
    rw [hα, hθ_qa]
    push_cast
    field_simp
  have hX1 : (1 : ℝ) ≤ ((r.num * (q : ℤ) - (a : ℤ) * (k : ℤ) : ℤ) : ℝ) := by
    have h0 : (0 : ℝ) < ((r.num * (q : ℤ) - (a : ℤ) * (k : ℤ) : ℤ) : ℝ) := by
      rw [hX]
      positivity
    have hz : (0 : ℤ) < r.num * (q : ℤ) - (a : ℤ) * (k : ℤ) := by exact_mod_cast h0
    exact_mod_cast hz
  have hup : (uniformAlpha - thK k) * (k : ℝ) * (q : ℝ) ≤ wK k * (k : ℝ) * (q : ℝ) := by
    have hal := uniformAlpha_le k
    gcongr
    linarith
  have hw_eq : wK k * (k : ℝ) * (q : ℝ) = (k : ℝ) / (2 * (NK k : ℝ)) := by
    dsimp only [wK, TDState.width, NK, thK] at hq_def hq hN0 ⊢
    rw [← hq_def]
    field_simp
  have hNk : (k : ℝ) + 1 ≤ (NK k : ℝ) := by exact_mod_cast NK_ge k
  have hlt1 : (k : ℝ) / (2 * (NK k : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- Monotonicity of `uniformCutoffSeq`. -/
theorem monotone_uniformCutoffSeq : Monotone uniformCutoffSeq :=
  fun _ _ hij ↦ NK_mono (by omega)

/-- Positivity `1 ≤ uniformCutoffSeq i` for every `i : ℕ`. -/
theorem one_le_uniformCutoffSeq (i : ℕ) : 1 ≤ uniformCutoffSeq i :=
  NK_pos _

/-- Super-logarithmic lower bound `i log M ≤ S_{α, 1/6}(M)` for `M ≥ uniformCutoffSeq i`
(`i ≥ 1`). -/
theorem uniformCutoffSeq_twistedDiscrepancy_le {i M : ℕ} (hi : 1 ≤ i)
    (hM : uniformCutoffSeq i ≤ M) :
    (i : ℝ) * Real.log (M : ℝ) ≤ twistedDiscrepancy uniformAlpha (1 / 6) M := by
  classical
  dsimp only [uniformCutoffSeq] at hM
  have hex : ∃ k : ℕ, M < NK k := ⟨M, by have h := NK_ge M; omega⟩
  set k₁ := Nat.find hex
  have hk₁ : M < NK k₁ := Nat.find_spec hex
  have hk₁i : i ≤ k₁ := by
    by_contra hc
    have hle : NK k₁ ≤ NK (i - 1) := NK_mono (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k₁ = k + 1 := ⟨k₁ - 1, by omega⟩
  have hkM : NK k ≤ M := not_lt.mp (Nat.find_min hex (show k < k₁ by omega))
  rw [hk] at hk₁
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (NK_pos k).trans hkM
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
  have heq : twistedDiscrepancy uniformAlpha (1 / 6) M = twistedSumSix (thK (k + 1)) M := by
    rw [← twistedSumSix_def, twistedSumSix_eq_twistedSum, twistedSumSix_eq_twistedSum]
    exact twistedSum_congr fun n _ hnM ↦ twistedTerm_uniformAlpha (k + 1) n (hnM.trans hk₁)
  rw [heq]
  have hgrow := (tdSeq_rel k).2.2.2.2.2 M hkM
  have hik : (i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show i ≤ k + 1 by omega)
  exact (mul_le_mul_of_nonneg_right hik hlog).trans hgrow

/-- Super-logarithmic twisted discrepancy (`prop_TD`, Subsection 6.2): there exist an irrational
`α : ℝ` and a monotone sequence `1 ≤ N_1 ≤ N_2 ≤ ⋯` such that `S_{α, 1/6}(M) ≥ i log M` for all
`i ≥ 1` and all `M ≥ N_i`. Proved under standard Lean axioms. -/
theorem prop_TD :
    ∃ α : ℝ, Irrational α ∧ ∃ N : ℕ → ℕ, Monotone N ∧ (∀ i : ℕ, 1 ≤ i → 1 ≤ N i) ∧
      ∀ i : ℕ, 1 ≤ i → ∀ M : ℕ, N i ≤ M →
        (i : ℝ) * Real.log (M : ℝ) ≤ twistedDiscrepancy α (1 / 6) M :=
  ⟨uniformAlpha, irrational_uniformAlpha, uniformCutoffSeq, monotone_uniformCutoffSeq,
    fun i _ ↦ one_le_uniformCutoffSeq i, fun _ hi _ hM ↦
      uniformCutoffSeq_twistedDiscrepancy_le hi hM⟩

/-! ### 2. Uniform Threshold Counterexample (`thm_u32a_b`, `thm_u32a`) and Remarks -/

/-- Discrete growth profile `ψ_0(M) = max {i ≤ M : N_i ≤ M}` (or `0` if none). -/
noncomputable def uniformPsi0 (M : ℕ) : ℕ :=
  Nat.findGreatest (fun i ↦ uniformCutoffSeq i ≤ M) M

private lemma uniformPsi0_mono : Monotone uniformPsi0 :=
  fun _ _ h ↦ Nat.findGreatest_mono (fun _ hi ↦ hi.trans h) h

private lemma le_uniformPsi0 {i M : ℕ} (h1 : uniformCutoffSeq i ≤ M) (h2 : i ≤ M) :
    i ≤ uniformPsi0 M :=
  Nat.le_findGreatest h2 h1

private lemma uniformPsi0_spec {M : ℕ} (h : uniformPsi0 M ≠ 0) :
    uniformCutoffSeq (uniformPsi0 M) ≤ M :=
  Nat.findGreatest_of_ne_zero (P := fun i ↦ uniformCutoffSeq i ≤ M) (n := M) rfl h

/-- Gap half-widths `w_i = max(1, min(⌊2^i / 4⌋, ⌊ψ_0(2^{i-1}) / 16⌋))` for the punctured rotation
block set. -/
noncomputable def uniformGapWidth (i : ℕ) : ℕ :=
  max 1 (min (2 ^ i / 4) (uniformPsi0 (2 ^ (i - 1)) / 16))

private lemma uniformGapWidth_le_pow {i : ℕ} (hi : 1 ≤ i) :
    uniformGapWidth i ≤ 2 ^ (i - 1) := by
  have h1 : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
  have h2 : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
  dsimp only [uniformGapWidth]
  have h3 : min (2 ^ i / 4) (uniformPsi0 (2 ^ (i - 1)) / 16) ≤ 2 ^ i / 4 := min_le_left _ _
  omega

private lemma uniformGapWidth_le_psi0 {i M : ℕ} (hM : 2 ^ (i - 1) ≤ M)
    (h16 : 16 ≤ uniformPsi0 M) :
    uniformGapWidth i ≤ uniformPsi0 M / 16 := by
  have h1 := uniformPsi0_mono hM
  dsimp only [uniformGapWidth]
  have h2 : min (2 ^ i / 4) (uniformPsi0 (2 ^ (i - 1)) / 16) ≤
      uniformPsi0 (2 ^ (i - 1)) / 16 := min_le_right _ _
  have h3 : uniformPsi0 (2 ^ (i - 1)) / 16 ≤ uniformPsi0 M / 16 := Nat.div_le_div_right h1
  omega

private lemma tendsto_uniformGapWidth : Tendsto uniformGapWidth atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨uniformCutoffSeq (16 * K) + 16 * K + K + 2, fun i hi ↦ ?_⟩
  have h1 : uniformCutoffSeq (16 * K) + 16 * K ≤ 2 ^ (i - 1) := by
    have hpow := Nat.lt_two_pow_self (n := i - 1)
    omega
  have h2 : 16 * K ≤ uniformPsi0 (2 ^ (i - 1)) := le_uniformPsi0 (by omega) (by omega)
  have h3 : 4 * K ≤ 2 ^ i := by
    have hsplit : 2 ^ i = 4 * 2 ^ (i - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    have hpow := Nat.lt_two_pow_self (n := i - 2)
    omega
  dsimp only [uniformGapWidth]
  have hmin : K ≤ min (2 ^ i / 4) (uniformPsi0 (2 ^ (i - 1)) / 16) :=
    le_min (by omega) (by omega)
  exact hmin.trans (le_max_right _ _)

/-- Explicit set `A = (2ℕ - 1) ∪ 2E ⊆ posNatSet` witnessing Theorem `thm_u32a_b`. -/
noncomputable def uniformThresholdSet : Set ℕ :=
  parityThresholdSet (rotBlockSet uniformAlpha (1 / 6) uniformGapWidth)

lemma uniformThresholdSet_def :
    uniformThresholdSet =
      parityThresholdSet (rotBlockSet uniformAlpha (1 / 6) uniformGapWidth) := by
  rfl

/-- Unbounded non-decreasing excess multiplier `ψ(N) = ψ_0(⌊N / 2⌋ + 1) / 4`. -/
noncomputable def uniformPsi (N : ℕ) : ℝ :=
  (uniformPsi0 (N / 2 + 1) : ℝ) / 4

lemma uniformPsi_def (N : ℕ) :
    uniformPsi N = (uniformPsi0 (N / 2 + 1) : ℝ) / 4 := by
  rfl

/-- `uniformThresholdSet` is contained in `posNatSet`. -/
theorem uniformThresholdSet_subset_posNatSet : uniformThresholdSet ⊆ posNatSet :=
  parityThresholdSet_subset_posNatSet (rotBlockSet_subset_posNatSet _ _ _)

/-- Nonnegativity `0 ≤ uniformPsi N`. -/
theorem uniformPsi_nonneg (N : ℕ) : 0 ≤ uniformPsi N := by
  rw [uniformPsi_def]
  positivity

/-- Monotonicity of `uniformPsi`. -/
theorem monotone_uniformPsi : Monotone uniformPsi := by
  intro N N' h
  rw [uniformPsi_def, uniformPsi_def]
  have hm := uniformPsi0_mono (show N / 2 + 1 ≤ N' / 2 + 1 by omega)
  gcongr

/-- Unboundedness of `uniformPsi`. -/
theorem not_bddAbove_range_uniformPsi : ¬ BddAbove (Set.range uniformPsi) := by
  rintro ⟨C, hC⟩
  set i := ⌈4 * C⌉₊ + 1
  have h1 := hC ⟨2 * (uniformCutoffSeq i + i), rfl⟩
  have h2 : i ≤ uniformPsi0 (2 * (uniformCutoffSeq i + i) / 2 + 1) :=
    le_uniformPsi0 (by omega) (by omega)
  have h3 : (i : ℝ) ≤ (uniformPsi0 (2 * (uniformCutoffSeq i + i) / 2 + 1) : ℝ) := by
    exact_mod_cast h2
  have h4 := Nat.le_ceil (4 * C)
  have h5 : (i : ℝ) = (⌈4 * C⌉₊ : ℝ) + 1 := by simp only [i]; push_cast; ring
  rw [uniformPsi_def] at h1
  linarith

/-- Divergence `uniformPsi N → ∞` as `N → ∞`. -/
theorem tendsto_uniformPsi_atTop : Tendsto uniformPsi atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro C
  have hnot := not_bddAbove_range_uniformPsi
  rw [not_bddAbove_iff] at hnot
  obtain ⟨_, ⟨N₀, rfl⟩, hgt⟩ := hnot C
  exact ⟨N₀, fun N hN ↦ hgt.le.trans (monotone_uniformPsi hN)⟩

/-- Sumset avoidance: no infinite `B ⊆ ℕ` satisfies `B + B ⊆ uniformThresholdSet`. -/
theorem uniformThresholdSet_not_sumset {B : Set ℕ} (hB : B.Infinite) :
    ¬ (B + B ⊆ uniformThresholdSet) := by
  intro hBA
  obtain ⟨D, hD, t, ht, hDE⟩ :=
    (lem_parity (rotBlockSet_subset_posNatSet uniformAlpha (1 / 6) uniformGapWidth)).1 B hB hBA
  exact prop_rot uniformAlpha (1 / 6) uniformGapWidth tendsto_uniformGapWidth hD ht hDE

/-- Eventual super-logarithmic excess `|A ∩ [1, N]| ≥ (3 / 4) N + ψ(N) log N` for
`A = uniformThresholdSet` and `ψ = uniformPsi`. -/
theorem uniformThresholdSet_prefixCardIcc_eventually :
    ∀ᶠ N : ℕ in atTop,
      (3 / 4 : ℝ) * (N : ℝ) + uniformPsi N * Real.log (N : ℝ) ≤
        (Dynamics.prefixCardIcc uniformThresholdSet N : ℝ) := by
  set E := rotBlockSet uniformAlpha (1 / 6) uniformGapWidth
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := log_two_lt_one
  have hE_bound : ∀ M : ℕ, uniformCutoffSeq 16 + 16 ≤ M →
      ((M : ℝ) - 1) / 2 + (uniformPsi0 M : ℝ) * Real.log (M : ℝ) / 2 + 1 ≤
        ((E ∩ Set.Ico 1 M).ncard : ℝ) := by
    intro M hM
    set ψ := uniformPsi0 M
    have hψ16 : 16 ≤ ψ := le_uniformPsi0 (by omega) (by omega)
    have hSM := uniformCutoffSeq_twistedDiscrepancy_le (i := ψ) (by omega)
      (uniformPsi0_spec (by omega))
    set K := Nat.log 2 M + 1
    have hK : ∀ i : ℕ, 1 ≤ i → (2 : ℤ) ^ i - (uniformGapWidth i : ℤ) < (M : ℤ) → i ≤ K := by
      intro i hi hlt
      have hw_le := uniformGapWidth_le_pow hi
      have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
      have hpow_z : ((2 : ℕ) ^ i : ℤ) = (2 : ℤ) ^ i := by push_cast; rfl
      have hle_M : 2 ^ (i - 1) ≤ M := by omega
      have hlog_le : i - 1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) hle_M
      omega
    have hex := lem_excess_le_Icc uniformAlpha (1 / 6) uniformGapWidth (by omega : 1 ≤ M) K hK
    have hsum : ∑ i ∈ Finset.Icc 1 K, (2 * uniformGapWidth i : ℝ) ≤
        (K : ℝ) * (2 * ((ψ / 16 : ℕ) : ℝ)) := by
      have hterm : ∀ i ∈ Finset.Icc 1 K,
          (2 * uniformGapWidth i : ℝ) ≤ 2 * ((ψ / 16 : ℕ) : ℝ) := by
        intro i hi
        obtain ⟨_, hiK⟩ := Finset.mem_Icc.mp hi
        have hpow_M : 2 ^ (i - 1) ≤ M :=
          (Nat.pow_le_pow_right (by norm_num) (by omega : i - 1 ≤ Nat.log 2 M)).trans
            (Nat.pow_log_le_self 2 (by omega))
        have hw_psi := uniformGapWidth_le_psi0 hpow_M hψ16
        have hw_r : (uniformGapWidth i : ℝ) ≤ ((ψ / 16 : ℕ) : ℝ) := by exact_mod_cast hw_psi
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show K + 1 - 1 = K by omega]
    have hdiv : ((ψ / 16 : ℕ) : ℝ) ≤ (ψ : ℝ) / 16 := Nat.cast_div_le
    have hL2 : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
      have hp := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
      have hle := Real.log_le_log (by positivity) (by exact_mod_cast hp : (2 : ℝ) ^ Nat.log 2 M ≤ M)
      rwa [Real.log_pow] at hle
    have hlogM : 1 ≤ Real.log (M : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [Real.le_log_iff_exp_le hM_pos]
      have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
      linarith
    have hψ_r : (16 : ℝ) ≤ (ψ : ℝ) := by exact_mod_cast hψ16
    have hK_r : (K : ℝ) = (Nat.log 2 M : ℝ) + 1 := by simp only [K]; push_cast; ring
    have hL2' : (Nat.log 2 M : ℝ) ≤ 3 / 2 * Real.log (M : ℝ) := by nlinarith
    have hfin : (K : ℝ) * (2 * ((ψ / 16 : ℕ) : ℝ)) ≤ (K : ℝ) * (ψ : ℝ) / 8 := by
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
      nlinarith
    have hgap_margin : 24 ≤ (ψ : ℝ) * (4 * Real.log (M : ℝ) - (Nat.log 2 M : ℝ) - 1) := by
      nlinarith
    nlinarith
  rw [eventually_atTop]
  refine ⟨2 * (uniformCutoffSeq 16 + 16) + 4, fun N hN ↦ ?_⟩
  rw [uniformThresholdSet_def,
    (lem_parity (rotBlockSet_subset_posNatSet uniformAlpha (1 / 6) uniformGapWidth)).2 N]
  have hIco_eq : Dynamics.prefixCardIcc E (N / 2) = (E ∩ Set.Ico 1 (N / 2 + 1)).ncard := by
    rw [Dynamics.prefixCardIcc_def]
    congr 2
    ext k
    simp only [Set.mem_Icc, Set.mem_Ico]
    omega
  rw [hIco_eq]
  have hb := hE_bound (N / 2 + 1) (by omega)
  have h1 : (N : ℝ) / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
    have hle : N ≤ 2 * ((N + 1) / 2) := by omega
    have hle_r : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  have h2 : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
    have hle : N ≤ 2 * (N / 2) + 1 := by omega
    have hle_r : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hle
    linarith
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
  have h3 : Real.log (N : ℝ) / 2 ≤ Real.log ((N / 2 + 1 : ℕ) : ℝ) := by
    have hM_le : (N : ℝ) / 2 ≤ ((N / 2 + 1 : ℕ) : ℝ) := by
      have hle : N ≤ 2 * (N / 2 + 1) := by omega
      have hle_r : (N : ℝ) ≤ 2 * ((N / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hlog_div := Real.log_le_log (by positivity) hM_le
    rw [Real.log_div (by positivity) (by norm_num)] at hlog_div
    have hlog4 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN4
    have h4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hψ0_nn : (0 : ℝ) ≤ (uniformPsi0 (N / 2 + 1) : ℝ) := Nat.cast_nonneg _
  have hmul_log : (uniformPsi0 (N / 2 + 1) : ℝ) * (Real.log (N : ℝ) / 2) ≤
      (uniformPsi0 (N / 2 + 1) : ℝ) * Real.log ((N / 2 + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h3 hψ0_nn
  rw [uniformPsi_def]
  push_cast at hb hmul_log ⊢
  nlinarith

/-- Uniform resolution of Question §3.2(a) (`thm_u32a`(b), Section 6): there exist `A ⊆ posNatSet`
and a non-decreasing unbounded `ψ : ℕ → ℝ` (`ψ ≥ 0`, `ψ(N) → ∞`) such that
`|A ∩ [1, N]| ≥ (3 / 4) N + ψ(N) log N` for all sufficiently large `N`, while `B + B ⊈ A` for
every infinite `B ⊆ posNatSet`. Proved under standard Lean axioms. -/
theorem thm_u32a_b :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ ∃ ψ : ℕ → ℝ,
      (∀ N : ℕ, 0 ≤ ψ N) ∧ Monotone ψ ∧ ¬ BddAbove (Set.range ψ) ∧
      Tendsto ψ atTop atTop ∧
      (∀ᶠ N : ℕ in atTop,
        (3 / 4 : ℝ) * (N : ℝ) + ψ N * Real.log (N : ℝ) ≤
          (Dynamics.prefixCardIcc A N : ℝ)) ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A) :=
  ⟨uniformThresholdSet, uniformThresholdSet_subset_posNatSet, uniformPsi, uniformPsi_nonneg,
    monotone_uniformPsi, not_bddAbove_range_uniformPsi, tendsto_uniformPsi_atTop,
    uniformThresholdSet_prefixCardIcc_eventually,
    fun _ _ hB ↦ uniformThresholdSet_not_sumset hB⟩

/-- Combined main theorem of Section 6 (`thm_u32a`), resolving both the literal ("infinitely many
`N`") and uniform ("all sufficiently large `N`") readings of Question §3.2(a) negatively under
standard Lean axioms. -/
theorem thm_u32a :
    (∃ A : Set ℕ, A ⊆ posNatSet ∧
      (∀ C : ℝ, 0 < C →
        {N : ℕ | (3 / 4 : ℝ) * (N : ℝ) + C * Real.log (N : ℝ) <
          (Dynamics.prefixCardIcc A N : ℝ)}.Infinite) ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A)) ∧
    (∃ A : Set ℕ, A ⊆ posNatSet ∧ ∃ ψ : ℕ → ℝ,
      (∀ N : ℕ, 0 ≤ ψ N) ∧ Monotone ψ ∧ ¬ BddAbove (Set.range ψ) ∧
      Tendsto ψ atTop atTop ∧
      (∀ᶠ N : ℕ in atTop,
        (3 / 4 : ℝ) * (N : ℝ) + ψ N * Real.log (N : ℝ) ≤
          (Dynamics.prefixCardIcc A N : ℝ)) ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A)) :=
  ⟨thm_u32a_a, thm_u32a_b⟩

/-- Negative answer to the stronger "for all sufficiently large `N`" reading of Question §3.2(a):
even requiring `|A ∩ [1, N]| > (3 / 4) N + C log N` eventually for every constant `C : ℝ` does not
force an infinite unrestricted sumset `B + B ⊆ A`. Proved under standard Lean axioms. -/
theorem not_question_3_2a_uniform :
    ¬ ∀ A : Set ℕ, A ⊆ posNatSet →
      (∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
        (3 / 4 : ℝ) * (N : ℝ) + C * Real.log (N : ℝ) < (Dynamics.prefixCardIcc A N : ℝ)) →
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ B + B ⊆ A := by
  intro hQ
  have hev_all : ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (3 / 4 : ℝ) * (N : ℝ) + C * Real.log (N : ℝ) <
        (Dynamics.prefixCardIcc uniformThresholdSet N : ℝ) := by
    intro C
    have hpsi := (tendsto_atTop.mp tendsto_uniformPsi_atTop) (max C 0 + 1)
    filter_upwards [uniformThresholdSet_prefixCardIcc_eventually, hpsi,
      eventually_ge_atTop 3] with N hcard hC_psi hN3
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlt_psi : C < uniformPsi N := lt_of_lt_of_le (by linarith [le_max_left C 0]) hC_psi
    have hmul_lt : C * Real.log (N : ℝ) < uniformPsi N * Real.log (N : ℝ) :=
      mul_lt_mul_of_pos_right hlt_psi hlog_pos
    linarith
  obtain ⟨B, _, hBinf, hBA⟩ := hQ uniformThresholdSet uniformThresholdSet_subset_posNatSet hev_all
  exact uniformThresholdSet_not_sumset hBinf hBA

/-- Truncated `o(N)` excess profile `min(ψ(N), log N)` from Remark 6.3(iii): replacing `uniformPsi`
by `min (uniformPsi N) (Real.log N)` preserves nonnegativity, monotonicity, unboundedness, and the
eventual prefix-excess bound while ensuring `ψ₁(N) log N = o(N)`. Proved under standard Lean
axioms. -/
theorem rem_u32a_iii :
    ∃ ψ₁ : ℕ → ℝ, (∀ N : ℕ, 0 ≤ ψ₁ N) ∧ Monotone ψ₁ ∧ Tendsto ψ₁ atTop atTop ∧
      Tendsto (fun N : ℕ ↦ ψ₁ N * Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (3 / 4 : ℝ) * (N : ℝ) + ψ₁ N * Real.log (N : ℝ) ≤
          (Dynamics.prefixCardIcc uniformThresholdSet N : ℝ) := by
  set ψ₁ : ℕ → ℝ := fun N ↦ min (uniformPsi N) (Real.log (N : ℝ))
  have hlog_nn : ∀ N : ℕ, 0 ≤ Real.log (N : ℝ) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlog_mono : Monotone (fun N : ℕ ↦ Real.log (N : ℝ)) := by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simpa using hlog_nn b
    · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
  have hψ₁_nn : ∀ N : ℕ, 0 ≤ ψ₁ N := fun N ↦ le_min (uniformPsi_nonneg N) (hlog_nn N)
  have hψ₁_mono : Monotone ψ₁ := monotone_uniformPsi.min hlog_mono
  have hψ₁_tendsto : Tendsto ψ₁ atTop atTop := by
    rw [tendsto_atTop]
    intro C
    have h1 := (tendsto_atTop.mp tendsto_uniformPsi_atTop) C
    have h2 := (tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) C
    filter_upwards [h1, h2] with N hN1 hN2 using le_min hN1 hN2
  have hoN : Tendsto (fun N : ℕ ↦ ψ₁ N * Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using h
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hupper
    · exact div_nonneg (mul_nonneg (hψ₁_nn N) (hlog_nn N)) (Nat.cast_nonneg N)
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hlog_nn N)
  refine ⟨ψ₁, hψ₁_nn, hψ₁_mono, hψ₁_tendsto, hoN, ?_⟩
  filter_upwards [uniformThresholdSet_prefixCardIcc_eventually] with N hcard
  have hle : ψ₁ N * Real.log (N : ℝ) ≤ uniformPsi N * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hlog_nn N)
  linarith

/-- Exact lower natural density `d̲(uniformThresholdSet) = 3 / 4` (Remark 6.3(ii)): at least
`3 / 4` by construction, and at most `3 / 4` by the Kousek-Radić unshifted unrestricted sumset
theorem (`Nat.kousek_radic_unrestricted_sumset_of_three_quarters_lt`). -/
theorem rem_u32a_ii :
    Dynamics.lowerNaturalDensity uniformThresholdSet = 3 / 4 := by
  apply le_antisymm
  · by_contra hlt
    replace hlt : (3 : ℝ) / 4 < Dynamics.lowerNaturalDensity uniformThresholdSet := not_le.mp hlt
    obtain ⟨B, hBinf, _, hsum⟩ := Nat.kousek_radic_unrestricted_sumset_of_three_quarters_lt hlt
    apply uniformThresholdSet_not_sumset hBinf
    rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact hsum b₁ hb₁ b₂ hb₂
  · refine Filter.le_liminf_of_le
      (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div uniformThresholdSet) ?_
    filter_upwards [uniformThresholdSet_prefixCardIcc_eventually,
      eventually_ge_atTop 1] with N hcard hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hexcess_nn : 0 ≤ uniformPsi N * Real.log (N : ℝ) :=
      mul_nonneg (uniformPsi_nonneg N) (Real.log_nonneg (by exact_mod_cast hN1))
    rw [le_div_iff₀ hN_pos]
    linarith

end Papers.arxiv_2610_39637
