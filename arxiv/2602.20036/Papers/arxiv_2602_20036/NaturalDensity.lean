module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "A unified
   parametric approach to the Erdős–Straus conjecture with explicit solutions for a set of
   integers of natural density one", arXiv:2602.20036v2 (dated 2026-03-22),
   https://arxiv.org/abs/2602.20036v2. Original paper copyright (c) 2026 Philemon Urbain Mballa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.SumTwoSquares.RepresentationCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_20036.ExplicitFamilies

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Natural Density One for Explicit Erdős–Straus Solutions

This module formalizes Section 3 and Subsections 4–5 of Philemon Urbain Mballa's preprint
(`arXiv:2602.20036v2`, dated 2026-03-22, `main.tex`,
`lines 384, 588–590, 696–757`) on top of the canonical density predicates
`ProbabilityTheory.HasAsymptoticDensity`, `Nat.HasZeroDensityIn`, and `Nat.HasFullDensityIn`
and the canonical Egyptian-fraction predicates `Nat.HasThreeTermEgyptianRep` and
`Nat.IsErdosStrausSolution`.

## Main declarations

- Interval-counting and relative-density bridges:
  `Papers.arxiv_2602_20036.tendsto_Icc_card_div_real_iff_hasAsymptoticDensity`,
  `Papers.arxiv_2602_20036.hasZeroDensityIn_univ_iff_hasAsymptoticDensity_zero`,
  `Papers.arxiv_2602_20036.hasFullDensityIn_univ_iff_hasAsymptoticDensity_one`.
- Vanishing density of $\mathcal{B}$ (`main.tex`, `lines 588–590, 721, 731, 737`):
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero`,
  `Papers.arxiv_2602_20036.hasZeroDensityIn_oneModFourAllPrimesOneModFour`,
  `Papers.arxiv_2602_20036.tendsto_card_oneModFourAllPrimesOneModFour_div`,
  `Papers.arxiv_2602_20036.isLittleO_card_oneModFourAllPrimesOneModFour`.
- Modulo-$4$ densities and relative density of $\mathcal{A}$ (`main.tex`, `lines 384, 744–749`):
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_mod_four_eq_one`,
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_mod_four_ne_one`,
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_oneModFourHasThreeModFourPrime`,
  `Papers.arxiv_2602_20036.hasFullDensityIn_oneModFourHasThreeModFourPrime`,
  `Papers.arxiv_2602_20036.tendsto_card_A_div_card_oneModFour`.
- Headline density-one conclusions (`main.tex`, `lines 752–757`):
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_hasSymmetricEgyptianThreeSol`,
  `Papers.arxiv_2602_20036.hasFullDensityIn_hasSymmetricEgyptianThreeSol`,
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_hasThreeTermEgyptianRep_four`,
  `Papers.arxiv_2602_20036.hasAsymptoticDensity_isErdosStrausSolution`,
  `Papers.arxiv_2602_20036.hasFullDensityIn_erdosStraus`,
  `Papers.arxiv_2602_20036.tendsto_card_erdosStraus_div`.

## Source correspondence

- `main.tex` (`lines 588–590, 721–738`):
  `hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero`,
  `hasZeroDensityIn_oneModFourAllPrimesOneModFour`,
  `tendsto_card_oneModFourAllPrimesOneModFour_div`,
  `isLittleO_card_oneModFourAllPrimesOneModFour`.
- `main.tex` (`lines 384, 742–757`):
  `hasAsymptoticDensity_mod_four_eq_one`, `hasAsymptoticDensity_mod_four_ne_one`,
  `hasAsymptoticDensity_oneModFourHasThreeModFourPrime`,
  `hasFullDensityIn_oneModFourHasThreeModFourPrime`, `tendsto_card_A_div_card_oneModFour`,
  `hasAsymptoticDensity_hasSymmetricEgyptianThreeSol`,
  `hasFullDensityIn_hasSymmetricEgyptianThreeSol`,
  `hasAsymptoticDensity_hasThreeTermEgyptianRep_four`,
  `hasAsymptoticDensity_isErdosStrausSolution`,
  `hasFullDensityIn_erdosStraus`, `tendsto_card_erdosStraus_div`.

## Formalization notes

- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  inside `namespace Papers.arxiv_2602_20036`.
- The counterexample showing that $(s - 1)\sum_{n=1}^\infty a_n n^{-s} \to 0$ as $s \to 1^+$
  for arbitrary nonnegative coefficients $a_n \ge 0$ does not imply
  $x^{-1}\sum_{1 \le n \le x} a_n \to 0$ (`main.tex`, `lines 717–722`) is formalized separately in
  `Papers.arxiv_2602_20036.TauberianCounterexample`. Here, $\mathrm{dens}(\mathcal{B}) = 0$ is
  established directly by prime sieving over $p \equiv 3 \pmod 4$ via
  `ProbabilityTheory.not_summable_one_div_prime_modEq`.
- In `main.tex` (`line 744`), $|\mathcal{A} \cap [1, x]| / x = 1 - o(1)$ is shorthand for the
  relative proportion inside $\{n \in [1, x] : n \equiv 1 \pmod 4\}$ (clarified in `line 747`);
  in $\mathbb{N}$ the natural density of $\mathcal{A}$ is $1/4$, while its relative density in
  $\{n \ge 1 : n \equiv 1 \pmod 4\}$ is $1$, and the combined set of integers $n \ge 2$ captured
  by Propositions 3 and 4 has natural density $1$.
-/

public section

namespace Papers.arxiv_2602_20036

open Asymptotics Filter Topology

/-! ### Continuous-interval and relative-density bridges -/

private lemma tendsto_nat_floor_div_real :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine div_le_div_of_nonneg_right ?_ hx.le
    linarith [Nat.lt_floor_add_one x]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

private lemma tendsto_nat_floor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℝ), fun x hx ↦ Nat.le_floor hx⟩

private lemma card_Icc_one_le_ncard_Iic (S : Set ℕ) [DecidablePred (· ∈ S)] (l : ℕ) :
    ((Finset.Icc 1 l).filter (· ∈ S)).card ≤ (Set.Iic l ∩ S).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun n hn ↦ ?_) ((Set.finite_Iic l).subset Set.inter_subset_left)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.2, hn.2⟩

private lemma ncard_Iic_le_card_Icc_one_add_one (S : Set ℕ) [DecidablePred (· ∈ S)] (l : ℕ) :
    (Set.Iic l ∩ S).ncard ≤ ((Finset.Icc 1 l).filter (· ∈ S)).card + 1 := by
  have hsub : Set.Iic l ∩ S ⊆ (((Finset.Icc 1 l).filter (· ∈ S) : Finset ℕ) : Set ℕ) ∪ {0} := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inr rfl
    · refine Or.inl ?_
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.pos_of_ne_zero hn0, hn.1⟩, hn.2⟩
  have hfin : ((((Finset.Icc 1 l).filter (· ∈ S) : Finset ℕ) : Set ℕ) ∪ {0}).Finite :=
    (Finset.finite_toSet _).union (Set.finite_singleton 0)
  have hle := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
  rwa [Set.ncard_coe_finset, Set.ncard_singleton] at hle

private lemma tendsto_Iic_ncard_div_sub_Icc_card_div (S : Set ℕ) [DecidablePred (· ∈ S)] :
    Tendsto
      (fun l : ℕ ↦
        ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ) -
          (((Finset.Icc 1 l).filter (· ∈ S)).card : ℝ) / (l : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun l ↦ sub_nonneg.mpr ?_) (fun l ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_Icc_one_le_ncard_Iic S l)) (Nat.cast_nonneg l)
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg l)
    have hle : ((Set.Iic l ∩ S).ncard : ℝ) ≤
        (((Finset.Icc 1 l).filter (· ∈ S)).card : ℝ) + 1 := by
      exact_mod_cast ncard_Iic_le_card_Icc_one_add_one S l
    linarith

/-- Bridge between continuous-$x$ interval counting on `[1, ⌊x⌋₊]` and canonical
`ProbabilityTheory.HasAsymptoticDensity`. -/
theorem tendsto_Icc_card_div_real_iff_hasAsymptoticDensity (S : Set ℕ) [DecidablePred (· ∈ S)]
    (d : ℝ) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)).card : ℝ) / x) atTop (𝓝 d) ↔
      ProbabilityTheory.HasAsymptoticDensity S d := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div]
  have hdiff := tendsto_Iic_ncard_div_sub_Icc_card_div S
  constructor
  · intro hreal
    have hnat :
        Tendsto (fun l : ℕ ↦ (((Finset.Icc 1 l).filter (· ∈ S)).card : ℝ) / (l : ℝ))
          atTop (𝓝 d) := by
      refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun l ↦ ?_
      simp [Function.comp_apply, Nat.floor_natCast]
    simpa only [sub_add_cancel, zero_add] using hdiff.add hnat
  · intro hIic
    have hnat :
        Tendsto (fun l : ℕ ↦ (((Finset.Icc 1 l).filter (· ∈ S)).card : ℝ) / (l : ℝ))
          atTop (𝓝 d) := by
      simpa only [sub_sub_cancel, sub_zero] using hIic.sub hdiff
    have hcomp := hnat.comp tendsto_nat_floor_atTop
    have hmul := hcomp.mul tendsto_nat_floor_div_real
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
    have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfl_pos.ne'
    have hx_ne : x ≠ 0 := by linarith
    simp only [Function.comp_apply]
    field_simp

/-- Equivalence between `Nat.HasZeroDensityIn S Set.univ` and
`ProbabilityTheory.HasAsymptoticDensity S 0`. -/
theorem hasZeroDensityIn_univ_iff_hasAsymptoticDensity_zero (S : Set ℕ) :
    Nat.HasZeroDensityIn S Set.univ ↔ ProbabilityTheory.HasAsymptoticDensity S 0 := by
  classical
  rw [Nat.hasZeroDensityIn_iff_filter S Set.univ,
    ← tendsto_Icc_card_div_real_iff_hasAsymptoticDensity S 0]
  have hden :
      ∀ x : ℝ,
        (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ (Set.univ : Set ℕ))).card : ℝ) = (⌊x⌋₊ : ℝ) := by
    intro x
    simp [Nat.card_Icc]
  have hnum :
      ∀ x : ℝ,
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ S ∧ n ∈ (Set.univ : Set ℕ)) =
          (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S) := by
    intro x
    ext n
    simp
  simp_rw [hden, hnum]
  constructor
  · intro h0
    have hmul := h0.mul tendsto_nat_floor_div_real
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    have hx_ne : x ≠ 0 := by linarith
    field_simp
  · intro h0
    have hinv : Tendsto (fun x : ℝ ↦ x / (⌊x⌋₊ : ℝ)) atTop (𝓝 1) := by
      have h1 := tendsto_nat_floor_div_real.inv₀ one_ne_zero
      rw [inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      have hx_ne : x ≠ 0 := by linarith
      field_simp
    have hmul := h0.mul hinv
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    have hx_ne : x ≠ 0 := by linarith
    field_simp

/-- Equivalence between `Nat.HasFullDensityIn S Set.univ` and
`ProbabilityTheory.HasAsymptoticDensity S 1`. -/
theorem hasFullDensityIn_univ_iff_hasAsymptoticDensity_one (S : Set ℕ) :
    Nat.HasFullDensityIn S Set.univ ↔ ProbabilityTheory.HasAsymptoticDensity S 1 := by
  have hsdiff : Set.univ \ S = Sᶜ := by ext n; simp
  rw [Nat.hasFullDensityIn_def, and_iff_right (Set.subset_univ S), hsdiff,
    hasZeroDensityIn_univ_iff_hasAsymptoticDensity_zero]
  constructor
  · intro hc
    simpa only [compl_compl, sub_zero] using hc.compl
  · intro h1
    simpa only [sub_self] using h1.compl

private lemma hasAsymptoticDensity_one_of_subset {U S : Set ℕ}
    (hU : ProbabilityTheory.HasAsymptoticDensity U 1) (hsub : U ⊆ S) :
    ProbabilityTheory.HasAsymptoticDensity S 1 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hU tendsto_const_nhds
    (Filter.Eventually.of_forall (ProbabilityTheory.natInitialDensity_mono_set hsub))
    (Filter.Eventually.of_forall (ProbabilityTheory.natInitialDensity_le_one S))

private lemma hasZeroDensityIn_of_hasAsymptoticDensity_zero {E M : Set ℕ} {d : ℝ}
    (hd : 0 < d) (hsub : E ⊆ M) (hE : ProbabilityTheory.HasAsymptoticDensity E 0)
    (hM : ProbabilityTheory.HasAsymptoticDensity M d) :
    Nat.HasZeroDensityIn E M := by
  classical
  rw [Nat.hasZeroDensityIn_iff_filter E M]
  have hE_real := (tendsto_Icc_card_div_real_iff_hasAsymptoticDensity E 0).mpr hE
  have hM_real := (tendsto_Icc_card_div_real_iff_hasAsymptoticDensity M d).mpr hM
  have hdiv := hE_real.div hM_real hd.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  have hM_pos : ∀ᶠ x : ℝ in atTop,
      0 < (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ M)).card : ℝ) / x :=
    hM_real.eventually (lt_mem_nhds hd)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hM_pos] with x hx hxM
  have hfilt :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ E ∧ n ∈ M) = (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ E) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hI, hnE, _⟩ ↦ ⟨hI, hnE⟩, fun ⟨hI, hnE⟩ ↦ ⟨hI, hnE, hsub hnE⟩⟩
  have hcard_ne : (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ M)).card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hxM
    exact lt_irrefl 0 hxM
  rw [hfilt]
  simp only [Pi.div_apply]
  field_simp

/-! ### Subsection 4: Prime sieve and vanishing natural density of $\mathcal{B}$ -/

/-- **Main Density Zero Result for $\mathcal{B}$** (`main.tex`, `lines 588–590, 721–738`):
$\mathrm{dens}(\mathcal{B}) = 0$, proved directly by sieving out primes $p \equiv 3 \pmod 4$ via
`ProbabilityTheory.not_summable_one_div_prime_modEq`. -/
theorem hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero :
    ProbabilityTheory.HasAsymptoticDensity oneModFourAllPrimesOneModFour 0 := by
  let S₃ : Set ℕ := {n : ℕ | ∃ p : ℕ, p.Prime ∧ p ≡ 3 [MOD 4] ∧ p ∣ n}
  have hS₃ : ProbabilityTheory.HasAsymptoticDensity S₃ 1 :=
    ProbabilityTheory.hasAsymptoticDensity_one_of_pairwise_coprime_single_range
      (α := {p : ℕ // p.Prime ∧ p ≡ 3 [MOD 4]}) (m := fun p ↦ p.1)
      (fun p ↦ p.2.1.ne_zero)
      (fun p₁ p₂ hne ↦ (Nat.coprime_primes p₁.2.1 p₂.2.1).mpr fun h ↦ hne (Subtype.ext h))
      (ProbabilityTheory.not_summable_one_div_prime_modEq (by decide : 4 ≠ 0) (by decide))
      (fun p ↦ ⟨0, by rintro _ ⟨k, rfl⟩; exact ⟨p.1, p.2.1, p.2.2, ⟨k, by ring⟩⟩⟩)
  have hS₃c : ProbabilityTheory.HasAsymptoticDensity S₃ᶜ 0 := by
    simpa only [sub_self] using hS₃.compl
  have hsub : oneModFourAllPrimesOneModFour ⊆ S₃ᶜ := by
    rintro n hn ⟨p, hp, hp3, hpn⟩
    have hp1 : p % 4 = 1 := hn.2.2 p hp hpn
    change p % 4 = 3 % 4 at hp3
    omega
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hS₃c ⊢
  exact squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg _)
    (ProbabilityTheory.natInitialDensity_mono_set hsub) hS₃c

/-- Canonical `Nat.HasZeroDensityIn` formulation for $\mathcal{B}$ inside $\mathbb{N}$. -/
theorem hasZeroDensityIn_oneModFourAllPrimesOneModFour :
    Nat.HasZeroDensityIn oneModFourAllPrimesOneModFour Set.univ :=
  (hasZeroDensityIn_univ_iff_hasAsymptoticDensity_zero oneModFourAllPrimesOneModFour).mpr
    hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero

/-- Continuous-$x$ density limit $|\mathcal{B} \cap [1, x]| / x \to 0$ as $x \to +\infty$
(`main.tex`, `lines 588–590`). -/
theorem tendsto_card_oneModFourAllPrimesOneModFour_div :
    Tendsto
      (fun x : ℝ ↦
        (((@Finset.filter ℕ (· ∈ oneModFourAllPrimesOneModFour)
          (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ) / x))
      atTop (𝓝 0) :=
  @tendsto_Icc_card_div_real_iff_hasAsymptoticDensity
    oneModFourAllPrimesOneModFour (Classical.decPred _) 0 |>.mpr
    hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero

/-- Asymptotic `IsLittleO` form $B(x) = |\mathcal{B} \cap [1, x]| = o(x)$
(`main.tex`, `lines 721, 731`). -/
theorem isLittleO_card_oneModFourAllPrimesOneModFour :
    (fun x : ℝ ↦
      ((@Finset.filter ℕ (· ∈ oneModFourAllPrimesOneModFour)
        (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_card_oneModFourAllPrimesOneModFour_div
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    linarith

/-! ### Subsection 5: Modulo-4 densities and density $1$ for Erdős–Straus solutions -/

/-- The positive integers congruent to $1 \pmod 4$ have natural density $1/4$
(`main.tex`, `line 384`). -/
theorem hasAsymptoticDensity_mod_four_eq_one :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ n % 4 = 1} (1 / 4) := by
  have hset : {n : ℕ | 1 ≤ n ∧ n % 4 = 1} = {n : ℕ | n % 4 = 1 % 4} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset]
  simpa using ProbabilityTheory.hasAsymptoticDensity_mod (by decide : 4 ≠ 0) 1

/-- The integers $n \ge 2$ with $n \not\equiv 1 \pmod 4$ (covered unconditionally by
Proposition 3) have natural density $3/4$ (`main.tex`, `line 384`). -/
theorem hasAsymptoticDensity_mod_four_ne_one :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 2 ≤ n ∧ n % 4 ≠ 1} (3 / 4) := by
  have hcompl :
      ProbabilityTheory.HasAsymptoticDensity ({n : ℕ | 1 ≤ n ∧ n % 4 = 1}ᶜ) (3 / 4) := by
    have h := hasAsymptoticDensity_mod_four_eq_one.compl
    have hval : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rwa [hval] at h
  have hfin :
      symmDiff {n : ℕ | 1 ≤ n ∧ n % 4 = 1}ᶜ {n : ℕ | 2 ≤ n ∧ n % 4 ≠ 1} |>.Finite := by
    refine (Set.finite_Iio 2).subset fun n hn ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and,
      Set.mem_Iio] at hn ⊢
    omega
  exact hcompl.congr_symmDiff hfin

/-- **Natural Density of $\mathcal{A}$** (`main.tex`, `lines 744–747`):
the set $\mathcal{A}$ of integers $n \equiv 1 \pmod 4$ having at least one prime divisor
$p \equiv 3 \pmod 4$ has natural density $1/4$ in $\mathbb{N}$. -/
theorem hasAsymptoticDensity_oneModFourHasThreeModFourPrime :
    ProbabilityTheory.HasAsymptoticDensity oneModFourHasThreeModFourPrime (1 / 4) := by
  have hsub :=
    hasAsymptoticDensity_mod_four_eq_one.sub hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hc :
      ProbabilityTheory.natInitialDensity {k : ℕ | 1 ≤ k ∧ k % 4 = 1} n =
        ProbabilityTheory.natInitialDensity oneModFourHasThreeModFourPrime n +
          ProbabilityTheory.natInitialDensity oneModFourAllPrimesOneModFour n := by
    rw [← union_oneModFour_sets]
    exact ProbabilityTheory.natInitialDensity_union_disjoint disjoint_oneModFour_sets n
  rw [hc, add_sub_cancel_right]

/-- Relative density $1$ of $\mathcal{A}$ inside $\{n \ge 1 : n \equiv 1 \pmod 4\}$
(`main.tex`, `line 747`). -/
theorem hasFullDensityIn_oneModFourHasThreeModFourPrime :
    Nat.HasFullDensityIn oneModFourHasThreeModFourPrime {n : ℕ | 1 ≤ n ∧ n % 4 = 1} := by
  have hA_sub : oneModFourHasThreeModFourPrime ⊆ {n : ℕ | 1 ≤ n ∧ n % 4 = 1} := by
    rw [← union_oneModFour_sets]
    exact Set.subset_union_left
  refine ⟨hA_sub, ?_⟩
  have hdiff_eq :
      {n : ℕ | 1 ≤ n ∧ n % 4 = 1} \ oneModFourHasThreeModFourPrime =
        oneModFourAllPrimesOneModFour := by
    rw [← union_oneModFour_sets]
    ext n
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hA | hB, hnA⟩
      · exact (hnA hA).elim
      · exact hB
    · intro hB
      exact ⟨Or.inr hB, fun hA ↦ Set.disjoint_left.mp disjoint_oneModFour_sets hA hB⟩
  have hB_sub : oneModFourAllPrimesOneModFour ⊆ {n : ℕ | 1 ≤ n ∧ n % 4 = 1} := by
    rw [← union_oneModFour_sets]
    exact Set.subset_union_right
  rw [hdiff_eq]
  exact hasZeroDensityIn_of_hasAsymptoticDensity_zero (by norm_num) hB_sub
    hasAsymptoticDensity_oneModFourAllPrimesOneModFour_zero hasAsymptoticDensity_mod_four_eq_one

/-- **Relative Natural Density $1$ of $\mathcal{A}$ within $n \equiv 1 \pmod 4$**
(`main.tex`, `lines 744–749`):
$|\mathcal{A} \cap [1, x]| / |\{1 \le n \le x : n \equiv 1 \pmod 4\}| \to 1$ as $x \to +\infty$. -/
theorem tendsto_card_A_div_card_oneModFour :
    Tendsto
      (fun x : ℝ ↦
        (((@Finset.filter ℕ (· ∈ oneModFourHasThreeModFourPrime)
          (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ) /
          ((@Finset.filter ℕ (· ∈ {n : ℕ | 1 ≤ n ∧ n % 4 = 1})
            (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ)))
      atTop (𝓝 1) :=
  (@Nat.hasFullDensityIn_iff_tendsto_one
    oneModFourHasThreeModFourPrime {n : ℕ | 1 ≤ n ∧ n % 4 = 1}
    (Classical.decPred _) (Classical.decPred _)
    (hasAsymptoticDensity_mod_four_eq_one.infinite_of_pos (by norm_num))
    hasFullDensityIn_oneModFourHasThreeModFourPrime.1).mp
    hasFullDensityIn_oneModFourHasThreeModFourPrime

/-- **Headline Density-One Theorem for Symmetric Explicit Solutions**
(`main.tex`, `lines 384, 752–757`):
the set of integers $n \ge 2$ admitting an explicit symmetric Erdős–Straus solution
$\frac{4}{n} = \frac{1}{x} + \frac{2}{y}$ has natural density $1$. -/
theorem hasAsymptoticDensity_hasSymmetricEgyptianThreeSol :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 2 ≤ n ∧ HasSymmetricEgyptianThreeSol 4 n} 1 := by
  let S_ne := {n : ℕ | 2 ≤ n ∧ n % 4 ≠ 1}
  let A' := oneModFourHasThreeModFourPrime \ {1}
  have hA'_fin : (symmDiff oneModFourHasThreeModFourPrime A').Finite := by
    refine (Set.finite_singleton 1).subset fun n hn ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff, A'] at hn ⊢
    tauto
  have hA' : ProbabilityTheory.HasAsymptoticDensity A' (1 / 4) :=
    hasAsymptoticDensity_oneModFourHasThreeModFourPrime.congr_symmDiff hA'_fin
  have hdisj : Disjoint S_ne A' :=
    Set.disjoint_left.mpr fun n h1 h2 ↦ h1.2 h2.1.2.1
  have hcomb : ProbabilityTheory.HasAsymptoticDensity (S_ne ∪ A') 1 := by
    have h := hasAsymptoticDensity_mod_four_ne_one.union_disjoint hdisj hA'
    have hval : (3 / 4 : ℝ) + 1 / 4 = 1 := by norm_num
    rwa [hval] at h
  have hsub : S_ne ∪ A' ⊆ {n : ℕ | 2 ≤ n ∧ HasSymmetricEgyptianThreeSol 4 n} := by
    rintro n (hn | ⟨hnA, _⟩)
    · exact ⟨hn.1, hasSymmetricEgyptianThreeSol_of_mod_four_ne_one hn.1 hn.2⟩
    · exact hasSymmetricEgyptianThreeSol_of_mem_oneModFourHasThreeModFourPrime hnA
  exact hasAsymptoticDensity_one_of_subset hcomb hsub

/-- Canonical `Nat.HasFullDensityIn` formulation for symmetric explicit Erdős–Straus solutions
inside `{n : ℕ | 2 ≤ n}`. -/
theorem hasFullDensityIn_hasSymmetricEgyptianThreeSol :
    Nat.HasFullDensityIn {n : ℕ | 2 ≤ n ∧ HasSymmetricEgyptianThreeSol 4 n} {n : ℕ | 2 ≤ n} := by
  let S := {n : ℕ | 2 ≤ n ∧ HasSymmetricEgyptianThreeSol 4 n}
  refine ⟨fun _ h ↦ h.1, ?_⟩
  have hSc : ProbabilityTheory.HasAsymptoticDensity Sᶜ 0 := by
    simpa only [sub_self] using hasAsymptoticDensity_hasSymmetricEgyptianThreeSol.compl
  have hdiff_dens : ProbabilityTheory.HasAsymptoticDensity ({n : ℕ | 2 ≤ n} \ S) 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hSc ⊢
    exact squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg _)
      (ProbabilityTheory.natInitialDensity_mono_set fun _ h ↦ h.2) hSc
  have hge2_dens : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 2 ≤ n} 1 := by
    have hfin : (symmDiff Set.univ {n : ℕ | 2 ≤ n}).Finite := by
      refine (Set.finite_Iio 2).subset fun n hn ↦ ?_
      simp only [Set.mem_symmDiff, Set.mem_univ, Set.mem_ofPred_eq, true_and, Set.mem_Iio] at hn ⊢
      rcases hn with h | h
      · exact Nat.lt_of_not_ge h
      · exact False.elim (h.2 trivial)
    exact ProbabilityTheory.hasAsymptoticDensity_univ.congr_symmDiff hfin
  exact hasZeroDensityIn_of_hasAsymptoticDensity_zero one_pos Set.sdiff_subset hdiff_dens hge2_dens

/-- **Main Theorem (Canonical `Nat.HasThreeTermEgyptianRep` Form)** (`main.tex`, `lines 752–757`):
the set of integers $n \ge 2$ satisfying `Nat.HasThreeTermEgyptianRep 4 n` has natural density $1$.
-/
theorem hasAsymptoticDensity_hasThreeTermEgyptianRep_four :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 2 ≤ n ∧ PaperLib.Nat.HasThreeTermEgyptianRep 4 n} 1 :=
  hasAsymptoticDensity_one_of_subset hasAsymptoticDensity_hasSymmetricEgyptianThreeSol
    fun _ hn ↦ ⟨hn.1, hn.2.hasThreeTermEgyptianRep⟩

/-- **Main Theorem (Ordered `Nat.IsErdosStrausSolution` Form)** (`main.tex`, `lines 752–757`):
the set of integers $n \ge 2$ admitting an ordered solution `Nat.IsErdosStrausSolution n x y z`
has natural density $1$. -/
theorem hasAsymptoticDensity_isErdosStrausSolution :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 2 ≤ n ∧ ∃ x y z : ℕ, PaperLib.Nat.IsErdosStrausSolution n x y z} 1 :=
  hasAsymptoticDensity_one_of_subset hasAsymptoticDensity_hasSymmetricEgyptianThreeSol
    fun _ hn ↦ ⟨hn.1, hn.2.exists_isErdosStrausSolution⟩

/-- Canonical `Nat.HasFullDensityIn` formulation for `Nat.HasThreeTermEgyptianRep 4 n` inside
`{n : ℕ | 2 ≤ n}`. -/
theorem hasFullDensityIn_erdosStraus :
    Nat.HasFullDensityIn
      {n : ℕ | 2 ≤ n ∧ PaperLib.Nat.HasThreeTermEgyptianRep 4 n} {n : ℕ | 2 ≤ n} := by
  refine ⟨fun _ h ↦ h.1,
    Nat.hasZeroDensityIn_mono ?_ hasFullDensityIn_hasSymmetricEgyptianThreeSol.2⟩
  rintro n ⟨hn2, hnot⟩
  exact ⟨hn2, fun hsymm ↦ hnot ⟨hn2, hsymm.2.hasThreeTermEgyptianRep⟩⟩

/-- Continuous-$x$ density-one limit for `Nat.HasThreeTermEgyptianRep 4 n`
(`main.tex`, `lines 752–757`). -/
theorem tendsto_card_erdosStraus_div :
    Tendsto
      (fun x : ℝ ↦
        (((@Finset.filter ℕ (· ∈ {n : ℕ | 2 ≤ n ∧ PaperLib.Nat.HasThreeTermEgyptianRep 4 n})
          (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ) / x))
      atTop (𝓝 1) :=
  (@tendsto_Icc_card_div_real_iff_hasAsymptoticDensity
    {n : ℕ | 2 ≤ n ∧ PaperLib.Nat.HasThreeTermEgyptianRep 4 n} (Classical.decPred _) 1).mpr
    hasAsymptoticDensity_hasThreeTermEgyptianRep_four

end Papers.arxiv_2602_20036
