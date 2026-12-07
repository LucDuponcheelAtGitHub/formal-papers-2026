module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.DyckBijection
public import PaperLib.Combinatorics.PermutationPattern.CatalanAvoidance

import Mathlib.Data.Finset.Sort

/-!
# One-Step Stabilization, Pattern Avoidance (`101` and `201`), and Extension Parameters

Formalization of Section 5.1 of `arXiv:2608.24476v2`
(characterization of one-step stabilization, Catalan enumeration of `S_{n,1}`, and the
prefix/extension parameters for the generating tree of `I_{n,1} = I_n(101, 201)`):

1. **Characterization of one-step stabilization** (`thm:avoid_101_201`): for every finite sequence
   `σ : Fin n → α` over a linear order, $\Theta(\sigma) \in FP_n$ if and only if $\sigma$ avoids
   both patterns `101` and `201`. In particular, $I_{n,1}$ consists precisely of `(101, 201)`-
   avoiding inversion sequences.
2. **Catalan permutations** (`corol:Catalan_permutations`): since every permutation avoids `101`,
   $S_{n,1}$ consists precisely of `201`-avoiding (`312`-avoiding in `1`-based notation)
   permutations, whence $|S_{n,1}| = C_n = \frac{1}{n+1}\binom{2n}{n}$.
3. **Generating-tree extension parameters for $I_{n,1}$**: `maxEntry`, `snocSeq`,
   `allowedExtSet`, the number `semiBaxterP σ` of allowed extensions `≤ maxEntry σ`, and the gap
   `semiBaxterQ σ = n - maxEntry σ`, together with their snoc-update formulas.

## Source correspondence

- `v1.tex`, Section 5:
  - `\label{thm:avoid_101_201}`:
    `Papers.arxiv_2608_24476.lehmerTheta_mem_invSeqFixedPoints_iff_avoids101_and_avoids201`,
    `Papers.arxiv_2608_24476.isThetaFixed_lehmerThetaInt_iff_avoids101_and_avoids201`,
    `Papers.arxiv_2608_24476.mem_invSeqStabilizeSet_one_iff`.
  - `\label{corol:Catalan_permutations}`:
    `Papers.arxiv_2608_24476.mem_permStabilizeSet_one_iff`,
    `Papers.arxiv_2608_24476.permStabilizeSet_one_eq_filter_avoids_perm312`,
    `Papers.arxiv_2608_24476.card_permStabilizeSet_one`,
    `Papers.arxiv_2608_24476.card_permStabilizeSet_one_eq_centralBinom_div`.
  - Section 5 semi-Baxter generating-tree parameters (`I_n(101, 201)`):
    `Papers.arxiv_2608_24476.maxEntry`,
    `Papers.arxiv_2608_24476.snocSeq`,
    `Papers.arxiv_2608_24476.allowedExtSet`,
    `Papers.arxiv_2608_24476.semiBaxterP`,
    `Papers.arxiv_2608_24476.semiBaxterQ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics
open Combinatorics.InversionSequence

section OneStepCharacterization

/-- `thm:avoid_101_201` (general linear-order form): `lehmerTheta σ` is a fixed point of
$\Theta$ if and only if `σ` avoids both patterns `101` and `201`. -/
theorem lehmerTheta_mem_invSeqFixedPoints_iff_avoids101_and_avoids201 {n : ℕ} {α : Type*}
    [LinearOrder α] [DecidableRel ((· < ·) : α → α → Prop)] (σ : Fin n → α) :
    lehmerTheta σ ∈ invSeqFixedPoints n ↔ Avoids101 σ ∧ Avoids201 σ := by
  rw [lehmerTheta_mem_invSeqFixedPoints_iff, avoids101_and_avoids201_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦
      ∃ b c : Fin n, a < b ∧ b < c ∧ σ b < σ c ∧ σ c ≤ σ a
    have hS : S.Nonempty := by
      rcases hnot with ⟨a, b, c, hab, hbc, hbc_lt, hca_le⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, c, hab, hbc, hbc_lt, hca_le⟩⟩
    let a := S.min' hS
    obtain ⟨b, c, hab, hbc, hbc_lt, hca_le⟩ := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hmin : ∀ i : Fin n, i < a → σ i < σ c := by
      intro i hi
      by_contra hge
      have hi_ge : σ c ≤ σ i := not_lt.mp hge
      have hiS : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, b, c, hi.trans hab, hbc, hbc_lt, hi_ge⟩
      exact absurd (S.min'_le i hiS) (not_le_of_gt hi)
    have hsub : insert b (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (a : ℕ)) ⊆
        Finset.univ.filter fun i : Fin n ↦ i < c ∧ σ i < σ c := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hi_lt
      · exact ⟨hbc, hbc_lt⟩
      · exact ⟨(Fin.lt_def.mpr hi_lt).trans (hab.trans hbc), hmin i (Fin.lt_def.mpr hi_lt)⟩
    have hb_not : b ∉ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (a : ℕ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact Fin.le_def.mp hab.le
    have hcard_a : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (a : ℕ)).card = a.1 := by
      rw [Fin.card_filter_val_lt]
      exact Nat.min_eq_right a.2.le
    have hc_ge : a.1 + 1 ≤ (lehmerTheta σ c : ℕ) := by
      rw [val_lehmerTheta]
      calc
        a.1 + 1 = (insert b (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (a : ℕ))).card := by
          rw [Finset.card_insert_of_notMem hb_not, hcard_a]
        _ ≤ (Finset.univ.filter fun i : Fin n ↦ i < c ∧ σ i < σ c).card :=
          Finset.card_le_card hsub
    have ha_lt : (lehmerTheta σ a : ℕ) < a.1 + 1 := (lehmerTheta σ a).isLt
    have hτ_lt : (lehmerTheta σ a : ℕ) < (lehmerTheta σ c : ℕ) := lt_of_lt_of_le ha_lt hc_ge
    have hσ_lt := (h a c (hab.trans hbc)).mpr hτ_lt
    exact absurd hσ_lt (not_lt_of_ge hca_le)
  · intro hav p q hpq
    constructor
    · intro hlt
      exact lehmerTheta_lt_of_lt hpq hlt
    · intro hτ_lt
      by_contra hnot
      have hqp : σ q ≤ σ p := not_lt.mp hnot
      have hsub : (Finset.univ.filter fun i : Fin n ↦ i < q ∧ σ i < σ q) ⊆
          Finset.univ.filter fun i : Fin n ↦ i < p ∧ σ i < σ p := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases lt_trichotomy i p with hip | rfl | hpi
        · exact ⟨hip, lt_of_lt_of_le hi.2 hqp⟩
        · exact absurd (lt_of_lt_of_le hi.2 hqp) (lt_irrefl _)
        · exact absurd ⟨hi.2, hqp⟩ (hav p i q hpi hi.1)
      have hle : (lehmerTheta σ q : ℕ) ≤ (lehmerTheta σ p : ℕ) := by
        rw [val_lehmerTheta, val_lehmerTheta]
        exact Finset.card_le_card hsub
      exact absurd hτ_lt (not_lt_of_ge hle)

/-- `thm:avoid_101_201` (integer-sequence form): `IsThetaFixed (lehmerThetaInt σ)` if and only if
`σ : Fin n → ℤ` avoids both patterns `101` and `201`. -/
theorem isThetaFixed_lehmerThetaInt_iff_avoids101_and_avoids201 {n : ℕ} (σ : Fin n → ℤ) :
    IsThetaFixed (lehmerThetaInt σ) ↔ Avoids101 σ ∧ Avoids201 σ := by
  rw [← lehmerTheta_mem_invSeqFixedPoints_iff_avoids101_and_avoids201 σ,
    isThetaFixed_iff_exists_mem_invSeqFixedPoints]
  constructor
  · rintro ⟨τ, hτ, heq⟩
    have hsub : lehmerTheta σ = τ := funext fun i ↦ Fin.ext (Int.ofNat.inj (heq i))
    rwa [hsub]
  · intro h
    exact ⟨lehmerTheta σ, h, fun _ ↦ rfl⟩

/-- `thm:avoid_101_201` on `InversionSequence n`: `σ ∈ I_{n,1}` if and only if `σ` avoids both
`101` and `201`. -/
theorem mem_invSeqStabilizeSet_one_iff {n : ℕ} (σ : InversionSequence n) :
    σ ∈ invSeqStabilizeSet n 1 ↔
      Avoids101 (fun i ↦ (σ i : ℕ)) ∧ Avoids201 (fun i ↦ (σ i : ℕ)) := by
  rw [mem_invSeqStabilizeSet, Function.iterate_one, invSeqTheta_def]
  exact lehmerTheta_mem_invSeqFixedPoints_iff_avoids101_and_avoids201 (fun i ↦ (σ i : ℕ))

/-- `corol:Catalan_permutations` (characterization): `ω ∈ S_{n,1}` if and only if `ω` avoids `312`
(equivalently `201` in `0`-based values). -/
theorem mem_permStabilizeSet_one_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ permStabilizeSet n 1 ↔ ω.AvoidsPattern PatternPerm.perm312 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, mem_permStabilizeSet_succ_iff, invSeqStabilizeSet_zero,
    lehmerTheta_mem_invSeqFixedPoints_iff_avoids101_and_avoids201,
    and_iff_right (perm_avoids101 ω), perm_avoids201_iff_avoidsPattern_perm312]

/-- `S_{n,1}` coincides with the finset of `312`-avoiding permutations in `Equiv.Perm (Fin n)`. -/
theorem permStabilizeSet_one_eq_filter_avoids_perm312 (n : ℕ) :
    permStabilizeSet n 1 =
      Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm312 := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_permStabilizeSet_one_iff]

/-- `corol:Catalan_permutations`: $|S_{n,1}| = C_n$ for every $n \ge 0$. -/
theorem card_permStabilizeSet_one (n : ℕ) : (permStabilizeSet n 1).card = catalan n := by
  rw [permStabilizeSet_one_eq_filter_avoids_perm312,
    Equiv.Perm.card_avoidsPattern_perm312_eq_catalan]

/-- Binomial-coefficient form of `corol:Catalan_permutations`:
$|S_{n,1}| = \frac{1}{n + 1}\binom{2n}{n}$. -/
theorem card_permStabilizeSet_one_eq_centralBinom_div (n : ℕ) :
    (permStabilizeSet n 1).card = Nat.centralBinom n / (n + 1) := by
  rw [card_permStabilizeSet_one, catalan_eq_centralBinom_div]

end OneStepCharacterization

section GeneratingTree

/-- Maximum coordinate value of an inversion sequence `σ : InversionSequence n`
(`0` when `n = 0`). -/
@[expose] def maxEntry {n : ℕ} (σ : InversionSequence n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (σ i : ℕ)

theorem maxEntry_def {n : ℕ} (σ : InversionSequence n) :
    maxEntry σ = Finset.univ.sup (fun i : Fin n ↦ (σ i : ℕ)) := rfl

theorem le_maxEntry {n : ℕ} (σ : InversionSequence n) (i : Fin n) :
    (σ i : ℕ) ≤ maxEntry σ :=
  Finset.le_sup (f := fun j : Fin n ↦ (σ j : ℕ)) (Finset.mem_univ i)

theorem exists_eq_maxEntry {n : ℕ} (hn : 1 ≤ n) (σ : InversionSequence n) :
    ∃ m : Fin n, (σ m : ℕ) = maxEntry σ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n ↦ (σ i : ℕ))
  refine ⟨m, ?_⟩
  rw [maxEntry, ← Finset.sup'_eq_sup hne]
  exact hm.symm

theorem maxEntry_lt_len {n : ℕ} (hn : 1 ≤ n) (σ : InversionSequence n) :
    maxEntry σ < n := by
  obtain ⟨m, hm⟩ := exists_eq_maxEntry hn σ
  rw [← hm]
  exact (val_le_coe σ m).trans_lt m.isLt

/-- Append entry `x ≤ n` at the end of `σ : InversionSequence n`. -/
@[expose] def snocSeq {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n) :
    InversionSequence (n + 1) :=
  ofBound (fun i : Fin (n + 1) ↦ if hi : i.1 < n then (σ ⟨i.1, hi⟩ : ℕ) else x)
    (fun i ↦ by
      split_ifs with hi
      · exact val_le_coe σ ⟨i.1, hi⟩
      · have := i.isLt
        omega)

theorem snocSeq_def {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n) :
    snocSeq σ x hx =
      ofBound (fun i : Fin (n + 1) ↦ if hi : i.1 < n then (σ ⟨i.1, hi⟩ : ℕ) else x)
        (fun i ↦ by
          split_ifs with hi
          · exact val_le_coe σ ⟨i.1, hi⟩
          · have := i.isLt
            omega) := rfl

@[simp, grind =]
theorem val_snocSeq_lt {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n)
    {i : Fin (n + 1)} (hi : i.1 < n) :
    (snocSeq σ x hx i : ℕ) = (σ ⟨i.1, hi⟩ : ℕ) := by
  simp [snocSeq, hi]

theorem val_snocSeq_castSucc {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n)
    (i : Fin n) :
    (snocSeq σ x hx i.castSucc : ℕ) = (σ i : ℕ) := by
  simp [snocSeq, i.isLt]

@[simp, grind =]
theorem val_snocSeq_last {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n) :
    (snocSeq σ x hx (Fin.last n) : ℕ) = x := by
  simp [snocSeq]

theorem initSeq_snocSeq {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n) :
    initSeq (snocSeq σ x hx) = σ := by
  ext i
  rw [val_initSeq, val_snocSeq_castSucc]

theorem snocSeq_initSeq {n : ℕ} (τ : InversionSequence (n + 1)) :
    snocSeq (initSeq τ) (τ (Fin.last n) : ℕ) (val_le_coe τ (Fin.last n)) = τ := by
  ext i
  by_cases hi : i.1 < n
  · rw [val_snocSeq_lt _ _ _ hi, val_initSeq]
    exact congrArg (fun x : Fin (n + 1) ↦ (τ x : ℕ)) (Fin.ext rfl)
  · have hilast : i = Fin.last n := by
      ext
      simp only [Fin.val_last]
      have := i.isLt
      omega
    subst hilast
    rw [val_snocSeq_last]

/-- Set of values `x ≤ maxEntry σ` that create no `(101, 201)` occurrence when appended to `σ`. -/
@[expose] def allowedExtSet {n : ℕ} (σ : InversionSequence n) : Finset ℕ :=
  (Finset.Iic (maxEntry σ)).filter fun x ↦
    ¬ ∃ a b : Fin n, a < b ∧ (σ b : ℕ) < x ∧ x ≤ (σ a : ℕ)

theorem allowedExtSet_def {n : ℕ} (σ : InversionSequence n) :
    allowedExtSet σ =
      (Finset.Iic (maxEntry σ)).filter (fun x ↦
        ¬ ∃ a b : Fin n, a < b ∧ (σ b : ℕ) < x ∧ x ≤ (σ a : ℕ)) := rfl

@[simp, grind =]
theorem mem_allowedExtSet {n : ℕ} {σ : InversionSequence n} {x : ℕ} :
    x ∈ allowedExtSet σ ↔
      x ≤ maxEntry σ ∧ ∀ a b : Fin n, a < b → ¬ ((σ b : ℕ) < x ∧ x ≤ (σ a : ℕ)) := by
  simp [allowedExtSet]

theorem zero_mem_allowedExtSet {n : ℕ} (σ : InversionSequence n) :
    0 ∈ allowedExtSet σ := by
  rw [mem_allowedExtSet]
  refine ⟨Nat.zero_le _, fun a b _ ⟨hlt, _⟩ ↦ Nat.not_lt_zero _ hlt⟩

/-- First generating-tree parameter `p(σ) = #(allowedExtSet σ) ≥ 1`. -/
@[expose] def semiBaxterP {n : ℕ} (σ : InversionSequence n) : ℕ :=
  (allowedExtSet σ).card

theorem semiBaxterP_def {n : ℕ} (σ : InversionSequence n) :
    semiBaxterP σ = (allowedExtSet σ).card := rfl

/-- Second generating-tree parameter `q(σ) = n - maxEntry σ` (`≥ 1` when `n ≥ 1`). -/
@[expose] def semiBaxterQ {n : ℕ} (σ : InversionSequence n) : ℕ :=
  n - maxEntry σ

theorem semiBaxterQ_def {n : ℕ} (σ : InversionSequence n) :
    semiBaxterQ σ = n - maxEntry σ := rfl

theorem one_le_semiBaxterP {n : ℕ} (σ : InversionSequence n) : 1 ≤ semiBaxterP σ :=
  Finset.card_pos.mpr ⟨0, zero_mem_allowedExtSet σ⟩

theorem one_le_semiBaxterQ {n : ℕ} (hn : 1 ≤ n) (σ : InversionSequence n) :
    1 ≤ semiBaxterQ σ := by
  have hlt := maxEntry_lt_len hn σ
  rw [semiBaxterQ]
  omega

theorem snocSeq_mem_invSeqStabilizeSet_iff {n : ℕ} (σ : InversionSequence n)
    (x : ℕ) (hx : x ≤ n) :
    snocSeq σ x hx ∈ invSeqStabilizeSet (n + 1) 1 ↔
      σ ∈ invSeqStabilizeSet n 1 ∧
        ∀ a b : Fin n, a < b → ¬ ((σ b : ℕ) < x ∧ x ≤ (σ a : ℕ)) := by
  rw [mem_invSeqStabilizeSet_one_iff, mem_invSeqStabilizeSet_one_iff,
    avoids101_and_avoids201_iff, avoids101_and_avoids201_iff]
  constructor
  · intro h
    refine ⟨fun a b c hab hbc ⟨hbc_lt, hca_le⟩ ↦ ?_, fun a b hab ⟨hb_lt, ha_le⟩ ↦ ?_⟩
    · refine h a.castSucc b.castSucc c.castSucc hab hbc ⟨?_, ?_⟩
      · simp only [val_snocSeq_castSucc]
        exact hbc_lt
      · simp only [val_snocSeq_castSucc]
        exact hca_le
    · refine h a.castSucc b.castSucc (Fin.last n) hab (Fin.castSucc_lt_last b) ⟨?_, ?_⟩
      · rw [val_snocSeq_castSucc, val_snocSeq_last]
        exact hb_lt
      · rw [val_snocSeq_last, val_snocSeq_castSucc]
        exact ha_le
  · rintro ⟨hσ, hno⟩ a b c hab hbc ⟨hbc_lt, hca_le⟩
    by_cases hc : c.1 < n
    · have ha : a.1 < n := (show a.1 < b.1 from hab).trans ((show b.1 < c.1 from hbc).trans hc)
      have hb : b.1 < n := (show b.1 < c.1 from hbc).trans hc
      rw [val_snocSeq_lt _ _ _ hb, val_snocSeq_lt _ _ _ hc] at hbc_lt
      rw [val_snocSeq_lt _ _ _ hc, val_snocSeq_lt _ _ _ ha] at hca_le
      exact hσ ⟨a.1, ha⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩ hab hbc ⟨hbc_lt, hca_le⟩
    · have hclast : c = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := c.isLt
        omega
      subst hclast
      have hb : b.1 < n := by
        have : b.1 < (Fin.last n).1 := hbc
        simp only [Fin.val_last] at this
        exact this
      have ha : a.1 < n := (show a.1 < b.1 from hab).trans hb
      rw [val_snocSeq_lt _ _ _ hb, val_snocSeq_last] at hbc_lt
      rw [val_snocSeq_last, val_snocSeq_lt _ _ _ ha] at hca_le
      exact hno ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab ⟨hbc_lt, hca_le⟩

theorem snocSeq_mem_of_gt_maxEntry {n : ℕ} {σ : InversionSequence n}
    (hσ : σ ∈ invSeqStabilizeSet n 1) {x : ℕ} (hx : x ≤ n) (hgt : maxEntry σ < x) :
    snocSeq σ x hx ∈ invSeqStabilizeSet (n + 1) 1 := by
  rw [snocSeq_mem_invSeqStabilizeSet_iff]
  refine ⟨hσ, fun a _ _ ⟨_, ha⟩ ↦ ?_⟩
  have hle := le_maxEntry σ a
  omega

theorem maxEntry_snocSeq {n : ℕ} (σ : InversionSequence n) (x : ℕ) (hx : x ≤ n) :
    maxEntry (snocSeq σ x hx) = max (maxEntry σ) x := by
  apply le_antisymm
  · rw [maxEntry, Finset.sup_le_iff]
    intro i _
    by_cases hi : i.1 < n
    · rw [val_snocSeq_lt _ _ _ hi]
      exact le_max_of_le_left (le_maxEntry σ ⟨i.1, hi⟩)
    · have hilast : i = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      subst hilast
      rw [val_snocSeq_last]
      exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [maxEntry, Finset.sup_le_iff]
      intro i _
      have := le_maxEntry (snocSeq σ x hx) i.castSucc
      rwa [val_snocSeq_castSucc] at this
    · have := le_maxEntry (snocSeq σ x hx) (Fin.last n)
      rwa [val_snocSeq_last] at this

theorem semiBaxterQ_snocSeq_le {n : ℕ} (σ : InversionSequence n) {x : ℕ} (hx : x ≤ n)
    (hle : x ≤ maxEntry σ) :
    semiBaxterQ (snocSeq σ x hx) = semiBaxterQ σ + 1 := by
  rw [semiBaxterQ, semiBaxterQ, maxEntry_snocSeq, max_eq_left hle]
  by_cases hn : n = 0
  · subst hn
    have : maxEntry σ = 0 := by
      rw [maxEntry, Finset.sup_eq_zero]
      intro i _
      exact Fin.elim0 i
    omega
  · have hlt := maxEntry_lt_len (Nat.pos_of_ne_zero hn) σ
    omega

theorem semiBaxterQ_snocSeq_gt {n : ℕ} (σ : InversionSequence n) {x : ℕ} (hx : x ≤ n)
    (hgt : maxEntry σ < x) :
    semiBaxterQ (snocSeq σ x hx) = n + 1 - x := by
  rw [semiBaxterQ, maxEntry_snocSeq, max_eq_right hgt.le]

theorem allowedExtSet_snocSeq_le {n : ℕ} (hn : 1 ≤ n) (σ : InversionSequence n) {x : ℕ}
    (hx : x ≤ n) (hle : x ≤ maxEntry σ) :
    allowedExtSet (snocSeq σ x hx) = (allowedExtSet σ).filter (· ≤ x) := by
  ext y
  simp only [mem_allowedExtSet, Finset.mem_filter, maxEntry_snocSeq, max_eq_left hle]
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨⟨hy, fun a b hab ⟨hb_lt, ha_le⟩ ↦ ?_⟩, ?_⟩
    · refine hall a.castSucc b.castSucc hab ⟨?_, ?_⟩
      · rw [val_snocSeq_castSucc]; exact hb_lt
      · rw [val_snocSeq_castSucc]; exact ha_le
    · by_contra hgt
      have hxy : x < y := not_le.mp hgt
      obtain ⟨m, hm⟩ := exists_eq_maxEntry hn σ
      refine hall m.castSucc (Fin.last n) (Fin.castSucc_lt_last m) ⟨?_, ?_⟩
      · rw [val_snocSeq_last]; exact hxy
      · rw [val_snocSeq_castSucc, hm]; exact hy
  · rintro ⟨⟨hy, hall⟩, hyx⟩
    refine ⟨hy, fun a b hab ⟨hb_lt, ha_le⟩ ↦ ?_⟩
    by_cases hb : b.1 < n
    · have ha : a.1 < n := (show a.1 < b.1 from hab).trans hb
      rw [val_snocSeq_lt _ _ _ hb] at hb_lt
      rw [val_snocSeq_lt _ _ _ ha] at ha_le
      exact hall ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab ⟨hb_lt, ha_le⟩
    · have hblast : b = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := b.isLt
        omega
      subst hblast
      rw [val_snocSeq_last] at hb_lt
      omega

theorem allowedExtSet_snocSeq_gt {n : ℕ} (σ : InversionSequence n) {x : ℕ}
    (hx : x ≤ n) (hgt : maxEntry σ < x) :
    allowedExtSet (snocSeq σ x hx) = allowedExtSet σ ∪ Finset.Ioc (maxEntry σ) x := by
  ext y
  simp only [Finset.mem_union, mem_allowedExtSet, Finset.mem_Ioc, maxEntry_snocSeq,
    max_eq_right hgt.le]
  constructor
  · rintro ⟨hy, hall⟩
    by_cases hym : y ≤ maxEntry σ
    · refine Or.inl ⟨hym, fun a b hab ⟨hb_lt, ha_le⟩ ↦ ?_⟩
      refine hall a.castSucc b.castSucc hab ⟨?_, ?_⟩
      · rw [val_snocSeq_castSucc]; exact hb_lt
      · rw [val_snocSeq_castSucc]; exact ha_le
    · exact Or.inr ⟨not_le.mp hym, hy⟩
  · rintro (⟨hym, hall⟩ | ⟨hym, hyx⟩)
    · refine ⟨hym.trans hgt.le, fun a b hab ⟨hb_lt, ha_le⟩ ↦ ?_⟩
      by_cases hb : b.1 < n
      · have ha : a.1 < n := (show a.1 < b.1 from hab).trans hb
        rw [val_snocSeq_lt _ _ _ hb] at hb_lt
        rw [val_snocSeq_lt _ _ _ ha] at ha_le
        exact hall ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab ⟨hb_lt, ha_le⟩
      · have hblast : b = Fin.last n := by
          ext
          simp only [Fin.val_last]
          have := b.isLt
          omega
        subst hblast
        rw [val_snocSeq_last] at hb_lt
        omega
    · refine ⟨hyx, fun a b hab ⟨_, ha_le⟩ ↦ ?_⟩
      have ha : a.1 < n := by
        have : a.1 < b.1 := hab
        have := b.isLt
        omega
      rw [val_snocSeq_lt _ _ _ ha] at ha_le
      have := le_maxEntry σ ⟨a.1, ha⟩
      omega

theorem semiBaxterP_snocSeq_gt {n : ℕ} (σ : InversionSequence n) {x : ℕ}
    (hx : x ≤ n) (hgt : maxEntry σ < x) :
    semiBaxterP (snocSeq σ x hx) = semiBaxterP σ + (x - maxEntry σ) := by
  rw [semiBaxterP, allowedExtSet_snocSeq_gt σ hx hgt, Finset.card_union_of_disjoint,
    Nat.card_Ioc]
  · rfl
  · rw [Finset.disjoint_left]
    intro y hy hy'
    rw [mem_allowedExtSet] at hy
    rw [Finset.mem_Ioc] at hy'
    omega

private lemma card_filter_le_orderEmbOfFin {S : Finset ℕ} (i : Fin S.card) :
    (S.filter (· ≤ S.orderEmbOfFin rfl i)).card = i.1 + 1 := by
  let e := S.orderEmbOfFin rfl
  have hbij : S.filter (· ≤ e i) = Finset.image e (Finset.Iic i) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨hyS, hyle⟩
      let j := (S.orderIsoOfFin rfl).symm ⟨y, hyS⟩
      refine ⟨j, ?_, ?_⟩
      · rw [← e.le_iff_le]
        have hej : e j = y :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨y, hyS⟩)
        exact hej.symm ▸ hyle
      · exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨y, hyS⟩)
    · rintro ⟨j, hji, rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl j, e.monotone hji⟩
  rw [hbij, Finset.card_image_of_injective _ e.injective, Fin.card_Iic]

theorem semiBaxterP_snocSeq_allowed {n : ℕ} (hn : 1 ≤ n) (σ : InversionSequence n)
    (i : Fin (semiBaxterP σ)) :
    let x := (allowedExtSet σ).orderEmbOfFin rfl i
    have hx : x ≤ n :=
      ((mem_allowedExtSet.mp (Finset.orderEmbOfFin_mem _ rfl i)).1).trans_lt
        (maxEntry_lt_len hn σ) |>.le
    semiBaxterP (snocSeq σ x hx) = i.1 + 1 := by
  intro x hx
  have hle : x ≤ maxEntry σ := (mem_allowedExtSet.mp (Finset.orderEmbOfFin_mem _ rfl i)).1
  rw [semiBaxterP, allowedExtSet_snocSeq_le hn σ hx hle]
  exact card_filter_le_orderEmbOfFin i

end GeneratingTree

end Papers.arxiv_2608_24476
