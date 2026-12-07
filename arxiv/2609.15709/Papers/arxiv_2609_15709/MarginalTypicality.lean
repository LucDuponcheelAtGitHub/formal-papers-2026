module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "The Capacity of the
   Relay Channel", arXiv:2609.15709 (v2), https://arxiv.org/abs/2609.15709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15709.SharpTypicality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Marginal Typicality, Centered Repair, and Section 2 Counterexamples

Product marginal sequence measures `\mu^{(n)}_Y`, repaired centered marginal strong typical sets
`T^{(n)}_\varepsilon(Y)` and `T^{(n)}_*(Y)` (Theorem 2, Corollary 3, and Corollary 4), the
inclusion `T^{(n)}_\varepsilon(Y | x_n) \subseteq T^{(n)}_{|X| \varepsilon}(Y)`, and explicit
counterexamples to the literal uncentered marginal typicality formula
(`typicalsequences.tex:263,282,308`), zero-entry sequence lower mass bound
(`typicalsequences.tex:243,314`), and slack sign (`typicalsequences.tex:253,324`).

## Main declarations

- `Papers.arxiv_2609_15709.marginalSeqPMF`,
  `Papers.arxiv_2609_15709.marginalSeqProb`,
  `Papers.arxiv_2609_15709.marginalSeqSetProb`,
  `Papers.arxiv_2609_15709.marginalTypicalSetLiteral`,
  `Papers.arxiv_2609_15709.marginalTypicalSet`,
  `Papers.arxiv_2609_15709.sharpMarginalTypicalSet`.
- `Papers.arxiv_2609_15709.condTypicalSet_subset_marginalTypicalSet`,
  `Papers.arxiv_2609_15709.one_sub_marginalTypicalSet_prob_le`,
  `Papers.arxiv_2609_15709.tendsto_marginalTypicalSet_prob`,
  `Papers.arxiv_2609_15709.exists_vanishing_sharpMarginalTypicalSet_prob`,
  `Papers.arxiv_2609_15709.exists_vanishing_volume_sharpMarginalTypicalSet`.
- `Papers.arxiv_2609_15709.exists_marginalTypicalSetLiteral_empty`,
  `Papers.arxiv_2609_15709.not_measureOfAMarginalTypicalSet_literal`,
  `Papers.arxiv_2609_15709.not_volumeOfMarginalYInducedByType_literal`,
  `Papers.arxiv_2609_15709.exists_zeroEntryChannel_lowerMassBound_false`,
  `Papers.arxiv_2609_15709.exists_zeroEntropyChannel_signError_false`.

## Source correspondence

Formalizes the marginal typicality results of Section 2 (Theorem 2 and Corollaries 3–4) of
`arXiv:2609.15709v2` (`typicalsequences.tex`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory Real Set

private lemma log_two_pos_marg : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma negMulLog_nonneg_marg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ Real.negMulLog p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · dsimp only [Real.negMulLog_def]
    rw [neg_mul, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le (Real.log_nonpos hp_pos.le hp1)

section MarginalTypicalityAndCounterexamples

variable {X Y : Type*}

/-- Product marginal sequence PMF `\mu^{(n)}_Y(y) = \prod_i p^{(n)}_Y(y_i)`
(Section 2, `typicalsequences.tex`). -/
def marginalSeqPMF [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) : PMF (Fin n → Y) :=
  PMF.pi fun _ : Fin n ↦ typeInducedOutputPMF W hn x

/-- Real-valued marginal sequence probability `\mu^{(n)}_Y(y)`. -/
def marginalSeqProb [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  (marginalSeqPMF W hn x y).toReal

/-- Marginal sequence subset probability `\mu^{(n)}_Y(A)`. -/
def marginalSeqSetProb [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (A : Finset (Fin n → Y)) : ℝ :=
  ∑ y ∈ A, marginalSeqProb W hn x y

/-- Literal uncentered marginal typical set formula at `typicalsequences.tex:263`:
`\{y : N(b | y) / n < \varepsilon\}`. -/
def marginalTypicalSetLiteral [Fintype Y] [DecidableEq Y] {n : ℕ} (ε : ℝ) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y : Fin n → Y ↦ ∀ b : Y, (symbolCount b y : ℝ) / (n : ℝ) < ε

/-- **Counterexample (`typicalsequences.tex:263`)**: for `Y = Bool`, every `n ≥ 1`, and `ε ≤ 1 / 2`,
the literal uncentered set `marginalTypicalSetLiteral ε` is empty. -/
theorem exists_marginalTypicalSetLiteral_empty {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    marginalTypicalSetLiteral (Y := Bool) (n := n) ε = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  simp only [marginalTypicalSetLiteral, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have ht := (hy true).trans_le hε
  have hf := (hy false).trans_le hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : (symbolCount true y : ℝ) / (n : ℝ) + (symbolCount false y : ℝ) / (n : ℝ) = 1 := by
    rw [← add_div]
    have hcard : (symbolCount true y : ℝ) + (symbolCount false y : ℝ) = n := by
      exact_mod_cast (Fintype.sum_bool (fun b ↦ symbolCount b y)).symm.trans (sum_symbolCount_eq y)
    rw [hcard, div_self hn_pos.ne']
  linarith

/-- **Counterexample (Theorem 2, `typicalsequences.tex:282`)**:
under literal `marginalTypicalSetLiteral`, for binary uniform output and `ε = 1 / 2`, no vanishing
sequence `δ_n → 0` can satisfy `1 - δ_n < \mu^{(n)}_Y(T^{(n)}_{1/2, \mathrm{lit}}(Y))` for all
sufficiently large `n`. -/
theorem not_measureOfAMarginalTypicalSet_literal :
    let W : DiscreteChannel Unit Bool := fun _ ↦ PMF.uniformFintype Bool
    let x : ∀ n : ℕ, Fin n → Unit := fun _ _ ↦ ()
    ¬ ∃ (N₀ : ℕ) (δ : ℕ → ℝ), Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        1 - δ n < marginalSeqSetProb W hn (x n) (marginalTypicalSetLiteral (1 / 2)) := by
  intro W x ⟨N₀, δ, hδ_lim, hbound⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, δ n < 1 :=
    hδ_lim.eventually (gt_mem_nhds one_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let n : ℕ := max (max N₀ N₁) 1
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hprob := hbound n hn (le_trans (le_max_left _ _) (le_max_left _ _))
  have hδ1 : δ n < 1 := hN₁ n (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [exists_marginalTypicalSetLiteral_empty hn le_rfl, marginalSeqSetProb, Finset.sum_empty]
    at hprob
  linarith

/-- **Counterexample (Corollary 4, `typicalsequences.tex:308`)**: under literal
`marginalTypicalSetLiteral`, for binary uniform output (`H^{(n)}(Y) = 1`), any eventually positive
vanishing `ε_n → 0` and any vanishing `α_n → 0` eventually give
`marginalTypicalSetLiteral (ε_n) = ∅`, falsifying `H^{(n)}(Y) - α_n < (1/n) log_2 |T_*|`. -/
theorem not_volumeOfMarginalYInducedByType_literal :
    let W : DiscreteChannel Unit Bool := fun _ ↦ PMF.uniformFintype Bool
    let x : ∀ n : ℕ, Fin n → Unit := fun _ _ ↦ ()
    ¬ ∃ (N₀ : ℕ) (ε α : ℕ → ℝ),
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        typeOutputEntropy W hn (x n) - α n <
          Real.logb 2 ((marginalTypicalSetLiteral (Y := Bool) (n := n) (ε n)).card : ℝ) /
            (n : ℝ) := by
  intro W x ⟨N₀, ε, α, hε_lim, hα_lim, hbound⟩
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, ε n ≤ 1 / 2 :=
    (hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, α n < 1 :=
    hα_lim.eventually (gt_mem_nhds one_pos)
  have hev := (eventually_ge_atTop (max N₀ 1)).and (h1.and h2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨hn_max, hεn, hαn⟩ := hN N le_rfl
  have hn : 0 < N := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn_max)
  have hlit := hbound N hn (le_trans (le_max_left _ _) hn_max)
  rw [exists_marginalTypicalSetLiteral_empty hn hεn, Finset.card_empty, Nat.cast_zero,
    Real.logb_zero, zero_div] at hlit
  have hH1 : typeOutputEntropy W hn (x N) = 1 := by
    have hn_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hn
    have hcnt : symbolCount () (x N) = N := by rw [symbolCount_def]; simp [x]
    rw [typeOutputEntropy_def, pmfShannonEntropyReal_def, Fintype.sum_bool]
    have hpt : (typeInducedOutputPMF W hn (x N) true).toReal = 1 / 2 := by
      rw [toReal_typeInducedOutputPMF_apply, Fintype.sum_unique, hcnt, div_self hn_pos.ne', one_mul]
      simp [W, PMF.uniformFintype_apply]
    have hpf : (typeInducedOutputPMF W hn (x N) false).toReal = 1 / 2 := by
      rw [toReal_typeInducedOutputPMF_apply, Fintype.sum_unique, hcnt, div_self hn_pos.ne', one_mul]
      simp [W, PMF.uniformFintype_apply]
    rw [hpt, hpf]
    dsimp only [Real.negMulLog_def]
    rw [one_div, Real.log_inv]
    ring_nf
    exact mul_inv_cancel₀ log_two_pos_marg.ne'
  linarith

/-- **Counterexample (`typicalsequences.tex:243,314`)**: when a channel `W` has a zero-probability
transition `W a b₀ = 0`, for any `n ≥ 2` and `1 / n < ε`, there exists `y ∈ condTypicalSet W ε x`
with `condSeqProb W x y = 0`, refuting `2^{-n(H + K ε)} < condSeqProb W x y`. -/
theorem exists_zeroEntryChannel_lowerMassBound_false :
    ∃ (W : DiscreteChannel Unit Bool) (x : ∀ n : ℕ, Fin n → Unit),
      ∀ {n : ℕ}, 2 ≤ n → ∀ {ε : ℝ}, 1 / (n : ℝ) < ε →
        ∃ y ∈ condTypicalSet W ε (x n), condSeqProb W (x n) y = 0 := by
  let W : DiscreteChannel Unit Bool := fun _ ↦ PMF.pure true
  let x : ∀ n : ℕ, Fin n → Unit := fun _ _ ↦ ()
  refine ⟨W, x, fun {n} hn {ε} hε ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let y : Fin n → Bool := fun i ↦ if i = i₀ then false else true
  have hj_f : jointSymbolCount () false (x n) y = 1 := by
    rw [jointSymbolCount_def]
    have hf : (Finset.univ.filter fun i : Fin n ↦ x n i = () ∧ y i = false) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x, y]
      split_ifs with hi
      · simp [hi]
      · simp [hi]
    rw [hf, Finset.card_singleton]
  have hj_t : jointSymbolCount () true (x n) y = n - 1 := by
    have hsum := sum_jointSymbolCount_eq () (x n) y
    rw [Fintype.sum_bool, hj_f] at hsum
    have hcnt : symbolCount () (x n) = n := by
      rw [symbolCount_def]
      simp [x]
    omega
  have hy_typ : y ∈ condTypicalSet W ε (x n) := by
    rw [mem_condTypicalSet_iff]
    intro a b
    rcases a with ⟨⟩
    have hcnt : symbolCount () (x n) = n := by
      rw [symbolCount_def]
      simp [x]
    cases b with
    | false =>
      have hWf : (W () false).toReal = 0 := by simp [W]
      rw [hj_f, hWf, zero_mul, sub_zero, Nat.cast_one, abs_of_pos (by positivity)]
      exact hε
    | true =>
      have hWt : (W () true).toReal = 1 := by simp [W]
      rw [hj_t, hcnt, hWt, div_self hn_real.ne', one_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (le_trans (by norm_num) hn), Nat.cast_one]
      rw [hcast, show ((n : ℝ) - 1) / (n : ℝ) - 1 = -(1 / (n : ℝ)) by field_simp; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hε
  have hprob0 : condSeqProb W (x n) y = 0 := by
    rw [condSeqProb_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [W, y])
  exact ⟨y, hy_typ, hprob0⟩

/-- **Counterexample (`typicalsequences.tex:253,324`)**: for a deterministic channel on `Unit`,
`H^{(n)}(Y | X) = 0` and `(sharpCondTypicalSet W x).card = 1`, while the slack formula at
`typicalsequences.tex:253` with `K = 0` gives `α_n = (1 / n) log_2 (1 - δ_n) < 0` when
`0 < δ_n < 1`, so `(1 / n) log_2 |T_*| > H^{(n)} + α_n` violates the upper bounds at
`typicalsequences.tex:237,308`. -/
theorem exists_zeroEntropyChannel_signError_false :
    let W : DiscreteChannel Unit Unit := fun _ ↦ PMF.pure ()
    let x : ∀ n : ℕ, Fin n → Unit := fun _ _ ↦ ()
    ∀ (n : ℕ) (hn : 0 < n) (δ : ℝ), 0 < δ → δ < 1 →
      let α_eq253 : ℝ := Real.logb 2 (1 - δ) / (n : ℝ)
      typeCondEntropy W hn (x n) + α_eq253 <
        Real.logb 2 ((sharpCondTypicalSet W (x n)).card : ℝ) / (n : ℝ) := by
  intro W x n hn δ hδ0 hδ1 α_eq253
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH0 : typeCondEntropy W hn (x n) = 0 := by
    rw [typeCondEntropy_def]
    simp [W, pmfShannonEntropyReal_pure]
  have hcard1 : (sharpCondTypicalSet W (x n)).card = 1 := by
    let y₀ : Fin n → Unit := fun _ ↦ ()
    have huniv : (Finset.univ : Finset (Fin n → Unit)) = {y₀} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Subsingleton.elim _ _, fun _ ↦ trivial⟩
    have hmem : y₀ ∈ sharpCondTypicalSet W (x n) := by
      rw [mem_sharpCondTypicalSet_iff, mem_condTypicalSet_iff]
      intro a b
      rcases a with ⟨⟩
      rcases b with ⟨⟩
      have hcnt : symbolCount () (x n) = n := by rw [symbolCount_def]; simp [x]
      have hj : jointSymbolCount () () (x n) y₀ = n := by
        rw [jointSymbolCount_def]; simp [x, y₀]
      rw [hcnt, hj, div_self hn_pos.ne']
      simp [W, sharpEps_pos n]
    have hsub : sharpCondTypicalSet W (x n) = {y₀} := by
      apply Finset.Subset.antisymm
      · intro y _
        rw [← huniv]
        exact Finset.mem_univ y
      · exact Finset.singleton_subset_iff.mpr hmem
    rw [hsub, Finset.card_singleton]
  have hlog_neg : α_eq253 < 0 := by
    dsimp [α_eq253]
    refine div_neg_of_neg_of_pos ?_ hn_pos
    rw [Real.logb]
    refine div_neg_of_neg_of_pos ?_ log_two_pos_marg
    exact Real.log_neg (by linarith) (by linarith)
  rw [hH0, hcard1, Nat.cast_one, Real.logb_one, zero_div, zero_add]
  exact hlog_neg

/-- Repaired centered marginal strong typical set
`T^{(n)}_\varepsilon(Y) = \{y : |N(b | y) / n - p^{(n)}_Y(b)| < \varepsilon\}`. -/
def marginalTypicalSet [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (ε : ℝ) (x : Fin n → X) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y : Fin n → Y ↦ ∀ b : Y,
    |(symbolCount b y : ℝ) / (n : ℝ) - (typeInducedOutputPMF W hn x b).toReal| < ε

/-- Definitional unfolding of `marginalTypicalSet`. -/
lemma marginalTypicalSet_def [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (ε : ℝ) (x : Fin n → X) :
    marginalTypicalSet W hn ε x = Finset.univ.filter fun y : Fin n → Y ↦ ∀ b : Y,
      |(symbolCount b y : ℝ) / (n : ℝ) - (typeInducedOutputPMF W hn x b).toReal| < ε := rfl

/-- Membership characterization for `marginalTypicalSet`. -/
@[simp, grind =]
theorem mem_marginalTypicalSet_iff [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : DiscreteChannel X Y} {n : ℕ} {hn : 0 < n} {ε : ℝ} {x : Fin n → X} {y : Fin n → Y} :
    y ∈ marginalTypicalSet W hn ε x ↔ ∀ b : Y,
      |(symbolCount b y : ℝ) / (n : ℝ) - (typeInducedOutputPMF W hn x b).toReal| < ε := by
  simp [marginalTypicalSet_def]

/-- Inclusion `condTypicalSet W ε x ⊆ marginalTypicalSet W hn (Fintype.card X * ε) x`
for the repaired centered marginal typical set (repaired
`thepointtopointdiscretememorylesschannel.tex:104`). -/
theorem condTypicalSet_subset_marginalTypicalSet [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (x : Fin n → X) :
    condTypicalSet W ε x ⊆ marginalTypicalSet W hn ((Fintype.card X : ℝ) * ε) x := by
  intro y hy
  rw [mem_condTypicalSet_iff] at hy
  rw [mem_marginalTypicalSet_iff]
  intro b
  by_cases hX0 : Fintype.card X = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX0
    have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.card_pos.mp (by simpa using hn)
    obtain ⟨i₀, _⟩ := hn_ne
    exact False.elim (IsEmpty.elim ‹IsEmpty X› (x i₀))
  · have hX_pos : 0 < Fintype.card X := Nat.pos_of_ne_zero hX0
    have : Nonempty X := Fintype.card_pos_iff.mp hX_pos
    have hsum_N : (symbolCount b y : ℝ) = ∑ a : X, (jointSymbolCount a b x y : ℝ) := by
      have hnat : symbolCount b y = ∑ a : X, jointSymbolCount a b x y := by
        simp_rw [jointSymbolCount_def, symbolCount_def, Finset.card_filter,
          Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin n)))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hyb : y i = b
        · simp [hyb]
        · simp [hyb]
      exact_mod_cast hnat
    rw [hsum_N, Finset.sum_div, toReal_typeInducedOutputPMF_apply, ← Finset.sum_sub_distrib]
    calc |∑ a : X, ((jointSymbolCount a b x y : ℝ) / (n : ℝ) -
            ((symbolCount a x : ℝ) / (n : ℝ)) * (W a b).toReal)|
        ≤ ∑ a : X, |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
            ((symbolCount a x : ℝ) / (n : ℝ)) * (W a b).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _a : X, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ by
          rw [mul_comm ((symbolCount a x : ℝ) / (n : ℝ)) ((W a b).toReal)]
          exact hy a b
      _ = (Fintype.card X : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private def singletonOutputChannel [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) : DiscreteChannel Unit Y :=
  fun _ ↦ typeInducedOutputPMF W hn x

private lemma marginalTypicalSet_eq_condTypicalSet [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (ε : ℝ) (x : Fin n → X) :
    marginalTypicalSet W hn ε x =
      condTypicalSet (singletonOutputChannel W hn x) ε (fun _ : Fin n ↦ ()) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext y
  rw [mem_marginalTypicalSet_iff, mem_condTypicalSet_iff]
  refine ⟨fun h a b ↦ ?_, fun h b ↦ ?_⟩
  · rcases a with ⟨⟩
    have hcnt : symbolCount () (fun _ : Fin n ↦ ()) = n := by rw [symbolCount_def]; simp
    have hj : jointSymbolCount () b (fun _ : Fin n ↦ ()) y = symbolCount b y := by
      rw [jointSymbolCount_def, symbolCount_def]
      simp
    rw [hcnt, hj, div_self hn_pos.ne', mul_one]
    exact h b
  · have hcnt : symbolCount () (fun _ : Fin n ↦ ()) = n := by rw [symbolCount_def]; simp
    have hj : jointSymbolCount () b (fun _ : Fin n ↦ ()) y = symbolCount b y := by
      rw [jointSymbolCount_def, symbolCount_def]
      simp
    have h0 := h () b
    rwa [hcnt, hj, div_self hn_pos.ne', mul_one] at h0

private lemma marginalSeqProb_eq_condSeqProb [Fintype X] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) :
    marginalSeqProb W hn x y =
      condSeqProb (singletonOutputChannel W hn x) (fun _ : Fin n ↦ ()) y := by
  rw [marginalSeqProb, marginalSeqPMF, condSeqProb_def, condSeqPMF_def, dmcExtend_def]
  rfl

private lemma marginalSeqSetProb_eq_condSeqSetProb [Fintype X] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) (A : Finset (Fin n → Y)) :
    marginalSeqSetProb W hn x A =
      condSeqSetProb (singletonOutputChannel W hn x) (fun _ : Fin n ↦ ()) A := by
  rw [marginalSeqSetProb, condSeqSetProb_def]
  exact Finset.sum_congr rfl fun y _ ↦ marginalSeqProb_eq_condSeqProb W hn x y

private lemma typeCondEntropy_singletonOutputChannel [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    typeCondEntropy (singletonOutputChannel W hn x) hn (fun _ : Fin n ↦ ()) =
      typeOutputEntropy W hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [typeCondEntropy_def, typeOutputEntropy_def]
  have hcnt : symbolCount () (fun _ : Fin n ↦ ()) = n := by rw [symbolCount_def]; simp
  simp [hcnt, div_self hn_pos.ne', singletonOutputChannel]

/-- Uniform finite-sample Chebyshev bound for centered `marginalTypicalSet`: for any codeword
`x : Fin n → X` with `1 / ε^2 < n`,
`1 - marginalSeqSetProb W hn x (marginalTypicalSet W hn ε x) ≤ |Y| / (4 * Real.sqrt n * ε^2)`. -/
theorem one_sub_marginalTypicalSet_prob_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hn_eps : 1 / ε ^ 2 < (n : ℝ)) (x : Fin n → X) :
    1 - marginalSeqSetProb W hn x (marginalTypicalSet W hn ε x) ≤
      (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) := by
  have hcheb := one_sub_condTypicalSet_prob_le (singletonOutputChannel W hn x) hn hε0 hn_eps
    (fun _ : Fin n ↦ ())
  rw [Fintype.card_unit, Nat.cast_one, one_mul, ← marginalTypicalSet_eq_condTypicalSet,
    ← marginalSeqSetProb_eq_condSeqSetProb] at hcheb
  exact hcheb

/-- Uniform measure concentration of centered `marginalTypicalSet` across all codeword sequences
(repaired Theorem 2). -/
theorem tendsto_marginalTypicalSet_prob [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (N₀ : ℕ) (δ : ℕ → ℝ), Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ (x : ∀ n : ℕ, Fin n → X) (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        1 - δ n < marginalSeqSetProb W hn (x n) (marginalTypicalSet W hn ε (x n)) := by
  let N₀ : ℕ := Nat.floor (1 / ε ^ 2) + 1
  let δ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else ((Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * ε ^ 2)
  refine ⟨N₀, δ, ?_, fun x n hn hN ↦ ?_⟩
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * ε ^ 2))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * Real.sqrt n * ε ^ 2)
          Filter.atTop Filter.atTop :=
        (hsq.const_mul_atTop (by norm_num)).atTop_mul_const (sq_pos_of_pos hε0)
      exact tendsto_const_nhds.div_atTop hden
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp [δ, Nat.ne_of_gt hn1]
  · have hn_eps : 1 / ε ^ 2 < (n : ℝ) :=
      (Nat.lt_floor_add_one (1 / ε ^ 2)).trans_le (by exact_mod_cast hN)
    have hcheb := one_sub_marginalTypicalSet_prob_le W hn hε0 hn_eps (x n)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hstrict : (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) < δ n := by
      simp only [δ, hn.ne', ite_false]
      exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
    linarith

/-- Sharply strong-typical marginal set `T^{(n)}_*(Y)` (Corollary 3). -/
def sharpMarginalTypicalSet [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) : Finset (Fin n → Y) :=
  marginalTypicalSet W hn (sharpEps n) x

/-- Definitional unfolding of `sharpMarginalTypicalSet`. -/
lemma sharpMarginalTypicalSet_def [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    sharpMarginalTypicalSet W hn x = marginalTypicalSet W hn (sharpEps n) x := rfl

/-- Measure concentration of `sharpMarginalTypicalSet` (repaired Corollary 3). -/
theorem exists_vanishing_sharpMarginalTypicalSet_prob [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) (x : ∀ n : ℕ, Fin n → X) :
    ∃ (N₀ : ℕ) (δ : ℕ → ℝ), Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        1 - δ n < marginalSeqSetProb W hn (x n) (sharpMarginalTypicalSet W hn (x n)) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 / (sharpEps n) ^ 2 < (n : ℝ) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hgt : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      hpow.eventually_gt_atTop 2
    filter_upwards [hgt, eventually_ge_atTop 1] with n hn2 hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hinv_eq : 1 / (sharpEps n) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      rw [sharpEps_def, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le,
        ← Real.rpow_neg hn1_pos.le]
      norm_num
    have hle1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by norm_num)
    rw [Real.rpow_one] at hle1
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by push_cast; rfl
    have hsq_pos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by positivity
    have h4 : (4 : ℝ) < (((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have hpow4 : ((((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le,
        ← Real.rpow_mul hn1_pos.le]
      norm_num
    nlinarith
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let δ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else ((Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * (sharpEps n) ^ 2)
  refine ⟨N₀, δ, ?_, fun n hn hN ↦ ?_⟩
  · have hpow_top : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have hge : ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n * (sharpEps n) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]
      have hpow_le : (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hn1_pos hn1_le (by norm_num)
      have hsharp_sq : (sharpEps n) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [sharpEps_def, ← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num
      have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hn_pos.le _)
        _ = (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hn_pos.le _)
        _ = Real.sqrt n * (sharpEps n) ^ 2 := by
            rw [hsharp_sq, Real.sqrt_eq_rpow, mul_comm]
    have hden_top : Filter.Tendsto (fun n : ℕ ↦ 4 * (Real.sqrt n * (sharpEps n) ^ 2))
        Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_mono' Filter.atTop hge hpow_top).const_mul_atTop (by norm_num)
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card Y : ℝ) + 1) / (4 * (Real.sqrt n * (sharpEps n) ^ 2)))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hden_top
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp only [δ, Nat.ne_of_gt hn1, ite_false]
    ring
  · have hn_eps := hN₀ n hN
    have hcheb := one_sub_condTypicalSet_prob_le (singletonOutputChannel W hn (x n)) hn
      (sharpEps_pos n) hn_eps (fun _ : Fin n ↦ ())
    rw [Fintype.card_unit, Nat.cast_one, one_mul, ← marginalTypicalSet_eq_condTypicalSet,
      ← sharpMarginalTypicalSet_def, ← marginalSeqSetProb_eq_condSeqSetProb] at hcheb
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hstrict : (Fintype.card Y : ℝ) / (4 * Real.sqrt n * (sharpEps n) ^ 2) < δ n := by
      simp only [δ, hn.ne', ite_false]
      exact div_lt_div_of_pos_right (lt_add_one _) (by positivity [sharpEps_pos n])
    linarith

/-- Normalized volume-exponent convergence of `sharpMarginalTypicalSet`
(repaired Corollary 4):
for any codeword sequence `x : ∀ n, Fin n → X`, there exists a vanishing sequence `α_Y → 0`
such that for all sufficiently large `n ≥ 1`,
`H^{(n)}(Y) - α_Y n < (1 / n) * log_2 |T^{(n)}_*(Y)| < H^{(n)}(Y) + α_Y n`. -/
theorem exists_vanishing_volume_sharpMarginalTypicalSet [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) (x : ∀ n : ℕ, Fin n → X) :
    ∃ (N₀ : ℕ) (α : ℕ → ℝ), Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        typeOutputEntropy W hn (x n) - α n <
          Real.logb 2 ((sharpMarginalTypicalSet W hn (x n)).card : ℝ) / (n : ℝ) ∧
        Real.logb 2 ((sharpMarginalTypicalSet W hn (x n)).card : ℝ) / (n : ℝ) <
          typeOutputEntropy W hn (x n) + α n := by
  obtain ⟨N₁, δ, hδ_lim, hδ_prob⟩ := exists_vanishing_sharpMarginalTypicalSet_prob W x
  have hev_eps : ∀ᶠ n : ℕ in Filter.atTop,
      sharpEps n ≤ 1 / 3 ∧ (Fintype.card Y : ℝ) * sharpEps n ≤ 1 / 2 := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, sharpEps n < 1 / 3 :=
      tendsto_sharpEps_zero.eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, (Fintype.card Y : ℝ) * sharpEps n < 1 / 2 := by
      have hm : Filter.Tendsto (fun n : ℕ ↦ (Fintype.card Y : ℝ) * sharpEps n)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul tendsto_sharpEps_zero
      exact hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  have hev_δ : ∀ᶠ n : ℕ in Filter.atTop, δ n < 1 / 2 :=
    hδ_lim.eventually (gt_mem_nhds (by norm_num))
  have hev_all := (eventually_ge_atTop (max N₁ 1)).and (hev_eps.and hev_δ)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  let C : ℝ := (Fintype.card Y : ℝ) / Real.log 2
  let β : ℕ → ℝ := fun n ↦
    C * (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog (sharpEps n))
  let γ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2) + 1 / (n : ℝ)
  let α : ℕ → ℝ := fun n ↦ β n + γ n
  have hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ 4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul tendsto_sharpEps_zero).mul_const
        (Real.log ((Fintype.card Y : ℝ) + 2)))
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 3 * Real.negMulLog (sharpEps n))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_negMulLog_sharpEps_zero
    simpa [β] using tendsto_const_nhds.mul (h1.add h2)
  have hγ_lim : Filter.Tendsto γ Filter.atTop (nhds 0) := by
    have hmin_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - min (δ n) (1 / 2))
        Filter.atTop (nhds 1) := by
      have hm : Filter.Tendsto (fun n : ℕ ↦ min (δ n) (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
        simpa using hδ_lim.min (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      simpa using tendsto_const_nhds.sub hm
    have hlog_lim : Filter.Tendsto (fun n : ℕ ↦ -Real.log (1 - min (δ n) (1 / 2)))
        Filter.atTop (nhds 0) := by
      have hl : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 - min (δ n) (1 / 2)))
          Filter.atTop (nhds (Real.log 1)) :=
        Real.continuousAt_log one_ne_zero |>.tendsto.comp hmin_lim
      simpa using hl.neg
    have hden_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log 2)
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const log_two_pos_marg
    have hq_lim : Filter.Tendsto
        (fun n : ℕ ↦ -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2) + 1 / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun n : ℕ ↦ -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2))
          Filter.atTop (nhds 0) := hlog_lim.div_atTop hden_lim
      have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa using h1.add h2
    refine hq_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp [γ, Nat.ne_of_gt hn1]
  refine ⟨N₀, α, ?_, fun n hn hN ↦ ?_⟩
  · simpa [α] using hβ_lim.add hγ_lim
  · obtain ⟨hn_max, ⟨hε13, hεY⟩, hδ_half⟩ := hN₀ n hN
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_max
    have hprob := hδ_prob n hn hn1
    let W_u := singletonOutputChannel W hn (x n)
    let x_u : Fin n → Unit := fun _ ↦ ()
    have hset_eq : sharpMarginalTypicalSet W hn (x n) = sharpCondTypicalSet W_u x_u := by
      rw [sharpMarginalTypicalSet_def, sharpCondTypicalSet_def]
      exact marginalTypicalSet_eq_condTypicalSet W hn (sharpEps n) (x n)
    have hH_eq : typeCondEntropy W_u hn x_u = typeOutputEntropy W hn (x n) :=
      typeCondEntropy_singletonOutputChannel W hn (x n)
    have hprob_u : 1 - δ n < condSeqSetProb W_u x_u (sharpCondTypicalSet W_u x_u) := by
      rw [← hset_eq, ← marginalSeqSetProb_eq_condSeqSetProb]
      exact hprob
    have h1δ_pos : 0 < 1 - δ n := by linarith
    have hcard_pos : 0 < ((sharpCondTypicalSet W_u x_u).card : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (sharpCondTypicalSet W_u x_u).card = 0 :=
        Nat.cast_eq_zero.mp (le_antisymm hle (Nat.cast_nonneg _))
      rw [Finset.card_eq_zero] at h0
      rw [h0, condSeqSetProb_def, Finset.sum_empty] at hprob_u
      linarith
    have hub_point : ∀ y ∈ sharpCondTypicalSet W_u x_u,
        condSeqProb W_u x_u y ≤
          Real.exp (-((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
            (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)))) := by
      intro y hy
      have h := condSeqProb_le_exp_neg_typeCondEntropy W_u hn (sharpEps_pos n) hε13 x_u hy
      rwa [Fintype.card_unit, Nat.cast_one, one_mul, hH_eq] at h
    have hmass_ub : condSeqSetProb W_u x_u (sharpCondTypicalSet W_u x_u) ≤
        ((sharpCondTypicalSet W_u x_u).card : ℝ) *
          Real.exp (-((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
            (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)))) := by
      rw [condSeqSetProb_def]
      calc ∑ y ∈ sharpCondTypicalSet W_u x_u, condSeqProb W_u x_u y
          ≤ ∑ _y ∈ sharpCondTypicalSet W_u x_u,
              Real.exp (-((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
                (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)))) :=
            Finset.sum_le_sum hub_point
        _ = ((sharpCondTypicalSet W_u x_u).card : ℝ) *
              Real.exp (-((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
                (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hdiv_lt : (1 - δ n) * Real.exp ((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
        (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))) <
        ((sharpCondTypicalSet W_u x_u).card : ℝ) := by
      calc (1 - δ n) * Real.exp ((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
            (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)))
          < condSeqSetProb W_u x_u (sharpCondTypicalSet W_u x_u) *
              Real.exp ((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
                (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))) :=
            mul_lt_mul_of_pos_right hprob_u (Real.exp_pos _)
        _ ≤ (((sharpCondTypicalSet W_u x_u).card : ℝ) *
              Real.exp (-((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
                (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))))) *
              Real.exp ((n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
                (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))) :=
            mul_le_mul_of_nonneg_right hmass_ub (Real.exp_pos _).le
        _ = ((sharpCondTypicalSet W_u x_u).card : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hlog_lb : Real.log (1 - δ n) + (n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) -
        (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)) <
        Real.log ((sharpCondTypicalSet W_u x_u).card : ℝ) := by
      have hpos_lhs : 0 < (1 - δ n) * Real.exp ((n : ℝ) *
          (Real.log 2 * typeOutputEntropy W hn (x n) -
            (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))) :=
        mul_pos h1δ_pos (Real.exp_pos _)
      have hl := Real.log_lt_log hpos_lhs hdiv_lt
      rwa [Real.log_mul h1δ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hγ_ge : -Real.log (1 - δ n) / ((n : ℝ) * Real.log 2) < γ n := by
      have hmin_eq : min (δ n) (1 / 2) = δ n := min_eq_left hδ_half.le
      simp only [γ, hn.ne', ite_false, hmin_eq]
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hβ_ge_neg : ((Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n)) / Real.log 2 ≤ β n := by
      dsimp [β, C]
      have h1 : 0 ≤ 4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) :=
        mul_nonneg (by positivity [sharpEps_pos n]) (Real.log_nonneg (by linarith))
      have h2 : 0 ≤ Real.negMulLog (sharpEps n) :=
        negMulLog_nonneg_marg (sharpEps_pos n).le (sharpEps_le_one n)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) log_two_pos_marg.le
    have hlb : typeOutputEntropy W hn (x n) - α n <
        Real.logb 2 ((sharpCondTypicalSet W_u x_u).card : ℝ) / (n : ℝ) := by
      rw [Real.logb, div_div, mul_comm (Real.log 2) (n : ℝ),
        lt_div_iff₀ (mul_pos hn_pos log_two_pos_marg)]
      have hstep1 : ((n : ℝ) * Real.log 2) * (-γ n) < Real.log (1 - δ n) := by
        have hγ' := (div_lt_iff₀ (mul_pos hn_pos log_two_pos_marg)).mp hγ_ge
        linarith
      have hstep2 : ((n : ℝ) * Real.log 2) * (-β n) ≤
          -((n : ℝ) * ((Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))) := by
        have hβ' := (div_le_iff₀ log_two_pos_marg).mp hβ_ge_neg
        nlinarith
      dsimp [α]
      linarith
    have hub_exp := card_condTypicalSet_le_exp W_u hn (sharpEps_pos n) hεY x_u
    rw [Fintype.card_unit, Nat.cast_one, one_mul, hH_eq] at hub_exp
    have hlog_ub : Real.log ((sharpCondTypicalSet W_u x_u).card : ℝ) ≤
        (n : ℝ) * (Real.log 2 * typeOutputEntropy W hn (x n) +
          (Fintype.card Y : ℝ) *
            (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) +
              3 * Real.negMulLog (sharpEps n))) := by
      have hl := Real.log_le_log hcard_pos hub_exp
      rwa [Real.log_exp] at hl
    have hγ_pos : 0 < γ n := by
      simp only [γ, hn.ne', ite_false]
      have h1le : 1 - min (δ n) (1 / 2) ≤ 1 := by
        have hmin_nn : 0 ≤ min (δ n) (1 / 2) := by
          rcases le_total (δ n) (1 / 2) with h | h
          · rw [min_eq_left h]
            by_contra hneg
            push Not at hneg
            have hgt1 : 1 < 1 - δ n := by linarith
            linarith [condSeqSetProb_le_one W_u x_u (sharpCondTypicalSet W_u x_u)]
          · rw [min_eq_right h]
            norm_num
        linarith
      have h1pos : 0 < 1 - min (δ n) (1 / 2) := by linarith [min_le_right (δ n) (1 / 2)]
      have hln : 0 ≤ -Real.log (1 - min (δ n) (1 / 2)) :=
        neg_nonneg.mpr (Real.log_nonpos h1pos.le h1le)
      have hq_nn : 0 ≤ -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2) :=
        div_nonneg hln (mul_pos hn_pos log_two_pos_marg).le
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hub : Real.logb 2 ((sharpCondTypicalSet W_u x_u).card : ℝ) / (n : ℝ) <
        typeOutputEntropy W hn (x n) + α n := by
      rw [Real.logb, div_div, mul_comm (Real.log 2) (n : ℝ),
        div_lt_iff₀ (mul_pos hn_pos log_two_pos_marg)]
      have hβ_eq : ((n : ℝ) * Real.log 2) * β n =
          (n : ℝ) * ((Fintype.card Y : ℝ) *
            (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) +
              3 * Real.negMulLog (sharpEps n))) := by
        dsimp [β, C]
        have hne : Real.log 2 ≠ 0 := log_two_pos_marg.ne'
        field_simp
      have hγ_mul : 0 < ((n : ℝ) * Real.log 2) * γ n :=
        mul_pos (mul_pos hn_pos log_two_pos_marg) hγ_pos
      dsimp [α]
      nlinarith
    rw [hset_eq]
    exact ⟨hlb, hub⟩

end MarginalTypicalityAndCounterexamples

end Papers.arxiv_2609_15709

end
