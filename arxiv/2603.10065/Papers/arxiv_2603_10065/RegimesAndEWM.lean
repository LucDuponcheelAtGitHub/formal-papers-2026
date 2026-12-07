module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Possibility.Basic
public import Papers.arxiv_2603_10065.EntropyLemma

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Regimes, Smolyak Design, and 7D 106-Point EWM Stress Diagnostics

Formalizes the sound operational regime structure, Smolyak filter-design theorems, and Epistemic
Width Monitor (EWM) diagnostics from Sections 1.3, 4, 6, and 7 of Moriba Kemessia Jah,
*The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets Popperian Falsification*
(`arXiv:2603.10065v2`), under standard Lean axioms.

## Source correspondence (`ESPF_Optimality_v5.tex`)

- Sections 1.3 & 4 (regime taxonomy & PCRB target survivor cardinality):
  `IsFalsificationRegime`, `IsDiffusionRegime`,
  `not_isFalsificationRegime_iff_isDiffusionRegime`, `isFalsificationRegime_or_isDiffusionRegime`,
  `isFalsificationRegime_iff_det_lt_one`, `isDiffusionRegime_iff_one_le_det`,
  `espfPCRBTargetSurvivors`, `espfPCRBTargetSurvivors_le`,
  `espfPCRBTargetSurvivors_eq_self_of_zero`.
- Sections 7.2 & 7.4 (Smolyak L2 vs L3 & gradient loss):
  `eq_univ_of_minSurvivors_le_of_eq_minSurvivors`,
  `exists_proper_survivor_subset_of_minSurvivors_le_lt`, `smolyak_level3_sevenDim_pruning`,
  `forfeiting_gradient_increases_entropy`.
- Section 6 (EWM diagnostics & 7D 106-point stress behavior):
  `espfNecessity`, `espfNecessity_eq_one_sub_sSup`, `espfNecessity_eq_necessity`,
  `espfNecessity_mem_Icc`, `espfNecessity_uniform_eq_zero`,
  `espfPruneCount`, `espfPruneCount_add_card`, `espfRawMaxSurprisal`,
  `espfAggregateSurprisal_le_rawMaxSurprisal`, `espfShannonSurrogate`,
  `espfShannonSurrogate_nonneg`, `espfShannonSurrogate_uniform`,
  `exists_ewm_sevenDim_106_stress_without_regime_flip`,
  `exists_ewm_necessity_saturation_sevenDim_106`.

## Scope note

Theorem 4.1 depends on Lemmas 3.3 and 3.7 (whose unconstrained statements are refuted in
`PCRBAndMinimax.lean` and documented in `Papers/arxiv_2603_10065/README.md`
(`## Formalization Notes`)) and is omitted here.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2603_10065

/-! ### 1. Operational regimes and PCRB target survivor cardinality -/

section RegimesAndTargetCardinality

/-- The Popperian falsification regime $\log \det \Pi_k < 0$ (equivalently $\det \Pi_k < 1$ for
$\Pi_k \succ 0$). -/
def IsFalsificationRegime {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Real.log P.det < 0

/-- Definitional unfolding of `IsFalsificationRegime`. -/
theorem isFalsificationRegime_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsFalsificationRegime P = (Real.log P.det < 0) := by
  rw [IsFalsificationRegime]

/-- The Jaynesian diffusion regime $\log \det \Pi_k \ge 0$ (equivalently $\det \Pi_k \ge 1$ for
$\Pi_k \succ 0$). -/
def IsDiffusionRegime {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 ≤ Real.log P.det

/-- Definitional unfolding of `IsDiffusionRegime`. -/
theorem isDiffusionRegime_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsDiffusionRegime P = (0 ≤ Real.log P.det) := by
  rw [IsDiffusionRegime]

/-- The falsification and diffusion regimes are logical complements. -/
@[simp]
theorem not_isFalsificationRegime_iff_isDiffusionRegime {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsFalsificationRegime P ↔ IsDiffusionRegime P := by
  rw [isFalsificationRegime_def, isDiffusionRegime_def, not_lt]

/-- Every shape matrix lies in either the falsification regime or the diffusion regime. -/
theorem isFalsificationRegime_or_isDiffusionRegime {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsFalsificationRegime P ∨ IsDiffusionRegime P := by
  rw [isFalsificationRegime_def, isDiffusionRegime_def]
  exact lt_or_ge (Real.log P.det) 0

/-- For a positive-definite shape matrix $\Pi_k \succ 0$, `IsFalsificationRegime` holds if and
only if $\det \Pi_k < 1$. -/
theorem isFalsificationRegime_iff_det_lt_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    IsFalsificationRegime P ↔ P.det < 1 := by
  rw [isFalsificationRegime_def]
  exact Real.log_neg_iff hP.det_pos

/-- For a positive-definite shape matrix $\Pi_k \succ 0$, `IsDiffusionRegime` holds if and only
if $1 \le \det \Pi_k$. -/
theorem isDiffusionRegime_iff_one_le_det {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    IsDiffusionRegime P ↔ 1 ≤ P.det := by
  rw [isDiffusionRegime_def]
  exact Real.log_nonneg_iff hP.det_pos

/-- Target survivor cardinality $N_{\mathrm{target}} = \lfloor (1 - I_k) M \rfloor$ prescribed by
the information-content contraction factor. -/
def espfPCRBTargetSurvivors {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) : ℕ :=
  ⌊(1 - espfInfoContent p q) * (M : ℝ)⌋₊

/-- Definitional unfolding of `espfPCRBTargetSurvivors`. -/
theorem espfPCRBTargetSurvivors_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfPCRBTargetSurvivors p q = ⌊(1 - espfInfoContent p q) * (M : ℝ)⌋₊ := by
  rw [espfPCRBTargetSurvivors]

/-- For a normalized possibility distribution and nonnegative innovations, the target survivor
count never exceeds $M$. -/
theorem espfPCRBTargetSurvivors_le {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    espfPCRBTargetSurvivors p q ≤ M := by
  rw [espfPCRBTargetSurvivors_def]
  have hI : 0 ≤ espfInfoContent p q := espfInfoContent_nonneg p hq
  have hle : (1 - espfInfoContent p q) * (M : ℝ) ≤ (M : ℝ) := by
    have h1 : 1 - espfInfoContent p q ≤ 1 := by linarith
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  exact Nat.floor_le_of_le hle

/-- Under zero innovation ($q^{(i)} = 0$ for all $i$), the target survivor count retains all
$M$ support points. -/
theorem espfPCRBTargetSurvivors_eq_self_of_zero {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, q i = 0) :
    espfPCRBTargetSurvivors p q = M := by
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (hq i).symm.le
  have hI0 : espfInfoContent p q = 0 := (espfInfoContent_eq_zero_iff p hq0).mpr hq
  rw [espfPCRBTargetSurvivors_def, hI0, sub_zero, one_mul, Nat.floor_natCast]

end RegimesAndTargetCardinality

/-! ### 2. Smolyak support design and gradient-forfeiture entropy increase -/

section SmolyakDesignAndGradientLoss

/-- When the support cardinality equals the non-degeneracy floor $M = 2n + 1$, every
non-degenerate survivor subset $J$ with $|J| \ge 2n + 1$ must retain the entire support
($J = \mathrm{univ}$). -/
theorem eq_univ_of_minSurvivors_le_of_eq_minSurvivors {n M : ℕ}
    (hM : M = espfMinSurvivors n) {J : Finset (Fin M)}
    (hJ : espfMinSurvivors n ≤ J.card) :
    J = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  exact le_antisymm (by simpa [Fintype.card_fin] using Finset.card_le_univ J) (hM ▸ hJ)

/-- Whenever $2n + 1 \le N_{\mathrm{target}} < M$, there exists a proper non-degenerate survivor
subset $J \subsetneq \mathrm{univ}$ of exact cardinality $N_{\mathrm{target}}$. -/
theorem exists_proper_survivor_subset_of_minSurvivors_le_lt {n M N : ℕ}
    (hmin : espfMinSurvivors n ≤ N) (hNM : N < M) :
    ∃ J : Finset (Fin M), J ⊂ Finset.univ ∧ J.card = N ∧ espfMinSurvivors n ≤ J.card := by
  obtain ⟨J, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
    (by simpa [Fintype.card_fin] using hNM.le)
  refine ⟨J, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J, fun hEq ↦ ?_⟩, hcard,
    hcard ▸ hmin⟩
  have hNM_eq : N = M := by
    have := congrArg Finset.card hEq
    simpa [hcard, Fintype.card_fin] using this
  omega

/-- Concrete Smolyak Level-3 pruning headroom in dimension $n = 7$ with $M = 106$ support points
and target cardinality $N_{\mathrm{target}} = 82 \ge 15 = 2 \cdot 7 + 1$. -/
theorem smolyak_level3_sevenDim_pruning :
    ∃ J : Finset (Fin 106), J ⊂ Finset.univ ∧ J.card = 82 ∧ espfMinSurvivors 7 ≤ J.card :=
  exists_proper_survivor_subset_of_minSurvivors_le_lt
    (by rw [espfMinSurvivors_def]; norm_num) (by norm_num)

/-- Replacing a non-degenerate possibility distribution having strictly negative gradient entropy
by the uniform distribution on the same support strictly increases possibilistic entropy. -/
theorem forfeiting_gradient_increases_entropy {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p 1))
    (hgrad : espfGradientEntropy χ p < 0) :
    possibilisticEntropy χ p < possibilisticEntropy χ (uniformFinitePossibilityDist M) :=
  possibilisticEntropy_lt_uniform_of_gradient_neg χ p hcard hdet hgrad

end SmolyakDesignAndGradientLoss

/-! ### 3. Epistemic Width Monitor (EWM) diagnostics -/

section EWMDiagnostics

/-- Dubois–Prade singleton necessity $N(\{i\}) = 1 - \max_{j \ne i} \pi^{(j)}$ (with the empty
complement max convention $0$ when $M = 1$). -/
def espfNecessity {M : ℕ} [NeZero M] (p : Fin M → ℝ) (i : Fin M) : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty fun j ↦ if j = i then 0 else p j

/-- Definitional unfolding of `espfNecessity`. -/
theorem espfNecessity_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (i : Fin M) :
    espfNecessity p i =
      1 - Finset.univ.sup' Finset.univ_nonempty fun j ↦ if j = i then 0 else p j := by
  rw [espfNecessity]

/-- For any nonnegative profile $\pi : \mathrm{Fin}\ M \to \mathbb{R}_{\ge 0}$, `espfNecessity`
equals $1 - \sup_{j \ne i} \pi^{(j)}$ expressed via `sSup`. -/
theorem espfNecessity_eq_one_sub_sSup {M : ℕ} [NeZero M] {p : Fin M → ℝ}
    (hp : ∀ j, 0 ≤ p j) (i : Fin M) :
    espfNecessity p i = 1 - sSup (p '' ({i} : Set (Fin M))ᶜ) := by
  rw [espfNecessity_def]
  congr 1
  by_cases hne : (({i} : Set (Fin M))ᶜ).Nonempty
  · rcases hne with ⟨j₀, hj₀⟩
    have hbdd : BddAbove (p '' ({i} : Set (Fin M))ᶜ) := (Set.toFinite _).bddAbove
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      split_ifs with hj
      · exact (hp j₀).trans (le_csSup hbdd ⟨j₀, hj₀, rfl⟩)
      · exact le_csSup hbdd ⟨j, hj, rfl⟩
    · refine csSup_le ⟨p j₀, j₀, hj₀, rfl⟩ ?_
      rintro _ ⟨j, hj, rfl⟩
      have hne_i : j ≠ i := hj
      have hle := Finset.le_sup' (f := fun k : Fin M ↦ if k = i then (0 : ℝ) else p k)
        (Finset.mem_univ j)
      simp only [hne_i, ↓reduceIte] at hle
      exact hle
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, Real.sSup_empty]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj : j = i := by
        by_contra hji
        have : j ∈ ({i} : Set (Fin M))ᶜ := hji
        rw [hne] at this
        exact this
      simp [hj]
    · have hi := Finset.le_sup' (f := fun k : Fin M ↦ if k = i then (0 : ℝ) else p k)
        (Finset.mem_univ i)
      simp only [↓reduceIte] at hi
      exact hi

/-- For any `FinitePossibilityDist M`, `espfNecessity` equals the canonical singleton necessity
`ProbabilityTheory.necessity p.toPossibilityMeasure {i}`. -/
theorem espfNecessity_eq_necessity {M : ℕ} [NeZero M]
    (p : FinitePossibilityDist M) (i : Fin M) :
    espfNecessity p i =
      ProbabilityTheory.necessity p.toPossibilityMeasure ({i} : Set (Fin M)) := by
  rw [espfNecessity_eq_one_sub_sSup p.nonneg i, ProbabilityTheory.necessity_apply,
    p.toPossibilityMeasure_apply]

/-- For a normalized finite possibility distribution, singleton necessity lies in $[0, 1]$. -/
theorem espfNecessity_mem_Icc {M : ℕ} [NeZero M] (p : FinitePossibilityDist M) (i : Fin M) :
    espfNecessity p i ∈ Icc (0 : ℝ) 1 := by
  rw [espfNecessity_def, mem_Icc]
  have hsup_nonneg :
      (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ if j = i then 0 else p j := by
    have hi := Finset.le_sup' (f := fun j : Fin M ↦ if j = i then (0 : ℝ) else p j)
      (Finset.mem_univ i)
    simp only [↓reduceIte] at hi
    exact hi
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ if j = i then 0 else p j) ≤ 1 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    split_ifs
    · exact zero_le_one
    · exact p.val_le_one j
  exact ⟨by linarith, by linarith⟩

/-- For the uniform distribution on $M \ge 2$ support points, every singleton necessity vanishes.
-/
theorem espfNecessity_uniform_eq_zero {M : ℕ} [NeZero M] (hM : 2 ≤ M) (i : Fin M) :
    espfNecessity (uniformFinitePossibilityDist M) i = 0 := by
  rw [espfNecessity_def]
  have hex : ∃ j : Fin M, j ≠ i := by
    by_cases h0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have : (1 : ℕ) = i.val := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
      have : (0 : ℕ) = i.val := congrArg Fin.val heq
      omega
  rcases hex with ⟨j, hj⟩
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        if k = i then (0 : ℝ) else uniformFinitePossibilityDist M k) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      split_ifs
      · exact zero_le_one
      · rw [uniformFinitePossibilityDist_apply]
    · have hle := Finset.le_sup'
        (f := fun k : Fin M ↦ if k = i then (0 : ℝ) else uniformFinitePossibilityDist M k)
        (Finset.mem_univ j)
      simp only [hj, ↓reduceIte] at hle
      rw [uniformFinitePossibilityDist_apply] at hle
      exact hle
  rw [hsup_eq, sub_self]

/-- Number of pruned support points $M - |J|$ for a survivor subset $J \subseteq \mathrm{Fin}\ M$.
-/
def espfPruneCount {M : ℕ} (J : Finset (Fin M)) : ℕ :=
  M - J.card

/-- Definitional unfolding of `espfPruneCount`. -/
theorem espfPruneCount_def {M : ℕ} (J : Finset (Fin M)) :
    espfPruneCount J = M - J.card := by
  rw [espfPruneCount]

/-- Partition identity: pruned count plus surviving count equals total support size $M$. -/
theorem espfPruneCount_add_card {M : ℕ} (J : Finset (Fin M)) :
    espfPruneCount J + J.card = M := by
  rw [espfPruneCount_def]
  have hle : J.card ≤ M := by
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  exact Nat.sub_add_cancel hle

/-- Raw (unclipped) maximum half-innovation surprisal $\max_i \frac{1}{2} q^{(i)}$. -/
def espfRawMaxSurprisal {M : ℕ} [NeZero M] (q : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (1 / 2 : ℝ) * q i

/-- Definitional unfolding of `espfRawMaxSurprisal`. -/
theorem espfRawMaxSurprisal_def {M : ℕ} [NeZero M] (q : Fin M → ℝ) :
    espfRawMaxSurprisal q = Finset.univ.sup' Finset.univ_nonempty fun i ↦ (1 / 2 : ℝ) * q i := by
  rw [espfRawMaxSurprisal]

/-- The possibilistic aggregate surprisal never exceeds the raw maximum half-innovation
surprisal: $\bar{S}_k \le \max_i \frac{1}{2} q^{(i)}_k$. -/
theorem espfAggregateSurprisal_le_rawMaxSurprisal {M : ℕ} [NeZero M]
    (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfAggregateSurprisal p q ≤ espfRawMaxSurprisal q := by
  rw [espfAggregateSurprisal_def, espfRawMaxSurprisal_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  exact (min_le_left _ _).trans
    (Finset.le_sup' (f := fun j : Fin M ↦ (1 / 2 : ℝ) * q j) (Finset.mem_univ i))

/-- Normalized Shannon-entropy surrogate
$-\sum_i \frac{\pi^{(i)}}{\sum_j \pi^{(j)}} \log \frac{\pi^{(i)}}{\sum_j \pi^{(j)}}$. -/
def espfShannonSurrogate {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  -∑ i : Fin M, (p i / ∑ j : Fin M, p j) * Real.log (p i / ∑ j : Fin M, p j)

/-- Definitional unfolding of `espfShannonSurrogate`. -/
theorem espfShannonSurrogate_def {M : ℕ} (p : Fin M → ℝ) :
    espfShannonSurrogate p =
      -∑ i : Fin M, (p i / ∑ j : Fin M, p j) * Real.log (p i / ∑ j : Fin M, p j) := by
  rw [espfShannonSurrogate]

/-- Nonnegativity of the normalized Shannon surrogate for any `FinitePossibilityDist M`. -/
theorem espfShannonSurrogate_nonneg {M : ℕ} (p : FinitePossibilityDist M) :
    0 ≤ espfShannonSurrogate p := by
  rw [espfShannonSurrogate_def, neg_nonneg]
  have hZ_pos : 0 < ∑ j : Fin M, p j := by
    have i₀ : Fin M := ⟨0, p.pos⟩
    exact (p.val_pos i₀).trans_le
      (Finset.single_le_sum (fun j _ ↦ p.nonneg j) (Finset.mem_univ i₀))
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hle_Z : p i ≤ ∑ j : Fin M, p j :=
    Finset.single_le_sum (fun j _ ↦ p.nonneg j) (Finset.mem_univ i)
  have hq_pos : 0 < p i / ∑ j : Fin M, p j := div_pos (p.val_pos i) hZ_pos
  have hq_le : p i / ∑ j : Fin M, p j ≤ 1 := (div_le_one hZ_pos).mpr hle_Z
  exact mul_nonpos_of_nonneg_of_nonpos hq_pos.le (Real.log_nonpos hq_pos.le hq_le)

/-- For the uniform possibility distribution on $M > 0$ support points, the normalized Shannon
surrogate equals $\log M$. -/
theorem espfShannonSurrogate_uniform (M : ℕ) [NeZero M] :
    espfShannonSurrogate (uniformFinitePossibilityDist M) = Real.log M := by
  rw [espfShannonSurrogate_def]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp only [uniformFinitePossibilityDist_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_div, Real.log_inv]
  rw [mul_neg, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]

end EWMDiagnostics

/-! ### 4. Genuine 7D 106-point EWM stress behavior without regime flip -/

section SevenDimEWMStress

private lemma pi_single_eq_pi_single_iff {n : ℕ} {k₁ k₂ : Fin n} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    (Pi.single k₁ c₁ : Fin n → ℝ) = Pi.single k₂ c₂ ↔ k₁ = k₂ ∧ c₁ = c₂ := by
  constructor
  · intro heq
    have hk : k₁ = k₂ := by
      by_contra hne
      have h1 := congrFun heq k₁
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
      exact hc₁ h1
    subst hk
    have hc := congrFun heq k₁
    simp only [Pi.single_eq_same] at hc
    exact ⟨rfl, hc⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma pi_single_dotProduct_self {n : ℕ} (k : Fin n) (c : ℝ) :
    (Pi.single k c : Fin n → ℝ) ⬝ᵥ Pi.single k c = c ^ 2 := by
  simp only [dotProduct, Pi.single_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]

private def ewmAxis (i : Fin 106) : Fin 7 :=
  if h1 : i.val < 7 then ⟨i.val, h1⟩
  else if h2 : i.val < 14 then ⟨i.val - 7, by omega⟩
  else if h3 : i.val < 21 then ⟨i.val - 14, by omega⟩
  else if h4 : i.val < 28 then ⟨i.val - 21, by omega⟩
  else 0

private def ewmCoord (i : Fin 106) : ℝ :=
  if i.val < 7 then 10
  else if i.val < 14 then -10
  else if i.val < 21 then 1 / 2
  else if i.val < 28 then -1 / 2
  else ((i.val - 27 : ℕ) : ℝ) / 400

private def ewmSevenDimCloud (i : Fin 106) : Fin 7 → ℝ :=
  Pi.single (ewmAxis i) (ewmCoord i)

private lemma ewmCoord_interior_bounds {i : Fin 106} (hi : 28 ≤ i.val) :
    (1 / 400 : ℝ) ≤ ewmCoord i ∧ ewmCoord i ≤ 78 / 400 := by
  have h1 : ¬ (i.val < 7) := by omega
  have h2 : ¬ (i.val < 14) := by omega
  have h3 : ¬ (i.val < 21) := by omega
  have h4 : ¬ (i.val < 28) := by omega
  have heq : ewmCoord i = ((i.val - 27 : ℕ) : ℝ) / 400 := by
    simp [ewmCoord, h1, h2, h3, h4]
  rw [heq]
  have hlo : (1 : ℝ) ≤ ((i.val - 27 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val - 27 by omega)
  have hhi : ((i.val - 27 : ℕ) : ℝ) ≤ 78 := by exact_mod_cast (show i.val - 27 ≤ 78 by omega)
  constructor <;> linarith

private lemma ewmCoord_ne_zero (i : Fin 106) : ewmCoord i ≠ 0 := by
  by_cases h1 : i.val < 7
  · simp [ewmCoord, h1]
  · by_cases h2 : i.val < 14
    · simp [ewmCoord, h1, h2]
    · by_cases h3 : i.val < 21
      · simp [ewmCoord, h1, h2, h3]
      · by_cases h4 : i.val < 28
        · simp [ewmCoord, h1, h2, h3, h4]
        · linarith [(ewmCoord_interior_bounds (i := i) (by omega)).1]

private lemma ewmCoord_band_lt7 {i : Fin 106} : ewmCoord i = 10 ↔ i.val < 7 := by
  constructor
  · intro h
    by_contra h1
    by_cases h2 : i.val < 14
    · simp [ewmCoord, h1, h2] at h; norm_num at h
    · by_cases h3 : i.val < 21
      · simp [ewmCoord, h1, h2, h3] at h; norm_num at h
      · by_cases h4 : i.val < 28
        · simp [ewmCoord, h1, h2, h3, h4] at h; norm_num at h
        · linarith [(ewmCoord_interior_bounds (i := i) (by omega)).2]
  · intro h; simp [ewmCoord, h]

private lemma ewmCoord_band_lt14 {i : Fin 106} :
    ewmCoord i = -10 ↔ 7 ≤ i.val ∧ i.val < 14 := by
  constructor
  · intro h
    by_cases h1 : i.val < 7
    · simp [ewmCoord, h1] at h; norm_num at h
    · by_cases h2 : i.val < 14
      · omega
      · by_cases h3 : i.val < 21
        · simp [ewmCoord, h1, h2, h3] at h; norm_num at h
        · by_cases h4 : i.val < 28
          · simp [ewmCoord, h1, h2, h3, h4] at h; norm_num at h
          · linarith [(ewmCoord_interior_bounds (i := i) (by omega)).1]
  · rintro ⟨h1, h2⟩; simp [ewmCoord, show ¬ i.val < 7 by omega, h2]

private lemma ewmCoord_band_lt21 {i : Fin 106} :
    ewmCoord i = 1 / 2 ↔ 14 ≤ i.val ∧ i.val < 21 := by
  constructor
  · intro h
    by_cases h1 : i.val < 7
    · simp [ewmCoord, h1] at h; norm_num at h
    · by_cases h2 : i.val < 14
      · simp [ewmCoord, h1, h2] at h; norm_num at h
      · by_cases h3 : i.val < 21
        · omega
        · by_cases h4 : i.val < 28
          · simp [ewmCoord, h1, h2, h3, h4] at h; norm_num at h
          · linarith [(ewmCoord_interior_bounds (i := i) (by omega)).2]
  · rintro ⟨h1, h2⟩
    simp [ewmCoord, show ¬ i.val < 7 by omega, show ¬ i.val < 14 by omega, h2]

private lemma ewmCoord_band_lt28 {i : Fin 106} :
    ewmCoord i = -1 / 2 ↔ 21 ≤ i.val ∧ i.val < 28 := by
  constructor
  · intro h
    by_cases h1 : i.val < 7
    · simp [ewmCoord, h1] at h; norm_num at h
    · by_cases h2 : i.val < 14
      · simp [ewmCoord, h1, h2] at h; norm_num at h
      · by_cases h3 : i.val < 21
        · simp [ewmCoord, h1, h2, h3] at h; norm_num at h
        · by_cases h4 : i.val < 28
          · omega
          · linarith [(ewmCoord_interior_bounds (i := i) (by omega)).1]
  · rintro ⟨h1, h2⟩
    simp [ewmCoord, show ¬ i.val < 7 by omega, show ¬ i.val < 14 by omega,
      show ¬ i.val < 21 by omega, h2]

private lemma ewmSevenDimCloud_injective : Function.Injective ewmSevenDimCloud := by
  intro i j hij
  have ⟨hax, hco⟩ := (pi_single_eq_pi_single_iff (ewmCoord_ne_zero i)).mp hij
  by_cases h1 : i.val < 7
  · have hj1 : j.val < 7 := ewmCoord_band_lt7.mp (hco.symm.trans (ewmCoord_band_lt7.mpr h1))
    simp only [ewmAxis, h1, hj1, ↓reduceDIte, Fin.mk.injEq] at hax
    exact Fin.ext hax
  · by_cases h2 : i.val < 14
    · have hj2 := ewmCoord_band_lt14.mp (hco.symm.trans (ewmCoord_band_lt14.mpr ⟨by omega, h2⟩))
      simp [ewmAxis, h1, h2, show ¬ j.val < 7 by omega, hj2.2] at hax
      exact Fin.ext (by omega)
    · by_cases h3 : i.val < 21
      · have hj3 := ewmCoord_band_lt21.mp (hco.symm.trans (ewmCoord_band_lt21.mpr ⟨by omega, h3⟩))
        simp [ewmAxis, h1, h2, h3, show ¬ j.val < 7 by omega,
          show ¬ j.val < 14 by omega, hj3.2] at hax
        exact Fin.ext (by omega)
      · by_cases h4 : i.val < 28
        · have hj4 := ewmCoord_band_lt28.mp
            (hco.symm.trans (ewmCoord_band_lt28.mpr ⟨by omega, h4⟩))
          simp [ewmAxis, h1, h2, h3, h4, show ¬ j.val < 7 by omega,
            show ¬ j.val < 14 by omega, show ¬ j.val < 21 by omega, hj4.2] at hax
          exact Fin.ext (by omega)
        · have hj28 : 28 ≤ j.val := by
            by_contra hlt
            push Not at hlt
            have hbi := ewmCoord_interior_bounds (i := i) (by omega)
            by_cases hj1 : j.val < 7
            · linarith [ewmCoord_band_lt7.mpr hj1]
            · by_cases hj2 : j.val < 14
              · linarith [ewmCoord_band_lt14.mpr ⟨by omega, hj2⟩]
              · by_cases hj3 : j.val < 21
                · linarith [ewmCoord_band_lt21.mpr ⟨by omega, hj3⟩]
                · linarith [ewmCoord_band_lt28.mpr ⟨by omega, hlt⟩]
          have hci : ewmCoord i = ((i.val - 27 : ℕ) : ℝ) / 400 := by
            simp [ewmCoord, h1, h2, h3, h4]
          have hcj : ewmCoord j = ((j.val - 27 : ℕ) : ℝ) / 400 := by
            simp [ewmCoord, show ¬ j.val < 7 by omega, show ¬ j.val < 14 by omega,
              show ¬ j.val < 21 by omega, show ¬ j.val < 28 by omega]
          have hnat : ((i.val - 27 : ℕ) : ℝ) = ((j.val - 27 : ℕ) : ℝ) := by linarith
          have heq : i.val - 27 = j.val - 27 := Nat.cast_injective hnat
          exact Fin.ext (by omega)

private lemma ewmSevenDimCloud_inner_norm_sq (i : Fin 106) (hi : 14 ≤ i.val) :
    ewmSevenDimCloud i ⬝ᵥ ewmSevenDimCloud i ≤ (1 / 2 : ℝ) ^ 2 := by
  rw [ewmSevenDimCloud, pi_single_dotProduct_self]
  by_cases h3 : i.val < 21
  · rw [ewmCoord_band_lt21.mpr ⟨hi, h3⟩]
  · by_cases h4 : i.val < 28
    · rw [ewmCoord_band_lt28.mpr ⟨by omega, h4⟩]; norm_num
    · have hb := ewmCoord_interior_bounds (i := i) (by omega)
      nlinarith

private lemma ewmSevenDimCloud_isMVEE_univ :
    IsMVEE ewmSevenDimCloud Finset.univ 0 ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) := by
  have h100 : ((10 : ℝ) ^ 2) • (1 : Matrix (Fin 7) (Fin 7) ℝ) =
      (100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by norm_num
  rw [← h100]
  refine isMVEE_crossPolytope (by norm_num) (fun i _ ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hi : 14 ≤ i.val
    · exact (ewmSevenDimCloud_inner_norm_sq i hi).trans (by norm_num)
    · rw [ewmSevenDimCloud, pi_single_dotProduct_self]
      by_cases h1 : i.val < 7
      · rw [ewmCoord_band_lt7.mpr h1]
      · rw [ewmCoord_band_lt14.mpr ⟨by omega, by omega⟩]; norm_num
  · refine ⟨⟨k.val, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [ewmSevenDimCloud, ewmAxis, ewmCoord, k.isLt]
  · refine ⟨⟨k.val + 7, by omega⟩, Finset.mem_univ _, ?_⟩
    have hnot : ¬ (k.val + 7 < 7) := by omega
    have hlt : k.val + 7 < 14 := by omega
    simp [ewmSevenDimCloud, ewmAxis, ewmCoord, hnot, hlt]

private lemma ewmSevenDimCloud_diffusion :
    IsDiffusionRegime ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) := by
  rw [isDiffusionRegime_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  exact Real.log_nonneg (by norm_num)

/-- Genuine 7D 106-point EWM stress behavior without regime flip: on an injective 106-point 7D
support cloud whose full-support MVEE stays in the diffusion regime ($\Pi_{\mathrm{univ}} =
100 I_7$, $\log \det = 7 \log 100 > 0$), a stress innovation vector on the 14 outer support points
saturates aggregate surprisal ($\bar{S} = 1$, $I = 1 - e^{-1}$), retains $92 \ge 15$ inner
survivors with inner MVEE $\frac{1}{4} I_7$, and triggers strict contraction of possibilistic
entropy ($H_{\tilde{\pi}} < H_{\mathrm{supp}}$ and $H_{\mathrm{grad}}(\tilde{\pi}) < 0$) without
flipping the full-support regime flag. -/
theorem exists_ewm_sevenDim_106_stress_without_regime_flip :
    ∃ (χ : Fin 106 → (Fin 7 → ℝ)) (q : Fin 106 → ℝ),
      Function.Injective χ ∧
      (∀ i, 0 ≤ q i) ∧
      IsMVEE χ Finset.univ 0 ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) ∧
      IsDiffusionRegime ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) ∧
      espfAggregateSurprisal (uniformFinitePossibilityDist 106) q = 1 ∧
      espfInfoContent (uniformFinitePossibilityDist 106) q = 1 - Real.exp (-1) ∧
      let pPost := espfNormalizedDist (uniformFinitePossibilityDist 106) q
      (espfAlphaCut pPost 1).card = 92 ∧
      espfMinSurvivors 7 ≤ (espfAlphaCut pPost 1).card ∧
      IsMVEE χ (espfAlphaCut pPost 1) 0 ((1 / 4 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) ∧
      possibilisticEntropy χ pPost < Real.log (mveeVolume χ Finset.univ) ∧
      espfGradientEntropy χ pPost < 0 := by
  let p₀ := uniformFinitePossibilityDist 106
  let q : Fin 106 → ℝ := fun i ↦ if i.val < 14 then 2 else 0
  have hq : ∀ i : Fin 106, 0 ≤ q i := fun i ↦ by dsimp [q]; split_ifs <;> norm_num
  let pPost := espfNormalizedDist p₀ q
  have hconj : ∀ i : Fin 106,
      espfConjunctiveUpdate p₀ q i = if i.val < 14 then Real.exp (-1) else 1 := by
    intro i
    rw [espfConjunctiveUpdate_def, uniformFinitePossibilityDist_apply, espfCompatibility_def]
    dsimp [q]
    split_ifs
    · have harg : -(1 / 2 : ℝ) * 2 = -1 := by norm_num
      rw [harg, min_eq_right (Real.exp_le_one_iff.mpr (by norm_num))]
    · simp
  have hmax : espfMaxConjunctive p₀ q = 1 := by
    rw [espfMaxConjunctive_def]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [hconj i]
      split_ifs
      · exact Real.exp_le_one_iff.mpr (by norm_num)
      · exact le_rfl
    · have h14 := Finset.le_sup' (espfConjunctiveUpdate p₀ q) (Finset.mem_univ (⟨14, by omega⟩ :
        Fin 106))
      rw [hconj ⟨14, by omega⟩] at h14
      simp only [show ¬ ((⟨14, by omega⟩ : Fin 106).val < 14) by simp, ↓reduceIte] at h14
      exact h14
  have hpPost_eq : ∀ i : Fin 106, pPost i = if i.val < 14 then Real.exp (-1) else 1 := by
    intro i
    change espfNormalizedDist p₀ q i = _
    rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, hconj i, hmax, div_one]
  have hcut1_mem : ∀ i : Fin 106, i ∈ espfAlphaCut pPost 1 ↔ 14 ≤ i.val := by
    intro i
    rw [mem_espfAlphaCut_iff, hpPost_eq i]
    split_ifs with hlt
    · have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact ⟨fun h ↦ absurd (h.trans_lt hexp_lt) (lt_irrefl 1), fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ le_rfl⟩
  have hcut1_card : (espfAlphaCut pPost 1).card = 92 := by
    have hcompl : (espfAlphaCut pPost 1)ᶜ =
        Finset.univ.image (Fin.castLE (by omega) : Fin 14 → Fin 106) := by
      ext i
      simp only [Finset.mem_compl, hcut1_mem, not_le, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    have hcard_compl : (espfAlphaCut pPost 1)ᶜ.card = 14 := by
      rw [hcompl, Finset.card_image_of_injective _ (Fin.castLE_injective (by omega)),
        Finset.card_univ, Fintype.card_fin]
    have hsum := Finset.card_add_card_compl (espfAlphaCut pPost 1)
    rw [Fintype.card_fin, hcard_compl] at hsum
    omega
  have hcut1_min : espfMinSurvivors 7 ≤ (espfAlphaCut pPost 1).card := by
    rw [hcut1_card, espfMinSurvivors_def]
    norm_num
  have hmvee_inner :
      IsMVEE ewmSevenDimCloud (espfAlphaCut pPost 1) 0
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) := by
    have h14 : ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 7) (Fin 7) ℝ) =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by norm_num
    rw [← h14]
    refine isMVEE_crossPolytope (by norm_num) (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · exact ewmSevenDimCloud_inner_norm_sq i ((hcut1_mem i).mp hi)
    · refine ⟨⟨k.val + 14, by omega⟩, (hcut1_mem _).mpr (by simp), ?_⟩
      have h1 : ¬ (k.val + 14 < 7) := by omega
      have h2 : ¬ (k.val + 14 < 14) := by omega
      have h3 : k.val + 14 < 21 := by omega
      simp [ewmSevenDimCloud, ewmAxis, ewmCoord, h1, h2, h3]
    · refine ⟨⟨k.val + 21, by omega⟩, (hcut1_mem _).mpr (by simp), ?_⟩
      have h1 : ¬ (k.val + 21 < 7) := by omega
      have h2 : ¬ (k.val + 21 < 14) := by omega
      have h3 : ¬ (k.val + 21 < 21) := by omega
      have h4 : k.val + 21 < 28 := by omega
      simp [ewmSevenDimCloud, ewmAxis, ewmCoord, h1, h2, h3, h4]
      norm_num
  have hsurp : espfAggregateSurprisal p₀ q = 1 := by
    rw [espfAggregateSurprisal_def]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [uniformFinitePossibilityDist_apply]
      exact min_le_right _ _
    · have h0 := Finset.le_sup' (f := fun i : Fin 106 ↦ min ((1 / 2 : ℝ) * q i) (p₀ i))
        (Finset.mem_univ (0 : Fin 106))
      have hq0 : q 0 = 2 := by simp [q]
      rw [hq0, uniformFinitePossibilityDist_apply] at h0
      have hmin : min ((1 / 2 : ℝ) * 2) 1 = 1 := by norm_num
      rw [hmin] at h0
      exact h0
  have hinfo : espfInfoContent p₀ q = 1 - Real.exp (-1) := by
    rw [espfInfoContent_def, hsurp]
  have hdet_lt :
      mveeDet ewmSevenDimCloud (espfAlphaCut pPost 1) <
        mveeDet ewmSevenDimCloud Finset.univ := by
    rw [hmvee_inner.mveeDet_eq, ewmSevenDimCloud_isMVEE_univ.mveeDet_eq,
      Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hgrad_neg : espfGradientEntropy ewmSevenDimCloud pPost < 0 := by
    rw [espfGradientEntropy_neg_iff ewmSevenDimCloud pPost hcut1_min hmvee_inner.mveeDet_pos
      pPost.val_le_one]
    exact ⟨1, ⟨zero_lt_one, le_rfl⟩, hdet_lt⟩
  have hent_lt :
      possibilisticEntropy ewmSevenDimCloud pPost <
        Real.log (mveeVolume ewmSevenDimCloud Finset.univ) := by
    have hlt := forfeiting_gradient_increases_entropy ewmSevenDimCloud pPost hcut1_min
      hmvee_inner.mveeDet_pos hgrad_neg
    have hM : espfMinSurvivors 7 ≤ 106 := by rw [espfMinSurvivors_def]; norm_num
    rwa [possibilisticEntropy_uniformFinitePossibilityDist ewmSevenDimCloud hM] at hlt
  exact ⟨ewmSevenDimCloud, q, ewmSevenDimCloud_injective, hq, ewmSevenDimCloud_isMVEE_univ,
    ewmSevenDimCloud_diffusion, hsurp, hinfo, hcut1_card, hcut1_min, hmvee_inner, hent_lt,
    hgrad_neg⟩

/-- Necessity saturation in the diffusion regime on the 7D 106-point cloud: an anchor-peaked
stress distribution ($\pi = 1$ at one point and $1/20$ elsewhere) attains singleton necessity
$N(\{i_0\}) = 19/20 > 9/10$ while the full support remains in the diffusion regime. -/
theorem exists_ewm_necessity_saturation_sevenDim_106 :
    ∃ (χ : Fin 106 → (Fin 7 → ℝ)) (pStress : FinitePossibilityDist 106),
      Function.Injective χ ∧
      IsMVEE χ Finset.univ 0 ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) ∧
      IsDiffusionRegime ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) ∧
      (9 / 10 : ℝ) < espfNecessity pStress ⟨28, by omega⟩ := by
  let anchor : Fin 106 := ⟨28, by omega⟩
  let pStress : FinitePossibilityDist 106 :=
    { val := fun i ↦ if i = anchor then (1 : ℝ) else 1 / 20
      val_pos := fun i ↦ by split_ifs <;> norm_num
      val_le_one := fun i ↦ by split_ifs <;> norm_num
      exists_val_eq_one := ⟨anchor, by simp⟩ }
  have hnec : espfNecessity pStress anchor = 19 / 20 := by
    rw [espfNecessity_def]
    have hsup :
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          if j = anchor then (0 : ℝ) else pStress j) = 1 / 20 := by
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
        by_cases hj : j = anchor
        · simp [hj]
        · have hval : pStress j = 1 / 20 := by
            change (if j = anchor then (1 : ℝ) else 1 / 20) = 1 / 20
            simp [hj]
          simp [hj, hval]
      · have h0 := Finset.le_sup'
          (f := fun j : Fin 106 ↦ if j = anchor then (0 : ℝ) else pStress j)
          (Finset.mem_univ (0 : Fin 106))
        have hne : (0 : Fin 106) ≠ anchor := by decide
        have hval : pStress 0 = 1 / 20 := by
          change (if (0 : Fin 106) = anchor then (1 : ℝ) else 1 / 20) = 1 / 20
          simp [hne]
        simp only [hne, ↓reduceIte, hval] at h0
        exact h0
    rw [hsup]
    norm_num
  exact ⟨ewmSevenDimCloud, pStress, ewmSevenDimCloud_injective, ewmSevenDimCloud_isMVEE_univ,
    ewmSevenDimCloud_diffusion, by rw [hnec]; norm_num⟩

end SevenDimEWMStress

end Papers.arxiv_2603_10065
