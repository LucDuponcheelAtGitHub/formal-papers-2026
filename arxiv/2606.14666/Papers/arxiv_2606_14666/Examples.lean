module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   "An Exposition of Five Candidates Suffice for a Majority",
   arXiv:2606.14666 (v2), https://arxiv.org/abs/2606.14666.
   Original paper copyright (c) 2026 Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_14666.Election

/-!
# Worked Election Examples and Figures 1–2 (`arXiv:2606.14666`)

Formalization of the concrete election examples and diagrammatic profiles (Figure 1 and Figure 2)
from Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang, *An Exposition of Five Candidates
Suffice for a Majority* (`arXiv:2606.14666v2`, `main.tex` and
`diagram-together.tex`).

## Main declarations

- **3-voter Condorcet cycle on 3 candidates**:
  - `Papers.arxiv_2606_14666.condorcetCyclePref`,
    `Papers.arxiv_2606_14666.condorcetCyclePref_singleton_not_isCondorcetWinningSet`,
    `Papers.arxiv_2606_14666.condorcetCyclePref_pair_isCondorcetWinningSet`.
- **Figure 1 rank example**:
  - `Papers.arxiv_2606_14666.fig1Dist`, `Papers.arxiv_2606_14666.fig1Pref`,
    `Papers.arxiv_2606_14666.fig1_candidateRank_zero`,
    `Papers.arxiv_2606_14666.fig1_candidateRank_one`,
    `Papers.arxiv_2606_14666.fig1_candidateRank_two`,
    `Papers.arxiv_2606_14666.fig1_candidateRank_three`.
- **Figure 2 9-voter election**:
  - `Papers.arxiv_2606_14666.fig2Pref`,
    `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_a_bc`,
    `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_d_bc`,
    `Papers.arxiv_2606_14666.fig2_isCondorcetWinningSet_bc`,
    `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_c_ab`,
    `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_c_bd`,
    `Papers.arxiv_2606_14666.fig2_isCondorcetWinningSet_ab`,
    `Papers.arxiv_2606_14666.fig2_highRank_a_frac`,
    `Papers.arxiv_2606_14666.fig2_uncovered_bc_frac`,
    `Papers.arxiv_2606_14666.fig2_uncovered_and_high_rank_frac`.

## Source correspondence

- Section 1 (`main.tex`, lines 181–188 — Condorcet cycle illustration):
  `Papers.arxiv_2606_14666.condorcetCyclePref`,
  `Papers.arxiv_2606_14666.condorcetCyclePref_singleton_not_isCondorcetWinningSet`,
  `Papers.arxiv_2606_14666.condorcetCyclePref_pair_isCondorcetWinningSet`.
- Figure 1 (`main.tex`, lines 211–250, `fig:rank-v-a-D`):
  `Papers.arxiv_2606_14666.fig1Dist`, `Papers.arxiv_2606_14666.fig1Pref`,
  `Papers.arxiv_2606_14666.fig1_candidateRank_zero`,
  `Papers.arxiv_2606_14666.fig1_candidateRank_one`,
  `Papers.arxiv_2606_14666.fig1_candidateRank_two`,
  `Papers.arxiv_2606_14666.fig1_candidateRank_three`.
- Figure 2 (`diagram-together.tex`, lines 3–169, `fig:two-squares`):
  `Papers.arxiv_2606_14666.fig2Pref`,
  `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_a_bc`,
  `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_d_bc`,
  `Papers.arxiv_2606_14666.fig2_isCondorcetWinningSet_bc`,
  `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_c_ab`,
  `Papers.arxiv_2606_14666.fig2_committeeBeatFrac_c_bd`,
  `Papers.arxiv_2606_14666.fig2_isCondorcetWinningSet_ab`,
  `Papers.arxiv_2606_14666.fig2_highRank_a_frac`,
  `Papers.arxiv_2606_14666.fig2_uncovered_bc_frac`,
  `Papers.arxiv_2606_14666.fig2_uncovered_and_high_rank_frac`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section Examples

@[instance_reducible]
private def linearOrderOfScore {α : Type*} (score : α → ℕ) (h : Function.Injective score) :
    LinearOrder α :=
  LinearOrder.lift' score h

private lemma committeeBeatFrac_eq_sum_of_lt_iff {V C : Type*} [Fintype V]
    (pref : V → LinearOrder C) (score : V → C → ℕ)
    (h : ∀ v x y, @LT.lt C (pref v).toLT x y ↔ score v x < score v y)
    (a : C) (S : Finset C) :
    committeeBeatFrac pref a S =
      (∑ v : V, if ∀ b ∈ S, score v b < score v a then (1 : ℝ) else 0) /
        (Fintype.card V : ℝ) := by
  classical
  rw [committeeBeatFrac_def]
  congr 1
  have hcard :
      (Finset.univ.filter fun v ↦ prefersCommittee pref v a S).card =
        ∑ v : V, if ∀ b ∈ S, score v b < score v a then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff : prefersCommittee pref v a S ↔ ∀ b ∈ S, score v b < score v a :=
      forall₂_congr fun b _ ↦ h v b a
    by_cases hp : prefersCommittee pref v a S
    · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]
  rw [hcard, Nat.cast_sum]
  simp

private lemma candidateRank_eq_sum_of_lt_iff {C : Type*} [Fintype C]
    (L : LinearOrder C) (score : C → ℕ)
    (h : ∀ x y, @LT.lt C L.toLT x y ↔ score x < score y)
    (a : C) (D : PMF C) :
    candidateRank L a D =
      ∑ b : C, if score b < score a then (D b).toReal else 0 := by
  classical
  rw [candidateRank_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : @LT.lt C L.toLT b a
  · simp [hb, (h b a).mp hb]
  · simp [hb, mt (h b a).mpr hb]

private lemma candidateUpperRank_eq_sum_of_le_iff {C : Type*} [Fintype C]
    (L : LinearOrder C) (score : C → ℕ)
    (h : ∀ x y, @LE.le C L.toLE x y ↔ score x ≤ score y)
    (b : C) (D : PMF C) :
    candidateUpperRank L b D =
      ∑ c : C, if score c ≤ score b then (D c).toReal else 0 := by
  classical
  rw [candidateUpperRank_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : @LE.le C L.toLE c b
  · simp [hc, (h c b).mp hc]
  · simp [hc, mt (h c b).mpr hc]

private def condorcetCycleScore (v x : Fin 3) : ℕ :=
  match v with
  | 0 => x.val
  | 1 => (x.val + 2) % 3
  | 2 => (x.val + 1) % 3

private lemma condorcetCycleScore_injective (v : Fin 3) :
    Function.Injective (condorcetCycleScore v) := by
  fin_cases v <;> decide

/-- The 3-voter Condorcet cycle on 3 candidates `{0, 1, 2}`:
- Voter `0` ranks `0 < 1 < 2`;
- Voter `1` ranks `1 < 2 < 0`;
- Voter `2` ranks `2 < 0 < 1`. -/
@[no_expose, instance_reducible]
def condorcetCyclePref (v : Fin 3) : LinearOrder (Fin 3) :=
  linearOrderOfScore (condorcetCycleScore v) (condorcetCycleScore_injective v)

private lemma condorcetCyclePref_lt_iff (v x y : Fin 3) :
    @LT.lt (Fin 3) (condorcetCyclePref v).toLT x y ↔
      condorcetCycleScore v x < condorcetCycleScore v y :=
  Iff.rfl

/-- In the 3-voter Condorcet cycle on 3 candidates, every singleton committee fails to be a
Condorcet winning set (a $2/3$ majority prefers the cyclically next candidate). -/
theorem condorcetCyclePref_singleton_not_isCondorcetWinningSet (x : Fin 3) :
    ¬ IsCondorcetWinningSet condorcetCyclePref {x} := by
  fin_cases x
  · intro h
    have h1 := h 1
    rw [committeeBeatFrac_eq_sum_of_lt_iff condorcetCyclePref condorcetCycleScore
      condorcetCyclePref_lt_iff, Fin.sum_univ_three] at h1
    simp only [Finset.mem_singleton, forall_eq, condorcetCycleScore] at h1
    norm_num at h1
  · intro h
    have h2 := h 2
    rw [committeeBeatFrac_eq_sum_of_lt_iff condorcetCyclePref condorcetCycleScore
      condorcetCyclePref_lt_iff, Fin.sum_univ_three] at h2
    simp only [Finset.mem_singleton, forall_eq, condorcetCycleScore] at h2
    norm_num at h2
  · intro h
    have h0 := h 0
    rw [committeeBeatFrac_eq_sum_of_lt_iff condorcetCyclePref condorcetCycleScore
      condorcetCyclePref_lt_iff, Fin.sum_univ_three] at h0
    simp only [Finset.mem_singleton, forall_eq, condorcetCycleScore] at h0
    norm_num at h0

/-- In the 3-voter Condorcet cycle on 3 candidates, the 2-candidate committee `{0, 1}` is a
Condorcet winning set. -/
theorem condorcetCyclePref_pair_isCondorcetWinningSet :
    IsCondorcetWinningSet condorcetCyclePref {0, 1} := by
  intro a
  rw [committeeBeatFrac_eq_sum_of_lt_iff condorcetCyclePref condorcetCycleScore
    condorcetCyclePref_lt_iff, Fin.sum_univ_three]
  fin_cases a <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        condorcetCycleScore]
      norm_num

private noncomputable def fig1Mass (x : Fin 4) : ℝ :=
  match x with
  | 0 => 0.2
  | 1 => 0.3
  | 2 => 0.1
  | 3 => 0.4

private lemma fig1Mass_nonneg (x : Fin 4) : 0 ≤ fig1Mass x := by
  fin_cases x <;> norm_num [fig1Mass]

private lemma fig1Mass_sum : ∑ x : Fin 4, ENNReal.ofReal (fig1Mass x) = 1 := by
  simp only [Fin.sum_univ_four]
  rw [← ENNReal.ofReal_add (fig1Mass_nonneg 0) (fig1Mass_nonneg 1),
      ← ENNReal.ofReal_add (add_nonneg (fig1Mass_nonneg 0) (fig1Mass_nonneg 1))
          (fig1Mass_nonneg 2),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (fig1Mass_nonneg 0) (fig1Mass_nonneg 1))
          (fig1Mass_nonneg 2)) (fig1Mass_nonneg 3)]
  norm_num [fig1Mass]

/-- The Figure 1 distribution $D$ over candidates $(a, b, c, d)$ indexed by `Fin 4` (`0 = a`,
`1 = b`, `2 = c`, `3 = d`) with probabilities $(0.2, 0.3, 0.1, 0.4)$. -/
@[no_expose]
noncomputable def fig1Dist : PMF (Fin 4) :=
  ⟨fun x ↦ ENNReal.ofReal (fig1Mass x),
    by simpa [fig1Mass_sum] using hasSum_fintype (fun x ↦ ENNReal.ofReal (fig1Mass x))⟩

private lemma fig1Dist_apply_toReal (x : Fin 4) :
    (fig1Dist x).toReal = fig1Mass x :=
  ENNReal.toReal_ofReal (fig1Mass_nonneg x)

private def fig1Score (x : Fin 4) : ℕ := 3 - x.val

private lemma fig1Score_injective : Function.Injective fig1Score := by
  decide

/-- The Figure 1 voter preference $a \succ b \succ c \succ d$ (`3 < 2 < 1 < 0`) on `Fin 4`. -/
@[no_expose, instance_reducible]
def fig1Pref : LinearOrder (Fin 4) :=
  linearOrderOfScore fig1Score fig1Score_injective

private lemma fig1Pref_lt_iff (x y : Fin 4) :
    @LT.lt (Fin 4) fig1Pref.toLT x y ↔ fig1Score x < fig1Score y :=
  Iff.rfl

/-- In Figure 1, candidate $a$ (`0`) has rank $0.8$. -/
theorem fig1_candidateRank_zero : candidateRank fig1Pref 0 fig1Dist = 0.8 := by
  rw [candidateRank_eq_sum_of_lt_iff fig1Pref fig1Score fig1Pref_lt_iff, Fin.sum_univ_four]
  simp [fig1Score, fig1Dist_apply_toReal, fig1Mass]
  norm_num

/-- In Figure 1, candidate $b$ (`1`) has rank $0.5$. -/
theorem fig1_candidateRank_one : candidateRank fig1Pref 1 fig1Dist = 0.5 := by
  rw [candidateRank_eq_sum_of_lt_iff fig1Pref fig1Score fig1Pref_lt_iff, Fin.sum_univ_four]
  simp [fig1Score, fig1Dist_apply_toReal, fig1Mass]
  norm_num

/-- In Figure 1, candidate $c$ (`2`) has rank $0.4$. -/
theorem fig1_candidateRank_two : candidateRank fig1Pref 2 fig1Dist = 0.4 := by
  rw [candidateRank_eq_sum_of_lt_iff fig1Pref fig1Score fig1Pref_lt_iff, Fin.sum_univ_four]
  simp [fig1Score, fig1Dist_apply_toReal, fig1Mass]

/-- In Figure 1, candidate $d$ (`3`) has rank $0$. -/
theorem fig1_candidateRank_three : candidateRank fig1Pref 3 fig1Dist = 0 := by
  rw [candidateRank_eq_sum_of_lt_iff fig1Pref fig1Score fig1Pref_lt_iff, Fin.sum_univ_four]
  simp [fig1Score]

private def fig2Score (v : Fin 9) (x : Fin 4) : ℕ :=
  match v, x with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 2 => 0 | 1, 0 => 1 | 1, 1 => 2 | 1, 3 => 3
  | 2, 1 => 0 | 2, 2 => 1 | 2, 0 => 2 | 2, 3 => 3
  | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2 | 3, 0 => 3
  | 4, 3 => 0 | 4, 2 => 1 | 4, 1 => 2 | 4, 0 => 3
  | 5, 3 => 0 | 5, 2 => 1 | 5, 1 => 2 | 5, 0 => 3
  | 6, 3 => 0 | 6, 2 => 1 | 6, 0 => 2 | 6, 1 => 3
  | 7, 3 => 0 | 7, 0 => 1 | 7, 1 => 2 | 7, 2 => 3
  | 8, 0 => 0 | 8, 3 => 1 | 8, 2 => 2 | 8, 1 => 3

private lemma fig2Score_injective (v : Fin 9) :
    Function.Injective (fig2Score v) := by
  fin_cases v <;> decide

/-- The 9-voter preference profile on 4 candidates `(a, b, c, d) = (0, 1, 2, 3)` depicted in
Figure 2 (`diagram-together.tex`). -/
@[no_expose, instance_reducible]
def fig2Pref (v : Fin 9) : LinearOrder (Fin 4) :=
  linearOrderOfScore (fig2Score v) (fig2Score_injective v)

private lemma fig2Pref_lt_iff (v : Fin 9) (x y : Fin 4) :
    @LT.lt (Fin 4) (fig2Pref v).toLT x y ↔ fig2Score v x < fig2Score v y :=
  Iff.rfl

private lemma fig2Pref_le_iff (v : Fin 9) (x y : Fin 4) :
    @LE.le (Fin 4) (fig2Pref v).toLE x y ↔ fig2Score v x ≤ fig2Score v y :=
  Iff.rfl

private lemma sum_fin9_eq (f : Fin 9 → ℝ) :
    ∑ v : Fin 9, f v =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- In Figure 2, candidate $a$ (`0`) is preferred over $\{b, c\}$ (`{1, 2}`) by $4/9$ of voters. -/
theorem fig2_committeeBeatFrac_a_bc :
    committeeBeatFrac fig2Pref 0 {1, 2} = 4 / 9 := by
  rw [committeeBeatFrac_eq_sum_of_lt_iff fig2Pref fig2Score fig2Pref_lt_iff, sum_fin9_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, fig2Score]
  norm_num

/-- In Figure 2, candidate $d$ (`3`) is preferred over $\{b, c\}$ (`{1, 2}`) by $4/9$ of voters. -/
theorem fig2_committeeBeatFrac_d_bc :
    committeeBeatFrac fig2Pref 3 {1, 2} = 4 / 9 := by
  rw [committeeBeatFrac_eq_sum_of_lt_iff fig2Pref fig2Score fig2Pref_lt_iff, sum_fin9_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, fig2Score]
  norm_num

/-- In Figure 2, the committee $\{b, c\}$ (`{1, 2}`) is a Condorcet winning set. -/
theorem fig2_isCondorcetWinningSet_bc :
    IsCondorcetWinningSet fig2Pref {1, 2} := by
  intro x
  rw [committeeBeatFrac_eq_sum_of_lt_iff fig2Pref fig2Score fig2Pref_lt_iff, sum_fin9_eq]
  fin_cases x <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, fig2Score]
      norm_num

/-- In Figure 2, candidate $c$ (`2`) is preferred over $\{a, b\}$ (`{0, 1}`) by $2/9 < 1/2$ of
voters. -/
theorem fig2_committeeBeatFrac_c_ab :
    committeeBeatFrac fig2Pref 2 {0, 1} = 2 / 9 ∧
      committeeBeatFrac fig2Pref 2 {0, 1} < 1 / 2 := by
  have h : committeeBeatFrac fig2Pref 2 {0, 1} = 2 / 9 := by
    rw [committeeBeatFrac_eq_sum_of_lt_iff fig2Pref fig2Score fig2Pref_lt_iff, sum_fin9_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, fig2Score]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- In Figure 2, candidate $c$ (`2`) is preferred over $\{b, d\}$ (`{1, 3}`) by $1/9 < 1/2$ of
voters. -/
theorem fig2_committeeBeatFrac_c_bd :
    committeeBeatFrac fig2Pref 2 {1, 3} = 1 / 9 ∧
      committeeBeatFrac fig2Pref 2 {1, 3} < 1 / 2 := by
  have h : committeeBeatFrac fig2Pref 2 {1, 3} = 1 / 9 := by
    rw [committeeBeatFrac_eq_sum_of_lt_iff fig2Pref fig2Score fig2Pref_lt_iff, sum_fin9_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, fig2Score]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- In Figure 2, the committee $\{a, b\}$ (`{0, 1}`) is also a Condorcet winning set. -/
theorem fig2_isCondorcetWinningSet_ab :
    IsCondorcetWinningSet fig2Pref {0, 1} := by
  intro x
  rw [committeeBeatFrac_eq_sum_of_lt_iff fig2Pref fig2Score fig2Pref_lt_iff, sum_fin9_eq]
  fin_cases x <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, fig2Score]
      norm_num

/-- In the left square of Figure 2 at threshold $t = 2/3$, exactly $3/9 = 1 - t$ of voters rank
candidate $a$ (`0`) strictly above $t$ (columns 3, 4, 5). -/
theorem fig2_highRank_a_frac :
    ((Finset.univ.filter fun v : Fin 9 ↦
      (2 / 3 : ℝ) < candidateRank (fig2Pref v) 0 fig1Dist).card : ℝ) / 9 = 1 - 2 / 3 := by
  have hfilter :
      (Finset.univ.filter fun v : Fin 9 ↦
        (2 / 3 : ℝ) < candidateRank (fig2Pref v) 0 fig1Dist) = {3, 4, 5} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [candidateRank_eq_sum_of_lt_iff (fig2Pref v) (fig2Score v) (fig2Pref_lt_iff v)]
    simp only [Fin.sum_univ_four, fig1Dist_apply_toReal, fig1Mass]
    fin_cases v <;>
      · simp only [fig2Score]
        norm_num
  rw [hfilter]
  have hcard : ({3, 4, 5} : Finset (Fin 9)).card = 3 := by decide
  rw [hcard]
  norm_num

/-- In the right square of Figure 2 at threshold $t = 2/3$, exactly $4/9 = t^2$ of voters fail
to be covered by $\{b, c\}$ (`{1, 2}`) (columns 0, 1, 2, 3). -/
theorem fig2_uncovered_bc_frac :
    ((Finset.univ.filter fun v : Fin 9 ↦
      ∀ x ∈ ({1, 2} : Finset (Fin 4)),
        candidateUpperRank (fig2Pref v) x fig1Dist ≤ 2 / 3).card : ℝ) / 9 = (2 / 3) ^ 2 := by
  have hfilter :
      (Finset.univ.filter fun v : Fin 9 ↦
        ∀ x ∈ ({1, 2} : Finset (Fin 4)),
          candidateUpperRank (fig2Pref v) x fig1Dist ≤ 2 / 3) = {0, 1, 2, 3} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [candidateUpperRank_eq_sum_of_le_iff (fig2Pref v) (fig2Score v) (fig2Pref_le_iff v),
        candidateUpperRank_eq_sum_of_le_iff (fig2Pref v) (fig2Score v) (fig2Pref_le_iff v)]
    simp only [Fin.sum_univ_four, fig1Dist_apply_toReal, fig1Mass]
    fin_cases v <;>
      · simp only [fig2Score]
        norm_num
  rw [hfilter]
  have hcard : ({0, 1, 2, 3} : Finset (Fin 9)).card = 4 := by decide
  rw [hcard]
  norm_num

/-- In Figure 2 at threshold $t = 2/3$, exactly $1/9 < 1/2$ of voters both rank $a$ (`0`) above
$2/3$ and fail to be covered by $\{b, c\}$ (`{1, 2}`). -/
theorem fig2_uncovered_and_high_rank_frac :
    ((Finset.univ.filter fun v : Fin 9 ↦
      (2 / 3 : ℝ) < candidateRank (fig2Pref v) 0 fig1Dist ∧
        ∀ x ∈ ({1, 2} : Finset (Fin 4)),
          candidateUpperRank (fig2Pref v) x fig1Dist ≤ 2 / 3).card : ℝ) / 9 = 1 / 9 := by
  have hfilter :
      (Finset.univ.filter fun v : Fin 9 ↦
        (2 / 3 : ℝ) < candidateRank (fig2Pref v) 0 fig1Dist ∧
          ∀ x ∈ ({1, 2} : Finset (Fin 4)),
            candidateUpperRank (fig2Pref v) x fig1Dist ≤ 2 / 3) = {3} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [candidateRank_eq_sum_of_lt_iff (fig2Pref v) (fig2Score v) (fig2Pref_lt_iff v),
        candidateUpperRank_eq_sum_of_le_iff (fig2Pref v) (fig2Score v) (fig2Pref_le_iff v),
        candidateUpperRank_eq_sum_of_le_iff (fig2Pref v) (fig2Score v) (fig2Pref_le_iff v)]
    simp only [Fin.sum_univ_four, fig1Dist_apply_toReal, fig1Mass]
    fin_cases v <;>
      · simp only [fig2Score]
        norm_num
  rw [hfilter, Finset.card_singleton]
  norm_num

end Examples

end Papers.arxiv_2606_14666
