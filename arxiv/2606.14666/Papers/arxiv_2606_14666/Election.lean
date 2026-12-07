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

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Elections, Candidate Ranks, and Condorcet Winning Sets (`arXiv:2606.14666`)

Formalization of Section 1 of Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*An Exposition of Five Candidates Suffice for a Majority* (`arXiv:2606.14666v2`,
`main.tex`).

## Main declarations

- **Committee preference, beat fraction, and Condorcet winning sets**:
  - `Papers.arxiv_2606_14666.prefersCommittee`,
    `Papers.arxiv_2606_14666.prefersCommittee_def`,
    `Papers.arxiv_2606_14666.prefersCommittee_iff`,
    `Papers.arxiv_2606_14666.prefersCommittee_empty`,
    `Papers.arxiv_2606_14666.prefersCommittee_singleton`,
    `Papers.arxiv_2606_14666.prefersCommittee_insert`,
    `Papers.arxiv_2606_14666.prefersCommittee_union`,
    `Papers.arxiv_2606_14666.prefersCommittee_mono`.
  - `Papers.arxiv_2606_14666.committeeBeatFrac`,
    `Papers.arxiv_2606_14666.committeeBeatFrac_def`,
    `Papers.arxiv_2606_14666.committeeBeatFrac_nonneg`,
    `Papers.arxiv_2606_14666.committeeBeatFrac_le_one`,
    `Papers.arxiv_2606_14666.committeeBeatFrac_antitone`.
  - `Papers.arxiv_2606_14666.IsCondorcetWinningSet`,
    `Papers.arxiv_2606_14666.isCondorcetWinningSet_def`,
    `Papers.arxiv_2606_14666.isCondorcetWinningSet_iff`,
    `Papers.arxiv_2606_14666.IsCondorcetWinningSet.mono`.
- **Candidate rank, upper block endpoint, and minimum rank above**:
  - `Papers.arxiv_2606_14666.candidateRank`,
    `Papers.arxiv_2606_14666.candidateRank_def`,
    `Papers.arxiv_2606_14666.candidateRank_nonneg`,
    `Papers.arxiv_2606_14666.candidateRank_le_one`,
    `Papers.arxiv_2606_14666.candidateRank_le_candidateRank_of_le`,
    `Papers.arxiv_2606_14666.candidateRank_le_candidateRank_of_lt`.
  - `Papers.arxiv_2606_14666.candidateUpperRank`,
    `Papers.arxiv_2606_14666.candidateUpperRank_def`,
    `Papers.arxiv_2606_14666.candidateUpperRank_eq_candidateRank_add`,
    `Papers.arxiv_2606_14666.candidateRank_le_candidateUpperRank`,
    `Papers.arxiv_2606_14666.candidateUpperRank_nonneg`,
    `Papers.arxiv_2606_14666.candidateUpperRank_le_one`,
    `Papers.arxiv_2606_14666.candidateUpperRank_le_candidateRank_of_lt`.
  - `Papers.arxiv_2606_14666.candidateMinRankAbove`,
    `Papers.arxiv_2606_14666.candidateMinRankAbove_def`,
    `Papers.arxiv_2606_14666.candidateMinRankAbove_eq_candidateUpperRank`,
    `Papers.arxiv_2606_14666.lt_candidateUpperRank_iff_of_lt_one`.
- **Stochastic dominance bounds relative to $\mathrm{Unif}(0, 1)$**:
  - `Papers.arxiv_2606_14666.pmf_rank_ge_le`,
    `Papers.arxiv_2606_14666.pmf_rank_gt_le`,
    `Papers.arxiv_2606_14666.pmf_upperRank_le_le`,
    `Papers.arxiv_2606_14666.pmf_upperRank_gt_ge`,
    `Papers.arxiv_2606_14666.pmf_rank_ge_le_volume`,
    `Papers.arxiv_2606_14666.pmf_rank_gt_le_volume`,
    `Papers.arxiv_2606_14666.pmf_minRankAbove_le_le_volume`,
    `Papers.arxiv_2606_14666.pmf_minRankAbove_gt_ge_volume`.

## Source correspondence

- Section 1 (`main.tex`, line 181 — committee preference, beat fraction $\frac{1}{n}|a \succ S|$,
  and Condorcet winning set): `Papers.arxiv_2606_14666.prefersCommittee`,
  `Papers.arxiv_2606_14666.committeeBeatFrac`,
  `Papers.arxiv_2606_14666.IsCondorcetWinningSet`.
- Section 1 (`main.tex`, lines 206–209 and Footnote 1, line 255 — voter rank
  $\mathrm{rank}_v(a; D)$, block upper endpoint, and
  $\min_{a : a \succ_v b} \mathrm{rank}_v(a; D)$):
  `Papers.arxiv_2606_14666.candidateRank`,
  `Papers.arxiv_2606_14666.candidateUpperRank`,
  `Papers.arxiv_2606_14666.candidateMinRankAbove`,
  `Papers.arxiv_2606_14666.candidateMinRankAbove_eq_candidateUpperRank`,
  `Papers.arxiv_2606_14666.lt_candidateUpperRank_iff_of_lt_one`.
- Section 1 (`main.tex`, lines 253–256 — stochastic dominance consequences relative to
  $\mathrm{Unif}(0, 1)$): `Papers.arxiv_2606_14666.pmf_rank_ge_le`,
  `Papers.arxiv_2606_14666.pmf_rank_gt_le`,
  `Papers.arxiv_2606_14666.pmf_upperRank_le_le`,
  `Papers.arxiv_2606_14666.pmf_upperRank_gt_ge`,
  `Papers.arxiv_2606_14666.pmf_rank_ge_le_volume`,
  `Papers.arxiv_2606_14666.pmf_rank_gt_le_volume`,
  `Papers.arxiv_2606_14666.pmf_minRankAbove_le_le_volume`,
  `Papers.arxiv_2606_14666.pmf_minRankAbove_gt_ge_volume`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section CommitteePreference

/-- Voter $v$ strictly prefers candidate $a$ over a committee $S$ (`a ≻_v S`) if $v$ prefers $a$
over every candidate $b \in S$. -/
def prefersCommittee {V C : Type*} (pref : V → LinearOrder C) (v : V) (a : C)
    (S : Finset C) : Prop :=
  ∀ b ∈ S, @LT.lt C (pref v).toLT b a

/-- Decidability of `prefersCommittee` inherited from each voter's linear preference order. -/
instance instDecidablePrefersCommittee {V C : Type*} (pref : V → LinearOrder C) (v : V)
    (a : C) (S : Finset C) : Decidable (prefersCommittee pref v a S) :=
  let _ := pref v
  inferInstanceAs (Decidable (∀ b ∈ S, b < a))

/-- Definitional unfolding of `prefersCommittee`. -/
lemma prefersCommittee_def {V C : Type*} (pref : V → LinearOrder C) (v : V) (a : C)
    (S : Finset C) :
    prefersCommittee pref v a S ↔ ∀ b ∈ S, @LT.lt C (pref v).toLT b a :=
  Iff.rfl

@[simp low, grind =]
lemma prefersCommittee_iff {V C : Type*} {pref : V → LinearOrder C} {v : V} {a : C}
    {S : Finset C} :
    prefersCommittee pref v a S ↔ ∀ b ∈ S, @LT.lt C (pref v).toLT b a :=
  Iff.rfl

@[simp]
lemma prefersCommittee_empty {V C : Type*} (pref : V → LinearOrder C) (v : V) (a : C) :
    prefersCommittee pref v a ∅ := by
  simp

@[simp]
lemma prefersCommittee_singleton {V C : Type*} (pref : V → LinearOrder C) (v : V) (a b : C) :
    prefersCommittee pref v a {b} ↔ @LT.lt C (pref v).toLT b a := by
  simp

@[simp]
lemma prefersCommittee_insert {V C : Type*} [DecidableEq C] (pref : V → LinearOrder C) (v : V)
    (a b : C) (S : Finset C) :
    prefersCommittee pref v a (insert b S) ↔
      @LT.lt C (pref v).toLT b a ∧ prefersCommittee pref v a S := by
  simp

@[simp]
lemma prefersCommittee_union {V C : Type*} [DecidableEq C] (pref : V → LinearOrder C) (v : V)
    (a : C) (S T : Finset C) :
    prefersCommittee pref v a (S ∪ T) ↔
      prefersCommittee pref v a S ∧ prefersCommittee pref v a T := by
  simp [Finset.mem_union, or_imp, forall_and]

/-- Committee preference is antitone in the committee: if $S \subseteq T$ and voter $v$ prefers
$a$ over $T$, then $v$ prefers $a$ over $S$. -/
lemma prefersCommittee_mono {V C : Type*} {pref : V → LinearOrder C} {v : V} {a : C}
    {S T : Finset C} (hST : S ⊆ T) (h : prefersCommittee pref v a T) :
    prefersCommittee pref v a S :=
  fun b hb ↦ h b (hST hb)

/-- The fraction $\frac{1}{|V|} |a \succ S|$ of voters who prefer candidate $a$ over every
candidate in committee $S$. -/
noncomputable def committeeBeatFrac {V C : Type*} [Fintype V] (pref : V → LinearOrder C) (a : C)
    (S : Finset C) : ℝ :=
  ((Finset.univ.filter fun v ↦ prefersCommittee pref v a S).card : ℝ) /
    (Fintype.card V : ℝ)

/-- Definitional unfolding of `committeeBeatFrac`. -/
lemma committeeBeatFrac_def {V C : Type*} [Fintype V] (pref : V → LinearOrder C) (a : C)
    (S : Finset C) :
    committeeBeatFrac pref a S =
      ((Finset.univ.filter fun v ↦ prefersCommittee pref v a S).card : ℝ) /
        (Fintype.card V : ℝ) :=
  rfl

/-- The committee beat fraction `committeeBeatFrac` is nonnegative. -/
lemma committeeBeatFrac_nonneg {V C : Type*} [Fintype V] (pref : V → LinearOrder C) (a : C)
    (S : Finset C) :
    0 ≤ committeeBeatFrac pref a S := by
  rw [committeeBeatFrac_def]
  positivity

/-- In any nonempty electorate, the committee beat fraction `committeeBeatFrac` is at most $1$. -/
lemma committeeBeatFrac_le_one {V C : Type*} [Fintype V] [Nonempty V]
    (pref : V → LinearOrder C) (a : C) (S : Finset C) :
    committeeBeatFrac pref a S ≤ 1 := by
  rw [committeeBeatFrac_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Enlarging a committee can only decrease the beat fraction of any candidate: if $S \subseteq T$,
then $\mathrm{committeeBeatFrac}(\mathrm{pref}, a, T) \le
\mathrm{committeeBeatFrac}(\mathrm{pref}, a, S)$. -/
lemma committeeBeatFrac_antitone {V C : Type*} [Fintype V] (pref : V → LinearOrder C) (a : C)
    {S T : Finset C} (hST : S ⊆ T) :
    committeeBeatFrac pref a T ≤ committeeBeatFrac pref a S := by
  rw [committeeBeatFrac_def, committeeBeatFrac_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact prefersCommittee_mono hST hv

/-- A committee $S$ is a Condorcet winning set if strictly fewer than half of the voters prefer any
candidate $a$ over $S$, i.e., $\frac{1}{|V|} |a \succ S| < \frac{1}{2}$ for all $a \in C$. -/
def IsCondorcetWinningSet {V C : Type*} [Fintype V] (pref : V → LinearOrder C)
    (S : Finset C) : Prop :=
  ∀ a : C, committeeBeatFrac pref a S < 1 / 2

/-- Definitional unfolding of `IsCondorcetWinningSet`. -/
lemma isCondorcetWinningSet_def {V C : Type*} [Fintype V] (pref : V → LinearOrder C)
    (S : Finset C) :
    IsCondorcetWinningSet pref S ↔ ∀ a : C, committeeBeatFrac pref a S < 1 / 2 :=
  Iff.rfl

@[simp, grind =]
lemma isCondorcetWinningSet_iff {V C : Type*} [Fintype V] {pref : V → LinearOrder C}
    {S : Finset C} :
    IsCondorcetWinningSet pref S ↔ ∀ a : C, committeeBeatFrac pref a S < 1 / 2 :=
  Iff.rfl

/-- Any superset of a Condorcet winning set is again a Condorcet winning set. -/
lemma IsCondorcetWinningSet.mono {V C : Type*} [Fintype V] {pref : V → LinearOrder C}
    {S T : Finset C} (hST : S ⊆ T) (hS : IsCondorcetWinningSet pref S) :
    IsCondorcetWinningSet pref T :=
  fun a ↦ (committeeBeatFrac_antitone pref a hST).trans_lt (hS a)

end CommitteePreference

section CandidateRank

private lemma sum_univ_pmf_toReal {C : Type*} [Fintype C] (D : PMF C) :
    ∑ b : C, (D b).toReal = 1 := by
  have htsum : ∑ b : C, D b = 1 := by
    simpa [tsum_fintype] using D.tsum_coe
  rw [← ENNReal.toReal_sum fun b _ ↦ D.apply_ne_top b, htsum, ENNReal.toReal_one]

private lemma sum_filter_pmf_toReal_le_one {C : Type*} [Fintype C] (D : PMF C)
    (p : C → Prop) [DecidablePred p] :
    ∑ b ∈ Finset.univ.filter p, (D b).toReal ≤ 1 := by
  calc
    ∑ b ∈ Finset.univ.filter p, (D b).toReal
      ≤ ∑ b : C, (D b).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := sum_univ_pmf_toReal D

/-- Voter $L$'s rank $\mathrm{rank}_L(a; D) := \Pr_{b \sim D}[a \succ_L b]$ of candidate $a$ with
respect to a distribution $D$ over candidates. -/
noncomputable def candidateRank {C : Type*} [Fintype C] (L : LinearOrder C) (a : C)
    (D : PMF C) : ℝ :=
  let _ := L
  ∑ b ∈ Finset.univ.filter (fun b ↦ @LT.lt C L.toLT b a), (D b).toReal

/-- Definitional unfolding of `candidateRank`. -/
lemma candidateRank_def {C : Type*} [Fintype C] (L : LinearOrder C) (a : C) (D : PMF C) :
    candidateRank L a D =
      let _ := L
      ∑ b ∈ Finset.univ.filter (fun b ↦ @LT.lt C L.toLT b a), (D b).toReal :=
  rfl

/-- The rank `candidateRank` of any candidate is nonnegative. -/
lemma candidateRank_nonneg {C : Type*} [Fintype C] (L : LinearOrder C) (a : C)
    (D : PMF C) :
    0 ≤ candidateRank L a D := by
  rw [candidateRank_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- The rank `candidateRank` of any candidate is at most $1$. -/
lemma candidateRank_le_one {C : Type*} [Fintype C] (L : LinearOrder C) (a : C)
    (D : PMF C) :
    candidateRank L a D ≤ 1 := by
  let _ := L
  exact sum_filter_pmf_toReal_le_one D _

/-- Monotonicity of `candidateRank`: if $a \le_L b$, then
$\mathrm{candidateRank}(L, a, D) \le \mathrm{candidateRank}(L, b, D)$. -/
lemma candidateRank_le_candidateRank_of_le {C : Type*} [Fintype C] (L : LinearOrder C)
    {a b : C} (hab : @LE.le C L.toLE a b) (D : PMF C) :
    candidateRank L a D ≤ candidateRank L b D := by
  let _ := L
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ ENNReal.toReal_nonneg
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact lt_of_lt_of_le hc hab

/-- Strict-order monotonicity of `candidateRank`: if $a <_L b$, then
$\mathrm{candidateRank}(L, a, D) \le \mathrm{candidateRank}(L, b, D)$. -/
lemma candidateRank_le_candidateRank_of_lt {C : Type*} [Fintype C] (L : LinearOrder C)
    {a b : C} (hab : @LT.lt C L.toLT a b) (D : PMF C) :
    candidateRank L a D ≤ candidateRank L b D :=
  candidateRank_le_candidateRank_of_le L (@le_of_lt C L.toPreorder a b hab) D

/-- The upper endpoint $\sum_{c \le_L b} D(c)$ of candidate $b$'s block in $[0, 1]$ under
linear preference order $L$ and distribution $D$. -/
noncomputable def candidateUpperRank {C : Type*} [Fintype C] (L : LinearOrder C) (b : C)
    (D : PMF C) : ℝ :=
  let _ := L
  ∑ c ∈ Finset.univ.filter (fun c ↦ @LE.le C L.toLE c b), (D c).toReal

/-- Definitional unfolding of `candidateUpperRank`. -/
lemma candidateUpperRank_def {C : Type*} [Fintype C] (L : LinearOrder C) (b : C)
    (D : PMF C) :
    candidateUpperRank L b D =
      let _ := L
      ∑ c ∈ Finset.univ.filter (fun c ↦ @LE.le C L.toLE c b), (D c).toReal :=
  rfl

/-- The upper endpoint of candidate $b$'s block equals $\mathrm{candidateRank}(L, b, D) + D(b)$. -/
lemma candidateUpperRank_eq_candidateRank_add {C : Type*} [Fintype C] (L : LinearOrder C)
    (b : C) (D : PMF C) :
    candidateUpperRank L b D = candidateRank L b D + (D b).toReal := by
  let _ := L
  classical
  rw [candidateUpperRank_def, candidateRank_def]
  have hfilter :
      (Finset.univ.filter fun c ↦ c ≤ b) =
        insert b (Finset.univ.filter fun c ↦ c < b) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [le_iff_eq_or_lt, or_comm]
  have hnotmem : b ∉ Finset.univ.filter (fun c ↦ c < b) := by
    simp
  have h1 :
      (∑ c ∈ Finset.univ.filter (fun c ↦ @LE.le C L.toLE c b), (D c).toReal) =
        ∑ c ∈ Finset.univ.filter (fun c ↦ c ≤ b), (D c).toReal := by
    congr 1
  have h2 :
      (∑ c ∈ Finset.univ.filter (fun c ↦ @LT.lt C L.toLT c b), (D c).toReal) =
        ∑ c ∈ Finset.univ.filter (fun c ↦ c < b), (D c).toReal := by
    congr 1
  rw [h1, h2, hfilter, Finset.sum_insert hnotmem, add_comm]

/-- A candidate's rank is at most its upper block endpoint. -/
lemma candidateRank_le_candidateUpperRank {C : Type*} [Fintype C] (L : LinearOrder C)
    (b : C) (D : PMF C) :
    candidateRank L b D ≤ candidateUpperRank L b D := by
  rw [candidateUpperRank_eq_candidateRank_add]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- The upper block endpoint `candidateUpperRank` is nonnegative. -/
lemma candidateUpperRank_nonneg {C : Type*} [Fintype C] (L : LinearOrder C) (b : C)
    (D : PMF C) :
    0 ≤ candidateUpperRank L b D :=
  (candidateRank_nonneg L b D).trans (candidateRank_le_candidateUpperRank L b D)

/-- The upper block endpoint `candidateUpperRank` is at most $1$. -/
lemma candidateUpperRank_le_one {C : Type*} [Fintype C] (L : LinearOrder C) (b : C)
    (D : PMF C) :
    candidateUpperRank L b D ≤ 1 := by
  let _ := L
  exact sum_filter_pmf_toReal_le_one D _

/-- If $b <_L a$, then candidate $b$'s upper block endpoint is at most candidate $a$'s rank. -/
lemma candidateUpperRank_le_candidateRank_of_lt {C : Type*} [Fintype C] (L : LinearOrder C)
    {b a : C} (hba : @LT.lt C L.toLT b a) (D : PMF C) :
    candidateUpperRank L b D ≤ candidateRank L a D := by
  let _ := L
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ ENNReal.toReal_nonneg
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact lt_of_le_of_lt hc hba

/-- Minimum rank among candidates strictly preferred to $b$ under $L$, defaulting to $1$ when $b$
is the top candidate under $L$. -/
noncomputable def candidateMinRankAbove {C : Type*} [Fintype C] (L : LinearOrder C) (b : C)
    (D : PMF C) : ℝ :=
  let _ := L
  if h : (Finset.univ.filter fun a ↦ @LT.lt C L.toLT b a).Nonempty
  then (Finset.univ.filter fun a ↦ @LT.lt C L.toLT b a).inf' h (fun a ↦ candidateRank L a D)
  else 1

/-- Definitional unfolding of `candidateMinRankAbove`. -/
lemma candidateMinRankAbove_def {C : Type*} [Fintype C] (L : LinearOrder C) (b : C)
    (D : PMF C) :
    candidateMinRankAbove L b D =
      let _ := L
      if h : (Finset.univ.filter fun a ↦ @LT.lt C L.toLT b a).Nonempty
      then (Finset.univ.filter fun a ↦ @LT.lt C L.toLT b a).inf' h (fun a ↦ candidateRank L a D)
      else 1 :=
  rfl

/-- Exact equivalence between `candidateMinRankAbove` and `candidateUpperRank` (Footnote 1 of
Section 1): $\min_{a : a \succ_L b} \mathrm{rank}_L(a; D) = \sum_{c \le_L b} D(c)$, with the
empty minimum over $a \succ_L b$ equal to $1$. -/
theorem candidateMinRankAbove_eq_candidateUpperRank {C : Type*} [Fintype C]
    (L : LinearOrder C) (b : C) (D : PMF C) :
    candidateMinRankAbove L b D = candidateUpperRank L b D := by
  let _ := L
  rw [candidateMinRankAbove_def]
  dsimp only
  split_ifs with h
  · set s := Finset.univ.filter fun a ↦ @LT.lt C L.toLT b a
    set a₀ := s.min' h
    have ha₀_mem : a₀ ∈ s := Finset.min'_mem s h
    have hb_lt_a₀ : b < a₀ := (Finset.mem_filter.mp ha₀_mem).2
    have hinf_eq : s.inf' h (fun a ↦ candidateRank L a D) = candidateRank L a₀ D := by
      refine le_antisymm (Finset.inf'_le _ ha₀_mem) (Finset.le_inf' _ _ fun a ha ↦ ?_)
      exact candidateRank_le_candidateRank_of_le L (Finset.min'_le s a ha) D
    rw [hinf_eq, candidateRank_def, candidateUpperRank_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hca₀
      by_contra hcb
      have hbc : b < c := lt_of_not_ge hcb
      have hc_mem : c ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbc⟩
      exact absurd hca₀ (not_lt_of_ge (Finset.min'_le s c hc_mem))
    · intro hcb
      exact lt_of_le_of_lt hcb hb_lt_a₀
  · have h_univ : (Finset.univ.filter fun c ↦ @LE.le C L.toLE c b) = Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hcb
      exact h ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, lt_of_not_ge hcb⟩⟩
    rw [candidateUpperRank_def]
    dsimp only
    rw [h_univ]
    exact (sum_univ_pmf_toReal D).symm

/-- For $t < 1$, a voter's upper block endpoint for $b$ exceeds $t$ if and only if every candidate
$a$ strictly preferred to $b$ has rank exceeding $t$. -/
theorem lt_candidateUpperRank_iff_of_lt_one {C : Type*} [Fintype C] (L : LinearOrder C)
    (b : C) (D : PMF C) {t : ℝ} (ht : t < 1) :
    t < candidateUpperRank L b D ↔
      ∀ a : C, @LT.lt C L.toLT b a → t < candidateRank L a D := by
  let _ := L
  rw [← candidateMinRankAbove_eq_candidateUpperRank, candidateMinRankAbove_def]
  dsimp only
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · refine ⟨fun _ a ha ↦ False.elim (h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩),
      fun _ ↦ ht⟩

end CandidateRank

section StochasticDominance

private lemma volume_real_Ico_zero {t : ℝ} (ht0 : 0 ≤ t) :
    MeasureTheory.volume.real (Set.Ico 0 t) = t := by
  rw [MeasureTheory.measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0]

private lemma volume_real_Ico_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MeasureTheory.volume.real (Set.Ico t 1) = 1 - t := by
  have hdiff : Set.Ico (0 : ℝ) 1 \ Set.Ico (0 : ℝ) t = Set.Ico t 1 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hnot⟩
      exact ⟨not_lt.mp fun hxt ↦ hnot ⟨hx0, hxt⟩, hx1⟩
    · rintro ⟨htx, hx1⟩
      exact ⟨⟨ht0.trans htx, hx1⟩, fun ⟨_, hxt⟩ ↦ not_lt_of_ge htx hxt⟩
  have hsub : Set.Ico (0 : ℝ) t ⊆ Set.Ico (0 : ℝ) 1 := Set.Ico_subset_Ico_right ht1
  have hlt_top_one : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ico]
    simp
  have hlt_top : MeasureTheory.volume (Set.Ico (0 : ℝ) t) ≠ ⊤ :=
    ne_top_of_le_ne_top hlt_top_one (MeasureTheory.measure_mono hsub)
  have hmeas :
      MeasureTheory.volume (Set.Ico t 1) =
        MeasureTheory.volume (Set.Ico (0 : ℝ) 1) - MeasureTheory.volume (Set.Ico (0 : ℝ) t) := by
    rw [← hdiff]
    exact MeasureTheory.measure_sdiff hsub measurableSet_Ico.nullMeasurableSet hlt_top
  rw [MeasureTheory.measureReal_def, hmeas,
    ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsub) hlt_top_one,
    Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal ht0]

/-- First stochastic dominance inequality (closed threshold): for any linear order $L$,
distribution $D$, and $t \le 1$, $\Pr_{b \sim D}[\mathrm{rank}_L(b; D) \ge t] \le 1 - t$. -/
theorem pmf_rank_ge_le {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : t ≤ 1) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ t ≤ candidateRank L b D), (D b).toReal ≤ 1 - t := by
  let _ := L
  classical
  set S := Finset.univ.filter (fun b ↦ t ≤ candidateRank L b D)
  by_cases hS : S.Nonempty
  · set b₀ := S.min' hS
    have hb₀_mem : b₀ ∈ S := Finset.min'_mem S hS
    have ht_le : t ≤ candidateRank L b₀ D := (Finset.mem_filter.mp hb₀_mem).2
    set A := Finset.univ.filter (fun c ↦ @LT.lt C L.toLT c b₀)
    have hdisj : Disjoint A S := by
      rw [Finset.disjoint_left]
      intro c hcA hcS
      have hcb₀ : c < b₀ := (Finset.mem_filter.mp hcA).2
      have hb₀c : b₀ ≤ c := Finset.min'_le S c hcS
      exact absurd hcb₀ (not_lt_of_ge hb₀c)
    have hsum_le :
        (∑ c ∈ A, (D c).toReal) + (∑ b ∈ S, (D b).toReal) ≤ 1 := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) |>.trans_eq
        (sum_univ_pmf_toReal D)
    have hA_eq : ∑ c ∈ A, (D c).toReal = candidateRank L b₀ D := by
      rw [candidateRank_def]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact sub_nonneg.mpr ht

/-- First stochastic dominance inequality (strict threshold): for any linear order $L$,
distribution $D$, and $t \le 1$, $\Pr_{b \sim D}[\mathrm{rank}_L(b; D) > t] \le 1 - t$. -/
theorem pmf_rank_gt_le {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : t ≤ 1) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ t < candidateRank L b D), (D b).toReal ≤ 1 - t := by
  have hsub :
      (Finset.univ.filter fun b ↦ t < candidateRank L b D) ⊆
        Finset.univ.filter fun b ↦ t ≤ candidateRank L b D := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact le_of_lt hb
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
    (pmf_rank_ge_le L D ht)

/-- Direct $\mathrm{Unif}(0, 1)$ comparison for `pmf_rank_ge_le` on $t \in [0, 1]$:
$\Pr_{b \sim D}[\mathrm{rank}_L(b; D) \ge t] \le \Pr_{r \sim \mathrm{Unif}(0, 1)}[r \ge t]$. -/
theorem pmf_rank_ge_le_volume {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ t ≤ candidateRank L b D), (D b).toReal ≤
      MeasureTheory.volume.real (Set.Ico t 1) := by
  rw [volume_real_Ico_one ht.1 ht.2]
  exact pmf_rank_ge_le L D ht.2

/-- Direct $\mathrm{Unif}(0, 1)$ comparison for `pmf_rank_gt_le` on $t \in [0, 1]$:
$\Pr_{b \sim D}[\mathrm{rank}_L(b; D) > t] \le \Pr_{r \sim \mathrm{Unif}(0, 1)}[r \ge t]$. -/
theorem pmf_rank_gt_le_volume {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ t < candidateRank L b D), (D b).toReal ≤
      MeasureTheory.volume.real (Set.Ico t 1) := by
  rw [volume_real_Ico_one ht.1 ht.2]
  exact pmf_rank_gt_le L D ht.2

/-- Second stochastic dominance inequality (lower tail): for any linear order $L$,
distribution $D$, and $t \ge 0$,
$\Pr_{b \sim D}[\mathrm{upperRank}_L(b; D) \le t] \le t$. -/
theorem pmf_upperRank_le_le {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ candidateUpperRank L b D ≤ t), (D b).toReal ≤ t := by
  let _ := L
  classical
  set T := Finset.univ.filter (fun b ↦ candidateUpperRank L b D ≤ t)
  by_cases hT : T.Nonempty
  · set b₁ := T.max' hT
    have hb₁_mem : b₁ ∈ T := Finset.max'_mem T hT
    have hb₁_le : candidateUpperRank L b₁ D ≤ t := (Finset.mem_filter.mp hb₁_mem).2
    have hsub : T ⊆ Finset.univ.filter (fun c ↦ @LE.le C L.toLE c b₁) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.le_max' T b hb⟩
    have hsum_le : ∑ b ∈ T, (D b).toReal ≤ candidateUpperRank L b₁ D := by
      rw [candidateUpperRank_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    exact hsum_le.trans hb₁_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
    exact ht

/-- Second stochastic dominance inequality (upper tail / covering probability): for any linear
order $L$, distribution $D$, and $t \ge 0$,
$1 - t \le \Pr_{b \sim D}[\mathrm{upperRank}_L(b; D) > t]$. -/
theorem pmf_upperRank_gt_ge {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - t ≤ ∑ b ∈ Finset.univ.filter (fun b ↦ t < candidateUpperRank L b D), (D b).toReal := by
  have hpart :
      (∑ b ∈ Finset.univ.filter (fun b ↦ candidateUpperRank L b D ≤ t), (D b).toReal) +
        (∑ b ∈ Finset.univ.filter (fun b ↦ t < candidateUpperRank L b D), (D b).toReal) = 1 := by
    have hnot :
        (Finset.univ.filter fun b ↦ ¬ candidateUpperRank L b D ≤ t) =
          Finset.univ.filter fun b ↦ t < candidateUpperRank L b D := by
      ext b
      simp [not_le]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
    exact sum_univ_pmf_toReal D
  linarith [pmf_upperRank_le_le L D ht]

/-- Direct $\mathrm{Unif}(0, 1)$ comparison for `candidateMinRankAbove` (lower tail): for
$t \in [0, 1]$, $\Pr_{b \sim D}[\min_{a : a \succ_L b} \mathrm{rank}_L(a; D) \le t] \le
\Pr_{r \sim \mathrm{Unif}(0, 1)}[r < t]$. -/
theorem pmf_minRankAbove_le_le_volume {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C)
    {t : ℝ} (ht0 : 0 ≤ t) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ candidateMinRankAbove L b D ≤ t), (D b).toReal ≤
      MeasureTheory.volume.real (Set.Ico 0 t) := by
  simp_rw [candidateMinRankAbove_eq_candidateUpperRank]
  rw [volume_real_Ico_zero ht0]
  exact pmf_upperRank_le_le L D ht0

/-- Direct $\mathrm{Unif}(0, 1)$ comparison for `candidateMinRankAbove` (upper tail): for
$t \in [0, 1]$, $\Pr_{r \sim \mathrm{Unif}(0, 1)}[r \ge t] \le
\Pr_{b \sim D}[\min_{a : a \succ_L b} \mathrm{rank}_L(a; D) > t]$. -/
theorem pmf_minRankAbove_gt_ge_volume {C : Type*} [Fintype C] (L : LinearOrder C) (D : PMF C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume.real (Set.Ico t 1) ≤
      ∑ b ∈ Finset.univ.filter (fun b ↦ t < candidateMinRankAbove L b D), (D b).toReal := by
  simp_rw [candidateMinRankAbove_eq_candidateUpperRank]
  rw [volume_real_Ico_one ht.1 ht.2]
  exact pmf_upperRank_gt_ge L D ht.1

end StochasticDominance

end Papers.arxiv_2606_14666
