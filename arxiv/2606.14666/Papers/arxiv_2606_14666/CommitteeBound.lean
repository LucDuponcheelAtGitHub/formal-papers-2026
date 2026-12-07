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
public import Papers.arxiv_2606_14666.KeyLemma
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Probabilistic Committee Covering and the Five-Candidate Bound (`arXiv:2606.14666`)

Formalization of the probabilistic committee covering argument, the main five-candidate theorem,
and the $\Theta((\log k)/k)$ asymptotic growth of the one-shot bound from Moses Charikar,
Prasanna Ramakrishnan, and Kangning Wang, *An Exposition of Five Candidates Suffice for a Majority*
(`arXiv:2606.14666v2`, `main.tex`, Section 1 lines 186–188,
Section 2 lines 366–380, and Section 3 line 393).

## Main declarations

- **Voter and committee covering predicates**:
  - `Papers.arxiv_2606_14666.coversVoter`,
    `Papers.arxiv_2606_14666.instDecidableCoversVoter`,
    `Papers.arxiv_2606_14666.coversVoter_def`,
    `Papers.arxiv_2606_14666.coversVoter_iff`,
    `Papers.arxiv_2606_14666.coversVoter_iff_lt_candidateMinRankAbove`,
    `Papers.arxiv_2606_14666.coversVoter_iff_min_gt`.
  - `Papers.arxiv_2606_14666.coversCommittee`,
    `Papers.arxiv_2606_14666.instDecidableCoversCommittee`,
    `Papers.arxiv_2606_14666.coversCommittee_def`,
    `Papers.arxiv_2606_14666.coversCommittee_iff`,
    `Papers.arxiv_2606_14666.coversCommittee_empty`,
    `Papers.arxiv_2606_14666.coversCommittee_singleton`,
    `Papers.arxiv_2606_14666.coversCommittee_insert`,
    `Papers.arxiv_2606_14666.coversCommittee_union`,
    `Papers.arxiv_2606_14666.coversCommittee_mono`,
    `Papers.arxiv_2606_14666.gt_candidateRank_of_prefersCommittee_of_coversCommittee`.
- **Probabilistic covering lemma and combined committee bound**:
  - `Papers.arxiv_2606_14666.exists_committee_uncovered_le`,
    `Papers.arxiv_2606_14666.exists_committee_uncovered_le_of_mem_Icc`,
    `Papers.arxiv_2606_14666.exists_committee_card_le_one_sub_add_pow`.
- **Minimization of $1 - t + t^k$, asymptotics, and the five-candidate theorem**:
  - `Papers.arxiv_2606_14666.isLeast_one_sub_add_pow`,
    `Papers.arxiv_2606_14666.min_one_sub_add_pow_eq`,
    `Papers.arxiv_2606_14666.sInf_one_sub_add_pow_one`,
    `Papers.arxiv_2606_14666.exists_committee_card_le_sInf_bound`,
    `Papers.arxiv_2606_14666.exists_committee_card_le_min_bound`,
    `Papers.arxiv_2606_14666.one_sub_four_div_five_rpow_lt_half`,
    `Papers.arxiv_2606_14666.exists_condorcetWinningSet_card_le_five`,
    `Papers.arxiv_2606_14666.one_sub_add_pow_min_ge_log_div`,
    `Papers.arxiv_2606_14666.one_sub_add_pow_min_le_log_div`.

## Source correspondence

- Section 2 (`main.tex`, line 375 — candidate and committee covering predicates
  $\min_{a : a \succ_v b} \mathrm{rank}_v(a; D_t) > t$ and union bound over covered voters):
  `Papers.arxiv_2606_14666.coversVoter`,
  `Papers.arxiv_2606_14666.coversVoter_iff_min_gt`,
  `Papers.arxiv_2606_14666.coversCommittee`,
  `Papers.arxiv_2606_14666.gt_candidateRank_of_prefersCommittee_of_coversCommittee`.
- Section 2 (`main.tex`, lines 375–380 — probabilistic selection of an $\ell$-candidate committee
  leaving at most a $t^\ell$ fraction of voters uncovered, and the $1 - t + t^k$ bound):
  `Papers.arxiv_2606_14666.exists_committee_uncovered_le`,
  `Papers.arxiv_2606_14666.exists_committee_uncovered_le_of_mem_Icc`,
  `Papers.arxiv_2606_14666.exists_committee_card_le_one_sub_add_pow`.
- Section 2 (`main.tex`, lines 366–371, `thm:five-specific` — closed-form minimization
  $\min_{t \in [0, 1]} (1 - t + t^k) = 1 - \frac{k - 1}{k^{k / (k - 1)}}$ and worst-case beat
  fraction bound for committees of size at most $k$):
  `Papers.arxiv_2606_14666.isLeast_one_sub_add_pow`,
  `Papers.arxiv_2606_14666.min_one_sub_add_pow_eq`,
  `Papers.arxiv_2606_14666.sInf_one_sub_add_pow_one`,
  `Papers.arxiv_2606_14666.exists_committee_card_le_sInf_bound`,
  `Papers.arxiv_2606_14666.exists_committee_card_le_min_bound`,
  `Papers.arxiv_2606_14666.one_sub_four_div_five_rpow_lt_half`.
- Section 1 (`main.tex`, lines 186–188, `thm:five` — existence of a Condorcet winning set of
  cardinality at most $5$):
  `Papers.arxiv_2606_14666.exists_condorcetWinningSet_card_le_five`.
- Section 3 (`main.tex`, line 393 — $\Theta((\log k)/k)$ asymptotic behavior of
  $\min_{t \in [0, 1]} (1 - t + t^k)$):
  `Papers.arxiv_2606_14666.one_sub_add_pow_min_ge_log_div`,
  `Papers.arxiv_2606_14666.one_sub_add_pow_min_le_log_div`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section Covering

/-- Voter $v$ is covered by candidate $b$ at threshold $t$ with respect to distribution $D$
(`coversVoter`) if the upper endpoint of $b$'s block under $v$'s preference order strictly exceeds
$t$, i.e., $t < \mathrm{candidateUpperRank}(\mathrm{pref}\, v, b, D)$. -/
def coversVoter {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C) (t : ℝ)
    (v : V) (b : C) : Prop :=
  t < candidateUpperRank (pref v) b D

/-- Decidability of `coversVoter` inherited from the linear order on $\mathbb{R}$. -/
noncomputable instance instDecidableCoversVoter {V C : Type*} [Fintype C]
    (pref : V → LinearOrder C) (D : PMF C) (t : ℝ) (v : V) (b : C) :
    Decidable (coversVoter pref D t v b) :=
  inferInstanceAs (Decidable (t < candidateUpperRank (pref v) b D))

/-- Definitional unfolding of `coversVoter`. -/
lemma coversVoter_def {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C) (t : ℝ)
    (v : V) (b : C) :
    coversVoter pref D t v b ↔ t < candidateUpperRank (pref v) b D :=
  Iff.rfl

@[simp low, grind =]
lemma coversVoter_iff {V C : Type*} [Fintype C] {pref : V → LinearOrder C} {D : PMF C} {t : ℝ}
    {v : V} {b : C} :
    coversVoter pref D t v b ↔ t < candidateUpperRank (pref v) b D :=
  Iff.rfl

/-- Characterization of `coversVoter` in terms of `candidateMinRankAbove`: candidate $b$ covers
voter $v$ at threshold $t$ iff $t < \mathrm{candidateMinRankAbove}(\mathrm{pref}\, v, b, D)$. -/
lemma coversVoter_iff_lt_candidateMinRankAbove {V C : Type*} [Fintype C]
    (pref : V → LinearOrder C) (D : PMF C) (t : ℝ) (v : V) (b : C) :
    coversVoter pref D t v b ↔ t < candidateMinRankAbove (pref v) b D := by
  rw [coversVoter_def, candidateMinRankAbove_eq_candidateUpperRank]

/-- For $t < 1$, candidate $b$ covers voter $v$ at threshold $t$ if and only if every candidate $a$
strictly preferred to $b$ by $v$ has rank strictly greater than $t$. -/
lemma coversVoter_iff_min_gt {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C)
    {t : ℝ} (ht : t < 1) (v : V) (b : C) :
    coversVoter pref D t v b ↔
      ∀ a : C, @LT.lt C (pref v).toLT b a → t < candidateRank (pref v) a D := by
  rw [coversVoter_def, lt_candidateUpperRank_iff_of_lt_one (pref v) b D ht]

/-- Voter $v$ is covered by a committee $S$ at threshold $t$ with respect to distribution $D$
(`coversCommittee`) if some candidate $b \in S$ covers $v$ at threshold $t$. -/
def coversCommittee {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C) (t : ℝ)
    (v : V) (S : Finset C) : Prop :=
  ∃ b ∈ S, coversVoter pref D t v b

/-- Decidability of `coversCommittee` inherited from decidability of `coversVoter`. -/
noncomputable instance instDecidableCoversCommittee {V C : Type*} [Fintype C]
    (pref : V → LinearOrder C) (D : PMF C) (t : ℝ) (v : V) (S : Finset C) :
    Decidable (coversCommittee pref D t v S) :=
  inferInstanceAs (Decidable (∃ b ∈ S, coversVoter pref D t v b))

/-- Definitional unfolding of `coversCommittee`. -/
lemma coversCommittee_def {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C)
    (t : ℝ) (v : V) (S : Finset C) :
    coversCommittee pref D t v S ↔ ∃ b ∈ S, coversVoter pref D t v b :=
  Iff.rfl

@[simp low, grind =]
lemma coversCommittee_iff {V C : Type*} [Fintype C] {pref : V → LinearOrder C} {D : PMF C}
    {t : ℝ} {v : V} {S : Finset C} :
    coversCommittee pref D t v S ↔ ∃ b ∈ S, coversVoter pref D t v b :=
  Iff.rfl

@[simp]
lemma coversCommittee_empty {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C)
    (t : ℝ) (v : V) :
    ¬ coversCommittee pref D t v ∅ := by
  simp [coversCommittee_def]

@[simp]
lemma coversCommittee_singleton {V C : Type*} [Fintype C] (pref : V → LinearOrder C) (D : PMF C)
    (t : ℝ) (v : V) (b : C) :
    coversCommittee pref D t v {b} ↔ coversVoter pref D t v b := by
  simp [coversCommittee_def]

@[simp]
lemma coversCommittee_insert {V C : Type*} [Fintype C] [DecidableEq C]
    (pref : V → LinearOrder C) (D : PMF C) (t : ℝ) (v : V) (b : C) (S : Finset C) :
    coversCommittee pref D t v (insert b S) ↔
      coversVoter pref D t v b ∨ coversCommittee pref D t v S := by
  simp [coversCommittee_def]

@[simp]
lemma coversCommittee_union {V C : Type*} [Fintype C] [DecidableEq C]
    (pref : V → LinearOrder C) (D : PMF C) (t : ℝ) (v : V) (S T : Finset C) :
    coversCommittee pref D t v (S ∪ T) ↔
      coversCommittee pref D t v S ∨ coversCommittee pref D t v T := by
  simp [coversCommittee_def, Finset.mem_union, or_and_right, exists_or]

/-- Committee covering is monotone in the committee: if $S \subseteq T$ and $S$ covers $v$,
then $T$ also covers $v$. -/
lemma coversCommittee_mono {V C : Type*} [Fintype C] {pref : V → LinearOrder C} {D : PMF C}
    {t : ℝ} {v : V} {S T : Finset C} (hST : S ⊆ T) (hcov : coversCommittee pref D t v S) :
    coversCommittee pref D t v T := by
  obtain ⟨b, hbS, hb⟩ := coversCommittee_iff.mp hcov
  exact coversCommittee_iff.mpr ⟨b, hST hbS, hb⟩

/-- Union-bound bridge lemma: if voter $v$ strictly prefers candidate $a$ over committee $S$
(`prefersCommittee`) and $S$ covers $v$ at threshold $t$ (`coversCommittee`), then $v$'s rank of
$a$ with respect to $D$ strictly exceeds $t$. -/
lemma gt_candidateRank_of_prefersCommittee_of_coversCommittee {V C : Type*} [Fintype C]
    {pref : V → LinearOrder C} {D : PMF C} {t : ℝ} {v : V} {a : C} {S : Finset C}
    (hpref : prefersCommittee pref v a S) (hcov : coversCommittee pref D t v S) :
    t < candidateRank (pref v) a D := by
  obtain ⟨b, hbS, hb⟩ := coversCommittee_iff.mp hcov
  have hba : @LT.lt C (pref v).toLT b a := prefersCommittee_iff.mp hpref b hbS
  exact (coversVoter_iff.mp hb).trans_le
    (candidateUpperRank_le_candidateRank_of_lt (pref v) hba D)

end Covering

section ProbabilisticCovering

private lemma pmf_sum_toReal_eq_one {C : Type*} [Fintype C] (D : PMF C) :
    ∑ b : C, (D b).toReal = 1 := by
  have htsum : ∑ b : C, D b = 1 := by
    simpa [tsum_fintype] using D.tsum_coe
  rw [← ENNReal.toReal_sum fun b _ ↦ D.apply_ne_top b, htsum, ENNReal.toReal_one]

/-- Probabilistic covering lemma: for any finite nonempty electorate $V$, finite candidate set
$C$, preference profile `pref : V → LinearOrder C`, distribution $D$ over $C$, threshold $t \ge 0$,
and sample size $\ell \in \mathbb{N}$, there exists a committee $S \subseteq C$ of cardinality at
most $\ell$ such that the fraction of voters in $V$ not covered by $S$ at threshold $t$ is at
most $t^\ell$. -/
theorem exists_committee_uncovered_le {V C : Type*} [Fintype V] [Nonempty V] [Fintype C]
    (pref : V → LinearOrder C) (D : PMF C) {t : ℝ} (ht0 : 0 ≤ t) (ℓ : ℕ) :
    ∃ S : Finset C, S.card ≤ ℓ ∧
      ((Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S).card : ℝ) /
        (Fintype.card V : ℝ) ≤ t ^ ℓ := by
  classical
  let w : (Fin ℓ → C) → ℝ := fun f ↦ ∏ i : Fin ℓ, (D (f i)).toReal
  have hw_nonneg : ∀ f : Fin ℓ → C, 0 ≤ w f :=
    fun f ↦ Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∑ f : Fin ℓ → C, w f = 1 := by
    have hprod := Fintype.prod_sum (fun (_ : Fin ℓ) (b : C) ↦ (D b).toReal)
    simp only [pmf_sum_toReal_eq_one D, Finset.prod_const, Finset.card_fin, one_pow] at hprod
    exact hprod.symm
  let B : V → Finset C :=
    fun v ↦ Finset.univ.filter (fun b ↦ candidateUpperRank (pref v) b D ≤ t)
  have huncov_iff : ∀ (f : Fin ℓ → C) (v : V),
      ¬ coversCommittee pref D t v (Finset.univ.image f) ↔ ∀ i : Fin ℓ, f i ∈ B v := by
    intro f v
    rw [coversCommittee_iff, not_exists]
    constructor
    · intro h i
      have hi : ¬ coversVoter pref D t v (f i) :=
        fun hcov ↦ h (f i) ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hcov⟩
      rw [coversVoter_iff, not_lt] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (f i), hi⟩
    · rintro h b ⟨hb_img, hcov⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb_img
      have hle : candidateUpperRank (pref v) (f i) D ≤ t := (Finset.mem_filter.mp (h i)).2
      exact not_lt_of_ge hle (coversVoter_iff.mp hcov)
  have hv_sum_le : ∀ v : V,
      (∑ f : Fin ℓ → C,
        if ¬ coversCommittee pref D t v (Finset.univ.image f) then w f else 0) ≤ t ^ ℓ := by
    intro v
    have hprod_ite : ∀ f : Fin ℓ → C,
        (∏ i : Fin ℓ, if f i ∈ B v then (D (f i)).toReal else 0) =
          if ¬ coversCommittee pref D t v (Finset.univ.image f) then w f else 0 := by
      intro f
      by_cases hf : ∀ i : Fin ℓ, f i ∈ B v
      · rw [ite_eq_left ((huncov_iff f v).mpr hf)]
        exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hf i)
      · rw [ite_eq_right (mt (huncov_iff f v).mp hf)]
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hf
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    have hprod_sum :
        (∑ f : Fin ℓ → C,
          if ¬ coversCommittee pref D t v (Finset.univ.image f) then w f else 0) =
          (∑ b ∈ B v, (D b).toReal) ^ ℓ := by
      simp_rw [← hprod_ite]
      rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (b : C) ↦ if b ∈ B v then (D b).toReal else 0)]
      simp only [Finset.prod_const, Finset.card_fin]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      simp
    rw [hprod_sum]
    have hB_nonneg : 0 ≤ ∑ b ∈ B v, (D b).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hB_le : ∑ b ∈ B v, (D b).toReal ≤ t :=
      pmf_upperRank_le_le (pref v) D ht0
    exact pow_le_pow_left₀ hB_nonneg hB_le ℓ
  let uncovCount : (Fin ℓ → C) → ℝ := fun f ↦
    ((Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v (Finset.univ.image f)).card : ℝ)
  have havg_le : ∑ f : Fin ℓ → C, w f * uncovCount f ≤ (Fintype.card V : ℝ) * t ^ ℓ := by
    have hterm : ∀ f : Fin ℓ → C,
        w f * uncovCount f =
          ∑ v : V, if ¬ coversCommittee pref D t v (Finset.univ.image f) then w f else 0 := by
      intro f
      have hcard :
          uncovCount f =
            ∑ v : V, if ¬ coversCommittee pref D t v (Finset.univ.image f) then (1 : ℝ) else 0 := by
        dsimp only [uncovCount]
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc
      (∑ v : V, ∑ f : Fin ℓ → C,
          if ¬ coversCommittee pref D t v (Finset.univ.image f) then w f else 0)
        ≤ ∑ _v : V, t ^ ℓ := Finset.sum_le_sum fun v _ ↦ hv_sum_le v
      _ = (Fintype.card V : ℝ) * t ^ ℓ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let Fpos : Finset (Fin ℓ → C) := Finset.univ.filter (fun f ↦ 0 < w f)
  have hFpos_sum : ∑ f ∈ Fpos, w f = 1 := by
    rw [← hw_sum, Finset.sum_filter_of_ne]
    intro f _ hf0
    exact lt_of_le_of_ne (hw_nonneg f) (Ne.symm hf0)
  have hFpos_ne : Fpos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hFpos_sum
    exact zero_ne_one hFpos_sum
  have hFpos_avg : ∑ f ∈ Fpos, w f * uncovCount f ≤ (Fintype.card V : ℝ) * t ^ ℓ := by
    have hsub : ∑ f ∈ Fpos, w f * uncovCount f = ∑ f : Fin ℓ → C, w f * uncovCount f := by
      rw [Finset.sum_filter_of_ne]
      intro f _ hmul
      exact lt_of_le_of_ne (hw_nonneg f) (fun hw0 ↦ hmul (by simp [← hw0]))
    exact hsub.trans_le havg_le
  have hexists : ∃ f ∈ Fpos, uncovCount f ≤ (Fintype.card V : ℝ) * t ^ ℓ := by
    by_contra hnot
    push Not at hnot
    have hlt :
        ∑ f ∈ Fpos, w f * ((Fintype.card V : ℝ) * t ^ ℓ) <
          ∑ f ∈ Fpos, w f * uncovCount f := by
      refine Finset.sum_lt_sum_of_nonempty hFpos_ne fun f hf ↦ ?_
      exact mul_lt_mul_of_pos_left (hnot f hf) (Finset.mem_filter.mp hf).2
    rw [← Finset.sum_mul, hFpos_sum, one_mul] at hlt
    exact not_lt_of_ge hFpos_avg hlt
  obtain ⟨f, _, hf_le⟩ := hexists
  refine ⟨Finset.univ.image f, (Finset.card_image_le).trans_eq (Finset.card_fin ℓ), ?_⟩
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_iff₀ hV_pos).mpr (by simpa [uncovCount, mul_comm] using hf_le)

/-- Probabilistic covering lemma specialized to $t \in [0, 1]$: for any finite nonempty electorate
$V$, finite candidate set $C$, preference profile `pref : V → LinearOrder C`, distribution $D$ over
$C$, $t \in [0, 1]$, and sample size $\ell \in \mathbb{N}$, there exists a committee $S \subseteq C$
of cardinality at most $\ell$ such that the fraction of voters in $V$ not covered by $S$ at
threshold $t$ is at most $t^\ell$. -/
theorem exists_committee_uncovered_le_of_mem_Icc {V C : Type*} [Fintype V] [Nonempty V]
    [Fintype C] (pref : V → LinearOrder C) (D : PMF C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : ℕ) :
    ∃ S : Finset C, S.card ≤ ℓ ∧
      ((Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S).card : ℝ) /
        (Fintype.card V : ℝ) ≤ t ^ ℓ :=
  exists_committee_uncovered_le pref D ht.1 ℓ

/-- Combined probabilistic committee bound: for any finite nonempty electorate $V$, finite
candidate set $C$, preference profile `pref : V → LinearOrder C`, committee size bound
$k \in \mathbb{N}$, and threshold $t \in [0, 1]$, there exists a committee $S \subseteq C$ with
$|S| \le k$ such that every candidate $a \in C$ is preferred over $S$ by at most a
$1 - t + t^k$ fraction of voters. -/
theorem exists_committee_card_le_one_sub_add_pow {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ S : Finset C, S.card ≤ k ∧ ∀ a : C, committeeBeatFrac pref a S ≤ 1 - t + t ^ k := by
  classical
  by_cases hC : Nonempty C
  · let _ := Fintype.ofFinite C
    let _ := hC
    obtain ⟨D, hD⟩ := exists_pmf_rank_gt_le pref ht1
    obtain ⟨S, hS_card, hS_uncov⟩ := exists_committee_uncovered_le pref D ht0 k
    refine ⟨S, hS_card, fun a ↦ ?_⟩
    rw [committeeBeatFrac_def]
    have hsub :
        (Finset.univ.filter fun v ↦ prefersCommittee pref v a S) ⊆
          (Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D) ∪
            (Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
      by_cases hcov : coversCommittee pref D t v S
      · exact Or.inl (gt_candidateRank_of_prefersCommittee_of_coversCommittee hv hcov)
      · exact Or.inr hcov
    have hcard :
        ((Finset.univ.filter fun v ↦ prefersCommittee pref v a S).card : ℝ) ≤
          ((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) +
            ((Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S).card : ℝ) := by
      have hnat :
          (Finset.univ.filter fun v ↦ prefersCommittee pref v a S).card ≤
            (Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card +
              (Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    calc
      ((Finset.univ.filter fun v ↦ prefersCommittee pref v a S).card : ℝ) / (Fintype.card V : ℝ)
        ≤ (((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) +
              ((Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S).card : ℝ)) /
            (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
      _ = ((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) /
            (Fintype.card V : ℝ) +
          ((Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v S).card : ℝ) /
            (Fintype.card V : ℝ) :=
          add_div _ _ _
      _ ≤ (1 - t) + t ^ k := add_le_add (hD a) hS_uncov
      _ = 1 - t + t ^ k := rfl
  · refine ⟨∅, by simp, fun a ↦ False.elim (hC ⟨a⟩)⟩

end ProbabilisticCovering

section MainTheorems

/-- Exact minimum of $t \mapsto 1 - t + t^k$ on $[0, 1]$ for $k \ge 2$ (`IsLeast` form):
attained at $t_0 = k^{-1 / (k - 1)}$ with value $1 - \frac{k - 1}{k^{k / (k - 1)}}$. -/
theorem isLeast_one_sub_add_pow {k : ℕ} (hk : 2 ≤ k) :
    IsLeast ((fun t : ℝ ↦ 1 - t + t ^ k) '' Set.Icc 0 1)
      (1 - ((k : ℝ) - 1) / (k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
  set x : ℝ := (k : ℝ)
  have hx_ge_two : (2 : ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast hk
  have hx_gt_one : (1 : ℝ) < x := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_pos : (0 : ℝ) < x - 1 := by linarith
  have hx1_ne : x - 1 ≠ 0 := hx1_pos.ne'
  set t₀ : ℝ := x ^ (-(1 : ℝ) / (x - 1))
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.rpow_nonneg hx_pos.le _, Real.rpow_le_one_of_one_le_of_nonpos hx_gt_one.le ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hx1_pos.le
  have hval_t₀ :
      1 - t₀ + t₀ ^ k = 1 - (x - 1) / x ^ (x / (x - 1)) := by
    have hexp1 : -(1 : ℝ) / (x - 1) = 1 - x / (x - 1) := by
      field_simp
      ring
    have ht₀_eq : t₀ = x / x ^ (x / (x - 1)) := by
      rw [show t₀ = x ^ (-(1 : ℝ) / (x - 1)) from rfl, hexp1,
        Real.rpow_sub hx_pos 1 (x / (x - 1)), Real.rpow_one]
    have ht₀_pow : t₀ ^ k = 1 / x ^ (x / (x - 1)) := by
      rw [← Real.rpow_natCast t₀ k]
      change (x ^ (-(1 : ℝ) / (x - 1))) ^ x = 1 / x ^ (x / (x - 1))
      rw [← Real.rpow_mul hx_pos.le]
      have hexp2 : (-(1 : ℝ) / (x - 1)) * x = 0 - x / (x - 1) := by
        field_simp
        ring
      rw [hexp2, Real.rpow_sub hx_pos 0 (x / (x - 1)), Real.rpow_zero]
    rw [ht₀_pow, ht₀_eq]
    ring
  refine ⟨⟨t₀, ht₀_mem, hval_t₀⟩, ?_⟩
  rintro y ⟨t, ht_mem, rfl⟩
  have ht0 : 0 ≤ t := ht_mem.1
  have hpq : Real.HolderConjugate x (x / (x - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hx_gt_one, ?_⟩
    field_simp
    ring
  have hyoung := Real.young_inequality_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hx_pos.le (1 / x)) ht0)
    (Real.rpow_nonneg hx_pos.le (-1 / x)) hpq
  have hprod : (x ^ (1 / x) * t) * x ^ (-1 / x) = t := by
    have hexp0 : 1 / x + -1 / x = 0 := by ring
    calc
      (x ^ (1 / x) * t) * x ^ (-1 / x)
        = (x ^ (1 / x) * x ^ (-1 / x)) * t := by ring
      _ = x ^ (1 / x + -1 / x) * t := by rw [← Real.rpow_add hx_pos]
      _ = t := by rw [hexp0, Real.rpow_zero, one_mul]
  have hterm1 : (x ^ (1 / x) * t) ^ x / x = t ^ k := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) ht0, ← Real.rpow_mul hx_pos.le,
      one_div_mul_cancel hx_ne, Real.rpow_one, Real.rpow_natCast t k,
      mul_div_cancel_left₀ _ hx_ne]
  have hterm2 :
      (x ^ (-1 / x)) ^ (x / (x - 1)) / (x / (x - 1)) =
        (x - 1) / x ^ (x / (x - 1)) := by
    rw [← Real.rpow_mul hx_pos.le]
    have hexp3 : (-1 / x) * (x / (x - 1)) = -(1 : ℝ) / (x - 1) := by
      field_simp
    have hexp4 : -(1 : ℝ) / (x - 1) = 1 - x / (x - 1) := by
      field_simp
      ring
    rw [hexp3, hexp4, Real.rpow_sub hx_pos 1 (x / (x - 1)), Real.rpow_one]
    field_simp
  rw [hprod, hterm1, hterm2] at hyoung
  linarith

/-- Closed-form minimum of $t \mapsto 1 - t + t^k$ on $[0, 1]$ for $k \ge 2$:
$\inf_{t \in [0, 1]} (1 - t + t^k) = 1 - \frac{k - 1}{k^{k / (k - 1)}}$. -/
theorem min_one_sub_add_pow_eq {k : ℕ} (hk : 2 ≤ k) :
    sInf ((fun t : ℝ ↦ 1 - t + t ^ k) '' Set.Icc 0 1) =
      1 - ((k : ℝ) - 1) / (k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
  (isLeast_one_sub_add_pow hk).csInf_eq

/-- For $k = 1$, $1 - t + t^1 = 1$ identically, so the infimum over $[0, 1]$ is $1$. -/
theorem sInf_one_sub_add_pow_one :
    sInf ((fun t : ℝ ↦ 1 - t + t ^ 1) '' Set.Icc 0 1) = 1 := by
  have himg : ((fun t : ℝ ↦ 1 - t + t ^ 1) '' Set.Icc 0 1) = {1} := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, pow_one, sub_add_cancel, exists_and_right,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩
  rw [himg, csInf_singleton]

/-- Infimum form of the committee bound: for any finite nonempty electorate $V$, finite candidate
set $C$, preference profile `pref : V → LinearOrder C`, and $k \in \mathbb{N}$, there exists a
committee $S \subseteq C$ of size at most $k$ such that every candidate $a \in C$ has beat
fraction at most $\inf_{t \in [0, 1]} (1 - t + t^k)$. -/
theorem exists_committee_card_le_sInf_bound {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) (k : ℕ) :
    ∃ S : Finset C, S.card ≤ k ∧
      ∀ a : C, committeeBeatFrac pref a S ≤ sInf ((fun t : ℝ ↦ 1 - t + t ^ k) '' Set.Icc 0 1) := by
  have hcont : Continuous (fun t : ℝ ↦ 1 - t + t ^ k) := by fun_prop
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont.continuousOn
  have hleast : IsLeast ((fun t : ℝ ↦ 1 - t + t ^ k) '' Set.Icc 0 1) (1 - t₀ + t₀ ^ k) :=
    ⟨⟨t₀, ht₀_mem, rfl⟩, fun _ ⟨t, ht, hy⟩ ↦ hy ▸ ht₀_min ht⟩
  rw [hleast.csInf_eq]
  exact exists_committee_card_le_one_sub_add_pow pref k ht₀_mem.1 ht₀_mem.2

/-- Closed-form committee bound (`thm:five-specific`): for any finite nonempty electorate $V$,
finite candidate set $C$, preference profile `pref : V → LinearOrder C`, and $k \ge 2$, there
exists a committee $S \subseteq C$ of size at most $k$ such that for all candidates $a \in C$,
$\mathrm{committeeBeatFrac}(\mathrm{pref}, a, S) \le 1 - \frac{k - 1}{k^{k / (k - 1)}}$. -/
theorem exists_committee_card_le_min_bound {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Finset C, S.card ≤ k ∧
      ∀ a : C, committeeBeatFrac pref a S ≤
        1 - ((k : ℝ) - 1) / (k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
  rw [← min_one_sub_add_pow_eq hk]
  exact exists_committee_card_le_sInf_bound pref k

/-- Numerical threshold check at $k = 5$ (Section 2, `main.tex`, line 371):
$1 - \frac{4}{5^{5 / 4}} < \frac{1}{2}$. -/
theorem one_sub_four_div_five_rpow_lt_half :
    1 - (4 : ℝ) / (5 : ℝ) ^ ((5 : ℝ) / 4) < 1 / 2 := by
  have hpow_lt : (5 : ℝ) ^ ((5 : ℝ) / 4) < 8 := by
    have h4_pos : (0 : ℝ) < 4 := by norm_num
    have hpow4 : ((5 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℝ) < (8 : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) h4_pos).mp hpow4
  have hdiv : (1 / 2 : ℝ) < 4 / (5 : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith
  linarith

/-- Main theorem (`thm:five`): in every finite nonempty election, there exists a Condorcet
winning set of size at most $5$. -/
theorem exists_condorcetWinningSet_card_le_five {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) :
    ∃ S : Finset C, S.card ≤ 5 ∧ IsCondorcetWinningSet pref S := by
  obtain ⟨S, hcard, hbound⟩ := exists_committee_card_le_min_bound pref (k := 5) (by decide)
  refine ⟨S, hcard, isCondorcetWinningSet_iff.mpr fun a ↦ (hbound a).trans_lt ?_⟩
  have h54 : (5 : ℝ) - 1 = 4 := by norm_num
  simpa [show ((5 : ℕ) : ℝ) = 5 by norm_num, h54] using one_sub_four_div_five_rpow_lt_half

/-- Lower bound for the $\Theta((\log k)/k)$ asymptotic remark (Section 3, `main.tex`, line 393):
for every $k \ge 2$, $\frac{\log k}{2 k} \le 1 - \frac{k - 1}{k^{k / (k - 1)}}$. -/
theorem one_sub_add_pow_min_ge_log_div {k : ℕ} (hk : 2 ≤ k) :
    Real.log k / (2 * k) ≤ 1 - ((k : ℝ) - 1) / (k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
  set x : ℝ := (k : ℝ)
  have hx2 : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1_pos : (0 : ℝ) < x - 1 := by linarith
  set u : ℝ := Real.log x / (x - 1)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have hu_pos : 0 < u := div_pos hlog_pos hx1_pos
  have hu_le1 : u ≤ 1 := (div_le_one hx1_pos).mpr hlog_le
  have hexp_pow : x ^ (x / (x - 1)) = x * Real.exp u := by
    rw [show x / (x - 1) = 1 + (x - 1)⁻¹ by field_simp [hx1_pos.ne']; ring,
      Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x),
      ← div_eq_inv_mul]
  have hid :
      1 - (x - 1) / x ^ (x / (x - 1)) =
        (1 - Real.exp (-u)) + Real.exp (-u) / x := by
    rw [hexp_pow, Real.exp_neg]
    field_simp [hx_pos.ne', (Real.exp_pos u).ne']
    ring
  have hsum_le : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  have hpoly_pos : 0 < 1 + u + u ^ 2 / 2 := by positivity
  have hexp_ub : Real.exp (-u) ≤ 1 - u / 2 := by
    have hinv : Real.exp (-u) ≤ 1 / (1 + u + u ^ 2 / 2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hpoly_pos hsum_le
    have halg : 1 / (1 + u + u ^ 2 / 2) ≤ 1 - u / 2 := by
      rw [div_le_iff₀ hpoly_pos]
      have hdiff : (1 - u / 2) * (1 + u + u ^ 2 / 2) - 1 = (u / 4) * (2 - u ^ 2) := by ring
      have hsq : u ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact hinv.trans halg
  have hdiv_ge : Real.log x / (2 * x) ≤ u / 2 := by
    dsimp only [u]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (x - 1) * 2 ≤ 2 * x := by linarith
    exact mul_le_mul_of_nonneg_left hmul hlog_pos.le
  have hexp_nn : 0 ≤ Real.exp (-u) / x := div_nonneg (Real.exp_pos (-u)).le hx_pos.le
  rw [hid]
  linarith

/-- Upper bound for the $\Theta((\log k)/k)$ asymptotic remark (Section 3, `main.tex`, line 393):
for every $k \ge 2$, $1 - \frac{k - 1}{k^{k / (k - 1)}} \le \frac{2 \log k + 1}{k}$. -/
theorem one_sub_add_pow_min_le_log_div {k : ℕ} (hk : 2 ≤ k) :
    1 - ((k : ℝ) - 1) / (k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) ≤ (2 * Real.log k + 1) / k := by
  set x : ℝ := (k : ℝ)
  have hx2 : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1_pos : (0 : ℝ) < x - 1 := by linarith
  set u : ℝ := Real.log x / (x - 1)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hexp_pow : x ^ (x / (x - 1)) = x * Real.exp u := by
    rw [show x / (x - 1) = 1 + (x - 1)⁻¹ by field_simp [hx1_pos.ne']; ring,
      Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x),
      ← div_eq_inv_mul]
  have hid :
      1 - (x - 1) / x ^ (x / (x - 1)) =
        (1 - Real.exp (-u)) + Real.exp (-u) / x := by
    rw [hexp_pow, Real.exp_neg]
    field_simp [hx_pos.ne', (Real.exp_pos u).ne']
    ring
  have h1 : 1 - Real.exp (-u) ≤ u := by
    linarith [Real.one_sub_le_exp_neg u]
  have hu_pos : 0 ≤ u := div_nonneg hlog_pos.le hx1_pos.le
  have h2 : Real.exp (-u) / x ≤ 1 / x := by
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos)
    exact div_le_div_of_nonneg_right hle1 hx_pos.le
  have hu_le : u ≤ 2 * Real.log x / x := by
    dsimp only [u]
    rw [div_le_div_iff₀ hx1_pos hx_pos]
    have hmul : x ≤ 2 * (x - 1) := by linarith
    nlinarith
  rw [hid]
  linarith [show 2 * Real.log x / x + 1 / x = (2 * Real.log x + 1) / x by ring]

end MainTheorems

end Papers.arxiv_2606_14666
