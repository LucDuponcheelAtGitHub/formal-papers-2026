module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Probability.EmpiricalProcess.Chaining

/-!
# $\varepsilon$-Nets, Covering Numbers, Metric Entropy, and Dudley's Entropy Integral

Formalization of external $\varepsilon$-nets, separated sets, covering numbers (bridged to
`Metric.externalCoveringNumber`), metric entropy, square-root metric entropy, and the two-level
Dudley entropy integral from `arXiv:2602.02285v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02285.IsENet`, `Papers.arxiv_2602_02285.IsSeparated`,
  `Papers.arxiv_2602_02285.isENet_of_maximal`,
  `Papers.arxiv_2602_02285.isENet_of_maximal_separated`: $\varepsilon$-nets,
  $\varepsilon$-separated finite subsets, and maximal separated net existence.
- `Papers.arxiv_2602_02285.coveringNumber`,
  `Papers.arxiv_2602_02285.coveringNumber_eq_externalCoveringNumber`,
  `Papers.arxiv_2602_02285.coveringNumber_lt_top_of_totallyBounded`,
  `Papers.arxiv_2602_02285.exists_isENet_card_eq`: external covering numbers in `WithTop ℕ`,
  equivalence with `Metric.externalCoveringNumber`, finiteness on totally bounded sets, and minimum
  net attainment.
- `Papers.arxiv_2602_02285.metricEntropy`, `Papers.arxiv_2602_02285.sqrtEntropy`,
  `Papers.arxiv_2602_02285.entropyIntegralENNReal`,
  `Papers.arxiv_2602_02285.entropyIntegral`: metric entropy, square-root metric entropy, and the
  two-level Dudley entropy integral.

## Source correspondence

Corresponds to `main/pathway.tex` and
`app/docs.tex`:
- `\label{sec:dudley}`: `IsENet`, `coveringNumber`, `metricEntropy`, `sqrtEntropy`,
  `entropyIntegralENNReal`, `entropyIntegral`.
- `\label{tab:list}`: `coveringNumber_lt_top_of_totallyBounded`, `isENet_of_maximal`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2602_02285

/-! ### 1. $\varepsilon$-Nets, Separated Sets, Covering Numbers, and Metric Entropy -/

/-- A finite set $t$ in a pseudometric space $A$ is an $\varepsilon$-net of $s \subseteq A$ if the
closed balls of radius $\varepsilon$ centered at points of $t$ cover $s$. -/
@[expose] def IsENet {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ) (s : Set A) :
    Prop :=
  s ⊆ ⋃ x ∈ t, Metric.closedBall x eps

/-- Definitional expansion of `IsENet`. -/
@[grind =] theorem isENet_def {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ)
    (s : Set A) : IsENet t eps s ↔ s ⊆ ⋃ x ∈ t, Metric.closedBall x eps := Iff.rfl

/-- Pointwise characterization of `IsENet`: every point $y \in s$ lies within distance
$\varepsilon$ of some element $x \in t$. -/
theorem isENet_iff {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps : ℝ} {s : Set A} :
    IsENet t eps s ↔ ∀ y ∈ s, ∃ x ∈ t, dist y x ≤ eps := by
  simp only [IsENet, Set.subset_def, Set.mem_iUnion, Metric.mem_closedBall, exists_prop]

/-- The empty finset is an $\varepsilon$-net of the empty set for any $\varepsilon$. -/
@[simp] theorem isENet_empty {A : Type*} [PseudoMetricSpace A] (eps : ℝ) :
    IsENet (∅ : Finset A) eps (∅ : Set A) :=
  Set.empty_subset _

/-- Monotonicity of `IsENet` in the radius $\varepsilon$. -/
theorem IsENet.mono_eps {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps₁ eps₂ : ℝ}
    {s : Set A} (h : IsENet t eps₁ s) (hle : eps₁ ≤ eps₂) : IsENet t eps₂ s := by
  rw [isENet_iff] at h ⊢
  intro y hy
  rcases h y hy with ⟨x, hx, hdist⟩
  exact ⟨x, hx, hdist.trans hle⟩

/-- Restriction of an $\varepsilon$-net to a subset $s₁ \subseteq s₂$. -/
theorem IsENet.mono_set {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps : ℝ}
    {s₁ s₂ : Set A} (h : IsENet t eps s₂) (hsub : s₁ ⊆ s₂) : IsENet t eps s₁ :=
  hsub.trans h

/-- Any $\varepsilon$-net of a nonempty set is nonempty. -/
theorem IsENet.nonempty {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps : ℝ} {s : Set A}
    (h : IsENet t eps s) (hs : s.Nonempty) : t.Nonempty := by
  rcases hs with ⟨y, hy⟩
  rcases isENet_iff.mp h y hy with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

/-- A finite set $t$ in a pseudometric space $A$ is $\varepsilon$-separated if distinct points of
$t$ have distance strictly greater than $\varepsilon$. -/
@[expose] def IsSeparated {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ) : Prop :=
  (t : Set A).Pairwise fun x y ↦ eps < dist x y

/-- Definitional expansion of `IsSeparated`. -/
@[simp, grind =] theorem isSeparated_def {A : Type*} [PseudoMetricSpace A] (t : Finset A)
    (eps : ℝ) : IsSeparated t eps ↔ (t : Set A).Pairwise fun x y ↦ eps < dist x y := Iff.rfl

/-- Pointwise maximal-separation criterion for an $\varepsilon$-net: if $\varepsilon \ge 0$ and
every $y \in s \setminus t$ lies within distance $\varepsilon$ of some point of $t$, then $t$ is an
$\varepsilon$-net of $s$. -/
theorem isENet_of_maximal_separated {A : Type*} [PseudoMetricSpace A] {s : Set A} {eps : ℝ}
    {t : Finset A} (heps : 0 ≤ eps) (hmax : ∀ y ∈ s, y ∉ t → ∃ x ∈ t, dist y x ≤ eps) :
    IsENet t eps s := by
  rw [isENet_iff]
  intro y hy
  by_cases hyt : y ∈ t
  · exact ⟨y, hyt, by simpa [dist_self] using heps⟩
  · exact hmax y hy hyt

/-- Any maximal $\varepsilon$-separated finite subset $t \subseteq s$ (with $\varepsilon \ge 0$) is
an $\varepsilon$-net of $s$. -/
theorem isENet_of_maximal {A : Type*} [PseudoMetricSpace A] {s : Set A} {eps : ℝ} {t : Finset A}
    (heps : 0 ≤ eps) (ht_sub : (t : Set A) ⊆ s) (hsep : IsSeparated t eps)
    (hmax : ∀ t' : Finset A, (t' : Set A) ⊆ s → IsSeparated t' eps → t ⊆ t' → t' = t) :
    IsENet t eps s := by
  classical
  refine isENet_of_maximal_separated heps fun y hy hyt ↦ ?_
  by_contra! hfar
  have hsub' : ((insert y t : Finset A) : Set A) ⊆ s := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hy ht_sub
  have hsep' : IsSeparated (insert y t) eps := by
    rw [isSeparated_def, Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hsep, fun x hx _ ↦ ⟨hfar x hx, by simpa [dist_comm] using hfar x hx⟩⟩
  have heq := hmax (insert y t) hsub' hsep' (Finset.subset_insert y t)
  have hmem : y ∈ t := heq ▸ Finset.mem_insert_self y t
  exact hyt hmem

/-- The external $\varepsilon$-covering number $N(\varepsilon, s, d)$ of $s \subseteq A$, defined as
the minimum cardinality in `WithTop ℕ` of a finite $\varepsilon$-net of $s$. -/
@[expose] noncomputable def coveringNumber {A : Type*} [PseudoMetricSpace A] (eps : ℝ)
    (s : Set A) : WithTop ℕ :=
  sInf {n : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = n}

/-- Definitional expansion of `coveringNumber`. -/
@[grind =] theorem coveringNumber_def {A : Type*} [PseudoMetricSpace A] (eps : ℝ)
    (s : Set A) :
    coveringNumber eps s =
      sInf {n : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = n} := rfl

/-- Any finite $\varepsilon$-net $t$ of $s$ upper-bounds `coveringNumber eps s`. -/
theorem coveringNumber_le_card {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps : ℝ}
    {s : Set A} (ht : IsENet t eps s) : coveringNumber eps s ≤ (t.card : WithTop ℕ) :=
  csInf_le (OrderBot.bddBelow _) ⟨t, ht, rfl⟩

/-- The covering number of the empty set is $0$. -/
@[simp] theorem coveringNumber_empty {A : Type*} [PseudoMetricSpace A] (eps : ℝ) :
    coveringNumber eps (∅ : Set A) = 0 :=
  le_antisymm (by simpa using coveringNumber_le_card (isENet_empty (A := A) eps)) zero_le

/-- For a nonempty set $s$, the covering number is at least $1$. -/
theorem one_le_coveringNumber_of_nonempty {A : Type*} [PseudoMetricSpace A] {s : Set A}
    (hs : s.Nonempty) (eps : ℝ) : (1 : WithTop ℕ) ≤ coveringNumber eps s := by
  refine le_sInf fun n hn ↦ ?_
  rcases hn with ⟨t, ht, rfl⟩
  exact_mod_cast (ht.nonempty hs).card_pos

/-- Antitonicity of `coveringNumber` in the radius $\varepsilon$. -/
theorem coveringNumber_anti {A : Type*} [PseudoMetricSpace A] {eps₁ eps₂ : ℝ} (hle : eps₁ ≤ eps₂)
    (s : Set A) : coveringNumber eps₂ s ≤ coveringNumber eps₁ s := by
  refine sInf_le_sInf fun n hn ↦ ?_
  rcases hn with ⟨t, ht, rfl⟩
  exact ⟨t, ht.mono_eps hle, rfl⟩

/-- Monotonicity of external `coveringNumber` with respect to set inclusion $s₁ \subseteq s₂$. -/
theorem coveringNumber_subset {A : Type*} [PseudoMetricSpace A] (eps : ℝ) {s₁ s₂ : Set A}
    (hsub : s₁ ⊆ s₂) : coveringNumber eps s₁ ≤ coveringNumber eps s₂ := by
  refine sInf_le_sInf fun n hn ↦ ?_
  rcases hn with ⟨t, ht, rfl⟩
  exact ⟨t, ht.mono_set hsub, rfl⟩

/-- For $\varepsilon \ge 0$, `coveringNumber eps s` agrees with Mathlib's canonical
`Metric.externalCoveringNumber (Real.toNNReal eps) s`. -/
theorem coveringNumber_eq_externalCoveringNumber {A : Type*} [PseudoMetricSpace A]
    {eps : ℝ} (heps : 0 ≤ eps) (s : Set A) :
    coveringNumber eps s = Metric.externalCoveringNumber (Real.toNNReal eps) s := by
  refine le_antisymm ?_ ?_
  · rw [Metric.externalCoveringNumber]
    refine le_iInf₂ fun C hC ↦ ?_
    by_cases hC_fin : C.Finite
    · let t : Finset A := hC_fin.toFinset
      have ht : IsENet t eps s := by
        have hcov := Metric.isCover_iff_subset_iUnion_closedBall.mp hC
        rw [Real.coe_toNNReal eps heps] at hcov
        intro y hy
        rcases Set.mem_iUnion₂.mp (hcov hy) with ⟨x, hx, hyx⟩
        exact Set.mem_iUnion₂.mpr ⟨x, hC_fin.mem_toFinset.mpr hx, hyx⟩
      exact (coveringNumber_le_card ht).trans_eq hC_fin.encard_eq_coe_toFinset_card.symm
    · rw [Set.Infinite.encard_eq hC_fin]
      exact le_top
  · rw [coveringNumber_def]
    refine le_sInf fun n hn ↦ ?_
    rcases hn with ⟨t, ht, rfl⟩
    have hcov : Metric.IsCover (Real.toNNReal eps) s (t : Set A) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal eps heps]
      exact ht
    exact (Metric.IsCover.externalCoveringNumber_le_encard hcov).trans_eq
      (Set.encard_coe_eq_coe_finsetCard t)

/-- Every totally bounded subset $s$ has finite $\varepsilon$-covering number for all
$\varepsilon > 0$. -/
theorem coveringNumber_lt_top_of_totallyBounded {A : Type*} [PseudoMetricSpace A] {s : Set A}
    {eps : ℝ} (heps : 0 < eps) (hs : TotallyBounded s) :
    coveringNumber eps s < ⊤ := by
  classical
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.mp hs eps heps
  let tf : Finset A := htf.toFinset
  have hnet : IsENet tf eps s := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (hcov hy) with ⟨x, hx, hyx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, htf.mem_toFinset.mpr hx, Metric.ball_subset_closedBall hyx⟩
  exact (coveringNumber_le_card hnet).trans_lt (WithTop.coe_lt_top tf.card)

/-- When `coveringNumber eps s < ⊤`, there exists a finite $\varepsilon$-net $t$ of $s$ achieving
the exact covering number `(t.card : WithTop ℕ) = coveringNumber eps s`. -/
theorem exists_isENet_card_eq {A : Type*} [PseudoMetricSpace A] {eps : ℝ} {s : Set A}
    (hfin : coveringNumber eps s < ⊤) :
    ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = coveringNumber eps s := by
  have hne : {k : ℕ | ∃ t : Finset A, IsENet t eps s ∧ t.card = k}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hempty : {n : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = n} =
        ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht _
      have hmem : t.card ∈ {k : ℕ | ∃ t' : Finset A, IsENet t' eps s ∧ t'.card = k} :=
        ⟨t, ht, rfl⟩
      rw [h] at hmem
      exact hmem
    rw [coveringNumber_def, hempty, sInf_empty] at hfin
    exact lt_irrefl ⊤ hfin
  obtain ⟨t₀, ht₀, hcard₀⟩ := Nat.sInf_mem hne
  refine ⟨t₀, ht₀, ?_⟩
  rw [hcard₀]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun n hn ↦ ?_
    rcases hn with ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨t, ht, rfl⟩)
  · rw [← hcard₀]
    exact coveringNumber_le_card ht₀

/-- Metric entropy $\log N(\varepsilon, s, d)$ of $s \subseteq A$ at scale $\varepsilon$, returning
$0$ when the covering number is $\top$ or at most $1$. -/
@[expose] noncomputable def metricEntropy {A : Type*} [PseudoMetricSpace A] (eps : ℝ)
    (s : Set A) : ℝ :=
  match coveringNumber eps s with
  | ⊤ => 0
  | (n : ℕ) => if n ≤ 1 then 0 else Real.log n

/-- Definitional expansion of `metricEntropy`. -/
@[simp, grind =] theorem metricEntropy_def {A : Type*} [PseudoMetricSpace A] (eps : ℝ)
    (s : Set A) :
    metricEntropy eps s =
      match coveringNumber eps s with
      | ⊤ => 0
      | (n : ℕ) => if n ≤ 1 then 0 else Real.log n := rfl

private lemma log_natCast_mono {m n : ℕ} (hmn : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simpa using Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

/-- When `coveringNumber eps s = (n : ℕ)`, `metricEntropy eps s` equals `Real.log n`. -/
theorem metricEntropy_eq_log_of_coe {A : Type*} [PseudoMetricSpace A] {eps : ℝ} {s : Set A}
    {n : ℕ} (h : coveringNumber eps s = (n : ℕ)) :
    metricEntropy eps s = Real.log n := by
  simp only [metricEntropy, h]
  split_ifs with hn
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp
  · rfl

/-- Nonnegativity of `metricEntropy`. -/
theorem metricEntropy_nonneg {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) :
    0 ≤ metricEntropy eps s := by
  rcases eq_top_or_lt_top (coveringNumber eps s) with htop | hlt
  · rw [metricEntropy_def, htop]
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    rw [metricEntropy_eq_log_of_coe hn.symm]
    simpa using log_natCast_mono (Nat.zero_le n)

/-- Antitonicity of `metricEntropy` in the scale $\varepsilon$ whenever the finer covering number is
finite. -/
theorem metricEntropy_anti_of_lt_top {A : Type*} [PseudoMetricSpace A] {eps₁ eps₂ : ℝ} {s : Set A}
    (hle : eps₁ ≤ eps₂) (hfin : coveringNumber eps₁ s < ⊤) :
    metricEntropy eps₂ s ≤ metricEntropy eps₁ s := by
  have hle_cov := coveringNumber_anti hle s
  have hfin₂ : coveringNumber eps₂ s < ⊤ := hle_cov.trans_lt hfin
  obtain ⟨n₁, hn₁⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  obtain ⟨n₂, hn₂⟩ := WithTop.ne_top_iff_exists.mp hfin₂.ne
  rw [metricEntropy_eq_log_of_coe hn₁.symm, metricEntropy_eq_log_of_coe hn₂.symm]
  rw [← hn₁, ← hn₂] at hle_cov
  exact log_natCast_mono (WithTop.coe_le_coe.mp hle_cov)

/-- Antitonicity of `metricEntropy` on $(0, \infty)$ for a totally bounded set $s$. -/
theorem metricEntropy_anti {A : Type*} [PseudoMetricSpace A] {s : Set A} (hs : TotallyBounded s)
    {eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁) (hle : eps₁ ≤ eps₂) :
    metricEntropy eps₂ s ≤ metricEntropy eps₁ s :=
  metricEntropy_anti_of_lt_top hle (coveringNumber_lt_top_of_totallyBounded heps₁ hs)

/-- Square-root metric entropy $\sqrt{\log N(\varepsilon, s, d)}$. -/
@[expose] noncomputable def sqrtEntropy {A : Type*} [PseudoMetricSpace A] (eps : ℝ)
    (s : Set A) : ℝ :=
  Real.sqrt (metricEntropy eps s)

/-- Definitional expansion of `sqrtEntropy`. -/
@[simp, grind =] theorem sqrtEntropy_def {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) :
    sqrtEntropy eps s = Real.sqrt (metricEntropy eps s) := rfl

/-- Nonnegativity of `sqrtEntropy`. -/
theorem sqrtEntropy_nonneg {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) :
    0 ≤ sqrtEntropy eps s :=
  Real.sqrt_nonneg _

/-- Antitonicity of `sqrtEntropy` in $\varepsilon$ when the finer covering number is finite. -/
theorem sqrtEntropy_anti_of_lt_top {A : Type*} [PseudoMetricSpace A] {eps₁ eps₂ : ℝ} {s : Set A}
    (hle : eps₁ ≤ eps₂) (hfin : coveringNumber eps₁ s < ⊤) :
    sqrtEntropy eps₂ s ≤ sqrtEntropy eps₁ s :=
  Real.sqrt_le_sqrt (metricEntropy_anti_of_lt_top hle hfin)

/-- Antitonicity of `sqrtEntropy` on $(0, \infty)$ for a totally bounded set $s$. -/
theorem sqrtEntropy_anti {A : Type*} [PseudoMetricSpace A] {s : Set A} (hs : TotallyBounded s)
    {eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁) (hle : eps₁ ≤ eps₂) :
    sqrtEntropy eps₂ s ≤ sqrtEntropy eps₁ s :=
  Real.sqrt_le_sqrt (metricEntropy_anti hs heps₁ hle)

/-- When `(m : WithTop ℕ) ≤ coveringNumber eps s < ⊤`, $\sqrt{\log m} \le \mathrm{sqrtEntropy}$. -/
theorem sqrt_log_le_sqrtEntropy_of_le_coveringNumber {A : Type*} [PseudoMetricSpace A] {eps : ℝ}
    {s : Set A} {m : ℕ} (hm : (m : WithTop ℕ) ≤ coveringNumber eps s)
    (hfin : coveringNumber eps s < ⊤) :
    Real.sqrt (Real.log m) ≤ sqrtEntropy eps s := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  rw [sqrtEntropy_def, metricEntropy_eq_log_of_coe hn.symm]
  rw [← hn] at hm
  exact Real.sqrt_le_sqrt (log_natCast_mono (WithTop.coe_le_coe.mp hm))

/-- Extended nonnegative real Dudley entropy integral
$\int_{(0, D]} \sqrt{\log N(\varepsilon, s, d)}\,d\varepsilon$ valued in `ℝ≥0∞`. -/
@[expose] noncomputable def entropyIntegralENNReal {A : Type*} [PseudoMetricSpace A] (s : Set A)
    (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ eps in Set.Ioc 0 D, ENNReal.ofReal (sqrtEntropy eps s)

/-- Definitional expansion of `entropyIntegralENNReal`. -/
@[simp, grind =] theorem entropyIntegralENNReal_def {A : Type*} [PseudoMetricSpace A] (s : Set A)
    (D : ℝ) :
    entropyIntegralENNReal s D =
      ∫⁻ eps in Set.Ioc 0 D, ENNReal.ofReal (sqrtEntropy eps s) := rfl

/-- Real-valued Dudley entropy integral, obtained via `ENNReal.toReal` from
`entropyIntegralENNReal`. -/
@[expose] noncomputable def entropyIntegral {A : Type*} [PseudoMetricSpace A] (s : Set A)
    (D : ℝ) : ℝ :=
  (entropyIntegralENNReal s D).toReal

/-- Definitional expansion of `entropyIntegral`. -/
@[simp, grind =] theorem entropyIntegral_def {A : Type*} [PseudoMetricSpace A] (s : Set A)
    (D : ℝ) : entropyIntegral s D = (entropyIntegralENNReal s D).toReal := rfl

/-- Nonnegativity of `entropyIntegral`. -/
theorem entropyIntegral_nonneg {A : Type*} [PseudoMetricSpace A] (s : Set A) (D : ℝ) :
    0 ≤ entropyIntegral s D :=
  ENNReal.toReal_nonneg


end Papers.arxiv_2602_02285
