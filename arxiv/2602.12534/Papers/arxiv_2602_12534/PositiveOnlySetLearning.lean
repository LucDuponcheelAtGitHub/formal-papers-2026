module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.UnionOfIntervalsVC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Positive-Only PAC Learning of Unions of Intervals under Smoothness

Formalization of the positive-only set learning algorithms (`alg:piu` and `alg:unions`) and
repaired PAC learning guarantees (`thm:piu` and `thm:unionsOfIntervalsPAC`) from Section 3.1
(`subsec:PACLearningUnions`) and Appendix E.1 (`subsubsec:setLearningCorrectness`) of
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.12534».countIn`, `Papers.«arxiv-2602.12534».piuTimeHorizon`,
  `Papers.«arxiv-2602.12534».algPiuStep`, `Papers.«arxiv-2602.12534».algPiuPrefix`,
  `Papers.«arxiv-2602.12534».algPiu`, `Papers.«arxiv-2602.12534».measureReal_algPiu_symmDiff_le`
- `Papers.«arxiv-2602.12534».greedyUnionOfIntervals`,
  `Papers.«arxiv-2602.12534».mem_greedyUnionOfIntervals_of_mem_range`,
  `Papers.«arxiv-2602.12534».isUnionOfClosedIntervals_greedyUnionOfIntervals`,
  `Papers.«arxiv-2602.12534».isUnionOfIntervals_greedyUnionOfIntervals`,
  `Papers.«arxiv-2602.12534».measurableSet_greedyUnionOfIntervals`,
  `Papers.«arxiv-2602.12534».setLearningNumRemoved`,
  `Papers.«arxiv-2602.12534».setLearningSampleSize`,
  `Papers.«arxiv-2602.12534».measureReal_greedyUnionOfIntervals_symmDiff_le`,
  `Papers.«arxiv-2602.12534».measureReal_greedyUnionOfIntervals_symmDiff_le_of_sampleSize`

## Formalization notes

- In `alg:piu` (`main.tex:571`) and Appendix E.1 (`main.tex:1682`), $T = 1 / \varepsilon$ does not
  suffice under $(s, q)$-smoothness ($q > 1$); repaired to
  $T = \lceil 2 (2 / (\varepsilon s))^q \rceil$.
- In `alg:unions` (`main.tex:616,628–631`) and `thm:unionsOfIntervalsPAC` (`main.tex:598`),
  $r = (k - 1) / \varepsilon$ (yielding $\le (k - 1)/\varepsilon + 1$ intervals) fails for
  $k = 2, s = 1/2, q = 10, \varepsilon = 1/5, \delta = 1/10$ (see
  `Papers/arxiv-2602.12534/PositiveOnlyCounterexamples.lean`); repaired to
  $r = \lceil 2 (k - 1) (2 / (\varepsilon s))^q \rceil$, and the interval endpoint typo
  $y^{(j_{\ell+1})}$ is fixed to $y^{(j_\ell + 1)}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 3: Repaired Iterative Pessimistic ERM (`alg:piu` and `thm:piu`) -/

section IterativePessimisticERM

private lemma measureReal_sdiff_of_subset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A B : Set α} (hAB : A ⊆ B) (hAm : MeasurableSet A) :
    μ.real (B \ A) = μ.real B - μ.real A := by
  have h := measureReal_union (μ := μ) (s₁ := B \ A) (s₂ := A)
    Set.disjoint_sdiff_left hAm (measure_ne_top μ _) (measure_ne_top μ _)
  rw [Set.sdiff_union_of_subset hAB] at h; linarith

private lemma abs_empirical_sub_measureReal_le_empiricalSupDiscrepancy {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) {C : Set α}
    (hC : C ∈ 𝒞) :
    |empiricalExpectation x (C.indicator (1 : α → ℝ)) - μ.real C| ≤
      empiricalSupDiscrepancy μ (indicatorClass 𝒞) x := by
  have hbdd : BddAbove
      ((fun f ↦ |empiricalExpectation x f - ∫ z, f z ∂μ|) '' indicatorClass 𝒞) := by
    refine ⟨2, ?_⟩; rintro _ ⟨f, hf, rfl⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (abs_empiricalExpectation_sub_integral_le_of_osc μ ((integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z)))
      (fun a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) x).trans one_le_two
  simpa only [integral_indicator_one (hmeas C hC), Measure.real_def] using
    abs_sub_le_empiricalSupDiscrepancy hbdd (indicator_mem_indicatorClass hC)

private lemma mul_log_two_mul_add_one_add_le {A B c : ℝ} (hA : 1 ≤ A) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (hn_ge : (2 / c) * (A * Real.log (6 * A / c + 1) + B) ≤ (n : ℝ)) :
    A * Real.log (2 * (n : ℝ) + 1) + B ≤ c * (n : ℝ) := by
  let K : ℝ := 6 * A / c + 1; have hK_pos : 0 < K := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.log (2 * (n : ℝ) + 1) ≤ Real.log K + c * (n : ℝ) / (2 * A) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)
      (by linarith : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ))
    have h2 : Real.log (3 * (n : ℝ)) = Real.log K + Real.log (3 * (n : ℝ) / K) := by
      rw [← Real.log_mul hK_pos.ne' (by positivity), mul_div_cancel₀ _ hK_pos.ne']
    have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * (n : ℝ) / K)
    have h4 : 3 * (n : ℝ) / K ≤ c * (n : ℝ) / (2 * A) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (lt_add_one _).le).trans_eq
        (by field_simp; ring)
    linarith
  have hA_ne : A ≠ 0 := (zero_lt_one.trans_le hA).ne'
  have hmul : A * Real.log (2 * (n : ℝ) + 1) ≤ A * Real.log K + c * (n : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by field_simp)
  have hbound : A * Real.log K + B ≤ c * (n : ℝ) / 2 :=
    (show A * Real.log K + B = (c / 2) * ((2 / c) * (A * Real.log K + B)) by field_simp).trans_le
      ((mul_le_mul_of_nonneg_left hn_ge (by positivity)).trans_eq (by ring))
  linarith

private lemma sum_fin_castSucc_sub_succ {T : ℕ} (a : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (a t.castSucc - a t.succ) = a 0 - a (Fin.last T) := by
  induction T with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hsucc (i : Fin k) : a i.castSucc.succ = a i.succ.castSucc := congrArg a (Fin.ext rfl)
      simp_rw [hsucc]; rw [ih (fun i : Fin (k + 1) ↦ a i.castSucc),
        show (Fin.last k).succ = Fin.last (k + 1) from Fin.ext rfl, Fin.castSucc_zero]; ring

/-- Number of sample coordinates `U j` lying in `A`. -/
def countIn {α : Type*} {m : ℕ} (U : Fin m → α) (A : Set α) : ℕ :=
  let _ := Classical.propDecidable; (Finset.univ.filter fun j : Fin m ↦ U j ∈ A).card

theorem countIn_def {α : Type*} {m : ℕ} (U : Fin m → α) (A : Set α) :
    let _ := Classical.propDecidable
    countIn U A = (Finset.univ.filter fun j : Fin m ↦ U j ∈ A).card := rfl

private lemma empiricalExpectation_indicator_eq_countIn {α : Type*} {m : ℕ}
    (U : Fin m → α) (A : Set α) :
    empiricalExpectation U (A.indicator (1 : α → ℝ)) = (m : ℝ)⁻¹ * (countIn U A : ℝ) := by
  classical
  rw [empiricalExpectation_def, Fintype.card_fin, countIn, Finset.card_filter, Nat.cast_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : U j ∈ A <;> simp [hj]

/-- Time horizon $T = \lceil 2 (2 / (\varepsilon s))^q \rceil = \Theta((\varepsilon s)^{-q})$ for
repaired `alg:piu` (replacing $T = 1/\varepsilon$ in `main.tex`). -/
def piuTimeHorizon (s q ε : ℝ) : ℕ := Nat.ceil (2 * (2 / (ε * s)) ^ q)

theorem piuTimeHorizon_def (s q ε : ℝ) :
    piuTimeHorizon s q ε = Nat.ceil (2 * (2 / (ε * s)) ^ q) := rfl

/-- One iteration of `alg:piu`: choose $H \in \mathcal{H}$ covering `Set.range P` minimizing
$|U \cap S \cap H|$. -/
def algPiuStep {α : Type*} {n m : ℕ} (ℋ : Set (Set α)) (P : Fin n → α) (S : Set α)
    (U : Fin m → α) : Set α :=
  let _ := Classical.propDecidable
  let valid : Set (Set α) := {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}
  if hne : valid.Nonempty then
    let cMin : ℕ := sInf ((fun H : Set α ↦ countIn U (H ∩ S)) '' valid)
    WellOrderingRel.isWellOrder.wf.min {H ∈ valid | countIn U (H ∩ S) = cMin}
      (Nat.sInf_mem (hne.image fun H : Set α ↦ countIn U (H ∩ S)))
  else Set.univ

/-- Prefix state $S_t = \bigcap_{i < t} H_i$ after $t \le T$ iterations of `alg:piu`. -/
def algPiuPrefix {α : Type*} {n m : ℕ} (ℋ : Set (Set α)) (P : Fin n → α)
    {T : ℕ} (Ubatches : Fin T → Fin m → α) : (t : ℕ) → t ≤ T → Set α
  | 0, _ => Set.univ
  | t + 1, ht =>
      let S := algPiuPrefix ℋ P Ubatches t (Nat.le_of_succ_le ht)
      S ∩ algPiuStep ℋ P S (Ubatches ⟨t, ht⟩)

/-- Repaired `alg:piu` (Iterative Pessimistic ERM): returns $S_T = \bigcap_{t < T} H_t$. -/
def algPiu {α : Type*} {n m : ℕ} (T : ℕ) (ℋ : Set (Set α)) (P : Fin n → α)
    (Ubatches : Fin T → Fin m → α) : Set α :=
  algPiuPrefix ℋ P Ubatches T le_rfl

theorem algPiuStep_def {α : Type*} {n m : ℕ} (ℋ : Set (Set α)) (P : Fin n → α) (S : Set α)
    (U : Fin m → α) :
    algPiuStep ℋ P S U =
      let _ := Classical.propDecidable
      let valid : Set (Set α) := {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}
      if hne : valid.Nonempty then
        let cMin : ℕ := sInf ((fun H : Set α ↦ countIn U (H ∩ S)) '' valid)
        WellOrderingRel.isWellOrder.wf.min {H ∈ valid | countIn U (H ∩ S) = cMin}
          (Nat.sInf_mem (hne.image fun H : Set α ↦ countIn U (H ∩ S)))
      else Set.univ := rfl

@[simp]
theorem algPiuPrefix_zero {α : Type*} {n m T : ℕ} (ℋ : Set (Set α)) (P : Fin n → α)
    (Ubatches : Fin T → Fin m → α) (ht : 0 ≤ T) :
    algPiuPrefix ℋ P Ubatches 0 ht = Set.univ := rfl

@[simp]
theorem algPiuPrefix_succ {α : Type*} {n m T : ℕ} (ℋ : Set (Set α)) (P : Fin n → α)
    (Ubatches : Fin T → Fin m → α) (t : ℕ) (ht : t + 1 ≤ T) :
    algPiuPrefix ℋ P Ubatches (t + 1) ht =
      algPiuPrefix ℋ P Ubatches t (Nat.le_of_succ_le ht) ∩
        algPiuStep ℋ P (algPiuPrefix ℋ P Ubatches t (Nat.le_of_succ_le ht))
          (Ubatches ⟨t, ht⟩) := rfl

theorem algPiu_def {α : Type*} {n m : ℕ} (T : ℕ) (ℋ : Set (Set α)) (P : Fin n → α)
    (Ubatches : Fin T → Fin m → α) :
    algPiu T ℋ P Ubatches = algPiuPrefix ℋ P Ubatches T le_rfl := rfl

private lemma algPiuStep_of_nonempty {α : Type*} {n m : ℕ} (ℋ : Set (Set α)) (P : Fin n → α)
    (S : Set α) (U : Fin m → α) (hne : {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}.Nonempty) :
    algPiuStep ℋ P S U =
      WellOrderingRel.isWellOrder.wf.min
        {H ∈ {H ∈ ℋ | ∀ i : Fin n, P i ∈ H} |
          countIn U (H ∩ S) = sInf ((fun H : Set α ↦ countIn U (H ∩ S)) ''
            {H ∈ ℋ | ∀ i : Fin n, P i ∈ H})}
        (Nat.sInf_mem (hne.image fun H : Set α ↦ countIn U (H ∩ S))) := by simp [algPiuStep, hne]

private lemma algPiuStep_mem {α : Type*} {n m : ℕ} {ℋ : Set (Set α)} {P : Fin n → α}
    (S : Set α) (U : Fin m → α) (hne : {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}.Nonempty) :
    algPiuStep ℋ P S U ∈ ℋ ∧ (∀ i : Fin n, P i ∈ algPiuStep ℋ P S U) ∧
      ∀ H ∈ ℋ, (∀ i : Fin n, P i ∈ H) →
        countIn U (algPiuStep ℋ P S U ∩ S) ≤ countIn U (H ∩ S) := by
  rw [algPiuStep_of_nonempty ℋ P S U hne]
  let V := {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}
  let W := {H ∈ V | countIn U (H ∩ S) = sInf ((fun H : Set α ↦ countIn U (H ∩ S)) '' V)}
  have hw : W.Nonempty := Nat.sInf_mem (hne.image fun H : Set α ↦ countIn U (H ∩ S))
  have hmem := WellFounded.min_mem WellOrderingRel.isWellOrder.wf W hw
  exact ⟨hmem.1.1, hmem.1.2, fun H hH hHP ↦ hmem.2.symm ▸ Nat.sInf_le ⟨H, ⟨hH, hHP⟩, rfl⟩⟩

private lemma algPiuStep_eq_iff {α : Type*} {n m : ℕ} {ℋ : Set (Set α)} {P : Fin n → α}
    (S : Set α) (U : Fin m → α) {H₀ : Set α} (hH₀ : H₀ ∈ ℋ) :
    algPiuStep ℋ P S U = H₀ ↔ (∀ i : Fin n, P i ∈ H₀) ∧
      (∀ H ∈ ℋ, (∀ i : Fin n, P i ∈ H) → countIn U (H₀ ∩ S) ≤ countIn U (H ∩ S)) ∧
      (∀ H ∈ ℋ, (∀ i : Fin n, P i ∈ H) →
        countIn U (H ∩ S) = countIn U (H₀ ∩ S) → ¬ WellOrderingRel H H₀) := by
  let V := {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}
  let W := {H ∈ V | countIn U (H ∩ S) = sInf ((fun H : Set α ↦ countIn U (H ∩ S)) '' V)}
  constructor
  · intro heq; by_cases hne : V.Nonempty
    · have hmem := algPiuStep_mem S U hne; rw [heq] at hmem
      refine ⟨hmem.2.1, hmem.2.2, fun H hH hHP hcnt hwo ↦ ?_⟩
      have hw : W.Nonempty := Nat.sInf_mem (hne.image _)
      have hmin : algPiuStep ℋ P S U = WellOrderingRel.isWellOrder.wf.min W hw :=
        algPiuStep_of_nonempty ℋ P S U hne
      rw [hmin] at heq
      have hH_mem : H ∈ W := ⟨⟨hH, hHP⟩, hcnt.trans (heq ▸ (WellFounded.min_mem _ W hw).2)⟩
      exact (heq ▸ WellFounded.not_lt_min WellOrderingRel.isWellOrder.wf W hH_mem) hwo
    · have hstep : algPiuStep ℋ P S U = Set.univ := by
        dsimp only [algPiuStep]; split_ifs with h
        · exact absurd h hne
        · rfl
      exact absurd ⟨H₀, hH₀, fun _ ↦ (heq.symm.trans hstep) ▸ Set.mem_univ _⟩ hne
  · rintro ⟨hP₀, hle, hwo⟩; have hne : V.Nonempty := ⟨H₀, hH₀, hP₀⟩
    rw [algPiuStep_of_nonempty ℋ P S U hne]
    have hc : countIn U (H₀ ∩ S) = sInf ((fun H : Set α ↦ countIn U (H ∩ S)) '' V) :=
      le_antisymm (le_csInf (hne.image _) (by rintro _ ⟨H, hH, rfl⟩; exact hle H hH.1 hH.2))
        (Nat.sInf_le ⟨H₀, ⟨hH₀, hP₀⟩, rfl⟩)
    exact WellFounded.min_eq_of_forall_not_lt WellOrderingRel.isWellOrder.wf
      (s := W) ⟨⟨hH₀, hP₀⟩, hc⟩ fun H ⟨⟨hH, hHP⟩, hcnt⟩ ↦ hwo H hH hHP (hcnt.trans hc.symm)

private lemma algPiuPrefix_antitone {α : Type*} {n m T : ℕ} (ℋ : Set (Set α)) (P : Fin n → α)
    (Ubatches : Fin T → Fin m → α) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    algPiuPrefix ℋ P Ubatches t₂ ht₂ ⊆ algPiuPrefix ℋ P Ubatches t₁ (h12.trans ht₂) := by
  induction t₂ with
  | zero => obtain rfl := Nat.le_zero.mp h12; exact Subset.rfl
  | succ _ ih =>
      rcases h12.eq_or_lt with rfl | hlt
      · exact Subset.rfl
      · exact Set.inter_subset_left.trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le ht₂))

private lemma algPiuPrefix_congr_lt {α : Type*} {n m T : ℕ} (ℋ : Set (Set α)) (P : Fin n → α)
    {U₁ U₂ : Fin T → Fin m → α} {t : ℕ} (ht : t ≤ T)
    (hEq : ∀ i : Fin T, i.1 < t → U₁ i = U₂ i) :
    algPiuPrefix ℋ P U₁ t ht = algPiuPrefix ℋ P U₂ t ht := by
  induction t with
  | zero => rfl
  | succ k ih =>
      have hk : k ≤ T := Nat.le_of_succ_le ht
      change algPiuPrefix ℋ P U₁ k hk ∩ algPiuStep ℋ P (algPiuPrefix ℋ P U₁ k hk) (U₁ ⟨k, ht⟩) =
        algPiuPrefix ℋ P U₂ k hk ∩ algPiuStep ℋ P (algPiuPrefix ℋ P U₂ k hk) (U₂ ⟨k, ht⟩)
      rw [ih hk fun i hi ↦ hEq i (Nat.lt_succ_of_lt hi), hEq ⟨k, ht⟩ (Nat.lt_succ_self k)]

private def finiteInterFamily {α : Type*} (ℋ : Set (Set α)) : ℕ → Set (Set α)
  | 0 => {Set.univ}
  | t + 1 => (fun p : Set α × Set α ↦ p.1 ∩ p.2) '' (finiteInterFamily ℋ t ×ˢ ℋ)

private lemma countable_finiteInterFamily {α : Type*} {ℋ : Set (Set α)} (hℋ : ℋ.Countable) :
    ∀ t : ℕ, (finiteInterFamily ℋ t).Countable
  | 0 => Set.countable_singleton _
  | t + 1 => ((countable_finiteInterFamily hℋ t).prod hℋ).image _

private lemma measurableSet_of_mem_finiteInterFamily {α : Type*} [MeasurableSpace α]
    {ℋ : Set (Set α)} (hℋ : ∀ H ∈ ℋ, MeasurableSet H) :
    ∀ {t : ℕ} {S : Set α}, S ∈ finiteInterFamily ℋ t → MeasurableSet S
  | 0, _, rfl => MeasurableSet.univ
  | _ + 1, _, ⟨⟨_, H⟩, ⟨hS, hH⟩, rfl⟩ =>
      (measurableSet_of_mem_finiteInterFamily hℋ hS).inter (hℋ H hH)

private lemma algPiuPrefix_mem_finiteInterFamily {α : Type*} {n m T : ℕ} {ℋ : Set (Set α)}
    (P : Fin n → α) (Ubatches : Fin T → Fin m → α)
    (hne : {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}.Nonempty) :
    ∀ (t : ℕ) (ht : t ≤ T), algPiuPrefix ℋ P Ubatches t ht ∈ finiteInterFamily ℋ t
  | 0, _ => Set.mem_singleton _
  | t + 1, ht => ⟨(_, _), ⟨algPiuPrefix_mem_finiteInterFamily P Ubatches hne t _,
      (algPiuStep_mem _ (Ubatches ⟨t, ht⟩) hne).1⟩, rfl⟩

private lemma hasVCDimLe_inter_right {α : Type*} {ℋ : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe ℋ d) (S : Set α) : HasVCDimLe ((fun H ↦ H ∩ S) '' ℋ) d := by
  intro F hF hshat; refine hvc F hF fun T hTF ↦ ?_
  obtain ⟨_, ⟨H, hH, rfl⟩, hEq⟩ := hshat hTF
  have hFsub : (F : Set α) ⊆ S := fun _ hx ↦
    let ⟨_, ⟨_, _, rfl⟩, hEq₀⟩ := hshat (Subset.rfl : (F : Set α) ⊆ F); (hEq₀.symm ▸ hx).2.2
  refine ⟨H, hH, ?_⟩; rw [← hEq]; ext x
  exact ⟨fun ⟨hxF, hxH⟩ ↦ ⟨hxF, hxH, hFsub hxF⟩, fun ⟨hxF, hxH, _⟩ ↦ ⟨hxF, hxH⟩⟩

private lemma hasVCDimLe_sdiff_left {α : Type*} {ℋ : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe ℋ d) (SStar : Set α) : HasVCDimLe ((fun H ↦ SStar \ H) '' ℋ) d := by
  intro F hF hshat; refine hvc F hF fun T hTF ↦ ?_
  have hFsub : (F : Set α) ⊆ SStar := fun _ hx ↦
    let ⟨_, ⟨_, _, rfl⟩, hEq₀⟩ := hshat (Subset.rfl : (F : Set α) ⊆ F); (hEq₀.symm ▸ hx).2.1
  obtain ⟨_, ⟨H, hH, rfl⟩, hEq⟩ := hshat (sdiff_subset : (F : Set α) \ T ⊆ F)
  dsimp only at hEq; refine ⟨H, hH, ?_⟩; ext x; constructor
  · rintro ⟨hxF, hxH⟩; by_contra hxT; exact ((Set.ext_iff.mp hEq x).mpr ⟨hxF, hxT⟩).2.2 hxH
  · intro hxT; have hxF := hTF hxT
    exact ⟨hxF, by_contra fun hxH ↦ ((Set.ext_iff.mp hEq x).mp ⟨hxF, hFsub hxF, hxH⟩).2 hxT⟩

private lemma measurableSet_all_mem {α : Type*} [MeasurableSpace α] (n : ℕ) {H : Set α}
    (hH : MeasurableSet H) : MeasurableSet {P : Fin n → α | ∀ i : Fin n, P i ∈ H} :=
  (MeasurableSet.iInter fun i ↦ hH.preimage (measurable_pi_apply i)).congr (by ext; simp)

private lemma measurable_countIn {α : Type*} [MeasurableSpace α] (m : ℕ) {A : Set α}
    (hA : MeasurableSet A) : Measurable (fun U : Fin m → α ↦ countIn U A) := by
  classical
  rw [show (fun U : Fin m → α ↦ countIn U A) =
    fun U ↦ ∑ j : Fin m, if U j ∈ A then (1 : ℕ) else 0 by ext U; rw [countIn, Finset.card_filter]]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (hA.preimage (measurable_pi_apply j)) measurable_const measurable_const

private lemma measurableSet_algPiuStep_eq {α : Type*} [MeasurableSpace α] {n m : ℕ}
    {ℋ : Set (Set α)} (hℋ_cnt : ℋ.Countable) (hℋ_meas : ∀ H ∈ ℋ, MeasurableSet H)
    {SStar : Set α} (hS_mem : SStar ∈ ℋ) {S : Set α} (hS_meas : MeasurableSet S)
    {H₀ : Set α} (hH₀ : H₀ ∈ ℋ) :
    MeasurableSet {p : (Fin n → α) × (Fin m → α) |
      (∀ i : Fin n, p.1 i ∈ SStar) ∧ algPiuStep ℋ p.1 S p.2 = H₀} := by
  classical
  have : Countable ↥ℋ := hℋ_cnt.to_subtype
  have heq : {p : (Fin n → α) × (Fin m → α) |
      (∀ i : Fin n, p.1 i ∈ SStar) ∧ algPiuStep ℋ p.1 S p.2 = H₀} =
      ({p | ∀ i : Fin n, p.1 i ∈ SStar} ∩ {p | ∀ i : Fin n, p.1 i ∈ H₀}) ∩
      (⋂ H : ↥ℋ, {p | (∀ i, p.1 i ∈ H.1) → countIn p.2 (H₀ ∩ S) ≤ countIn p.2 (H.1 ∩ S)}) ∩
      (⋂ H : ↥ℋ, {p | (∀ i, p.1 i ∈ H.1) →
        countIn p.2 (H.1 ∩ S) = countIn p.2 (H₀ ∩ S) → ¬ WellOrderingRel H.1 H₀}) := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
    exact ⟨fun ⟨hP, hs⟩ ↦ let ⟨h1, h2, h3⟩ := (algPiuStep_eq_iff S p.2 hH₀).mp hs
        ⟨⟨⟨hP, h1⟩, h2⟩, h3⟩,
      fun ⟨⟨⟨hP, h1⟩, h2⟩, h3⟩ ↦ ⟨hP, (algPiuStep_eq_iff S p.2 hH₀).mpr ⟨h1, h2, h3⟩⟩⟩
  have hP (H : Set α) (hHm : MeasurableSet H) :
      MeasurableSet {p : (Fin n → α) × (Fin m → α) | ∀ i : Fin n, p.1 i ∈ H} :=
    (measurableSet_all_mem n hHm).preimage measurable_fst
  have hcnt (H : Set α) (hHm : MeasurableSet H) :
      Measurable (fun p : (Fin n → α) × (Fin m → α) ↦ countIn p.2 (H ∩ S)) :=
    (measurable_countIn m (hHm.inter hS_meas)).comp measurable_snd
  rw [heq]; refine (((hP SStar (hℋ_meas SStar hS_mem)).inter
    (hP H₀ (hℋ_meas H₀ hH₀))).inter ?_).inter ?_
  · exact MeasurableSet.iInter fun H ↦ ((hP H.1 (hℋ_meas H.1 H.2)).compl.union (measurableSet_le
      (hcnt H₀ (hℋ_meas H₀ hH₀)) (hcnt H.1 (hℋ_meas H.1 H.2)))).congr
        (by ext p; simp [imp_iff_not_or])
  · refine MeasurableSet.iInter fun H ↦ ?_
    by_cases hwo : WellOrderingRel H.1 H₀
    · have hf := hcnt H.1 (hℋ_meas H.1 H.2); have hg := hcnt H₀ (hℋ_meas H₀ hH₀)
      have heq_m : MeasurableSet {p : (Fin n → α) × (Fin m → α) |
          countIn p.2 (H.1 ∩ S) = countIn p.2 (H₀ ∩ S)} :=
        ((measurableSet_le hf hg).inter (measurableSet_le hg hf)).congr
          (by ext p; exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩)
      exact ((hP H.1 (hℋ_meas H.1 H.2)).compl.union heq_m.compl).congr
        (Set.ext fun p ↦ by simp [imp_iff_not_or, hwo])
    · exact MeasurableSet.univ.congr (Set.ext fun _ ↦ by simp [hwo])

private lemma measurableSet_algPiuPrefix_eq {α : Type*} [MeasurableSpace α] {n m T : ℕ}
    {ℋ : Set (Set α)} (hℋ_cnt : ℋ.Countable) (hℋ_meas : ∀ H ∈ ℋ, MeasurableSet H)
    {SStar : Set α} (hS_mem : SStar ∈ ℋ) :
    ∀ (t : ℕ) (ht : t ≤ T) (S₀ : Set α), MeasurableSet {p : (Fin n → α) × (Fin T → Fin m → α) |
      (∀ i : Fin n, p.1 i ∈ SStar) ∧ algPiuPrefix ℋ p.1 p.2 t ht = S₀}
  | 0, _, S₀ => by
      by_cases hU : S₀ = Set.univ
      · subst hU; exact ((measurableSet_all_mem n (hℋ_meas SStar hS_mem)).preimage
          measurable_fst).congr (by ext p; simp [algPiuPrefix])
      · exact MeasurableSet.empty.congr (by ext p; simp [algPiuPrefix, Ne.symm hU])
  | t + 1, ht, S₀ => by
      have : Countable ↥(finiteInterFamily ℋ t) :=
        (countable_finiteInterFamily hℋ_cnt t).to_subtype
      have : Countable ↥ℋ := hℋ_cnt.to_subtype
      have heq : {p : (Fin n → α) × (Fin T → Fin m → α) |
          (∀ i : Fin n, p.1 i ∈ SStar) ∧ algPiuPrefix ℋ p.1 p.2 (t + 1) ht = S₀} =
          ⋃ S : ↥(finiteInterFamily ℋ t), ⋃ H : ↥ℋ, {p | S.1 ∩ H.1 = S₀} ∩
            {p | (∀ i : Fin n, p.1 i ∈ SStar) ∧
              algPiuPrefix ℋ p.1 p.2 t (Nat.le_of_succ_le ht) = S.1} ∩
            {p | (∀ i : Fin n, p.1 i ∈ SStar) ∧ algPiuStep ℋ p.1 S.1 (p.2 ⟨t, ht⟩) = H.1} := by
        ext p; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Subtype.exists]
        exact ⟨fun ⟨hP, hpref⟩ ↦ let hne := ⟨SStar, hS_mem, hP⟩
          ⟨_, algPiuPrefix_mem_finiteInterFamily p.1 p.2 hne t _, _,
            (algPiuStep_mem _ _ hne).1, ⟨hpref, hP, rfl⟩, hP, rfl⟩,
          fun ⟨S, _, H, _, ⟨hSH, ⟨hP, hS_eq⟩⟩, ⟨_, hH_eq⟩⟩ ↦ ⟨hP, by
            change algPiuPrefix ℋ p.1 p.2 t (Nat.le_of_succ_le ht) ∩
              algPiuStep ℋ p.1 (algPiuPrefix ℋ p.1 p.2 t (Nat.le_of_succ_le ht)) (p.2 ⟨t, ht⟩) = S₀
            rw [hS_eq, hH_eq, hSH]⟩⟩
      rw [heq]; refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun H ↦ ?_
      have hconst : MeasurableSet {p : (Fin n → α) × (Fin T → Fin m → α) | S.1 ∩ H.1 = S₀} := by
        by_cases h : S.1 ∩ H.1 = S₀ <;> simp [h]
      exact (hconst.inter (measurableSet_algPiuPrefix_eq hℋ_cnt hℋ_meas hS_mem t _ S.1)).inter
        ((measurableSet_algPiuStep_eq (n := n) (m := m) hℋ_cnt hℋ_meas hS_mem
          (measurableSet_of_mem_finiteInterFamily hℋ_meas S.2) H.2).preimage
            (measurable_fst.prodMk ((measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp measurable_snd)))

private lemma measure_prod_pi_inter_coord {α : Type*} [MeasurableSpace α] {n m T : ℕ}
    (Pm : Measure (Fin n → α)) [IsProbabilityMeasure Pm]
    (Mm : Measure (Fin m → α)) [IsProbabilityMeasure Mm] (x₀ : α) (t : Fin T)
    {A : Set ((Fin n → α) × (Fin T → Fin m → α))} (hA : MeasurableSet A)
    (hA_indep : ∀ p₁ p₂ : (Fin n → α) × (Fin T → Fin m → α),
      p₁.1 = p₂.1 → (∀ i ≠ t, p₁.2 i = p₂.2 i) → (p₁ ∈ A ↔ p₂ ∈ A))
    {B : Set (Fin m → α)} (hB : MeasurableSet B) :
    (Pm.prod (Measure.pi fun _ : Fin T ↦ Mm)) (A ∩ {p | p.2 t ∈ B}) =
      (Pm.prod (Measure.pi fun _ : Fin T ↦ Mm)) A * Mm B := by
  let Um := Measure.pi fun _ : Fin T ↦ Mm
  let Um_rest := Measure.pi fun _ : {i : Fin T // i ≠ t} ↦ Mm
  have : Unique {i : Fin T // ¬ i ≠ t} :=
    ⟨⟨⟨t, not_not.mpr rfl⟩⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (not_ne_iff.mp hj)⟩
  let E := ((MeasurableEquiv.refl (Fin n → α)).prodCongr
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ Fin m → α) (fun i ↦ i ≠ t)).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piUnique _)))).trans
    MeasurableEquiv.prodAssoc.symm
  have mpE : MeasurePreserving E (Pm.prod Um) ((Pm.prod Um_rest).prod Mm) :=
    (measurePreserving_prodAssoc Pm Um_rest Mm).symm.comp ((MeasurePreserving.id Pm).prod
      (((MeasurePreserving.id Um_rest).prod (measurePreserving_piUnique (fun _ ↦ Mm))).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ Mm) (fun i ↦ i ≠ t))))
  let u₀ : Fin m → α := fun _ ↦ x₀; let A₀ := (fun z ↦ E.symm (z, u₀)) ⁻¹' A
  have hA₀ : MeasurableSet A₀ :=
    hA.preimage (E.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hdef : (default : {i : Fin T // ¬ i ≠ t}).1 = t :=
    not_ne_iff.mp (default : {i : Fin T // ¬ i ≠ t}).2
  have hE_apply (p) : E p = ((p.1, fun i : {i : Fin T // i ≠ t} ↦ p.2 i.1), p.2 t) :=
    Prod.ext (Prod.ext rfl rfl)
      (by change p.2 (default : {i : Fin T // ¬ i ≠ t}).1 = p.2 t; rw [hdef])
  have hsymm (z u) : E.symm (z, u) = (z.1, fun i ↦ if h : i ≠ t then z.2 ⟨i, h⟩ else u) := by
    rw [E.symm_apply_eq, hE_apply]
    exact Prod.ext (Prod.ext rfl (funext fun ⟨i, hi⟩ ↦ by simp [hi])) (by simp)
  have hA_pre : A = E ⁻¹' (A₀ ×ˢ Set.univ) := by
    ext p; simp only [mem_preimage, mem_prod, mem_univ, and_true, A₀]
    exact hA_indep p (E.symm ((E p).1, u₀)) (by rw [hE_apply, hsymm])
      fun i hi ↦ by rw [hE_apply, hsymm]; simp [hi]
  have hAB_pre : A ∩ {p | p.2 t ∈ B} = E ⁻¹' (A₀ ×ˢ B) := by
    ext p; have hmemA : p ∈ A ↔ (E p).1 ∈ A₀ := by
      simpa [mem_preimage, mem_prod] using Set.ext_iff.mp hA_pre p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod]; rw [hmemA, hE_apply]
  change (Pm.prod Um) (A ∩ {p | p.2 t ∈ B}) = (Pm.prod Um) A * Mm B
  rw [hAB_pre, hA_pre, mpE.measure_preimage (hA₀.prod hB).nullMeasurableSet,
    mpE.measure_preimage (hA₀.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

private lemma measureReal_sdiff_le_of_cond {α : Type*} [MeasurableSpace α]
    (μStar : Measure α) [IsProbabilityMeasure μStar] {SStar H : Set α} (hS : MeasurableSet SStar)
    (hS_pos : 0 < μStar.real SStar) {c : ℝ} (hle : (μStar[|SStar]).real (SStar \ H) ≤ c) :
    μStar.real (SStar \ H) ≤ c := by
  have hc := congrArg ENNReal.toReal (cond_apply hS μStar (SStar \ H))
  rw [show SStar ∩ (SStar \ H) = SStar \ H by ext; simp, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real_def, ← Measure.real_def, ← Measure.real_def] at hc
  have heq : μStar.real (SStar \ H) = μStar.real SStar * (μStar[|SStar]).real (SStar \ H) := by
    rw [hc]; field_simp [hS_pos.ne']
  exact heq ▸ (mul_le_mul measureReal_le_one hle measureReal_nonneg zero_le_one).trans_eq
    (one_mul _)

private lemma measureReal_pi_inter_all_mem_ge {α : Type*} [MeasurableSpace α]
    (μStar : Measure α) [IsProbabilityMeasure μStar] {SStar : Set α} (hS : MeasurableSet SStar)
    (hS_ne : μStar SStar ≠ 0) {n : ℕ} {E_P : Set (Fin n → α)} {c : ℝ}
    (hEP : c ≤ (Measure.pi fun _ : Fin n ↦ μStar[|SStar]).real E_P) :
    c ≤ (Measure.pi fun _ : Fin n ↦ μStar[|SStar]).real
      (E_P ∩ {P : Fin n → α | ∀ i : Fin n, P i ∈ SStar}) := by
  have : IsProbabilityMeasure μStar[|SStar] := cond_isProbabilityMeasure hS_ne
  let P_range : Set (Fin n → α) := {P : Fin n → α | ∀ i : Fin n, P i ∈ SStar}
  have h1 := (measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ μStar[|SStar]) (fun P hP ↦
    (em (P ∈ P_range)).elim (fun h ↦ Or.inl ⟨hP, h⟩) Or.inr :
      E_P ⊆ (E_P ∩ P_range) ∪ P_rangeᶜ)).trans (measureReal_union_le (E_P ∩ P_range) P_rangeᶜ)
  have hnull : (Measure.pi fun _ : Fin n ↦ μStar[|SStar]) P_rangeᶜ = 0 := by
    rw [show P_rangeᶜ = ⋃ i : Fin n, (fun P : Fin n → α ↦ P i) ⁻¹' SStarᶜ by ext; simp [P_range]]
    refine measure_iUnion_null fun i ↦ ?_
    rw [(measurePreserving_eval (fun _ : Fin n ↦ μStar[|SStar]) i).measure_preimage
      hS.compl.nullMeasurableSet, cond_apply hS μStar SStarᶜ]; simp
  have h0 : (Measure.pi fun _ : Fin n ↦ μStar[|SStar]).real P_rangeᶜ = 0 := by
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]
  linarith

private lemma exists_posSample_goodEvent {α : Type*} [MeasurableSpace α]
    (μStar : Measure α) [IsProbabilityMeasure μStar] {ℋ : Set (Set α)} {d n T : ℕ}
    (hvc : HasVCDimLe ℋ d) (hℋ_meas : ∀ H ∈ ℋ, MeasurableSet H)
    {SStar : Set α} (hS_mem : SStar ∈ ℋ) (hS_pos : 0 < μStar.real SStar)
    (happrox : ∃ ℋ₀ : Set (Set α), ℋ₀ ⊆ ℋ ∧ ℋ₀.Countable ∧
      ∀ H ∈ ℋ, ∃ u : ℕ → Set α, (∀ k, u k ∈ ℋ₀) ∧ ∀ z, ∀ᶠ k in atTop, (z ∈ u k ↔ z ∈ H))
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hn_pos : 1 ≤ n) (hT_pos : 1 ≤ T)
    (hn_cheb : 8 ≤ (n : ℝ) * (ε / (2 * (T : ℝ))))
    (hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ d) *
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ)))) ≤ δ / 2) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ / 2 ≤ (Measure.pi fun _ : Fin n ↦ μStar[|SStar]).real E ∧
      ∀ P ∈ E, (∀ i : Fin n, P i ∈ SStar) ∧
        ∀ H ∈ ℋ, (∀ i : Fin n, P i ∈ H) → μStar.real (SStar \ H) ≤ ε / (2 * (T : ℝ)) := by
  have hS_meas := hℋ_meas SStar hS_mem
  have hS_ne : μStar SStar ≠ 0 := fun h0 ↦ by
    have : μStar.real SStar = 0 := by simp [Measure.real_def, h0]
    linarith
  have instPos : IsProbabilityMeasure μStar[|SStar] := cond_isProbabilityMeasure hS_ne
  obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ := happrox
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hεT_le : ε / (2 * (T : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  obtain ⟨E_P, hEP_meas, hEP_prob, hEP_good⟩ := measureReal_realizable_vc_le μStar[|SStar]
    (hasVCDimLe_sdiff_left hvc SStar) (by rintro _ ⟨H, hH, rfl⟩; exact hS_meas.diff (hℋ_meas H hH))
    ⟨(fun H ↦ SStar \ H) '' ℋ₀, Set.image_mono hsub, hcnt.image _, fun C ⟨H, hH, hEq⟩ ↦ by
      obtain ⟨u, hu, hev⟩ := hlim H hH
      exact ⟨fun k ↦ SStar \ u k, fun k ↦ ⟨u k, hu k, rfl⟩, fun z ↦ (hev z).mono fun k hk ↦ by
        rw [← hEq]; exact and_congr_right fun _ ↦ not_congr hk⟩⟩
    (by positivity) hεT_le hn_pos hn_cheb hn_exp
  refine ⟨E_P ∩ {P : Fin n → α | ∀ i : Fin n, P i ∈ SStar},
    hEP_meas.inter (measurableSet_all_mem n hS_meas),
    measureReal_pi_inter_all_mem_ge μStar hS_meas hS_ne hEP_prob, fun P ⟨hPg, hPr⟩ ↦ ⟨hPr,
      fun H hH hHP ↦ measureReal_sdiff_le_of_cond μStar hS_meas hS_pos (hEP_good P hPg
        (SStar \ H) ⟨H, hH, rfl⟩ (Set.disjoint_left.mpr fun x ⟨_, hxH⟩ ⟨i, hi⟩ ↦
          hxH (hi ▸ hHP i)))⟩⟩

private lemma measureReal_sdiff_le_half_eps_of_iUnion {α : Type*} [MeasurableSpace α]
    (μStar : Measure α) [IsFiniteMeasure μStar] {SStar Shat : Set α} {T : ℕ} (hT : 1 ≤ T)
    {H : Fin T → Set α} {ε : ℝ} (hsub : SStar \ Shat ⊆ ⋃ t : Fin T, (SStar \ H t))
    (hle : ∀ t : Fin T, μStar.real (SStar \ H t) ≤ ε / (2 * (T : ℝ))) :
    μStar.real (SStar \ Shat) ≤ ε / 2 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  calc μStar.real (SStar \ Shat)
      ≤ μStar.real (⋃ t ∈ (Finset.univ : Finset (Fin T)), (SStar \ H t)) :=
        measureReal_mono (by simpa using hsub) (measure_ne_top μStar _)
    _ ≤ ∑ t : Fin T, μStar.real (SStar \ H t) :=
        measureReal_biUnion_finset_le Finset.univ fun t ↦ SStar \ H t
    _ ≤ ∑ _t : Fin T, ε / (2 * (T : ℝ)) := Finset.sum_le_sum fun t _ ↦ hle t
    _ = ε / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

private lemma smoothness_le_half_eps {Ω : Type*} [MeasurableSpace Ω] (μ μStar : Measure Ω)
    {s q ε : ℝ} (hs0 : 0 < s) (hε₀ : 0 ≤ ε) (hq1 : 1 ≤ q)
    (hsm : ∀ S : Set Ω, MeasurableSet S → μStar.real S ≤ (1 / s) * (μ.real S) ^ (1 / q))
    {S : Set Ω} (hSm : MeasurableSet S) (hle : μ.real S ≤ (ε * s / 2) ^ q) :
    μStar.real S ≤ ε / 2 := by
  have hrpow : (μ.real S) ^ (1 / q) ≤ ε * s / 2 :=
    (Real.rpow_le_rpow measureReal_nonneg hle (by positivity)).trans_eq
      (by rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one])
  exact ((hsm S hSm).trans (mul_le_mul_of_nonneg_left hrpow (by positivity))).trans_eq
    (by field_simp)

/-- **Repaired `thm:piu` (Iterative Pessimistic ERM under $(s, q)$-Smoothness)**:
with $T = \lceil 2 (2 / (\varepsilon s))^q \rceil = \Theta((\varepsilon s)^{-q})$ iterations,
on $n$ positive samples from $\mathcal{D}^\star_+$ and $T$ batches of $m$ unlabeled samples from
$\mathcal{D}$, `algPiu` achieves $\mathcal{D}^\star(\hat{S} \triangle S^\star) \le \varepsilon$
with probability at least $1 - \delta$. -/
theorem measureReal_algPiu_symmDiff_le {α : Type*} [MeasurableSpace α]
    (μ μStar : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
    {s q : ℝ} (hsmooth : IsSmoothDistribution s q μ μStar)
    {ℋ : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe ℋ d) (hℋ_cnt : ℋ.Countable)
    (hℋ_meas : ∀ H ∈ ℋ, MeasurableSet H)
    {SStar : Set α} (hS_mem : SStar ∈ ℋ) (hS_pos : 0 < μStar.real SStar)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hδ₀ : 0 < δ)
    {n m : ℕ} (hn_pos : 1 ≤ n)
    (hn_cheb : 8 ≤ (n : ℝ) * (ε / (2 * (piuTimeHorizon s q ε : ℝ))))
    (hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ d) *
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (piuTimeHorizon s q ε : ℝ)))) ≤ δ / 2)
    (hm_pos : 1 ≤ m)
    (hm_rad : 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / (m : ℝ)) ≤
      (ε * s / 2) ^ q / 8)
    (hm_exp : Real.exp (-2 * (m : ℝ) * ((ε * s / 2) ^ q / 8) ^ 2) ≤
      δ / (2 * (piuTimeHorizon s q ε : ℝ))) :
    ∃ E : Set ((Fin n → α) × (Fin (piuTimeHorizon s q ε) → Fin m → α)), MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
        (Measure.pi fun _ : Fin (piuTimeHorizon s q ε) ↦ Measure.pi fun _ : Fin m ↦ μ)).real E ∧
      ∀ p ∈ E, μStar.real (symmDiff (algPiu (piuTimeHorizon s q ε) ℋ p.1 p.2) SStar) ≤ ε := by
  let T : ℕ := piuTimeHorizon s q ε; let γ : ℝ := (ε * s / 2) ^ q / 4
  rcases hsmooth with ⟨hs0, hs1, hq1, hsm⟩
  have hS_meas : MeasurableSet SStar := hℋ_meas SStar hS_mem
  have hS_ne : μStar SStar ≠ 0 := fun h0 ↦ by
    have : μStar.real SStar = 0 := by simp [Measure.real_def, h0]
    linarith
  have instPos : IsProbabilityMeasure μStar[|SStar] := cond_isProbabilityMeasure hS_ne
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨x₀, _⟩ := show SStar.Nonempty from by_contra fun hemp ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hS_pos; linarith
  let Pm := Measure.pi fun _ : Fin n ↦ μStar[|SStar]
  let Mm := Measure.pi fun _ : Fin m ↦ μ; let Um := Measure.pi fun _ : Fin T ↦ Mm
  obtain ⟨E_P, hEP_meas, hEP_prob, hEP_good⟩ := exists_posSample_goodEvent μStar hvc hℋ_meas
    hS_mem hS_pos ⟨ℋ, Subset.rfl, hℋ_cnt, fun H _ ↦ ⟨fun _ ↦ H, fun _ ↦ ‹_›,
      fun _ ↦ Eventually.of_forall fun _ ↦ Iff.rfl⟩⟩ hε₀ hε₁ hn_pos hT_pos hn_cheb hn_exp
  let interFam : Set α → Set (Set α) := fun S ↦ (fun H ↦ H ∩ S) '' ℋ
  let B : Set α → Set (Fin m → α) := fun S ↦ {u |
    2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / (m : ℝ)) + (ε * s / 2) ^ q / 8 ≤
      empiricalSupDiscrepancy μ (indicatorClass (interFam S)) u}
  let A : Fin T → Set α → Set ((Fin n → α) × (Fin T → Fin m → α)) := fun t S ↦
    {p | (∀ i : Fin n, p.1 i ∈ SStar) ∧ algPiuPrefix ℋ p.1 p.2 t.1 t.2.le = S}
  let BadStep : Fin T → Set ((Fin n → α) × (Fin T → Fin m → α)) := fun t ↦
    ⋃ S : ↥(finiteInterFamily ℋ t.1),
      A t S.1 ∩ ((fun f : Fin T → Fin m → α ↦ f t) ∘ Prod.snd) ⁻¹' B S.1
  have hB_meas (S : Set α) (hSm : MeasurableSet S) : MeasurableSet (B S) :=
    measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy μ
      (hℋ_cnt.image _).indicatorClass fun _ hf ↦ measurable_of_mem_indicatorClass
        (by rintro _ ⟨H, hH, rfl⟩; exact (hℋ_meas H hH).inter hSm) hf)
  have hB_prob (S : Set α) (hSm : MeasurableSet S) : Mm.real (B S) ≤ δ / (2 * (T : ℝ)) :=
    ((hasVCDimLe_inter_right hvc S).measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le μ
      hm_pos (hℋ_cnt.image _) (by rintro _ ⟨H, hH, rfl⟩; exact (hℋ_meas H hH).inter hSm)
      (by positivity)).trans hm_exp
  have hBad_meas (t : Fin T) : MeasurableSet (BadStep t) := by
    have : Countable ↥(finiteInterFamily ℋ t.1) :=
      (countable_finiteInterFamily hℋ_cnt t.1).to_subtype
    exact MeasurableSet.iUnion fun S ↦
      (measurableSet_algPiuPrefix_eq hℋ_cnt hℋ_meas hS_mem t.1 t.2.le S.1).inter
        ((hB_meas S.1 (measurableSet_of_mem_finiteInterFamily hℋ_meas S.2)).preimage
          ((measurable_pi_apply t).comp measurable_snd))
  have hBad_prob (t : Fin T) : (Pm.prod Um).real (BadStep t) ≤ δ / (2 * (T : ℝ)) := by
    have : Countable ↥(finiteInterFamily ℋ t.1) :=
      (countable_finiteInterFamily hℋ_cnt t.1).to_subtype
    have hmP (S : ↥(finiteInterFamily ℋ t.1)) : MeasurableSet (A t S.1) :=
      measurableSet_algPiuPrefix_eq hℋ_cnt hℋ_meas hS_mem t.1 t.2.le S.1
    have hmB (S : ↥(finiteInterFamily ℋ t.1)) : MeasurableSet (B S.1) :=
      hB_meas S.1 (measurableSet_of_mem_finiteInterFamily hℋ_meas S.2)
    have hdisj_A : Pairwise
        (Function.onFun Disjoint fun S : ↥(finiteInterFamily ℋ t.1) ↦ A t S.1) := by
      intro S₁ S₂ hne; change Disjoint (A t S₁.1) (A t S₂.1)
      rw [Set.disjoint_left]; intro p ⟨_, h1⟩ ⟨_, h2⟩; exact hne (Subtype.ext (h1.symm.trans h2))
    have htsum_le : (Pm.prod Um) (BadStep t) ≤ ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
      dsimp [BadStep]
      rw [measure_iUnion (fun _ _ hne ↦ (hdisj_A hne).mono Set.inter_subset_left
        Set.inter_subset_left) fun S ↦ (hmP S).inter ((hmB S).preimage
          ((measurable_pi_apply t).comp measurable_snd))]
      calc ∑' S : ↥(finiteInterFamily ℋ t.1),
              (Pm.prod Um) (A t S.1 ∩ ((fun f : Fin T → Fin m → α ↦ f t) ∘ Prod.snd) ⁻¹' B S.1)
          ≤ ∑' S : ↥(finiteInterFamily ℋ t.1), (Pm.prod Um) (A t S.1) *
              ENNReal.ofReal (δ / (2 * (T : ℝ))) := tsum_le_tsum fun S ↦ by
            change (Pm.prod Um) (A t S.1 ∩ {p | p.2 t ∈ B S.1}) ≤ _
            rw [measure_prod_pi_inter_coord Pm Mm x₀ t (hmP S) (fun p₁ p₂ hp1 hp2 ↦ by
              dsimp only [A, Set.mem_ofPred_eq]; rw [hp1, algPiuPrefix_congr_lt ℋ p₂.1 t.2.le
                fun i hi ↦ hp2 i (fun h ↦ by subst h; exact lt_irrefl _ hi)]) (hmB S)]
            gcongr; rw [← ENNReal.ofReal_toReal (measure_ne_top Mm (B S.1))]
            exact ENNReal.ofReal_le_ofReal
              (hB_prob S.1 (measurableSet_of_mem_finiteInterFamily hℋ_meas S.2))
        _ = (Pm.prod Um) (⋃ S : ↥(finiteInterFamily ℋ t.1), A t S.1) *
              ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
            rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj_A hmP]
        _ ≤ ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
            simpa using mul_le_mul_of_nonneg_right (prob_le_one : (Pm.prod Um) _ ≤ 1) zero_le
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum_le
    rwa [← Measure.real_def, ENNReal.toReal_ofReal (by positivity)] at hreal
  let BadAll : Set ((Fin n → α) × (Fin T → Fin m → α)) := ⋃ t : Fin T, BadStep t
  have hBadAll_meas : MeasurableSet BadAll := MeasurableSet.iUnion hBad_meas
  have hBadAll_prob : (Pm.prod Um).real BadAll ≤ δ / 2 := calc
    _ = (Pm.prod Um).real (⋃ t ∈ (Finset.univ : Finset (Fin T)), BadStep t) := by simp [BadAll]
    _ ≤ ∑ t : Fin T, (Pm.prod Um).real (BadStep t) := measureReal_biUnion_finset_le _ BadStep
    _ ≤ ∑ _t : Fin T, δ / (2 * (T : ℝ)) := Finset.sum_le_sum fun t _ ↦ hBad_prob t
    _ = δ / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp
  let E := (E_P ×ˢ Set.univ) ∩ BadAllᶜ
  refine ⟨E, (hEP_meas.prod MeasurableSet.univ).inter hBadAll_meas.compl, ?_,
    fun ⟨P, Ubatches⟩ ⟨⟨hP_good, _⟩, hnot_bad⟩ ↦ ?_⟩
  · have hEP_prod : 1 - δ / 2 ≤ (Pm.prod Um).real (E_P ×ˢ Set.univ) := by
      simpa [Measure.real_def, Measure.prod_prod] using hEP_prob
    have hle := (measureReal_mono (μ := Pm.prod Um) (fun p hp ↦ (em (p ∈ BadAll)).elim Or.inr
      fun h ↦ Or.inl ⟨hp, h⟩ : E_P ×ˢ Set.univ ⊆ E ∪ BadAll)).trans
      (measureReal_union_le E BadAll)
    linarith
  · obtain ⟨hP_range, hP_sdiff⟩ := hEP_good P hP_good
    have hne_valid : {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}.Nonempty := ⟨SStar, hS_mem, hP_range⟩
    let S_seq : (k : ℕ) → k ≤ T → Set α := fun k hk ↦ algPiuPrefix ℋ P Ubatches k hk
    have hS_pos_err : μStar.real (SStar \ algPiu T ℋ P Ubatches) ≤ ε / 2 := by
      let H_step : Fin T → Set α := fun t ↦ algPiuStep ℋ P (S_seq t.1 t.2.le) (Ubatches t)
      have hsub_u : SStar \ algPiu T ℋ P Ubatches ⊆ ⋃ t : Fin T, (SStar \ H_step t) := by
        intro x ⟨hxS, hx_not⟩; by_contra hnot
        simp only [mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not] at hnot
        have h_inter : ∀ k (hk : k ≤ T), (∀ t : Fin T, t.1 < k → x ∈ H_step t) → x ∈ S_seq k hk :=
          fun k ↦ by induction k with
          | zero => intro _ _; exact Set.mem_univ _
          | succ k ih => intro hk hlt; exact ⟨ih _ fun t ht ↦ hlt t (Nat.lt_succ_of_lt ht),
              hlt ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
        exact hx_not (h_inter T le_rfl fun t _ ↦ hnot t hxS)
      exact measureReal_sdiff_le_half_eps_of_iUnion μStar hT_pos hsub_u fun t ↦ by
        have hHt := algPiuStep_mem (S_seq t.1 t.2.le) (Ubatches t) hne_valid
        exact hP_sdiff _ hHt.1 hHt.2.1
    have hS_neg_err : μStar.real (algPiu T ℋ P Ubatches \ SStar) ≤ ε / 2 := by
      let a : Fin (T + 1) → ℝ := fun k ↦ μ.real (S_seq k.1 (Nat.lt_succ_iff.mp k.2) ∩ SStar)
      let b : Fin (T + 1) → ℝ := fun k ↦ μ.real (S_seq k.1 (Nat.lt_succ_iff.mp k.2) \ SStar)
      have hS_meas_k (k) (hk : k ≤ T) : MeasurableSet (S_seq k hk) :=
        measurableSet_of_mem_finiteInterFamily hℋ_meas
          (algPiuPrefix_mem_finiteInterFamily P Ubatches hne_valid k hk)
      have hstep_ineq (t : Fin T) : b (Fin.last T) ≤ a t.castSucc - a t.succ + 2 * γ := by
        have hnot_B : Ubatches t ∉ B (S_seq t.1 t.2.le) := fun hB_in ↦ hnot_bad (mem_iUnion.mpr
          ⟨t, mem_iUnion.mpr ⟨⟨S_seq t.1 t.2.le, algPiuPrefix_mem_finiteInterFamily P Ubatches
            hne_valid t.1 t.2.le⟩, ⟨⟨hP_range, rfl⟩, hB_in⟩⟩⟩)
        have hdisc_lt : empiricalSupDiscrepancy μ (indicatorClass (interFam (S_seq t.1 t.2.le)))
            (Ubatches t) < γ := (not_le.mp hnot_B).trans_le (by dsimp [γ]; linarith)
        let H_t := algPiuStep ℋ P (S_seq t.1 t.2.le) (Ubatches t)
        have hHt := algPiuStep_mem (S_seq t.1 t.2.le) (Ubatches t) hne_valid
        have hmI : ∀ C ∈ interFam (S_seq t.1 t.2.le), MeasurableSet C := by
          rintro _ ⟨H, hH, rfl⟩; exact (hℋ_meas H hH).inter (hS_meas_k t.1 t.2.le)
        have herr_H := (abs_empirical_sub_measureReal_le_empiricalSupDiscrepancy μ hmI hm_pos
          (Ubatches t) ⟨H_t, hHt.1, rfl⟩).trans hdisc_lt.le
        have herr_S := (abs_empirical_sub_measureReal_le_empiricalSupDiscrepancy μ hmI hm_pos
          (Ubatches t) ⟨SStar, hS_mem, rfl⟩).trans hdisc_lt.le
        have hemp_le : empiricalExpectation (Ubatches t) ((H_t ∩ S_seq t.1 t.2.le).indicator 1) ≤
            empiricalExpectation (Ubatches t) ((SStar ∩ S_seq t.1 t.2.le).indicator 1) := by
          simp only [empiricalExpectation_indicator_eq_countIn]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hHt.2.2 SStar hS_mem hP_range)
            (by positivity)
        have hμ_le : μ.real (S_seq (t.1 + 1) t.2) ≤ a t.castSucc + 2 * γ := by
          have h1 : μ.real (H_t ∩ S_seq t.1 t.2.le) ≤
              μ.real (SStar ∩ S_seq t.1 t.2.le) + 2 * γ := by
            linarith [(abs_le.mp herr_H).1, (abs_le.mp herr_S).2]
          rwa [Set.inter_comm H_t _, Set.inter_comm SStar _] at h1
        have hsplit : a t.succ = μ.real (S_seq (t.1 + 1) t.2) - b t.succ := by
          dsimp only [a, b]; simp only [Fin.val_succ]
          rw [← show S_seq (t.1 + 1) t.2 \ (S_seq (t.1 + 1) t.2 \ SStar) =
            S_seq (t.1 + 1) t.2 ∩ SStar by ext; simp]
          exact measureReal_sdiff_of_subset μ Set.sdiff_subset
            ((hS_meas_k (t.1 + 1) t.2).diff hS_meas)
        have hb_mono : b (Fin.last T) ≤ b t.succ := measureReal_mono
          (Set.sdiff_subset_sdiff_left (algPiuPrefix_antitone ℋ P Ubatches t.2 le_rfl))
        linarith
      have hsum_ineq : (T : ℝ) * b (Fin.last T) ≤ a 0 - a (Fin.last T) + 2 * (T : ℝ) * γ := by
        have h1 : (T : ℝ) * b (Fin.last T) ≤ ∑ t : Fin T, (a t.castSucc - a t.succ + 2 * γ) := by
          simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
            Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hstep_ineq t
        rw [Finset.sum_add_distrib, sum_fin_castSucc_sub_succ a, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul] at h1; linarith
      have ha0 : a 0 ≤ 1 := measureReal_le_one; have haT : 0 ≤ a (Fin.last T) := measureReal_nonneg
      have hb_le : b (Fin.last T) ≤ (ε * s / 2) ^ q := by
        have hdiv : b (Fin.last T) ≤ 1 / (T : ℝ) + 2 * γ :=
          ((le_div_iff₀ (by positivity : (0 : ℝ) < (T : ℝ))).mpr (by linarith) :
            b (Fin.last T) ≤ (1 + 2 * (T : ℝ) * γ) / (T : ℝ)).trans_eq (by field_simp)
        have hinvT : 1 / (T : ℝ) ≤ (ε * s / 2) ^ q / 2 :=
          (one_div_le_one_div_of_le (by positivity)
            (Nat.le_ceil _ : 2 * (2 / (ε * s)) ^ q ≤ T)).trans_eq (by
              rw [div_eq_mul_inv, mul_inv, ← Real.inv_rpow (by positivity : 0 ≤ 2 / (ε * s)),
                inv_div]; ring)
        have h2γ : 2 * γ = (ε * s / 2) ^ q / 2 := by dsimp [γ]; ring
        linarith
      exact smoothness_le_half_eps μ μStar hs0 hε₀.le hq1 hsm
        ((hS_meas_k T le_rfl).diff hS_meas) hb_le
    rw [symmDiff_def]; exact (measureReal_union_le _ _).trans (by linarith)

end IterativePessimisticERM

/-! ### Section 4: Efficient Greedy Algorithm (`alg:unions`) and Repaired Theorem -/

section GreedySetLearning

/-- Repaired `alg:unions`: sort positive samples `P` as $y^{(0)} \le \dots \le y^{(n-1)}$, count
unlabeled points `U` in each gap $(y^{(i)}, y^{(i+1)})$, and remove the top $\min(r, n - 1)$
gaps from $[y^{(0)}, y^{(n-1)}]$ (fixing source $y^{(j_{\ell+1})}$ to $y^{(j_\ell + 1)}$). -/
def greedyUnionOfIntervals (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) : Set ℝ :=
  if hn : n = 0 then ∅
  else
    let y : Fin n → ℝ := P ∘ Tuple.sort P
    let u : Fin (n - 1) → ℕ :=
      fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
    let removed : Finset (Fin (n - 1)) :=
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
    Set.Icc (y ⟨0, Nat.pos_of_ne_zero hn⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ removed, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)

theorem greedyUnionOfIntervals_def (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    greedyUnionOfIntervals r P U =
      if hn : n = 0 then ∅
      else
        let y : Fin n → ℝ := P ∘ Tuple.sort P
        let u : Fin (n - 1) → ℕ :=
          fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
        let removed : Finset (Fin (n - 1)) :=
          (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
        Set.Icc (y ⟨0, Nat.pos_of_ne_zero hn⟩) (y ⟨n - 1, by omega⟩) \
          ⋃ j ∈ removed, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) := rfl

private lemma mem_sdiff_gaps_of_mem_range {n : ℕ} (hn : 1 ≤ n) (P : Fin n → ℝ)
    (S : Finset (Fin (n - 1))) (i : Fin n) :
    P i ∈ Set.Icc ((P ∘ Tuple.sort P) ⟨0, hn⟩) ((P ∘ Tuple.sort P) ⟨n - 1, by omega⟩) \
      ⋃ j ∈ S, Set.Ioo ((P ∘ Tuple.sort P) ⟨j.1, by omega⟩)
        ((P ∘ Tuple.sort P) ⟨j.1 + 1, by omega⟩) := by
  let y := P ∘ Tuple.sort P; have hy := Tuple.monotone_sort P
  let idx := (Tuple.sort P).symm i
  have hpi : P i = y idx := by simp [y, idx]
  have hidx_lt : idx.1 < n := idx.2
  refine ⟨⟨hpi ▸ hy (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    hpi ▸ hy (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hidx_lt))⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists, not_and]; intro j _ h1 h2
  rcases le_or_gt idx.1 j.1 with hij | hgt
  · exact not_lt.mpr (hpi ▸ hy (Fin.mk_le_mk.mpr hij)) h1
  · exact not_lt.mpr (hpi ▸ hy (Fin.mk_le_mk.mpr hgt)) h2

/-- Every positive sample in `Set.range P` belongs to `greedyUnionOfIntervals r P U`. -/
theorem mem_greedyUnionOfIntervals_of_mem_range (r : ℕ) {n : ℕ} (P U : Fin n → ℝ)
    {x : ℝ} (hx : x ∈ Set.range P) : x ∈ greedyUnionOfIntervals r P U := by
  obtain ⟨i, rfl⟩ := hx; have hn : n ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [greedyUnionOfIntervals, hn, ↓reduceDIte]
  exact mem_sdiff_gaps_of_mem_range (Nat.pos_of_ne_zero hn) P _ i

private lemma finset_filter_downward {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hdown : ∀ {a b : Fin m}, a ≤ b → P b → P a) :
    (∀ i : Fin m, i.1 < (Finset.univ.filter P).card → P i) ∧
      (∀ h : (Finset.univ.filter P).card < m, ¬ P ⟨(Finset.univ.filter P).card, h⟩) := by
  let F := Finset.univ.filter P
  refine ⟨fun i hi ↦ ?_, fun h hmem ↦ ?_⟩
  · by_contra hni
    have hc := (Finset.card_le_card_of_injOn Fin.val (s := F) (t := Finset.range i.1)
      (fun s hs ↦ Finset.mem_range.mpr (by
        by_contra! his; exact hni (hdown (Fin.mk_le_mk.mpr his) (Finset.mem_filter.mp hs).2)))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range i.1)
    dsimp only [F] at hc; omega
  · have hc := Finset.card_le_card_of_injOn
      (fun j : Fin (F.card + 1) ↦ (⟨j.1, by dsimp only [F]; omega⟩ : Fin m))
      (s := Finset.univ) (t := F) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hdown (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.2)) hmem⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    simp only [Finset.card_univ, Fintype.card_fin] at hc; dsimp only [F] at hc; omega

private lemma exists_orderEmbOfFin_eq {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    ∃ ℓ : Fin S.card, S.orderEmbOfFin rfl ℓ = j := by
  obtain ⟨ℓ, hℓ⟩ := ((Fintype.bijective_iff_injective_and_card (fun t : Fin S.card ↦
    (⟨S.orderEmbOfFin rfl t, S.orderEmbOfFin_mem rfl t⟩ : ↥S))).mpr
      ⟨fun _ _ h ↦ (S.orderEmbOfFin rfl).injective (congrArg Subtype.val h), by simp⟩).2 ⟨j, hj⟩
  exact ⟨ℓ, congrArg Subtype.val hℓ⟩

private lemma isUnionOfClosedIntervals_sdiff_gaps {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hy : Monotone y) (S : Finset (Fin (n - 1))) {M : ℕ} (hM : S.card ≤ M) :
    IsUnionOfClosedIntervals (M + 1) (Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ S, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)) := by
  classical
  let m := S.card; let e := S.orderEmbOfFin rfl; have hm_le_M : m ≤ M := hM
  let L : Fin (m + 1) → ℝ := fun ℓ ↦
    if _ : ℓ.1 = 0 then y ⟨0, hn⟩ else y ⟨(e ⟨ℓ.1 - 1, by omega⟩).1 + 1, by omega⟩
  let R : Fin (m + 1) → ℝ := fun ℓ ↦
    if hm : ℓ.1 < m then y ⟨(e ⟨ℓ.1, hm⟩).1, by omega⟩ else y ⟨n - 1, by omega⟩
  have hLR_eq : Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ S, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) =
      ⋃ ℓ : Fin (m + 1), Set.Icc (L ℓ) (R ℓ) := by
    ext x; constructor
    · rintro ⟨⟨hx0, hxn⟩, hxnot⟩
      simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at hxnot
      let P : Fin m → Prop := fun t ↦ y ⟨(e t).1 + 1, by omega⟩ ≤ x
      let ℓ₀ := (Finset.univ.filter P).card
      have hℓ₀ : ℓ₀ ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
      have ⟨hF_below, hnotF⟩ := finset_filter_downward P fun {a b} hab hb ↦
        (hy (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.mk_le_mk.mp (e.monotone hab)) 1))).trans hb
      refine mem_iUnion.mpr ⟨⟨ℓ₀, Nat.lt_succ_of_le hℓ₀⟩, ⟨?_, ?_⟩⟩
      · dsimp [L]; split_ifs with h0
        · exact hx0
        · exact hF_below ⟨ℓ₀ - 1, by dsimp only [ℓ₀] at *; omega⟩ (by dsimp only [ℓ₀] at *; omega)
      · dsimp [R]; split_ifs with hm
        · by_contra! hgt
          exact hxnot _ (S.orderEmbOfFin_mem rfl ⟨ℓ₀, hm⟩) hgt (lt_of_not_ge (hnotF hm))
        · exact hxn
    · rw [mem_iUnion]; rintro ⟨ℓ, hxL, hxR⟩
      have hL0 : y ⟨0, hn⟩ ≤ L ℓ := by
        dsimp [L]; split_ifs <;> exact hy (Fin.mk_le_mk.mpr (by omega))
      have hRn : R ℓ ≤ y ⟨n - 1, by omega⟩ := by
        dsimp [R]; split_ifs <;> exact hy (Fin.mk_le_mk.mpr (by omega))
      refine ⟨⟨hL0.trans hxL, hxR.trans hRn⟩, ?_⟩
      simp only [mem_iUnion, mem_Ioo, not_exists, not_and]; intro j hj h1 h2
      obtain ⟨t, rfl⟩ := exists_orderEmbOfFin_eq hj
      rcases le_or_gt ℓ.1 t.1 with hlt | hgt
      · have hR_le : R ℓ ≤ y ⟨(e t).1, by omega⟩ := by
          dsimp [R]; split_ifs with hm
          · exact hy (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp (e.monotone hlt)))
          · omega
        exact not_lt.mpr (hxR.trans hR_le) h1
      · have hL_ge : y ⟨(e t).1 + 1, by omega⟩ ≤ L ℓ := by
          dsimp [L]; split_ifs with h0
          · omega
          · exact hy (Fin.mk_le_mk.mpr
              (Nat.add_le_add_right (Fin.mk_le_mk.mp (e.monotone
                (Fin.le_def.mpr (Nat.le_sub_one_of_lt hgt)))) 1))
        exact not_lt.mpr (hL_ge.trans hxL) h2
  refine ⟨fun i ↦ L ⟨min i.1 m, by omega⟩, fun i ↦ R ⟨min i.1 m, by omega⟩, ?_⟩
  rw [hLR_eq]; ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨⟨ℓ.1, by omega⟩,
    by simpa [Nat.min_eq_left (Nat.lt_succ_iff.mp ℓ.2)] using h⟩,
    fun ⟨i, h⟩ ↦ ⟨⟨min i.1 m, by omega⟩, h⟩⟩

/-- `greedyUnionOfIntervals r P U` is a union of at most `r + 1` closed intervals. -/
theorem isUnionOfClosedIntervals_greedyUnionOfIntervals (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    IsUnionOfClosedIntervals (r + 1) (greedyUnionOfIntervals r P U) := by
  by_cases hn : n = 0
  · simp only [greedyUnionOfIntervals, hn, ↓reduceDIte]
    exact ⟨fun _ ↦ 1, fun _ ↦ 0, by ext x; simp⟩
  · simp only [greedyUnionOfIntervals, hn, ↓reduceDIte]
    have hcard : ((Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image
        (Tuple.sortDesc (fun i : Fin (n - 1) ↦ countIn U (Set.Ioo
          ((P ∘ Tuple.sort P) ⟨i.1, by omega⟩) ((P ∘ Tuple.sort P) ⟨i.1 + 1, by omega⟩))))).card ≤
        r := Finset.card_image_le.trans ((Finset.card_le_card_of_injOn Fin.val
      (fun _ hℓ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2)
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range r))
    exact isUnionOfClosedIntervals_sdiff_gaps (Nat.pos_of_ne_zero hn)
      (Tuple.monotone_sort P) _ hcard

/-- `greedyUnionOfIntervals r P U` is a union of at most `r + 1` intervals. -/
theorem isUnionOfIntervals_greedyUnionOfIntervals (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    IsUnionOfIntervals (r + 1) (greedyUnionOfIntervals r P U) :=
  (isUnionOfClosedIntervals_greedyUnionOfIntervals r P U).isUnionOfIntervals

/-- `greedyUnionOfIntervals r P U` is Borel measurable. -/
theorem measurableSet_greedyUnionOfIntervals (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    MeasurableSet (greedyUnionOfIntervals r P U) :=
  (isUnionOfClosedIntervals_greedyUnionOfIntervals r P U).measurableSet

/-- Number of largest gaps removed by repaired `alg:unions` (`thm:unionsOfIntervalsPAC`),
$r = \lceil 2 (k - 1) (2 / (\varepsilon s))^q \rceil$ (replacing $(k - 1) / \varepsilon$). -/
def setLearningNumRemoved (k : ℕ) (s q ε : ℝ) : ℕ :=
  Nat.ceil (2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q)

theorem setLearningNumRemoved_def (k : ℕ) (s q ε : ℝ) :
    setLearningNumRemoved k s q ε = Nat.ceil (2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q) := rfl

/-- Explicit polynomial sample size for repaired `thm:unionsOfIntervalsPAC`. -/
def setLearningSampleSize (k : ℕ) (s q ε δ : ℝ) : ℕ :=
  Nat.ceil (256 * (2 / (ε * s)) ^ (2 * q) *
    (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * (2 / (ε * s)) ^ (2 * q) + 1) +
      Real.log (4 / δ) + 1))

theorem setLearningSampleSize_def (k : ℕ) (s q ε δ : ℝ) :
    setLearningSampleSize k s q ε δ = Nat.ceil (256 * (2 / (ε * s)) ^ (2 * q) *
      (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * (2 / (ε * s)) ^ (2 * q) + 1) +
        Real.log (4 / δ) + 1)) := rfl

private lemma isUnionOfIntervals_biUnion_finset {ι : Type*} {F : Finset ι} {k : ℕ}
    (hk : F.card ≤ k) {I : ι → Set ℝ} (hI : ∀ i ∈ F, (I i).OrdConnected) :
    IsUnionOfIntervals k (⋃ i ∈ F, I i) := by
  classical
  let e := F.equivFin.symm
  refine ⟨fun j : Fin k ↦ if hj : j.1 < F.card then I (e ⟨j.1, hj⟩).1 else ∅, fun j ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hj
    · exact hI _ (e ⟨j.1, hj⟩).2
    · exact ordConnected_empty
  · ext x; simp only [mem_iUnion, exists_prop]; constructor
    · rintro ⟨i, hi, hxi⟩; let t := F.equivFin ⟨i, hi⟩; refine ⟨⟨t.1, t.2.trans_le hk⟩, ?_⟩
      dsimp only; split_ifs with hlt
      · simpa [t, e] using hxi
      · exact absurd t.2 hlt
    · rintro ⟨j, hj⟩
      by_cases hlt : j.1 < F.card
      · simp only [hlt, ↓reduceDIte] at hj; exact ⟨_, (e ⟨j.1, hlt⟩).2, hj⟩
      · simp [hlt] at hj

private lemma exists_gap_of_mem_Icc_sdiff_range {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hy : Monotone y) {x : ℝ} (hx_icc : x ∈ Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩))
    (hx_not : x ∉ Set.range y) :
    ∃ i : Fin (n - 1), x ∈ Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) := by
  classical
  let P : Fin n → Prop := fun m ↦ y m < x; set F := Finset.univ.filter P
  have h0F : ⟨0, hn⟩ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_ne hx_icc.1 fun h ↦ hx_not ⟨⟨0, hn⟩, h⟩⟩
  have hnF : ⟨n - 1, by omega⟩ ∉ F := fun h ↦ by linarith [(Finset.mem_filter.mp h).2, hx_icc.2]
  have hF_card : F.card = (Finset.univ.filter P).card := rfl
  have hc_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0F⟩
  have hc_lt : F.card < n := (Finset.card_lt_card
    (Finset.ssubset_univ_iff.mpr fun h ↦ hnF (by rw [h]; exact Finset.mem_univ _))).trans_eq
    (Finset.card_fin n)
  have ⟨hF_below, hnotF⟩ := finset_filter_downward P fun {a b} hab hb ↦ lt_of_le_of_lt (hy hab) hb
  rw [← hF_card] at hF_below hnotF
  refine ⟨⟨F.card - 1, by omega⟩,
    hF_below ⟨F.card - 1, by omega⟩ (Nat.sub_lt hc_pos zero_lt_one), ?_⟩
  convert lt_of_le_of_ne (not_lt.mp (hnotF hc_lt)) fun h ↦ hx_not ⟨⟨F.card, hc_lt⟩, h.symm⟩ using 2
  ext; simp; omega

/-- **Repaired `thm:unionsOfIntervalsPAC` (Conditioned on Sample-Size Constraints)**:
with $r = \lceil 2 (k - 1) (2 / (\varepsilon s))^q \rceil$ removed gaps, `greedyUnionOfIntervals`
achieves $\mu^\star(\hat{S} \triangle S^\star) \le \varepsilon$ and outputs a union of at most
$r + 1$ closed intervals with probability at least $1 - \delta$. -/
theorem measureReal_greedyUnionOfIntervals_symmDiff_le (μ μStar : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
    {s q : ℝ} (hsmooth : IsSmoothDistribution s q μ μStar) {k : ℕ} (hk : 1 ≤ k)
    {SStar : Set ℝ} (hS_int : IsUnionOfIntervals k SStar) (hS_pos : 0 < μStar.real SStar)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {n : ℕ} (hn_pos : 1 ≤ n)
    (hn_cheb : 8 ≤ (n : ℝ) * (ε / (2 * (piuTimeHorizon s q ε : ℝ))))
    (hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (piuTimeHorizon s q ε : ℝ)))) ≤ δ / 2)
    (hn_rad : 2 * √(2 * ((2 * k : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
      (ε * s / 2) ^ q / 4)
    (hn_uexp : Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2) ≤ δ / 2) :
    ∃ E : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
        (Measure.pi fun _ : Fin n ↦ μ)).real E ∧
      ∀ p ∈ E,
        μStar.real (symmDiff (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2)
          SStar) ≤ ε ∧
        IsUnionOfClosedIntervals (setLearningNumRemoved k s q ε + 1)
          (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2) := by
  classical
  let r := setLearningNumRemoved k s q ε; let T := piuTimeHorizon s q ε
  rcases hsmooth with ⟨hs0, _, hq1, hsm⟩
  have hS_ne : μStar SStar ≠ 0 := fun h0 ↦ by
    have : μStar.real SStar = 0 := by simp [Measure.real_def, h0]
    linarith
  have instPos : IsProbabilityMeasure μStar[|SStar] := cond_isProbabilityMeasure hS_ne
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  have hr_le_kT : r ≤ (k - 1) * T := Nat.ceil_le.mpr (by
    calc 2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q
        = ((k - 1 : ℕ) : ℝ) * (2 * (2 / (ε * s)) ^ q) := by ring
      _ ≤ ((k - 1 : ℕ) : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      _ = (((k - 1) * T : ℕ) : ℝ) := by push_cast; ring)
  let Pm := Measure.pi fun _ : Fin n ↦ μStar[|SStar]; let Um := Measure.pi fun _ : Fin n ↦ μ
  obtain ⟨E_P, hEP_meas, hEP_prob, hEP_good⟩ := exists_posSample_goodEvent μStar
    (hasVCDimLe_unionOfIntervalsClass k) (fun _ hH ↦ IsUnionOfIntervals.measurableSet hH)
    hS_int hS_pos (exists_countable_approx_unionOfIntervalsClass k)
    hε₀ hε₁ hn_pos hT_pos hn_cheb hn_exp
  obtain ⟨E_U, hEU_meas, hEU_prob, hEU_good⟩ :=
    measureReal_forall_unionOfIntervals_abs_empirical_sub_le μ (m := k) hn_pos
      (t := (ε * s / 2) ^ q / 4) (by positivity)
  refine ⟨E_P ×ˢ E_U, hEP_meas.prod hEU_meas, ?_, fun ⟨P, U⟩ ⟨hP_good, hU_good⟩ ↦ ?_⟩
  · have hEU_ge : 1 - δ / 2 ≤ Um.real E_U := by linarith
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def]
    nlinarith [show (0 : ℝ) ≤ Pm.real E_P from measureReal_nonneg,
      show Pm.real E_P ≤ 1 from measureReal_le_one,
      show (0 : ℝ) ≤ Um.real E_U from measureReal_nonneg,
      show Um.real E_U ≤ 1 from measureReal_le_one]
  · obtain ⟨hP_range, hP_sdiff⟩ := hEP_good P hP_good
    let Shat := greedyUnionOfIntervals r P U
    have hShat_int := isUnionOfClosedIntervals_greedyUnionOfIntervals r P U
    have hn0 : n ≠ 0 := by omega
    let y := P ∘ Tuple.sort P; have hy := Tuple.monotone_sort P
    let u : Fin (n - 1) → ℕ :=
      fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
    let removed := (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
    have hShat_eq : Shat = Set.Icc (y ⟨0, hn_pos⟩) (y ⟨n - 1, by omega⟩) \
        ⋃ j ∈ removed, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) := by
      dsimp only [Shat, greedyUnionOfIntervals]; split_ifs with h
      · exact absurd h hn0
      · rfl
    have hS_pos_err : μStar.real (SStar \ Shat) ≤ ε / 2 := by
      let m := removed.card; let e := removed.orderEmbOfFin rfl
      have hm_le : m ≤ (k - 1) * T := (Finset.card_image_le.trans
        ((Finset.card_le_card_of_injOn Fin.val (fun _ hℓ ↦ Finset.mem_range.mpr
          (Finset.mem_filter.mp hℓ).2) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq
            (Finset.card_range r))).trans hr_le_kT
      let block : Fin T → Finset (Fin (n - 1)) := fun t ↦ (Finset.univ.filter fun ℓ : Fin m ↦
        t.1 * (k - 1) ≤ ℓ.1 ∧ ℓ.1 < (t.1 + 1) * (k - 1)).image e
      let H : Fin T → Set ℝ := fun t ↦ Set.Icc (y ⟨0, hn_pos⟩) (y ⟨n - 1, by omega⟩) \
        ⋃ j ∈ block t, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)
      have hH_mem (t : Fin T) : H t ∈ unionOfIntervalsClass k := by
        have hbc : (block t).card ≤ k - 1 :=
          Finset.card_image_le.trans (((Finset.card_le_card_of_injOn Fin.val
            (t := Finset.Ico (t.1 * (k - 1)) ((t.1 + 1) * (k - 1)))
            (fun _ hℓ ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hℓ).2)
            (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Nat.card_Ico _ _)).trans_eq (by
              rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]))
        exact Nat.sub_add_cancel hk ▸
          (isUnionOfClosedIntervals_sdiff_gaps hn_pos hy (block t) hbc).isUnionOfIntervals
      have hsub_u : SStar \ Shat ⊆ ⋃ t : Fin T, (SStar \ H t) := fun x ⟨hxS, hxnot⟩ ↦ by
        by_contra hnot; simp only [mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not] at hnot
        apply hxnot; rw [hShat_eq]; refine ⟨(hnot ⟨0, hT_pos⟩ hxS).1, ?_⟩
        simp only [mem_iUnion, not_exists]; intro j hj hxj
        obtain ⟨ℓ, rfl⟩ := exists_orderEmbOfFin_eq hj
        have hk2 : 0 < k - 1 := Nat.pos_of_ne_zero fun hk0 ↦ by
          rw [hk0, zero_mul] at hm_le; exact absurd ℓ.isLt (by omega)
        exact (hnot ⟨ℓ.1 / (k - 1), Nat.div_lt_of_lt_mul (ℓ.isLt.trans_le hm_le)⟩ hxS).2
          (mem_iUnion₂.mpr ⟨e ℓ, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.div_mul_le_self _ _,
              by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hk2⟩), hxj⟩)
      exact measureReal_sdiff_le_half_eps_of_iUnion μStar hT_pos hsub_u fun t ↦
        hP_sdiff (H t) (hH_mem t) (fun i ↦ mem_sdiff_gaps_of_mem_range hn_pos P (block t) i)
    have hS_neg_err : μStar.real (Shat \ SStar) ≤ ε / 2 := by
      have hy_mem : ∀ i : Fin n, y i ∈ SStar := fun i ↦ hP_range (Tuple.sort P i)
      rcases eq_or_lt_of_le hk with rfl | hk2
      · obtain ⟨I, hI, hEq⟩ := hS_int
        have hsub : Shat ⊆ SStar := fun x hx ↦ by
          rw [hShat_eq] at hx; have h0 := hy_mem ⟨0, hn_pos⟩; have hn1 := hy_mem ⟨n - 1, by omega⟩
          rw [hEq, mem_iUnion] at h0 hn1 ⊢; obtain ⟨i0, h0'⟩ := h0; obtain ⟨i1, hn1'⟩ := hn1
          rw [Subsingleton.elim i0 i1] at h0'; exact ⟨i1, (hI i1).out h0' hn1' hx.1⟩
        rw [Set.sdiff_eq_empty.mpr hsub, measureReal_empty]; positivity
      · by_cases hrn : n - 1 ≤ r
        · have hsub : Shat ⊆ SStar := fun x hx ↦ by
            by_contra hxS; rw [hShat_eq] at hx
            obtain ⟨i, hxi⟩ := exists_gap_of_mem_Icc_sdiff_range hn_pos hy hx.1
              fun ⟨i, hi⟩ ↦ hxS (hi ▸ hy_mem i)
            exact hx.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_image.mpr ⟨(Tuple.sortDesc u).symm i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le ((Tuple.sortDesc u).symm i).2 hrn⟩, by simp⟩, hxi⟩)
          rw [Set.sdiff_eq_empty.mpr hsub, measureReal_empty]; positivity
        · have hr_lt : r < n - 1 := lt_of_not_ge hrn
          have hr_pos : 0 < r := Nat.ceil_pos.mpr (by
            have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk2
            positivity)
          have hr_card : removed.card = r := by
            rw [Finset.card_image_of_injective _ (Tuple.sortDesc u).injective,
              show Finset.univ.filter (fun ℓ : Fin (n - 1) ↦ ℓ.1 < r) =
                (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ ⟨j.1, j.2.trans hr_lt⟩ by
                ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h ↦ ⟨⟨ℓ.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
              Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
              Finset.card_univ, Fintype.card_fin]
          obtain ⟨I, hI, hS_eq⟩ := hS_int
          let G := Finset.univ.filter fun i : Fin (n - 1) ↦
            (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) \ SStar).Nonempty
          have hG_le : G.card ≤ k - 1 := by
            obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin k, y ⟨0, hn_pos⟩ ∈ I c₀ := by
              have := hy_mem ⟨0, hn_pos⟩; rwa [hS_eq, mem_iUnion] at this
            choose c hc using fun i : Fin (n - 1) ↦ by
              have := hy_mem ⟨i.1 + 1, by omega⟩; rwa [hS_eq, mem_iUnion] at this
            have hc_ne : ∀ i ∈ G, c i ≠ c₀ := fun i hi heq ↦
              let ⟨_, hz_ioo, hz_not⟩ := (Finset.mem_filter.mp hi).2
              hz_not (hS_eq ▸ mem_iUnion.mpr ⟨c₀, (hI c₀).out hc₀ (heq ▸ hc i)
                ⟨(hy (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hz_ioo.1.le, hz_ioo.2.le⟩⟩)
            have hc_inj : Set.InjOn c G := fun i₁ hi₁ i₂ hi₂ heq ↦ by
              by_contra hne; wlog hlt : i₁ < i₂ generalizing i₁ i₂
              · exact this i₂ hi₂ i₁ hi₁ heq.symm (Ne.symm hne)
                  (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
              obtain ⟨_, hz_ioo, hz_not⟩ := (Finset.mem_filter.mp hi₂).2
              exact hz_not (hS_eq ▸ mem_iUnion.mpr ⟨c i₁, (hI (c i₁)).out (hc i₁) (heq ▸ hc i₂)
                ⟨(hy (Fin.mk_le_mk.mpr hlt)).trans hz_ioo.1.le, hz_ioo.2.le⟩⟩)
            have hcard := Finset.card_le_card_of_injOn c
              (fun i hi ↦ Finset.mem_erase.mpr ⟨hc_ne i hi, Finset.mem_univ _⟩) hc_inj
            rwa [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
              Fintype.card_fin] at hcard
          let kept := Finset.univ \ removed
          let B_bad : Set ℝ := ⋃ i ∈ G ∩ kept, Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩)
          have hB_int : IsUnionOfIntervals k B_bad := isUnionOfIntervals_biUnion_finset
            ((Finset.card_le_card Finset.inter_subset_left).trans (hG_le.trans (Nat.sub_le k 1)))
            fun _ _ ↦ ordConnected_Ioo
          have hsub_B : Shat \ SStar ⊆ B_bad := fun x ⟨hxShat, hxS⟩ ↦ by
            rw [hShat_eq] at hxShat
            obtain ⟨i, hxi⟩ := exists_gap_of_mem_Icc_sdiff_range hn_pos hy hxShat.1
              fun ⟨i, hi⟩ ↦ hxS (hi ▸ hy_mem i)
            exact mem_iUnion₂.mpr ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨x, hxi, hxS⟩⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hrem ↦ hxShat.2 (mem_iUnion₂.mpr ⟨i, hrem, hxi⟩)⟩⟩, hxi⟩
          have hu_le : ∀ i ∈ kept, ∀ j ∈ removed, u i ≤ u j := fun i hi j hj ↦ by
            have hi_ge : r ≤ ((Tuple.sortDesc u).symm i).1 := by
              by_contra! hlt
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(Tuple.sortDesc u).symm i,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩)
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hj
            have hanti := Tuple.antitone_sortDesc u
              (Fin.le_def.mpr ((Finset.mem_filter.mp hℓ).2.le.trans hi_ge))
            exact (Equiv.apply_symm_apply (Tuple.sortDesc u) i) ▸ hanti
          have hfilter_eq (A : Set ℝ) [DecidablePred fun j : Fin n ↦ U j ∈ A] :
              (Finset.univ.filter fun j : Fin n ↦ U j ∈ A).card = countIn U A := by
            rw [countIn]; exact Finset.card_bij (fun a _ ↦ a) (fun _ h ↦ by simpa using h)
              (fun _ _ _ _ h ↦ h) (fun b hb ↦ ⟨b, by simpa using hb, rfl⟩)
          have hsum_rem : ∑ j ∈ removed, u j ≤ n := by
            let slot : Fin (n - 1) → Finset (Fin n) := fun j ↦ Finset.univ.filter
              fun ℓ : Fin n ↦ U ℓ ∈ Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)
            have hdisj : Set.PairwiseDisjoint (↑removed : Set (Fin (n - 1))) slot := by
              intro j₁ hj₁ j₂ hj₂ hne; change Disjoint (slot j₁) (slot j₂)
              rw [Finset.disjoint_left]; intro ℓ h1 h2
              wlog hlt : j₁ < j₂ generalizing j₁ j₂
              · exact this hj₂ hj₁ (Ne.symm hne) h2 h1
                  (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
              have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
              linarith [hy (show ⟨j₁.1 + 1, by omega⟩ ≤ (⟨j₂.1, by omega⟩ : Fin n) from
                Fin.mk_le_mk.mpr hlt), hm1.2, hm2.1]
            have hcard_eq : ∑ j ∈ removed, u j = (removed.biUnion slot).card := by
              rw [Finset.card_biUnion hdisj]
              exact Finset.sum_congr rfl fun j _ ↦ (hfilter_eq _).symm
            exact hcard_eq ▸ (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
          have hcnt_B : countIn U B_bad ≤ ∑ i ∈ G ∩ kept, u i := by
            rw [← hfilter_eq B_bad]
            refine (Finset.card_le_card fun _ hℓ ↦ ?_).trans
              (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun j _ ↦ hfilter_eq _))
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hℓ).2
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
          have hr_mul : r * countIn U B_bad ≤ (k - 1) * n := calc
            r * countIn U B_bad ≤ r * ∑ i ∈ G ∩ kept, u i := Nat.mul_le_mul_left r hcnt_B
            _ = ∑ i ∈ G ∩ kept, removed.card * u i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ hr_card ▸ rfl
            _ ≤ ∑ i ∈ G ∩ kept, ∑ j ∈ removed, u j := Finset.sum_le_sum fun i hi ↦ by
                rw [← smul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun j hj ↦ hu_le i (Finset.mem_inter.mp hi).2 j hj
            _ ≤ ∑ _i ∈ G ∩ kept, n := Finset.sum_le_sum fun _ _ ↦ hsum_rem
            _ = (G ∩ kept).card * n := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (k - 1) * n :=
                Nat.mul_le_mul_right n ((Finset.card_le_card Finset.inter_subset_left).trans hG_le)
          have hemp_B : empiricalExpectation U (B_bad.indicator 1) ≤ (ε * s / 2) ^ q / 2 := by
            rw [empiricalExpectation_indicator_eq_countIn, inv_mul_eq_div,
              div_le_iff₀ (by exact_mod_cast hn_pos)]
            have hk_le : ((k - 1 : ℕ) : ℝ) ≤ ((ε * s / 2) ^ q / 2) * (r : ℝ) := by
              have hinv : ((ε * s / 2) ^ q / 2) * (2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q) =
                  ((k - 1 : ℕ) : ℝ) := by
                rw [show ((ε * s / 2) ^ q / 2) * (2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q) =
                  ((k - 1 : ℕ) : ℝ) * ((ε * s / 2) ^ q * (2 / (ε * s)) ^ q) by ring,
                  ← Real.mul_rpow (by positivity) (by positivity),
                  show ε * s / 2 * (2 / (ε * s)) = 1 by field_simp, Real.one_rpow, mul_one]
              exact hinv ▸ mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
            exact le_of_mul_le_mul_left (((by exact_mod_cast hr_mul : (r : ℝ) *
              (countIn U B_bad : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (n : ℝ)).trans
              (mul_le_mul_of_nonneg_right hk_le (by positivity))).trans_eq (by ring))
              (by exact_mod_cast hr_pos)
          have hdisc := (abs_le.mp (hEU_good U hU_good B_bad hB_int)).1
          have hB_mu : μ.real B_bad ≤ (ε * s / 2) ^ q := by
            have hdisc' :
                -(2 * √(2 * ((2 * k : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
                  (ε * s / 2) ^ q / 4) ≤
                  empiricalExpectation U (B_bad.indicator 1) - μ.real B_bad := by
              convert hdisc
            linarith [hemp_B, hdisc', hn_rad]
          exact (measureReal_mono hsub_B (measure_ne_top μStar _)).trans
            (smoothness_le_half_eps μ μStar hs0 hε₀.le hq1 hsm hB_int.measurableSet hB_mu)
    refine ⟨?_, hShat_int⟩
    rw [symmDiff_def]; exact (measureReal_union_le _ _).trans (by linarith)

/-- **Repaired `thm:unionsOfIntervalsPAC` (Explicit Polynomial Sample Complexity)**:
for $k \ge 1$, $(s, q)$-smooth $(\mu, \mu^\star)$, $\varepsilon \in (0, 1/2)$, $\delta \in (0, 1)$,
and $n \ge \mathrm{setLearningSampleSize}(k, s, q, \varepsilon, \delta)$, `greedyUnionOfIntervals`
outputs a union of at most $r + 1$ closed intervals with error $\le \varepsilon$ w.p.
$\ge 1 - \delta$. -/
theorem measureReal_greedyUnionOfIntervals_symmDiff_le_of_sampleSize (μ μStar : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
    {s q : ℝ} (hsmooth : IsSmoothDistribution s q μ μStar) {k : ℕ} (hk : 1 ≤ k)
    {SStar : Set ℝ} (hS_int : IsUnionOfIntervals k SStar) (hS_pos : 0 < μStar.real SStar)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {n : ℕ} (hn : setLearningSampleSize k s q ε δ ≤ n) :
    ∃ E : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
        (Measure.pi fun _ : Fin n ↦ μ)).real E ∧
      ∀ p ∈ E,
        μStar.real (symmDiff (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2)
          SStar) ≤ ε ∧
        IsUnionOfClosedIntervals (setLearningNumRemoved k s q ε + 1)
          (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2) := by
  rcases hsmooth with ⟨hs0, hs1, hq1, hsm⟩
  let L : ℝ := (2 / (ε * s)) ^ q
  have hεs : ε * s < 1 / 2 := by nlinarith
  have hL_ge : 2 / (ε * s) ≤ L := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by
      linarith [(lt_div_iff₀ (by positivity : 0 < ε * s)).mpr (by linarith : 4 * (ε * s) < 2)]) hq1)
  have h4L : 4 < L := ((lt_div_iff₀ (by positivity)).mpr (by linarith)).trans_le hL_ge
  have hL_sq : (2 / (ε * s)) ^ (2 * q) = L ^ 2 := by
    dsimp [L]; rw [show 2 * q = q * 2 by ring, Real.rpow_mul (by positivity), Real.rpow_two]
  have hε_ge : 2 / L ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
    have := mul_le_mul_of_nonneg_left hL_ge (by positivity : 0 ≤ ε * s)
    rw [mul_div_cancel₀ _ (by positivity)] at this; nlinarith)
  let T := piuTimeHorizon s q ε
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < 2 * L)
  have hT_lt : (T : ℝ) < 9 / 4 * L := by
    have hceil : (T : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L)
    linarith
  have hεT_ge : 4 / (9 * L ^ 2) ≤ ε / (2 * (T : ℝ)) := by
    calc 4 / (9 * L ^ 2) = (2 / L) / (2 * (9 / 4 * L)) := by field_simp
      _ ≤ ε / (2 * (9 / 4 * L)) := div_le_div_of_nonneg_right hε_ge (by positivity)
      _ ≤ ε / (2 * (T : ℝ)) := div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_big : 0 ≤ Real.log (1536 * (k : ℝ) * L ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [h4L.le])
  have hlog4_pos : 0 < Real.log (4 / δ) := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).trans
    (Real.log_lt_log (by norm_num) ((lt_div_iff₀ hδ₀).mpr (by linarith)))
  have hn_ge_raw : 256 * L ^ 2 *
      (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) + Real.log (4 / δ) + 1) ≤ (n : ℝ) := by
    dsimp only [setLearningSampleSize] at hn; rw [hL_sq] at hn
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hn_L2 : 256 * L ^ 2 ≤ (n : ℝ) := (le_mul_of_one_le_right (by positivity)
    (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ)) hlog_big])).trans hn_ge_raw
  have hL2_16 : 16 ≤ L ^ 2 := by nlinarith
  have hn_pos : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  let c : ℝ := 1 / (128 * L ^ 2)
  have hkey : (2 * k : ℝ) * Real.log (2 * (n : ℝ) + 1) + Real.log (4 / δ) ≤ c * (n : ℝ) := by
    refine mul_log_two_mul_add_one_add_le (by linarith) (by positivity) hn_pos ?_
    rw [show 2 / c = 256 * L ^ 2 by dsimp [c]; field_simp; ring,
      show 6 * (2 * k : ℝ) / c + 1 = 1536 * (k : ℝ) * L ^ 2 + 1 by dsimp [c]; field_simp; ring]
    nlinarith [show 0 ≤ 256 * L ^ 2 by positivity]
  have hn_cheb : 8 ≤ (n : ℝ) * (ε / (2 * (T : ℝ))) :=
    (show (8 : ℝ) ≤ (256 * L ^ 2) * (4 / (9 * L ^ 2)) by
      rw [show (256 * L ^ 2) * (4 / (9 * L ^ 2)) = 1024 / 9 by field_simp; ring]; norm_num).trans
      (mul_le_mul hn_L2 hεT_ge (by positivity) (by positivity))
  have hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ)))) ≤ δ / 2 := by
    have hlog2 := Real.log_two_gt_d9
    have hc_le : c ≤ (Real.log 2 / 2) * (ε / (2 * (T : ℝ))) := by
      have h1 : c ≤ (0.69 / 2) * (4 / (9 * L ^ 2)) := by
        change 1 / (128 * L ^ 2) ≤ (0.69 / 2) * (4 / (9 * L ^ 2))
        rw [show (0.69 / 2 : ℝ) * (4 / (9 * L ^ 2)) = 1.38 / (9 * L ^ 2) by ring]
        exact div_le_div₀ (by positivity) (by norm_num) (by positivity) (by nlinarith)
      exact h1.trans (mul_le_mul (by linarith) hεT_ge (by positivity) (by positivity))
    have hlog_bound : Real.log (2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
        Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ))))) ≤ Real.log (δ / 2) := by
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
        Real.log_mul two_ne_zero (pow_ne_zero _ (by positivity)), Real.log_pow]; push_cast
      have hlog4_eq : Real.log (4 / δ) = Real.log 2 - Real.log (δ / 2) := by
        rw [show (4 : ℝ) / δ = 2 / (δ / 2) by field_simp; ring,
          Real.log_div two_ne_zero (by positivity)]
      have hcn := (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)).trans_eq (by ring :
        ((Real.log 2 / 2) * (ε / (2 * (T : ℝ)))) * (n : ℝ) =
          (Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ))))
      linarith
    exact (Real.exp_log (by positivity)).symm.trans_le
      ((Real.exp_le_exp.mpr hlog_bound).trans_eq (Real.exp_log (by positivity)))
  have hLinv : (ε * s / 2) ^ q = L⁻¹ := by
    dsimp [L]; rw [← Real.inv_rpow (by positivity), inv_div]
  have hn_rad : 2 * √(2 * ((2 * k : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
      (ε * s / 2) ^ q / 4 := by
    have hlog2_le : Real.log 2 ≤ Real.log (4 / δ) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ hδ₀).mpr (by linarith))
    have hinner : ((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 ≤ c * (n : ℝ) := by
      push_cast; linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by linarith : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1)) (by positivity : 0 ≤ 2 * (k : ℝ))]
    have hinner_nn :
        0 ≤ 2 * (((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
      have := Real.log_nonneg one_le_two; positivity
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hinner_nn, hLinv, div_pow, inv_pow]
    calc (2 : ℝ) ^ 2 * (2 * (((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ))
        = 8 * (((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ) := by ring
      _ ≤ 8 * (c * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner (by norm_num)) (by positivity)
      _ = (L ^ 2)⁻¹ / 4 ^ 2 := by dsimp [c]; field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring
  have hn_uexp : Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2) ≤ δ / 2 := by
    have hlog2δ_nn : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    have hlog2δ : Real.log (2 / δ) ≤ Real.log (4 / δ) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hδ₀.le)
    have hlog_le_sum : Real.log (2 / δ) ≤
        2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) + Real.log (4 / δ) + 1 := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ)) hlog_big]
    have h1 : 256 * L ^ 2 * Real.log (2 / δ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_le_sum (by positivity)).trans hn_ge_raw
    have h32 : 32 * (L ^ 2 * Real.log (2 / δ)) ≤ 256 * L ^ 2 * Real.log (2 / δ) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ L ^ 2) hlog2δ_nn]
    have h_div : Real.log (2 / δ) ≤ (n : ℝ) / (8 * L ^ 2) := (le_div_iff₀ (by positivity)).mpr
      (by linarith)
    have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
    calc Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2)
        = Real.exp (-((n : ℝ) / (8 * L ^ 2))) := by congr 1; rw [hLinv, div_pow, inv_pow]; ring
      _ ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := Real.exp_log (by positivity)
  exact measureReal_greedyUnionOfIntervals_symmDiff_le μ μStar ⟨hs0, hs1, hq1, hsm⟩ hk hS_int
    hS_pos hε₀ hε₁ hn_pos hn_cheb hn_exp hn_rad hn_uexp

end GreedySetLearning

end Papers.arxiv_2602_12534

end
