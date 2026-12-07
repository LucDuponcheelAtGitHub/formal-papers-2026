module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Cotton, "Marginally Useful: An
   Information-Gap Identity in Conformal Prediction", arXiv:2608.07479 (v2),
   https://arxiv.org/abs/2608.07479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Split Conformal Prediction Setup and Finite-Sample Marginal Coverage

Formalizes Sections 1, 2, and 4 (normalized residual score) of Peter Cotton,
*Marginally Useful: An Information-Gap Identity in Split Conformal Prediction*
(`arXiv:2608.07479v2`):

1. Nonconformity scores: the canonical absolute-residual regression score
   $s(x, y) = |y - \hat{\mu}(x)|$ and the heteroscedastic normalized residual score
   $s_{\mathrm{norm}}(x, y) = |y - \hat{\mu}(x)| / \hat{\sigma}(x)$.
2. The split-conformal quantile $\hat{q} = s_{(k)}$ with $k = \lceil (n+1)(1-\alpha) \rceil$
   (taking $\hat{q} = +\infty$ when $k > n$) and the split-conformal prediction set
   $C_\alpha(x) = \{y : s(x, y) \le \hat{q}\}$, together with its closed-interval form
   $[\hat{\mu}(x) - \hat{q},\, \hat{\mu}(x) + \hat{q}]$ for absolute residuals and
   $[\hat{\mu}(x) - \hat{q}\hat{\sigma}(x),\, \hat{\mu}(x) + \hat{q}\hat{\sigma}(x)]$ for
   normalized residuals.
3. The finite-sample distribution-free marginal coverage guarantee
   $\mathbb{P}(Y_{n+1} \in C_\alpha(X_{n+1})) \ge 1 - \alpha$ under exchangeability of
   $(X_i, Y_i)_{i=1}^{n+1}$.

## Main declarations

* `Papers.arxiv_2608_07479.absResidualScore`: canonical absolute-residual score
  $s(x, y) = |y - \hat{\mu}(x)|$.
* `Papers.arxiv_2608_07479.normalizedResidualScore`: heteroscedastic normalized residual score
  $s_{\mathrm{norm}}(x, y) = |y - \hat{\mu}(x)| / \hat{\sigma}(x)$.
* `Papers.arxiv_2608_07479.conformalRank`, `Papers.arxiv_2608_07479.splitConformalQuantile`:
  rank index $k = \lceil (n+1)(1-\alpha) \rceil$ and split-conformal order-statistic threshold
  $\hat{q} \in \overline{\mathbb{R}}$.
* `Papers.arxiv_2608_07479.splitConformalSet`,
  `Papers.arxiv_2608_07479.splitConformalPredictionSet`: split-conformal prediction set
  $C_\alpha(x)$.
* `Papers.arxiv_2608_07479.splitConformalSet_absResidual_eq_Icc`,
  `Papers.arxiv_2608_07479.splitConformalSet_normalizedResidual_eq_Icc`: closed-interval
  characterizations of $C_\alpha(x)$.
* `Papers.arxiv_2608_07479.splitConformal_marginal_coverage`: finite-sample marginal coverage
  guarantee $\mathbb{P}(Y_{n+1} \in C_\alpha(X_{n+1})) \ge 1 - \alpha$ under exchangeability.

## Source correspondence

* Eq. (1) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.splitConformal_marginal_coverage`.
* Eq. (2) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.conformalRank`, `Papers.arxiv_2608_07479.splitConformalQuantile`.
* Eq. (3) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.splitConformalSet`,
  `Papers.arxiv_2608_07479.splitConformalPredictionSet`,
  `Papers.arxiv_2608_07479.splitConformalSet_absResidual_eq_Icc`.
* Section 4 (Discussion) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.normalizedResidualScore`,
  `Papers.arxiv_2608_07479.splitConformalSet_normalizedResidual_eq_Icc`.

## Formalization Notes

* `splitConformalQuantile` takes values in `EReal` so that edge cases $k > n$ ($\hat{q} = +\infty$)
  and $k = 0$ ($\hat{q} = -\infty$) are handled without partiality.
* `splitConformal_marginal_coverage` assumes `0 ≤ αLevel` so that $1 - \alpha \le 1$ when $k > n$.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2608_07479

section ScoresAndSets

/-- Canonical regression absolute-residual nonconformity score $s(x, y) = |y - \hat{\mu}(x)|$. -/
def absResidualScore {α : Type*} (μHat : α → ℝ) (x : α) (y : ℝ) : ℝ :=
  |y - μHat x|

theorem absResidualScore_def {α : Type*} (μHat : α → ℝ) :
    absResidualScore μHat = fun x y ↦ |y - μHat x| := by
  delta absResidualScore
  rfl

@[simp]
theorem absResidualScore_apply {α : Type*} (μHat : α → ℝ) (x : α) (y : ℝ) :
    absResidualScore μHat x y = |y - μHat x| := by
  delta absResidualScore
  rfl

/-- Heteroscedastic normalized residual nonconformity score
$s_{\mathrm{norm}}(x, y) = |y - \hat{\mu}(x)| / \hat{\sigma}(x)$. -/
noncomputable def normalizedResidualScore {α : Type*} (μHat σHat : α → ℝ) (x : α) (y : ℝ) : ℝ :=
  |y - μHat x| / σHat x

theorem normalizedResidualScore_def {α : Type*} (μHat σHat : α → ℝ) :
    normalizedResidualScore μHat σHat = fun x y ↦ |y - μHat x| / σHat x := by
  delta normalizedResidualScore
  rfl

@[simp]
theorem normalizedResidualScore_apply {α : Type*} (μHat σHat : α → ℝ) (x : α) (y : ℝ) :
    normalizedResidualScore μHat σHat x y = |y - μHat x| / σHat x := by
  delta normalizedResidualScore
  rfl

/-- Conformal order-statistic rank $k = \lceil (n + 1)(1 - \alpha) \rceil$. -/
noncomputable def conformalRank (n : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil (((n : ℝ) + 1) * (1 - α))

theorem conformalRank_def (n : ℕ) (α : ℝ) :
    conformalRank n α = Nat.ceil (((n : ℝ) + 1) * (1 - α)) := by
  delta conformalRank
  rfl

/-- When $\alpha < 1$, the conformal rank $k = \lceil (n + 1)(1 - \alpha) \rceil$ is at least $1$.
-/
theorem one_le_conformalRank (n : ℕ) {α : ℝ} (hα : α < 1) : 1 ≤ conformalRank n α := by
  rw [conformalRank_def, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  exact mul_pos hn h1

/-- Normalized conformal rank satisfies $1 - \alpha \le \frac{k}{n + 1}$. -/
theorem one_sub_le_conformalRank_div (n : ℕ) (α : ℝ) :
    1 - α ≤ (conformalRank n α : ℝ) / ((n : ℝ) + 1) := by
  rw [conformalRank_def]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hn, mul_comm]
  exact Nat.le_ceil _

/-- Split-conformal quantile threshold $\hat{q} \in \overline{\mathbb{R}}$: the $k$-th order
statistic $s_{(k)}$ of $(s_1, \dots, s_n)$ when $1 \le k \le n$, $+\infty$ (`⊤`) when $k > n$,
and $-\infty$ (`⊥`) when $k = 0$. -/
noncomputable def splitConformalQuantile {n : ℕ} (sCal : Fin n → ℝ) (α : ℝ) : EReal :=
  if h0 : conformalRank n α = 0 then ⊥
  else if hn : conformalRank n α ≤ n then
    ((TauCeti.orderStatistic
      (⟨conformalRank n α - 1,
        lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one) hn⟩ : Fin n)
      sCal : ℝ) : EReal)
  else ⊤

theorem splitConformalQuantile_def {n : ℕ} (sCal : Fin n → ℝ) (α : ℝ) :
    splitConformalQuantile sCal α =
      if h0 : conformalRank n α = 0 then ⊥
      else if hn : conformalRank n α ≤ n then
        ((TauCeti.orderStatistic
          (⟨conformalRank n α - 1,
            lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one) hn⟩ : Fin n)
          sCal : ℝ) : EReal)
      else ⊤ := by
  delta splitConformalQuantile
  rfl

/-- Split-conformal prediction set $C_{\hat{q}}(x) = \{y : s(x, y) \le \hat{q}\}$ at threshold
$\hat{q} \in \overline{\mathbb{R}}$. -/
def splitConformalSet {α Y : Type*} (s : α → Y → ℝ) (qHat : EReal) (x : α) : Set Y :=
  {y | (s x y : EReal) ≤ qHat}

@[simp]
theorem mem_splitConformalSet_iff {α Y : Type*} (s : α → Y → ℝ) (qHat : EReal) (x : α) (y : Y) :
    y ∈ splitConformalSet s qHat x ↔ (s x y : EReal) ≤ qHat := by
  delta splitConformalSet
  rfl

@[simp]
theorem splitConformalSet_top {α Y : Type*} (s : α → Y → ℝ) (x : α) :
    splitConformalSet s ⊤ x = univ := by
  ext y
  simp

@[simp]
theorem splitConformalSet_bot {α Y : Type*} (s : α → Y → ℝ) (x : α) :
    splitConformalSet s ⊥ x = ∅ := by
  ext y
  simp

@[simp]
theorem splitConformalSet_coe {α Y : Type*} (s : α → Y → ℝ) (q : ℝ) (x : α) :
    splitConformalSet s (q : EReal) x = {y | s x y ≤ q} := by
  ext y
  simp [EReal.coe_le_coe_iff]

/-- Split-conformal prediction set $C_\alpha(x)$ constructed from calibration pairs
$(X_1, Y_1), \dots, (X_n, Y_n)$ at miscoverage level $\alpha$. -/
noncomputable def splitConformalPredictionSet {α Y : Type*} (s : α → Y → ℝ) {n : ℕ}
    (cal : Fin n → α × Y) (αLevel : ℝ) (x : α) : Set Y :=
  splitConformalSet s (splitConformalQuantile (fun i ↦ s (cal i).1 (cal i).2) αLevel) x

theorem splitConformalPredictionSet_def {α Y : Type*} (s : α → Y → ℝ) {n : ℕ}
    (cal : Fin n → α × Y) (αLevel : ℝ) (x : α) :
    splitConformalPredictionSet s cal αLevel x =
      splitConformalSet s (splitConformalQuantile (fun i ↦ s (cal i).1 (cal i).2) αLevel) x := by
  delta splitConformalPredictionSet
  rfl

/-- For the absolute-residual score $s(x, y) = |y - \hat{\mu}(x)|$ and any finite threshold
$q \in \mathbb{R}$, the split-conformal prediction set is the closed interval
$[\hat{\mu}(x) - q,\, \hat{\mu}(x) + q]$. -/
theorem splitConformalSet_absResidual_eq_Icc {α : Type*} (μHat : α → ℝ) (q : ℝ) (x : α) :
    splitConformalSet (absResidualScore μHat) (q : EReal) x = Icc (μHat x - q) (μHat x + q) := by
  ext y
  simp only [splitConformalSet_coe, mem_ofPred_eq, absResidualScore_apply, mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- For the heteroscedastic normalized residual score
$s_{\mathrm{norm}}(x, y) = |y - \hat{\mu}(x)| / \hat{\sigma}(x)$ with $\hat{\sigma}(x) > 0$
and finite threshold $q \in \mathbb{R}$, the split-conformal prediction set is the scaled closed
interval $[\hat{\mu}(x) - q \hat{\sigma}(x),\, \hat{\mu}(x) + q \hat{\sigma}(x)]$. -/
theorem splitConformalSet_normalizedResidual_eq_Icc {α : Type*} (μHat σHat : α → ℝ)
    {x : α} (hσ : 0 < σHat x) (q : ℝ) :
    splitConformalSet (normalizedResidualScore μHat σHat) (q : EReal) x =
      Icc (μHat x - q * σHat x) (μHat x + q * σHat x) := by
  ext y
  simp only [splitConformalSet_coe, mem_ofPred_eq, normalizedResidualScore_apply, div_le_iff₀ hσ,
    mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

end ScoresAndSets

section MarginalCoverage

private noncomputable def strictlyBelowCount {m : ℕ} (u : Fin m → ℝ) (idx : Fin m) : ℕ :=
  Finset.card (Finset.univ.filter (fun j : Fin m ↦ u j < u idx))

private lemma card_strictlyBelowCount_lt_ge {m : ℕ} (u : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    k ≤ Finset.card (Finset.univ.filter (fun idx : Fin m ↦ strictlyBelowCount u idx < k)) := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort u
  let emb : Fin k → Fin m := fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hk⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact Fin.ext (Fin.mk.inj (σ.injective hab))
  have hsub : Finset.image emb Finset.univ ⊆
      Finset.univ.filter (fun idx : Fin m ↦ strictlyBelowCount u idx < k) := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨r, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [strictlyBelowCount, emb]
    let rFin : Fin m := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
    have hsub2 : Finset.univ.filter (fun j : Fin m ↦ u j < u (σ rFin)) ⊆
        Finset.univ.filter (fun j : Fin m ↦ (σ.symm j : ℕ) < r.1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      push Not at hle
      have hmono := Tuple.monotone_sort u (show rFin ≤ σ.symm j from hle)
      simp only [Function.comp_apply, σ, Equiv.apply_symm_apply] at hmono
      linarith
    have hcard : Finset.card (Finset.univ.filter (fun j : Fin m ↦ (σ.symm j : ℕ) < r.1)) ≤ r.1 := by
      have himg : Finset.univ.filter (fun j : Fin m ↦ (σ.symm j : ℕ) < r.1) ⊆
          Finset.image (fun t : Fin r.1 ↦ σ ⟨t.1, lt_trans t.2 rFin.2⟩) Finset.univ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_image.mpr ⟨⟨(σ.symm j : ℕ), hj⟩, Finset.mem_univ _, ?_⟩
        simp [σ]
      calc Finset.card (Finset.univ.filter (fun j : Fin m ↦ (σ.symm j : ℕ) < r.1))
        _ ≤ Finset.card
              (Finset.image (fun t : Fin r.1 ↦ σ ⟨t.1, lt_trans t.2 rFin.2⟩) Finset.univ) :=
          Finset.card_le_card himg
        _ ≤ Finset.card (Finset.univ : Finset (Fin r.1)) := Finset.card_image_le
        _ = r.1 := Finset.card_fin r.1
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub2) hcard) r.2
  calc k
    _ = Finset.card (Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
    _ = Finset.card (Finset.image emb Finset.univ) :=
      (Finset.card_image_of_injective Finset.univ hemb_inj).symm
    _ ≤ Finset.card (Finset.univ.filter (fun idx : Fin m ↦ strictlyBelowCount u idx < k)) :=
      Finset.card_le_card hsub

private lemma le_orderStatistic_of_strictlyBelowCount_lt {n k : ℕ} (u : Fin (n + 1) → ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hcnt : strictlyBelowCount u (Fin.last n) < k) :
    u (Fin.last n) ≤
      TauCeti.orderStatistic
        (⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hkn⟩ : Fin n)
        (fun i : Fin n ↦ u i.castSucc) := by
  by_contra hlt
  push Not at hlt
  rw [TauCeti.orderStatistic_lt_iff] at hlt
  have hsub : Finset.image Fin.castSucc
      (Finset.univ.filter (fun i : Fin n ↦ u i.castSucc < u (Fin.last n))) ⊆
      Finset.univ.filter (fun j : Fin (n + 1) ↦ u j < u (Fin.last n)) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  have hcard :
      Finset.card (Finset.univ.filter (fun i : Fin n ↦ u i.castSucc < u (Fin.last n))) ≤
        strictlyBelowCount u (Fin.last n) := by
    rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    exact Finset.card_le_card hsub
  exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le hlt hcard) (Nat.le_sub_one_of_lt hcnt))

private lemma strictlyBelowCount_perm {m : ℕ} (u : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (idx : Fin m) :
    strictlyBelowCount (fun i ↦ u (σ i)) idx = strictlyBelowCount u (σ idx) := by
  simp only [strictlyBelowCount]
  refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hj

private lemma measurableSet_strictlyBelowCount_lt {m : ℕ} (k : ℕ) (idx : Fin m) :
    MeasurableSet {u : Fin m → ℝ | strictlyBelowCount u idx < k} := by
  have hmeas : Measurable (fun u : Fin m → ℝ ↦ strictlyBelowCount u idx) := by
    classical
    simp only [strictlyBelowCount, Finset.card_filter]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply idx))
      measurable_const measurable_const
  exact hmeas measurableSet_Iio

private lemma exchangeableAt_scores {Ω α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace Y] {P : Measure Ω} {Z : ℕ → Ω → α × Y} {n : ℕ}
    (hExch : TauCeti.Probability.ExchangeableAt P Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {s : α → Y → ℝ} (hs : Measurable (Function.uncurry s)) :
    TauCeti.Probability.ExchangeableAt P (fun i ω ↦ s (Z i ω).1 (Z i ω).2) (n + 1) := by
  intro σ
  let f : (Fin (n + 1) → α × Y) → (Fin (n + 1) → ℝ) :=
    fun w i ↦ s (w i).1 (w i).2
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun i ↦ hs.comp (measurable_pi_apply i)
  have h1 : TauCeti.Probability.blockLaw P (fun i ω ↦ s (Z i ω).1 (Z i ω).2)
      (fun i : Fin (n + 1) ↦ (σ i).val) =
      (TauCeti.Probability.blockLaw P Z (fun i : Fin (n + 1) ↦ (σ i).val)).map f := by
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_map hf (measurable_pi_iff.mpr fun i ↦ hZ (σ i))]
    rfl
  have h2 : TauCeti.Probability.prefixLaw P (fun i ω ↦ s (Z i ω).1 (Z i ω).2) (n + 1) =
      (TauCeti.Probability.prefixLaw P Z (n + 1)).map f := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_map hf (measurable_pi_iff.mpr fun i ↦ hZ i)]
    rfl
  rw [h1, h2, hExch σ]

private lemma lintegral_sum_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    (∫⁻ ω, Finset.sum s (fun i ↦ (E i).indicator (1 : Ω → ℝ≥0∞) ω) ∂P) =
      Finset.sum s (fun i ↦ P (E i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ Finset.sum (insert a s) (fun i ↦ (E i).indicator (1 : Ω → ℝ≥0∞) ω)) =
        fun ω ↦ (E a).indicator (1 : Ω → ℝ≥0∞) ω +
          Finset.sum s (fun i ↦ (E i).indicator (1 : Ω → ℝ≥0∞) ω) := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.lintegral_add_left
      (f := (E a).indicator (1 : Ω → ℝ≥0∞))
      (measurable_const.indicator (hE a (Finset.mem_insert_self a s))),
      lintegral_indicator_one (hE a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Finite-sample split-conformal marginal coverage guarantee**: if
$(X_1, Y_1), \dots, (X_{n+1}, Y_{n+1})$ are finitely exchangeable random pairs under a probability
measure $P$ and $s : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$ is jointly measurable, then
for every $\alpha \ge 0$,
$$P\big(Y_{n+1} \in C_\alpha(X_{n+1})\big) \ge 1 - \alpha.$$ -/
theorem splitConformal_marginal_coverage {Ω α Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α × Y} {n : ℕ}
    (hExch : TauCeti.Probability.ExchangeableAt P Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {s : α → Y → ℝ} (hs : Measurable (Function.uncurry s)) {αLevel : ℝ} (hα0 : 0 ≤ αLevel) :
    ENNReal.ofReal (1 - αLevel) ≤
      P {ω | (Z (Fin.last n) ω).2 ∈
        splitConformalPredictionSet s (fun i : Fin n ↦ Z i.castSucc ω) αLevel
          (Z (Fin.last n) ω).1} := by
  by_cases hk0 : conformalRank n αLevel = 0
  · rw [conformalRank_def, Nat.ceil_eq_zero] at hk0
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hα : 1 - αLevel ≤ 0 := nonpos_of_mul_nonpos_right hk0 hn
    rw [ENNReal.ofReal_of_nonpos hα]
    exact bot_le
  · by_cases hkn : conformalRank n αLevel ≤ n
    · let k := conformalRank n αLevel
      let S : ℕ → Ω → ℝ := fun i ω ↦ s (Z i ω).1 (Z i ω).2
      have hS_meas : ∀ i : Fin (n + 1), Measurable (S i.val) :=
        fun i ↦ hs.comp (hZ i)
      have hS_exch : TauCeti.Probability.ExchangeableAt P S (n + 1) :=
        exchangeableAt_scores hExch hZ hs
      let E : Fin (n + 1) → Set Ω :=
        fun m ↦ {ω | strictlyBelowCount (fun i : Fin (n + 1) ↦ S i.val ω) m < k}
      have hE_meas : ∀ m : Fin (n + 1), MeasurableSet (E m) :=
        fun m ↦ (measurable_pi_iff.mpr hS_meas) (measurableSet_strictlyBelowCount_lt k m)
      have hE_eq : ∀ m : Fin (n + 1), P (E m) = P (E (Fin.last n)) := by
        intro m
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap m (Fin.last n)
        have hperm := hS_exch σ
        rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
          TauCeti.Probability.blockLaw_def] at hperm
        have hset : E m =
            (fun ω (i : Fin (n + 1)) ↦ S (σ i).val ω) ⁻¹'
              {u : Fin (n + 1) → ℝ | strictlyBelowCount u (Fin.last n) < k} := by
          ext ω
          simp only [E, mem_ofPred_eq, Set.mem_preimage]
          rw [strictlyBelowCount_perm (fun i : Fin (n + 1) ↦ S i.val ω) σ (Fin.last n)]
          simp [σ]
        have hset_last : E (Fin.last n) =
            (fun ω (i : Fin (n + 1)) ↦ S i.val ω) ⁻¹'
              {u : Fin (n + 1) → ℝ | strictlyBelowCount u (Fin.last n) < k} := rfl
        rw [hset, hset_last,
          ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ hS_meas (σ i))
            (measurableSet_strictlyBelowCount_lt k (Fin.last n)),
          ← Measure.map_apply (measurable_pi_iff.mpr hS_meas)
            (measurableSet_strictlyBelowCount_lt k (Fin.last n))]
        exact congrFun (congrArg DFunLike.coe hperm)
          {u : Fin (n + 1) → ℝ | strictlyBelowCount u (Fin.last n) < k}
      have hsum_ge : (k : ℝ≥0∞) ≤ Finset.sum Finset.univ (fun m : Fin (n + 1) ↦ P (E m)) := by
        have hpoint : ∀ ω : Ω,
            (k : ℝ≥0∞) ≤ Finset.sum Finset.univ (fun m : Fin (n + 1) ↦ (E m).indicator 1 ω) := by
          intro ω
          have hcard := card_strictlyBelowCount_lt_ge (fun i : Fin (n + 1) ↦ S i.val ω)
            (by omega : k ≤ n + 1)
          have hsum_nat :
              (Finset.sum Finset.univ (fun m : Fin (n + 1) ↦ (E m).indicator (1 : Ω → ℝ≥0∞) ω)) =
              (Finset.card (Finset.univ.filter
                (fun idx : Fin (n + 1) ↦ strictlyBelowCount (fun i ↦ S i.val ω) idx < k)) :
                ℝ≥0∞) := by
            classical
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : strictlyBelowCount (fun i ↦ S i.val ω) m < k
            · simp [E, hm]
            · simp [E, hm]
          rw [hsum_nat]
          exact Nat.cast_le.mpr hcard
        calc (k : ℝ≥0∞)
          _ = ∫⁻ _ : Ω, (k : ℝ≥0∞) ∂P := by simp
          _ ≤ ∫⁻ ω, Finset.sum Finset.univ (fun m : Fin (n + 1) ↦ (E m).indicator 1 ω) ∂P :=
            lintegral_mono hpoint
          _ = Finset.sum Finset.univ (fun m : Fin (n + 1) ↦ P (E m)) :=
            lintegral_sum_indicator_one P Finset.univ fun m _ ↦ hE_meas m
      have hsum_eq : Finset.sum Finset.univ (fun m : Fin (n + 1) ↦ P (E m)) =
          ((n + 1 : ℕ) : ℝ≥0∞) * P (E (Fin.last n)) := by
        simp [hE_eq]
      have hsub : E (Fin.last n) ⊆
          {ω | (Z (Fin.last n) ω).2 ∈
            splitConformalPredictionSet s (fun i : Fin n ↦ Z i.castSucc ω) αLevel
              (Z (Fin.last n) ω).1} := by
        intro ω hω
        rw [mem_ofPred_eq, splitConformalPredictionSet_def, mem_splitConformalSet_iff]
        have hq_eq : splitConformalQuantile
            (fun i : Fin n ↦ s (Z i.castSucc ω).1 (Z i.castSucc ω).2) αLevel =
            ((TauCeti.orderStatistic
              (⟨k - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one) hkn⟩ :
                Fin n)
              (fun i : Fin n ↦ s (Z i.castSucc ω).1 (Z i.castSucc ω).2) : ℝ) : EReal) := by
          delta splitConformalQuantile
          rw [dite_eq_right hk0, dite_eq_left hkn]
        rw [hq_eq, EReal.coe_le_coe_iff]
        exact le_orderStatistic_of_strictlyBelowCount_lt
          (fun i : Fin (n + 1) ↦ S i.val ω) (Nat.pos_of_ne_zero hk0) hkn hω
      have hmul : ((n + 1 : ℕ) : ℝ≥0∞) * P (E (Fin.last n)) ≤
          ((n + 1 : ℕ) : ℝ≥0∞) *
            P {ω | (Z (Fin.last n) ω).2 ∈
              splitConformalPredictionSet s (fun i : Fin n ↦ Z i.castSucc ω) αLevel
                (Z (Fin.last n) ω).1} :=
        mul_le_mul_right (measure_mono hsub) _
      have h_ratio : ENNReal.ofReal (1 - αLevel) ≤ (k : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) := by
        have h1 := one_sub_le_conformalRank_div n αLevel
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc ENNReal.ofReal (1 - αLevel)
          _ ≤ ENNReal.ofReal ((k : ℝ) / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal (k : ℝ) / ENNReal.ofReal ((n : ℝ) + 1) :=
            ENNReal.ofReal_div_of_pos hn_pos
          _ = (k : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_natCast, ← Nat.cast_add_one, ENNReal.ofReal_natCast]
      refine le_trans h_ratio ?_
      rw [ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _), mul_comm]
      exact le_trans hsum_ge (hsum_eq ▸ hmul)
    · have hq : ∀ ω,
          splitConformalQuantile
            (fun i : Fin n ↦ s (Z i.castSucc ω).1 (Z i.castSucc ω).2) αLevel = ⊤ := by
        intro ω
        delta splitConformalQuantile
        rw [dite_eq_right hk0, dite_eq_right hkn]
      have huniv : {ω | (Z (Fin.last n) ω).2 ∈
          splitConformalPredictionSet s (fun i : Fin n ↦ Z i.castSucc ω) αLevel
            (Z (Fin.last n) ω).1} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, splitConformalPredictionSet_def, hq, splitConformalSet_top,
          Set.mem_univ]
      rw [huniv, measure_univ]
      exact ENNReal.ofReal_le_one.mpr (sub_le_self 1 hα0)

end MarginalCoverage

end Papers.arxiv_2608_07479
