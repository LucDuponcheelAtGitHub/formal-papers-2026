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
public import PaperLib.Topology.FixedPoint.Kakutani
public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Data.Finset.Sort

/-!
# Kakutani's Fixed-Point Bridge and the Key Lemma (`arXiv:2606.14666`)

Formalization of Section 2 (`main.tex`, lines 284–360) of Moses Charikar, Prasanna Ramakrishnan,
and Kangning Wang, *An Exposition of Five Candidates Suffice for a Majority* (`arXiv:2606.14666v2`,
`main.tex`).

## Main declarations

- **Euclidean Kakutani fixed-point bridge**:
  - `Papers.arxiv_2606_14666.kakutani_fixedPoint_euclidean`
- **Simplex ranks and high-rank voter fractions**:
  - `Papers.arxiv_2606_14666.simplexRank`, `Papers.arxiv_2606_14666.simplexRank_def`,
    `Papers.arxiv_2606_14666.continuous_simplexRank`,
    `Papers.arxiv_2606_14666.simplexRank_eq_candidateRank`
  - `Papers.arxiv_2606_14666.highRankStrictFrac`,
    `Papers.arxiv_2606_14666.highRankStrictFrac_def`,
    `Papers.arxiv_2606_14666.highRankWeakFrac`,
    `Papers.arxiv_2606_14666.highRankWeakFrac_def`,
    `Papers.arxiv_2606_14666.highRankStrictFrac_le_highRankWeakFrac`,
    `Papers.arxiv_2606_14666.lowerSemicontinuous_highRankStrictFrac`,
    `Papers.arxiv_2606_14666.upperSemicontinuous_highRankWeakFrac`,
    `Papers.arxiv_2606_14666.eventually_le_highRankStrictFrac_of_tendsto`,
    `Papers.arxiv_2606_14666.eventually_highRankWeakFrac_le_of_tendsto`,
    `Papers.arxiv_2606_14666.le_liminf_highRankStrictFrac`,
    `Papers.arxiv_2606_14666.limsup_highRankWeakFrac_le`
- **Maximizer candidates and the Kakutani correspondence**:
  - `Papers.arxiv_2606_14666.maximizerCandidates`,
    `Papers.arxiv_2606_14666.maximizerCandidates_def`,
    `Papers.arxiv_2606_14666.mem_maximizerCandidates_iff`,
    `Papers.arxiv_2606_14666.maximizerCandidates_nonempty`
  - `Papers.arxiv_2606_14666.keyCorrespondence`,
    `Papers.arxiv_2606_14666.keyCorrespondence_def`,
    `Papers.arxiv_2606_14666.mem_keyCorrespondence_iff`,
    `Papers.arxiv_2606_14666.keyCorrespondence_nonempty`,
    `Papers.arxiv_2606_14666.keyCorrespondence_convex`,
    `Papers.arxiv_2606_14666.keyCorrespondence_subset`,
    `Papers.arxiv_2606_14666.hasClosedGraphOn_keyCorrespondence`
  - `Papers.arxiv_2606_14666.simplexToPMF`,
    `Papers.arxiv_2606_14666.simplexToPMF_apply_toReal`
- **The Key Lemma and continuous non-decreasing extension**:
  - `Papers.arxiv_2606_14666.exists_pmf_rank_gt_le`,
    `Papers.arxiv_2606_14666.exists_pmf_rank_gt_le_of_mem_Icc`,
    `Papers.arxiv_2606_14666.exists_pmf_expectation_rank_le_integral`.

## Source correspondence

- Section 2 (`main.tex`, lines 329–331, `thm:kakutani` — Kakutani fixed-point theorem on
  Euclidean space $\mathbb{R}^n$): `Papers.arxiv_2606_14666.kakutani_fixedPoint_euclidean`.
- Section 2 (`main.tex`, lines 291–299 and 333–359 — simplex rank, high-rank voter fractions
  $h^-(a; D)$ and $h^+(b; D)$, semicontinuity, maximizer set $M(D)$, and closed-graph
  correspondence $\Psi(D) = \Delta(M(D))$):
  `Papers.arxiv_2606_14666.simplexRank`,
  `Papers.arxiv_2606_14666.highRankStrictFrac`,
  `Papers.arxiv_2606_14666.highRankWeakFrac`,
  `Papers.arxiv_2606_14666.lowerSemicontinuous_highRankStrictFrac`,
  `Papers.arxiv_2606_14666.upperSemicontinuous_highRankWeakFrac`,
  `Papers.arxiv_2606_14666.maximizerCandidates`,
  `Papers.arxiv_2606_14666.keyCorrespondence`,
  `Papers.arxiv_2606_14666.hasClosedGraphOn_keyCorrespondence`,
  `Papers.arxiv_2606_14666.simplexToPMF`.
- Section 2 (`main.tex`, lines 286–289, `lem:key` — existence of a distribution $D_t$ with
  $\Pr_{v \sim V}[\mathrm{rank}_v(a; D_t) > t] \le 1 - t$ for all $a \in C$):
  `Papers.arxiv_2606_14666.exists_pmf_rank_gt_le`,
  `Papers.arxiv_2606_14666.exists_pmf_rank_gt_le_of_mem_Icc`.
- Section 2 (`main.tex`, lines 316–317 — continuous non-decreasing extension of `lem:key`):
  `Papers.arxiv_2606_14666.exists_pmf_expectation_rank_le_integral`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section KakutaniBridge

/-- Kakutani fixed-point theorem on Euclidean space $\mathbb{R}^n$: let $S \subseteq \mathbb{R}^n$
be nonempty, compact, and convex, and let $\Phi : \mathbb{R}^n \to \mathcal{P}(\mathbb{R}^n)$
have a closed graph on $S$ (`HasClosedGraphOn`) with $\Phi(x)$ nonempty, convex, and contained in
$S$ for every $x \in S$. Then there exists $x \in S$ such that $x \in \Phi(x)$. -/
theorem kakutani_fixedPoint_euclidean {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (hS_compact : IsCompact S) (hS_convex : Convex ℝ S)
    {Φ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hΦ_closed : HasClosedGraphOn S Φ)
    (hΦ : ∀ x ∈ S, (Φ x).Nonempty ∧ Convex ℝ (Φ x) ∧ Φ x ⊆ S) :
    ∃ x ∈ S, x ∈ Φ x := by
  obtain ⟨x, hx⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex hSne hS_compact hS_convex
    hΦ_closed (fun x hx ↦ (hΦ x hx).1) (fun x hx ↦ (hΦ x hx).2.1) (fun x hx ↦ (hΦ x hx).2.2)
  exact ⟨x, hx.mem, hx.mem_apply⟩

end KakutaniBridge

section HighRankFractions

/-- Rank of candidate $a$ under linear order $L$ with respect to a weight vector
$w : C \to \mathbb{R}$ on candidates, $\sum_{b <_L a} w(b)$. -/
noncomputable def simplexRank {C : Type*} [Fintype C] (L : LinearOrder C) (a : C)
    (w : C → ℝ) : ℝ :=
  let _ := L
  ∑ b ∈ Finset.univ.filter (fun b ↦ @LT.lt C L.toLT b a), w b

/-- Definitional unfolding of `simplexRank`. -/
lemma simplexRank_def {C : Type*} [Fintype C] (L : LinearOrder C) (a : C) (w : C → ℝ) :
    simplexRank L a w =
      let _ := L
      ∑ b ∈ Finset.univ.filter (fun b ↦ @LT.lt C L.toLT b a), w b :=
  rfl

/-- For fixed preference order $L$ and candidate $a$, `simplexRank L a` is continuous on
$C \to \mathbb{R}$. -/
lemma continuous_simplexRank {C : Type*} [Fintype C] (L : LinearOrder C) (a : C) :
    Continuous (simplexRank L a) := by
  let _ := L
  have heq :
      simplexRank L a = fun w : C → ℝ ↦ ∑ b ∈ Finset.univ.filter (fun b ↦ b < a), w b :=
    funext fun w ↦ simplexRank_def L a w
  rw [heq]
  exact continuous_finsetSum _ fun b _ ↦ continuous_apply b

/-- When $w(c) = D(c)$ for all $c \in C$, `simplexRank L a w` equals `candidateRank L a D`. -/
lemma simplexRank_eq_candidateRank {C : Type*} [Fintype C] (L : LinearOrder C) (a : C)
    (w : C → ℝ) (D : PMF C) (hw : ∀ c, w c = (D c).toReal) :
    simplexRank L a w = candidateRank L a D := by
  rw [simplexRank_def, candidateRank_def]
  exact Finset.sum_congr rfl fun b _ ↦ hw b

/-- Strict high-rank voter fraction
$h^-(a; w) := \frac{1}{|V|} |\{v \in V \mid \mathrm{rank}_v(a; w) > t\}|$. -/
noncomputable def highRankStrictFrac {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) (w : C → ℝ) : ℝ :=
  ((Finset.univ.filter fun v ↦ t < simplexRank (pref v) a w).card : ℝ) /
    (Fintype.card V : ℝ)

/-- Definitional unfolding of `highRankStrictFrac`. -/
lemma highRankStrictFrac_def {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) (w : C → ℝ) :
    highRankStrictFrac pref t a w =
      ((Finset.univ.filter fun v ↦ t < simplexRank (pref v) a w).card : ℝ) /
        (Fintype.card V : ℝ) :=
  rfl

/-- Weak high-rank voter fraction
$h^+(b; w) := \frac{1}{|V|} |\{v \in V \mid \mathrm{rank}_v(b; w) \ge t\}|$. -/
noncomputable def highRankWeakFrac {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) (w : C → ℝ) : ℝ :=
  ((Finset.univ.filter fun v ↦ t ≤ simplexRank (pref v) b w).card : ℝ) /
    (Fintype.card V : ℝ)

/-- Definitional unfolding of `highRankWeakFrac`. -/
lemma highRankWeakFrac_def {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) (w : C → ℝ) :
    highRankWeakFrac pref t b w =
      ((Finset.univ.filter fun v ↦ t ≤ simplexRank (pref v) b w).card : ℝ) /
        (Fintype.card V : ℝ) :=
  rfl

/-- For every candidate $a$ and weight vector $w$, $h^-(a; w) \le h^+(a; w)$. -/
lemma highRankStrictFrac_le_highRankWeakFrac {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) (w : C → ℝ) :
    highRankStrictFrac pref t a w ≤ highRankWeakFrac pref t a w := by
  rw [highRankStrictFrac_def, highRankWeakFrac_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact le_of_lt hv

private lemma highRankStrictFrac_nonneg {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) (w : C → ℝ) :
    0 ≤ highRankStrictFrac pref t a w := by
  rw [highRankStrictFrac_def]
  positivity

private lemma highRankWeakFrac_nonneg {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) (w : C → ℝ) :
    0 ≤ highRankWeakFrac pref t b w :=
  (highRankStrictFrac_nonneg pref t b w).trans (highRankStrictFrac_le_highRankWeakFrac pref t b w)

private lemma highRankWeakFrac_le_one {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) (w : C → ℝ) :
    highRankWeakFrac pref t b w ≤ 1 := by
  rw [highRankWeakFrac_def]
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

private lemma highRankStrictFrac_le_one {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) (w : C → ℝ) :
    highRankStrictFrac pref t a w ≤ 1 :=
  (highRankStrictFrac_le_highRankWeakFrac pref t a w).trans (highRankWeakFrac_le_one pref t a w)

private lemma eventually_all_mem {α ι : Type*} {l : Filter ι} (s : Finset α)
    {p : α → ι → Prop} (hp : ∀ x ∈ s, ∀ᶠ i in l, p x i) :
    ∀ᶠ i in l, ∀ x ∈ s, p x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have ha := hp a (Finset.mem_insert_self a s)
    have hs := ih fun x hx ↦ hp x (Finset.mem_insert_of_mem hx)
    exact (ha.and hs).mono fun i ⟨hai, hsi⟩ x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hai) (hsi x)

private lemma eventually_le_highRankStrictFrac_nhds {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) (w : C → ℝ) :
    ∀ᶠ w' in nhds w, highRankStrictFrac pref t a w ≤ highRankStrictFrac pref t a w' := by
  set S := Finset.univ.filter (fun v ↦ t < simplexRank (pref v) a w)
  have hS : ∀ v ∈ S, ∀ᶠ w' in nhds w, t < simplexRank (pref v) a w' := fun v hv ↦
    (continuous_simplexRank (pref v) a).continuousAt.eventually
      (lt_mem_nhds (Finset.mem_filter.mp hv).2)
  refine (eventually_all_mem S hS).mono fun w' hw' ↦ ?_
  rw [highRankStrictFrac_def, highRankStrictFrac_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw' v hv⟩

private lemma eventually_highRankWeakFrac_le_nhds {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) (w : C → ℝ) :
    ∀ᶠ w' in nhds w, highRankWeakFrac pref t b w' ≤ highRankWeakFrac pref t b w := by
  set T := Finset.univ.filter (fun v ↦ simplexRank (pref v) b w < t)
  have hT : ∀ v ∈ T, ∀ᶠ w' in nhds w, simplexRank (pref v) b w' < t := fun v hv ↦
    (continuous_simplexRank (pref v) b).continuousAt.eventually
      (gt_mem_nhds (Finset.mem_filter.mp hv).2)
  refine (eventually_all_mem T hT).mono fun w' hw' ↦ ?_
  rw [highRankWeakFrac_def, highRankWeakFrac_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  by_contra hlt
  have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_not_ge hlt⟩
  exact not_lt_of_ge hv (hw' v hvT)

/-- The strict high-rank fraction $w \mapsto h^-(a; w)$ is lower semicontinuous on
$C \to \mathbb{R}$. -/
lemma lowerSemicontinuous_highRankStrictFrac {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) :
    LowerSemicontinuous (highRankStrictFrac pref t a) :=
  fun w _ hy ↦ (eventually_le_highRankStrictFrac_nhds pref t a w).mono fun _ hw' ↦ hy.trans_le hw'

/-- The weak high-rank fraction $w \mapsto h^+(b; w)$ is upper semicontinuous on
$C \to \mathbb{R}$. -/
lemma upperSemicontinuous_highRankWeakFrac {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) :
    UpperSemicontinuous (highRankWeakFrac pref t b) :=
  fun w _ hy ↦ (eventually_highRankWeakFrac_le_nhds pref t b w).mono fun _ hw' ↦ hw'.trans_lt hy

/-- Along any converging sequence $w^{(i)} \to w$, eventually $h^-(a; w) \le h^-(a; w^{(i)})$. -/
lemma eventually_le_highRankStrictFrac_of_tendsto {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) {wSeq : ℕ → C → ℝ} {w : C → ℝ}
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    ∀ᶠ i in Filter.atTop, highRankStrictFrac pref t a w ≤ highRankStrictFrac pref t a (wSeq i) :=
  hw.eventually (eventually_le_highRankStrictFrac_nhds pref t a w)

/-- Along any converging sequence $w^{(i)} \to w$, eventually $h^+(b; w^{(i)}) \le h^+(b; w)$. -/
lemma eventually_highRankWeakFrac_le_of_tendsto {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) {wSeq : ℕ → C → ℝ} {w : C → ℝ}
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    ∀ᶠ i in Filter.atTop, highRankWeakFrac pref t b (wSeq i) ≤ highRankWeakFrac pref t b w :=
  hw.eventually (eventually_highRankWeakFrac_le_nhds pref t b w)

/-- Sequential lower semicontinuity inequality: for $w^{(i)} \to w$,
$h^-(a; w) \le \liminf_{i \to \infty} h^-(a; w^{(i)})$. -/
lemma le_liminf_highRankStrictFrac {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (a : C) {wSeq : ℕ → C → ℝ} {w : C → ℝ}
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    highRankStrictFrac pref t a w ≤
      Filter.liminf (fun i ↦ highRankStrictFrac pref t a (wSeq i)) Filter.atTop := by
  refine Filter.le_liminf_of_le ?_ (eventually_le_highRankStrictFrac_of_tendsto pref t a hw)
  exact Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun i ↦ highRankStrictFrac_le_one pref t a (wSeq i))

/-- Sequential upper semicontinuity inequality: for $w^{(i)} \to w$,
$\limsup_{i \to \infty} h^+(b; w^{(i)}) \le h^+(b; w)$. -/
lemma limsup_highRankWeakFrac_le {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (b : C) {wSeq : ℕ → C → ℝ} {w : C → ℝ}
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    Filter.limsup (fun i ↦ highRankWeakFrac pref t b (wSeq i)) Filter.atTop ≤
      highRankWeakFrac pref t b w := by
  refine Filter.limsup_le_of_le ?_ (eventually_highRankWeakFrac_le_of_tendsto pref t b hw)
  exact Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun i ↦ highRankWeakFrac_nonneg pref t b (wSeq i))

end HighRankFractions

section CorrespondenceAndKeyLemma

/-- The set $M(w) := \{b \in C \mid \forall a \in C,\, h^-(a; w) \le h^+(b; w)\}$ of candidates
maximizing high-rank frequency with respect to $w$. -/
noncomputable def maximizerCandidates {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) : Set C :=
  {b : C | ∀ a : C, highRankStrictFrac pref t a w ≤ highRankWeakFrac pref t b w}

/-- Definitional unfolding of `maximizerCandidates`. -/
lemma maximizerCandidates_def {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) :
    maximizerCandidates pref t w =
      {b : C | ∀ a : C, highRankStrictFrac pref t a w ≤ highRankWeakFrac pref t b w} :=
  rfl

/-- Membership characterization for `maximizerCandidates`. -/
@[simp, grind =]
lemma mem_maximizerCandidates_iff {V C : Type*} [Fintype V] [Fintype C]
    {pref : V → LinearOrder C} {t : ℝ} {w : C → ℝ} {b : C} :
    b ∈ maximizerCandidates pref t w ↔
      ∀ a : C, highRankStrictFrac pref t a w ≤ highRankWeakFrac pref t b w :=
  Iff.rfl

/-- For any nonempty candidate set $C$, the maximizer candidate set $M(w)$ is nonempty. -/
lemma maximizerCandidates_nonempty {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) :
    (maximizerCandidates pref t w).Nonempty := by
  obtain ⟨b, _, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun a ↦ highRankStrictFrac pref t a w)
      Finset.univ_nonempty
  refine ⟨b, mem_maximizerCandidates_iff.mpr fun a ↦ (hb a (Finset.mem_univ a)).trans ?_⟩
  exact highRankStrictFrac_le_highRankWeakFrac pref t b w

/-- The correspondence
$\Psi(w) := \Delta(M(w)) = \{q \in \Delta_C \mid \forall b,\, q(b) > 0 \to b \in M(w)\}$
mapping each weight vector on $C$ to distributions supported on $M(w)$. -/
noncomputable def keyCorrespondence {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) : Set (C → ℝ) :=
  {q ∈ kkmSimplex C | ∀ b : C, 0 < q b → b ∈ maximizerCandidates pref t w}

/-- Definitional unfolding of `keyCorrespondence`. -/
lemma keyCorrespondence_def {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) :
    keyCorrespondence pref t w =
      {q ∈ kkmSimplex C | ∀ b : C, 0 < q b → b ∈ maximizerCandidates pref t w} :=
  rfl

/-- Membership characterization for `keyCorrespondence`. -/
@[simp, grind =]
lemma mem_keyCorrespondence_iff {V C : Type*} [Fintype V] [Fintype C]
    {pref : V → LinearOrder C} {t : ℝ} {w q : C → ℝ} :
    q ∈ keyCorrespondence pref t w ↔
      q ∈ kkmSimplex C ∧ ∀ b : C, 0 < q b → b ∈ maximizerCandidates pref t w :=
  Iff.rfl

/-- Every value $\Psi(w)$ of `keyCorrespondence` is a subset of the simplex `kkmSimplex C`. -/
lemma keyCorrespondence_subset {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) :
    keyCorrespondence pref t w ⊆ kkmSimplex C :=
  fun _ hq ↦ (mem_keyCorrespondence_iff.mp hq).1

/-- For any nonempty candidate set $C$, $\Psi(w)$ is nonempty. -/
lemma keyCorrespondence_nonempty {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) :
    (keyCorrespondence pref t w).Nonempty := by
  classical
  obtain ⟨b₀, hb₀⟩ := maximizerCandidates_nonempty pref t w
  refine ⟨fun b ↦ if b = b₀ then 1 else 0, mem_keyCorrespondence_iff.mpr ⟨?_, ?_⟩⟩
  · refine mem_kkmSimplex_iff.mpr ⟨fun b ↦ ?_, by simp⟩
    split_ifs <;> norm_num
  · intro b hb
    split_ifs at hb with h
    · exact h ▸ hb₀
    · exact False.elim (lt_irrefl 0 hb)

/-- For every $w : C \to \mathbb{R}$, $\Psi(w)$ is convex over $\mathbb{R}$. -/
lemma keyCorrespondence_convex {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) (w : C → ℝ) :
    Convex ℝ (keyCorrespondence pref t w) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases mem_keyCorrespondence_iff.mp hq₁ with ⟨hq₁_simplex, hq₁_max⟩
  rcases mem_keyCorrespondence_iff.mp hq₂ with ⟨hq₂_simplex, hq₂_max⟩
  refine mem_keyCorrespondence_iff.mpr
    ⟨convex_kkmSimplex C hq₁_simplex hq₂_simplex ha hb hab, fun c hc ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hq₁_nonneg : 0 ≤ q₁ c := (mem_kkmSimplex_iff.mp hq₁_simplex).1 c
  by_cases hc₁ : 0 < q₁ c
  · exact hq₁_max c hc₁
  · have hq₁_zero : q₁ c = 0 := le_antisymm (not_lt.mp hc₁) hq₁_nonneg
    rw [hq₁_zero, mul_zero, zero_add] at hc
    exact hq₂_max c (pos_of_mul_pos_right hc hb)

/-- The correspondence $\Psi$ has a closed graph on the simplex `kkmSimplex C`. -/
theorem hasClosedGraphOn_keyCorrespondence {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (t : ℝ) :
    HasClosedGraphOn (kkmSimplex C) (keyCorrespondence pref t) := by
  rw [hasClosedGraphOn_iff_seq]
  intro wSeq qSeq w q _ hq _ _ hmem htw htq
  refine mem_keyCorrespondence_iff.mpr ⟨hq, fun b hb ↦ ?_⟩
  have hq_tendsto : Filter.Tendsto (fun i ↦ qSeq i b) Filter.atTop (nhds (q b)) :=
    (continuous_apply b).tendsto q |>.comp htq
  have hq_pos : ∀ᶠ i in Filter.atTop, 0 < qSeq i b :=
    hq_tendsto.eventually (lt_mem_nhds hb)
  have hb_max_seq : ∀ᶠ i in Filter.atTop, b ∈ maximizerCandidates pref t (wSeq i) :=
    hq_pos.mono fun i hi ↦ (mem_keyCorrespondence_iff.mp (hmem i)).2 b hi
  refine mem_maximizerCandidates_iff.mpr fun a ↦ ?_
  have ha_ev : ∀ᶠ i in Filter.atTop,
      highRankStrictFrac pref t a w ≤ highRankStrictFrac pref t a (wSeq i) :=
    eventually_le_highRankStrictFrac_of_tendsto pref t a htw
  have hb_ev : ∀ᶠ i in Filter.atTop,
      highRankWeakFrac pref t b (wSeq i) ≤ highRankWeakFrac pref t b w :=
    eventually_highRankWeakFrac_le_of_tendsto pref t b htw
  obtain ⟨i, hi_max, hi_a, hi_b⟩ := (hb_max_seq.and (ha_ev.and hb_ev)).exists
  exact hi_a.trans ((mem_maximizerCandidates_iff.mp hi_max a).trans hi_b)

/-- Converts a point $w$ in the standard simplex `kkmSimplex C` into a probability mass function
`PMF C`. -/
noncomputable def simplexToPMF {C : Type*} [Fintype C] (w : C → ℝ)
    (hw : w ∈ kkmSimplex C) : PMF C :=
  ⟨fun c ↦ ENNReal.ofReal (w c), by
    have hw_nonneg : ∀ c, 0 ≤ w c := (mem_kkmSimplex_iff.mp hw).1
    have hw_sum : ∑ c, w c = 1 := (mem_kkmSimplex_iff.mp hw).2
    have hsum : ∑ c : C, ENNReal.ofReal (w c) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hw_nonneg c), hw_sum, ENNReal.ofReal_one]
    simpa [hsum] using hasSum_fintype (fun c ↦ ENNReal.ofReal (w c))⟩

/-- Evaluation of `simplexToPMF` in $\mathbb{R}$ recovers the simplex coordinate $w(c)$. -/
@[simp]
lemma simplexToPMF_apply_toReal {C : Type*} [Fintype C] (w : C → ℝ)
    (hw : w ∈ kkmSimplex C) (c : C) :
    (simplexToPMF w hw c).toReal = w c :=
  ENNReal.toReal_ofReal ((mem_kkmSimplex_iff.mp hw).1 c)

/-- Key Lemma (`lem:key`): for any finite nonempty electorate $V$, finite nonempty candidate set
$C$, preference profile `pref : V → LinearOrder C`, and threshold $t \le 1$, there exists a
distribution $D$ over $C$ such that for every candidate $a \in C$,
$\Pr_{v \sim V}[\mathrm{rank}_v(a; D) > t] \le 1 - t$. -/
theorem exists_pmf_rank_gt_le {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (pref : V → LinearOrder C) {t : ℝ} (ht : t ≤ 1) :
    ∃ D : PMF C, ∀ a : C,
      ((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) /
        (Fintype.card V : ℝ) ≤ 1 - t := by
  classical
  obtain ⟨wStar, hwStar_fix⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    (kkmSimplex_nonempty C) (isCompact_kkmSimplex C) (convex_kkmSimplex C)
    (hasClosedGraphOn_keyCorrespondence pref t)
    (fun w _ ↦ keyCorrespondence_nonempty pref t w)
    (fun w _ ↦ keyCorrespondence_convex pref t w)
    (fun w _ ↦ keyCorrespondence_subset pref t w)
  have hwStar_simplex : wStar ∈ kkmSimplex C := hwStar_fix.mem
  have hwStar_nonneg : ∀ c, 0 ≤ wStar c := (mem_kkmSimplex_iff.mp hwStar_simplex).1
  have hwStar_sum : ∑ b : C, wStar b = 1 := (mem_kkmSimplex_iff.mp hwStar_simplex).2
  have hwStar_max : ∀ b : C, 0 < wStar b → b ∈ maximizerCandidates pref t wStar :=
    (mem_keyCorrespondence_iff.mp hwStar_fix.mem_apply).2
  let D : PMF C := simplexToPMF wStar hwStar_simplex
  have hrank_eq : ∀ (v : V) (c : C), simplexRank (pref v) c wStar = candidateRank (pref v) c D :=
    fun v c ↦ simplexRank_eq_candidateRank (pref v) c wStar D
      (fun x ↦ (simplexToPMF_apply_toReal wStar hwStar_simplex x).symm)
  refine ⟨D, fun a ↦ ?_⟩
  have hlhs :
      ((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) /
        (Fintype.card V : ℝ) = highRankStrictFrac pref t a wStar := by
    have hfilter :
        (Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D) =
          Finset.univ.filter fun v ↦ t < simplexRank (pref v) a wStar := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrank_eq v a]
    rw [highRankStrictFrac_def, hfilter]
  have havg_ge :
      highRankStrictFrac pref t a wStar ≤ ∑ b : C, wStar b * highRankWeakFrac pref t b wStar := by
    calc
      highRankStrictFrac pref t a wStar
        = (∑ b : C, wStar b) * highRankStrictFrac pref t a wStar := by
            rw [hwStar_sum, one_mul]
      _ = ∑ b : C, wStar b * highRankStrictFrac pref t a wStar := Finset.sum_mul _ _ _
      _ ≤ ∑ b : C, wStar b * highRankWeakFrac pref t b wStar := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            by_cases hb : 0 < wStar b
            · exact mul_le_mul_of_nonneg_left
                (mem_maximizerCandidates_iff.mp (hwStar_max b hb) a) (hwStar_nonneg b)
            · have hb0 : wStar b = 0 := le_antisymm (not_lt.mp hb) (hwStar_nonneg b)
              simp [hb0]
  have hweak_eq : ∀ b : C,
      wStar b * highRankWeakFrac pref t b wStar =
        (∑ v : V, if t ≤ candidateRank (pref v) b D then (D b).toReal else 0) /
          (Fintype.card V : ℝ) := by
    intro b
    have hcard :
        (Finset.univ.filter fun v ↦ t ≤ simplexRank (pref v) b wStar).card =
          ∑ v : V, if t ≤ candidateRank (pref v) b D then 1 else 0 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hrank_eq v b]
    rw [highRankWeakFrac_def, mul_div_assoc', hcard, Nat.cast_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : t ≤ candidateRank (pref v) b D
    · simp [hv, D]
    · simp [hv]
  have havg_le : ∑ b : C, wStar b * highRankWeakFrac pref t b wStar ≤ 1 - t := by
    simp_rw [hweak_eq, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hv_le : ∀ v : V,
        (∑ b : C, if t ≤ candidateRank (pref v) b D then (D b).toReal else 0) ≤ 1 - t := by
      intro v
      rw [← Finset.sum_filter]
      exact pmf_rank_ge_le (pref v) D ht
    have hsum_v :
        (∑ v : V, ∑ b : C, if t ≤ candidateRank (pref v) b D then (D b).toReal else 0) ≤
          (Fintype.card V : ℝ) * (1 - t) := by
      calc
        (∑ v : V, ∑ b : C, if t ≤ candidateRank (pref v) b D then (D b).toReal else 0)
          ≤ ∑ _v : V, (1 - t) := Finset.sum_le_sum fun v _ ↦ hv_le v
        _ = (Fintype.card V : ℝ) * (1 - t) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_iff₀ hV_pos).mpr (by simpa [mul_comm] using hsum_v)
  exact hlhs.trans_le (havg_ge.trans havg_le)

/-- Key Lemma (`lem:key`) specialized to $t \in [0, 1]$: for any finite nonempty electorate $V$,
finite nonempty candidate set $C$, preference profile `pref : V → LinearOrder C`, and
$t \in [0, 1]$, there exists a distribution $D$ over $C$ such that for every candidate $a \in C$,
$\Pr_{v \sim V}[\mathrm{rank}_v(a; D) > t] \le 1 - t$. -/
theorem exists_pmf_rank_gt_le_of_mem_Icc {V C : Type*} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (pref : V → LinearOrder C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D : PMF C, ∀ a : C,
      ((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) /
        (Fintype.card V : ℝ) ≤ 1 - t :=
  exists_pmf_rank_gt_le pref ht.2

end CorrespondenceAndKeyLemma

section ContinuousExtension

private lemma simplexRank_mem_Icc {C : Type*} [Fintype C] (L : LinearOrder C) (a : C)
    {w : C → ℝ} (hw : w ∈ kkmSimplex C) :
    simplexRank L a w ∈ Set.Icc (0 : ℝ) 1 := by
  have hw0 : ∀ c, 0 ≤ w c := (mem_kkmSimplex_iff.mp hw).1
  have hw1 : ∑ c : C, w c = 1 := (mem_kkmSimplex_iff.mp hw).2
  refine ⟨?_, ?_⟩
  · rw [simplexRank_def]
    exact Finset.sum_nonneg fun b _ ↦ hw0 b
  · rw [simplexRank_def]
    exact (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1

private noncomputable def expectedRankScore {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (g : ℝ → ℝ) (a : C) (w : C → ℝ) : ℝ :=
  (∑ v : V, g (simplexRank (pref v) a w)) / (Fintype.card V : ℝ)

private lemma continuousOn_expectedRankScore {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) (a : C) :
    ContinuousOn (expectedRankScore pref g a) (kkmSimplex C) := by
  refine ContinuousOn.div_const ?_ _
  refine continuousOn_finsetSum _ fun v _ ↦ ?_
  exact hg.comp (continuous_simplexRank (pref v) a).continuousOn
    (fun w hw ↦ simplexRank_mem_Icc (pref v) a hw)

private noncomputable def contMaxCandidates {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (g : ℝ → ℝ) (w : C → ℝ) : Set C :=
  {b : C | ∀ a : C, expectedRankScore pref g a w ≤ expectedRankScore pref g b w}

private noncomputable def contCorrespondence {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (g : ℝ → ℝ) (w : C → ℝ) : Set (C → ℝ) :=
  {q ∈ kkmSimplex C | ∀ b : C, 0 < q b → b ∈ contMaxCandidates pref g w}

private lemma contCorrespondence_nonempty {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    (pref : V → LinearOrder C) (g : ℝ → ℝ) (w : C → ℝ) :
    (contCorrespondence pref g w).Nonempty := by
  classical
  obtain ⟨b₀, _, hb₀⟩ :=
    Finset.exists_max_image Finset.univ (fun a ↦ expectedRankScore pref g a w)
      Finset.univ_nonempty
  refine ⟨fun b ↦ if b = b₀ then 1 else 0, ?_, fun b hb ↦ ?_⟩
  · refine mem_kkmSimplex_iff.mpr ⟨fun b ↦ ?_, by simp⟩
    split_ifs <;> norm_num
  · dsimp only at hb
    split_ifs at hb with h
    · exact h ▸ fun a ↦ hb₀ a (Finset.mem_univ a)
    · exact False.elim (lt_irrefl 0 hb)

private lemma contCorrespondence_convex {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (g : ℝ → ℝ) (w : C → ℝ) :
    Convex ℝ (contCorrespondence pref g w) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨convex_kkmSimplex C hq₁.1 hq₂.1 ha hb hab, fun c hc ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hq₁_nonneg : 0 ≤ q₁ c := (mem_kkmSimplex_iff.mp hq₁.1).1 c
  by_cases hc₁ : 0 < q₁ c
  · exact hq₁.2 c hc₁
  · have hq₁_zero : q₁ c = 0 := le_antisymm (not_lt.mp hc₁) hq₁_nonneg
    rw [hq₁_zero, mul_zero, zero_add] at hc
    exact hq₂.2 c (pos_of_mul_pos_right hc hb)

private lemma hasClosedGraphOn_contCorrespondence {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    HasClosedGraphOn (kkmSimplex C) (contCorrespondence pref g) := by
  rw [hasClosedGraphOn_iff_seq]
  intro wSeq qSeq w q hw hq hwSeq _ hmem htw htq
  refine ⟨hq, fun b hb a ↦ ?_⟩
  have hq_tendsto : Filter.Tendsto (fun i ↦ qSeq i b) Filter.atTop (nhds (q b)) :=
    (continuous_apply b).tendsto q |>.comp htq
  have hq_pos : ∀ᶠ i in Filter.atTop, 0 < qSeq i b :=
    hq_tendsto.eventually (lt_mem_nhds hb)
  have hle_ev : ∀ᶠ i in Filter.atTop,
      expectedRankScore pref g a (wSeq i) ≤ expectedRankScore pref g b (wSeq i) :=
    hq_pos.mono fun i hi ↦ (hmem i).2 b hi a
  have hta : Filter.Tendsto (fun i ↦ expectedRankScore pref g a (wSeq i)) Filter.atTop
      (nhds (expectedRankScore pref g a w)) :=
    (continuousOn_expectedRankScore pref hg a w hw).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htw
        (Filter.Eventually.of_forall hwSeq))
  have htb : Filter.Tendsto (fun i ↦ expectedRankScore pref g b (wSeq i)) Filter.atTop
      (nhds (expectedRankScore pref g b w)) :=
    (continuousOn_expectedRankScore pref hg b w hw).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htw
        (Filter.Eventually.of_forall hwSeq))
  exact le_of_tendsto_of_tendsto hta htb hle_ev

private lemma single_voter_sum_mul_rank_le_integral {C : Type*} [Fintype C]
    (L : LinearOrder C) (D : PMF C) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mono : MonotoneOn g (Set.Icc 0 1)) :
    ∑ b : C, (D b).toReal * g (candidateRank L b D) ≤ ∫ x in (0 : ℝ)..1, g x := by
  classical
  let _ := L
  set m : ℕ := Fintype.card C
  let e : Fin m ≃o ↥(Finset.univ : Finset C) :=
    Finset.orderIsoOfFin (Finset.univ : Finset C) Finset.card_univ
  let cOf : Fin m ≃ C :=
    { toFun := fun i ↦ (e i).1
      invFun := fun c ↦ e.symm ⟨c, Finset.mem_univ c⟩
      left_inv := fun i ↦ e.symm_apply_apply i
      right_inv := fun c ↦ congrArg Subtype.val (e.apply_symm_apply ⟨c, Finset.mem_univ c⟩) }
  let p : ℕ → ℝ := fun k ↦ ∑ j : Fin m, if j.val < k then (D (cOf j)).toReal else 0
  have hp0 : p 0 = 0 := by simp [p]
  have hpm : p m = 1 := by
    have hif : ∀ j : Fin m,
        (if j.val < m then (D (cOf j)).toReal else 0) = (D (cOf j)).toReal :=
      fun j ↦ ite_eq_left j.isLt
    simp only [p, hif]
    rw [Fintype.sum_equiv cOf _ (fun c ↦ (D c).toReal) fun _ ↦ rfl]
    have htsum : ∑ c : C, D c = 1 := by simpa [tsum_fintype] using D.tsum_coe
    rw [← ENNReal.toReal_sum fun c _ ↦ D.apply_ne_top c, htsum, ENNReal.toReal_one]
  have hp_mono : Monotone p := by
    intro i j hij
    refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hij) h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hp_mem : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    · calc
        p k ≤ ∑ j : Fin m, (D (cOf j)).toReal :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · exact le_rfl
            · exact ENNReal.toReal_nonneg
        _ = 1 := by
          rw [Fintype.sum_equiv cOf _ (fun c ↦ (D c).toReal) fun _ ↦ rfl]
          have htsum : ∑ c : C, D c = 1 := by simpa [tsum_fintype] using D.tsum_coe
          rw [← ENNReal.toReal_sum fun c _ ↦ D.apply_ne_top c, htsum, ENNReal.toReal_one]
  have hcOf_lt : ∀ i j : Fin m, cOf i < cOf j ↔ i < j :=
    fun i j ↦ e.lt_iff_lt (x := i) (y := j)
  have hp_rank : ∀ i : Fin m, p i.val = candidateRank L (cOf i) D := by
    intro i
    rw [candidateRank_def]
    dsimp only
    rw [Finset.sum_filter,
      ← Fintype.sum_equiv cOf _ (fun c ↦ if c < cOf i then (D c).toReal else 0) fun _ ↦ rfl]
    dsimp [p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < i.val
    · have hj_lt : j < i := hj
      rw [ite_eq_left hj, ite_eq_left ((hcOf_lt j i).mpr hj_lt)]
    · have hj_not : ¬ j < i := hj
      rw [ite_eq_right hj, ite_eq_right (mt (hcOf_lt j i).mp hj_not)]
  have hp_diff : ∀ i : Fin m, p (i.val + 1) - p i.val = (D (cOf i)).toReal := by
    intro i
    have hsplit1 :
        p (i.val + 1) =
          (if i.val < i.val + 1 then (D (cOf i)).toReal else 0) +
            ∑ j ∈ Finset.univ.erase i,
              if j.val < i.val + 1 then (D (cOf j)).toReal else 0 :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin m))
        (fun j ↦ if j.val < i.val + 1 then (D (cOf j)).toReal else 0) (Finset.mem_univ i)).symm
    have hsplit2 :
        p i.val =
          (if i.val < i.val then (D (cOf i)).toReal else 0) +
            ∑ j ∈ Finset.univ.erase i,
              if j.val < i.val then (D (cOf j)).toReal else 0 :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin m))
        (fun j ↦ if j.val < i.val then (D (cOf j)).toReal else 0) (Finset.mem_univ i)).symm
    have hsum_eq :
        (∑ j ∈ Finset.univ.erase i, if j.val < i.val + 1 then (D (cOf j)).toReal else 0) =
          ∑ j ∈ Finset.univ.erase i, if j.val < i.val then (D (cOf j)).toReal else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ i.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hiff]
    simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add] at hsplit1 hsplit2
    linarith
  have hterm : ∀ i : Fin m,
      (D (cOf i)).toReal * g (candidateRank L (cOf i) D) ≤
        ∫ x in p i.val..p (i.val + 1), g x := by
    intro i
    have hle : p i.val ≤ p (i.val + 1) := hp_mono (Nat.le_succ i.val)
    have hsub : Set.Icc (p i.val) (p (i.val + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (hp_mem i.val).1 (hp_mem (i.val + 1)).2
    have hg_int : IntervalIntegrable g MeasureTheory.volume (p i.val) (p (i.val + 1)) :=
      (hg_cont.mono hsub).intervalIntegrable_of_Icc hle
    have hconst_int : IntervalIntegrable (fun _ ↦ g (p i.val)) MeasureTheory.volume
        (p i.val) (p (i.val + 1)) :=
      intervalIntegrable_const
    have hmono_on : ∀ x ∈ Set.Icc (p i.val) (p (i.val + 1)), g (p i.val) ≤ g x :=
      fun x hx ↦ hg_mono (hp_mem i.val) (hsub hx) hx.1
    have hint := intervalIntegral.integral_mono_on hle hconst_int hg_int hmono_on
    rw [intervalIntegral.integral_const, smul_eq_mul, hp_diff i] at hint
    rw [← hp_rank i]
    exact hint
  have hint_all : ∀ k < m, IntervalIntegrable g MeasureTheory.volume (p k) (p (k + 1)) := by
    intro k _
    have hle : p k ≤ p (k + 1) := hp_mono (Nat.le_succ k)
    have hsub : Set.Icc (p k) (p (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (hp_mem k).1 (hp_mem (k + 1)).2
    exact (hg_cont.mono hsub).intervalIntegrable_of_Icc hle
  calc
    ∑ b : C, (D b).toReal * g (candidateRank L b D)
      = ∑ i : Fin m, (D (cOf i)).toReal * g (candidateRank L (cOf i) D) :=
          (Fintype.sum_equiv cOf _ (fun b ↦ (D b).toReal * g (candidateRank L b D))
            fun _ ↦ rfl).symm
    _ ≤ ∑ i : Fin m, ∫ x in p i.val..p (i.val + 1), g x :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ k ∈ Finset.range m, ∫ x in p k..p (k + 1), g x := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in p k..p (k + 1), g x)]
    _ = ∫ x in p 0..p m, g x :=
          intervalIntegral.sum_integral_adjacent_intervals hint_all
    _ = ∫ x in (0 : ℝ)..1, g x := by rw [hp0, hpm]

/-- Continuous non-decreasing extension of the Key Lemma (Section 2, `main.tex`, lines 316–317):
for any function $g : \mathbb{R} \to \mathbb{R}$ continuous and non-decreasing on $[0, 1]$, there
exists a distribution $D_g$ over candidates such that for every candidate $a \in C$,
$\mathbb{E}_{v \sim V}[g(\mathrm{rank}_v(a; D_g))] \le \int_0^1 g(x)\,\mathrm{d}x$. -/
theorem exists_pmf_expectation_rank_le_integral {V C : Type*} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (pref : V → LinearOrder C) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mono : MonotoneOn g (Set.Icc 0 1)) :
    ∃ D : PMF C, ∀ a : C,
      (∑ v : V, g (candidateRank (pref v) a D)) / (Fintype.card V : ℝ) ≤
        ∫ x in (0 : ℝ)..1, g x := by
  classical
  obtain ⟨wStar, hwStar_fix⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    (kkmSimplex_nonempty C) (isCompact_kkmSimplex C) (convex_kkmSimplex C)
    (hasClosedGraphOn_contCorrespondence pref hg_cont)
    (fun w _ ↦ contCorrespondence_nonempty pref g w)
    (fun w _ ↦ contCorrespondence_convex pref g w)
    (fun w _ _ hq ↦ hq.1)
  have hwStar_simplex : wStar ∈ kkmSimplex C := hwStar_fix.mem
  have hwStar_nonneg : ∀ c, 0 ≤ wStar c := (mem_kkmSimplex_iff.mp hwStar_simplex).1
  have hwStar_sum : ∑ b : C, wStar b = 1 := (mem_kkmSimplex_iff.mp hwStar_simplex).2
  have hwStar_max : ∀ b : C, 0 < wStar b → b ∈ contMaxCandidates pref g wStar :=
    hwStar_fix.mem_apply.2
  let D : PMF C := simplexToPMF wStar hwStar_simplex
  have hrank_eq : ∀ (v : V) (c : C), simplexRank (pref v) c wStar = candidateRank (pref v) c D :=
    fun v c ↦ simplexRank_eq_candidateRank (pref v) c wStar D
      (fun x ↦ (simplexToPMF_apply_toReal wStar hwStar_simplex x).symm)
  refine ⟨D, fun a ↦ ?_⟩
  have havg_ge :
      expectedRankScore pref g a wStar ≤
        ∑ b : C, wStar b * expectedRankScore pref g b wStar := by
    calc
      expectedRankScore pref g a wStar
        = (∑ b : C, wStar b) * expectedRankScore pref g a wStar := by
            rw [hwStar_sum, one_mul]
      _ = ∑ b : C, wStar b * expectedRankScore pref g a wStar := Finset.sum_mul _ _ _
      _ ≤ ∑ b : C, wStar b * expectedRankScore pref g b wStar := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            by_cases hb : 0 < wStar b
            · exact mul_le_mul_of_nonneg_left (hwStar_max b hb a) (hwStar_nonneg b)
            · have hb0 : wStar b = 0 := le_antisymm (not_lt.mp hb) (hwStar_nonneg b)
              simp [hb0]
  have hlhs :
      (∑ v : V, g (candidateRank (pref v) a D)) / (Fintype.card V : ℝ) =
        expectedRankScore pref g a wStar := by
    rw [expectedRankScore]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hrank_eq v a]
  have hrhs_eq :
      ∑ b : C, wStar b * expectedRankScore pref g b wStar =
        (∑ v : V, ∑ b : C, (D b).toReal * g (candidateRank (pref v) b D)) /
          (Fintype.card V : ℝ) := by
    have hterm : ∀ b : C,
        wStar b * expectedRankScore pref g b wStar =
          (∑ v : V, (D b).toReal * g (candidateRank (pref v) b D)) / (Fintype.card V : ℝ) := by
      intro b
      rw [expectedRankScore, mul_div_assoc', Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [simplexToPMF_apply_toReal wStar hwStar_simplex b, hrank_eq v b]
    simp_rw [hterm, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hvoter_le : ∀ v : V,
      ∑ b : C, (D b).toReal * g (candidateRank (pref v) b D) ≤ ∫ x in (0 : ℝ)..1, g x :=
    fun v ↦ single_voter_sum_mul_rank_le_integral (pref v) D hg_cont hg_mono
  have hsum_le :
      (∑ v : V, ∑ b : C, (D b).toReal * g (candidateRank (pref v) b D)) /
          (Fintype.card V : ℝ) ≤
        ∫ x in (0 : ℝ)..1, g x := by
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hV_pos]
    calc
      ∑ v : V, ∑ b : C, (D b).toReal * g (candidateRank (pref v) b D)
        ≤ ∑ _v : V, ∫ x in (0 : ℝ)..1, g x := Finset.sum_le_sum fun v _ ↦ hvoter_le v
      _ = (∫ x in (0 : ℝ)..1, g x) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact hlhs.trans_le (havg_ge.trans (hrhs_eq.le.trans hsum_le))

end ContinuousExtension

end Papers.arxiv_2606_14666
