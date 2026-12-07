module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_06082.Defs
public import Papers.arxiv_2607_06082.RandomHypergraph

import Papers.arxiv_2607_06082.BalancedTrianglePacking
import Papers.arxiv_2607_06082.ExtremalBounds

/-!
# General Lower Bound on $\mathcal{F}$-Coloring of Uniform Hypergraphs

This module formalizes Lemma 8 and Theorem 2 of
Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`):

1. **Random-hypergraph balanced-triangle threshold**: for uniformity
   `r ≥ 3` and edge probability `p ≥ (((r ^ 2 * ln n / n) * (25 * 2 ^ (r + 6) / 3 ^ (r - 1)))) ^
   (1 / 3)`, the probability in $G^r(n, p)$ that there exists an `x`-coloring (`x ≤ n / r`) with
   no at-most-bicolored balanced triangle is at most `1 / n ^ n`, and the complementary probability
   tends to `1` as `n → ∞` uniformly over `p` above the threshold.
2. **Degree-based lower bound**: for uniformity `r ≥ 3` and any family
   $\mathcal{F}$ of connected `r`-uniform hypergraphs containing a balanced triangle of uniformity
   `r`, for all sufficiently large `d`,
   `(lowerBoundConst r * (d ^ 3 / ln d)) ^ (1 / (3 * r - 4)) ≤ maxFamilyChromaticNumber r ℱ d`,
   and consequently `((d ^ 3 / ln d) ^ (1 / (3 * r - 4))) =O[Filter.atTop] maxFamilyChromaticNumber
   r ℱ d`.

## Main declarations

- `Papers.arxiv_2607_06082.lemmaEightThreshold`: edge-probability threshold in Lemma 8.
- `Papers.arxiv_2607_06082.binomialRandomUniform_real_badBalancedTriangle_le`,
  `Papers.arxiv_2607_06082.binomialRandomUniform_real_forall_coloring_exists_balancedTriangle_ge`,
  `Papers.arxiv_2607_06082.tendsto_binomialRandomUniform_forall_coloring_exists_balancedTriangle`,
  `Papers.arxiv_2607_06082.tendsto_binomialRandomUniform_forall_proper_exists_bicolored`:
  non-asymptotic and asymptotic probability bounds for Lemma 8.
- `Papers.arxiv_2607_06082.lowerBoundConst`,
  `Papers.arxiv_2607_06082.exists_maxFamilyChromaticNumber_ge_lowerBound`,
  `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_isBigO_lowerBound`: explicit and asymptotic
  lower bounds for Theorem 2.

## Source correspondence

- Lemma 8 (`submission_arxiv2026.tex:298-303`, Sec. 3.2):
  `lemmaEightThreshold`, `binomialRandomUniform_real_badBalancedTriangle_le`,
  `binomialRandomUniform_real_forall_coloring_exists_balancedTriangle_ge`,
  `tendsto_binomialRandomUniform_forall_coloring_exists_balancedTriangle`,
  `tendsto_binomialRandomUniform_forall_proper_exists_bicolored`.
- Theorem 2 (`submission_arxiv2026.tex:112-115`, Sec. 1 & 3.2):
  `lowerBoundConst`, `exists_maxFamilyChromaticNumber_ge_lowerBound`,
  `maxFamilyChromaticNumber_isBigO_lowerBound`.

## Formalization Notes

In Theorem 2 and Lemma 8 (`submission_arxiv2026.tex:112-115, 298-303`), the uniformity condition is
stated as `r ≥ 2`; as proved in `BoundaryCounterexamples.lean`, at `r = 2` the balanced triangle is
$K_3$ (which is not properly `2`-colorable), giving $\chi_{\{K_3\}}^2(d) = d + 1$ and asymptotic
probability `1` for avoiding bicolored triangles at the threshold. Both results are formalized here
under the valid uniformity assumption `r ≥ 3`.
-/

public section

namespace Papers.arxiv_2607_06082

open Asymptotics Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval Papers.arxiv_2607_06082

/-! ### 1. Random-hypergraph balanced-triangle threshold -/

section LemmaLinearPath

/-- The random-hypergraph edge-probability threshold
`(((r ^ 2 * ln n / n) * (25 * 2 ^ (r + 6) / 3 ^ (r - 1)))) ^ (1 / 3)` for balanced triangles. -/
noncomputable def lemmaEightThreshold (r n : ℕ) : ℝ :=
  (((r : ℝ) ^ 2 * Real.log n / n) *
    (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1))) ^ ((1 : ℝ) / 3)

lemma lemmaEightThreshold_def (r n : ℕ) :
    lemmaEightThreshold r n =
      (((r : ℝ) ^ 2 * Real.log n / n) *
        (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1))) ^ ((1 : ℝ) / 3) := (rfl)

private lemma lemmaEightThreshold_cubed_le {r n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : lemmaEightThreshold r n ≤ (p : ℝ)) :
    ((r : ℝ) ^ 2 * Real.log n / n) *
      (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1)) ≤ (p : ℝ) ^ 3 := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  set base : ℝ :=
    ((r : ℝ) ^ 2 * Real.log n / n) * (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1))
  have hbase : 0 ≤ base := by positivity
  have hcube : (base ^ ((1 : ℝ) / 3)) ^ 3 = base := by
    rw [← Real.rpow_natCast (base ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hbase]
    norm_num
  rw [lemmaEightThreshold_def] at hp
  calc
    base = (base ^ ((1 : ℝ) / 3)) ^ 3 := hcube.symm
    _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hbase _) hp 3

/-- **Non-asymptotic failure probability bound**: for `3 ≤ r`, `max (2000 * r) 2 ≤ n`, and any
`p : unitInterval` with `lemmaEightThreshold r n ≤ (p : ℝ)`, the probability in
`binomialRandomUniform r n p` that there exists an `x`-coloring (`x ≤ n / r`) avoiding all
at-most-bicolored balanced triangles is at most `1 / (n : ℝ) ^ n`. -/
theorem binomialRandomUniform_real_badBalancedTriangle_le {r n : ℕ} (hr : 3 ≤ r)
    (hn : max (2000 * r) 2 ≤ n) {p : unitInterval} (hp : lemmaEightThreshold r n ≤ (p : ℝ)) :
    (binomialRandomUniform r n p).real
        {H | ∃ (x : ℕ) (c : Fin n → ℕ), x ≤ n / r ∧ (∀ v, c v < x) ∧
          ∀ H' : Hypergraph (Fin n),
            H'.IsSubhypergraph H → IsBalancedTriangle H' r → ¬ IsAtMostBicolored H' c} ≤
      1 / (n : ℝ) ^ n := by
  have hn2000 : 2000 * r ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  set k : ℕ := n / r
  have hk_le_n : k ≤ n := Nat.div_le_self n r
  let BadFin : (Fin n → Fin k) → Set (Hypergraph (Fin n)) := fun c ↦
    {H | ∀ H' : Hypergraph (Fin n),
      H'.IsSubhypergraph H → IsBalancedTriangle H' r → ¬ IsAtMostBicolored H' c}
  have hsub_union :
      {H : Hypergraph (Fin n) | ∃ (x : ℕ) (c : Fin n → ℕ), x ≤ k ∧ (∀ v, c v < x) ∧
        ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' r → ¬ IsAtMostBicolored H' c} ⊆
      ⋃ c : Fin n → Fin k, BadFin c := by
    rintro H ⟨x, c, hxk, hcx, hH⟩
    let c' : Fin n → Fin k := fun v ↦ ⟨c v, lt_of_lt_of_le (hcx v) hxk⟩
    refine Set.mem_iUnion.mpr ⟨c', fun H' hsub hbt hAtMost ↦ hH H' hsub hbt ?_⟩
    have hcomp : c = Fin.val ∘ c' := rfl
    rw [hcomp]
    exact (isAtMostBicolored_comp_iff_of_injOn Fin.val_injective.injOn).mpr hAtMost
  have hsingle : ∀ c : Fin n → Fin k,
      (binomialRandomUniform r n p).real (BadFin c) ≤ 1 / ((n : ℝ) ^ n * (n : ℝ) ^ n) := by
    intro c
    obtain ⟨Q, T, hdisj, hT_edge, hT_tri, hQ_lb⟩ :=
      exists_disjoint_bicolored_balancedTriangle_blocks hr hn2000 le_rfl
        (fun v ↦ (c v).2)
    have hbad_sub : BadFin c ⊆ {H | ∀ q ∈ Q, ¬ (T q : Set (Set (Fin n))) ⊆ E(H)} := by
      intro H hH q hq hsubE
      let Hq : Hypergraph (Fin n) :=
        { vertexSet := ⋃₀ (T q : Set (Set (Fin n)))
          edgeSet := (T q : Set (Set (Fin n)))
          subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he }
      have hHq_sub : Hq.IsSubhypergraph H := isSubhypergraph_iff.mpr
        ⟨Set.sUnion_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet (hsubE he), hsubE⟩
      obtain ⟨hbt, hbi⟩ := hT_tri q hq
      have hbi' : IsAtMostBicolored Hq c :=
        (isAtMostBicolored_comp_iff_of_injOn Fin.val_injective.injOn).mp hbi
      exact hH Hq hHq_sub hbt hbi'
    have hprob_eq :
        (binomialRandomUniform r n p).real
            {H | ∀ q ∈ Q, ¬ (T q : Set (Set (Fin n))) ⊆ E(H)} =
          (1 - (p : ℝ) ^ 3) ^ #Q :=
      binomialRandomUniform_real_forall_not_subset_edgeSet r n 3 p hdisj
        (fun q hq ↦ by simpa only [completeUniform_def] using hT_edge q hq)
    have hp_nonneg : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hp_le_one : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have h1sub_nonneg : 0 ≤ 1 - (p : ℝ) ^ 3 := by
      have : (p : ℝ) ^ 3 ≤ 1 := pow_le_one₀ hp_nonneg hp_le_one
      linarith
    have h1sub_le_exp : 1 - (p : ℝ) ^ 3 ≤ Real.exp (-((p : ℝ) ^ 3)) := by
      have h := Real.add_one_le_exp (-((p : ℝ) ^ 3))
      linarith
    have hpow_le : (1 - (p : ℝ) ^ 3) ^ #Q ≤ Real.exp (-((p : ℝ) ^ 3 * (#Q : ℝ))) := by
      calc
        (1 - (p : ℝ) ^ 3) ^ #Q ≤ (Real.exp (-((p : ℝ) ^ 3))) ^ #Q :=
          pow_le_pow_left₀ h1sub_nonneg h1sub_le_exp #Q
        _ = Real.exp ((#Q : ℕ) * -((p : ℝ) ^ 3)) := (Real.exp_nat_mul _ #Q).symm
        _ = Real.exp (-((p : ℝ) ^ 3 * (#Q : ℝ))) := by ring_nf
    have hp3_lb := lemmaEightThreshold_cubed_le (by omega : 1 ≤ n) hp
    have hpow3 : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow2 : (2 : ℝ) ^ (r + 6) = 2 * (2 : ℝ) ^ (r + 5) := by rw [pow_succ']
    have hprod_lb : 2 * (n : ℝ) * Real.log n ≤ (p : ℝ) ^ 3 * (#Q : ℝ) := by
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      have hrhs_nonneg : 0 ≤ (n : ℝ) ^ 2 / (r : ℝ) ^ 2 *
          ((3 : ℝ) ^ (r - 1) / (25 * (2 : ℝ) ^ (r + 5))) := by positivity
      have hmul := mul_le_mul hp3_lb hQ_lb hrhs_nonneg (by positivity)
      have hid : (((r : ℝ) ^ 2 * Real.log n / n) * (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1))) *
          ((n : ℝ) ^ 2 / (r : ℝ) ^ 2 * ((3 : ℝ) ^ (r - 1) / (25 * (2 : ℝ) ^ (r + 5)))) =
          2 * (n : ℝ) * Real.log n := by
        rw [hpow2]
        field_simp [hn_pos.ne', hr_pos.ne']
      linarith
    have hexp_eq : Real.exp (-(2 * (n : ℝ) * Real.log n)) = 1 / ((n : ℝ) ^ n * (n : ℝ) ^ n) := by
      have harg : 2 * (n : ℝ) * Real.log n = Real.log ((n : ℝ) ^ n * (n : ℝ) ^ n) := by
        conv_rhs => rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div]
    calc
      (binomialRandomUniform r n p).real (BadFin c)
        ≤ (binomialRandomUniform r n p).real
            {H | ∀ q ∈ Q, ¬ (T q : Set (Set (Fin n))) ⊆ E(H)} := measureReal_mono hbad_sub
      _ = (1 - (p : ℝ) ^ 3) ^ #Q := hprob_eq
      _ ≤ Real.exp (-((p : ℝ) ^ 3 * (#Q : ℝ))) := hpow_le
      _ ≤ Real.exp (-(2 * (n : ℝ) * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / ((n : ℝ) ^ n * (n : ℝ) ^ n) := hexp_eq
  calc
    (binomialRandomUniform r n p).real
        {H | ∃ (x : ℕ) (c : Fin n → ℕ), x ≤ k ∧ (∀ v, c v < x) ∧
          ∀ H' : Hypergraph (Fin n),
            H'.IsSubhypergraph H → IsBalancedTriangle H' r → ¬ IsAtMostBicolored H' c}
      ≤ (binomialRandomUniform r n p).real (⋃ c : Fin n → Fin k, BadFin c) :=
        measureReal_mono hsub_union
    _ ≤ ∑ c : Fin n → Fin k, (binomialRandomUniform r n p).real (BadFin c) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : Fin n → Fin k, (1 / ((n : ℝ) ^ n * (n : ℝ) ^ n)) :=
        Finset.sum_le_sum fun c _ ↦ hsingle c
    _ = ((k : ℝ) ^ n) * (1 / ((n : ℝ) ^ n * (n : ℝ) ^ n)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ ((n : ℝ) ^ n) * (1 / ((n : ℝ) ^ n * (n : ℝ) ^ n)) := by
        have hk_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le_n
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_real n) (by positivity)
    _ = 1 / (n : ℝ) ^ n := by field_simp

/-- **Complementary success probability bound**: for `3 ≤ r`, `max (2000 * r) 2 ≤ n`, and
`lemmaEightThreshold r n ≤ (p : ℝ)`, with probability at least `1 - 1 / (n : ℝ) ^ n` every coloring
`c : Fin n → Fin (n / r)` has an at-most-bicolored balanced triangle in
`binomialRandomUniform r n p`. -/
theorem binomialRandomUniform_real_forall_coloring_exists_balancedTriangle_ge {r n : ℕ} (hr : 3 ≤ r)
    (hn : max (2000 * r) 2 ≤ n) {p : unitInterval} (hp : lemmaEightThreshold r n ≤ (p : ℝ)) :
    1 - 1 / (n : ℝ) ^ n ≤
      (binomialRandomUniform r n p).real
        {H | ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c} := by
  let Good : Set (Hypergraph (Fin n)) :=
    {H | ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
      H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c}
  have hcompl_sub : Goodᶜ ⊆
      {H | ∃ (x : ℕ) (c : Fin n → ℕ), x ≤ n / r ∧ (∀ v, c v < x) ∧
        ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' r → ¬ IsAtMostBicolored H' c} := by
    intro H hnotGood
    rw [Set.mem_compl_iff] at hnotGood
    simp only [Good, Set.mem_ofPred_eq, not_forall] at hnotGood
    obtain ⟨c, hc⟩ := hnotGood
    exact ⟨n / r, Fin.val ∘ c, le_rfl, fun v ↦ (c v).2,
      fun H' hsub hbt hbi ↦ hc ⟨H', hsub, hbt,
        (isAtMostBicolored_comp_iff_of_injOn Fin.val_injective.injOn).mp hbi⟩⟩
  have hcompl_le : (binomialRandomUniform r n p).real Goodᶜ ≤ 1 / (n : ℝ) ^ n :=
    (measureReal_mono hcompl_sub).trans (binomialRandomUniform_real_badBalancedTriangle_le hr hn hp)
  have hprob_eq := probReal_compl_eq_one_sub (μ := binomialRandomUniform r n p)
    (s := Good) MeasurableSet.of_discrete
  linarith

/-- **Asymptotic random-hypergraph balanced-triangle threshold**: for `3 ≤ r` and any probability
sequence `p : ℕ → unitInterval` eventually at least `lemmaEightThreshold r n`, the probability in
`binomialRandomUniform r n (p n)` that every coloring `c : Fin n → Fin (n / r)` has an
at-most-bicolored balanced triangle tends to `1` as `n → ∞`. -/
theorem tendsto_binomialRandomUniform_forall_coloring_exists_balancedTriangle {r : ℕ} (hr : 3 ≤ r)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in Filter.atTop, lemmaEightThreshold r n ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomUniform r n (p n)).real
        {H | ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c})
      Filter.atTop (nhds 1) := by
  have hlower : ∀ᶠ n : ℕ in Filter.atTop,
      1 - 1 / (n : ℝ) ≤ (binomialRandomUniform r n (p n)).real
        {H | ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c} := by
    filter_upwards [hp, Filter.eventually_ge_atTop (max (2000 * r) 2)] with n hp_n hn
    have hn1 : 1 ≤ n := by omega
    have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ n := le_self_pow₀ (Nat.one_le_cast.mpr hn1) (by omega)
    have hdiv_le : 1 / (n : ℝ) ^ n ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hn1) hpow_ge
    linarith [binomialRandomUniform_real_forall_coloring_exists_balancedTriangle_ge hr hn hp_n]
  have htend_low : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) using 1
    congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- For `3 ≤ r` and any probability sequence `p : ℕ → unitInterval` eventually at least
`lemmaEightThreshold r n`, asymptotically almost surely every proper `(n / r)`-coloring of
$G^r(n, p)$ contains a bicolored balanced triangle. -/
theorem tendsto_binomialRandomUniform_forall_proper_exists_bicolored {r : ℕ} (hr : 3 ≤ r)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in Filter.atTop, lemmaEightThreshold r n ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomUniform r n (p n)).real
        {H | ∀ c : Fin n → Fin (n / r), H.IsProperColoring c →
          ∃ H' : Hypergraph (Fin n),
            H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsBicolored H' c})
      Filter.atTop (nhds 1) := by
  have hmono : ∀ n : ℕ,
      (binomialRandomUniform r n (p n)).real
        {H | ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c} ≤
      (binomialRandomUniform r n (p n)).real
        {H | ∀ c : Fin n → Fin (n / r), H.IsProperColoring c →
          ∃ H' : Hypergraph (Fin n),
            H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsBicolored H' c} := by
    intro n
    refine measureReal_mono fun H hH c hprop ↦ ?_
    obtain ⟨H', hsub, hbt, hatmost⟩ := hH c
    obtain ⟨E₁, _, _, _, _, _, _, _, _, _, _, _, _, hE, _⟩ := isBalancedTriangle_iff.mp hbt
    have he1 : E₁ ∈ E(H') := hE ▸ Set.mem_insert _ _
    exact ⟨H', hsub, hbt,
      (IsProperColoring.isBicolored_iff_isAtMostBicolored hprop hsub ⟨E₁, he1⟩).mpr hatmost⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_binomialRandomUniform_forall_coloring_exists_balancedTriangle hr hp)
    tendsto_const_nhds
    (Filter.Eventually.of_forall hmono)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

end LemmaLinearPath

/-! ### 2. Degree-based lower bound -/

section TheoremLowerBound

/-- The explicit leading constant
`(3 ^ (r - 2) * (r - 1) ^ (3 * r - 3)) / (r ^ (3 * r - 2) * 25 * 2 ^ (r + 9) * e ^ (3 * r - 3))`
in the degree-based lower bound on `maxFamilyChromaticNumber`. -/
noncomputable def lowerBoundConst (r : ℕ) : ℝ :=
  (3 : ℝ) ^ (r - 2) * ((r : ℝ) - 1) ^ (3 * r - 3) /
    ((r : ℝ) ^ (3 * r - 2) * 25 * (2 : ℝ) ^ (r + 9) * (Real.exp 1) ^ (3 * r - 3))

lemma lowerBoundConst_def (r : ℕ) :
    lowerBoundConst r =
      (3 : ℝ) ^ (r - 2) * ((r : ℝ) - 1) ^ (3 * r - 3) /
        ((r : ℝ) ^ (3 * r - 2) * 25 * (2 : ℝ) ^ (r + 9) * (Real.exp 1) ^ (3 * r - 3)) := (rfl)

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) hpos] at h1
  norm_num at h1
  calc
    Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul h1 h1 hpos.le (by norm_num)
    _ = 4 := by norm_num

private lemma choose_le_exp_pow {r n : ℕ} (hr : 3 ≤ r) :
    (((n - 1).choose (r - 1) : ℕ) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / ((r : ℝ) - 1)) ^ (r - 1) := by
  set k : ℕ := r - 1
  have hk_pos : 0 < k := by omega
  have hk_cast : (k : ℝ) = (r : ℝ) - 1 := by
    rw [show k = r - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hdesc : k.factorial * (n - 1).choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow (n - 1) k).trans
      (Nat.pow_le_pow_left (Nat.sub_le n 1) k)
  have hdesc_real : (k.factorial : ℝ) * (((n - 1).choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hexp_pow : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      simp [← Real.exp_nat_mul]
    linarith
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hmul : (k : ℝ) ^ k * (((n - 1).choose k : ℕ) : ℝ) ≤ (Real.exp 1) ^ k * (n : ℝ) ^ k := by
    calc
      (k : ℝ) ^ k * (((n - 1).choose k : ℕ) : ℝ)
        = ((k : ℝ) ^ k / (k.factorial : ℝ)) *
            ((k.factorial : ℝ) * (((n - 1).choose k : ℕ) : ℝ)) := by
          field_simp [hfact_pos.ne']
      _ ≤ (Real.exp 1) ^ k * (n : ℝ) ^ k :=
          mul_le_mul hexp_pow hdesc_real (by positivity) (by positivity)
  rw [← hk_cast, div_pow, mul_pow, le_div_iff₀ hkk_pos]
  linarith

private lemma choose_ge_div_pow {r n : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n) :
    ((n : ℝ) / (2 * (r : ℝ))) ^ (r - 1) ≤ (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hr.trans hrn)
    linarith
  have hstep1 : (n : ℝ) / (2 * (r : ℝ)) ≤ ((n : ℝ) - 1) / ((r : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by positivity) hr1_pos]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hr.trans hrn)
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    nlinarith
  have hstep2 : (((n : ℝ) - 1) / ((r : ℝ) - 1)) ^ (r - 1) ≤
      (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
    have hinv := one_div_choose_le_div_pow (by omega : 2 ≤ r) hrn
    have hch_pos : (0 : ℝ) < (((n - 1).choose (r - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ha : (0 : ℝ) < (((n : ℝ) - 1) / ((r : ℝ) - 1)) ^ (r - 1) := by positivity
    refine (inv_le_inv₀ hch_pos ha).mp ?_
    rw [← inv_pow, inv_div, ← one_div]
    exact hinv
  exact (pow_le_pow_left₀ (by positivity) hstep1 _).trans hstep2

private lemma exists_n_d_bound {r : ℕ} (hr : 3 ≤ r) (N₁ : ℕ) (hN₁ : max (10 * r) 4 ≤ N₁) :
    let a_r : ℝ := 25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 / (3 : ℝ) ^ (r - 1)
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ n : ℕ, N₁ ≤ n ∧
        a_r * (Real.log n / n) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 ∧
        (d : ℝ) ^ 3 ≤
          2 * a_r * (Real.log n / n) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 := by
  intro a_r
  have ha_pos : 0 < a_r := by positivity
  let f : ℕ → ℝ := fun n ↦
    a_r * (Real.log n / n) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3
  have hf_lower : ∀ n : ℕ, max (10 * r) 4 ≤ n →
      (a_r / (2 * (r : ℝ)) ^ (3 * (r - 1))) * (n : ℝ) ≤ f n := by
    intro n hn
    have h10r_le : 10 * r ≤ n := (le_max_left _ _).trans hn
    have h4_le : 4 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn_pos]
      have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h4_le
      linarith [exp_one_le_four]
    have hD_lb := choose_ge_div_pow hr (by omega : r ≤ n)
    have hD3 : ((n : ℝ) / (2 * (r : ℝ))) ^ (3 * (r - 1)) ≤
        (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 := by
      rw [mul_comm 3 (r - 1), pow_mul]
      exact pow_le_pow_left₀ (by positivity) hD_lb 3
    have hpow_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 * (r - 1)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      exact pow_le_pow_right₀ hn1 (by omega : 2 ≤ 3 * (r - 1))
    calc
      (a_r / (2 * (r : ℝ)) ^ (3 * (r - 1))) * (n : ℝ)
        = a_r * (1 / (n : ℝ)) * ((n : ℝ) ^ 2 / (2 * (r : ℝ)) ^ (3 * (r - 1))) := by
          field_simp [hn_pos.ne', hr_pos.ne']
      _ ≤ a_r * (Real.log (n : ℝ) / (n : ℝ)) *
            ((n : ℝ) ^ (3 * (r - 1)) / (2 * (r : ℝ)) ^ (3 * (r - 1))) := by
          have h1 : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog1 hn_pos.le
          have h2 : (n : ℝ) ^ 2 / (2 * (r : ℝ)) ^ (3 * (r - 1)) ≤
              (n : ℝ) ^ (3 * (r - 1)) / (2 * (r : ℝ)) ^ (3 * (r - 1)) :=
            div_le_div_of_nonneg_right hpow_ge (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ha_pos.le) h2
            (by positivity) (by positivity)
      _ ≤ f n := by
          dsimp only [f]
          rw [← div_pow]
          exact mul_le_mul_of_nonneg_left hD3 (by positivity)
  let c₀ : ℝ := a_r / (2 * (r : ℝ)) ^ (3 * (r - 1))
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨max 4 (Nat.ceil (max (f N₁) 1) + 1), le_max_left _ _, fun d hd ↦ ?_⟩
  let S : Set ℕ := {m : ℕ | N₁ ≤ m ∧ f m ≤ (d : ℝ) ^ 3}
  have hd_ge_fN₁ : f N₁ ≤ (d : ℝ) ^ 3 := by
    have hd1 : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hd_le_d3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by omega)
    have hceil : f N₁ ≤ (Nat.ceil (max (f N₁) 1) : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have hd_cast : (Nat.ceil (max (f N₁) 1) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (by omega)
    linarith
  have hS_ne : S.Nonempty := ⟨N₁, le_rfl, hd_ge_fN₁⟩
  have hS_bdd : BddAbove S := by
    refine ⟨max (max (10 * r) 4) (Nat.ceil ((d : ℝ) ^ 3 / c₀) + 1), fun m ⟨_, hfm⟩ ↦ ?_⟩
    by_cases hm : m ≤ max (10 * r) 4
    · exact hm.trans (le_max_left _ _)
    · push Not at hm
      have hlow := hf_lower m hm.le
      have hm_le : (m : ℝ) ≤ (d : ℝ) ^ 3 / c₀ := (le_div_iff₀' hc₀_pos).mpr (hlow.trans hfm)
      exact (Nat.le_of_lt_succ (Nat.cast_lt.mp (hm_le.trans_lt
        (lt_of_le_of_lt (Nat.le_ceil _) (by push_cast; linarith))))).trans (le_max_right _ _)
  let n : ℕ := sSup S
  have hn_mem : n ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hn1_not : n + 1 ∉ S := fun h ↦ Nat.not_succ_le_self n (le_csSup hS_bdd h)
  have hN₁_le_n : N₁ ≤ n := hn_mem.1
  have hfn_le : f n ≤ (d : ℝ) ^ 3 := hn_mem.2
  have hd_lt_fn1 : (d : ℝ) ^ 3 < f (n + 1) := by
    by_contra hle; push Not at hle; exact hn1_not ⟨by omega, hle⟩
  have hfn1_le : f (n + 1) ≤ 2 * f n := by
    have h4_le : 4 ≤ n := (le_max_right _ _).trans (hN₁.trans hN₁_le_n)
    have h10r_le : 10 * r ≤ n := (le_max_left _ _).trans (hN₁.trans hN₁_le_n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h4_le
    have hlog_pos : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn_pos]
      linarith [exp_one_le_four]
    have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * Real.log (n : ℝ) := by
      have hdiv : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
        push_cast; field_simp [hn_pos.ne']
      rw [hdiv, Real.log_mul hn_pos.ne' (by positivity)]
      have hlog_inc : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)]
      have h1n : 1 / (n : ℝ) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4_real
      linarith
    have hinv_step : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hn_pos (by push_cast; linarith)
    have hD_nat : (n - r + 1) * n.choose (r - 1) = n * (n - 1).choose (r - 1) := by
      have h1 := Nat.choose_mul_succ_eq (n - 1) (r - 1)
      rw [show n - 1 + 1 = n by omega, show n - (r - 1) = n - r + 1 by omega,
        Nat.mul_comm (n.choose (r - 1)) (n - r + 1), Nat.mul_comm ((n - 1).choose (r - 1)) n] at h1
      exact h1.symm
    have hD_step : ((n.choose (r - 1) : ℕ) : ℝ) ≤
        (10 / 9 : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
      have hcast : ((n - r + 1 : ℕ) : ℝ) * ((n.choose (r - 1) : ℕ) : ℝ) =
          (n : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ) := by exact_mod_cast hD_nat
      have hsub_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ ((n - r + 1 : ℕ) : ℝ) := by
        have hnat : 9 * n ≤ 10 * (n - r + 1) := by omega
        have hc : (9 * (n : ℝ)) ≤ 10 * ((n - r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hch_nonneg : (0 : ℝ) ≤ ((n.choose (r - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hD3_step : ((n.choose (r - 1) : ℕ) : ℝ) ^ 3 ≤
        (1000 / 729 : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 := by
      calc
        ((n.choose (r - 1) : ℕ) : ℝ) ^ 3
          ≤ ((10 / 9 : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hD_step 3
        _ = (1000 / 729 : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 := by ring
    dsimp only [f]
    rw [Nat.add_sub_cancel]
    have hq_step : Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        (4 / 3 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
      calc
        Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
          = Real.log ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := div_eq_mul_one_div _ _
        _ ≤ ((4 / 3 : ℝ) * Real.log (n : ℝ)) * (1 / (n : ℝ)) :=
            mul_le_mul hlog_step hinv_step (by positivity) (by positivity)
        _ = (4 / 3 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hq_step ha_pos.le) hD3_step
      (by positivity) (by positivity)
    have hconst : a_r * ((4 / 3 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) *
        ((1000 / 729 : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3) ≤
        2 * (a_r * (Real.log (n : ℝ) / (n : ℝ)) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3) := by
      nlinarith [show 0 ≤ a_r * (Real.log (n : ℝ) / (n : ℝ)) *
        (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 by positivity]
    exact hprod.trans hconst
  have hup_n : (d : ℝ) ^ 3 ≤
      2 * a_r * (Real.log n / n) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 := by
    dsimp only [f] at hd_lt_fn1 hfn1_le
    linarith
  exact ⟨n, hN₁_le_n, hfn_le, hup_n⟩

private lemma familyChromaticNumber_eq_filter_finite_three {U : Type*} {r n : ℕ} (hr : 3 ≤ r)
    {ℱ : Set (Hypergraph U)} (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (H : Hypergraph (Fin n)) :
    familyChromaticNumber H ℱ = familyChromaticNumber H {F ∈ ℱ | V(F).Finite ∧ 3 ≤ F.order} := by
  let ℱ' : Set (Hypergraph U) := {F ∈ ℱ | V(F).Finite ∧ 3 ≤ F.order}
  have hsubℱ : ℱ' ⊆ ℱ := fun _ h ↦ h.1
  have hcol_iff : ∀ k : ℕ, IsKFamilyColorable H ℱ k ↔ IsKFamilyColorable H ℱ' k := by
    intro k
    refine ⟨fun h ↦ h.anti hsubℱ, fun h ↦ ?_⟩
    obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def H ℱ' k).mp h
    refine (isKFamilyColorable_def H ℱ k).mpr ⟨c, hlt, ?_⟩
    obtain ⟨hprop, hfam⟩ := (isFamilyColoring_def H ℱ' c).mp hc
    refine (isFamilyColoring_def H ℱ c).mpr ⟨hprop, fun H' hH' ⟨F, hF, ⟨φ⟩⟩ hbi ↦ ?_⟩
    have hV' : V(H').Finite := Set.toFinite _
    have hVF : V(F).Finite := by
      rw [← Set.finite_coe_iff] at hV' ⊢
      exact Finite.of_equiv _ φ.toEquiv
    have hord_eq : F.order = H'.order := φ.order_eq.symm
    have h3 : 3 ≤ H'.order := by
      have hu' : H'.IsUniform r := φ.isUniform_iff.mpr (hℱ_unif F hF)
      by_cases hemp : E(H') = ∅
      · have hconn' : H'.IsConnected := φ.isConnected_iff.mpr (hℱ_conn F hF)
        obtain ⟨hbi_fin, hbi_card⟩ := isBicolored_iff.mp hbi
        obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hV').mp (by
          by_contra hle
          have h1 : (c '' V(H')).ncard ≤ 1 :=
            (Set.ncard_image_le hV').trans (by omega)
          omega)
        obtain ⟨p, -⟩ := (isConnected_iff_exists_isPath.mp hconn').2 ha hb
        cases p with
        | nil _ => exact absurd rfl hab
        | @cons _ _ _ e he _ _ _ _ => rw [hemp] at he; exact absurd he (Set.notMem_empty e)
      · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hle := Set.ncard_le_ncard (H'.subset_vertexSet_of_mem_edgeSet he) hV'
        rw [hu'.ncard_eq he, ← order_def] at hle
        omega
    exact hfam hH' ⟨F, ⟨hF, hVF, hord_eq ▸ h3⟩, ⟨φ⟩⟩ hbi
  simp only [familyChromaticNumber_def, hcol_iff, ℱ']

private lemma exists_good_subhypergraph_of_n_d {r n d : ℕ} (hr : 3 ≤ r) (hd4 : 4 ≤ d)
    (hn2000 : 2000 * r ≤ n)
    (hn_sqrt : (Nat.ceil (4 * (25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 /
      (3 : ℝ) ^ (r - 1))) + 10) ^ 2 ≤ n)
    (hn4r2 : 4 * r ^ 2 ≤ n)
    (hn_c1 : Nat.ceil (4 * (r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ 3 /
      (25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 / (3 : ℝ) ^ (r - 1))) + 10 ≤ n)
    (hlow_d : (25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 / (3 : ℝ) ^ (r - 1)) *
      (Real.log n / n) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) ^ 3)
    (hup_d : (d : ℝ) ^ 3 ≤ 2 * (25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 / (3 : ℝ) ^ (r - 1)) *
      (Real.log n / n) * (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ 3) :
    ∃ H : Hypergraph (Fin n), H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree ≤ d ∧
      ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
        H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c := by
  classical
  let a_r : ℝ := 25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 / (3 : ℝ) ^ (r - 1)
  have ha_pos : 0 < a_r := by positivity
  set D : ℕ := (n - 1).choose (r - 1)
  have h4n : 4 ≤ n := le_trans (by have := hr; omega) hn2000
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h4n
    linarith [exp_one_le_four]
  have hD_lb := choose_ge_div_pow hr (by omega : r ≤ n)
  have hD_ge_n : (n : ℝ) ≤ (D : ℝ) := by
    have hsq_ge : (n : ℝ) ≤ ((n : ℝ) / (2 * (r : ℝ))) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hcast : (4 * r ^ 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4r2
      nlinarith
    have hpow_ge : ((n : ℝ) / (2 * (r : ℝ))) ^ 2 ≤ ((n : ℝ) / (2 * (r : ℝ))) ^ (r - 1) :=
      pow_le_pow_right₀ (by
        rw [le_div_iff₀ (by positivity)]
        have : (2 * r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
        linarith) (by omega : 2 ≤ r - 1)
    exact (hsq_ge.trans hpow_ge).trans hD_lb
  have hDn_le : (D : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ r := by
    have hD_nat : D ≤ n ^ (r - 1) := by
      have h1 : (r - 1).factorial * D ≤ (n - 1) ^ (r - 1) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
      exact (Nat.le_mul_of_pos_left D (Nat.factorial_pos _)).trans
        (h1.trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _))
    have hD_r : (D : ℝ) ≤ (n : ℝ) ^ (r - 1) := by exact_mod_cast hD_nat
    calc
      (D : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (r - 1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hD_r hn_pos.le
      _ = (n : ℝ) ^ ((r - 1) + 1) := (pow_succ (n : ℝ) (r - 1)).symm
      _ = (n : ℝ) ^ r := by congr 1; omega
  have hlog_Dn_nonneg : 0 ≤ Real.log ((D : ℝ) * (n : ℝ)) := by
    refine Real.log_nonneg ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := hn1.trans hD_ge_n
    nlinarith
  have h8log : 8 * Real.log ((D : ℝ) * (n : ℝ)) ≤ (d : ℝ) := by
    have hlog_Dn : Real.log ((D : ℝ) * (n : ℝ)) ≤ (r : ℝ) * Real.log (n : ℝ) := by
      calc
        Real.log ((D : ℝ) * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ r) :=
          Real.log_le_log (by positivity) hDn_le
        _ = (r : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) r
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hcub : (8 * Real.log ((D : ℝ) * (n : ℝ))) ^ 3 ≤ (d : ℝ) ^ 3 := by
      have h1 : (8 * Real.log ((D : ℝ) * (n : ℝ))) ^ 3 ≤ (8 * (r : ℝ) * Real.log (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      have h2 : (8 * (r : ℝ)) ^ 3 ≤ (a_r / (4 * (r : ℝ) ^ 2)) * (n : ℝ) := by
        have hceil_nat : Nat.ceil (4 * (r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ 3 / a_r) ≤ n := by
          have := hn_c1; dsimp only [a_r]; omega
        have hc : 4 * (r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ 3 / a_r ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_nat)
        rw [div_le_iff₀ ha_pos] at hc
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have h3 : (a_r / (4 * (r : ℝ) ^ 2)) * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤
          a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 := by
        have hD_sq : ((n : ℝ) / (2 * (r : ℝ))) ^ 2 ≤ (D : ℝ) := by
          have hp : ((n : ℝ) / (2 * (r : ℝ))) ^ 2 ≤ ((n : ℝ) / (2 * (r : ℝ))) ^ (r - 1) :=
            pow_le_pow_right₀ (by
              rw [le_div_iff₀ (by positivity)]
              have : (2 * r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
              linarith) (by omega : 2 ≤ r - 1)
          exact hp.trans hD_lb
        have hD2_ge : (Real.log (n : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hlog_le_n 2).trans
            (pow_le_pow_left₀ hn_pos.le hD_ge_n 2)
        calc
          (a_r / (4 * (r : ℝ) ^ 2)) * (n : ℝ) * (Real.log (n : ℝ)) ^ 3
            = a_r * (Real.log (n : ℝ) / (n : ℝ)) * (((n : ℝ) / (2 * (r : ℝ))) ^ 2) *
                (Real.log (n : ℝ)) ^ 2 := by
              field_simp [hn_pos.ne', hr_pos.ne']
              norm_num
          _ ≤ a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) * (D : ℝ) ^ 2 := by
              have hm1 := mul_le_mul_of_nonneg_left hD_sq
                (by positivity : 0 ≤ a_r * (Real.log (n : ℝ) / (n : ℝ)))
              exact mul_le_mul hm1 hD2_ge (by positivity) (by positivity)
          _ = a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 := by ring
      have h4 : (8 * (r : ℝ) * Real.log (n : ℝ)) ^ 3 ≤
          (a_r / (4 * (r : ℝ) ^ 2)) * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
        have hrew : (8 * (r : ℝ) * Real.log (n : ℝ)) ^ 3 =
            (8 * (r : ℝ)) ^ 3 * (Real.log (n : ℝ)) ^ 3 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      exact h1.trans (h4.trans (h3.trans hlow_d))
    by_contra hlt; push Not at hlt
    have : (d : ℝ) ^ 3 < (8 * Real.log ((D : ℝ) * (n : ℝ))) ^ 3 :=
      pow_lt_pow_left₀ hlt hd_pos.le (by decide)
    linarith
  set s : ℝ := Real.sqrt (2 * (d : ℝ) * Real.log ((D : ℝ) * (n : ℝ)))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_half : s ≤ (d : ℝ) / 2 := by
    have hsq : s ^ 2 ≤ ((d : ℝ) / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs_nonneg, Real.sqrt_sq (by positivity)] at h1
  have hd_le_D : (d : ℝ) ≤ (D : ℝ) := by
    have hlog_le_2sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc
        Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt (n : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)]
    have h4a_le_sqrt : 4 * a_r ≤ Real.sqrt (n : ℝ) := by
      have h1 : (Nat.ceil (4 * a_r) : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
        have hnat : Nat.ceil (4 * a_r) ^ 2 ≤ n :=
          (Nat.pow_le_pow_left (Nat.le_add_right _ 10) 2).trans hn_sqrt
        exact_mod_cast hnat
      exact (Nat.le_ceil _).trans h1
    have h2a_le_1 : 2 * a_r * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc
        2 * a_r * (Real.log (n : ℝ) / (n : ℝ))
          ≤ 2 * a_r * (2 * Real.sqrt (n : ℝ) / (n : ℝ)) := by gcongr
        _ = (4 * a_r) / Real.sqrt (n : ℝ) := by
            conv_lhs => rhs; rw [← hsq]
            field_simp [hsqrt_pos.ne']
            rw [Real.sqrt_sq hsqrt_pos.le]
            ring
        _ ≤ 1 := (div_le_one hsqrt_pos).mpr h4a_le_sqrt
    have hcub : (d : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := by
      calc
        (d : ℝ) ^ 3 ≤ 2 * a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 := hup_d
        _ ≤ 1 * (D : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h2a_le_1 (by positivity)
        _ = (D : ℝ) ^ 3 := one_mul _
    by_contra hlt; push Not at hlt
    have : (D : ℝ) ^ 3 < (d : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hD_pos.le (by decide)
    linarith
  have hp_nonneg : 0 ≤ ((d : ℝ) - s) / (D : ℝ) := div_nonneg (by linarith) hD_pos.le
  have hp_le_one : ((d : ℝ) - s) / (D : ℝ) ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
  let p : unitInterval := ⟨((d : ℝ) - s) / (D : ℝ), ⟨hp_nonneg, hp_le_one⟩⟩
  have hpD : (p : ℝ) * (D : ℝ) = (d : ℝ) - s := div_mul_cancel₀ _ hD_pos.ne'
  have hp_thresh : lemmaEightThreshold r n ≤ (p : ℝ) := by
    rw [lemmaEightThreshold_def]
    have hbase_le :
        ((r : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ)) * (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1)) ≤
          (p : ℝ) ^ 3 := by
      have hhalf_d : (d : ℝ) / 2 ≤ (p : ℝ) * (D : ℝ) := by linarith
      have hd3_le : (d : ℝ) ^ 3 ≤ 8 * ((p : ℝ) * (D : ℝ)) ^ 3 := by
        calc
          (d : ℝ) ^ 3 = (2 * ((d : ℝ) / 2)) ^ 3 := by ring
          _ ≤ (2 * ((p : ℝ) * (D : ℝ))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
          _ = 8 * ((p : ℝ) * (D : ℝ)) ^ 3 := by ring
      have hpow9 : (2 : ℝ) ^ (r + 9) = 8 * (2 : ℝ) ^ (r + 6) := by
        rw [show r + 9 = 3 + (r + 6) by omega, pow_add]; norm_num
      have hrew : ((r : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ)) *
          (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1)) * (4 * (D : ℝ) ^ 3) =
          (1 / 2 : ℝ) * (a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3) := by
        dsimp only [a_r]; rw [hpow9]; ring
      have hmul4 :
          ((r : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ)) *
            (25 * (2 : ℝ) ^ (r + 6) / (3 : ℝ) ^ (r - 1)) * (4 * (D : ℝ) ^ 3) ≤
          (p : ℝ) ^ 3 * (4 * (D : ℝ) ^ 3) := by
        rw [hrew]
        linarith [show (p : ℝ) ^ 3 * (4 * (D : ℝ) ^ 3) = 4 * ((p : ℝ) * (D : ℝ)) ^ 3 by ring]
      exact le_of_mul_le_mul_right hmul4 (by positivity)
    have hrpow := Real.rpow_le_rpow (by positivity) hbase_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hp3 : ((p : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (p : ℝ) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := hp_nonneg
      rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp0]
      norm_num
    rwa [hp3] at hrpow
  let μ : Measure (Hypergraph (Fin n)) := binomialRandomUniform r n p
  let E₁ : Set (Hypergraph (Fin n)) :=
    {H | V(H) = Set.univ ∧ H.IsSubhypergraph (completeUniform r n) ∧ H.IsUniform r}
  let E₂ : Set (Hypergraph (Fin n)) := {H | H.maxDegree ≤ d}
  let E₃ : Set (Hypergraph (Fin n)) :=
    {H | ∀ c : Fin n → Fin (n / r), ∃ H' : Hypergraph (Fin n),
      H'.IsSubhypergraph H ∧ IsBalancedTriangle H' r ∧ IsAtMostBicolored H' c}
  have hE₁ : μ.real E₁ = 1 := by
    simpa [μ, E₁, completeUniform_def] using binomialRandomUniform_real_support r n p
  have hE₂ : (3 / 4 : ℝ) ≤ μ.real E₂ := by
    have hgt := binomialRandomUniform_real_maxDegree_gt_le (by omega : 2 ≤ r)
      (by omega : r ≤ n) (by omega : 0 < d) (p := p) rfl
    have hcompl : E₂ᶜ = {H : Hypergraph (Fin n) | d < H.maxDegree} := by ext H; simp [E₂]
    have hfrac : (((r : ℝ) - 1) / ((n : ℝ) - 1)) ^ (r - 1) ≤ 1 / 4 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hbase : ((r : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have hnat : 2 * r ≤ n := by omega
        have hc : (2 * r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      calc
        (((r : ℝ) - 1) / ((n : ℝ) - 1)) ^ (r - 1) ≤ (1 / 2 : ℝ) ^ (r - 1) :=
          pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hbase _
        _ ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ r - 1)
        _ = 1 / 4 := by norm_num
    have h1 := probReal_compl_eq_one_sub (μ := μ) (s := E₂) MeasurableSet.of_discrete
    rw [hcompl] at h1
    linarith
  have hE₃ : (3 / 4 : ℝ) ≤ μ.real E₃ := by
    have h3 := binomialRandomUniform_real_forall_coloring_exists_balancedTriangle_ge
      hr (max_le hn2000 (by omega)) hp_thresh
    have hnn : (4 : ℝ) ≤ (n : ℝ) ^ n := by
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2n 2
        _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ n)
    have hinv : 1 / (n : ℝ) ^ n ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnn
    linarith
  have hnonempty : (E₁ ∩ E₂ ∩ E₃).Nonempty := by
    have hcompl_eq : (E₁ ∩ E₂ ∩ E₃)ᶜ = E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ) := by
      ext H; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
    have hc1 : μ.real E₁ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (μ := μ) (s := E₁) MeasurableSet.of_discrete, hE₁]; norm_num
    have hc2 : μ.real E₂ᶜ ≤ 1 / 4 := by
      rw [probReal_compl_eq_one_sub (μ := μ) (s := E₂) MeasurableSet.of_discrete]; linarith
    have hc3 : μ.real E₃ᶜ ≤ 1 / 4 := by
      rw [probReal_compl_eq_one_sub (μ := μ) (s := E₃) MeasurableSet.of_discrete]; linarith
    have hu1 := measureReal_union_le (μ := μ) E₁ᶜ (E₂ᶜ ∪ E₃ᶜ)
    have hu2 := measureReal_union_le (μ := μ) E₂ᶜ E₃ᶜ
    have hcu : μ.real (E₁ ∩ E₂ ∩ E₃)ᶜ ≤ 1 / 2 := by
      rw [hcompl_eq]
      linarith
    have hpos : 0 < μ.real (E₁ ∩ E₂ ∩ E₃) := by
      have h1 := probReal_compl_eq_one_sub (μ := μ) (s := E₁ ∩ E₂ ∩ E₃) MeasurableSet.of_discrete
      linarith
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  obtain ⟨H, ⟨⟨_, hH_sub, _⟩, hH_deg⟩, hH_tri⟩ := hnonempty
  exact ⟨H, hH_sub, hH_deg, hH_tri⟩

/-- **Non-asymptotic lower bound for `ℱ`-coloring**: for `3 ≤ r` and any family `ℱ` of connected
`r`-uniform hypergraphs containing a balanced triangle of uniformity `r`, there exists `d₀ : ℕ`
such that for all `d ≥ d₀`,
`(lowerBoundConst r * (d ^ 3 / Real.log d)) ^ (1 / (3 * r - 4)) ≤
  maxFamilyChromaticNumber r ℱ d`. -/
theorem exists_maxFamilyChromaticNumber_ge_lowerBound {U : Type*} {r : ℕ} (hr : 3 ≤ r)
    {ℱ : Set (Hypergraph U)} (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hℱ_tri : ∃ F ∈ ℱ, IsBalancedTriangle F r) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log d)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) ≤
        (maxFamilyChromaticNumber r ℱ d : ℝ) := by
  classical
  let a_r : ℝ := 25 * (2 : ℝ) ^ (r + 9) * (r : ℝ) ^ 2 / (3 : ℝ) ^ (r - 1)
  have ha_pos : 0 < a_r := by positivity
  let N₁ : ℕ := max (max (2000 * r) ((Nat.ceil (4 * a_r) + 10) ^ 2))
    (max (max (4 * r ^ 2) (2 * r * (3 * r - 4)))
      (max (Nat.ceil (4 * (r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ 3 / a_r) + 10)
        (Nat.ceil ((2 * (r : ℝ)) ^ (3 * r - 3) / a_r) + 10)))
  obtain ⟨d₀, hd₀4, hnd⟩ := exists_n_d_bound hr N₁ (by
    have : 2000 * r ≤ N₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    have : 10 * r ≤ 2000 * r := by omega
    have : 4 ≤ 2000 * r := by omega
    exact max_le (by omega) (by omega))
  refine ⟨d₀, fun d hd ↦ ?_⟩
  obtain ⟨n, hnN₁, hlow_d, hup_d⟩ := hnd d hd
  have hn2000 : 2000 * r ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN₁
  have hn_sqrt : (Nat.ceil (4 * a_r) + 10) ^ 2 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN₁
  have hn4r2 : 4 * r ^ 2 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hnN₁
  have hn_c1 : Nat.ceil (4 * (r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ 3 / a_r) + 10 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN₁
  have hn_c2 : Nat.ceil ((2 * (r : ℝ)) ^ (3 * r - 3) / a_r) + 10 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN₁
  obtain ⟨H, hH_sub, hH_deg, hH_tri⟩ := exists_good_subhypergraph_of_n_d hr (hd₀4.trans hd)
    hn2000 hn_sqrt hn4r2 hn_c1 hlow_d hup_d
  set D : ℕ := (n - 1).choose (r - 1)
  have h4n : 4 ≤ n := le_trans (by have := hr; omega) hn2000
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hr34_pos : (0 : ℝ) < 3 * (r : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hlog_n1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h4n
    linarith [exp_one_le_four]
  have hD_lb := choose_ge_div_pow hr (by omega : r ≤ n)
  let ℱ' : Set (Hypergraph U) := {F ∈ ℱ | V(F).Finite ∧ 3 ≤ F.order}
  have hℱ'_props : ∀ F ∈ ℱ', F.IsConnected ∧ 3 ≤ F.order :=
    fun F hF ↦ ⟨hℱ_conn F hF.1, hF.2.2⟩
  have hχ_gt : n / r < familyChromaticNumber H ℱ := by
    rw [familyChromaticNumber_eq_filter_finite_three hr hℱ_conn hℱ_unif H]
    by_contra hle; push Not at hle
    have hcol_ex : ∃ k, IsKFamilyColorable H ℱ' k :=
      ⟨_, isKFamilyColorable_of_isSubhypergraph_completeUniform (by omega : 2 ≤ r)
        hℱ'_props hH_sub hH_deg⟩
    have hcol : IsKFamilyColorable H ℱ' (n / r) :=
      (isKFamilyColorable_familyChromaticNumber hcol_ex).mono hle
    have hn_div_pos : 1 ≤ n / r := Nat.div_pos (by have := hr; have := hn2000; omega) (by omega)
    obtain ⟨c', hc'⟩ := (isKFamilyColorable_iff_fin hn_div_pos).mp hcol
    obtain ⟨hprop, hfam⟩ := (isFamilyColoring_def H ℱ' c').mp hc'
    obtain ⟨H', hH'sub, hH'bt, hH'atmost⟩ := hH_tri c'
    obtain ⟨F₀, hF₀_mem, hF₀_bt⟩ := hℱ_tri
    obtain ⟨φ₁⟩ := (isBalancedTriangle_iff_nonempty_iso (by omega : 2 ≤ r)).mp hH'bt
    obtain ⟨φ₂⟩ := (isBalancedTriangle_iff_nonempty_iso (by omega : 2 ≤ r)).mp hF₀_bt
    let φ : H'.Iso F₀ := φ₁.trans φ₂.symm
    obtain ⟨E₁', _, _, _, _, _, _, _, _, hc₁', _, _, _, hE', _⟩ :=
      isBalancedTriangle_iff.mp hH'bt
    have he1' : E₁' ∈ E(H') := hE' ▸ Set.mem_insert _ _
    have hcard' : 3 ≤ E₁'.ncard := by rw [hc₁']; omega
    have hV' : V(H').Finite := Set.toFinite _
    have hVF₀ : V(F₀).Finite := by
      rw [← Set.finite_coe_iff] at hV' ⊢
      exact Finite.of_equiv _ φ.toEquiv
    have hord' : 3 ≤ H'.order := by
      have hle' := Set.ncard_le_ncard (H'.subset_vertexSet_of_mem_edgeSet he1') hV'
      rw [← order_def] at hle'
      omega
    have hF₀' : F₀ ∈ ℱ' := ⟨hF₀_mem, hVF₀, by rw [← φ.order_eq]; exact hord'⟩
    have hH'bi : IsBicolored H' c' :=
      (IsProperColoring.isBicolored_iff_isAtMostBicolored hprop hH'sub ⟨E₁', he1'⟩).mpr hH'atmost
    exact hfam hH'sub ⟨F₀, hF₀', ⟨φ⟩⟩ hH'bi
  have hmax_eq : maxFamilyChromaticNumber r ℱ d = maxFamilyChromaticNumber r ℱ' d := by
    simp only [maxFamilyChromaticNumber_def]
    congr 1; ext k
    exact ⟨fun ⟨m, Hm, hsubm, hdegm, hkm⟩ ↦ ⟨m, Hm, hsubm, hdegm,
      (familyChromaticNumber_eq_filter_finite_three hr hℱ_conn hℱ_unif Hm).symm.trans hkm⟩,
      fun ⟨m, Hm, hsubm, hdegm, hkm⟩ ↦ ⟨m, Hm, hsubm, hdegm,
      (familyChromaticNumber_eq_filter_finite_three hr hℱ_conn hℱ_unif Hm).trans hkm⟩⟩
  have hχ_le_max : (familyChromaticNumber H ℱ : ℝ) ≤ (maxFamilyChromaticNumber r ℱ d : ℝ) := by
    rw [familyChromaticNumber_eq_filter_finite_three hr hℱ_conn hℱ_unif H, hmax_eq]
    exact Nat.cast_le.mpr (familyChromaticNumber_le_maxFamilyChromaticNumber_of_maxDegree_le
      (by omega : 2 ≤ r) hℱ'_props hH_sub hH_deg)
  have hx1_le_χ : ((n / r + 1 : ℕ) : ℝ) ≤ (familyChromaticNumber H ℱ : ℝ) := by
    exact_mod_cast (show n / r + 1 ≤ familyChromaticNumber H ℱ by omega)
  have hn_le_rx1 : (n : ℝ) ≤ (r : ℝ) * ((n / r + 1 : ℕ) : ℝ) := by
    have hnat : n ≤ r * (n / r + 1) := (Nat.lt_mul_div_succ n (by omega : 0 < r)).le
    exact_mod_cast hnat
  have hlog_n_le : Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * Real.log (d : ℝ) := by
    have hpow_ge : (n : ℝ) ^ (3 * r - 5) ≤ (d : ℝ) ^ 3 := by
      have hD_lb3 : ((n : ℝ) / (2 * (r : ℝ))) ^ (3 * (r - 1)) ≤ (D : ℝ) ^ 3 := by
        rw [mul_comm 3 (r - 1), pow_mul]
        exact pow_le_pow_left₀ (by positivity) hD_lb 3
      have hc2 : (2 * (r : ℝ)) ^ (3 * r - 3) / a_r ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      rw [div_le_iff₀ ha_pos] at hc2
      have hexp_eq : 3 * (r - 1) = 3 * r - 3 := by omega
      have hpow_split : (n : ℝ) ^ (3 * (r - 1)) = (n : ℝ) ^ (3 * r - 5) * (n : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hprod1 : (n : ℝ) ^ (3 * r - 5) ≤
          (a_r / (2 * (r : ℝ)) ^ (3 * r - 3)) * ((n : ℝ) ^ (3 * (r - 1)) / (n : ℝ)) := by
        have h2 : 1 ≤ (a_r / (2 * (r : ℝ)) ^ (3 * r - 3)) * (n : ℝ) := by
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith
        calc
          (n : ℝ) ^ (3 * r - 5)
            = 1 * (n : ℝ) ^ (3 * r - 5) := (one_mul _).symm
          _ ≤ ((a_r / (2 * (r : ℝ)) ^ (3 * r - 3)) * (n : ℝ)) * (n : ℝ) ^ (3 * r - 5) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (a_r / (2 * (r : ℝ)) ^ (3 * r - 3)) *
                (((n : ℝ) ^ (3 * r - 5) * (n : ℝ) ^ 2) / (n : ℝ)) := by
              field_simp [hn_pos.ne', hr_pos.ne']
          _ = (a_r / (2 * (r : ℝ)) ^ (3 * r - 3)) * ((n : ℝ) ^ (3 * (r - 1)) / (n : ℝ)) := by
              rw [← hpow_split]
      calc
        (n : ℝ) ^ (3 * r - 5)
          ≤ (a_r / (2 * (r : ℝ)) ^ (3 * r - 3)) * ((n : ℝ) ^ (3 * (r - 1)) / (n : ℝ)) := hprod1
        _ = a_r * (1 / (n : ℝ)) * (((n : ℝ) / (2 * (r : ℝ))) ^ (3 * (r - 1))) := by
            rw [← hexp_eq, div_pow]; field_simp [hn_pos.ne', hr_pos.ne']
        _ ≤ a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 := by
            have hq : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hlog_n1 hn_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq ha_pos.le) hD_lb3
              (by positivity) (by positivity)
        _ ≤ (d : ℝ) ^ 3 := hlow_d
    have hlog_pow := Real.log_le_log (by positivity) hpow_ge
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    have hdeg_ge : (4 : ℝ) ≤ ((3 * r - 5 : ℕ) : ℝ) := by
      have : 4 ≤ 3 * r - 5 := by omega
      exact_mod_cast this
    have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
    have h4_le : 4 * Real.log (n : ℝ) ≤ ((3 * r - 5 : ℕ) : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hdeg_ge hlog_n_nonneg
    linarith
  have hd_ge_4 : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd₀4.trans hd)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hD_ub := choose_le_exp_pow (n := n) hr
  let C_r : ℝ :=
    2 * a_r * (Real.exp 1) ^ (3 * r - 3) / ((r : ℝ) - 1) ^ (3 * r - 3)
  have hd3_ub : (d : ℝ) ^ 3 ≤ C_r * Real.log (n : ℝ) * (n : ℝ) ^ (3 * r - 4) := by
    have hD_ub3 : (D : ℝ) ^ 3 ≤
        (Real.exp 1) ^ (3 * r - 3) * (n : ℝ) ^ (3 * r - 3) / ((r : ℝ) - 1) ^ (3 * r - 3) := by
      calc
        (D : ℝ) ^ 3 ≤ ((Real.exp 1 * (n : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) ^ 3 :=
          pow_le_pow_left₀ hD_pos.le hD_ub 3
        _ = (Real.exp 1 * (n : ℝ) / ((r : ℝ) - 1)) ^ (3 * (r - 1)) := by
          rw [← pow_mul, mul_comm (r - 1) 3]
        _ = (Real.exp 1) ^ (3 * r - 3) * (n : ℝ) ^ (3 * r - 3) / ((r : ℝ) - 1) ^ (3 * r - 3) := by
          rw [show 3 * (r - 1) = 3 * r - 3 by omega, div_pow, mul_pow]
    have hpow_n : (n : ℝ) ^ (3 * r - 3) / (n : ℝ) = (n : ℝ) ^ (3 * r - 4) := by
      have : 3 * r - 3 = (3 * r - 4) + 1 := by omega
      rw [this, pow_succ]; field_simp [hn_pos.ne']
    calc
      (d : ℝ) ^ 3 ≤ 2 * a_r * (Real.log (n : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 := hup_d
      _ ≤ 2 * a_r * (Real.log (n : ℝ) / (n : ℝ)) *
            ((Real.exp 1) ^ (3 * r - 3) * (n : ℝ) ^ (3 * r - 3) / ((r : ℝ) - 1) ^ (3 * r - 3)) :=
          mul_le_mul_of_nonneg_left hD_ub3 (by positivity)
      _ = C_r * Real.log (n : ℝ) * ((n : ℝ) ^ (3 * r - 3) / (n : ℝ)) := by
          dsimp only [C_r]; ring
      _ = C_r * Real.log (n : ℝ) * (n : ℝ) ^ (3 * r - 4) := by rw [hpow_n]
  have hconst_prod :
      lowerBoundConst r * (C_r * (3 / 4 : ℝ) * (r : ℝ) ^ (3 * r - 4)) = 1 / 2 := by
    have h3pow : (3 : ℝ) ^ (r - 1) = 3 * (3 : ℝ) ^ (r - 2) := by
      have : r - 1 = (r - 2) + 1 := by omega
      rw [this, pow_succ']
    have hrpow : (r : ℝ) ^ (3 * r - 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ (3 * r - 4) := by
      rw [← pow_add]; congr 1; omega
    rw [lowerBoundConst_def]
    dsimp only [C_r, a_r]
    rw [h3pow, hrpow]
    field_simp [hr_pos.ne', hr1_pos.ne']
    ring
  have hmain_pow :
      lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log (d : ℝ)) ≤
        ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4) := by
    have hq_le : (d : ℝ) ^ 3 / Real.log (d : ℝ) ≤ C_r * (3 / 4 : ℝ) * (n : ℝ) ^ (3 * r - 4) := by
      rw [div_le_iff₀ hlog_d_pos]
      calc
        (d : ℝ) ^ 3 ≤ C_r * Real.log (n : ℝ) * (n : ℝ) ^ (3 * r - 4) := hd3_ub
        _ ≤ C_r * ((3 / 4 : ℝ) * Real.log (d : ℝ)) * (n : ℝ) ^ (3 * r - 4) := by
            gcongr
        _ = C_r * (3 / 4 : ℝ) * (n : ℝ) ^ (3 * r - 4) * Real.log (d : ℝ) := by ring
    have hn_pow_le :
        (n : ℝ) ^ (3 * r - 4) ≤ (r : ℝ) ^ (3 * r - 4) * ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hn_pos.le hn_le_rx1 _
    have hc_pos : 0 < lowerBoundConst r := by
      rw [lowerBoundConst_def]; positivity
    have hrhs_nonneg : 0 ≤ ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4) := pow_nonneg (Nat.cast_nonneg _) _
    calc
      lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log (d : ℝ))
        ≤ lowerBoundConst r * (C_r * (3 / 4 : ℝ) * (n : ℝ) ^ (3 * r - 4)) :=
          mul_le_mul_of_nonneg_left hq_le hc_pos.le
      _ ≤ lowerBoundConst r *
            (C_r * (3 / 4 : ℝ) * ((r : ℝ) ^ (3 * r - 4) * ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_pow_le (by positivity)) hc_pos.le
      _ = (lowerBoundConst r * (C_r * (3 / 4 : ℝ) * (r : ℝ) ^ (3 * r - 4))) *
            ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4) := by ring
      _ = (1 / 2 : ℝ) * ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4) := by rw [hconst_prod]
      _ ≤ ((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4) := by linarith
  have hexp_eq : (3 * (r : ℝ) - 4) = ((3 * r - 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 4 ≤ 3 * r), Nat.cast_mul]
    norm_num
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (3 * (r : ℝ) - 4) := one_div_pos.mpr hr34_pos
  have hlhs_nonneg : 0 ≤ lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log (d : ℝ)) := by
    rw [lowerBoundConst_def]; positivity
  have hrpow := Real.rpow_le_rpow hlhs_nonneg hmain_pow hexp_pos.le
  have hrhs_simp :
      (((n / r + 1 : ℕ) : ℝ) ^ (3 * r - 4)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) =
        ((n / r + 1 : ℕ) : ℝ) := by
    rw [hexp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : 3 * r - 4 ≠ 0)), Real.rpow_one]
  rw [hrhs_simp] at hrpow
  exact hrpow.trans (hx1_le_χ.trans hχ_le_max)

/-- **Asymptotic lower bound for `ℱ`-coloring**: for `3 ≤ r` and any family `ℱ` of connected
`r`-uniform hypergraphs containing a balanced triangle of uniformity `r`,
`((d ^ 3 / Real.log d) ^ (1 / (3 * r - 4))) =O[Filter.atTop] maxFamilyChromaticNumber r ℱ d`. -/
theorem maxFamilyChromaticNumber_isBigO_lowerBound {U : Type*} {r : ℕ} (hr : 3 ≤ r)
    {ℱ : Set (Hypergraph U)} (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hℱ_tri : ∃ F ∈ ℱ, IsBalancedTriangle F r) :
    (fun d : ℕ ↦ ((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)))
      =O[Filter.atTop] (fun d : ℕ ↦ (maxFamilyChromaticNumber r ℱ d : ℝ)) := by
  obtain ⟨d₀, hd₀⟩ := exists_maxFamilyChromaticNumber_ge_lowerBound hr hℱ_conn hℱ_unif hℱ_tri
  have hc_pos : 0 < lowerBoundConst r := by
    rw [lowerBoundConst_def]
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    positivity
  let C : ℝ := (lowerBoundConst r) ^ (-((1 : ℝ) / (3 * (r : ℝ) - 4)))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨max d₀ 2, fun d hd ↦ ?_⟩⟩
  have hd_ge_d₀ : d₀ ≤ d := (le_max_left _ _).trans hd
  have hd2 : 2 ≤ d := (le_max_right _ _).trans hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (3 * (r : ℝ) - 4) := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have : (0 : ℝ) < 3 * (r : ℝ) - 4 := by linarith
    positivity
  have hq_nonneg : 0 ≤ (d : ℝ) ^ 3 / Real.log (d : ℝ) := by positivity
  have h1 : (lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log (d : ℝ))) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) ≤
      (maxFamilyChromaticNumber r ℱ d : ℝ) := hd₀ d hd_ge_d₀
  have hmul_rpow :
      (lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log (d : ℝ))) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) =
      (lowerBoundConst r) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) *
        ((d : ℝ) ^ 3 / Real.log (d : ℝ)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) :=
    Real.mul_rpow hc_pos.le hq_nonneg
  have hinv : C * (lowerBoundConst r) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) = 1 := by
    dsimp only [C]
    rw [← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero]
  have hlhs_nonneg : 0 ≤ ((d : ℝ) ^ 3 / Real.log (d : ℝ)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) :=
    Real.rpow_nonneg hq_nonneg _
  have hrhs_nonneg : 0 ≤ (maxFamilyChromaticNumber r ℱ d : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  calc
    ((d : ℝ) ^ 3 / Real.log (d : ℝ)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4))
      = C * ((lowerBoundConst r) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) *
          ((d : ℝ) ^ 3 / Real.log (d : ℝ)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = C * (lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log (d : ℝ))) ^
          ((1 : ℝ) / (3 * (r : ℝ) - 4)) := by rw [← hmul_rpow]
    _ ≤ C * (maxFamilyChromaticNumber r ℱ d : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc_pos.le _)

/-- Concrete intended-domain specialization of `maxFamilyChromaticNumber_isBigO_lowerBound` on the
singleton family `{balancedTriangle 3}` of `3`-uniform balanced triangles. -/
theorem nonvacuous_lowerBound_singleton_balancedTriangle_three :
    (fun d : ℕ ↦ ((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (3 : ℝ) - 4)))
      =O[Filter.atTop]
        (fun d : ℕ ↦ (maxFamilyChromaticNumber 3 ({balancedTriangle 3} : Set _) d : ℝ)) :=
  maxFamilyChromaticNumber_isBigO_lowerBound (by decide)
    (fun _ hF ↦ hF ▸ isConnected_balancedTriangle (by decide))
    (fun _ hF ↦ hF ▸ isUniform_balancedTriangle (by decide))
    ⟨balancedTriangle 3, Set.mem_singleton _, isBalancedTriangle_balancedTriangle (by decide)⟩

end TheoremLowerBound

end Papers.arxiv_2607_06082
