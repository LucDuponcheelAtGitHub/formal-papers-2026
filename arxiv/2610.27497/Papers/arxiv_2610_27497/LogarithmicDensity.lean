module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "On a Notion of Density
   Related to Restricted Diophantine Approximation", arXiv:2610.27497v1,
   https://arxiv.org/abs/2610.27497v1. Original paper copyright (c) 2026 Chance Sanford, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-!
# Prefix Counting Function and Logarithmic Densities on Positive Integers

Provides the strict prefix counting function $\mathcal{A}(n) := \#\{a \in \mathcal{A} : a < n\}$
and the lower and upper logarithmic densities
$\underline{\varepsilon}(\mathcal{A}) := \liminf_{q \to \infty} \frac{\log \mathcal{A}(q)}{\log q}$
and
$\overline{\varepsilon}(\mathcal{A}) := \limsup_{q \to \infty} \frac{\log \mathcal{A}(q)}{\log q}$
used in Sections 3, 4, 6, and 7 of *On a Notion of Density Related to Restricted Diophantine
Approximation* (`arXiv:2610.27497v1`, `main_generalized.tex`).

## Main declarations

- `Papers.arxiv_2610_27497.countingFn`: strict prefix counting function $\mathcal{A}(n)$ on
  `Set ℕ+`.
- `Papers.arxiv_2610_27497.lowerLogDensity`, `Papers.arxiv_2610_27497.upperLogDensity`: lower and
  upper logarithmic densities $\underline{\varepsilon}(\mathcal{A})$ and
  $\overline{\varepsilon}(\mathcal{A})$.
- `Papers.arxiv_2610_27497.isBigO_rpow_of_upperLogDensity_lt`,
  `Papers.arxiv_2610_27497.upperLogDensity_le_of_isBigO_rpow`,
  `Papers.arxiv_2610_27497.le_lowerLogDensity_of_rpow_isBigO`: asymptotic power-law bridges.
- `Papers.arxiv_2610_27497.lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one`,
  `Papers.arxiv_2610_27497.upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one`: complement
  non-simultaneity rigidity (Section 3, Remark 2).
- `Papers.arxiv_2610_27497.upperLogDensity_eq_sInf_summable`: Dirichlet-series abscissa of
  convergence characterization (Section 3, Remark 3).
-/

public section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2610_27497

/-! ### Strict Prefix Counting Function -/

section CountingFn

/-- The set of positive integers strictly below `n` is finite. -/
theorem finite_setOf_val_lt (n : ℕ) : {v : ℕ+ | (v : ℕ) < n}.Finite :=
  (Set.finite_Iio n).preimage PNat.coe_injective.injOn

/-- Strict prefix counting function $\mathcal{A}(n) := \#\{a \in \mathcal{A} : a < n\}$ on
subsets $\mathcal{A} \subseteq \mathbb{N}^+$. -/
@[expose]
noncomputable def countingFn (A : Set ℕ+) (n : ℕ) : ℕ :=
  (A ∩ {v : ℕ+ | (v : ℕ) < n}).ncard

/-- Definitional unfolding of `countingFn`. -/
theorem countingFn_def (A : Set ℕ+) (n : ℕ) :
    countingFn A n = (A ∩ {v : ℕ+ | (v : ℕ) < n}).ncard :=
  rfl

/-- The empty set has zero prefix count at every threshold. -/
@[simp]
theorem countingFn_empty (n : ℕ) : countingFn ∅ n = 0 := by
  simp [countingFn_def]

/-- The full set $\mathbb{N}^+$ has prefix count $n - 1$ strictly below $n$. -/
theorem countingFn_univ (n : ℕ) : countingFn Set.univ n = n - 1 := by
  rw [countingFn_def, Set.univ_inter, ← Set.ncard_image_of_injective _ PNat.coe_injective]
  have himg : (PNat.val : ℕ+ → ℕ) '' {v : ℕ+ | (v : ℕ) < n} = (Finset.Ico 1 n : Set ℕ) := by
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.pos, hv⟩
    · rintro ⟨hm1, hmn⟩
      exact ⟨⟨m, hm1⟩, hmn, rfl⟩
  rw [himg, Set.ncard_coe_finset, Nat.card_Ico]

/-- Prefix count of any subset $\mathcal{A} \subseteq \mathbb{N}^+$ satisfies
$\mathcal{A}(n) \le n - 1$. -/
theorem countingFn_le (A : Set ℕ+) (n : ℕ) : countingFn A n ≤ n - 1 := by
  rw [← countingFn_univ n, countingFn_def, countingFn_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.subset_univ A))
    ((finite_setOf_val_lt n).subset Set.inter_subset_right)

/-- Complement partition identity: $\mathcal{A}(n) + \mathcal{A}^c(n) = n - 1$. -/
theorem countingFn_add_countingFn_compl (A : Set ℕ+) (n : ℕ) :
    countingFn A n + countingFn Aᶜ n = n - 1 := by
  rw [countingFn_def, countingFn_def, ← countingFn_univ n, countingFn_def]
  have hdisj : Disjoint (A ∩ {v : ℕ+ | (v : ℕ) < n}) (Aᶜ ∩ {v : ℕ+ | (v : ℕ) < n}) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have hunion : (A ∩ {v : ℕ+ | (v : ℕ) < n}) ∪ (Aᶜ ∩ {v : ℕ+ | (v : ℕ) < n}) =
      Set.univ ∩ {v : ℕ+ | (v : ℕ) < n} := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self]
  rw [← Set.ncard_union_eq hdisj ((finite_setOf_val_lt n).subset Set.inter_subset_right)
    ((finite_setOf_val_lt n).subset Set.inter_subset_right), hunion]

/-- Subadditivity of `countingFn` under finite unions. -/
theorem countingFn_union_le (A B : Set ℕ+) (n : ℕ) :
    countingFn (A ∪ B) n ≤ countingFn A n + countingFn B n := by
  rw [countingFn_def, countingFn_def, countingFn_def, Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

/-- Monotonicity of `countingFn` in the threshold argument. -/
theorem countingFn_mono_right (A : Set ℕ+) {m n : ℕ} (hmn : m ≤ n) :
    countingFn A m ≤ countingFn A n := by
  rw [countingFn_def, countingFn_def]
  refine Set.ncard_le_ncard ?_ ((finite_setOf_val_lt n).subset Set.inter_subset_right)
  rintro v ⟨hvA, hvm⟩
  exact ⟨hvA, lt_of_lt_of_le hvm hmn⟩

/-- Positivity characterization of `countingFn`: $0 < \mathcal{A}(n)$ iff some $v \in \mathcal{A}$
satisfies $v < n$. -/
theorem countingFn_pos_iff_exists_lt {A : Set ℕ+} {n : ℕ} :
    0 < countingFn A n ↔ ∃ v ∈ A, (v : ℕ) < n := by
  rw [countingFn_def, Set.ncard_pos ((finite_setOf_val_lt n).subset Set.inter_subset_right)]
  rfl

/-- For any nonempty subset $\mathcal{A} \subseteq \mathbb{N}^+$, $\mathcal{A}(n) > 0$ eventually
as $n \to \infty$. -/
theorem eventually_countingFn_pos {A : Set ℕ+} (hA : A.Nonempty) :
    ∀ᶠ n : ℕ in atTop, 0 < countingFn A n := by
  obtain ⟨a, ha⟩ := hA
  filter_upwards [eventually_ge_atTop ((a : ℕ) + 1)] with n hn
  exact countingFn_pos_iff_exists_lt.mpr ⟨a, ha, by omega⟩

end CountingFn

/-! ### Lower and Upper Logarithmic Densities -/

section LogDensity

/-- Lower logarithmic density
$\underline{\varepsilon}(\mathcal{A}) := \liminf_{q \to \infty} \frac{\log \mathcal{A}(q)}{\log q}$
of $\mathcal{A} \subseteq \mathbb{N}^+$. -/
@[expose]
noncomputable def lowerLogDensity (A : Set ℕ+) : ℝ :=
  liminf (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) atTop

/-- Upper logarithmic density
$\overline{\varepsilon}(\mathcal{A}) := \limsup_{q \to \infty} \frac{\log \mathcal{A}(q)}{\log q}$
of $\mathcal{A} \subseteq \mathbb{N}^+$. -/
@[expose]
noncomputable def upperLogDensity (A : Set ℕ+) : ℝ :=
  limsup (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) atTop

/-- Definitional unfolding of `lowerLogDensity`. -/
theorem lowerLogDensity_def (A : Set ℕ+) :
    lowerLogDensity A =
      liminf (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) atTop :=
  rfl

/-- Definitional unfolding of `upperLogDensity`. -/
theorem upperLogDensity_def (A : Set ℕ+) :
    upperLogDensity A =
      limsup (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) atTop :=
  rfl

private lemma eventually_logRatio_mem_Icc (A : Set ℕ+) :
    ∀ᶠ q : ℕ in atTop,
      0 ≤ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ) ∧
        Real.log (countingFn A q : ℝ) / Real.log (q : ℝ) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rcases Nat.eq_zero_or_pos (countingFn A q) with h0 | hpos
  · simp [h0]
  · have hc1 : (1 : ℝ) ≤ (countingFn A q : ℝ) := by exact_mod_cast hpos
    have hc_le_q : (countingFn A q : ℝ) ≤ (q : ℝ) := by
      have hle := countingFn_le A q
      exact_mod_cast (show countingFn A q ≤ q by omega)
    have hlogc_nonneg : 0 ≤ Real.log (countingFn A q : ℝ) := Real.log_nonneg hc1
    have hlogc_le : Real.log (countingFn A q : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by positivity) hc_le_q
    exact ⟨div_nonneg hlogc_nonneg hlogq_pos.le, (div_le_one hlogq_pos).mpr hlogc_le⟩

private lemma isBoundedUnder_le_logRatio (A : Set ℕ+) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) :=
  ⟨1, (eventually_logRatio_mem_Icc A).mono fun _ h ↦ h.2⟩

private lemma isBoundedUnder_ge_logRatio (A : Set ℕ+) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) :=
  ⟨0, (eventually_logRatio_mem_Icc A).mono fun _ h ↦ h.1⟩

private lemma isCoboundedUnder_le_logRatio (A : Set ℕ+) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) :=
  (isBoundedUnder_ge_logRatio A).isCoboundedUnder_le

private lemma isCoboundedUnder_ge_logRatio (A : Set ℕ+) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun q : ℕ ↦ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)) :=
  (isBoundedUnder_le_logRatio A).isCoboundedUnder_ge

/-- Lower bound $0 \le \underline{\varepsilon}(\mathcal{A})$. -/
theorem lowerLogDensity_nonneg (A : Set ℕ+) : 0 ≤ lowerLogDensity A :=
  le_liminf_of_le (isCoboundedUnder_ge_logRatio A)
    ((eventually_logRatio_mem_Icc A).mono fun _ h ↦ h.1)

/-- Ordering $\underline{\varepsilon}(\mathcal{A}) \le \overline{\varepsilon}(\mathcal{A})$. -/
theorem lowerLogDensity_le_upperLogDensity (A : Set ℕ+) :
    lowerLogDensity A ≤ upperLogDensity A :=
  liminf_le_limsup (isBoundedUnder_le_logRatio A) (isBoundedUnder_ge_logRatio A)

/-- Lower bound $0 \le \overline{\varepsilon}(\mathcal{A})$. -/
theorem upperLogDensity_nonneg (A : Set ℕ+) : 0 ≤ upperLogDensity A :=
  (lowerLogDensity_nonneg A).trans (lowerLogDensity_le_upperLogDensity A)

/-- Upper bound $\overline{\varepsilon}(\mathcal{A}) \le 1$. -/
theorem upperLogDensity_le_one (A : Set ℕ+) : upperLogDensity A ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_le_logRatio A)
    ((eventually_logRatio_mem_Icc A).mono fun _ h ↦ h.2)

/-- Upper bound $\underline{\varepsilon}(\mathcal{A}) \le 1$. -/
theorem lowerLogDensity_le_one (A : Set ℕ+) : lowerLogDensity A ≤ 1 :=
  (lowerLogDensity_le_upperLogDensity A).trans (upperLogDensity_le_one A)

/-- The empty set has lower logarithmic density $0$. -/
@[simp]
theorem lowerLogDensity_empty : lowerLogDensity ∅ = 0 := by
  simp [lowerLogDensity_def]

/-- The empty set has upper logarithmic density $0$. -/
@[simp]
theorem upperLogDensity_empty : upperLogDensity ∅ = 0 := by
  simp [upperLogDensity_def]

/-- If $\overline{\varepsilon}(\mathcal{A}) < \tau$, then $\mathcal{A}(q) = O(q^\tau)$. -/
theorem isBigO_rpow_of_upperLogDensity_lt {A : Set ℕ+} {τ : ℝ} (hτ : upperLogDensity A < τ) :
    (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ := by
  have hev := eventually_lt_of_limsup_lt hτ (isBoundedUnder_le_logRatio A)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hev, eventually_ge_atTop 2] with q hq_lt hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le τ), one_mul]
  rcases Nat.eq_zero_or_pos (countingFn A q) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact Real.rpow_nonneg hq_pos.le τ
  · have hc_pos : (0 : ℝ) < (countingFn A q : ℝ) := by exact_mod_cast hpos
    have hlog_lt : Real.log (countingFn A q : ℝ) < τ * Real.log (q : ℝ) :=
      (div_lt_iff₀ hlogq_pos).mp hq_lt
    calc (countingFn A q : ℝ)
        = Real.exp (Real.log (countingFn A q : ℝ)) := (Real.exp_log hc_pos).symm
      _ ≤ Real.exp (τ * Real.log (q : ℝ)) := Real.exp_le_exp.mpr hlog_lt.le
      _ = (q : ℝ) ^ τ := by rw [Real.rpow_def_of_pos hq_pos, mul_comm]

/-- If $\alpha \ge 0$ and $\mathcal{A}(n) = O(n^\alpha)$, then
$\overline{\varepsilon}(\mathcal{A}) \le \alpha$. -/
theorem upperLogDensity_le_of_isBigO_rpow {A : Set ℕ+} {α : ℝ} (hα : 0 ≤ α)
    (hO : (fun n : ℕ ↦ (countingFn A n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ α) :
    upperLogDensity A ≤ α := by
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  have hlim : Tendsto (fun q : ℕ ↦ α + max (Real.log C) 0 / Real.log (q : ℝ)) atTop (𝓝 α) := by
    have hlog_top : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun q : ℕ ↦ max (Real.log C) 0 / Real.log (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hle : ∀ᶠ q : ℕ in atTop,
      Real.log (countingFn A q : ℝ) / Real.log (q : ℝ) ≤
        α + max (Real.log C) 0 / Real.log (q : ℝ) := by
    filter_upwards [hC.bound, eventually_ge_atTop 2] with q hqC hq2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le α)] at hqC
    rcases Nat.eq_zero_or_pos (countingFn A q) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
      exact add_nonneg hα (div_nonneg (le_max_right _ _) hlogq_pos.le)
    · have hc_pos : (0 : ℝ) < (countingFn A q : ℝ) := by exact_mod_cast hpos
      have hlog_le : Real.log (countingFn A q : ℝ) ≤ Real.log C + α * Real.log (q : ℝ) := by
        calc Real.log (countingFn A q : ℝ)
            ≤ Real.log (C * (q : ℝ) ^ α) := Real.log_le_log hc_pos hqC
          _ = Real.log C + Real.log ((q : ℝ) ^ α) :=
              Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hq_pos α).ne'
          _ = Real.log C + α * Real.log (q : ℝ) := by rw [Real.log_rpow hq_pos]
      calc Real.log (countingFn A q : ℝ) / Real.log (q : ℝ)
          ≤ (Real.log C + α * Real.log (q : ℝ)) / Real.log (q : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hlogq_pos.le
        _ = α + Real.log C / Real.log (q : ℝ) := by
            rw [add_div, mul_div_cancel_right₀ _ hlogq_pos.ne', add_comm]
        _ ≤ α + max (Real.log C) 0 / Real.log (q : ℝ) := by
            gcongr
            exact le_max_left _ _
  calc upperLogDensity A
      ≤ limsup (fun q : ℕ ↦ α + max (Real.log C) 0 / Real.log (q : ℝ)) atTop :=
        limsup_le_limsup hle (isCoboundedUnder_le_logRatio A) hlim.isBoundedUnder_le
    _ = α := hlim.limsup_eq

/-- If $n^\alpha = O(\mathcal{A}(n))$, then $\alpha \le \underline{\varepsilon}(\mathcal{A})$. -/
theorem le_lowerLogDensity_of_rpow_isBigO {A : Set ℕ+} {α : ℝ}
    (hO : (fun n : ℕ ↦ (n : ℝ) ^ α) =O[atTop] fun n : ℕ ↦ (countingFn A n : ℝ)) :
    α ≤ lowerLogDensity A := by
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  have hlim : Tendsto (fun q : ℕ ↦ α - Real.log C / Real.log (q : ℝ)) atTop (𝓝 α) := by
    have hlog_top : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun q : ℕ ↦ Real.log C / Real.log (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have hle : ∀ᶠ q : ℕ in atTop,
      α - Real.log C / Real.log (q : ℝ) ≤
        Real.log (countingFn A q : ℝ) / Real.log (q : ℝ) := by
    filter_upwards [hC.bound, eventually_ge_atTop 2] with q hqC hq2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le α),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hqC
    have hrpow_pos : 0 < (q : ℝ) ^ α := Real.rpow_pos_of_pos hq_pos α
    have hc_pos : (0 : ℝ) < (countingFn A q : ℝ) := by
      by_contra! hle0
      have : C * (countingFn A q : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCpos.le hle0
      linarith
    have hlog_le : α * Real.log (q : ℝ) ≤ Real.log C + Real.log (countingFn A q : ℝ) := by
      calc α * Real.log (q : ℝ)
          = Real.log ((q : ℝ) ^ α) := (Real.log_rpow hq_pos α).symm
        _ ≤ Real.log (C * (countingFn A q : ℝ)) := Real.log_le_log hrpow_pos hqC
        _ = Real.log C + Real.log (countingFn A q : ℝ) := Real.log_mul hCpos.ne' hc_pos.ne'
    have hsub : α * Real.log (q : ℝ) - Real.log C ≤ Real.log (countingFn A q : ℝ) := by linarith
    calc α - Real.log C / Real.log (q : ℝ)
        = (α * Real.log (q : ℝ) - Real.log C) / Real.log (q : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hlogq_pos.ne']
      _ ≤ Real.log (countingFn A q : ℝ) / Real.log (q : ℝ) :=
          div_le_div_of_nonneg_right hsub hlogq_pos.le
  calc α = liminf (fun q : ℕ ↦ α - Real.log C / Real.log (q : ℝ)) atTop := hlim.liminf_eq.symm
    _ ≤ lowerLogDensity A :=
        liminf_le_liminf hle hlim.isBoundedUnder_ge (isCoboundedUnder_ge_logRatio A)

/-- Complement non-simultaneity: if $\overline{\varepsilon}(\mathcal{A}^c) < 1$, then
$\underline{\varepsilon}(\mathcal{A}) = 1$. -/
theorem lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one {A : Set ℕ+}
    (h : upperLogDensity Aᶜ < 1) : lowerLogDensity A = 1 := by
  refine le_antisymm (lowerLogDensity_le_one A) ?_
  obtain ⟨τ, hτ_gt, hτ_lt⟩ := exists_between h
  obtain ⟨C, hCpos, hC⟩ := (isBigO_rpow_of_upperLogDensity_lt hτ_gt).exists_pos
  have hlim : Tendsto (fun q : ℕ ↦ C * (q : ℝ) ^ (τ - 1)) atTop (𝓝 0) := by
    have hneg : 0 < 1 - τ := sub_pos.mpr hτ_lt
    have hp : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (τ - 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hp.const_mul C
  have hO : (fun q : ℕ ↦ (q : ℝ) ^ (1 : ℝ)) =O[atTop] fun q : ℕ ↦ (countingFn A q : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hC.bound, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 4] with q hqC hsmall hq4
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [Real.rpow_one, Real.norm_of_nonneg hq_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le τ)] at hqC
    have hsum : (countingFn A q : ℝ) + (countingFn Aᶜ q : ℝ) = (q : ℝ) - 1 := by
      have hnat := countingFn_add_countingFn_compl A q
      have hcast : ((countingFn A q + countingFn Aᶜ q : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hcast
      exact hcast
    have hcompl_lt : (countingFn Aᶜ q : ℝ) ≤ (q : ℝ) / 4 := by
      have hmul : C * (q : ℝ) ^ (τ - 1) * (q : ℝ) < (1 / 4) * (q : ℝ) :=
        mul_lt_mul_of_pos_right hsmall hq_pos
      have hpow : (q : ℝ) ^ (τ - 1) * (q : ℝ) = (q : ℝ) ^ τ := by
        calc (q : ℝ) ^ (τ - 1) * (q : ℝ)
            = (q : ℝ) ^ (τ - 1) * (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (q : ℝ) ^ (τ - 1 + 1) := (Real.rpow_add hq_pos _ _).symm
          _ = (q : ℝ) ^ τ := by ring_nf
      rw [mul_assoc, hpow] at hmul
      linarith
    have hq4R : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  exact le_lowerLogDensity_of_rpow_isBigO hO

/-- Complement non-simultaneity: if $\underline{\varepsilon}(\mathcal{A}) < 1$, then
$\overline{\varepsilon}(\mathcal{A}^c) = 1$. -/
theorem upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one {A : Set ℕ+}
    (h : lowerLogDensity A < 1) : upperLogDensity Aᶜ = 1 := by
  by_contra hne
  have hlt : upperLogDensity Aᶜ < 1 := lt_of_le_of_ne (upperLogDensity_le_one Aᶜ) hne
  linarith [lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one hlt]

/-- Dirichlet-series abscissa characterization:
$\overline{\varepsilon}(\mathcal{A}) =
\inf\{\nu > 0 : \sum_{a \in \mathcal{A}} a^{-\nu} < \infty\}$. -/
theorem upperLogDensity_eq_sInf_summable (A : Set ℕ+) :
    upperLogDensity A = sInf {ν : ℝ | 0 < ν ∧ Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-ν))} := by
  let S : Set ℝ := {ν : ℝ | 0 < ν ∧ Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-ν))}
  have hS_ne : S.Nonempty := by
    refine ⟨2, by norm_num, ?_⟩
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hinj : Function.Injective (fun a : A ↦ ((a : ℕ+) : ℕ)) := fun a b hab ↦
      Subtype.ext (PNat.coe_injective hab)
    exact hnat.comp_injective hinj
  have hS_lb : ∀ ν ∈ S, upperLogDensity A ≤ ν := by
    rintro ν ⟨hν0, hsum⟩
    refine upperLogDensity_le_of_isBigO_rpow hν0.le ?_
    refine IsBigO.of_bound (∑' a : A, ((a : ℕ) : ℝ) ^ (-ν)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le ν)]
    classical
    let s : Set A := {a : A | ((a : ℕ+) : ℕ) < n}
    have hs_fin : s.Finite :=
      (finite_setOf_val_lt n).preimage Subtype.coe_injective.injOn
    let F : Finset A := hs_fin.toFinset
    have hF_card : F.card = countingFn A n := by
      rw [countingFn_def]
      have himg : (Subtype.val : A → ℕ+) '' s = A ∩ {v : ℕ+ | (v : ℕ) < n} := by
        ext v
        simp only [Set.mem_image, s, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ⟨a.2, ha⟩, fun ⟨hvA, hvn⟩ ↦ ⟨⟨v, hvA⟩, hvn, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective,
        Set.ncard_eq_toFinset_card s hs_fin]
    have hsum_le : (F.card : ℝ) * (n : ℝ) ^ (-ν) ≤ ∑' a : A, ((a : ℕ) : ℝ) ^ (-ν) := by
      have hterm : ∀ a ∈ F, (n : ℝ) ^ (-ν) ≤ ((a : ℕ) : ℝ) ^ (-ν) := by
        intro a ha
        have halt : ((a : ℕ+) : ℕ) < n := (Set.Finite.mem_toFinset hs_fin).mp ha
        have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast (a : ℕ+).pos
        exact Real.rpow_le_rpow_of_nonpos ha_pos (by exact_mod_cast halt.le) (neg_nonpos.mpr hν0.le)
      calc (F.card : ℝ) * (n : ℝ) ^ (-ν)
          = ∑ _a ∈ F, (n : ℝ) ^ (-ν) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ F, ((a : ℕ) : ℝ) ^ (-ν) := Finset.sum_le_sum hterm
        _ ≤ ∑' a : A, ((a : ℕ) : ℝ) ^ (-ν) :=
            hsum.sum_le_tsum F fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [hF_card] at hsum_le
    have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hn_pos.le ν)
    have hcancel : (countingFn A n : ℝ) * (n : ℝ) ^ (-ν) * (n : ℝ) ^ ν = (countingFn A n : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  refine le_antisymm (le_csInf hS_ne hS_lb) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let τ : ℝ := upperLogDensity A + ε / 2
  let ν : ℝ := upperLogDensity A + ε
  have hτ_gt : upperLogDensity A < τ := by dsimp only [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := by dsimp only [τ]; linarith [upperLogDensity_nonneg A]
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith [upperLogDensity_nonneg A]
  have hν_mem : ν ∈ S := by
    refine ⟨hν_pos, ?_⟩
    obtain ⟨C₀, hC₀pos, hC₀⟩ := (isBigO_rpow_of_upperLogDensity_lt hτ_gt).exists_pos
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀.bound
    let C : ℝ := max C₀ (N₀ : ℝ)
    have hC_nonneg : 0 ≤ C := (le_max_left C₀ _).trans' hC₀pos.le
    have hcount_all : ∀ n : ℕ, 1 ≤ n → (countingFn A n : ℝ) ≤ C * (n : ℝ) ^ τ := by
      intro n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rcases le_or_gt N₀ n with hge | hlt
      · have hb := hN₀ n hge
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le τ)] at hb
        exact hb.trans
          (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (Real.rpow_nonneg hn_pos.le τ))
      · have hc_le : (countingFn A n : ℝ) ≤ (N₀ : ℝ) := by
          have h1 := countingFn_le A n
          exact_mod_cast (show countingFn A n ≤ N₀ by omega)
        have hrpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ τ := Real.one_le_rpow hn1R hτ_nonneg
        calc (countingFn A n : ℝ) ≤ (N₀ : ℝ) := hc_le
          _ ≤ C := le_max_right C₀ _
          _ ≤ C * (n : ℝ) ^ τ := le_mul_of_one_le_right hC_nonneg hrpow_ge
    let r : ℝ := (2 : ℝ) ^ (τ - ν)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
    have hr_lt : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by dsimp only [τ, ν]; linarith)
    have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    let B : ℝ := C * (2 : ℝ) ^ τ / (1 - r)
    refine summable_of_sum_le (fun a ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (c := B) fun F ↦ ?_
    classical
    let K : ℕ := F.sup (fun a : A ↦ Nat.log 2 ((a : ℕ+) : ℕ)) + 1
    have hmap : ∀ a ∈ F, Nat.log 2 ((a : ℕ+) : ℕ) ∈ Finset.range K := fun a ha ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun a : A ↦ Nat.log 2 ((a : ℕ+) : ℕ)) ha))
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hshell : ∀ k ∈ Finset.range K,
        (∑ a ∈ F.filter (fun a : A ↦ Nat.log 2 ((a : ℕ+) : ℕ) = k),
          (((a : ℕ+) : ℕ) : ℝ) ^ (-ν)) ≤ C * (2 : ℝ) ^ τ * r ^ k := by
      intro k _
      let Fk : Finset A := F.filter (fun a : A ↦ Nat.log 2 ((a : ℕ+) : ℕ) = k)
      have hterm : ∀ a ∈ Fk, (((a : ℕ+) : ℕ) : ℝ) ^ (-ν) ≤ (2 : ℝ) ^ (-ν * (k : ℝ)) := by
        intro a ha
        have hlog : Nat.log 2 ((a : ℕ+) : ℕ) = k := (Finset.mem_filter.mp ha).2
        have hpow_le : 2 ^ k ≤ ((a : ℕ+) : ℕ) := hlog ▸ Nat.pow_log_le_self 2 (a : ℕ+).pos.ne'
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hpow_le_real : ((2 ^ k : ℕ) : ℝ) ≤ (((a : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hpow_le
        have hle := Real.rpow_le_rpow_of_nonpos h2k_pos hpow_le_real (neg_nonpos.mpr hν_pos.le)
        have hpow_eq : ((2 ^ k : ℕ) : ℝ) ^ (-ν) = (2 : ℝ) ^ (-ν * (k : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, mul_comm]
        exact hle.trans_eq hpow_eq
      have hcard_le : Fk.card ≤ countingFn A (2 ^ (k + 1)) := by
        have hsub : (Subtype.val : A → ℕ+) '' (Fk : Set A) ⊆
            A ∩ {v : ℕ+ | (v : ℕ) < 2 ^ (k + 1)} := by
          rintro _ ⟨a, ha, rfl⟩
          have hlog : Nat.log 2 ((a : ℕ+) : ℕ) = k :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((a : ℕ+) : ℕ)
          rw [hlog] at hlt
          exact ⟨a.2, hlt⟩
        rw [countingFn_def, ← Set.ncard_coe_finset Fk,
          ← Set.ncard_image_of_injective _ Subtype.coe_injective]
        exact Set.ncard_le_ncard hsub ((finite_setOf_val_lt _).subset Set.inter_subset_right)
      have hcount_k : (countingFn A (2 ^ (k + 1)) : ℝ) ≤
          C * (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (k : ℝ)) := by
        have h1 := hcount_all (2 ^ (k + 1)) (Nat.one_le_pow _ 2 (by norm_num))
        have heq : ((2 ^ (k + 1) : ℕ) : ℝ) ^ τ = (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (k : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k + 1),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
          congr 1
          push_cast
          ring
        exact h1.trans_eq (by rw [heq]; ring)
      have hrpow_k : (2 : ℝ) ^ (τ * (k : ℝ)) * (2 : ℝ) ^ (-ν * (k : ℝ)) = r ^ k := by
        dsimp only [r]
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (τ - ν)) k,
          ← Real.rpow_mul zero_le_two]
        congr 1
        ring
      calc (∑ a ∈ Fk, (((a : ℕ+) : ℕ) : ℝ) ^ (-ν))
          ≤ ∑ _a ∈ Fk, (2 : ℝ) ^ (-ν * (k : ℝ)) := Finset.sum_le_sum hterm
        _ = (Fk.card : ℝ) * (2 : ℝ) ^ (-ν * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (countingFn A (2 ^ (k + 1)) : ℝ) * (2 : ℝ) ^ (-ν * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.rpow_nonneg zero_le_two _)
        _ ≤ (C * (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (k : ℝ))) * (2 : ℝ) ^ (-ν * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcount_k (Real.rpow_nonneg zero_le_two _)
        _ = C * (2 : ℝ) ^ τ * ((2 : ℝ) ^ (τ * (k : ℝ)) * (2 : ℝ) ^ (-ν * (k : ℝ))) := by ring
        _ = C * (2 : ℝ) ^ τ * r ^ k := by rw [hrpow_k]
    have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt.ne, show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr_pos.le _)) hr_sub_pos.le
    calc (∑ k ∈ Finset.range K,
            ∑ a ∈ F.filter (fun a : A ↦ Nat.log 2 ((a : ℕ+) : ℕ) = k),
              (((a : ℕ+) : ℕ) : ℝ) ^ (-ν))
        ≤ ∑ k ∈ Finset.range K, C * (2 : ℝ) ^ τ * r ^ k := Finset.sum_le_sum hshell
      _ = C * (2 : ℝ) ^ τ * ∑ k ∈ Finset.range K, r ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 : ℝ) ^ τ * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = B := by dsimp only [B]; ring
  exact csInf_le ⟨upperLogDensity A, hS_lb⟩ hν_mem

end LogDensity

end Papers.arxiv_2610_27497
