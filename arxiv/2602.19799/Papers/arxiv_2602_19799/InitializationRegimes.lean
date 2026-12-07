module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2602_19799.PathCondOpt
public import Papers.arxiv_2602_19799.PathLifting

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Order.Field

/-!
# Initialization Regimes and Source-Errata Witnesses

Formalizes closed-form and asymptotic expected path magnitudes in non-constant-width and
constant-width layered ReLU networks, DAG rescaling witnesses, and genuine-carrier source-errata
counterexamples for Arthur Lebeurrier, Titouan Vayer, and Rémi Gribonval, *Path-conditioned
training: a principled way to rescale ReLU neural networks* (`arXiv:2602.19799v2`), proved under
standard Lean axioms.

## Main declarations
- `stdInitEdgeExpected`, `stdInitEdgeExpected_pos`, `stdInitEdgeExpected_critical`,
  `tendsto_stdInitEdgeExpected_large_a_zero`, `tendsto_stdInitEdgeExpected_large_a_pos`,
  `tendsto_stdInitEdgeExpected_small_a_zero`, `tendsto_stdInitEdgeExpected_small_a_one`,
  `tendsto_stdInitEdgeExpected_small_a_ge_two`: non-constant-width initialization regimes
  (Appendix J.4).
- `stdInitEdgeExpected_constWidth_eq_sum`, `stdInitEdgeExpected_constWidth`,
  `stdInitEdgeExpected_constWidth_one`, `tendsto_constWidth_one_width_atTop`,
  `stdInitEdgeExpected_constWidth_geom`, `tendsto_constWidth_large_a_zero`,
  `tendsto_constWidth_large_a_pos`, `tendsto_constWidth_small_a_zero`,
  `tendsto_constWidth_small_a_one`, `tendsto_constWidth_small_a_ge_two`: constant-width regimes
  (Appendix J.5).
- `counterexample_coercive_without_injective`,
  `counterexample_chain3_pathLiftJacobian_not_fullRank`,
  `counterexample_sum_abs_pathLift_not_differentiable_at_zero`,
  `counterexample_alg_literal_rescale_suboptimal`, `witness_chain3_nontrivial_rescaling`,
  `counterexample_constant_diagonal_min_val`, `counterexample_regime_boundary_cases`: source-errata
  counterexamples and DAG witnesses.

## Source correspondence
- Section 5.3 (`sec:regimes`) and Appendix J.3–J.4 (`prop:expected-standard-init`,
  `eq:expected-kaiming`, `sec:nonconstantwidth`, lines 829–868, 1987–2035): `stdInitEdgeExpected`
  and non-constant-width regime theorems.
- Section 5.3 and Appendix J.5 (`eq:expected-constant-width`, `eq:expected-a1`, `eq:expected-aneq1`,
  `eq:expected-large-a`, `eq:expected-small-a`, lines 840–855, 2037–2092): constant-width closed
  forms and limits.

## Formalization Notes
- **Appendix F, Lemma F.4 (`lemma:coercive_property`, lines 1529–1566)**: coercivity of
  `pathCondObj B g` fails when $\ker(B) \neq \{0\}$ (`counterexample_coercive_without_injective`).
- **Algorithm output exponent (Section 4.3 and Appendix H, lines 579, 629, 1744, 1789 vs.
  Appendix F, Proposition F.1 and Lemma F.3, line 1405)**: $e^{Bu^*}$ is strictly suboptimal
  whereas $e^{-\frac{1}{2}Bu^*}$ attains the global minimum
  (`counterexample_alg_literal_rescale_suboptimal`).
- **Appendix J, Proposition J.1 (`prop:constant-diagonal` proof, lines 1865–1872)**: at
  $g = \alpha \mathbf{1}$, the minimum is $p \log(p \alpha)$ rather than $p \log \alpha$
  (`counterexample_constant_diagonal_min_val`).
- **Section 5.3 and Appendix J.4–J.5 asymptotic boundary cases (lines 853, 2021, 2027)**: $k \ge 1$
  retains $(1 + 1 / n_0)$ as $a \to +\infty$; as $a \to 0^+$, $k = 1$ retains
  $(1 + 1 / n_0) a^{L-1}$ and $k = 0$ has order $a^{L-1}$ rather than $\frac{1}{n} a^L$
  (`counterexample_regime_boundary_cases`).
- **(Boundary/applicability witnesses)**: `counterexample_chain3_pathLiftJacobian_not_fullRank`
  illustrates why the $r = p$ hypothesis of Section 4.3 and Proposition F.1 is not attained on
  `chain3Digraph` (so Remark F.2 applies), and
  `counterexample_sum_abs_pathLift_not_differentiable_at_zero` shows the necessity of
  $\forall i, \theta_i \neq 0$ for the $\|\Phi(\omega)\|_1$ step of Appendix G (`eq:diag_g`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_19799

open Filter Finset Function Matrix
open scoped BigOperators Topology

/-! ### 1. Non-Constant-Width Initialization Regimes (Appendix J.4) -/

private theorem tendsto_sum_zero {α ι : Type*} (s : Finset ι) {l : Filter α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]; simpa using (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Expected path magnitude for an edge parameter in layer `k` of a depth-`L` layered ReLU network
with widths `n : Fin (L + 1) → ℕ` under standard initialization `n_j * σ_j^2 = a` (Appendix J.3–J.4,
`eq:expected-kaiming`). -/
def stdInitEdgeExpected (L : ℕ) (n : Fin (L + 1) → ℕ) (a : ℝ) (k : Fin L) : ℝ :=
  (n (Fin.last L) : ℝ) / (n k.succ : ℝ) * a ^ (L - 1) +
    (n (Fin.last L) : ℝ) / (n k.succ : ℝ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1), a ^ (L - 1 - j.1) / (n j : ℝ)

/-- Definitional unfolding of `stdInitEdgeExpected`. -/
theorem stdInitEdgeExpected_def (L : ℕ) (n : Fin (L + 1) → ℕ) (a : ℝ) (k : Fin L) :
    stdInitEdgeExpected L n a k = (n (Fin.last L) : ℝ) / (n k.succ : ℝ) * a ^ (L - 1) +
      (n (Fin.last L) : ℝ) / (n k.succ : ℝ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1),
          a ^ (L - 1 - j.1) / (n j : ℝ) := by rfl

/-- Strict positivity of `stdInitEdgeExpected` when all layer widths and `a` are positive. -/
theorem stdInitEdgeExpected_pos {L : ℕ} {n : Fin (L + 1) → ℕ} (hn : ∀ l, 0 < n l)
    {a : ℝ} (ha : 0 < a) (k : Fin L) : 0 < stdInitEdgeExpected L n a k := by
  rw [stdInitEdgeExpected_def]
  have hr : 0 < (n (Fin.last L) : ℝ) / (n k.succ : ℝ) :=
    div_pos (Nat.cast_pos.mpr (hn _)) (Nat.cast_pos.mpr (hn _))
  exact add_pos_of_pos_of_nonneg (mul_pos hr (pow_pos ha _)) (mul_nonneg hr.le
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (pow_nonneg ha.le _) (Nat.cast_nonneg _)))

private theorem stdInitEdgeExpected_of_val_eq_zero {L : ℕ} (n : Fin (L + 1) → ℕ) (a : ℝ)
    {k : Fin L} (hk : k.1 = 0) :
    stdInitEdgeExpected L n a k = (n (Fin.last L) : ℝ) / (n k.succ : ℝ) * a ^ (L - 1) := by
  rw [stdInitEdgeExpected_def, Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega,
    Finset.sum_empty, mul_zero, add_zero]

private theorem stdInitEdgeExpected_of_val_eq_one {L : ℕ} (n : Fin (L + 1) → ℕ) (a : ℝ)
    {k : Fin L} (hk : k.1 = 1) : stdInitEdgeExpected L n a k =
      (n (Fin.last L) : ℝ) / (n k.succ : ℝ) * (1 + 1 / (n 0 : ℝ)) * a ^ (L - 1) := by
  rw [stdInitEdgeExpected_def]
  have hsing : Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_zero]; omega
  rw [hsing, Finset.sum_singleton, Fin.val_zero, Nat.sub_zero]; ring

/-- Critical initialization (`a = 1`) closed form for non-constant-width layered networks with
positive layer widths (Appendix J.4, `sec:nonconstantwidth`). -/
theorem stdInitEdgeExpected_critical {L : ℕ} {n : Fin (L + 1) → ℕ} (hn : ∀ l, 0 < n l)
    (k : Fin L) :
    stdInitEdgeExpected L n 1 k = (n (Fin.last L) : ℝ) / (n k.succ : ℝ) *
      (1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1), 1 / (n j : ℝ)) := by
  have hks : (n k.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k.succ).ne'
  rw [stdInitEdgeExpected_def, one_pow, mul_one]; simp_rw [one_pow]; field_simp [hks]

/-- Large-variance regime (`a → +∞`) for first-layer edges (`k.1 = 0`) with positive layer widths
(Appendix J.4, `sec:nonconstantwidth`). -/
theorem tendsto_stdInitEdgeExpected_large_a_zero {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {k : Fin L} (hk : k.1 = 0) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1))
      atTop (𝓝 ((n (Fin.last L) : ℝ) / (n k.succ : ℝ))) := by
  have hks : (n k.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k.succ).ne'
  refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [stdInitEdgeExpected_of_val_eq_zero n a hk]
  field_simp [hks, pow_ne_zero (L - 1) ha.ne']

/-- Large-variance regime (`a → +∞`) for deeper-layer edges (`1 ≤ k.1`) with positive layer widths
(Appendix J.4, `sec:nonconstantwidth`). -/
theorem tendsto_stdInitEdgeExpected_large_a_pos {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {k : Fin L} (hk : 1 ≤ k.1) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1))
      atTop (𝓝 ((n (Fin.last L) : ℝ) / (n k.succ : ℝ) * (1 + 1 / (n 0 : ℝ)))) := by
  have h0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  let S : Finset (Fin (L + 1)) := Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1)
  have h0_mem : (0 : Fin (L + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]; omega
  have hrest : Tendsto (fun a : ℝ ↦ ∑ j ∈ S.erase 0, (a⁻¹) ^ j.1 / (n j : ℝ)) atTop (𝓝 0) :=
    tendsto_sum_zero (S.erase 0) fun j hj ↦ by
      have hj_ne : j.1 ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      have hpow : Tendsto (fun a : ℝ ↦ (a⁻¹) ^ j.1) atTop (𝓝 0) := by
        simpa [zero_pow hj_ne] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow j.1
      simpa using hpow.div_const (n j : ℝ)
  set c : ℝ := (n (Fin.last L) : ℝ) / (n k.succ : ℝ)
  have hlim := (tendsto_const_nhds (x := c)).add
    ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := 1 / (n 0 : ℝ))).add hrest))
  rw [show c + c * (1 / (n 0 : ℝ) + 0) = c * (1 + 1 / (n 0 : ℝ)) by field_simp [h0]; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [stdInitEdgeExpected_def]
  change (c + c * (1 / (n 0 : ℝ) + ∑ j ∈ S.erase 0, (a⁻¹) ^ j.1 / (n j : ℝ))) =
    (c * a ^ (L - 1) + c * ∑ j ∈ S, a ^ (L - 1 - j.1) / (n j : ℝ)) / a ^ (L - 1)
  rw [add_div, mul_div_assoc, div_self (pow_ne_zero _ ha.ne'), mul_one, mul_div_assoc,
    Finset.sum_div]; congr 2; rw [← Finset.add_sum_erase S _ h0_mem]; congr 1
  · rw [Fin.val_zero, Nat.sub_zero, div_right_comm, div_self (pow_ne_zero _ ha.ne')]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hpow_split : a ^ (L - 1) = a ^ (L - 1 - j.1) * a ^ j.1 := by
      rw [← pow_add, Nat.sub_add_cancel (by have := k.2; omega)]
    have hdiv : a ^ (L - 1 - j.1) / a ^ (L - 1) = (a⁻¹) ^ j.1 := by
      rw [hpow_split, inv_pow,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ ha.ne')),
        mul_comm (a ^ (L - 1 - j.1)), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    rw [div_right_comm, hdiv]

/-- Small-variance regime (`a → 0⁺`) for first-layer edges (`k.1 = 0`) with positive layer widths
(Appendix J.4, `sec:nonconstantwidth`). -/
theorem tendsto_stdInitEdgeExpected_small_a_zero {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {k : Fin L} (hk : k.1 = 0) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1))
      (𝓝[>] 0) (𝓝 ((n (Fin.last L) : ℝ) / (n k.succ : ℝ))) := by
  have hks : (n k.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k.succ).ne'
  refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [stdInitEdgeExpected_of_val_eq_zero n a hk]
  field_simp [hks, pow_ne_zero (L - 1) ha.ne']

/-- Small-variance regime (`a → 0⁺`) for second-layer edges (`k.1 = 1`) with positive layer widths
(Appendix J.4, `sec:nonconstantwidth`). -/
theorem tendsto_stdInitEdgeExpected_small_a_one {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {k : Fin L} (hk : k.1 = 1) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1))
      (𝓝[>] 0) (𝓝 ((n (Fin.last L) : ℝ) / (n k.succ : ℝ) * (1 + 1 / (n 0 : ℝ)))) := by
  have hks : (n k.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k.succ).ne'
  have h0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [stdInitEdgeExpected_of_val_eq_one n a hk]
  field_simp [hks, h0, pow_ne_zero (L - 1) ha.ne']

/-- Small-variance regime (`a → 0⁺`) for deeper layers (`2 ≤ k.1`) with positive layer widths
(Appendix J.4, `sec:nonconstantwidth`). -/
theorem tendsto_stdInitEdgeExpected_small_a_ge_two {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {k : Fin L} (hk : 2 ≤ k.1) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - k.1))
      (𝓝[>] 0) (𝓝 ((n (Fin.last L) : ℝ) / ((n k.succ : ℝ) * (n ⟨k.1 - 1, by omega⟩ : ℝ)))) := by
  have hk_lt : k.1 < L := k.2
  let jMax : Fin (L + 1) := ⟨k.1 - 1, by omega⟩
  have hks : (n k.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k.succ).ne'
  have hjMax : (n jMax : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn jMax).ne'
  let S : Finset (Fin (L + 1)) := Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1)
  have hjMax_mem : jMax ∈ S := by
    simp only [S, jMax, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  set c : ℝ := (n (Fin.last L) : ℝ) / (n k.succ : ℝ)
  have hfirst : Tendsto (fun a : ℝ ↦ c * a ^ (k.1 - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun a : ℝ ↦ a ^ (k.1 - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (by omega : k.1 - 1 ≠ 0)] using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).pow (k.1 - 1)).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := c)).mul hp
  have hrest : Tendsto (fun a : ℝ ↦ ∑ j ∈ S.erase jMax, a ^ (k.1 - 1 - j.1) / (n j : ℝ))
      (𝓝[>] 0) (𝓝 0) := tendsto_sum_zero (S.erase jMax) fun j hj ↦ by
    have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hj_ne : j.1 ≠ k.1 - 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
    have hp : Tendsto (fun a : ℝ ↦ a ^ (k.1 - 1 - j.1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (by omega : k.1 - 1 - j.1 ≠ 0)] using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).pow (k.1 - 1 - j.1)).mono_left nhdsWithin_le_nhds
    simpa using hp.div_const (n j : ℝ)
  have hlim := hfirst.add
    ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := 1 / (n jMax : ℝ))).add hrest))
  rw [show 0 + c * (1 / (n jMax : ℝ) + 0) =
      (n (Fin.last L) : ℝ) / ((n k.succ : ℝ) * (n jMax : ℝ)) by
    dsimp only [c]; field_simp [hks, hjMax]; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [stdInitEdgeExpected_def]
  change (c * a ^ (k.1 - 1) +
      c * (1 / (n jMax : ℝ) + ∑ j ∈ S.erase jMax, a ^ (k.1 - 1 - j.1) / (n j : ℝ))) =
    (c * a ^ (L - 1) + c * ∑ j ∈ S, a ^ (L - 1 - j.1) / (n j : ℝ)) / a ^ (L - k.1)
  rw [add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]; congr 1
  · congr 1; rw [show L - 1 = (L - k.1) + (k.1 - 1) by omega, pow_add,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]
  · congr 1; rw [← Finset.add_sum_erase S _ hjMax_mem]; congr 1
    · rw [show L - 1 - jMax.1 = L - k.1 by dsimp only [jMax]; omega, div_right_comm,
        div_self (pow_ne_zero _ ha.ne')]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      rw [div_right_comm, show L - 1 - j.1 = (L - k.1) + (k.1 - 1 - j.1) by omega, pow_add,
        mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]

/-! ### 2. Constant-Width Initialization Regimes (Appendix J.5) -/

/-- Uniform sum representation of `stdInitEdgeExpected` when all layer widths equal `w > 0`. -/
theorem stdInitEdgeExpected_constWidth_eq_sum {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) (a : ℝ) (k : Fin L) : stdInitEdgeExpected L n a k =
      a ^ (L - 1) + (1 / (w : ℝ)) * ∑ i ∈ Finset.Icc 1 k.1, a ^ (L - i) := by
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  rw [stdInitEdgeExpected_def]; simp_rw [hn]
  rw [div_self hw_ne, one_mul, one_mul, ← Finset.sum_div, div_eq_mul_one_div, mul_comm]; congr 2
  refine Finset.sum_bij (fun (j : Fin (L + 1)) _ ↦ j.1 + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun _ _ _ _ heq ↦ Fin.ext (by omega)) (fun i hi ↦ ?_)
    (fun _ _ ↦ by rw [Nat.sub_sub, Nat.add_comm])
  rw [Finset.mem_Icc] at hi; refine ⟨⟨i - 1, by have := k.2; omega⟩, ?_, by dsimp only; omega⟩
  rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩

/-- Piecewise constant-width formula for `stdInitEdgeExpected`. -/
theorem stdInitEdgeExpected_constWidth {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) (a : ℝ) (k : Fin L) :
    stdInitEdgeExpected L n a k = if k.1 = 0 then a ^ (L - 1)
      else a ^ (L - 1) + (1 / (w : ℝ)) * ∑ i ∈ Finset.Icc 1 k.1, a ^ (L - i) := by
  rw [stdInitEdgeExpected_constWidth_eq_sum hn hw a k]; split_ifs with hk
  · rw [hk, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, mul_zero, add_zero]
  · rfl
/-- Constant-width critical initialization (`a = 1`): `stdInitEdgeExpected L n 1 k = 1 + k / w`. -/
theorem stdInitEdgeExpected_constWidth_one {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) (k : Fin L) :
    stdInitEdgeExpected L n 1 k = 1 + (k.1 : ℝ) / (w : ℝ) := by
  rw [stdInitEdgeExpected_constWidth_eq_sum hn hw 1 k, one_pow]; simp_rw [one_pow]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
/-- Infinite-width limit at critical initialization (`a = 1`, `w → +∞`). -/
theorem tendsto_constWidth_one_width_atTop (L : ℕ) (k : Fin L) :
    Tendsto (fun w : ℕ ↦ stdInitEdgeExpected L (fun _ ↦ w) 1 k) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun w : ℕ ↦ (k.1 : ℝ) / (w : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (k.1 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv :
    Tendsto (fun w : ℕ ↦ 1 + (k.1 : ℝ) / (w : ℝ)) atTop (𝓝 1))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  exact (stdInitEdgeExpected_constWidth_one (fun _ ↦ rfl) hw k).symm
/-- Geometric-series closed form for constant-width networks when `a ≠ 0` and `a ≠ 1`. -/
theorem stdInitEdgeExpected_constWidth_geom {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (k : Fin L) :
    stdInitEdgeExpected L n a k =
      a ^ (L - 1) + (a ^ (L - 1) / (w : ℝ)) * ((1 - (1 / a) ^ k.1) / (1 - 1 / a)) := by
  rw [stdInitEdgeExpected_constWidth_eq_sum hn hw a k]
  have hinv_ne_one : (1 / a) ≠ 1 := by rw [one_div, ne_eq, inv_eq_one]; exact ha1
  have hsum_reindex : (∑ i ∈ Finset.Icc 1 k.1, a ^ (L - i)) =
      a ^ (L - 1) * ∑ r ∈ Finset.range k.1, (1 / a) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega), by omega⟩)
      fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; rw [show L - 1 = (L - i) + (i - 1) by have := k.2; omega,
      pow_add, mul_assoc, ← mul_pow, mul_one_div_cancel ha0, one_pow, mul_one]
  rw [hsum_reindex, geom_sum_eq hinv_ne_one k.1,
    ← neg_sub (1 : ℝ) ((1 / a) ^ k.1), ← neg_sub (1 : ℝ) (1 / a), neg_div_neg_eq]; ring
/-- Constant-width large-variance limit (`a → +∞`) for first-layer edges (`k.1 = 0`)
(Appendix J.5). -/
theorem tendsto_constWidth_large_a_zero {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) {k : Fin L} (hk : k.1 = 0) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1)) atTop (𝓝 1) := by
  have hnpos : ∀ l, 0 < n l := fun l ↦ hn l ▸ hw
  simpa [hn, div_self (Nat.cast_ne_zero.mpr hw.ne' : (w : ℝ) ≠ 0)] using
    tendsto_stdInitEdgeExpected_large_a_zero hnpos hk

/-- Constant-width large-variance limit (`a → +∞`) for deeper-layer edges (`1 ≤ k.1`)
(Appendix J.5). -/
theorem tendsto_constWidth_large_a_pos {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) {k : Fin L} (hk : 1 ≤ k.1) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1)) atTop
      (𝓝 (1 + 1 / (w : ℝ))) := by
  have hnpos : ∀ l, 0 < n l := fun l ↦ hn l ▸ hw
  simpa [hn, div_self (Nat.cast_ne_zero.mpr hw.ne' : (w : ℝ) ≠ 0)] using
    tendsto_stdInitEdgeExpected_large_a_pos hnpos hk

/-- Constant-width small-variance limit (`a → 0⁺`) for first-layer edges (`k.1 = 0`)
(Appendix J.5). -/
theorem tendsto_constWidth_small_a_zero {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) {k : Fin L} (hk : k.1 = 0) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1)) (𝓝[>] 0) (𝓝 1) := by
  have hnpos : ∀ l, 0 < n l := fun l ↦ hn l ▸ hw
  simpa [hn, div_self (Nat.cast_ne_zero.mpr hw.ne' : (w : ℝ) ≠ 0)] using
    tendsto_stdInitEdgeExpected_small_a_zero hnpos hk

/-- Constant-width small-variance limit (`a → 0⁺`) for second-layer edges (`k.1 = 1`)
(Appendix J.5). -/
theorem tendsto_constWidth_small_a_one {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) {k : Fin L} (hk : k.1 = 1) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - 1)) (𝓝[>] 0)
      (𝓝 (1 + 1 / (w : ℝ))) := by
  have hnpos : ∀ l, 0 < n l := fun l ↦ hn l ▸ hw
  simpa [hn, div_self (Nat.cast_ne_zero.mpr hw.ne' : (w : ℝ) ≠ 0)] using
    tendsto_stdInitEdgeExpected_small_a_one hnpos hk

/-- Constant-width small-variance limit (`a → 0⁺`) for deeper layers (`2 ≤ k.1`)
(Appendix J.5). -/
theorem tendsto_constWidth_small_a_ge_two {L : ℕ} {n : Fin (L + 1) → ℕ} {w : ℕ}
    (hn : ∀ l, n l = w) (hw : 0 < w) {k : Fin L} (hk : 2 ≤ k.1) :
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected L n a k / a ^ (L - k.1)) (𝓝[>] 0)
      (𝓝 (1 / (w : ℝ))) := by
  have hlim := tendsto_stdInitEdgeExpected_small_a_ge_two (fun l ↦ hn l ▸ hw) hk
  have hrhs : (n (Fin.last L) : ℝ) / ((n k.succ : ℝ) * (n ⟨k.1 - 1, by omega⟩ : ℝ)) =
      1 / (w : ℝ) := by simp only [hn]; rw [← div_div, div_self (Nat.cast_ne_zero.mpr hw.ne')]
  rwa [hrhs] at hlim

/-! ### 3. Genuine-Carrier Source-Errata Counterexamples and Intended-Domain Witnesses -/

/-- Counterexample to Appendix F, Lemma F.4 (`lemma:coercive_property`): for an abstract nonzero
matrix `B` with `1 ∉ range(B)` and strictly positive `g`, `pathCondObj B g` fails to be coercive
when `B.mulVec` has a nontrivial kernel; along `t ↦ (t, -t)`, `pathCondObj B g` remains constant
at `2 * log 2`. -/
theorem counterexample_coercive_without_injective :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let g : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i : Fin 2, 0 < g i) ∧ B ≠ 0 ∧ (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ LinearMap.range B.mulVecLin ∧
    ¬ Tendsto (pathCondObj B g) (cocompact (Fin 2 → ℝ)) atTop := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let g : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨fun _ ↦ zero_lt_one, fun hB0 ↦ ?_, ?_, fun hcoerc ↦ ?_⟩
  · have h00 : B 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun hB0 0) 0
    simp [B] at h00
  · rintro ⟨u, hu⟩; have h0 := congrFun hu 0; have h1 := congrFun hu 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1; linarith
  · let ray : ℝ → (Fin 2 → ℝ) := fun t j ↦ if j = 0 then t else -t
    have hmul : ∀ t : ℝ, B *ᵥ ray t = 0 := fun t ↦ funext (Fin.forall_fin_two.mpr
      ⟨by simp [B, ray, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
       by simp [B, ray, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)
    have hval : ∀ t : ℝ, pathCondObj B g (ray t) = 2 * Real.log 2 := fun t ↦ by
      rw [pathCondObj_def, hmul t]; simp [g]
    obtain ⟨K, hK_compact, hK_sub⟩ :=
      mem_cocompact.mp ((tendsto_atTop.mp hcoerc) (2 * Real.log 2 + 1))
    obtain ⟨R, hR⟩ := hK_compact.isBounded.exists_norm_le
    let t : ℝ := max R 0 + 1; have ht_pos : 0 < t := by positivity
    have ht_gt : R < ‖ray t‖ := by
      have h0_eq : ‖ray t 0‖ = t := by simp [ray, Real.norm_eq_abs, abs_of_pos ht_pos]
      linarith [norm_le_pi_norm (ray t) 0, le_max_left R 0]
    have hineq : 2 * Real.log 2 + 1 ≤ pathCondObj B g (ray t) :=
      hK_sub fun hmem ↦ (not_le_of_gt ht_gt) (hR (ray t) hmem)
    linarith [hval t]

private theorem hiddenNeurons_chain3_eq : hiddenNeurons chain3Digraph = {1} := by decide
private def chain3HiddenNeuron : HiddenNeuron chain3Digraph :=
  ⟨1, by rw [hiddenNeurons_chain3_eq]; exact Finset.mem_singleton_self 1⟩
private theorem chain3HiddenNeuron_unique (h : HiddenNeuron chain3Digraph) :
    h = chain3HiddenNeuron := Subtype.ext (Finset.mem_singleton.mp (hiddenNeurons_chain3_eq ▸ h.2))
private def chain3ParamIn : DagParam chain3Digraph := Sum.inl ⟨(0, 1), rfl⟩
private def chain3ParamOut : DagParam chain3Digraph := Sum.inl ⟨(1, 2), rfl⟩
private def chain3ParamBias : DagParam chain3Digraph := Sum.inr chain3HiddenNeuron
private theorem chain3ParamIn_ne_out : chain3ParamIn ≠ chain3ParamOut := fun h ↦ by
  have hv := congrArg (fun x ↦ match x with | Sum.inl e => e.1.1.1 | Sum.inr _ => 99) h
  norm_num [chain3ParamIn, chain3ParamOut] at hv
private theorem chain3ParamIn_ne_bias : chain3ParamIn ≠ chain3ParamBias := Sum.inl_ne_inr
private theorem chain3ParamOut_ne_bias : chain3ParamOut ≠ chain3ParamBias := Sum.inl_ne_inr
private theorem univ_dagParam_chain3 : (Finset.univ : Finset (DagParam chain3Digraph)) =
    {chain3ParamIn, chain3ParamOut, chain3ParamBias} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases p with ⟨⟨u, v⟩, hadj⟩ | h
  · change u.1 + 1 = v.1 at hadj
    rcases (by have := u.2; have := v.2; omega :
        (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2)) with ⟨hu0, hv1⟩ | ⟨hu1, hv2⟩
    · exact Or.inl (congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext hu0) (Fin.ext hv1))))
    · exact Or.inr (Or.inl (congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext hu1) (Fin.ext hv2)))))
  · exact Or.inr (Or.inr (congrArg Sum.inr (chain3HiddenNeuron_unique h)))
private theorem card_dagParam_chain3 : Fintype.card (DagParam chain3Digraph) = 3 := by
  change (Finset.univ : Finset (DagParam chain3Digraph)).card = 3
  rw [univ_dagParam_chain3,
    Finset.card_insert_of_notMem (by simp [chain3ParamIn_ne_out, chain3ParamIn_ne_bias]),
    Finset.card_insert_of_notMem (by simp [chain3ParamOut_ne_bias]), Finset.card_singleton]
private def chain3Edge01 : chain3Digraph.AdjHom 0 1 := ⟨rfl⟩
private def chain3Edge12 : chain3Digraph.AdjHom 1 2 := ⟨rfl⟩
private def chain3Path012 : OutputPath chain3Digraph := ⟨⟨0, Or.inl (by decide)⟩, ⟨2, by decide⟩,
  ((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons chain3Edge01).cons chain3Edge12⟩
private def chain3Path12 : OutputPath chain3Digraph := ⟨⟨1, Or.inr (by decide)⟩, ⟨2, by decide⟩,
  (TauCeti.ArrowWalk.nil (1 : Fin 3)).cons chain3Edge12⟩
private theorem chain3Path012_ne_chain3Path12 : chain3Path012 ≠ chain3Path12 := fun h ↦ by
  have hv := congrArg (fun p ↦ p.1.1.1) h; norm_num [chain3Path012, chain3Path12] at hv
private theorem univ_outputPath_chain3 :
    let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
    (Finset.univ : Finset (OutputPath chain3Digraph)) = {chain3Path012, chain3Path12} := by
  intro _; ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases p with ⟨⟨s, hs⟩, ⟨t, ht⟩, w⟩
  have ht2 : t = 2 :=
    Finset.mem_singleton.mp (by rwa [show outNeurons chain3Digraph = {2} by decide] at ht)
  subst ht2; cases w with
  | nil => exact absurd hs (by decide :
      ¬ ((2 : Fin 3) ∈ inNeurons chain3Digraph ∨ (2 : Fin 3) ∈ hiddenNeurons chain3Digraph))
  | @cons u _ w' e =>
    have hu1 : u = 1 := Fin.ext (by have : u.1 + 1 = 2 := e.down; omega)
    subst hu1; cases w' with
    | nil => right; dsimp only [chain3Path12]; congr 2
    | @cons v _ w'' e' =>
      have hv0 : v = 0 := Fin.ext (by have : v.1 + 1 = 1 := e'.down; omega)
      subst hv0; cases w'' with
      | nil => left; dsimp only [chain3Path012]; congr 2
      | @cons z _ _ e'' => exfalso; have : z.1 + 1 = 0 := e''.down; omega
private theorem paramFinset_chain3Path012 :
    chain3Path012.paramFinset chain3Digraph = {chain3ParamIn, chain3ParamOut} := by
  ext x; rw [OutputPath.paramFinset_def]
  simp [(by decide : (0 : Fin 3) ∈ inNeurons chain3Digraph), chain3Path012, chain3Edge01,
    chain3Edge12, chain3ParamIn, chain3ParamOut]
private theorem paramFinset_chain3Path12 :
    chain3Path12.paramFinset chain3Digraph = {chain3ParamOut, chain3ParamBias} := by
  ext x; rw [OutputPath.paramFinset_def]
  simp [(by decide : (1 : Fin 3) ∉ inNeurons chain3Digraph), chain3Path12, chain3Edge12,
    chain3ParamOut, chain3ParamBias, chain3HiddenNeuron]

/-- Counterexample on `chain3Digraph` (3 parameters, 2 output paths, 1 hidden neuron) showing that
the full-column-rank condition on `∂Φ(θ)` in Section 4.3 and Appendix F, Proposition F.1
(`prop:equiv_convex_problem`) is never satisfied at any parameter vector `θ`. -/
theorem counterexample_chain3_pathLiftJacobian_not_fullRank :
    Fintype.card (DagParam chain3Digraph) = 3 ∧
    (let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
     Fintype.card (OutputPath chain3Digraph) = 2) ∧
    ∀ θ : DagParam chain3Digraph → ℝ,
      let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
      (pathLiftJacobian chain3Digraph θ).rank < Fintype.card (DagParam chain3Digraph) := by
  have : Nonempty (HiddenNeuron chain3Digraph) := ⟨chain3HiddenNeuron⟩
  refine ⟨card_dagParam_chain3, ?_, fun θ ↦ ?_⟩
  · let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
    change (Finset.univ : Finset (OutputPath chain3Digraph)).card = 2
    rw [univ_outputPath_chain3, Finset.card_pair chain3Path012_ne_chain3Path12]
  · let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
    exact rank_pathLiftJacobian_lt_card chain3Digraph isAcyclic_chain3Digraph θ

/-- Counterexample to the intermediate step `∇_ω ‖Φ(ω)‖₁` in Appendix G (`eq:diag_g`): on
`chain3Digraph`, at `θ₀` setting the input edge `0 → 1` to `0` and the remaining parameters to `1`,
the map `ω ↦ ∑ p, |pathLift chain3Digraph ω p|` is not differentiable at `ω₀ = θ₀ ^ 2`. -/
theorem counterexample_sum_abs_pathLift_not_differentiable_at_zero :
    ∃ θ₀ : DagParam chain3Digraph → ℝ,
      let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
      ¬ DifferentiableAt ℝ
        (fun ω : DagParam chain3Digraph → ℝ ↦
          ∑ p : OutputPath chain3Digraph, |pathLift chain3Digraph ω p|)
        (fun i ↦ (θ₀ i) ^ 2) := by
  classical
  let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
  let θ₀ : DagParam chain3Digraph → ℝ := fun i ↦ if i = chain3ParamIn then 0 else 1
  refine ⟨θ₀, fun hF ↦ ?_⟩
  let ω₀ : DagParam chain3Digraph → ℝ := fun i ↦ (θ₀ i) ^ 2
  let γ : ℝ → DagParam chain3Digraph → ℝ := Function.update ω₀ chain3ParamIn
  have hγ0 : γ 0 = ω₀ := by
    ext i
    by_cases hi : i = chain3ParamIn
    · subst hi; simp [γ, ω₀, θ₀]
    · simp [γ, hi]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (hasDerivAt_update ω₀ chain3ParamIn (0 : ℝ)).differentiableAt
  have hF' : DifferentiableAt ℝ
      (fun ω : DagParam chain3Digraph → ℝ ↦
        ∑ p : OutputPath chain3Digraph, |pathLift chain3Digraph ω p|) (γ 0) := by
    rwa [hγ0]
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ ↦ ∑ p : OutputPath chain3Digraph, |pathLift chain3Digraph (γ t) p|) 0 :=
    hF'.comp 0 hγ_diff
  have heval : ∀ t : ℝ,
      (∑ p : OutputPath chain3Digraph, |pathLift chain3Digraph (γ t) p|) = |t| + 1 := fun t ↦ by
    rw [univ_outputPath_chain3, Finset.sum_pair chain3Path012_ne_chain3Path12,
      pathLift_apply, pathLiftEntry_eq_prod chain3Digraph isAcyclic_chain3Digraph,
      paramFinset_chain3Path012, Finset.prod_pair chain3ParamIn_ne_out,
      pathLift_apply, pathLiftEntry_eq_prod chain3Digraph isAcyclic_chain3Digraph,
      paramFinset_chain3Path12, Finset.prod_pair chain3ParamOut_ne_bias]
    have hIn : γ t chain3ParamIn = t := Function.update_self chain3ParamIn t ω₀
    have hOut : γ t chain3ParamOut = 1 := by
      simp [γ, ω₀, θ₀, chain3ParamIn_ne_out.symm]
    have hBias : γ t chain3ParamBias = 1 := by
      simp [γ, ω₀, θ₀, chain3ParamIn_ne_bias.symm]
    rw [hIn, hOut, hBias, mul_one, mul_one, abs_one]
  have habs_add : DifferentiableAt ℝ (fun t : ℝ ↦ |t| + 1) 0 := by
    have hfun : (fun t : ℝ ↦ ∑ p : OutputPath chain3Digraph, |pathLift chain3Digraph (γ t) p|) =
        fun t : ℝ ↦ |t| + 1 := funext heval
    rwa [hfun] at hcomp
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hsub := habs_add.sub (differentiableAt_const (1 : ℝ))
    have hfun : ((fun t : ℝ ↦ |t| + 1) - fun _ : ℝ ↦ (1 : ℝ)) = (abs : ℝ → ℝ) :=
      funext fun t ↦ by simp [Pi.sub_apply]
    rwa [hfun] at hsub
  exact not_differentiableAt_abs_zero habs

private theorem chain3_gram_diag_ones :
    let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
    let J := pathLiftJacobian chain3Digraph (fun _ ↦ (1 : ℝ))
    (Jᵀ * J) chain3ParamIn chain3ParamIn = 1 ∧ (Jᵀ * J) chain3ParamOut chain3ParamOut = 2 ∧
    (Jᵀ * J) chain3ParamBias chain3ParamBias = 1 := by
  intro _ J
  have hg_eval : ∀ i : DagParam chain3Digraph,
      (Jᵀ * J) i i = J chain3Path012 i ^ 2 + J chain3Path12 i ^ 2 := fun i ↦ by
    rw [Matrix.mul_apply, univ_outputPath_chain3, Finset.sum_pair chain3Path012_ne_chain3Path12]
    simp [Matrix.transpose_apply, sq]
  have hJ0 : ∀ i : DagParam chain3Digraph,
      J chain3Path012 i = if i = chain3ParamIn ∨ i = chain3ParamOut then 1 else 0 := fun i ↦ by
    dsimp only [J]; rw [pathLiftJacobian_def]; dsimp only; rw [paramFinset_chain3Path012]; simp
  have hJ1 : ∀ i : DagParam chain3Digraph,
      J chain3Path12 i = if i = chain3ParamOut ∨ i = chain3ParamBias then 1 else 0 := fun i ↦ by
    dsimp only [J]; rw [pathLiftJacobian_def]; dsimp only; rw [paramFinset_chain3Path12]; simp
  refine ⟨by rw [hg_eval, hJ0, hJ1]; simp [chain3ParamIn_ne_out, chain3ParamIn_ne_bias],
    by rw [hg_eval, hJ0, hJ1]; norm_num,
    by rw [hg_eval, hJ0, hJ1]; simp [chain3ParamIn_ne_bias.symm, chain3ParamOut_ne_bias.symm]⟩

private theorem chain3_mulVec_apply (u : HiddenNeuron chain3Digraph → ℝ) :
    (dagIncidenceMatrix chain3Digraph *ᵥ u) chain3ParamIn = -u chain3HiddenNeuron ∧
    (dagIncidenceMatrix chain3Digraph *ᵥ u) chain3ParamOut = u chain3HiddenNeuron ∧
    (dagIncidenceMatrix chain3Digraph *ᵥ u) chain3ParamBias = -u chain3HiddenNeuron := by
  have huniv : (Finset.univ : Finset (HiddenNeuron chain3Digraph)) = {chain3HiddenNeuron} := by
    ext h; simp [chain3HiddenNeuron_unique h]
  have hmul : ∀ i : DagParam chain3Digraph, (dagIncidenceMatrix chain3Digraph *ᵥ u) i =
      dagIncidenceMatrix chain3Digraph i chain3HiddenNeuron * u chain3HiddenNeuron := fun i ↦ by
    change ∑ h ∈ (Finset.univ : Finset (HiddenNeuron chain3Digraph)),
      dagIncidenceMatrix chain3Digraph i h * u h = _; rw [huniv, Finset.sum_singleton]
  have hin : chain3ParamIn ∈ inParamSet chain3Digraph chain3HiddenNeuron := by
    simp [chain3ParamIn, chain3HiddenNeuron]
  have hout : chain3ParamOut ∈ outParamSet chain3Digraph chain3HiddenNeuron := by
    simp [chain3ParamOut, chain3HiddenNeuron]
  exact ⟨by rw [hmul, dagIncidenceMatrix_of_mem_inParamSet chain3Digraph hin, neg_one_mul],
    by rw [hmul, dagIncidenceMatrix_of_mem_outParamSet chain3Digraph isAcyclic_chain3Digraph hout,
        one_mul],
    dagIncidenceMatrix_mulVec_apply_inr chain3Digraph u chain3HiddenNeuron⟩

/-- Counterexample on `chain3Digraph` comparing the literal algorithm output `dAlg = exp(B uStar)`
(Section 4.3 and Appendix H, `alg:detailed_rescaling`) against `dOpt = exp(-(1/2) B uStar)`
(Appendix F, Proposition F.1 and Lemma F.3): under `d' = d⁻¹ ^ 2`, `dOpt` achieves the strict
global minimum of the reduced objective over `admissibleRescalingSet chain3Digraph`, whereas `dAlg`
is strictly suboptimal. -/
theorem counterexample_alg_literal_rescale_suboptimal :
    let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
    let θ : DagParam chain3Digraph → ℝ := fun _ ↦ 1
    let g : DagParam chain3Digraph → ℝ :=
      fun i ↦ ((pathLiftJacobian chain3Digraph θ)ᵀ * pathLiftJacobian chain3Digraph θ) i i
    ∃ uStar : HiddenNeuron chain3Digraph → ℝ, (∀ i, 0 < g i) ∧ uStar ≠ 0 ∧
      (∀ u, pathCondObj (dagIncidenceMatrix chain3Digraph) g uStar ≤
        pathCondObj (dagIncidenceMatrix chain3Digraph) g u) ∧
      let dAlg : DagParam chain3Digraph → ℝ :=
        fun i ↦ Real.exp ((dagIncidenceMatrix chain3Digraph *ᵥ uStar) i)
      let dOpt : DagParam chain3Digraph → ℝ :=
        fun i ↦ Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix chain3Digraph *ᵥ uStar) i)
      dAlg ∈ admissibleRescalingSet chain3Digraph ∧ dOpt ∈ admissibleRescalingSet chain3Digraph ∧
      (fun i ↦ (dAlg i)⁻¹ ^ 2) =
        (fun i ↦ Real.exp ((dagIncidenceMatrix chain3Digraph *ᵥ ((-2 : ℝ) • uStar)) i)) ∧
      (fun i ↦ (dOpt i)⁻¹ ^ 2) =
        (fun i ↦ Real.exp ((dagIncidenceMatrix chain3Digraph *ᵥ uStar) i)) ∧
      pathCondObj (dagIncidenceMatrix chain3Digraph) g uStar <
        pathCondObj (dagIncidenceMatrix chain3Digraph) g ((-2 : ℝ) • uStar) ∧
      ((Fintype.card (DagParam chain3Digraph) : ℝ) *
          Real.log (∑ i, (dOpt i)⁻¹ ^ 2 * g i) - ∑ i, Real.log ((dOpt i)⁻¹ ^ 2)) <
        ((Fintype.card (DagParam chain3Digraph) : ℝ) *
          Real.log (∑ i, (dAlg i)⁻¹ ^ 2 * g i) - ∑ i, Real.log ((dAlg i)⁻¹ ^ 2)) := by
  intro _ θ g; obtain ⟨hgi, hgo, hgb⟩ := chain3_gram_diag_ones
  have hg_pos : ∀ i : DagParam chain3Digraph, 0 < g i := fun i ↦ by
    have hm := univ_dagParam_chain3 ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> [linarith [hgi]; linarith [hgo]; linarith [hgb]]
  obtain ⟨uStar, huStar_min, huStar_uniq⟩ :=
    existsUnique_minimizer_dag_pathCondObj chain3Digraph isAcyclic_chain3Digraph hg_pos
  have hsum3 : ∀ f : DagParam chain3Digraph → ℝ,
      ∑ i, f i = f chain3ParamIn + f chain3ParamOut + f chain3ParamBias := fun f ↦ by
    rw [univ_dagParam_chain3,
      Finset.sum_insert (by simp [chain3ParamIn_ne_out, chain3ParamIn_ne_bias]),
      Finset.sum_insert (by simp [chain3ParamOut_ne_bias]), Finset.sum_singleton, add_assoc]
  have hF_eval : ∀ u : HiddenNeuron chain3Digraph → ℝ,
      pathCondObj (dagIncidenceMatrix chain3Digraph) g u =
        3 * Real.log (2 * Real.exp (-u chain3HiddenNeuron) +
          2 * Real.exp (u chain3HiddenNeuron)) + u chain3HiddenNeuron := fun u ↦ by
    obtain ⟨hB1, hB2, hB3⟩ := chain3_mulVec_apply u
    rw [pathCondObj_def, card_dagParam_chain3, hsum3, hsum3, hB1, hB2, hB3]
    dsimp only [g, θ]; rw [hgi, hgo, hgb]; ring_nf
  let uTest : HiddenNeuron chain3Digraph → ℝ := fun _ ↦ Real.log (3 / 4 : ℝ)
  have hlt_zero : pathCondObj (dagIncidenceMatrix chain3Digraph) g uTest <
      pathCondObj (dagIncidenceMatrix chain3Digraph) g 0 := by
    rw [hF_eval uTest, hF_eval 0]; dsimp only [uTest]
    rw [Pi.zero_apply, neg_zero, Real.exp_zero, add_zero, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4),
      show 2 * (3 / 4 : ℝ)⁻¹ + 2 * (3 / 4 : ℝ) = 25 / 6 by norm_num,
      show (2 : ℝ) * 1 + 2 * 1 = 4 by norm_num,
      show 3 * Real.log (25 / 6 : ℝ) + Real.log (3 / 4 : ℝ) = Real.log ((25 / 6 : ℝ) ^ 3 * (3 / 4))
        by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring,
      show (3 : ℝ) * Real.log 4 = Real.log ((4 : ℝ) ^ 3) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have huStar_ne : uStar ≠ 0 := fun h0 ↦ by subst h0; linarith [huStar_min uTest]
  let dAlg (i : DagParam chain3Digraph) : ℝ :=
    Real.exp ((dagIncidenceMatrix chain3Digraph *ᵥ uStar) i)
  let dOpt (i : DagParam chain3Digraph) : ℝ :=
    Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix chain3Digraph *ᵥ uStar) i)
  have hdAlg_mem : dAlg ∈ admissibleRescalingSet chain3Digraph :=
    (mem_admissibleRescalingSet_iff_exists_exp_mulVec chain3Digraph
      isAcyclic_chain3Digraph dAlg).mpr ⟨uStar, rfl⟩
  have hdOpt_mem : dOpt ∈ admissibleRescalingSet chain3Digraph :=
    (mem_admissibleRescalingSet_iff_exists_exp_mulVec chain3Digraph
      isAcyclic_chain3Digraph dOpt).mpr ⟨(-(1 / 2 : ℝ)) • uStar, funext fun i ↦ by
        dsimp only [dOpt]; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]⟩
  have hdAlg_sq : (fun i ↦ (dAlg i)⁻¹ ^ 2) =
      fun i ↦ Real.exp ((dagIncidenceMatrix chain3Digraph *ᵥ ((-2 : ℝ) • uStar)) i) := by
    ext i; dsimp only [dAlg]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; ring
  have hdOpt_sq : (fun i ↦ (dOpt i)⁻¹ ^ 2) =
      fun i ↦ Real.exp ((dagIncidenceMatrix chain3Digraph *ᵥ uStar) i) := by
    ext i; dsimp only [dOpt]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  have hneg2_ne : ((-2 : ℝ) • uStar) ≠ uStar := fun heq ↦ huStar_ne <| funext fun h ↦ by
    have hv := congrFun heq h; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
    linarith
  have hstrict : pathCondObj (dagIncidenceMatrix chain3Digraph) g uStar <
      pathCondObj (dagIncidenceMatrix chain3Digraph) g ((-2 : ℝ) • uStar) :=
    lt_of_le_of_ne (huStar_min ((-2 : ℝ) • uStar)) fun heq ↦
      hneg2_ne (huStar_uniq _ fun u ↦ heq.symm ▸ huStar_min u)
  have hred_lt : ((Fintype.card (DagParam chain3Digraph) : ℝ) *
        Real.log (∑ i, (dOpt i)⁻¹ ^ 2 * g i) - ∑ i, Real.log ((dOpt i)⁻¹ ^ 2)) <
      ((Fintype.card (DagParam chain3Digraph) : ℝ) *
        Real.log (∑ i, (dAlg i)⁻¹ ^ 2 * g i) - ∑ i, Real.log ((dAlg i)⁻¹ ^ 2)) := by
    simp_rw [congrFun hdOpt_sq, congrFun hdAlg_sq, Real.log_exp]
    rw [← pathCondObj_def, ← pathCondObj_def]; exact hstrict
  exact ⟨uStar, hg_pos, huStar_ne, huStar_min, hdAlg_mem, hdOpt_mem,
    hdAlg_sq, hdOpt_sq, hstrict, hred_lt⟩

/-- Intended-domain non-vacuity witness on `chain3Digraph` with unit parameters `θ = 1`: all
diagonal entries `g_i` are positive and non-constant, and `dOpt` is non-identity. -/
theorem witness_chain3_nontrivial_rescaling :
    let _ := fintypeOutputPath chain3Digraph isAcyclic_chain3Digraph
    let θ : DagParam chain3Digraph → ℝ := fun _ ↦ 1
    let g : DagParam chain3Digraph → ℝ :=
      fun i ↦ ((pathLiftJacobian chain3Digraph θ)ᵀ * pathLiftJacobian chain3Digraph θ) i i
    (∀ i, 0 < g i) ∧ (∃ i j, g i ≠ g j) ∧
    ∃ dOpt ∈ admissibleRescalingSet chain3Digraph, dOpt ≠ fun _ ↦ 1 := by
  intro _ θ g; obtain ⟨hgi, hgo, -⟩ := chain3_gram_diag_ones
  obtain ⟨uStar, hg_pos, huStar_ne, -, -, hdOpt_mem, -⟩ :=
    counterexample_alg_literal_rescale_suboptimal
  refine ⟨hg_pos, ⟨chain3ParamIn, chain3ParamOut, by dsimp only [g, θ]; rw [hgi, hgo]; norm_num⟩,
    _, hdOpt_mem, fun h1 ↦ huStar_ne <| dagIncidenceMatrix_mulVec_injective chain3Digraph <|
      funext fun i ↦ ?_⟩
  have hi := congrFun h1 i; simp only [Real.exp_eq_one_iff, mul_eq_zero] at hi
  rcases hi with hnum | hbi; · norm_num at hnum
  · simpa using hbi

/-- Counterexample to the proof line of Appendix J, Proposition J.1 (`prop:constant-diagonal`): on
`chain3Digraph` (`|DagParam chain3Digraph| = 3`) at constant diagonal `α = 1 > 0`, the minimum of
`pathCondObj` at `u = 0` is `3 * log 3 ≠ 3 * log 1 = 0`. -/
theorem counterexample_constant_diagonal_min_val :
    Fintype.card (DagParam chain3Digraph) = 3 ∧
    pathCondObj (dagIncidenceMatrix chain3Digraph) (fun _ ↦ (1 : ℝ)) 0 = 3 * Real.log 3 ∧
    pathCondObj (dagIncidenceMatrix chain3Digraph) (fun _ ↦ (1 : ℝ)) 0 ≠
      (Fintype.card (DagParam chain3Digraph) : ℝ) * Real.log 1 ∧
    ∀ u : HiddenNeuron chain3Digraph → ℝ,
      (Fintype.card (DagParam chain3Digraph) : ℝ) * Real.log 1 <
        pathCondObj (dagIncidenceMatrix chain3Digraph) (fun _ ↦ (1 : ℝ)) u := by
  obtain ⟨h0, hmin, _⟩ :=
    constant_diagonal_unique_minimizer chain3Digraph isAcyclic_chain3Digraph zero_lt_one
  have h0' : pathCondObj (dagIncidenceMatrix chain3Digraph) (fun _ ↦ (1 : ℝ)) 0 =
      3 * Real.log 3 := by rw [h0, card_dagParam_chain3, Nat.cast_ofNat, mul_one]
  have hlog3_pos : 0 < 3 * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨card_dagParam_chain3, h0', by rw [h0', Real.log_one, mul_zero]; exact hlog3_pos.ne',
    fun u ↦ by rw [Real.log_one, mul_zero]; exact lt_of_lt_of_le hlog3_pos (h0' ▸ hmin u)⟩

/-- Counterexample exhibiting the asymptotic boundary discrepancies in Section 5.3 and
Appendix J.4–J.5 at `L = 2` for `n = ![2, 3, 6]` and constant width `w = 2` at layers `k = 1`
(`a → +∞` and `a → 0⁺`) and `k = 0` (`a → 0⁺`). -/
theorem counterexample_regime_boundary_cases :
    let n : Fin 3 → ℕ := ![2, 3, 6]
    let k1 : Fin 2 := ⟨1, by omega⟩
    let k0 : Fin 2 := ⟨0, by omega⟩
    (∀ l : Fin 3, 0 < n l) ∧
    (Tendsto (fun a : ℝ ↦ stdInitEdgeExpected 2 n a k1 / a) atTop (𝓝 (3 / 2 : ℝ)) ∧
      (3 / 2 : ℝ) ≠ (n (Fin.last 2) : ℝ) / (n k1.succ : ℝ)) ∧
    (Tendsto (fun a : ℝ ↦ stdInitEdgeExpected 2 n a k1 / a) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) ∧
      (3 / 2 : ℝ) ≠ (n (Fin.last 2) : ℝ) / ((n k1.succ : ℝ) * (n 0 : ℝ))) ∧
    (Tendsto (fun a : ℝ ↦ stdInitEdgeExpected 2 (fun _ ↦ 2) a k1 / a) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) ∧
      (3 / 2 : ℝ) ≠ (1 / 2 : ℝ)) ∧
    Tendsto (fun a : ℝ ↦ stdInitEdgeExpected 2 (fun _ ↦ 2) a k0 / (a ^ 2 / 2)) (𝓝[>] 0) atTop := by
  intro n k1 k0
  have hn_pos : ∀ l : Fin 3, 0 < n l := by decide
  have ha1 : ∀ a : ℝ, a ^ (2 - 1) = a := pow_one
  have hcoef : (n (Fin.last 2) : ℝ) / (n k1.succ : ℝ) * (1 + 1 / (n 0 : ℝ)) = 3 / 2 := by
    change (6 : ℝ) / (6 : ℝ) * (1 + 1 / (2 : ℝ)) = 3 / 2; norm_num
  refine ⟨hn_pos, ⟨?_, by change (3 / 2 : ℝ) ≠ (6 : ℝ) / 6; norm_num⟩,
    ⟨?_, by change (3 / 2 : ℝ) ≠ (6 : ℝ) / (6 * 2); norm_num⟩, ⟨?_, by norm_num⟩, ?_⟩
  · have h := tendsto_stdInitEdgeExpected_large_a_pos hn_pos (k := k1) (by decide)
    simp_rw [ha1] at h; rwa [hcoef] at h
  · have h := tendsto_stdInitEdgeExpected_small_a_one hn_pos (k := k1) rfl
    simp_rw [ha1] at h; rwa [hcoef] at h
  · have h := tendsto_constWidth_small_a_one (L := 2) (n := fun _ ↦ 2) (w := 2)
      (fun _ ↦ rfl) (by decide) (k := k1) rfl
    simp_rw [ha1] at h; norm_num at h; exact h
  · refine (Tendsto.const_mul_atTop zero_lt_two tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a); have ha_ne : a ≠ 0 := ha.ne'
    rw [stdInitEdgeExpected_of_val_eq_zero (fun _ ↦ 2) a (k := k0) rfl, ha1 a]
    norm_num; field_simp [ha_ne]

end Papers.arxiv_2602_19799
end
end
