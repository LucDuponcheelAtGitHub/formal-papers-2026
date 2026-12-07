module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Weltge and Konrad Zyhalko,
"On the number of finite additive 2-bases", arXiv:2605.19449 (v2),
https://arxiv.org/abs/2605.19449v2. Original paper copyright (c) 2026 Stefan Weltge and
Konrad Zyhalko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_19449.Defs
public import Papers.arxiv_2605_19449.RandomSubset

/-!
# Exponential Lower Bound on the Number of Finite Additive 2-Bases

This module formalizes the probabilistic completion lower bound on $|\Gamma(n)|$ and the proof that
the number of additive 2-bases for $\{0, 1, \dots, n\}$ grows as $\Omega(2^{n + 1})$, from
Stefan Weltge and Konrad Zyhalko, *On the number of finite additive 2-bases*
(`arXiv:2605.19449v2`):

1. **Cardinality bounds on almost-2-bases $\Gamma'(n)$ and initial lower bound on $|\Gamma(n)|$**:
   expressing $|\Gamma'(n)|$ in terms of the tail probability
   $\mathbb{P}[|[n]_0 \setminus (X + X)| > 20]$ to deduce $|\Gamma'(n)| \ge 2^n$, bounding the
   fibers of completion into $\Gamma(n)$ for $n \ge 1$ to obtain
   $|\Gamma'(n)| \le (n + 1)^{20} |\Gamma(n)|$ (together with the $n = 0$ boundary refutation),
   and establishing $|\Gamma(n)| \ge 2^n / (n + 1)^{20}$ for all $n \in \mathbb{N}$.
2. **Decay sequence $t(n)$ and exponential growth of $|\Gamma(n)|$**:
   bounding $1 - \delta(n)$ via the missing-sum probability at $k = n + 1$ and the preliminary
   lower bound on $|\Gamma(n)|$, establishing $1 + \delta(n) \ge 2 - t(n)$ for
   $t(n) := \frac{4}{\sqrt{3}} (\frac{\sqrt{3}}{2})^n (n + 1)^{20}$, proving eventual geometric
   decay of $t(n)$, telescoping the product $\prod_{k = n_0}^{n - 1} (1 + \delta(k))$, and
   concluding that there exists $\alpha > 0$ with $|\Gamma(n)| \ge \alpha \cdot 2^{n + 1}$ for all
   $n \in \mathbb{N}$.
3. **Intended-domain joint satisfiability**: a concrete non-degenerate probability-space witness at
   $n = 10$ and $k = 7$ simultaneously realizing all probabilistic hypotheses.

## Main declarations

* `Finset.card_almostAddTwoBases_eq_one_sub_measureReal`,
  `Finset.two_pow_le_card_almostAddTwoBases`: exact probabilistic formula for $|\Gamma'(n)|$ and
  lower bound $|\Gamma'(n)| \ge 2^n$.
* `Finset.card_almostAddTwoBases_le`, `Finset.not_card_almostAddTwoBases_le_zero`,
  `Finset.two_pow_div_add_one_pow_le_card_addTwoBases`: completion fiber upper bound
  $|\Gamma'(n)| \le (n + 1)^{20} |\Gamma(n)|$ for $n \ge 1$, its $n = 0$ boundary counterexample,
  and the unconditional lower bound $|\Gamma(n)| \ge 2^n / (n + 1)^{20}$ for all $n \in \mathbb{N}$.
* `Finset.addTwoBasesDecay`, `Finset.addTwoBasesDecay_def`, `Finset.addTwoBasesDecay_pos`,
  `Finset.addTwoBasesDecay_nonneg`, `Finset.one_sub_addTwoBasesDelta_le`,
  `Finset.two_sub_addTwoBasesDecay_le_one_add_delta`, `Finset.addTwoBasesDecay_succ_div`,
  `Finset.exists_addTwoBasesDecay_le_and_geometric`: the decay sequence $t(n)$, the step bound
  $1 + \delta(n) \ge 2 - t(n)$, its consecutive-term ratio, and eventual geometric decay.
* `Finset.card_addTwoBases_div_two_pow_succ_le`,
  `Finset.exists_pos_mul_two_pow_le_card_addTwoBases`: tail product lower bound
  $|\Gamma(n)| / 2^n \ge |\Gamma(n_0)| / 2^{n_0 + 1}$ for $n \ge n_0$ and existence of $\alpha > 0$
  such that $|\Gamma(n)| \ge \alpha \cdot 2^{n + 1}$ for all $n \in \mathbb{N}$.
* `Finset.exists_uniformOn_powerset_Iic_ten_witness`: concrete joint satisfiability witness at
  $n = 10$ and $k = 7$ for the uniform random subset law and Bochner integrability hypotheses.

## Source correspondence

* Section 2, `\label{eqBoundGammaPrime1}` (`arXiv:2605.19449v2`, lines 108–111):
  `Finset.card_almostAddTwoBases_eq_one_sub_measureReal`,
  `Finset.two_pow_le_card_almostAddTwoBases`.
* Section 2, `\label{eqBoundGammaPrime2}` and `\label{lemFirstLowerBound}` (`arXiv:2605.19449v2`,
  lines 96–99, 115–120): `Finset.card_almostAddTwoBases_le`,
  `Finset.not_card_almostAddTwoBases_le_zero`,
  `Finset.two_pow_div_add_one_pow_le_card_addTwoBases`.
* Section 2, proof of `\label{thmMain}`, and
  `\label{eqGeometricDecay}` (`arXiv:2605.19449v2`, lines 152–189):
  `Finset.addTwoBasesDecay`, `Finset.one_sub_addTwoBasesDelta_le`,
  `Finset.two_sub_addTwoBasesDecay_le_one_add_delta`, `Finset.addTwoBasesDecay_succ_div`,
  `Finset.exists_addTwoBasesDecay_le_and_geometric`,
  `Finset.card_addTwoBases_div_two_pow_succ_le`.
* Section 1, `\label{thmMain}` (`arXiv:2605.19449v2`, lines 47–50):
  `Finset.exists_pos_mul_two_pow_le_card_addTwoBases`.

## Formalization Notes

* In Section 2 (`arXiv:2605.19449v2`, line 56), $n$ ranges over all non-negative integers. Within
  the proof of `\label{lemFirstLowerBound}` (`arXiv:2605.19449v2`, lines 114–118), Equation
  `\label{eqBoundGammaPrime2}` asserts $|\Gamma'(n)| \le (n + 1)^{20} \cdot |\Gamma(n)|$ by
  counting subsets of at most $20$ adjoined elements in $[n]_0$. At $n = 0$, we have
  $\Gamma'(0) = \{\emptyset, \{0\}\}$ of size $2$ and $\Gamma(0) = \{\{0\}\}$ of size $1$, whereas
  $(0 + 1)^{20} \cdot |\Gamma(0)| = 1 < 2$ (`Finset.not_card_almostAddTwoBases_le_zero`), because
  $[0]_0$ has only one element to distinguish $0$-element and $1$-element adjoined sets. Equation
  `\label{eqBoundGammaPrime2}` holds for all $n \ge 1$ (`Finset.card_almostAddTwoBases_le`), and
  the conclusion $|\Gamma(n)| \ge 2^n / (n + 1)^{20}$ of `\label{lemFirstLowerBound}` holds
  unconditionally for all $n \ge 0$ (`Finset.two_pow_div_add_one_pow_le_card_addTwoBases`) since
  $|\Gamma(0)| = 1 = 2^0 / (0 + 1)^{20}$.
-/

public section

open MeasureTheory
open scoped Pointwise ENNReal

namespace Finset

/-! ### Cardinality bounds on almost-2-bases and initial polynomial-loss bound -/

/-- If `X` has the uniform distribution on the powerset of `{0, ..., n}`, then the number of
almost-2-bases `#(almostAddTwoBases n)` equals
`(1 - μ.real {ω | 20 < #(Finset.Iic n \ (X ω + X ω))}) * 2 ^ (n + 1)`. -/
theorem card_almostAddTwoBases_eq_one_sub_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset ℕ} {n : ℕ}
    (hX : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) μ) :
    (#(almostAddTwoBases n) : ℝ) =
      (1 - μ.real {ω | 20 < #(Finset.Iic n \ (X ω + X ω))}) * (2 : ℝ) ^ (n + 1) := by
  have hmeas :
      μ.real {ω | 20 < #(Finset.Iic n \ (X ω + X ω))} =
        (ProbabilityTheory.uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))).real
          {S : Finset ℕ | 20 < #(Finset.Iic n \ (S + S))} :=
    hX.measureReal_eq (p := fun S : Finset ℕ ↦ 20 < #(Finset.Iic n \ (S + S)))
      (Set.to_countable _).measurableSet
  have h_inter :
      (((Finset.Iic n).powerset : Set (Finset ℕ)) ∩
        {S : Finset ℕ | 20 < #(Finset.Iic n \ (S + S))}) =
      (({S ∈ (Finset.Iic n).powerset | 20 < #(Finset.Iic n \ (S + S))} :
        Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    ext S
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powerset, Set.mem_ofPred_eq,
      Finset.mem_filter]
  have hunif :
      (ProbabilityTheory.uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))).real
        {S : Finset ℕ | 20 < #(Finset.Iic n \ (S + S))} =
        (#{S ∈ (Finset.Iic n).powerset | 20 < #(Finset.Iic n \ (S + S))} : ℝ) /
          (2 : ℝ) ^ (n + 1) := by
    rw [measureReal_def,
      ← ProbabilityTheory.uniformOn_inter_self (Finset.Iic n).powerset.finite_toSet, h_inter,
      ProbabilityTheory.uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.card_powerset, Nat.card_Iic,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hnot :
      {S ∈ (Finset.Iic n).powerset | ¬ #(Finset.Iic n \ (S + S)) ≤ 20} =
        {S ∈ (Finset.Iic n).powerset | 20 < #(Finset.Iic n \ (S + S))} := by
    ext S
    simp only [Finset.mem_filter, not_le]
  have hpart_nat :
      #(almostAddTwoBases n) +
        #{S ∈ (Finset.Iic n).powerset | 20 < #(Finset.Iic n \ (S + S))} = 2 ^ (n + 1) := by
    rw [almostAddTwoBases_def, ← hnot, Finset.card_filter_add_card_filter_not,
      Finset.card_powerset, Nat.card_Iic]
  have hpart :
      (#(almostAddTwoBases n) : ℝ) +
        (#{S ∈ (Finset.Iic n).powerset | 20 < #(Finset.Iic n \ (S + S))} : ℝ) =
        (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast hpart_nat
  have hpow_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [hmeas, hunif, sub_mul, one_mul, div_mul_cancel₀ _ hpow_ne]
  linarith

/-- For every `n : ℕ`, at least `2 ^ n` subsets of `{0, ..., n}` fail to generate at most `20`
elements of `{0, ..., n}` in `X + X`. -/
theorem two_pow_le_card_almostAddTwoBases (n : ℕ) :
    2 ^ n ≤ #(almostAddTwoBases n) := by
  have heq := card_almostAddTwoBases_eq_one_sub_measureReal (n := n) ProbabilityTheory.HasLaw.id
  dsimp only [id_eq] at heq
  have hprob := ProbabilityTheory.uniformOn_powerset_Iic_lt_card_sdiff_add_self_le n
  have hreal : ((2 ^ n : ℕ) : ℝ) ≤ (#(almostAddTwoBases n) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, heq, pow_succ']
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  exact Nat.cast_le.mp hreal

private lemma card_filter_powerset_Iic_card_le_two {n : ℕ} (hn : 1 ≤ n) :
    #{D ∈ (Finset.Iic n).powerset | #D ≤ 2} ≤ (n + 1) ^ 2 := by
  set u := Finset.Iic n
  let h : ℕ × ℕ → Finset ℕ :=
    fun p ↦ if p.1 < p.2 then {p.1, p.2} else if p.1 = p.2 then {p.1} else ∅
  have hsub : {D ∈ u.powerset | #D ≤ 2} ⊆ (u ×ˢ u).image h := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDu, hD_le⟩
    rw [Finset.mem_powerset] at hDu
    rw [Finset.mem_image]
    have hcases : #D = 0 ∨ #D = 1 ∨ #D = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      refine ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hn, Finset.mem_Iic.mpr (by omega)⟩,
        ?_⟩
      simp [h]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hxu : x ∈ u := hDu (Finset.mem_singleton_self x)
      refine ⟨(x, x), Finset.mem_product.mpr ⟨hxu, hxu⟩, ?_⟩
      simp [h]
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hxu : x ∈ u := hDu (Finset.mem_insert_self x {y})
      have hyu : y ∈ u := hDu (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · refine ⟨(x, y), Finset.mem_product.mpr ⟨hxu, hyu⟩, ?_⟩
        simp [h, hlt]
      · exact absurd rfl hxy
      · refine ⟨(y, x), Finset.mem_product.mpr ⟨hyu, hxu⟩, ?_⟩
        simp [h, hgt, Finset.pair_comm]
  calc
    #{D ∈ u.powerset | #D ≤ 2} ≤ #((u ×ˢ u).image h) := Finset.card_le_card hsub
    _ ≤ #(u ×ˢ u) := Finset.card_image_le
    _ = #u * #u := Finset.card_product u u
    _ = (n + 1) ^ 2 := by rw [Nat.card_Iic, sq]

private lemma card_filter_powerset_Iic_card_le_succ {n k : ℕ} (hk : 1 ≤ k) :
    #{D ∈ (Finset.Iic n).powerset | #D ≤ k + 1} ≤
      (n + 1) * #{D ∈ (Finset.Iic n).powerset | #D ≤ k} := by
  set u := Finset.Iic n
  set S := {D ∈ u.powerset | #D ≤ k}
  let g : ℕ × Finset ℕ → Finset ℕ := fun p ↦ if p.1 ∈ p.2 then ∅ else insert p.1 p.2
  have hsub : {D ∈ u.powerset | #D ≤ k + 1} ⊆ (u ×ˢ S).image g := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDu, hD_le⟩
    rw [Finset.mem_powerset] at hDu
    rw [Finset.mem_image]
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h0u : 0 ∈ u := Finset.mem_Iic.mpr (Nat.zero_le n)
      have h0S : ({0} : Finset ℕ) ∈ S := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.singleton_subset_iff.mpr h0u, by simpa using hk⟩
      refine ⟨(0, {0}), Finset.mem_product.mpr ⟨h0u, h0S⟩, ?_⟩
      simp [g]
    · have hxu : x ∈ u := hDu hx
      have herase_S : D.erase x ∈ S := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨(Finset.erase_subset x D).trans hDu, ?_⟩
        have hcard := Finset.card_erase_of_mem hx
        omega
      refine ⟨(x, D.erase x), Finset.mem_product.mpr ⟨hxu, herase_S⟩, ?_⟩
      simp [g, Finset.insert_erase hx]
  calc
    #{D ∈ u.powerset | #D ≤ k + 1} ≤ #((u ×ˢ S).image g) := Finset.card_le_card hsub
    _ ≤ #(u ×ˢ S) := Finset.card_image_le
    _ = #u * #S := Finset.card_product u S
    _ = (n + 1) * #S := by rw [Nat.card_Iic]

private lemma card_filter_powerset_Iic_card_le_add_two {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    #{D ∈ (Finset.Iic n).powerset | #D ≤ m + 2} ≤ (n + 1) ^ (m + 2) := by
  induction m with
  | zero => exact card_filter_powerset_Iic_card_le_two hn
  | succ m ih =>
    calc
      #{D ∈ (Finset.Iic n).powerset | #D ≤ m + 1 + 2}
        = #{D ∈ (Finset.Iic n).powerset | #D ≤ (m + 2) + 1} := rfl
      _ ≤ (n + 1) * #{D ∈ (Finset.Iic n).powerset | #D ≤ m + 2} :=
          card_filter_powerset_Iic_card_le_succ (by omega)
      _ ≤ (n + 1) * (n + 1) ^ (m + 2) := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ (m + 1 + 2) := by rw [← pow_succ']

/-- For every `n ≥ 1`, the number of almost-2-bases `#(almostAddTwoBases n)` is at most
`(n + 1) ^ 20 * #(addTwoBases n)`. -/
theorem card_almostAddTwoBases_le {n : ℕ} (hn : 1 ≤ n) :
    #(almostAddTwoBases n) ≤ (n + 1) ^ 20 * #(addTwoBases n) := by
  set S := {D ∈ (Finset.Iic n).powerset | #D ≤ 20}
  let φ : Finset ℕ → Finset ℕ × Finset ℕ :=
    fun X ↦ (addTwoBaseCompletion n X \ X, addTwoBaseCompletion n X)
  have hmaps :
      ∀ X ∈ almostAddTwoBases n, φ X ∈ (S ×ˢ addTwoBases n : Finset (Finset ℕ × Finset ℕ)) := by
    intro X hX
    have hX_sub : X ⊆ Finset.Iic n := (mem_almostAddTwoBases.mp hX).1
    refine Finset.mem_product.mpr ⟨?_, addTwoBaseCompletion_mem_addTwoBases hX_sub⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨addTwoBaseCompletion_sdiff_subset_Iic n X, card_addTwoBaseCompletion_sdiff_le hX⟩
  have hinj : Set.InjOn φ (almostAddTwoBases n) := by
    intro X₁ _ X₂ _ h_eq
    obtain ⟨h_diff, h_comp⟩ := Prod.mk.inj h_eq
    calc
      X₁ = addTwoBaseCompletion n X₁ \ (addTwoBaseCompletion n X₁ \ X₁) :=
          (sdiff_sdiff_addTwoBaseCompletion n X₁).symm
      _ = addTwoBaseCompletion n X₂ \ (addTwoBaseCompletion n X₂ \ X₂) := by rw [h_diff, h_comp]
      _ = X₂ := sdiff_sdiff_addTwoBaseCompletion n X₂
  calc
    #(almostAddTwoBases n) ≤ #(S ×ˢ addTwoBases n) :=
        Finset.card_le_card_of_injOn φ hmaps hinj
    _ = #S * #(addTwoBases n) := Finset.card_product S (addTwoBases n)
    _ ≤ (n + 1) ^ 20 * #(addTwoBases n) :=
        Nat.mul_le_mul_right _ (card_filter_powerset_Iic_card_le_add_two hn 18)

/-- At `n = 0`, the bound `#(almostAddTwoBases 0) ≤ (0 + 1) ^ 20 * #(addTwoBases 0)` fails
since `#(almostAddTwoBases 0) = 2` while `#(addTwoBases 0) = 1`. -/
theorem not_card_almostAddTwoBases_le_zero :
    ¬ #(almostAddTwoBases 0) ≤ (0 + 1) ^ 20 * #(addTwoBases 0) := by
  rw [card_almostAddTwoBases_zero, card_addTwoBases_zero]
  norm_num

/-- For every `n : ℕ`, the number of additive 2-bases for `n` satisfies
`2 ^ n / (n + 1) ^ 20 ≤ #(addTwoBases n)`. -/
theorem two_pow_div_add_one_pow_le_card_addTwoBases (n : ℕ) :
    (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 20 ≤ (#(addTwoBases n) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [card_addTwoBases_zero]
    norm_num
  · have hnat : 2 ^ n ≤ (n + 1) ^ 20 * #(addTwoBases n) :=
      (two_pow_le_card_almostAddTwoBases n).trans (card_almostAddTwoBases_le hn)
    have hreal : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ 20 * (#(addTwoBases n) : ℝ) := by
      exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hreal

/-! ### Decay sequence and exponential growth of `#(addTwoBases n)` -/

/-- The auxiliary decay sequence
$t(n) := \frac{4}{\sqrt{3}} (\frac{\sqrt{3}}{2})^n (n + 1)^{20}$ bounding `1 - addTwoBasesDelta n`.
-/
noncomputable def addTwoBasesDecay (n : ℕ) : ℝ :=
  (4 / Real.sqrt 3) * (Real.sqrt 3 / 2) ^ n * ((n : ℝ) + 1) ^ 20

/-- Definitional unfolding of `Finset.addTwoBasesDecay`. -/
theorem addTwoBasesDecay_def (n : ℕ) :
    addTwoBasesDecay n = (4 / Real.sqrt 3) * (Real.sqrt 3 / 2) ^ n * ((n : ℝ) + 1) ^ 20 := by
  unfold addTwoBasesDecay
  rfl

/-- For every `n : ℕ`, the decay term `Finset.addTwoBasesDecay n` is strictly positive. -/
theorem addTwoBasesDecay_pos (n : ℕ) : 0 < addTwoBasesDecay n := by
  rw [addTwoBasesDecay_def]
  positivity

/-- For every `n : ℕ`, the decay term `Finset.addTwoBasesDecay n` is nonnegative. -/
theorem addTwoBasesDecay_nonneg (n : ℕ) : 0 ≤ addTwoBasesDecay n :=
  (addTwoBasesDecay_pos n).le

/-- Upper bound on the complementary proportion `1 - addTwoBasesDelta n` of additive 2-bases for `n`
whose sumset omits `n + 1`. -/
theorem one_sub_addTwoBasesDelta_le (n : ℕ) :
    1 - addTwoBasesDelta n ≤
      2 * ((3 : ℝ) / 4) ^ (((n : ℝ) - 1) / 2) * ((n : ℝ) + 1) ^ 20 := by
  rw [one_sub_addTwoBasesDelta]
  have hnum_le₁ :
      (#{X ∈ addTwoBases n | n + 1 ∉ X + X} : ℝ) ≤
        (#{X ∈ (Finset.Iic n).powerset | n + 1 ∉ X + X} : ℝ) :=
    Nat.cast_le.mpr (card_filter_notMem_addTwoBases_le n)
  have hnum_le₂ :=
    ProbabilityTheory.card_filter_powerset_Iic_notMem_add_self_le
      (n := n) (k := n + 1) (Finset.mem_Iic.mpr le_rfl)
  have hexp : ((n + 1 : ℕ) : ℝ) / 2 - 1 = ((n : ℝ) - 1) / 2 := by
    push_cast
    ring
  rw [hexp] at hnum_le₂
  have hnum :
      (#{X ∈ addTwoBases n | n + 1 ∉ X + X} : ℝ) ≤
        (2 : ℝ) ^ (n + 1) * ((3 : ℝ) / 4) ^ (((n : ℝ) - 1) / 2) :=
    hnum_le₁.trans hnum_le₂
  have hden := two_pow_div_add_one_pow_le_card_addTwoBases n
  have hcard_pos : (0 : ℝ) < (#(addTwoBases n) : ℝ) :=
    Nat.cast_pos.mpr (card_addTwoBases_pos n)
  rw [div_le_iff₀ hcard_pos]
  calc
    (#{X ∈ addTwoBases n | n + 1 ∉ X + X} : ℝ)
      ≤ (2 : ℝ) ^ (n + 1) * ((3 : ℝ) / 4) ^ (((n : ℝ) - 1) / 2) := hnum
    _ = (2 * ((3 : ℝ) / 4) ^ (((n : ℝ) - 1) / 2) * ((n : ℝ) + 1) ^ 20) *
          ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 20) := by
        rw [pow_succ']
        have h1 : ((n : ℝ) + 1) ^ 20 ≠ 0 := by positivity
        field_simp [h1]
    _ ≤ (2 * ((3 : ℝ) / 4) ^ (((n : ℝ) - 1) / 2) * ((n : ℝ) + 1) ^ 20) *
          (#(addTwoBases n) : ℝ) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-- Lower bound `2 - addTwoBasesDecay n ≤ 1 + addTwoBasesDelta n` on the one-step growth factor of
`#(addTwoBases n)`. -/
theorem two_sub_addTwoBasesDecay_le_one_add_delta (n : ℕ) :
    2 - addTwoBasesDecay n ≤ 1 + addTwoBasesDelta n := by
  have hbound := one_sub_addTwoBasesDelta_le n
  have hr : (Real.sqrt 3 / 2) ^ (2 : ℝ) = (3 : ℝ) / 4 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have ht_eq :
      2 * ((3 : ℝ) / 4) ^ (((n : ℝ) - 1) / 2) * ((n : ℝ) + 1) ^ 20 =
        addTwoBasesDecay n := by
    rw [addTwoBasesDecay_def, ← hr, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) + (-1 : ℝ) := by ring
    rw [hexp, Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_neg_one, inv_div]
    ring
  linarith

/-- Consecutive-term ratio identity for `Finset.addTwoBasesDecay`. -/
theorem addTwoBasesDecay_succ_div (n : ℕ) :
    addTwoBasesDecay (n + 1) / addTwoBasesDecay n =
      (Real.sqrt 3 / 2) * (1 + 1 / ((n : ℝ) + 1)) ^ 20 := by
  rw [addTwoBasesDecay_def, addTwoBasesDecay_def, pow_succ, Nat.cast_add, Nat.cast_one]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hpow : (Real.sqrt 3 / 2) ^ n ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hratio : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
    rw [add_div, div_self hn1]
  rw [← hratio, div_pow]
  field_simp [hsqrt, hpow, hn1]

private lemma addTwoBasesDecay_add_le {N : ℕ}
    (hgeom : ∀ k ≥ N, addTwoBasesDecay (k + 1) ≤ (9 / 10) * addTwoBasesDecay k) (m : ℕ) :
    addTwoBasesDecay (N + m) ≤ ((9 : ℝ) / 10) ^ m * addTwoBasesDecay N := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      addTwoBasesDecay (N + (m + 1))
        = addTwoBasesDecay ((N + m) + 1) := by rw [Nat.add_assoc]
      _ ≤ (9 / 10) * addTwoBasesDecay (N + m) := hgeom (N + m) (Nat.le_add_right N m)
      _ ≤ (9 / 10) * (((9 : ℝ) / 10) ^ m * addTwoBasesDecay N) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((9 : ℝ) / 10) ^ (m + 1) * addTwoBasesDecay N := by rw [pow_succ']; ring

/-- There exists an index `n₀ : ℕ` beyond which `addTwoBasesDecay n ≤ 1 / 10` and
`addTwoBasesDecay (n + 1) ≤ (9 / 10) * addTwoBasesDecay n` hold simultaneously. -/
theorem exists_addTwoBasesDecay_le_and_geometric :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      addTwoBasesDecay n ≤ 1 / 10 ∧
        addTwoBasesDecay (n + 1) ≤ (9 / 10) * addTwoBasesDecay n := by
  have hgeom999 : ∀ n ≥ 999, addTwoBasesDecay (n + 1) ≤ (9 / 10) * addTwoBasesDecay n := by
    intro n hn
    have hn_real : (999 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / (999 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hbase_le : 1 + 1 / ((n : ℝ) + 1) ≤ 1000 / 999 := by linarith
    have hpow_mono : (1 + 1 / ((n : ℝ) + 1)) ^ 20 ≤ (1000 / 999 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by positivity) hbase_le 20
    have hbern := one_add_mul_le_pow (a := (-1 / 1000 : ℝ)) (by norm_num) 20
    have hprod_one : ((999 / 1000 : ℝ) ^ 20) * ((1000 / 999 : ℝ) ^ 20) = 1 := by
      rw [← mul_pow]
      norm_num
    have hpow_nonneg : (0 : ℝ) ≤ (1000 / 999 : ℝ) ^ 20 := by positivity
    have hpow_bound : (1000 / 999 : ℝ) ^ 20 ≤ 50 / 49 := by nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hsqrt_le : Real.sqrt 3 ≤ 441 / 250 := by nlinarith
    have hratio_le : (Real.sqrt 3 / 2) * (1 + 1 / ((n : ℝ) + 1)) ^ 20 ≤ 9 / 10 := by
      have hpow_le' : (1 + 1 / ((n : ℝ) + 1)) ^ 20 ≤ 50 / 49 := hpow_mono.trans hpow_bound
      have hpow_nn : (0 : ℝ) ≤ (1 + 1 / ((n : ℝ) + 1)) ^ 20 := by positivity
      nlinarith
    have hdiv := addTwoBasesDecay_succ_div n
    have hpos := addTwoBasesDecay_pos n
    rw [div_eq_iff hpos.ne'] at hdiv
    nlinarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (90 * addTwoBasesDecay 999)
  have hm₀_bound : addTwoBasesDecay (999 + m₀) ≤ 1 / 10 := by
    have hstep := addTwoBasesDecay_add_le hgeom999 m₀
    have hbern := one_add_mul_le_pow (a := (1 / 9 : ℝ)) (by norm_num) m₀
    have hbern' : 1 + (m₀ : ℝ) / 9 ≤ (10 / 9 : ℝ) ^ m₀ := by linarith
    have hprod_one : ((9 : ℝ) / 10) ^ m₀ * ((10 : ℝ) / 9) ^ m₀ = 1 := by
      rw [← mul_pow]
      norm_num
    have ht_pos : 0 < addTwoBasesDecay 999 := addTwoBasesDecay_pos 999
    have h9_nn : (0 : ℝ) ≤ ((9 : ℝ) / 10) ^ m₀ := by positivity
    have hmul_le :
        (((9 : ℝ) / 10) ^ m₀ * addTwoBasesDecay 999) * (1 + (m₀ : ℝ) / 9) ≤
          addTwoBasesDecay 999 := by
      calc
        (((9 : ℝ) / 10) ^ m₀ * addTwoBasesDecay 999) * (1 + (m₀ : ℝ) / 9)
          ≤ (((9 : ℝ) / 10) ^ m₀ * addTwoBasesDecay 999) * ((10 : ℝ) / 9) ^ m₀ :=
            mul_le_mul_of_nonneg_left hbern' (by positivity)
        _ = (((9 : ℝ) / 10) ^ m₀ * ((10 : ℝ) / 9) ^ m₀) * addTwoBasesDecay 999 := by ring
        _ = addTwoBasesDecay 999 := by rw [hprod_one, one_mul]
    nlinarith
  refine ⟨999 + m₀, fun n hn ↦ ⟨?_, hgeom999 n (by omega)⟩⟩
  have hdecomp : n = (999 + m₀) + (n - (999 + m₀)) := (Nat.add_sub_of_le hn).symm
  rw [hdecomp]
  have hgeom_n₀ : ∀ k ≥ 999 + m₀, addTwoBasesDecay (k + 1) ≤ (9 / 10) * addTwoBasesDecay k :=
    fun k hk ↦ hgeom999 k (by omega)
  have hpow_le_one : ((9 : ℝ) / 10) ^ (n - (999 + m₀)) ≤ 1 :=
    pow_le_one₀ (by positivity) (by norm_num)
  calc
    addTwoBasesDecay ((999 + m₀) + (n - (999 + m₀)))
      ≤ ((9 : ℝ) / 10) ^ (n - (999 + m₀)) * addTwoBasesDecay (999 + m₀) :=
        addTwoBasesDecay_add_le hgeom_n₀ (n - (999 + m₀))
    _ ≤ 1 * (1 / 10) :=
        mul_le_mul hpow_le_one hm₀_bound (addTwoBasesDecay_nonneg _) zero_le_one
    _ = 1 / 10 := one_mul _

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_cons_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_cons_self x t)
    have ht_ih : 1 - ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 - a i) :=
      ih (fun i hi ↦ ha0 i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_cons_of_mem hi))
    have ht_sum_nn : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_cons_of_mem hi)
    have hprod_ge : 1 - (a x + ∑ i ∈ t, a i) ≤ (1 - a x) * (1 - ∑ i ∈ t, a i) := by
      nlinarith [mul_nonneg hx0 ht_sum_nn]
    exact hprod_ge.trans (mul_le_mul_of_nonneg_left ht_ih (by linarith))

/-- If `addTwoBasesDecay k ≤ 1 / 10` and `addTwoBasesDecay (k + 1) ≤ (9 / 10) * addTwoBasesDecay k`
hold for all `k ≥ n₀`, then
`(#(addTwoBases n₀) : ℝ) / 2 ^ (n₀ + 1) ≤ (#(addTwoBases n) : ℝ) / 2 ^ n` for every `n ≥ n₀`. -/
theorem card_addTwoBases_div_two_pow_succ_le {n₀ n : ℕ}
    (ht_le : ∀ k ≥ n₀, addTwoBasesDecay k ≤ 1 / 10)
    (ht_geom : ∀ k ≥ n₀, addTwoBasesDecay (k + 1) ≤ (9 / 10) * addTwoBasesDecay k)
    (hn : n₀ ≤ n) :
    (#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 1) ≤ (#(addTwoBases n) : ℝ) / (2 : ℝ) ^ n := by
  have hprod_eq :
      (#(addTwoBases n) : ℝ) / (2 : ℝ) ^ n =
        ((#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ n₀) *
          ∏ k ∈ Finset.Ico n₀ n, ((1 + addTwoBasesDelta k) / 2) := by
    rw [card_addTwoBases_eq_mul_prod_Ico hn, Finset.prod_div_distrib, Finset.prod_const,
      Nat.card_Ico]
    have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ (n - n₀) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    rw [hpow_split, mul_div_mul_comm]
  have hprod_ge₁ :
      ∏ k ∈ Finset.Ico n₀ n, (1 - addTwoBasesDecay k / 2) ≤
        ∏ k ∈ Finset.Ico n₀ n, ((1 + addTwoBasesDelta k) / 2) := by
    gcongr with k hk
    · intro k hk
      have hk_le : addTwoBasesDecay k ≤ 1 / 10 := ht_le k (Finset.mem_Ico.mp hk).1
      linarith
    · have hdelta := two_sub_addTwoBasesDecay_le_one_add_delta k
      linarith
  have hprod_ge₂ :
      1 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico n₀ n, addTwoBasesDecay k ≤
        ∏ k ∈ Finset.Ico n₀ n, (1 - addTwoBasesDecay k / 2) := by
    have hsum_div :
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico n₀ n, addTwoBasesDecay k =
          ∑ k ∈ Finset.Ico n₀ n, (addTwoBasesDecay k / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_div]
    refine one_sub_sum_le_prod_one_sub (Finset.Ico n₀ n) (fun k ↦ addTwoBasesDecay k / 2)
      (fun k _ ↦ div_nonneg (addTwoBasesDecay_nonneg k) zero_le_two) (fun k hk ↦ ?_)
    have hk_le : addTwoBasesDecay k ≤ 1 / 10 := ht_le k (Finset.mem_Ico.mp hk).1
    linarith
  have hIco_map :
      Finset.Ico n₀ n =
        (Finset.range (n - n₀)).map ⟨fun j ↦ n₀ + j, add_right_injective n₀⟩ := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - n₀, by omega, by omega⟩,
      fun ⟨j, hj, hjk⟩ ↦ ⟨by omega, by omega⟩⟩
  have hsum_le :
      ∑ k ∈ Finset.Ico n₀ n, addTwoBasesDecay k ≤ 10 * addTwoBasesDecay n₀ := by
    rw [hIco_map, Finset.sum_map]
    have hterm_le :
        ∑ j ∈ Finset.range (n - n₀), addTwoBasesDecay (n₀ + j) ≤
          ∑ j ∈ Finset.range (n - n₀), (((9 : ℝ) / 10) ^ j * addTwoBasesDecay n₀) :=
      Finset.sum_le_sum fun j _ ↦ addTwoBasesDecay_add_le ht_geom j
    rw [← Finset.sum_mul] at hterm_le
    have hgeom_eq := geom_sum_mul_neg ((9 : ℝ) / 10) (n - n₀)
    have hpow_nn : (0 : ℝ) ≤ ((9 : ℝ) / 10) ^ (n - n₀) := by positivity
    have hgeom_le : ∑ j ∈ Finset.range (n - n₀), ((9 : ℝ) / 10) ^ j ≤ 10 := by linarith
    exact hterm_le.trans (mul_le_mul_of_nonneg_right hgeom_le (addTwoBasesDecay_nonneg n₀))
  have ht_n₀ : addTwoBasesDecay n₀ ≤ 1 / 10 := ht_le n₀ le_rfl
  have hfactor_ge : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.Ico n₀ n, ((1 + addTwoBasesDelta k) / 2) := by
    linarith
  rw [hprod_eq]
  calc
    (#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 1)
      = ((#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ n₀) * (1 / 2) := by rw [pow_succ]; ring
    _ ≤ ((#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ n₀) *
          ∏ k ∈ Finset.Ico n₀ n, ((1 + addTwoBasesDelta k) / 2) :=
        mul_le_mul_of_nonneg_left hfactor_ge (by positivity)

/-- There exists a positive constant `α > 0` such that `α * 2 ^ (n + 1) ≤ #(addTwoBases n)` holds
for every `n : ℕ`. -/
theorem exists_pos_mul_two_pow_le_card_addTwoBases :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, α * (2 : ℝ) ^ (n + 1) ≤ (#(addTwoBases n) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_addTwoBasesDecay_le_and_geometric
  refine ⟨(#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 2), ?_, fun n ↦ ?_⟩
  · have hpos : (0 : ℝ) < (#(addTwoBases n₀) : ℝ) := Nat.cast_pos.mpr (card_addTwoBases_pos n₀)
    positivity
  · have hratio :
        (#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 1) ≤ (#(addTwoBases n) : ℝ) / (2 : ℝ) ^ n := by
      rcases le_total n n₀ with hle | hge
      · have hant := antitone_card_addTwoBases_div_two_pow hle
        have hhalf :
            (#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 1) ≤
              (#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ n₀ := by
          rw [pow_succ]
          have hnn : (0 : ℝ) ≤ (#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ n₀ := by positivity
          linarith [show (#(addTwoBases n₀) : ℝ) / ((2 : ℝ) ^ n₀ * 2) =
            ((#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ n₀) / 2 by ring]
        exact hhalf.trans hant
      · exact card_addTwoBases_div_two_pow_succ_le
          (fun k hk ↦ (hn₀ k hk).1) (fun k hk ↦ (hn₀ k hk).2) hge
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hpow_pos] at hratio
    calc
      ((#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 2)) * (2 : ℝ) ^ (n + 1)
        = ((#(addTwoBases n₀) : ℝ) / (2 : ℝ) ^ (n₀ + 1)) * (2 : ℝ) ^ n := by
          rw [show n₀ + 2 = (n₀ + 1) + 1 by rfl, pow_succ _ (n₀ + 1), pow_succ _ n]
          ring
      _ ≤ (#(addTwoBases n) : ℝ) := hratio

/-! ### Non-degenerate intended-domain joint satisfiability witness -/

/-- Concrete joint satisfiability witness at `n = 10` and `k = 7` exhibiting a probability space
and random subset `X` uniformly distributed on `(Finset.Iic 10).powerset` whose missing-sumset
count `#(Finset.Iic 10 \ (X ω + X ω))` is Bochner integrable. -/
theorem exists_uniformOn_powerset_Iic_ten_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Finset ℕ),
      IsProbabilityMeasure μ ∧
        ProbabilityTheory.HasLaw X
          (ProbabilityTheory.uniformOn ((Finset.Iic 10).powerset : Set (Finset ℕ))) μ ∧
        (7 : ℕ) ∈ Finset.Iic (10 + 1) ∧
        Integrable (fun ω ↦ (#(Finset.Iic 10 \ (X ω + X ω)) : ℝ)) μ := by
  refine ⟨Finset ℕ, inferInstance,
    ProbabilityTheory.uniformOn ((Finset.Iic 10).powerset : Set (Finset ℕ)), id,
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      (Finset.Iic 10).powerset.finite_toSet ⟨∅, by simp⟩,
    ProbabilityTheory.HasLaw.id, by simp,
    ProbabilityTheory.integrable_card_sdiff_add_self ProbabilityTheory.HasLaw.id⟩

end Finset
