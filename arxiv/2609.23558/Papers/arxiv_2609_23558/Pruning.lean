module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.CoisometryTheorem
public import Papers.arxiv_2609_23558.Defs

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# From the Stationary Entropy Inequality to Convex Separation (Section 3)

This module formalizes Section 3 of `arXiv:2609.23558v2` in Lean with
standard Lean axioms:

1. **Perron variational formula**: establishes existence of a
   positive right Perron eigenvector and stationary Markov chain for strictly positive matrices via
   Brouwer's fixed point theorem (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`), and
   proves the variational characterization of `Real.log ρ(K(W))` over stationary joint
   distributions.
2. **Sion minimax**: applies Sion's minimax theorem
   (`PaperLib.Optimization.Minimax.SionMinimax`) over density-matrix tuples `W` and stationary
   joint distributions `Q`, combining with `coisometry_stationary_matrix_entropy_le` (Theorem 2.1)
   to obtain a weight tuple `W` with `ρ(K(W)) ≤ exp(B_δ r^2)`.
3. **Coisometry pruning**:
   uses the cap-mass bound, the inductive exponential-race ordering lemma,
   and nuclear-norm dual witnesses `Z_i = W_i U_i` to extract a convexly `b_δ`-separated sequence of
   length at least `exp((3/4) log m - C_δ r^2)`.
4. **Bounded-operator pruning**:
   lifts rescaled contractions `A` to coisometries `[A, (I_r - A A^T)^{1/2}]` via `CFC.sqrt`,
   applies Proposition 3.1, and covers the symmetric completion ball `B_op ∩ Sym_r` at scale
   `b_{1/L} / 4` to obtain `log |E| ≤ C_L r^2 + C_L log P̂(conv(E ∪ -E), c_L a)`.

## Main declarations

- `Papers.arxiv_2609_23558.IsStationaryJoint`
- `Papers.arxiv_2609_23558.stationaryCondEnt`
- `Papers.arxiv_2609_23558.perron_variational_eq`
- `Papers.arxiv_2609_23558.perron_variational_exp_trace`
- `Papers.arxiv_2609_23558.coisometry_pruning`
- `Papers.arxiv_2609_23558.bounded_matrix_pruning`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:pruning}`:
  - `\label{eq:perron-variational}`: `perron_variational_eq`, `perron_variational_exp_trace`.
  - `\label{eq:perron-minimax}`: `exists_perron_minimax_weight`,
    `exists_perron_eigenvalue_le_exp_of_coisometries`.
  - `\label{prop:coisometry-pruning}`, `\label{eq:cap-mass}`:
    `coisometry_pruning`.
  - `\label{prop:bounded-pruning}`, `\label{eq:bounded-pruning}`: `bounded_matrix_pruning`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
  Pointwise

namespace Papers.arxiv_2609_23558

/-! ### 1. Stationary Joint Distributions and Perron Variational Formula -/

section PerronVariational

/-- A matrix `Q : Fin m → Fin m → ℝ` is a stationary joint distribution if its entries are
nonnegative, sum to `1`, and have equal row and column marginals. -/
@[expose] def IsStationaryJoint {m : ℕ} (Q : Fin m → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ (∑ i : Fin m, ∑ j : Fin m, Q i j = 1) ∧
    (∀ i : Fin m, ∑ j : Fin m, Q i j = ∑ j : Fin m, Q j i)

/-- Definitional expansion of `IsStationaryJoint`. -/
theorem isStationaryJoint_def {m : ℕ} (Q : Fin m → Fin m → ℝ) :
    IsStationaryJoint Q =
      ((∀ i j, 0 ≤ Q i j) ∧ (∑ i : Fin m, ∑ j : Fin m, Q i j = 1) ∧
        (∀ i : Fin m, ∑ j : Fin m, Q i j = ∑ j : Fin m, Q j i)) := rfl

/-- Equivalence expanding `IsStationaryJoint`. -/
@[simp, grind =] theorem isStationaryJoint_iff {m : ℕ} {Q : Fin m → Fin m → ℝ} :
    IsStationaryJoint Q ↔
      (∀ i j, 0 ≤ Q i j) ∧ (∑ i : Fin m, ∑ j : Fin m, Q i j = 1) ∧
        (∀ i : Fin m, ∑ j : Fin m, Q i j = ∑ j : Fin m, Q j i) := Iff.rfl

private lemma nonempty_isStationaryJoint {m : ℕ} (hm : 1 ≤ m) :
    {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q}.Nonempty := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i j ↦ if i = j then (m : ℝ)⁻¹ else 0, ?_⟩
  rw [Set.mem_ofPred_eq, isStationaryJoint_iff]
  refine ⟨fun i j ↦ by split_ifs <;> positivity, ?_, fun i ↦ by simp [eq_comm]⟩
  simp [Finset.mem_univ, mul_inv_cancel₀ hm_pos.ne']

private lemma convex_isStationaryJoint (m : ℕ) :
    Convex ℝ {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} := by
  rintro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isStationaryJoint_iff] at hQ₁ hQ₂ ⊢
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hQ₁.1 i j)) (mul_nonneg hb (hQ₂.1 i j)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hQ₁.2.1, hQ₂.2.1]; linarith
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]; rw [hQ₁.2.2 i, hQ₂.2.2 i]

private lemma isCompact_isStationaryJoint (m : ℕ) :
    IsCompact {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} := by
  let box : Set (Fin m → Fin m → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} ⊆ box := by
    intro Q hQ i _ j _; rw [Set.mem_ofPred_eq, isStationaryJoint_iff] at hQ
    refine ⟨hQ.1 i j, ?_⟩
    calc Q i j ≤ ∑ b : Fin m, Q i b :=
          Finset.single_le_sum (fun b _ ↦ hQ.1 i b) (Finset.mem_univ j)
      _ ≤ ∑ a : Fin m, ∑ b : Fin m, Q a b :=
          Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hQ.1 a b) (Finset.mem_univ i)
      _ = 1 := hQ.2.1
  have hclosed : IsClosed {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} := by
    have heq : {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} =
        (⋂ i : Fin m, ⋂ j : Fin m, {Q : Fin m → Fin m → ℝ | 0 ≤ Q i j}) ∩
          {Q : Fin m → Fin m → ℝ | ∑ i : Fin m, ∑ j : Fin m, Q i j = 1} ∩
          (⋂ i : Fin m, {Q : Fin m → Fin m → ℝ | ∑ j : Fin m, Q i j = ∑ j : Fin m, Q j i}) := by
      ext Q; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        isStationaryJoint_iff, and_assoc]
    rw [heq]
    exact ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop))
  exact hbox.of_isClosed_subset hclosed hsub

/-- Conditional Shannon entropy `h(Q) = -∑_{i, j} Q_{ij} log(Q_{ij} / μ_i)` of a stationary joint
table `Q` with row marginals `μ_i = ∑_j Q_{ij}`. -/
@[expose] def stationaryCondEnt {m : ℕ} (Q : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, Q i j * Real.log ((∑ k : Fin m, Q i k) / Q i j)

/-- Definitional expansion of `stationaryCondEnt`. -/
theorem stationaryCondEnt_def {m : ℕ} (Q : Fin m → Fin m → ℝ) :
    stationaryCondEnt Q =
      ∑ i : Fin m, ∑ j : Fin m, Q i j * Real.log ((∑ k : Fin m, Q i k) / Q i j) := rfl

private lemma stationaryCondEnt_eq_negMulLog {m : ℕ} {Q : Fin m → Fin m → ℝ}
    (hQ : IsStationaryJoint Q) :
    stationaryCondEnt Q = (∑ i : Fin m, ∑ j : Fin m, Real.negMulLog (Q i j)) -
        ∑ i : Fin m, Real.negMulLog (∑ j : Fin m, Q i j) := by
  rw [stationaryCondEnt_def, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  set μi := ∑ k : Fin m, Q i k
  have hterm : ∀ j : Fin m,
      Q i j * Real.log (μi / Q i j) = Real.negMulLog (Q i j) + Q i j * Real.log μi := fun j ↦ by
    rcases (hQ.1 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hμ_pos : 0 < μi := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun k _ ↦ hQ.1 i k) (Finset.mem_univ j))
      rw [Real.log_div hμ_pos.ne' hpos.ne', Real.negMulLog]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  change (∑ j : Fin m, Real.negMulLog (Q i j)) + μi * Real.log μi =
    (∑ j : Fin m, Real.negMulLog (Q i j)) - Real.negMulLog μi
  rw [Real.negMulLog]; ring

private lemma continuousOn_stationaryCondEnt (m : ℕ) :
    ContinuousOn (stationaryCondEnt (m := m)) {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} := by
  have hcont : Continuous (fun Q : Fin m → Fin m → ℝ ↦
      (∑ i : Fin m, ∑ j : Fin m, Real.negMulLog (Q i j)) -
        ∑ i : Fin m, Real.negMulLog (∑ j : Fin m, Q i j)) := by
    have h1 : Continuous (fun Q : Fin m → Fin m → ℝ ↦
        ∑ i : Fin m, ∑ j : Fin m, Real.negMulLog (Q i j)) := by
      have hc : ∀ i j : Fin m, Continuous (fun Q : Fin m → Fin m → ℝ ↦ Real.negMulLog (Q i j)) :=
        fun i j ↦ Real.continuous_negMulLog.comp ((continuous_apply j).comp (continuous_apply i))
      fun_prop
    have h2 : Continuous (fun Q : Fin m → Fin m → ℝ ↦
        ∑ i : Fin m, Real.negMulLog (∑ j : Fin m, Q i j)) := by
      have hc : ∀ i : Fin m,
          Continuous (fun Q : Fin m → Fin m → ℝ ↦ Real.negMulLog (∑ j : Fin m, Q i j)) :=
        fun i ↦ Real.continuous_negMulLog.comp (by fun_prop)
      fun_prop
    exact h1.sub h2
  exact hcont.continuousOn.congr fun Q hQ ↦ stationaryCondEnt_eq_negMulLog hQ

private lemma concaveOn_stationaryCondEnt (m : ℕ) :
    ConcaveOn ℝ {Q : Fin m → Fin m → ℝ | IsStationaryJoint Q} (stationaryCondEnt (m := m)) := by
  refine ⟨convex_isStationaryJoint m, ?_⟩
  rintro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isStationaryJoint_iff] at hQ₁ hQ₂
  simp only [stationaryCondEnt_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  set μ₁ := ∑ k : Fin m, Q₁ i k; set μ₂ := ∑ k : Fin m, Q₂ i k
  have hμ_comb : (∑ k : Fin m, (a • Q₁ + b • Q₂) i k) = a * μ₁ + b * μ₂ := by
    simp [μ₁, μ₂, Finset.sum_add_distrib, ← Finset.mul_sum]
  change a * (Q₁ i j * Real.log (μ₁ / Q₁ i j)) + b * (Q₂ i j * Real.log (μ₂ / Q₂ i j)) ≤
    (a * Q₁ i j + b * Q₂ i j) *
      Real.log ((∑ k : Fin m, (a • Q₁ + b • Q₂) i k) / (a * Q₁ i j + b * Q₂ i j))
  rw [hμ_comb]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases (hQ₁.1 i j).eq_or_lt with hq1 | hq1_pos
  · rw [← hq1, zero_mul, mul_zero, zero_add, zero_add]
    rcases (hQ₂.1 i j).eq_or_lt with hq2 | hq2_pos
    · simp [← hq2]
    · have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hq2_pos
        (Finset.single_le_sum (fun k _ ↦ hQ₂.1 i k) (Finset.mem_univ j))
      have hμ₁_nn : 0 ≤ μ₁ := Finset.sum_nonneg fun k _ ↦ hQ₁.1 i k
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hμ₂_pos hq2_pos) ?_)
        (mul_nonneg hb_pos.le hq2_pos.le)
      rw [div_le_div_iff₀ hq2_pos (mul_pos hb_pos hq2_pos)]
      have hb_le : b ≤ 1 := by linarith
      nlinarith [show 0 ≤ a * μ₁ * Q₂ i j by positivity]
  rcases (hQ₂.1 i j).eq_or_lt with hq2 | hq2_pos
  · rw [← hq2, zero_mul, mul_zero, add_zero, add_zero]
    have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le hq1_pos
      (Finset.single_le_sum (fun k _ ↦ hQ₁.1 i k) (Finset.mem_univ j))
    have hμ₂_nn : 0 ≤ μ₂ := Finset.sum_nonneg fun k _ ↦ hQ₂.1 i k
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hμ₁_pos hq1_pos) ?_)
      (mul_nonneg ha_pos.le hq1_pos.le)
    rw [div_le_div_iff₀ hq1_pos (mul_pos ha_pos hq1_pos)]
    have ha_le : a ≤ 1 := by linarith
    nlinarith [show 0 ≤ b * μ₂ * Q₁ i j by positivity]
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le hq1_pos
    (Finset.single_le_sum (fun k _ ↦ hQ₁.1 i k) (Finset.mem_univ j))
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hq2_pos
    (Finset.single_le_sum (fun k _ ↦ hQ₂.1 i k) (Finset.mem_univ j))
  let x : Bool → ℝ := fun c ↦ cond c (a * Q₁ i j) (b * Q₂ i j)
  let y : Bool → ℝ := fun c ↦ cond c (a * μ₁) (b * μ₂)
  have hls := InformationTheory.sum_mul_log_div_le (s := Finset.univ) Finset.univ_nonempty
    (a := x) (b := y)
    (fun c _ ↦ by cases c <;> simp only [x, Bool.cond_true, Bool.cond_false] <;> positivity)
    (fun c _ ↦ by cases c <;> simp only [y, Bool.cond_true, Bool.cond_false] <;> positivity)
  simp only [Fintype.sum_bool, x, y, Bool.cond_true, Bool.cond_false] at hls
  have h1 : (a * Q₁ i j) * Real.log ((a * Q₁ i j) / (a * μ₁)) =
      -(a * (Q₁ i j * Real.log (μ₁ / Q₁ i j))) := by
    rw [mul_div_mul_left _ _ ha_pos.ne', ← inv_div μ₁ (Q₁ i j), Real.log_inv]; ring
  have h2 : (b * Q₂ i j) * Real.log ((b * Q₂ i j) / (b * μ₂)) =
      -(b * (Q₂ i j * Real.log (μ₂ / Q₂ i j))) := by
    rw [mul_div_mul_left _ _ hb_pos.ne', ← inv_div μ₂ (Q₂ i j), Real.log_inv]; ring
  have h3 : (a * Q₁ i j + b * Q₂ i j) *
      Real.log ((a * Q₁ i j + b * Q₂ i j) / (a * μ₁ + b * μ₂)) =
      -((a * Q₁ i j + b * Q₂ i j) *
        Real.log ((a * μ₁ + b * μ₂) / (a * Q₁ i j + b * Q₂ i j))) := by
    rw [← inv_div (a * μ₁ + b * μ₂) (a * Q₁ i j + b * Q₂ i j), Real.log_inv]; ring
  linarith

private lemma stationaryCondEnt_eq_condEntropyReal {m : ℕ} {Q : Fin m → Fin m → ℝ}
    (hQ : IsStationaryJoint Q) :
    ∃ ρ : Measure (Fin m × Fin m), IsProbabilityMeasure ρ ∧ ρ.fst = ρ.snd ∧
      (∀ i j, ρ.real {(i, j)} = Q i j) ∧
      InformationTheory.condEntropyReal ρ = stationaryCondEnt Q := by
  let ρ : Measure (Fin m × Fin m) :=
    Measure.sum fun p : Fin m × Fin m ↦ ENNReal.ofReal (Q p.1 p.2) • Measure.dirac p
  have hρ_sing : ∀ i j, ρ {(i, j)} = ENNReal.ofReal (Q i j) := fun i j ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton (i, j)), tsum_fintype,
      Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp; simp [Measure.dirac_apply' _ (measurableSet_singleton (i, j)), hp]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hρ_real : ∀ i j, ρ.real {(i, j)} = Q i j := fun i j ↦ by
    rw [Measure.real, hρ_sing, ENNReal.toReal_ofReal (hQ.1 i j)]
  have hprob : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_prod_type]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hQ.1 _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hQ.1 i j),
      hQ.2.1, ENNReal.ofReal_one]⟩
  have hfst : ∀ i, ρ.fst.real {i} = ∑ j : Fin m, Q i j := fun i ↦ by
    rw [Measure.real, Measure.fst_apply (measurableSet_singleton i)]
    have hpre : Prod.fst ⁻¹' ({i} : Set (Fin m)) =
        ((({i} : Finset (Fin m)) ×ˢ Finset.univ : Finset (Fin m × Fin m)) :
          Set (Fin m × Fin m)) := by ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
    exact Finset.sum_congr rfl fun j _ ↦ hρ_real i j
  have hsnd : ∀ j, ρ.snd.real {j} = ∑ i : Fin m, Q i j := fun j ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton j)]
    have hpre : Prod.snd ⁻¹' ({j} : Set (Fin m)) =
        ((Finset.univ ×ˢ ({j} : Finset (Fin m)) : Finset (Fin m × Fin m)) :
          Set (Fin m × Fin m)) := by ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
    exact Finset.sum_congr rfl fun i _ ↦ hρ_real i j
  have hstat : ρ.fst = ρ.snd := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    have h1 := hfst i; have h2 := hsnd i; rw [hQ.2.2 i] at h1
    dsimp only [Measure.real] at h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h1.trans h2.symm)
  have hent : InformationTheory.condEntropyReal ρ = stationaryCondEnt Q := by
    rw [InformationTheory.condEntropyReal_def, stationaryCondEnt_eq_negMulLog hQ]
    conv_rhs => rw [Finset.sum_comm]
    simp_rw [hρ_real, hsnd]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun (y : Fin m) _ ↦ ?_
    have hterm : ∀ x : Fin m,
        Q x y * Real.log ((∑ i : Fin m, Q i y) / Q x y) =
          Real.negMulLog (Q x y) + Q x y * Real.log (∑ i : Fin m, Q i y) := fun x ↦ by
      rcases (hQ.1 x y).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hμ_pos : 0 < ∑ i : Fin m, Q i y := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun i _ ↦ hQ.1 i y) (Finset.mem_univ x))
        rw [Real.log_div hμ_pos.ne' hpos.ne', Real.negMulLog]; ring
    calc ∑ x : Fin m, Q x y * Real.log ((∑ i : Fin m, Q i y) / Q x y)
        = ∑ x : Fin m, (Real.negMulLog (Q x y) + Q x y * Real.log (∑ i : Fin m, Q i y)) :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = (∑ x : Fin m, Real.negMulLog (Q x y)) +
            (∑ x : Fin m, Q x y) * Real.log (∑ i : Fin m, Q i y) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ x : Fin m, Real.negMulLog (Q x y)) - Real.negMulLog (∑ j : Fin m, Q y j) := by
          rw [← hQ.2.2 y, Real.negMulLog]; ring
  exact ⟨ρ, hprob, hstat, hρ_real, hent⟩

private lemma exists_perron_eigenvector {m : ℕ} (hm : 1 ≤ m) {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : ∀ i j, 0 < K i j) :
    ∃ piVec : Fin m → ℝ, ∃ ρ : ℝ, (∀ i, 0 < piVec i) ∧ (∑ i : Fin m, piVec i = 1) ∧ 0 < ρ ∧
      ∀ i : Fin m, ∑ j : Fin m, K i j * piVec j = ρ * piVec i := by
  let Δ : Set (Fin m → ℝ) := {v : Fin m → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i : Fin m, v i = 1}
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hΔ_ne : Δ.Nonempty := ⟨fun _ ↦ (m : ℝ)⁻¹, fun _ ↦ by positivity,
    by simp [mul_inv_cancel₀ hm_pos.ne']⟩
  have hΔ_conv : Convex ℝ Δ := by
    rintro u hu v hv a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu.2, hv.2]; linarith
  have hΔ_comp : IsCompact Δ := by
    let box : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : Δ ⊆ box := fun v hv i _ ↦
      ⟨hv.1 i, hv.2 ▸ Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)⟩
    have hclosed : IsClosed Δ := by
      have heq : Δ = (⋂ i : Fin m, {v : Fin m → ℝ | 0 ≤ v i}) ∩
          {v : Fin m → ℝ | ∑ i : Fin m, v i = 1} := by ext v; simp [Δ]
      rw [heq]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    exact hbox.of_isClosed_subset hclosed hsub
  have hKv_pos : ∀ v ∈ Δ, ∀ i : Fin m, 0 < ∑ j : Fin m, K i j * v j := by
    intro v hv i
    have hex : ∃ j₀ : Fin m, 0 < v j₀ := by
      by_contra hall; push Not at hall
      have hzero : ∑ j : Fin m, v j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hv.1 j)
      linarith [hv.2]
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos (hK i j₀) hj₀)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hK i j).le (hv.1 j)) (Finset.mem_univ j₀))
  have hsum_Kv_pos : ∀ v ∈ Δ, 0 < ∑ i : Fin m, ∑ j : Fin m, K i j * v j := by
    intro v hv; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ ↦ hKv_pos v hv i) Finset.univ_nonempty
  let T : (Fin m → ℝ) → (Fin m → ℝ) :=
    fun v ↦ (1 / ∑ i : Fin m, ∑ j : Fin m, K i j * v j) • fun i ↦ ∑ j : Fin m, K i j * v j
  have hT_cont : ContinuousOn T Δ :=
    (continuousOn_const.div (by fun_prop) fun v hv ↦ (hsum_Kv_pos v hv).ne').smul
      (continuous_pi fun i ↦ by fun_prop).continuousOn
  have hT_maps : MapsTo T Δ Δ := by
    intro v hv; have hs := hsum_Kv_pos v hv
    refine ⟨fun i ↦ mul_nonneg (one_div_nonneg.mpr hs.le) (hKv_pos v hv i).le, ?_⟩
    simp only [T, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact one_div_mul_cancel hs.ne'
  obtain ⟨piVec, hpiΔ, hpi_fix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hΔ_comp hΔ_conv hΔ_ne hT_cont hT_maps
  let ρ : ℝ := ∑ i : Fin m, ∑ j : Fin m, K i j * piVec j
  have hρ_pos : 0 < ρ := hsum_Kv_pos piVec hpiΔ
  have heig : ∀ i : Fin m, ∑ j : Fin m, K i j * piVec j = ρ * piVec i := fun i ↦ by
    have hi := congr_fun hpi_fix i
    simp only [T, Pi.smul_apply, smul_eq_mul, one_div] at hi
    change ρ⁻¹ * (∑ j : Fin m, K i j * piVec j) = piVec i at hi
    rwa [inv_mul_eq_iff_eq_mul₀ hρ_pos.ne'] at hi
  have hpi_pos : ∀ i : Fin m, 0 < piVec i := fun i ↦ by
    have h1 := hKv_pos piVec hpiΔ i; rw [heig i] at h1; exact pos_of_mul_pos_right h1 hρ_pos.le
  exact ⟨piVec, ρ, hpi_pos, hpiΔ.2, hρ_pos, heig⟩

/-- **Perron variational formula**: for any strictly positive
`m × m` real matrix `K` (`1 ≤ m`), there exist a positive right Perron vector `piVec`
(`∑ i, piVec i = 1`) and eigenvalue `ρ > 0` satisfying `K *ᵥ piVec = ρ • piVec` and
`log ρ = sup_{Q stationary} {h(Q) + ∑_{i,j} Q_{ij} log K_{ij}}`. -/
theorem perron_variational_eq {m : ℕ} (hm : 1 ≤ m) {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : ∀ i j, 0 < K i j) :
    ∃ piVec : Fin m → ℝ, ∃ ρ : ℝ, (∀ i, 0 < piVec i) ∧ (∑ i : Fin m, piVec i = 1) ∧ 0 < ρ ∧
      (∀ i : Fin m, ∑ j : Fin m, K i j * piVec j = ρ * piVec i) ∧
      Real.log ρ = sSup {val : ℝ | ∃ Q : Fin m → Fin m → ℝ, IsStationaryJoint Q ∧
        val = stationaryCondEnt Q + ∑ i : Fin m, ∑ j : Fin m, Q i j * Real.log (K i j)} := by
  obtain ⟨piVec, ρ, hpi_pos, hpi_sum, hρ_pos, heig⟩ := exists_perron_eigenvector hm hK
  let R : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ K i j * piVec j / (ρ * piVec i)
  have hR_pos : ∀ i j, 0 < R i j := fun i j ↦
    div_pos (mul_pos (hK i j) (hpi_pos j)) (mul_pos hρ_pos (hpi_pos i))
  have hR_row : ∀ i : Fin m, ∑ j : Fin m, R i j = 1 := fun i ↦ by
    dsimp only [R]; rw [← Finset.sum_div, heig i]; exact div_self (mul_pos hρ_pos (hpi_pos i)).ne'
  obtain ⟨μ, ρ', hμ_pos, hμ_sum, hρ'_pos, heig'⟩ :=
    exists_perron_eigenvector hm (K := Rᵀ) (fun i j ↦ hR_pos j i)
  have hρ'_one : ρ' = 1 := by
    have hsum : ∑ j : Fin m, ∑ i : Fin m, R i j * μ i = ∑ j : Fin m, ρ' * μ j :=
      Finset.sum_congr rfl fun j _ ↦ heig' j
    rw [Finset.sum_comm, ← Finset.mul_sum, hμ_sum, mul_one] at hsum
    simp_rw [mul_comm (R _ _) (μ _), ← Finset.mul_sum, hR_row, mul_one, hμ_sum] at hsum
    exact hsum.symm
  have hμ_stat : ∀ j : Fin m, ∑ i : Fin m, μ i * R i j = μ j := fun j ↦ by
    have h1 := heig' j; rw [hρ'_one, one_mul] at h1
    simpa only [Matrix.transpose_apply, mul_comm] using h1
  let Q₀ : Fin m → Fin m → ℝ := fun i j ↦ μ i * R i j
  have hQ₀_pos : ∀ i j, 0 < Q₀ i j := fun i j ↦ mul_pos (hμ_pos i) (hR_pos i j)
  have hQ₀_row : ∀ i : Fin m, ∑ j : Fin m, Q₀ i j = μ i := fun i ↦ by
    simp only [Q₀, ← Finset.mul_sum, hR_row, mul_one]
  have hQ₀_stat : IsStationaryJoint Q₀ := by
    rw [isStationaryJoint_iff]
    refine ⟨fun i j ↦ (hQ₀_pos i j).le, ?_, fun i ↦ by rw [hQ₀_row, hμ_stat]⟩
    simp_rw [hQ₀_row]; exact hμ_sum
  have hkl_id : ∀ (Q : Fin m → Fin m → ℝ) (i j : Fin m), 0 < Q i j → 0 < ∑ k : Fin m, Q i k →
      Q i j * Real.log ((∑ k : Fin m, Q i k) / Q i j) + Q i j * Real.log (K i j) =
      (Q i j * Real.log ρ + Q i j * Real.log (piVec i) - Q i j * Real.log (piVec j)) -
        (∑ k : Fin m, Q i k) * ((Q i j / ∑ k : Fin m, Q i k) *
          Real.log ((Q i j / ∑ k : Fin m, Q i k) / R i j)) := by
    intro Q i j hq_pos hμ_pos
    set μi := ∑ k : Fin m, Q i k
    have hmul_p : μi * (Q i j / μi) = Q i j := mul_div_cancel₀ _ hμ_pos.ne'
    have hratio : (Q i j / μi) / R i j =
        (Q i j / μi) * ((ρ * piVec i) / (K i j * piVec j)) := by
      dsimp only [R]; field_simp [hμ_pos.ne', (hK i j).ne', (hpi_pos j).ne', hρ_pos.ne',
        (hpi_pos i).ne']
    calc Q i j * Real.log (μi / Q i j) + Q i j * Real.log (K i j)
        = Q i j * (-Real.log (Q i j / μi) + Real.log (K i j)) := by
            rw [← Real.log_inv (Q i j / μi), inv_div]; ring
      _ = (Q i j * Real.log ρ + Q i j * Real.log (piVec i) - Q i j * Real.log (piVec j)) -
            Q i j * (Real.log (Q i j / μi) +
              Real.log ((ρ * piVec i) / (K i j * piVec j))) := by
            rw [Real.log_div (mul_pos hρ_pos (hpi_pos i)).ne' (mul_pos (hK i j) (hpi_pos j)).ne',
              Real.log_mul hρ_pos.ne' (hpi_pos i).ne', Real.log_mul (hK i j).ne' (hpi_pos j).ne']
            ring
      _ = (Q i j * Real.log ρ + Q i j * Real.log (piVec i) - Q i j * Real.log (piVec j)) -
            μi * ((Q i j / μi) * Real.log ((Q i j / μi) / R i j)) := by
            rw [hratio, Real.log_mul (div_pos hq_pos hμ_pos).ne'
              (div_pos (mul_pos hρ_pos (hpi_pos i)) (mul_pos (hK i j) (hpi_pos j))).ne',
              ← mul_assoc, hmul_p]
  have hQ₀_val : stationaryCondEnt Q₀ + ∑ i : Fin m, ∑ j : Fin m, Q₀ i j * Real.log (K i j) =
      Real.log ρ := by
    rw [stationaryCondEnt_def, ← Finset.sum_add_distrib]
    have hrow : ∀ i : Fin m,
        (∑ j : Fin m, Q₀ i j * Real.log ((∑ k : Fin m, Q₀ i k) / Q₀ i j)) +
          ∑ j : Fin m, Q₀ i j * Real.log (K i j) =
        μ i * Real.log ρ + μ i * Real.log (piVec i) - ∑ j : Fin m, Q₀ i j * Real.log (piVec j) := by
      intro i
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin m,
          Q₀ i j * Real.log ((∑ k : Fin m, Q₀ i k) / Q₀ i j) + Q₀ i j * Real.log (K i j) =
            Q₀ i j * Real.log ρ + Q₀ i j * Real.log (piVec i) -
              Q₀ i j * Real.log (piVec j) := fun j ↦ by
        rw [hkl_id Q₀ i j (hQ₀_pos i j) (hQ₀_row i ▸ hμ_pos i), hQ₀_row i]
        have hdiv : Q₀ i j / μ i = R i j := mul_div_cancel_left₀ _ (hμ_pos i).ne'
        simp [hdiv]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hQ₀_row i]
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum,
      one_mul]
    have hswap : (∑ i : Fin m, ∑ j : Fin m, Q₀ i j * Real.log (piVec j)) =
        ∑ j : Fin m, μ j * Real.log (piVec j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hμ_stat j]
    rw [hswap]; ring
  let S : Set ℝ := {val : ℝ | ∃ Q : Fin m → Fin m → ℝ, IsStationaryJoint Q ∧
    val = stationaryCondEnt Q + ∑ i : Fin m, ∑ j : Fin m, Q i j * Real.log (K i j)}
  have hub : ∀ val ∈ S, val ≤ Real.log ρ := by
    rintro val ⟨Q, hQ, rfl⟩
    let μQ : Fin m → ℝ := fun i ↦ ∑ j : Fin m, Q i j
    rw [stationaryCondEnt_def, ← Finset.sum_add_distrib]
    have hrow : ∀ i : Fin m,
        (∑ j : Fin m, Q i j * Real.log (μQ i / Q i j)) +
          ∑ j : Fin m, Q i j * Real.log (K i j) ≤
        μQ i * Real.log ρ + μQ i * Real.log (piVec i) -
          ∑ j : Fin m, Q i j * Real.log (piVec j) := by
      intro i
      rcases (Finset.sum_nonneg fun j _ ↦ hQ.1 i j : 0 ≤ μQ i).eq_or_lt with h0 | hμQ_pos
      · have hq0 : ∀ j : Fin m, Q i j = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hQ.1 i k).mp h0.symm j (Finset.mem_univ j)
        have hμ0 : μQ i = 0 := h0.symm
        simp [hq0, hμ0]
      · let p : Fin m → ℝ := fun j ↦ Q i j / μQ i
        have hp_sum : ∑ j : Fin m, p j = 1 := by
          simp only [p, ← Finset.sum_div]; exact div_self hμQ_pos.ne'
        have hkl := InformationTheory.discreteKLDiv_nonneg
          (fun j ↦ div_nonneg (hQ.1 i j) hμQ_pos.le) (fun j ↦ (hR_pos i j).le)
          hp_sum (hR_row i) (fun j hr0 ↦ absurd hr0 (hR_pos i j).ne')
        rw [InformationTheory.discreteKLDiv_eq_sum] at hkl
        have hkl_mul : 0 ≤ ∑ j : Fin m, μQ i * (p j * Real.log (p j / R i j)) := by
          rw [← Finset.mul_sum]; exact mul_nonneg hμQ_pos.le hkl
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j : Fin m,
            Q i j * Real.log (μQ i / Q i j) + Q i j * Real.log (K i j) =
            (Q i j * Real.log ρ + Q i j * Real.log (piVec i) - Q i j * Real.log (piVec j)) -
              μQ i * (p j * Real.log (p j / R i j)) := fun j ↦ by
          rcases (hQ.1 i j).eq_or_lt with hq0 | hq_pos
          · simp [p, ← hq0]
          · exact hkl_id Q i j hq_pos hμQ_pos
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hrow i
    dsimp only [μQ] at hsum_le
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.2.1,
      one_mul] at hsum_le
    have hswap : (∑ i : Fin m, ∑ j : Fin m, Q i j * Real.log (piVec j)) =
        ∑ j : Fin m, μQ j * Real.log (piVec j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← hQ.2.2 j]
    rw [Finset.sum_add_distrib]; linarith [hswap]
  refine ⟨piVec, ρ, hpi_pos, hpi_sum, hρ_pos, heig, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨Real.log ρ, hub⟩ ⟨Q₀, hQ₀_stat, hQ₀_val.symm⟩
  · exact csSup_le ⟨Real.log ρ, ⟨Q₀, hQ₀_stat, hQ₀_val.symm⟩⟩ hub

/-- Difference covariance matrix `D_{ij} = (1 / 2) (U_i - U_j)(U_i - U_j)^T`. -/
@[expose] def coisometryDiffMat {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (i j : Fin m) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • ((U i - U j) * (U i - U j)ᵀ)

/-- Definitional expansion of `coisometryDiffMat`. -/
theorem coisometryDiffMat_def {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (i j : Fin m) :
    coisometryDiffMat U i j = (1 / 2 : ℝ) • ((U i - U j) * (U i - U j)ᵀ) := rfl

private lemma posSemidef_coisometryDiffMat {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (i j : Fin m) : (coisometryDiffMat U i j).PosSemidef := by
  rw [coisometryDiffMat_def]
  have hmul : ((U i - U j) * (U i - U j)ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose (U i - U j)
  exact hmul.smul (by positivity)

/-- **Specialized Perron variational formula**: for `1 ≤ m`,
`β : ℝ`, and `K W i j = Real.exp (-β * (W i * D_{ij}).trace)`,
`log ρ = sup_{Q stationary} {h(Q) - β ∑_{i,j} Q_{ij} tr(W_i D_{ij})}`. -/
theorem perron_variational_exp_trace {r n m : ℕ} (hm : 1 ≤ m) (β : ℝ)
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (W : Fin m → Matrix (Fin r) (Fin r) ℝ) :
    ∃ piVec : Fin m → ℝ, ∃ ρ : ℝ, (∀ i, 0 < piVec i) ∧ (∑ i : Fin m, piVec i = 1) ∧ 0 < ρ ∧
      (∀ i : Fin m,
        ∑ j : Fin m,
          Real.exp (-β * (W i * coisometryDiffMat U i j).trace) * piVec j = ρ * piVec i) ∧
      Real.log ρ = sSup {val : ℝ | ∃ Q : Fin m → Fin m → ℝ, IsStationaryJoint Q ∧
        val = stationaryCondEnt Q -
          β * ∑ i : Fin m, ∑ j : Fin m, Q i j * (W i * coisometryDiffMat U i j).trace} := by
  let K : Matrix (Fin m) (Fin m) ℝ :=
    fun i j ↦ Real.exp (-β * (W i * coisometryDiffMat U i j).trace)
  obtain ⟨piVec, ρ, hpi_pos, hpi_sum, hρ_pos, heig, hvar⟩ :=
    perron_variational_eq hm (K := K) (fun i j ↦ Real.exp_pos _)
  refine ⟨piVec, ρ, hpi_pos, hpi_sum, hρ_pos, heig, ?_⟩
  rw [hvar]; congr 1; ext val
  simp only [Set.mem_ofPred_eq, K, Real.log_exp]
  have hsub_eq : ∀ Q : Fin m → Fin m → ℝ,
      stationaryCondEnt Q +
          ∑ i : Fin m, ∑ j : Fin m, Q i j * (-β * (W i * coisometryDiffMat U i j).trace) =
        stationaryCondEnt Q -
          β * ∑ i : Fin m, ∑ j : Fin m, Q i j * (W i * coisometryDiffMat U i j).trace :=
    fun Q ↦ by
      simp only [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨fun ⟨Q, hQ, h⟩ ↦ ⟨Q, hQ, h.trans (hsub_eq Q)⟩,
    fun ⟨Q, hQ, h⟩ ↦ ⟨Q, hQ, h.trans (hsub_eq Q).symm⟩⟩

end PerronVariational

/-! ### 2. Sion Minimax and Perron Eigenvalue Upper Bound -/
section SionMinimaxBound

/-- Predicate characterizing tuples `W : Fin m → Matrix (Fin r) (Fin r) ℝ` of positive
semidefinite matrices of trace `1`. -/
@[expose] def IsDensityMatTuple {r m : ℕ} (W : Fin m → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ i : Fin m, (W i).PosSemidef ∧ (W i).trace = 1

/-- Definitional expansion of `IsDensityMatTuple`. -/
theorem isDensityMatTuple_def {r m : ℕ} (W : Fin m → Matrix (Fin r) (Fin r) ℝ) :
    IsDensityMatTuple W = (∀ i : Fin m, (W i).PosSemidef ∧ (W i).trace = 1) := rfl

/-- Equivalence expanding `IsDensityMatTuple`. -/
@[simp, grind =] theorem isDensityMatTuple_iff {r m : ℕ}
    {W : Fin m → Matrix (Fin r) (Fin r) ℝ} :
    IsDensityMatTuple W ↔ ∀ i : Fin m, (W i).PosSemidef ∧ (W i).trace = 1 := Iff.rfl

private lemma nonempty_isDensityMatTuple {r m : ℕ} (hr : 1 ≤ r) :
    {W : Fin m → Matrix (Fin r) (Fin r) ℝ | IsDensityMatTuple W}.Nonempty := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun _ ↦ ((1 : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ), fun _ ↦ ?_⟩
  refine ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  exact one_div_mul_cancel hr_pos.ne'

private lemma convex_isDensityMatTuple (r m : ℕ) :
    Convex ℝ {W : Fin m → Matrix (Fin r) (Fin r) ℝ | IsDensityMatTuple W} := by
  rintro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isDensityMatTuple_iff] at hW₁ hW₂ ⊢
  intro i
  refine ⟨((hW₁ i).1.smul ha).add ((hW₂ i).1.smul hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [(hW₁ i).2, (hW₂ i).2]; linarith

private lemma dotProduct_single_mulVec_single {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (a b : Fin r) : dotProduct (Pi.single a 1) (M *ᵥ Pi.single b 1) = M a b := by
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isCompact_isDensityMatTuple (r m : ℕ) :
    IsCompact {W : Fin m → Matrix (Fin r) (Fin r) ℝ | IsDensityMatTuple W} := by
  let box : Set (Fin m → Matrix (Fin r) (Fin r) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {W : Fin m → Matrix (Fin r) (Fin r) ℝ | IsDensityMatTuple W} ⊆ box := by
    intro W hW i _ j _ k _
    rw [Set.mem_ofPred_eq, isDensityMatTuple_iff] at hW
    obtain ⟨hpsd, htr⟩ := hW i
    have hpsd_vec := Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd
    have hdiag_nn : ∀ a : Fin r, 0 ≤ W i a a := fun a ↦ by
      have hq := hpsd_vec.2 (Pi.single a 1)
      rwa [star_trivial, dotProduct_single_mulVec_single] at hq
    have hdiag_le : ∀ a : Fin r, W i a a ≤ 1 := fun a ↦
      htr ▸ Finset.single_le_sum (fun b _ ↦ hdiag_nn b) (Finset.mem_univ a)
    have hsym : W i k j = W i j k := by
      have hh := congr_fun (congr_fun hpsd.1 j) k; simpa using hh
    have h1 := hpsd_vec.2 (Pi.single j 1 + Pi.single k 1)
    have h2 := hpsd_vec.2 (Pi.single j 1 - Pi.single k 1)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, dotProduct_single_mulVec_single] at h1 h2
    rw [hsym] at h1 h2
    have hjj := hdiag_le j; have hkk := hdiag_le k
    exact ⟨by linarith, by linarith⟩
  have hclosed : IsClosed {W : Fin m → Matrix (Fin r) (Fin r) ℝ | IsDensityMatTuple W} := by
    have hentry : ∀ (i : Fin m) (j k : Fin r),
        Continuous (fun W : Fin m → Matrix (Fin r) (Fin r) ℝ ↦ W i j k) :=
      fun i j k ↦ (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))
    have heq : {W : Fin m → Matrix (Fin r) (Fin r) ℝ | IsDensityMatTuple W} =
        (⋂ i : Fin m, ⋂ j : Fin r, ⋂ k : Fin r,
          {W : Fin m → Matrix (Fin r) (Fin r) ℝ | W i k j = W i j k}) ∩
        (⋂ i : Fin m, ⋂ x : Fin r → ℝ,
          {W : Fin m → Matrix (Fin r) (Fin r) ℝ | 0 ≤ dotProduct x (W i *ᵥ x)}) ∩
        (⋂ i : Fin m, {W : Fin m → Matrix (Fin r) (Fin r) ℝ | (W i).trace = 1}) := by
      ext W
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isDensityMatTuple_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨fun h ↦ ⟨⟨fun i j k ↦ by
          have := congr_fun (congr_fun (h i).1.1 j) k; simpa using this,
        fun i x ↦ by simpa using (h i).1.2 x⟩, fun i ↦ (h i).2⟩, fun ⟨⟨hh, hnn⟩, htr⟩ i ↦ ?_⟩
      exact ⟨⟨by ext j k; simpa using hh i j k, fun x ↦ by simpa using hnn i x⟩, htr i⟩
    rw [heq]
    exact ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_eq (hentry i k j) (hentry i j k)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun x ↦
        isClosed_le continuous_const (by simp only [dotProduct, Matrix.mulVec]; fun_prop))).inter
      (isClosed_iInter fun i ↦ isClosed_eq (by simp only [Matrix.trace, Matrix.diag]; fun_prop)
        continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma trace_mul_le_opNorm_of_posSemidef {r : ℕ}
    {W S : Matrix (Fin r) (Fin r) ℝ} (hW : W.PosSemidef) (hW_tr : W.trace = 1) :
    (W * S).trace ≤ ‖S‖ := by
  let R : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt W
  have hR : R * Rᵀ = W := hW.sqrt_mul_transpose_sqrt
  let col : Fin r → EuclideanSpace ℝ (Fin r) := fun k ↦ WithLp.toLp 2 fun i ↦ R i k
  have htr_eq : (W * S).trace = ∑ k : Fin r, ⟪col k, S.toEuclideanLin (col k)⟫ := by
    rw [← hR, Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hof : ∀ k, (S.toEuclideanLin (col k)).ofLp = S *ᵥ fun i ↦ R i k := fun _ ↦ rfl
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hof, col,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec]
    calc ∑ i : Fin r, ∑ k : Fin r, (∑ j : Fin r, R j i * S j k) * R k i
        = ∑ i : Fin r, ∑ k : Fin r, ∑ j : Fin r, R j i * S j k * R k i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, R j i * S j k * R k i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin r, ∑ j : Fin r, (∑ k : Fin r, S j k * R k i) * R j i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm_sum : ∑ k : Fin r, ‖col k‖ ^ 2 = 1 := by
    rw [← hW_tr, ← hR]
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    simp only [col, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  rw [htr_eq]
  calc ∑ k : Fin r, ⟪col k, S.toEuclideanLin (col k)⟫
      ≤ ∑ k : Fin r, ‖S‖ * ‖col k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
        (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (S.l2_opNorm_mulVec (col k))
          (norm_nonneg _)).trans_eq (by ring))
    _ = ‖S‖ := by rw [← Finset.mul_sum, hnorm_sum, mul_one]

private lemma exists_rankOne_trace_mul_eq_opNorm {r : ℕ} (hr : 1 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef) :
    ∃ W₀ : Matrix (Fin r) (Fin r) ℝ, W₀.PosSemidef ∧ W₀.trace = 1 ∧ (W₀ * S).trace = ‖S‖ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hH := hS.isHermitian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ ev Finset.univ_nonempty
  have hev_nn : ∀ i, 0 ≤ ev i := hS.eigenvalues_nonneg
  let u₀ : Fin r → ℝ := (b k₀).ofLp
  have hu₀_norm : dotProduct u₀ u₀ = 1 := by
    have h1 : ‖b k₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 k₀, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    simpa [u₀, dotProduct, sq] using h1
  let W₀ : Matrix (Fin r) (Fin r) ℝ := Matrix.vecMulVec u₀ u₀
  have hW₀_psd : W₀.PosSemidef := by simpa [W₀] using Matrix.posSemidef_vecMulVec_self_star u₀
  have hW₀_tr : W₀.trace = 1 := by
    simpa [W₀, Matrix.trace, Matrix.vecMulVec, dotProduct] using hu₀_norm
  have hSu₀ : S *ᵥ u₀ = ev k₀ • u₀ := hH.mulVec_eigenvectorBasis k₀
  have hS_norm_eq : ‖S‖ = ev k₀ := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (hev_nn k₀) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hev_nn k₀) (norm_nonneg x))).mp ?_
      change ‖S.toEuclideanLin x‖ ^ 2 ≤ (ev k₀ * ‖x‖) ^ 2
      rw [← b.sum_sq_norm_inner_right (S.toEuclideanLin x), mul_pow,
        ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbi : S.toEuclideanLin (b i) = ev i • b i := by
        ext j; exact congr_fun (hH.mulVec_eigenvectorBasis i) j
      have hinner : ⟪b i, S.toEuclideanLin x⟫ = ev i * ⟪b i, x⟫ := by
        have hadj : ⟪S.toEuclideanLin (b i), x⟫ = ⟪b i, S.toEuclideanLin x⟫ := by
          have h := LinearMap.adjoint_inner_right S.toEuclideanLin (b i) x
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq] at h
          exact h.symm
        rw [← hadj, hbi, real_inner_smul_left]
      rw [hinner, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hev_nn i), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hev_nn i) (hk₀_max i (Finset.mem_univ i)) 2) (sq_nonneg _)
    · have hbi : S.toEuclideanLin (b k₀) = ev k₀ • b k₀ := by
        ext j; exact congr_fun hSu₀ j
      have hle : ‖S.toEuclideanLin (b k₀)‖ ≤ ‖S‖ * ‖b k₀‖ :=
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) S).le_opNorm (b k₀)
      rw [hbi, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hev_nn k₀), b.orthonormal.1 k₀,
        mul_one, mul_one] at hle
      exact hle
  have hW₀_S : (W₀ * S).trace = ‖S‖ := by
    have h1 : (W₀ * S).trace = dotProduct u₀ (S *ᵥ u₀) := by
      simp only [W₀, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1, hSu₀, dotProduct_smul, hu₀_norm, smul_eq_mul, mul_one, hS_norm_eq]
  exact ⟨W₀, hW₀_psd, hW₀_tr, hW₀_S⟩

/-- **Sion minimax bound**: for `1 ≤ r`, `1 ≤ m`, and `0 ≤ β`,
there exists a tuple `W : Fin m → Matrix (Fin r) (Fin r) ℝ` of positive semidefinite trace-1
matrices whose Perron eigenvalue satisfies
`log ρ ≤ sup_{Q stationary} {h(Q) - β ∑_i ‖∑_j Q_{ij} D_{ij}‖_op}`. -/
theorem exists_perron_minimax_weight {r n m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β)
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) :
    ∃ (W : Fin m → Matrix (Fin r) (Fin r) ℝ) (piVec : Fin m → ℝ) (ρ : ℝ),
      IsDensityMatTuple W ∧ (∀ i, 0 < piVec i) ∧ (∑ i : Fin m, piVec i = 1) ∧ 0 < ρ ∧
      (∀ i : Fin m,
        ∑ j : Fin m,
          Real.exp (-β * (W i * coisometryDiffMat U i j).trace) * piVec j = ρ * piVec i) ∧
      Real.log ρ ≤ sSup {val : ℝ | ∃ Q : Fin m → Fin m → ℝ, IsStationaryJoint Q ∧
        val = stationaryCondEnt Q -
          β * ∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖} := by
  let YW : Set (Fin m → Matrix (Fin r) (Fin r) ℝ) := {W | IsDensityMatTuple W}
  let YQ : Set (Fin m → Fin m → ℝ) := {Q | IsStationaryJoint Q}
  let L : (Fin m → Matrix (Fin r) (Fin r) ℝ) → (Fin m → Fin m → ℝ) → ℝ :=
    fun W Q ↦ stationaryCondEnt Q -
      β * ∑ i : Fin m, ∑ j : Fin m, Q i j * (W i * coisometryDiffMat U i j).trace
  have hYW_ne : YW.Nonempty := nonempty_isDensityMatTuple hr
  have hYW_conv : Convex ℝ YW := convex_isDensityMatTuple r m
  have hYW_comp : IsCompact YW := isCompact_isDensityMatTuple r m
  have hYQ_ne : YQ.Nonempty := nonempty_isStationaryJoint hm
  have hYQ_conv : Convex ℝ YQ := convex_isStationaryJoint m
  have hYQ_comp : IsCompact YQ := isCompact_isStationaryJoint m
  have hcont_W : ∀ Q ∈ YQ, ContinuousOn (fun W ↦ L W Q) YW := fun Q _ ↦ by
    have htr_cont : ∀ i j : Fin m, Continuous (fun W : Fin m → Matrix (Fin r) (Fin r) ℝ ↦
        (W i * coisometryDiffMat U i j).trace) := fun i j ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
    exact (continuous_const.sub (continuous_const.mul (by fun_prop))).continuousOn
  have hconv_W : ∀ Q ∈ YQ, ConvexOn ℝ YW (fun W ↦ L W Q) := fun Q _ ↦
    ⟨hYW_conv, fun W₁ _ W₂ _ a b _ _ hab ↦ by
      have haff : L (a • W₁ + b • W₂) Q = a * L W₁ Q + b * L W₂ Q := by
        dsimp only [L]
        have hsum : (∑ i : Fin m, ∑ j : Fin m,
            Q i j * ((a • W₁ + b • W₂) i * coisometryDiffMat U i j).trace) =
            a * (∑ i : Fin m, ∑ j : Fin m, Q i j * (W₁ i * coisometryDiffMat U i j).trace) +
              b * (∑ i : Fin m, ∑ j : Fin m,
                Q i j * (W₂ i * coisometryDiffMat U i j).trace) := by
          simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]
          refine congr_arg₂ (· + ·) ?_ ?_ <;>
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]
        calc stationaryCondEnt Q - β * _
            = (a + b) * stationaryCondEnt Q - β * _ := by rw [hab, one_mul]
          _ = a * (stationaryCondEnt Q - β * _) + b * (stationaryCondEnt Q - β * _) := by ring
      exact haff.le⟩
  have hcont_Q : ∀ W ∈ YW, ContinuousOn (fun Q ↦ L W Q) YQ := fun W _ ↦
    (continuousOn_stationaryCondEnt m).sub (continuous_const.mul (by fun_prop)).continuousOn
  have hconc_Q : ∀ W ∈ YW, ConcaveOn ℝ YQ (fun Q ↦ L W Q) := fun W _ ↦
    ⟨hYQ_conv, fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ by
      have hce := (concaveOn_stationaryCondEnt m).2 hQ₁ hQ₂ ha hb hab
      have hlin : (∑ i : Fin m, ∑ j : Fin m,
          (a • Q₁ + b • Q₂) i j * (W i * coisometryDiffMat U i j).trace) =
          a * (∑ i : Fin m, ∑ j : Fin m, Q₁ i j * (W i * coisometryDiffMat U i j).trace) +
            b * (∑ i : Fin m, ∑ j : Fin m, Q₂ i j * (W i * coisometryDiffMat U i j).trace) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
        refine congr_arg₂ (· + ·) ?_ ?_ <;>
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [L]; rw [hlin]; simp only [smul_eq_mul] at hce ⊢; linarith⟩
  have hbdd_below : ∀ Q ∈ YQ, BddBelow ((fun W ↦ L W Q) '' YW) := fun Q hQ ↦
    (hYW_comp.image_of_continuousOn (hcont_W Q hQ)).bddBelow
  have hminimax := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hYW_ne hYQ_ne hYQ_comp hbdd_below hcont_W hconv_W hcont_Q hconc_Q
  let g : (Fin m → Matrix (Fin r) (Fin r) ℝ) → ℝ := fun W ↦ sSup ((fun Q ↦ L W Q) '' YQ)
  have hg_lsc : LowerSemicontinuousOn g YW := by
    intro W hW y hy
    have hbdd : BddAbove ((fun Q ↦ L W Q) '' YQ) :=
      (hYQ_comp.image_of_continuousOn (hcont_Q W hW)).bddAbove
    obtain ⟨_, ⟨Q₀, hQ₀, rfl⟩, hyQ₀⟩ := (lt_csSup_iff hbdd (hYQ_ne.image _)).mp hy
    filter_upwards [(hcont_W Q₀ hQ₀ W hW).eventually (lt_mem_nhds hyQ₀),
      self_mem_nhdsWithin] with W' hW' hW'_mem
    exact lt_of_lt_of_le hW'
      (le_csSup (hYQ_comp.image_of_continuousOn (hcont_Q W' hW'_mem)).bddAbove ⟨Q₀, hQ₀, rfl⟩)
  obtain ⟨WStar, hWStar, hWStar_min⟩ := hg_lsc.exists_isMinOn hYW_ne hYW_comp
  have hg_WStar_le : g WStar ≤ GameTheory.minimaxValue YW YQ L := by
    rw [GameTheory.minimaxValue_def]
    refine le_csInf (hYW_ne.image _) ?_; rintro _ ⟨W, hW, rfl⟩; exact hWStar_min hW
  have hmaximin_le : GameTheory.maximinValue YW YQ L ≤
      sSup {val : ℝ | ∃ Q : Fin m → Fin m → ℝ, IsStationaryJoint Q ∧
        val = stationaryCondEnt Q -
          β * ∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖} := by
    rw [GameTheory.maximinValue_def]
    refine csSup_le (hYQ_ne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hinf_le : sInf ((fun W ↦ L W Q) '' YW) ≤
        stationaryCondEnt Q -
          β * ∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖ := by
      let S_mat : Fin m → Matrix (Fin r) (Fin r) ℝ :=
        fun i ↦ ∑ j : Fin m, Q i j • coisometryDiffMat U i j
      have hS_psd : ∀ i : Fin m, (S_mat i).PosSemidef := fun i ↦ by
        change (∑ j ∈ Finset.univ, Q i j • coisometryDiffMat U i j).PosSemidef
        refine Finset.induction_on Finset.univ Matrix.PosSemidef.zero fun j s _ ih ↦ ?_
        rw [Finset.sum_insert ‹j ∉ s›]
        exact ((posSemidef_coisometryDiffMat U i j).smul (hQ.1 i j)).add ih
      choose W₀ hW₀_psd hW₀_tr hW₀_eq using fun i ↦ exists_rankOne_trace_mul_eq_opNorm hr (hS_psd i)
      refine (csInf_le (hbdd_below Q hQ) ⟨W₀, fun i ↦ ⟨hW₀_psd i, hW₀_tr i⟩, rfl⟩).trans_eq ?_
      dsimp only [L]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hW₀_eq i]
      simp only [S_mat, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
    obtain ⟨M_ce, hM_ce⟩ :=
      (hYQ_comp.image_of_continuousOn (continuousOn_stationaryCondEnt m)).bddAbove
    refine hinf_le.trans (le_csSup ⟨M_ce, ?_⟩ ⟨Q, hQ, rfl⟩)
    rintro _ ⟨Q', hQ', rfl⟩
    have h1 : stationaryCondEnt Q' ≤ M_ce := hM_ce ⟨Q', hQ', rfl⟩
    have h2 : 0 ≤ β * ∑ i : Fin m, ‖∑ j : Fin m, Q' i j • coisometryDiffMat U i j‖ :=
      mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    linarith
  obtain ⟨piVec, ρ, hpi_pos, hpi_sum, hρ_pos, heig, hvar⟩ :=
    perron_variational_exp_trace hm β U WStar
  refine ⟨WStar, piVec, ρ, hWStar, hpi_pos, hpi_sum, hρ_pos, heig, ?_⟩
  have hvar_eq : Real.log ρ = g WStar := by
    rw [hvar]; congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq, YQ, L, eq_comm]
  linarith [hvar_eq, hg_WStar_le, hminimax, hmaximin_le]

/-- **Perron eigenvalue bound from Theorem 2.1 (`\label{eq:perron-minimax}` +
`\label{thm:entropy}`)**: for every `0 < δ ≤ 2`, there exist `A_δ ≥ 1` and `B_δ > 0` such that
for any `1 ≤ r`, `1 ≤ m`, and `δ`-separated coisometry family
`U : Fin m → Matrix (Fin r) (Fin n) ℝ`, setting `β = A_δ * Real.log m`, there exist `W`
(`IsDensityMatTuple W`), a positive right Perron vector `piVec`, and
`0 < ρ ≤ Real.exp (B_δ * (r : ℝ) ^ 2)`. -/
theorem exists_perron_eigenvalue_le_exp_of_coisometries {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ A_δ B_δ : ℝ, 1 ≤ A_δ ∧ 0 < B_δ ∧
      ∀ {r n m : ℕ} (_hr : 1 ≤ r) (_hm : 1 ≤ m) {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
        (_hU : IsSeparatedCoisometryFamily δ U),
        let β : ℝ := A_δ * Real.log m
        ∃ (W : Fin m → Matrix (Fin r) (Fin r) ℝ) (piVec : Fin m → ℝ) (ρ : ℝ),
          IsDensityMatTuple W ∧ (∀ i, 0 < piVec i) ∧ (∑ i : Fin m, piVec i = 1) ∧
          0 < ρ ∧ ρ ≤ Real.exp (B_δ * (r : ℝ) ^ 2) ∧
          ∀ i : Fin m, ∑ j : Fin m,
            Real.exp (-β * (W i * coisometryDiffMat U i j).trace) * piVec j = ρ * piVec i := by
  obtain ⟨C_δ, hC_pos, hent⟩ := coisometry_stationary_matrix_entropy_le hδ0 hδ2
  refine ⟨max C_δ 1, C_δ, le_max_right _ _, hC_pos, ?_⟩
  intro r n m hr hm U hU β
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hβ_nn : 0 ≤ β := mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hlogm_nn
  obtain ⟨W, piVec, ρ, hW, hpi_pos, hpi_sum, hρ_pos, heig, hlogρ⟩ :=
    exists_perron_minimax_weight hr hm hβ_nn U
  have hsup_le : sSup {val : ℝ | ∃ Q : Fin m → Fin m → ℝ, IsStationaryJoint Q ∧
      val = stationaryCondEnt Q -
        β * ∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖} ≤
      C_δ * (r : ℝ) ^ 2 := by
    refine csSup_le (let ⟨Q₀, hQ₀⟩ := nonempty_isStationaryJoint hm; ⟨_, ⟨Q₀, hQ₀, rfl⟩⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨ρ_meas, hprob, hstat, hreal, hce⟩ := stationaryCondEnt_eq_condEntropyReal hQ
    have hth := hent hr hU ρ_meas hstat; rw [hce] at hth
    have hnorm_eq :
        (∑ i : Fin m, ‖(1 / 2 : ℝ) • ∑ j : Fin m, ρ_meas.real {(i, j)} •
          ((U i - U j) * (U i - U j)ᵀ)‖) =
        ∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hreal i j, coisometryDiffMat_def, smul_comm]
    rw [hnorm_eq] at hth
    have hmul_le : (C_δ * Real.log m) *
        (∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖) ≤
        β * ∑ i : Fin m, ‖∑ j : Fin m, Q i j • coisometryDiffMat U i j‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogm_nn)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    linarith
  exact ⟨W, piVec, ρ, hW, hpi_pos, hpi_sum, hρ_pos,
    (Real.log_le_iff_le_exp hρ_pos).mp (hlogρ.trans hsup_le), heig⟩

end SionMinimaxBound

/-! ### 3. Coisometry Pruning (Proposition 3.1) -/
section CoisometryPruning

private lemma exists_list_avoiding_caps {m : ℕ} (piVec : Fin m → ℝ)
    (C : Fin m → Finset (Fin m)) (S : Finset (Fin m))
    (hpi : ∀ i ∈ S, 0 < piVec i) (hC_self : ∀ i ∈ S, i ∈ C i) :
    ∃ L : List (Fin m), L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧ L.Pairwise (fun a b ↦ a ∉ C b) ∧
      ∑ i ∈ S, piVec i / (∑ j ∈ C i ∩ S, piVec j) ≤ (L.length : ℝ) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil, by simp⟩
    · let Sk : Fin m → Finset (Fin m) := fun k ↦ S.filter (fun b ↦ k ∉ C b)
      have hSk_sub : ∀ k, Sk k ⊆ S := fun k ↦ Finset.filter_subset _ _
      have hSk_card : ∀ k ∈ S, (Sk k).card < n := by
        intro k hk; rw [← hcard]; refine Finset.card_lt_card ⟨hSk_sub k, fun hsub ↦ ?_⟩
        have hk_mem := hsub hk; simp only [Sk, Finset.mem_filter] at hk_mem
        exact hk_mem.2 (hC_self k hk)
      choose Lk hLk_nodup hLk_mem hLk_pair hLk_bound using fun (k : Fin m) (hk : k ∈ S) ↦
        ih (Sk k).card (hSk_card k hk) (Sk k) (fun i hi ↦ hpi i (hSk_sub k hi))
          (fun i hi ↦ hC_self i (hSk_sub k hi)) rfl
      have hstep_bound : ∀ (k : Fin m) (hk : k ∈ S),
          1 + ∑ i ∈ Sk k, piVec i / (∑ j ∈ C i ∩ S, piVec j) ≤
            (((k :: Lk k hk).length : ℕ) : ℝ) := by
        intro k hk
        calc 1 + ∑ i ∈ Sk k, piVec i / (∑ j ∈ C i ∩ S, piVec j)
            ≤ 1 + ∑ i ∈ Sk k, piVec i / (∑ j ∈ C i ∩ Sk k, piVec j) := by
              refine add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) 1
              have hiS : i ∈ S := hSk_sub k hi
              have hden_pos : 0 < ∑ j ∈ C i ∩ Sk k, piVec j :=
                Finset.sum_pos' (fun j hj ↦ (hpi j (hSk_sub k (Finset.mem_inter.mp hj).2)).le)
                  ⟨i, Finset.mem_inter.mpr ⟨hC_self i hiS, hi⟩, hpi i hiS⟩
              have hden_le : ∑ j ∈ C i ∩ Sk k, piVec j ≤ ∑ j ∈ C i ∩ S, piVec j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_left (hSk_sub k))
                  (fun j hj _ ↦ (hpi j (Finset.mem_inter.mp hj).2).le)
              exact div_le_div_of_nonneg_left (hpi i hiS).le hden_pos hden_le
          _ ≤ 1 + ((Lk k hk).length : ℝ) := add_le_add_right (hLk_bound k hk) 1
          _ = (((k :: Lk k hk).length : ℕ) : ℝ) := by simp [add_comm]
      have havg : (∑ k ∈ S, piVec k) * (∑ i ∈ S, piVec i / (∑ j ∈ C i ∩ S, piVec j)) ≤
          ∑ k ∈ S.attach, piVec k.1 * (((k.1 :: Lk k.1 k.2).length : ℕ) : ℝ) := by
        have hsum1 : ∑ k ∈ S.attach,
              piVec k.1 * (1 + ∑ i ∈ Sk k.1, piVec i / (∑ j ∈ C i ∩ S, piVec j)) ≤
            ∑ k ∈ S.attach, piVec k.1 * (((k.1 :: Lk k.1 k.2).length : ℕ) : ℝ) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hstep_bound k.1 k.2) (hpi k.1 k.2).le
        have hid : ∑ k ∈ S.attach,
              piVec k.1 * (1 + ∑ i ∈ Sk k.1, piVec i / (∑ j ∈ C i ∩ S, piVec j)) =
            (∑ k ∈ S, piVec k) * (∑ i ∈ S, piVec i / (∑ j ∈ C i ∩ S, piVec j)) := by
          rw [Finset.sum_attach S
            (fun k ↦ piVec k * (1 + ∑ i ∈ Sk k, piVec i / (∑ j ∈ C i ∩ S, piVec j)))]
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Sk, Finset.sum_filter, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ i ∈ S,
              (∑ k ∈ S, piVec k * if k ∉ C i then piVec i / (∑ j ∈ C i ∩ S, piVec j) else 0) =
              ((∑ k ∈ S, piVec k) - (∑ k ∈ C i ∩ S, piVec k)) *
                (piVec i / (∑ j ∈ C i ∩ S, piVec j)) := by
            intro i _
            have hpart := Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ∈ C i) piVec
            have hcap : S.filter (fun k ↦ k ∈ C i) = C i ∩ S := by ext k; simp [and_comm]
            rw [hcap] at hpart
            have hnot : ∑ k ∈ S, (if k ∉ C i then piVec k else 0) =
                (∑ k ∈ S, piVec k) - ∑ k ∈ C i ∩ S, piVec k := by
              rw [← Finset.sum_filter]; linarith
            rw [← hnot, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
          rw [Finset.sum_congr rfl hinner]
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hcancel : ∑ i ∈ S,
              (∑ k ∈ C i ∩ S, piVec k) * (piVec i / (∑ j ∈ C i ∩ S, piVec j)) =
              ∑ i ∈ S, piVec i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hden_pos : 0 < ∑ j ∈ C i ∩ S, piVec j :=
              Finset.sum_pos' (fun j hj ↦ (hpi j (Finset.mem_inter.mp hj).2).le)
                ⟨i, Finset.mem_inter.mpr ⟨hC_self i hi, hi⟩, hpi i hi⟩
            exact mul_div_cancel₀ _ hden_pos.ne'
          linarith
        linarith
      have hex : ∃ k : S,
          ∑ i ∈ S, piVec i / (∑ j ∈ C i ∩ S, piVec j) ≤ (((k.1 :: Lk k.1 k.2).length : ℕ) : ℝ) := by
        by_contra hall; push Not at hall
        have hstrict : ∑ k ∈ S.attach, piVec k.1 * (((k.1 :: Lk k.1 k.2).length : ℕ) : ℝ) <
            (∑ k ∈ S, piVec k) * (∑ i ∈ S, piVec i / (∑ j ∈ C i ∩ S, piVec j)) := by
          rw [← Finset.sum_attach S (fun k ↦ piVec k), Finset.sum_mul]
          exact Finset.sum_lt_sum
            (fun k _ ↦ mul_le_mul_of_nonneg_left (hall k).le (hpi k.1 k.2).le)
            (let ⟨k₀, hk₀⟩ := hS_ne
             ⟨⟨k₀, hk₀⟩, Finset.mem_attach _ _,
               mul_lt_mul_of_pos_left (hall ⟨k₀, hk₀⟩) (hpi k₀ hk₀)⟩)
        exact not_lt_of_ge havg hstrict
      obtain ⟨⟨k, hk⟩, hk_len⟩ := hex
      have hk_not_Lk : k ∉ Lk k hk := fun hmem ↦ by
        have hk_Sk := hLk_mem k hk k hmem; simp only [Sk, Finset.mem_filter] at hk_Sk
        exact hk_Sk.2 (hC_self k hk)
      refine ⟨k :: Lk k hk, List.nodup_cons.mpr ⟨hk_not_Lk, hLk_nodup k hk⟩, ?_, ?_, hk_len⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hk
        · exact hSk_sub k (hLk_mem k hk x hx')
      · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hLk_pair k hk⟩
        have hb_Sk := hLk_mem k hk b hb; simp only [Sk, Finset.mem_filter] at hb_Sk
        exact hb_Sk.2

private lemma trace_mul_coisometry_sub_eq {r n : ℕ}
    {W : Matrix (Fin r) (Fin r) ℝ} (hW_symm : Wᵀ = W)
    {U₁ U₂ : Matrix (Fin r) (Fin n) ℝ} (hU₁ : U₁ * U₁ᵀ = 1) (hU₂ : U₂ * U₂ᵀ = 1) :
    (W * (U₁ * (U₁ - U₂)ᵀ)).trace =
      (W * ((1 / 2 : ℝ) • ((U₁ - U₂) * (U₁ - U₂)ᵀ))).trace := by
  let M : Matrix (Fin r) (Fin r) ℝ := (1 / 2 : ℝ) • (U₂ * U₁ᵀ - U₁ * U₂ᵀ)
  have hM_skew : Mᵀ = -M := by
    ext a b
    simp only [M, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hWM_zero : (W * M).trace = 0 := by
    have htr : (W * M).trace = -(W * M).trace := by
      calc (W * M).trace = ((W * M)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (Mᵀ * Wᵀ).trace := by rw [Matrix.transpose_mul]
        _ = ((-M) * W).trace := by rw [hM_skew, hW_symm]
        _ = -(M * W).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
        _ = -(W * M).trace := by rw [Matrix.trace_mul_comm]
    linarith
  have hdiff : U₁ * (U₁ - U₂)ᵀ - (1 / 2 : ℝ) • ((U₁ - U₂) * (U₁ - U₂)ᵀ) = M := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.mul_sub, hU₁, hU₂]
    ext a b; simp [M]; ring
  have hsub_zero :
      (W * (U₁ * (U₁ - U₂)ᵀ - (1 / 2 : ℝ) • ((U₁ - U₂) * (U₁ - U₂)ᵀ))).trace = 0 := by rwa [hdiff]
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at hsub_zero; exact hsub_zero

private lemma opNorm_coisometry_mul_transpose_le {r n : ℕ}
    {U₀ : Matrix (Fin r) (Fin n) ℝ} (hU₀ : U₀ * U₀ᵀ = 1) (A : Matrix (Fin r) (Fin n) ℝ) :
    ‖U₀ * Aᵀ‖ ≤ ‖A‖ := by
  have hAtr : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A, Matrix.l2_opNorm_conjTranspose]
  calc ‖U₀ * Aᵀ‖ ≤ ‖U₀‖ * ‖Aᵀ‖ := Matrix.l2_opNorm_mul U₀ Aᵀ
    _ ≤ 1 * ‖A‖ := mul_le_mul (norm_le_one_of_coisometry hU₀) hAtr.le (norm_nonneg _) zero_le_one
    _ = ‖A‖ := one_mul _

/-- **Coisometry pruning**:
for every `0 < δ ≤ 2`, there exist `b_δ > 0` and `C_δ > 0` such that for any `1 ≤ r`, `n`, `1 ≤ m`,
and `δ`-separated coisometry family `U : Fin m → Matrix (Fin r) (Fin n) ℝ`,
`(3 / 4) * log m - C_δ r^2 ≤ log P̂({U_i}, b_δ)`. -/
theorem coisometry_pruning {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ b_δ C_δ : ℝ, 0 < b_δ ∧ 0 < C_δ ∧
      ∀ {r n m : ℕ} (_hr : 1 ≤ r) (_hm : 1 ≤ m) {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
        (_hU : IsSeparatedCoisometryFamily δ U),
        (3 / 4 : ℝ) * Real.log m - C_δ * (r : ℝ) ^ 2 ≤
          Real.log ((convexPackingNumber (Set.range U) b_δ).toNat : ℝ) := by
  obtain ⟨A_δ, B_δ, hA1, hB0, hperron⟩ := exists_perron_eigenvalue_le_exp_of_coisometries hδ0 hδ2
  refine ⟨(4 * A_δ)⁻¹, B_δ, by positivity, hB0, ?_⟩
  intro r n m hr hm U hU
  set b_δ : ℝ := (4 * A_δ)⁻¹
  have hb_pos : 0 < b_δ := by positivity
  let β : ℝ := A_δ * Real.log m
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hβ_nn : 0 ≤ β := mul_nonneg (by linarith) hlogm_nn
  obtain ⟨W, piVec, ρ, hW, hpi_pos, _, hρ_pos, hρ_le, heig⟩ := hperron hr hm hU
  let C : Fin m → Finset (Fin m) :=
    fun i ↦ Finset.univ.filter (fun j ↦ (W i * coisometryDiffMat U i j).trace < b_δ)
  have hC_self : ∀ i : Fin m, i ∈ C i := fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
    simpa [coisometryDiffMat_def] using hb_pos⟩
  have hcap_mass : ∀ i : Fin m, ∑ j ∈ C i, piVec j ≤ Real.exp (β * b_δ) * ρ * piVec i := fun i ↦ by
    have hsum_le : Real.exp (-β * b_δ) * ∑ j ∈ C i, piVec j ≤ ρ * piVec i := by
      rw [Finset.mul_sum, ← heig i]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          mul_nonneg (Real.exp_nonneg _) (hpi_pos j).le)
      have hj' := (Finset.mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hpi_pos j).le
    calc ∑ j ∈ C i, piVec j
        = Real.exp (β * b_δ) * (Real.exp (-β * b_δ) * ∑ j ∈ C i, piVec j) := by
            rw [← mul_assoc, ← Real.exp_add, show β * b_δ + -β * b_δ = 0 by ring,
              Real.exp_zero, one_mul]
      _ ≤ Real.exp (β * b_δ) * (ρ * piVec i) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)
      _ = Real.exp (β * b_δ) * ρ * piVec i := by ring
  have hcap_pos : ∀ i : Fin m, 0 < ∑ j ∈ C i, piVec j := fun i ↦
    Finset.sum_pos (fun j _ ↦ hpi_pos j) ⟨i, hC_self i⟩
  have hexp_sum : (m : ℝ) * (Real.exp (β * b_δ) * ρ)⁻¹ ≤
      ∑ i : Fin m, piVec i / (∑ j ∈ C i, piVec j) := by
    calc (m : ℝ) * (Real.exp (β * b_δ) * ρ)⁻¹
        = ∑ _ : Fin m, (Real.exp (β * b_δ) * ρ)⁻¹ := by simp
      _ ≤ ∑ i : Fin m, piVec i / (∑ j ∈ C i, piVec j) := Finset.sum_le_sum fun i _ ↦ by
          have heq : (Real.exp (β * b_δ) * ρ)⁻¹ = piVec i / (Real.exp (β * b_δ) * ρ * piVec i) := by
            field_simp [(hpi_pos i).ne', hρ_pos.ne', (Real.exp_pos _).ne']
          rw [heq]; exact div_le_div_of_nonneg_left (hpi_pos i).le (hcap_pos i) (hcap_mass i)
  have hβb : β * b_δ = (1 / 4 : ℝ) * Real.log m := by
    dsimp only [β, b_δ]; field_simp [show A_δ ≠ 0 by linarith]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hexp_lb : Real.exp ((3 / 4 : ℝ) * Real.log m - B_δ * (r : ℝ) ^ 2) ≤
      (m : ℝ) * (Real.exp (β * b_δ) * ρ)⁻¹ := by
    have hden_le : Real.exp (β * b_δ) * ρ ≤
        Real.exp ((1 / 4 : ℝ) * Real.log m + B_δ * (r : ℝ) ^ 2) := by
      rw [hβb, Real.exp_add]; exact mul_le_mul_of_nonneg_left hρ_le (Real.exp_nonneg _)
    calc Real.exp ((3 / 4 : ℝ) * Real.log m - B_δ * (r : ℝ) ^ 2)
        = Real.exp (Real.log m - ((1 / 4 : ℝ) * Real.log m + B_δ * (r : ℝ) ^ 2)) := by congr 1; ring
      _ = (m : ℝ) * (Real.exp ((1 / 4 : ℝ) * Real.log m + B_δ * (r : ℝ) ^ 2))⁻¹ := by
            rw [Real.exp_sub, Real.exp_log hm_pos, div_eq_mul_inv]
      _ ≤ (m : ℝ) * (Real.exp (β * b_δ) * ρ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (inv_anti₀ (mul_pos (Real.exp_pos _) hρ_pos) hden_le) hm_pos.le
  obtain ⟨L, _, _, hL_pair, hL_len⟩ :=
    exists_list_avoiding_caps piVec C Finset.univ (fun i _ ↦ hpi_pos i) (fun i _ ↦ hC_self i)
  simp only [Finset.inter_univ] at hL_len
  let x : Fin L.length → Matrix (Fin r) (Fin n) ℝ := fun t ↦ U L[t.1]
  have hx_sep : IsConvexlySeparated b_δ x := by
    intro j _ y hy
    let k₀ : Fin m := L[j.1]
    have hW_symm : (W k₀)ᵀ = W k₀ := by
      have hh := (hW k₀).1.1.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    let S_half : Set (Matrix (Fin r) (Fin n) ℝ) :=
      {A : Matrix (Fin r) (Fin n) ℝ | b_δ ≤ (W k₀ * (U k₀ * (U k₀ - A)ᵀ)).trace}
    have hS_conv : Convex ℝ S_half := by
      rintro A₁ hA₁ A₂ hA₂ a b ha hb hab
      rw [Set.mem_ofPred_eq] at hA₁ hA₂ ⊢
      have hlin : U k₀ - (a • A₁ + b • A₂) = a • (U k₀ - A₁) + b • (U k₀ - A₂) := by
        calc U k₀ - (a • A₁ + b • A₂)
              = (a + b) • U k₀ - (a • A₁ + b • A₂) := by rw [hab, one_smul]
          _ = a • (U k₀ - A₁) + b • (U k₀ - A₂) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hlin, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul]
      nlinarith
    have hgen : {x i | (i : Fin L.length) (_ : i < j)} ⊆ S_half := by
      rintro _ ⟨i, hij, rfl⟩
      rw [Set.mem_ofPred_eq]
      have hnotC := List.Pairwise.rel_get_of_lt hL_pair hij
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotC
      rwa [trace_mul_coisometry_sub_eq hW_symm (hU.1 k₀) (hU.1 L[i.1]), ← coisometryDiffMat_def]
    have hy_mem : y ∈ S_half := convexHull_min hgen hS_conv hy
    rw [Set.mem_ofPred_eq] at hy_mem
    calc b_δ ≤ (W k₀ * (U k₀ * (U k₀ - y)ᵀ)).trace := hy_mem
      _ ≤ ‖U k₀ * (U k₀ - y)ᵀ‖ := trace_mul_le_opNorm_of_posSemidef (hW k₀).1 (hW k₀).2
      _ ≤ ‖U k₀ - y‖ := opNorm_coisometry_mul_transpose_le (hU.1 k₀) (U k₀ - y)
  have hpack_ge : (L.length : ℕ∞) ≤ convexPackingNumber (Set.range U) b_δ :=
    le_convexPackingNumber_of_isConvexlySeparated (fun t ↦ ⟨L[t.1], rfl⟩) hx_sep
  have hpack_lt : convexPackingNumber (Set.range U) b_δ < ⊤ :=
    convexPackingNumber_lt_top (Set.finite_range U).isBounded hb_pos
  have hL_le_toNat : L.length ≤ (convexPackingNumber (Set.range U) b_δ).toNat := by
    rw [← ENat.natCast_toNat hpack_lt.ne] at hpack_ge; exact ENat.natCast_le_natCast.mp hpack_ge
  have hexp_le_toNat : Real.exp ((3 / 4 : ℝ) * Real.log m - B_δ * (r : ℝ) ^ 2) ≤
      ((convexPackingNumber (Set.range U) b_δ).toNat : ℝ) :=
    hexp_lb.trans (hexp_sum.trans (hL_len.trans (by exact_mod_cast hL_le_toNat)))
  calc (3 / 4 : ℝ) * Real.log m - B_δ * (r : ℝ) ^ 2
      = Real.log (Real.exp ((3 / 4 : ℝ) * Real.log m - B_δ * (r : ℝ) ^ 2)) := (Real.log_exp _).symm
    _ ≤ Real.log ((convexPackingNumber (Set.range U) b_δ).toNat : ℝ) :=
          Real.log_le_log (Real.exp_pos _) hexp_le_toNat
end CoisometryPruning

/-! ### 4. Bounded-Operator Pruning via Coisometry Lift (Proposition 3.2) -/
section BoundedPruning

private def concatCols {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (F : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin (n + r)) ℝ :=
  Matrix.of fun i k ↦ Fin.addCases (fun j ↦ A i j) (fun l ↦ F i l) k

private lemma concatCols_mul_transpose {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (F : Matrix (Fin r) (Fin r) ℝ) : concatCols A F * (concatCols A F)ᵀ = A * Aᵀ + F * Fᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, concatCols,
    Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

private lemma concatCols_sub {r n : ℕ} (A₁ A₂ : Matrix (Fin r) (Fin n) ℝ)
    (F₁ F₂ : Matrix (Fin r) (Fin r) ℝ) :
    concatCols (A₁ - A₂) (F₁ - F₂) = concatCols A₁ F₁ - concatCols A₂ F₂ := by
  ext i k; refine Fin.addCases ?_ ?_ k <;> intro idx <;> simp [concatCols]

private lemma opNorm_concatCols_le {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix (Fin r) (Fin r) ℝ) : ‖concatCols B G‖ ≤ ‖B‖ + ‖G‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let v₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ v.ofLp (Fin.castAdd r j)
  let v₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun l ↦ v.ofLp (Fin.natAdd n l)
  have hv_split : (concatCols B G).toEuclideanLin v =
      B.toEuclideanLin v₁ + G.toEuclideanLin v₂ := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, concatCols, v₁, v₂, Fin.sum_univ_add]
  have hv_sq : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, v₁, v₂, Fin.sum_univ_add]
  have hv₁_le : ‖v₁‖ ≤ ‖v‖ := by nlinarith [sq_nonneg ‖v₂‖, norm_nonneg v₁, norm_nonneg v]
  have hv₂_le : ‖v₂‖ ≤ ‖v‖ := by nlinarith [sq_nonneg ‖v₁‖, norm_nonneg v₂, norm_nonneg v]
  change ‖(concatCols B G).toEuclideanLin v‖ ≤ (‖B‖ + ‖G‖) * ‖v‖
  rw [hv_split]
  calc ‖B.toEuclideanLin v₁ + G.toEuclideanLin v₂‖
      ≤ ‖B.toEuclideanLin v₁‖ + ‖G.toEuclideanLin v₂‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖v₁‖ + ‖G‖ * ‖v₂‖ := add_le_add (B.l2_opNorm_mulVec v₁) (G.l2_opNorm_mulVec v₂)
    _ ≤ ‖B‖ * ‖v‖ + ‖G‖ * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left hv₁_le (norm_nonneg B))
        (mul_le_mul_of_nonneg_left hv₂_le (norm_nonneg G))
    _ = (‖B‖ + ‖G‖) * ‖v‖ := by ring

private lemma opNorm_le_opNorm_concatCols {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix (Fin r) (Fin r) ℝ) : ‖B‖ ≤ ‖concatCols B G‖ ∧ ‖G‖ ≤ ‖concatCols B G‖ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₁ ↦ ?_
    let v : EuclideanSpace ℝ (Fin (n + r)) :=
      WithLp.toLp 2 fun k ↦ Fin.addCases (fun j ↦ v₁.ofLp j) (fun _ ↦ 0) k
    have hv_eq : (concatCols B G).toEuclideanLin v = B.toEuclideanLin v₁ := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, concatCols, v, Fin.sum_univ_add]
    have hv_norm : ‖v‖ = ‖v₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.real_norm_sq_eq, v, Fin.sum_univ_add])
    change ‖B.toEuclideanLin v₁‖ ≤ ‖concatCols B G‖ * ‖v₁‖
    rw [← hv_eq, ← hv_norm]; exact (concatCols B G).l2_opNorm_mulVec v
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₂ ↦ ?_
    let v : EuclideanSpace ℝ (Fin (n + r)) :=
      WithLp.toLp 2 fun k ↦ Fin.addCases (fun _ ↦ 0) (fun l ↦ v₂.ofLp l) k
    have hv_eq : (concatCols B G).toEuclideanLin v = G.toEuclideanLin v₂ := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, concatCols, v, Fin.sum_univ_add]
    have hv_norm : ‖v‖ = ‖v₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.real_norm_sq_eq, v, Fin.sum_univ_add])
    change ‖G.toEuclideanLin v₂‖ ≤ ‖concatCols B G‖ * ‖v₂‖
    rw [← hv_eq, ← hv_norm]; exact (concatCols B G).l2_opNorm_mulVec v

private lemma posSemidef_one_sub_mul_transpose_of_norm_le_one {r n : ℕ}
    {A : Matrix (Fin r) (Fin n) ℝ} (hA : ‖A‖ ≤ 1) : (1 - A * Aᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.one_apply, eq_comm, Matrix.mul_apply, mul_comm], fun x ↦ ?_⟩
  let xe : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
  have hAtr : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A, Matrix.l2_opNorm_conjTranspose]
  have hquad : star x ⬝ᵥ (1 - A * Aᵀ) *ᵥ x = ‖xe‖ ^ 2 - ‖Aᵀ.toEuclideanLin xe‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hof : (Aᵀ.toEuclideanLin xe).ofLp = Aᵀ *ᵥ x := rfl
    simp only [star_trivial, hof, xe, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    calc ∑ a : Fin r, ∑ b : Fin r, ∑ k : Fin n, x a * (A a k * A b k * x b)
        = ∑ a : Fin r, ∑ k : Fin n, ∑ b : Fin r, x a * (A a k * A b k * x b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin n, ∑ a : Fin r, ∑ b : Fin r, x a * (A a k * A b k * x b) := Finset.sum_comm
      _ = ∑ k : Fin n, ∑ b : Fin r, ∑ a : Fin r, x a * (A a k * A b k * x b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin n, ∑ b : Fin r, ∑ a : Fin r, (A a k * x a) * (A b k * x b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  have hle : ‖Aᵀ.toEuclideanLin xe‖ ≤ ‖xe‖ :=
    (Aᵀ.l2_opNorm_mulVec xe).trans ((mul_le_mul_of_nonneg_right (hAtr ▸ hA) (norm_nonneg xe)).trans
      (one_mul _).le)
  nlinarith [norm_nonneg (Aᵀ.toEuclideanLin xe), norm_nonneg xe]

private def symMatrixSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ) where
  carrier := {M : Matrix (Fin r) (Fin r) ℝ | Mᵀ = M}
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq] at hA hB ⊢; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {A} hA := by rw [Set.mem_ofPred_eq] at hA ⊢; rw [Matrix.transpose_smul, hA]

/-- **Bounded-operator pruning**:
for every `L ≥ 1`, there exist `c_L > 0` and `C_L > 0` such that for any `1 ≤ r`, `n`, `a > 0`,
and nonempty finite `a`-separated subset `E ⊆ ℝ^{r × n}` with `sup_{A ∈ E} ‖A‖ ≤ L a`, letting
`K = conv(E ∪ -E)`,
`log |E| ≤ C_L r^2 + C_L log P̂(K, c_L a)`. -/
theorem bounded_matrix_pruning {L : ℝ} (hL : 1 ≤ L) :
    ∃ c_L C_L : ℝ, 0 < c_L ∧ 0 < C_L ∧
      ∀ {r n : ℕ} (_hr : 1 ≤ r) {a : ℝ} (_ha : 0 < a)
        (E : Finset (Matrix (Fin r) (Fin n) ℝ)) (_hE_ne : 1 ≤ E.card)
        (_hE_sep : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖)
        (_hE_bnd : ∀ A ∈ E, ‖A‖ ≤ L * a),
        let K : Set (Matrix (Fin r) (Fin n) ℝ) :=
          convexHull ℝ ((E : Set (Matrix (Fin r) (Fin n) ℝ)) ∪
            -(E : Set (Matrix (Fin r) (Fin n) ℝ)))
        Real.log (E.card : ℝ) ≤
          C_L * (r : ℝ) ^ 2 +
            C_L * Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨b₀, C₀, hb₀_pos, hC₀_pos, hcoisom⟩ :=
    coisometry_pruning (inv_pos.mpr hL_pos) ((inv_le_one_of_one_le₀ hL).trans one_le_two)
  let c_L : ℝ := b₀ / (2 * L)
  let C_L : ℝ := (4 / 3 : ℝ) * (C₀ + Real.log (1 + 8 / b₀) + 1)
  have hcL_pos : 0 < c_L := by positivity
  have hlog_cov_nn : 0 ≤ Real.log (1 + 8 / b₀) :=
    Real.log_nonneg (by linarith [show 0 < 8 / b₀ by positivity])
  have hCL_pos : 0 < C_L := by dsimp [C_L]; linarith
  refine ⟨c_L, C_L, hcL_pos, hCL_pos, ?_⟩
  intro r n hr a ha E hE_ne hE_sep hE_bnd K
  have hLa_pos : 0 < L * a := mul_pos hL_pos ha
  let m : ℕ := E.card
  let e : Fin m ≃ E := E.equivFin.symm
  let A_raw : Fin m → Matrix (Fin r) (Fin n) ℝ := fun i ↦ (e i).1
  let A_norm : Fin m → Matrix (Fin r) (Fin n) ℝ := fun i ↦ (L * a)⁻¹ • A_raw i
  have hA_norm_le : ∀ i : Fin m, ‖A_norm i‖ ≤ 1 := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLa_pos.le)]
    exact (mul_le_mul_of_nonneg_left (hE_bnd _ (e i).2) (inv_nonneg.mpr hLa_pos.le)).trans_eq
      (inv_mul_cancel₀ hLa_pos.ne')
  let F_mat : Fin m → Matrix (Fin r) (Fin r) ℝ :=
    fun i ↦ CFC.sqrt (1 - A_norm i * (A_norm i)ᵀ)
  have hF_symm : ∀ i : Fin m, (F_mat i)ᵀ = F_mat i := fun i ↦ by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - A_norm i * (A_norm i)ᵀ))).1.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hF_sq : ∀ i : Fin m, F_mat i * (F_mat i)ᵀ = 1 - A_norm i * (A_norm i)ᵀ := fun i ↦
    (posSemidef_one_sub_mul_transpose_of_norm_le_one (hA_norm_le i)).sqrt_mul_transpose_sqrt
  let U : Fin m → Matrix (Fin r) (Fin (n + r)) ℝ := fun i ↦ concatCols (A_norm i) (F_mat i)
  have hU_sep : IsSeparatedCoisometryFamily L⁻¹ U := by
    rw [isSeparatedCoisometryFamily_iff]
    refine ⟨fun i ↦ by simp only [U, concatCols_mul_transpose, hF_sq i, add_sub_cancel],
      fun i j hij ↦ ?_⟩
    have hsep_raw : a ≤ ‖A_raw i - A_raw j‖ :=
      hE_sep _ (e i).2 _ (e j).2 fun h ↦ hij (e.injective (Subtype.ext h))
    calc L⁻¹ = (L * a)⁻¹ * a := by field_simp [hL_pos.ne', ha.ne']
      _ ≤ (L * a)⁻¹ * ‖A_raw i - A_raw j‖ :=
          mul_le_mul_of_nonneg_left hsep_raw (inv_nonneg.mpr hLa_pos.le)
      _ = ‖A_norm i - A_norm j‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLa_pos.le)]
      _ ≤ ‖U i - U j‖ := by
          have hsub : U i - U j = concatCols (A_norm i - A_norm j) (F_mat i - F_mat j) :=
            (concatCols_sub _ _ _ _).symm
          rw [hsub]; exact (opNorm_le_opNorm_concatCols _ _).1
  have hcoisom_bound := hcoisom hr hE_ne hU_sep
  let N : ℕ := (convexPackingNumber (Set.range U) b₀).toNat
  have hpack_U_lt : convexPackingNumber (Set.range U) b₀ < ⊤ :=
    convexPackingNumber_lt_top (Set.finite_range U).isBounded hb₀_pos
  obtain ⟨x, hx_range, hx_sep⟩ := exists_isConvexlySeparated_toNat hpack_U_lt
  choose idx hidx using hx_range
  let ε : ℝ≥0 := ⟨b₀ / 4, by positivity⟩
  have hε_ne : ε ≠ 0 := fun h ↦ by
    have h1 : (ε : ℝ) = 0 := congrArg NNReal.toReal h; change b₀ / 4 = 0 at h1; linarith
  obtain ⟨N_cov, _, hN_cover, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (x := (0 : symMatrixSubmodule r))
      (r := (1 : ℝ≥0)) hε_ne
      (Set.Subset.rfl : Metric.closedBall (0 : symMatrixSubmodule r) (1 : ℝ≥0) ⊆ _)
  let F_sub : Fin m → symMatrixSubmodule r := fun i ↦ ⟨F_mat i, hF_symm i⟩
  have hF_mem_ball :
      ∀ i : Fin m, F_sub i ∈ Metric.closedBall (0 : symMatrixSubmodule r) (1 : ℝ≥0) := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (opNorm_le_opNorm_concatCols (A_norm i) (F_mat i)).2.trans
      (norm_le_one_of_coisometry (hU_sep.1 i))
  choose c_of hc_of_mem hc_of_dist using fun i : Fin m ↦ hN_cover (hF_mem_ball i)
  have hN_cov_ne : N_cov.Nonempty := ⟨c_of ⟨0, hE_ne⟩, hc_of_mem ⟨0, hE_ne⟩⟩
  have hex_bin : ∃ c₀ ∈ N_cov,
      N ≤ N_cov.card * (Finset.univ.filter (fun t : Fin N ↦ c_of (idx t) = c₀)).card := by
    by_contra hall; push Not at hall
    have hsum_eq :
        ∑ c ∈ N_cov, (Finset.univ.filter (fun t : Fin N ↦ c_of (idx t) = c)).card = N := by
      rw [← Finset.card_biUnion]
      · have heq : N_cov.biUnion (fun c ↦ Finset.univ.filter (fun t : Fin N ↦ c_of (idx t) = c)) =
            Finset.univ := by
          ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact ⟨c_of (idx t), hc_of_mem (idx t), rfl⟩
        rw [heq, Finset.card_univ, Fintype.card_fin]
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun t _ ht₁ ht₂ ↦ hne (ht₁.symm.trans ht₂)
    have hlt :
        ∑ c ∈ N_cov, (Finset.univ.filter (fun t : Fin N ↦ c_of (idx t) = c)).card * N_cov.card <
          N_cov.card * N := by
      calc ∑ c ∈ N_cov, (Finset.univ.filter (fun t : Fin N ↦ c_of (idx t) = c)).card * N_cov.card
          < ∑ _ ∈ N_cov, N := Finset.sum_lt_sum_of_nonempty hN_cov_ne fun c hc ↦ by
              rw [mul_comm]; exact hall c hc
        _ = N_cov.card * N := by simp
    rw [← Finset.sum_mul, hsum_eq, mul_comm] at hlt; exact lt_irrefl _ hlt
  obtain ⟨c₀, _, hc₀_card⟩ := hex_bin
  let T : Finset (Fin N) := Finset.univ.filter (fun t : Fin N ↦ c_of (idx t) = c₀)
  let emb : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let f : Fin T.card → Fin N := fun k ↦ (emb k).1
  have hf_T : ∀ k : Fin T.card, c_of (idx (f k)) = c₀ := fun k ↦ by
    have hk := (emb k).2
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk
  have hU_sub_sep : IsConvexlySeparated b₀ (x ∘ f) :=
    hx_sep.comp_strictMono fun a b hab ↦ emb.strictMono hab
  let A_sub : Fin T.card → Matrix (Fin r) (Fin n) ℝ := fun k ↦ A_norm (idx (f k))
  have hA_sub_sep : IsConvexlySeparated (b₀ / 2) A_sub := by
    intro j _ y hy
    let S_hull : Set (Matrix (Fin r) (Fin n) ℝ) :=
      {B : Matrix (Fin r) (Fin n) ℝ | ∃ G : symMatrixSubmodule r, edist G c₀ ≤ ε ∧
        concatCols B G.1 ∈ convexHull ℝ {(x ∘ f) i | (i : Fin T.card) (_ : i < j)}}
    have hS_conv : Convex ℝ S_hull := by
      rintro B₁ ⟨G₁, hG₁_ed, hG₁_hull⟩ B₂ ⟨G₂, hG₂_ed, hG₂_hull⟩ u v hu hv huv
      refine ⟨u • G₁ + v • G₂, ?_, ?_⟩
      · have hm := (convex_closedBall c₀ (ε : ℝ))
          (Metric.mem_closedBall.mpr (edist_le_coe.mp hG₁_ed))
          (Metric.mem_closedBall.mpr (edist_le_coe.mp hG₂_ed)) hu hv huv
        exact edist_le_coe.mpr (Metric.mem_closedBall.mp hm)
      · have hcat : concatCols (u • B₁ + v • B₂) (u • G₁ + v • G₂).1 =
            u • concatCols B₁ G₁.1 + v • concatCols B₂ G₂.1 := by
          ext a b; refine Fin.addCases ?_ ?_ b <;> intro idx <;> simp [concatCols]
        rw [hcat]; exact (convex_convexHull ℝ _) hG₁_hull hG₂_hull hu hv huv
    have hgen : {A_sub i | (i : Fin T.card) (_ : i < j)} ⊆ S_hull := by
      rintro _ ⟨i, hij, rfl⟩
      refine ⟨F_sub (idx (f i)), ?_, subset_convexHull ℝ _ ⟨i, hij, (hidx (f i)).symm⟩⟩
      have hd := hc_of_dist (idx (f i)); rw [hf_T i, Set.mem_ofPred_eq] at hd; exact hd
    obtain ⟨G, hG_ed, hG_hull⟩ := convexHull_min hgen hS_conv hy
    have hU_dist : b₀ ≤ ‖x (f j) - concatCols y G.1‖ := hU_sub_sep j ‹1 ≤ j.1› _ hG_hull
    have hFj_ed : edist (F_sub (idx (f j))) c₀ ≤ ε := by
      have hd := hc_of_dist (idx (f j)); rw [hf_T j, Set.mem_ofPred_eq] at hd; exact hd
    have hFG_norm : ‖F_mat (idx (f j)) - G.1‖ ≤ b₀ / 2 := by
      have hdist_le : dist (F_sub (idx (f j))) G ≤ (ε : ℝ) + (ε : ℝ) :=
        (dist_triangle _ c₀ _).trans
          (add_le_add (edist_le_coe.mp hFj_ed) (dist_comm G c₀ ▸ edist_le_coe.mp hG_ed))
      rw [dist_eq_norm] at hdist_le
      change ‖F_mat (idx (f j)) - G.1‖ ≤ (ε : ℝ) + (ε : ℝ) at hdist_le
      have hε_val : (ε : ℝ) = b₀ / 4 := rfl
      linarith
    rw [← hidx (f j), ← concatCols_sub] at hU_dist
    linarith [opNorm_concatCols_le (A_sub j - y) (F_mat (idx (f j)) - G.1)]
  let y_final : Fin T.card → Matrix (Fin r) (Fin n) ℝ := fun k ↦ (L * a) • A_sub k
  have hy_mem_K : ∀ k : Fin T.card, y_final k ∈ K := fun k ↦ by
    have heq : y_final k = A_raw (idx (f k)) := by
      dsimp [y_final, A_sub, A_norm]; rw [smul_smul, mul_inv_cancel₀ hLa_pos.ne', one_smul]
    rw [heq]; exact subset_convexHull ℝ _ (Set.mem_union_left _ (e (idx (f k))).2)
  have hy_sep : IsConvexlySeparated (c_L * a) y_final := by
    have hsm := hA_sub_sep.smul (L * a); rw [abs_of_pos hLa_pos] at hsm
    refine hsm.anti ?_; dsimp [c_L]
    have hL_sq : 1 ≤ L ^ 2 := by nlinarith
    calc b₀ / (2 * L) * a = (b₀ / (2 * L) * a) * 1 := by ring
      _ ≤ (b₀ / (2 * L) * a) * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq (by positivity)
      _ = L * a * (b₀ / 2) := by field_simp [hL_pos.ne']
  have hT_pack : (T.card : ℕ∞) ≤ convexPackingNumber K (c_L * a) :=
    le_convexPackingNumber_of_isConvexlySeparated hy_mem_K hy_sep
  have hK_lt : convexPackingNumber K (c_L * a) < ⊤ :=
    convexPackingNumber_lt_top
      (isBounded_convexHull.mpr (E.finite_toSet.union E.finite_toSet.neg).isBounded)
      (mul_pos hcL_pos ha)
  have hT_le_toNat : T.card ≤ (convexPackingNumber K (c_L * a)).toNat := by
    rw [← ENat.natCast_toNat hK_lt.ne] at hT_pack; exact ENat.natCast_le_natCast.mp hT_pack
  have hN_pos : 1 ≤ N := by
    have _ : Nonempty (Fin m) := ⟨⟨0, hE_ne⟩⟩
    have h1 : (1 : ℕ∞) ≤ convexPackingNumber (Set.range U) b₀ :=
      one_le_convexPackingNumber (Set.range_nonempty U) b₀
    rw [← ENat.natCast_toNat hpack_U_lt.ne] at h1; exact ENat.natCast_le_natCast.mp h1
  have hT_pos : 1 ≤ T.card := by
    by_contra hT0; have hT_eq0 : T.card = 0 := by omega
    rw [hT_eq0, mul_zero] at hc₀_card; omega
  have hfinrank_le : Module.finrank ℝ (symMatrixSubmodule r) ≤ r ^ 2 :=
    (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_matrix, sq])
  have hN_cov_bound : (N_cov.card : ℝ) ≤ (1 + 8 / b₀) ^ (r ^ 2) := by
    have h1 : (1 + 2 * ((1 : ℝ≥0) : ℝ) / (ε : ℝ)) = 1 + 8 / b₀ := by
      rw [NNReal.coe_one]; change 1 + 2 * 1 / (b₀ / 4) = 1 + 8 / b₀; field_simp [hb₀_pos.ne']; ring
    exact (hN_card.trans ((by rw [h1]) : _ ≤ (1 + 8 / b₀) ^ Module.finrank ℝ _)).trans
      (pow_le_pow_right₀ (by linarith [show 0 < 8 / b₀ by positivity]) hfinrank_le)
  have hN_le_prod : (N : ℝ) ≤ (1 + 8 / b₀) ^ (r ^ 2) *
      ((convexPackingNumber K (c_L * a)).toNat : ℝ) :=
    (by exact_mod_cast hc₀_card : (N : ℝ) ≤ (N_cov.card : ℝ) * (T.card : ℝ)).trans
      (mul_le_mul hN_cov_bound (by exact_mod_cast hT_le_toNat) (Nat.cast_nonneg _) (by positivity))
  have hT_real_pos : (0 : ℝ) < (convexPackingNumber K (c_L * a)).toNat := by
    exact_mod_cast (lt_of_lt_of_le hT_pos hT_le_toNat)
  have hlog_N : Real.log (N : ℝ) ≤ (r : ℝ) ^ 2 * Real.log (1 + 8 / b₀) +
      Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) :=
    (Real.log_le_log (by exact_mod_cast hN_pos) hN_le_prod).trans_eq (by
      rw [Real.log_mul (pow_pos (by positivity) _).ne' hT_real_pos.ne', Real.log_pow, Nat.cast_pow])
  have hlog_pack_nonneg : 0 ≤ Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans hT_pos hT_le_toNat))
  have hstep : (3 / 4 : ℝ) * Real.log (E.card : ℝ) ≤ (C₀ + Real.log (1 + 8 / b₀)) * (r : ℝ) ^ 2 +
      Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) := by
    dsimp only [m, N] at hcoisom_bound hlog_N; linarith
  have h43_C : (4 / 3 : ℝ) * (C₀ + Real.log (1 + 8 / b₀)) ≤ C_L := by dsimp only [C_L]; linarith
  calc Real.log (E.card : ℝ) = (4 / 3 : ℝ) * ((3 / 4 : ℝ) * Real.log (E.card : ℝ)) := by ring
    _ ≤ (4 / 3 : ℝ) * ((C₀ + Real.log (1 + 8 / b₀)) * (r : ℝ) ^ 2 +
          Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ ≤ C_L * (r : ℝ) ^ 2 + C_L * Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right h43_C (sq_nonneg (r : ℝ)),
          mul_le_mul_of_nonneg_right (show (4 / 3 : ℝ) ≤ C_L by dsimp [C_L]; linarith)
            hlog_pack_nonneg]
end BoundedPruning
end Papers.arxiv_2609_23558
