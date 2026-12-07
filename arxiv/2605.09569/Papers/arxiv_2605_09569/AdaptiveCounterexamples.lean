module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_09569.AdaptiveConstituents
public import Papers.arxiv_2605_09569.AdaptiveMaxTrunc
public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.TruncatedChiSq
public import Papers.arxiv_2605_09569.UpperBoundTests

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Genuine-Carrier Counterexamples for Adaptive Test Statements in Appendix B.6

Constructs compiling genuine-carrier counterexamples (`lem_ub_ada_max_shape_counterexample`,
`not_lem_ub_ada_max_literal`, and `lem_ub_ada_linear_literal_S2_counterexample_three`) on the
paper's canonical matrix-normal model (`Matrix`, `obsLaw`, `submatrixClass`, `testRisk`,
`adaMaxTruncChiSqTest₁`, `adaTruncChiSqTest₁Literal`) documenting two statement discrepancies in
Appendix B.6 of `arXiv:2605.09569v2`:

1. Lemma 17 (`\label{lem_ub_ada_max}`, lines 2206–2213 of `arXiv:2605.09569v2`) does not hold under
   the literal additive shape hypothesis $s_2^* + \log \log d_1 \ge C' \log \log d_2$.
2. Lemma 16 (`\label{lem_ub_ada_linear}`, lines 2138–2149 of `arXiv:2605.09569v2`) restricts
   $S_2 = \{s_2 : c s_2^2 \le d_2, s_2 \ge 3\}$, leaving $\Omega_2$ empty even when
   $d_1, d_2 \ge 8$, $s_1^*, s_2^* \ge 3$, and $d_1 / s_1^*, d_2 / s_2^* \ge e$.

## Mathematical overview

Fix $\alpha = 1 / 10 \in (0, 1)$, $c = 1 / 20 > 0$, $C' = 1 > 0$, $d_1 = 9$, and $s_1 = 3$. For
any constant $C_\mu > 0$, set $\mu = \sqrt{10 C_\mu}$ and let $s_2 = (2^m)^7 = 2^{7m}$,
$d_2 = 4 s_2^2 = 4 \cdot 2^{14m}$ for large $m \in \mathbb{N}$. Then:
1. All standing and local hypotheses of Lemma 17 hold jointly ($d_1, d_2 \ge 8$, $s_1, s_2 \ge 3$,
   $d_1 / s_1 \ge e$, $d_2 / s_2 \ge e$, $(s_1, s_2) \in \Omega$, both literal additive shape
   inequalities $1 \cdot \log \log d_2 \le s_2 + \log \log d_1$ and
   $1 \cdot \log \log d_1 \le s_1 + \log \log d_2$, and the Lemma 17 separation bound on $\mu^2$).
2. However, the Lemma 17 rate stays $O(1)$ while every candidate $(p_1, p_2) \in \bar{\Omega}$ has
   $\tau(p_1, p_2)^2 \asymp \log m \to \infty$. Coupling $Y = E + X$ ($E \sim \mathbb{P}_0$), the
   noise columns outside $S_2$ cancel identically, the pure-noise event $\{T(E) \ge u_{1/2}\}$ has
   probability at most $1 / 3$, and the $s_2$-column shift difference is negligible relative to
   $u_{1/10}(p_1, p_2) - u_{1/2}(p_1, p_2)$ across all grid points, yielding
   $\mathcal{R}(\Delta^{\mathrm{ada}}_{\mathrm{max-trunc}-\chi^2}) \ge 1 / 2 > 1 / 10$.

## Main declarations

* `lem_ub_ada_max_shape_counterexample`: for every $C_\mu > 0$, exhibits $(d_1, d_2, s_1, s_2, \mu)$
  satisfying all literal hypotheses of Lemma 17 at $\alpha = 1 / 10$, $c = 1 / 20$, $C' = 1$ for
  which `testRisk s₁ s₂ d₁ d₂ μ (adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂) ≥ 1 / 2`.
* `not_lem_ub_ada_max_literal`: direct negation of the literal quantified statement of Lemma 17.
* `lem_ub_ada_linear_literal_S2_counterexample_three`: exhibits $d_1 = d_2 = 16$, $s_1 = s_2 = 3$,
  $c = 16 / 9$ satisfying $d_i \ge 8$, $s_i \ge 3$, $d_i / s_i \ge e$, and $d_2 / s_2^2 \ge c$ for
  which `adaTruncChiSqGridLiteral (16 / 9) 16 = ∅` and the testing risk equals $1$.

## Source correspondence

* Appendix B.6.2, Lemma 16 (`\label{lem_ub_ada_linear}`, lines 2138–2149 of `arXiv:2605.09569v2`).
* Appendix B.6.3, Lemma 17 (`\label{lem_ub_ada_max}`, lines 2206–2252 of `arXiv:2605.09569v2`).
* Section 3.1, Proposition 2 (`\label{prop_ada_ub}`, lines 450–455 of `arXiv:2605.09569v2`).

## Formalization Notes

Provides the compiling genuine-carrier counterexamples accompanying the sharp repairs in
`AdaptiveConstituents.lean` (`lem_ub_ada_linear`), `AdaptiveMaxTrunc.lean` (`lem_ub_ada_max`), and
`AdaptiveTests.lean` (`prop_ada_ub`). See `Papers/arxiv_2605_09569/README.md`.
-/

public section

namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

section Lemma17Counterexample

private lemma map_add_obsLaw_zero {d₁ d₂ : ℕ} (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).map (fun E ↦ E + X) = obsLaw X := by
  have h := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
    (0 : Matrix (Fin d₁) (Fin d₂) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
    (1 : Matrix (Fin d₁) (Fin d₁) ℝ) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) X
  simpa only [obsLaw_def, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, zero_add,
    Matrix.transpose_one] using h

private lemma obsLaw_real_eq_zero_add {d₁ d₂ : ℕ} (X : Matrix (Fin d₁) (Fin d₂) ℝ)
    {S : Set (Matrix (Fin d₁) (Fin d₂) ℝ)} (hS : MeasurableSet S) :
    (obsLaw X).real S = (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {E | E + X ∈ S} := by
  rw [← map_add_obsLaw_zero X, map_measureReal_apply (measurable_add_const X) hS]
  rfl

private lemma submatrixColMean_add {d₁ d₂ : ℕ} (J₁ : Finset (Fin d₁)) (j : Fin d₂)
    (E X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    submatrixColMean J₁ j (E + X) = submatrixColMean J₁ j E + submatrixColMean J₁ j X := by
  simp only [submatrixColMean_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

private lemma submatrixColMean_constSubmatrix_of_notMem {d₁ d₂ : ℕ} (J₁ S₁ : Finset (Fin d₁))
    {S₂ : Finset (Fin d₂)} {j : Fin d₂} (hj : j ∉ S₂) (μ : ℝ) :
    submatrixColMean J₁ j (constSubmatrix S₁ S₂ μ) = 0 := by
  simp [submatrixColMean_apply, constSubmatrix_apply, hj]

private lemma abs_submatrixColMean_constSubmatrix_le {d₁ d₂ : ℕ} {J₁ : Finset (Fin d₁)}
    (hJ₁ : J₁.Nonempty) (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) {μ : ℝ} (hμ : 0 ≤ μ)
    (j : Fin d₂) :
    |submatrixColMean J₁ j (constSubmatrix S₁ S₂ μ)| ≤ (d₁ : ℝ) * μ := by
  have hcard1 : (1 : ℝ) ≤ J₁.card := by exact_mod_cast hJ₁.card_pos
  have hcard_d : (J₁.card : ℝ) ≤ d₁ := by
    exact_mod_cast (Finset.card_le_univ J₁).trans_eq (Fintype.card_fin d₁)
  have hinv_le : (√(J₁.card : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ ((Real.le_sqrt' zero_lt_one).mpr (by linarith only [hcard1]))
  have hsum_nn : 0 ≤ ∑ i ∈ J₁, constSubmatrix S₁ S₂ μ i j :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [constSubmatrix_apply]; split_ifs <;> linarith only [hμ]
  have hsum_le : ∑ i ∈ J₁, constSubmatrix S₁ S₂ μ i j ≤ (d₁ : ℝ) * μ := by
    calc ∑ i ∈ J₁, constSubmatrix S₁ S₂ μ i j
        ≤ ∑ _i ∈ J₁, μ := Finset.sum_le_sum fun i _ ↦ by
          rw [constSubmatrix_apply]; split_ifs <;> linarith only [hμ]
      _ = (J₁.card : ℝ) * μ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d₁ : ℝ) * μ := mul_le_mul_of_nonneg_right hcard_d hμ
  have hval_nn : 0 ≤ submatrixColMean J₁ j (constSubmatrix S₁ S₂ μ) := by
    rw [submatrixColMean_apply]; positivity
  rw [abs_of_nonneg hval_nn, submatrixColMean_apply]
  calc (√(J₁.card : ℝ))⁻¹ * ∑ i ∈ J₁, constSubmatrix S₁ S₂ μ i j
      ≤ 1 * ((d₁ : ℝ) * μ) := mul_le_mul hinv_le hsum_le hsum_nn zero_le_one
    _ = (d₁ : ℝ) * μ := one_mul _

private lemma sum_truncSqTerm_add_constSubmatrix {d₁ d₂ : ℕ} (J₁ S₁ : Finset (Fin d₁))
    (S₂ : Finset (Fin d₂)) (μ τ : ℝ) (E : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) =
      (∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j E)) +
        ((∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) -
          ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)) := by
  classical
  let X := constSubmatrix S₁ S₂ μ
  rw [← Finset.sum_add_sum_compl S₂ (f := fun j ↦ truncSqTerm τ (submatrixColMean J₁ j (E + X))),
    ← Finset.sum_add_sum_compl S₂ (f := fun j ↦ truncSqTerm τ (submatrixColMean J₁ j E))]
  have hcompl : (∑ j ∈ S₂ᶜ, truncSqTerm τ (submatrixColMean J₁ j (E + X))) =
      ∑ j ∈ S₂ᶜ, truncSqTerm τ (submatrixColMean J₁ j E) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ∉ S₂ := Finset.mem_compl.mp hj
    rw [submatrixColMean_add, submatrixColMean_constSubmatrix_of_notMem J₁ S₁ hj' μ, add_zero]
  rw [hcompl]; ring

private lemma integral_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  have hboth : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      obtain ⟨ht_i, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have ha_i := hf a (Finset.mem_cons_self a t)
      have hfn : (fun ω ↦ ∑ i ∈ Finset.cons a t hat, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω := by
        ext ω; simp
      refine ⟨hfn ▸ ha_i.add ht_i, ?_⟩
      simp_rw [Finset.sum_cons]
      rw [integral_add ha_i ht_i, ht_eq]
  exact hboth.2

/-- Sub-threshold Chebyshev bound on the signal-support difference
$S_X(E) - S_0(E)$ under `obsLaw 0`. -/
private lemma prob_sub_sum_truncSqTerm_ge_le {d₁ d₂ : ℕ} {J₁ : Finset (Fin d₁)}
    (hJ₁ : J₁.Nonempty) (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) {μ τ g : ℝ}
    (hμ : 0 ≤ μ) (hτ : 1 ≤ τ) (hmτ : 16 * ((d₁ : ℝ) * μ) ≤ τ) (hg : 0 < g)
    (hmean_le : 74 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {E | g ≤ (∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) -
        ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)} ≤
      2304 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 := by
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  let X := constSubmatrix S₁ S₂ μ
  let Z : Fin d₂ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun j E ↦ submatrixColMean J₁ j E
  let m : Fin d₂ → ℝ := fun j ↦ submatrixColMean J₁ j X
  let W : Fin d₂ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
    fun j E ↦ submatrixColMean J₁ j (E + X)
  have hZ_law : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P₀ := fun j ↦ by
    simpa only [Z, P₀, submatrixColMean_zero] using hasLaw_submatrixColMean 0 hJ₁ j
  have hZ_indep : iIndepFun Z P₀ := iIndepFun_submatrixColMean 0 J₁
  have hW_eq : ∀ j, W j = (fun x ↦ x + m j) ∘ Z j := fun j ↦ by
    ext E; exact submatrixColMean_add J₁ j E X
  have hW_law : ∀ j, HasLaw (W j) (gaussianReal (m j) 1) P₀ := fun j ↦ by
    have hX_law := hasLaw_submatrixColMean X hJ₁ j
    refine { aemeasurable := (hW_eq j) ▸ (hZ_law j).aemeasurable.add_const (m j), map_eq := ?_ }
    have hmap : P₀.map (W j) = (obsLaw X).map (submatrixColMean J₁ j) := by
      rw [← map_add_obsLaw_zero X,
        Measure.map_map (measurable_submatrixColMean J₁ j) (measurable_add_const X)]
      rfl
    exact hmap.trans hX_law.map_eq
  have hW_indep : iIndepFun W P₀ := by
    have hc := hZ_indep.comp (fun j x ↦ x + m j) (fun _ ↦ by fun_prop)
    simpa only [← hW_eq] using hc
  have hm_abs : ∀ j, 16 * |m j| ≤ τ := fun j ↦
    (mul_le_mul_of_nonneg_left (abs_submatrixColMean_constSubmatrix_le hJ₁ S₁ S₂ hμ j)
      (by norm_num)).trans hmτ
  let S₀ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun E ↦ ∑ j ∈ S₂, truncSqTerm τ (Z j E)
  let S₁_X : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun E ↦ ∑ j ∈ S₂, truncSqTerm τ (W j E)
  have hS₀_mem : MemLp S₀ 2 P₀ :=
    memLp_finsetSum S₂ fun j _ ↦ memLp_truncSqTerm (hZ_law j) τ
  have hS₁_mem : MemLp S₁_X 2 P₀ :=
    memLp_finsetSum S₂ fun j _ ↦ memLp_truncSqTerm (hW_law j) τ
  have hE₀ : P₀[S₀] = 0 := by
    dsimp [S₀]
    rw [integral_finset_sum_eq S₂ fun j _ ↦ integrable_truncSqTerm (hZ_law j) τ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ((hZ_law j).integral_comp (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable).trans
      (integral_truncSqTerm_gaussianReal_zero τ)
  have hE₁ : P₀[S₁_X] ≤ g / 2 := by
    dsimp [S₁_X]
    rw [integral_finset_sum_eq S₂ fun j _ ↦ integrable_truncSqTerm (hW_law j) τ]
    refine (Finset.sum_le_sum fun j _ ↦
      integral_truncSqTerm_le_of_abs_le (hW_law j) hτ (hm_abs j)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hmean_le]
  have hV₀ : variance S₀ P₀ ≤ 72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) := by
    have heq : S₀ = ∑ j ∈ S₂, fun E ↦ truncSqTerm τ (Z j E) := by ext E; simp [S₀]
    have hind := hZ_indep.comp (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
    rw [heq, IndepFun.variance_sum (fun j _ ↦ memLp_truncSqTerm (hZ_law j) τ)
      (fun _ _ _ _ hij ↦ hind.indepFun hij)]
    refine (Finset.sum_le_sum fun j _ ↦
      variance_truncSqTerm_le_of_abs_le (hZ_law j) hτ (by simp; linarith only [hτ])).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hV₁ : variance S₁_X P₀ ≤ 72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) := by
    have heq : S₁_X = ∑ j ∈ S₂, fun E ↦ truncSqTerm τ (W j E) := by ext E; simp [S₁_X]
    have hind := hW_indep.comp (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
    rw [heq, IndepFun.variance_sum (fun j _ ↦ memLp_truncSqTerm (hW_law j) τ)
      (fun _ _ _ _ hij ↦ hind.indepFun hij)]
    refine (Finset.sum_le_sum fun j _ ↦
      variance_truncSqTerm_le_of_abs_le (hW_law j) hτ (hm_abs j)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  let A₁ : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {E | g / 4 ≤ |S₁_X E - P₀[S₁_X]|}
  let A₀ : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {E | g / 4 ≤ |S₀ E - P₀[S₀]|}
  have hsub : {E | g ≤ S₁_X E - S₀ E} ⊆ A₁ ∪ A₀ := by
    intro E hE
    simp only [Set.mem_ofPred_eq, Set.mem_union, A₁, A₀] at hE ⊢
    by_contra hnot; push Not at hnot
    have h1 : S₁_X E - P₀[S₁_X] < g / 4 := (le_abs_self _).trans_lt hnot.1
    have h0 : P₀[S₀] - S₀ E < g / 4 :=
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans_lt hnot.2
    linarith only [hE, hE₀, hE₁, h1, h0]
  have hg4 : 0 < g / 4 := by positivity
  have hc₁ : P₀.real A₁ ≤ variance S₁_X P₀ / (g / 4) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hS₁_mem hg4)
  have hc₀ : P₀.real A₀ ≤ variance S₀ P₀ / (g / 4) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hS₀_mem hg4)
  refine (measureReal_mono hsub).trans ((measureReal_union_le A₁ A₀).trans ?_)
  calc P₀.real A₁ + P₀.real A₀
      ≤ variance S₁_X P₀ / (g / 4) ^ 2 + variance S₀ P₀ / (g / 4) ^ 2 := add_le_add hc₁ hc₀
    _ ≤ 72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / (g / 4) ^ 2 +
          72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / (g / 4) ^ 2 := by gcongr
    _ = 2304 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 := by
        field_simp [hg.ne']; ring

private lemma choose_nine_le_126 {p : ℕ} (hp : p ≤ 9) : Nat.choose 9 p ≤ 126 := by
  interval_cases p <;> decide

private lemma log_choose_nine_le_five {p : ℕ} (hp : p ≤ 9) :
    Real.log (Nat.choose 9 p : ℝ) ≤ 5 := by
  rcases Nat.eq_zero_or_pos (Nat.choose 9 p) with h0 | hpos
  · simp [h0]
  have h126 : (Nat.choose 9 p : ℝ) ≤ 126 := by exact_mod_cast choose_nine_le_126 hp
  have he5 : (126 : ℝ) ≤ Real.exp 5 := by
    have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp5 : (126 : ℝ) ≤ (2.71 : ℝ) ^ 5 := by norm_num
    have hexp5 : (2.71 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) he1.le 5
    exact hp5.trans (hexp5.trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
  simpa using Real.log_le_log (Nat.cast_pos.mpr hpos) (h126.trans he5)

private lemma c_inv_log_twenty_bounds :
    20 ≤ max (Real.log (1 + 1 / 20 : ℝ))⁻¹ 2 ∧
      max (Real.log (1 + 1 / 20 : ℝ))⁻¹ 2 ≤ 21 := by
  have hlog_pos : 0 < Real.log (1 + 1 / 20 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ub : Real.log (1 + 1 / 20 : ℝ) ≤ 1 / 20 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 20)]
  have hlog_lb : (1 / 21 : ℝ) ≤ Real.log (1 + 1 / 20 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 21)
    have hneg : Real.log (20 / 21 : ℝ) = -Real.log (1 + 1 / 20 : ℝ) := by
      rw [show (1 + 1 / 20 : ℝ) = (20 / 21 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith only [hsub, hneg]
  have h20 : (20 : ℝ) ≤ (Real.log (1 + 1 / 20 : ℝ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hlog_pos]; simpa only [one_div] using hlog_ub
  have h21 : (Real.log (1 + 1 / 20 : ℝ))⁻¹ ≤ 21 := by
    rw [inv_le_comm₀ hlog_pos (by norm_num)]; simpa only [one_div] using hlog_lb
  exact ⟨h20.trans (le_max_left _ _), max_le h21 (by norm_num)⟩

private lemma six_hundred_million_mul_le_two_pow {m : ℕ} (hm : 40 ≤ m) :
    600000000 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 600000000 * (k + 1) ≤ 2 * (600000000 * k) := by omega
    rw [pow_succ, mul_comm (2 ^ k) 2]
    exact h1.trans (Nat.mul_le_mul_left 2 ih)

/-- **Genuine-carrier counterexample to the literal additive shape hypothesis**:
at $\alpha = 1 / 10$, $c = 1 / 20$, and $C' = 1$, for **every** $C_\mu > 0$, there exist
dimensions $d_1, d_2 \ge 8$, sparsities $3 \le s_1 \le d_1$, $3 \le s_2 \le d_2$, and signal
strength $\mu > 0$ satisfying $d_1 / s_1 \ge e$, $d_2 / s_2 \ge e$,
$c \le (d_2 / s_2^2) \log \binom{d_1}{s_1}$, both literal additive shape conditions
$C' \log \log d_2 \le s_2 + \log \log d_1$ and $C' \log \log d_1 \le s_1 + \log \log d_2$, and
$C_\mu (s_1^{-1} \log(1 + (d_2 / s_2^2) \log \binom{d_1}{s_1}) + (s_2 s_1)^{-1}
\log \binom{d_1}{s_1}) \le \mu^2$, yet `adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂` has
worst-case risk at least $1 / 2 > 1 / 10$. -/
theorem lem_ub_ada_max_shape_counterexample (C_μ : ℝ) (hCμ : 0 < C_μ) :
    ∃ (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ),
      8 ≤ d₁ ∧ 8 ≤ d₂ ∧ 3 ≤ s₁ ∧ s₁ ≤ d₁ ∧ 3 ≤ s₂ ∧ s₂ ≤ d₂ ∧ 0 < μ ∧
      Real.exp 1 ≤ (d₁ : ℝ) / s₁ ∧ Real.exp 1 ≤ (d₂ : ℝ) / s₂ ∧
      (1 / 20 : ℝ) ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ) ∧
      (1 : ℝ) * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) ∧
      (1 : ℝ) * Real.log (Real.log d₁) ≤ (s₁ : ℝ) + Real.log (Real.log d₂) ∧
      C_μ * ((s₁ : ℝ)⁻¹ *
          Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
        ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ)) ≤ μ ^ 2 ∧
      (1 / 2 : ℝ) ≤ testRisk s₁ s₂ d₁ d₂ μ (adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂) := by
  classical
  let μ : ℝ := √(10 * C_μ)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμ_sq : μ ^ 2 = 10 * C_μ := Real.sq_sqrt (by positivity)
  let M₀ : ℝ := max 300 (Real.exp ((144 * μ) ^ 2))
  have hM₀_300 : 300 ≤ M₀ := le_max_left _ _
  have hM₀_exp : Real.exp ((144 * μ) ^ 2) ≤ M₀ := le_max_right _ _
  let m : ℕ := max 40 (Nat.ceil (Real.exp (100 * M₀)) + 1)
  have hm_40 : 40 ≤ m := le_max_left _ _
  have hm_exp : Real.exp (100 * M₀) ≤ (m : ℝ) := by
    have h1 : Real.exp (100 * M₀) ≤ (Nat.ceil (Real.exp (100 * M₀)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (100 * M₀)) : ℝ) ≤ m := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right 40 _)
    exact h1.trans h2
  let d₁ : ℕ := 9
  let s₁ : ℕ := 3
  let B_nat : ℕ := 2 ^ m
  let s₂ : ℕ := B_nat ^ 7
  let d₂ : ℕ := 4 * s₂ ^ 2
  have hs₂_eq_pow : s₂ = 2 ^ (7 * m) := by dsimp [s₂, B_nat]; rw [← pow_mul, mul_comm]
  have hd₂_eq_pow : d₂ = 2 ^ (14 * m + 2) := by
    rw [show d₂ = 2 ^ 2 * s₂ ^ 2 by rfl, hs₂_eq_pow, ← pow_mul, ← pow_add]
    congr 1; omega
  have hs₂_ge3 : 3 ≤ s₂ := by
    rw [hs₂_eq_pow]
    exact (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs₂_le_d₂ : s₂ ≤ d₂ := by
    dsimp [d₂]; nlinarith [hs₂_ge3]
  have hd₂_ge8 : 8 ≤ d₂ := by
    dsimp [d₂]; nlinarith [hs₂_ge3]
  have he_lt3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hd₁_div_e : Real.exp 1 ≤ (d₁ : ℝ) / s₁ := by
    dsimp [d₁, s₁]; norm_num; exact he_lt3
  have hd₂_div_e : Real.exp 1 ≤ (d₂ : ℝ) / s₂ := by
    have hs₂p : (0 : ℝ) < s₂ := by positivity
    have h4 : (4 : ℝ) ≤ (d₂ : ℝ) / s₂ := by
      rw [le_div_iff₀ hs₂p]
      have : 4 * s₂ ≤ d₂ := by dsimp [d₂]; nlinarith [hs₂_ge3]
      exact_mod_cast this
    exact he_lt3.trans (by linarith only [h4])
  have hd₂_s₂_sq : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 = 4 := by
    have hs₂p : (s₂ : ℝ) ≠ 0 := by positivity
    push_cast [d₂]; field_simp [hs₂p]
  have hch_9_3 : Nat.choose d₁ s₁ = 84 := by decide
  have hlog84_ge1 : 1 ≤ Real.log (Nat.choose d₁ s₁ : ℝ) := by
    rw [hch_9_3]
    have h : Real.exp 1 ≤ (84 : ℝ) := he_lt3.trans (by norm_num)
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hlog84_le5 : Real.log (Nat.choose d₁ s₁ : ℝ) ≤ 5 := log_choose_nine_le_five (by norm_num)
  have h_omega : (1 / 20 : ℝ) ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ) := by
    rw [hd₂_s₂_sq]; linarith only [hlog84_ge1]
  have hlog_d₂_pos : 1 ≤ Real.log (d₂ : ℝ) := by
    have h : Real.exp 1 ≤ (d₂ : ℝ) := he_lt3.trans (by exact_mod_cast (by omega : 3 ≤ d₂))
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hlog_d₁_pos : 1 ≤ Real.log (d₁ : ℝ) := by
    have h : Real.exp 1 ≤ (d₁ : ℝ) := he_lt3.trans (by norm_num)
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hshape12 : (1 : ℝ) * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hlog_d₂_ub : Real.log (d₂ : ℝ) ≤ (14 * m + 2 : ℕ) := by
      rw [hd₂_eq_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
    have hll_d₂ : Real.log (Real.log (d₂ : ℝ)) ≤ (14 * m + 2 : ℕ) :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlog_d₂_pos)).trans
        (by linarith only [hlog_d₂_ub])
    have h_nat : 14 * m + 2 ≤ s₂ := by
      rw [hs₂_eq_pow]
      have h1 : 14 * m + 2 ≤ 600000000 * m := by omega
      exact h1.trans ((six_hundred_million_mul_le_two_pow hm_40).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hs₂_ub : ((14 * m + 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast h_nat
    have hll_d₁_nn : 0 ≤ Real.log (Real.log (d₁ : ℝ)) := Real.log_nonneg hlog_d₁_pos
    linarith only [hll_d₂, hs₂_ub, hll_d₁_nn]
  have hshape21 : (1 : ℝ) * Real.log (Real.log d₁) ≤ (s₁ : ℝ) + Real.log (Real.log d₂) := by
    have hd₁_le_e3 : (d₁ : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp3 : (d₁ : ℝ) ≤ (2.71 : ℝ) ^ 3 := by dsimp [d₁]; norm_num
      exact hp3.trans ((pow_le_pow_left₀ (by norm_num) he1.le 3).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num))
    have hlog_d₁_le3 : Real.log (d₁ : ℝ) ≤ 3 := by
      simpa using Real.log_le_log (by dsimp [d₁]; positivity) hd₁_le_e3
    have hll_d₁ : Real.log (Real.log (d₁ : ℝ)) ≤ 3 :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlog_d₁_pos)).trans
        (by linarith only [hlog_d₁_le3])
    have hll_d₂_nn : 0 ≤ Real.log (Real.log (d₂ : ℝ)) := Real.log_nonneg hlog_d₂_pos
    have hs₁_eq : (s₁ : ℝ) = 3 := by norm_num [s₁]
    linarith only [hll_d₁, hll_d₂_nn, hs₁_eq]
  have hrate_le10 : (s₁ : ℝ)⁻¹ *
      Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
      ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ) ≤ 10 := by
    rw [hd₂_s₂_sq]
    have h21_e4 : (1 + 4 * Real.log (d₁.choose s₁ : ℝ)) ≤ Real.exp 4 := by
      have h21 : 1 + 4 * Real.log (d₁.choose s₁ : ℝ) ≤ 21 := by linarith only [hlog84_le5]
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4 : (21 : ℝ) ≤ Real.exp 4 :=
        (by norm_num : (21 : ℝ) ≤ (2.71 : ℝ) ^ 4).trans
          ((pow_le_pow_left₀ (by norm_num) he1.le 4).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      exact h21.trans he4
    have hlog_1 : Real.log (1 + 4 * Real.log (d₁.choose s₁ : ℝ)) ≤ 4 := by
      simpa using Real.log_le_log (by linarith only [hlog84_ge1]) h21_e4
    have hinv_le : ((s₂ : ℝ) * s₁)⁻¹ ≤ (1 / 3 : ℝ) := by
      have h3 : (3 : ℝ) ≤ (s₂ : ℝ) * s₁ := by norm_num [s₁]; omega
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3).trans_eq (by norm_num)
    have hs₁_inv : (s₁ : ℝ)⁻¹ = 1 / 3 := by norm_num [s₁]
    have hch_nn : 0 ≤ Real.log (d₁.choose s₁ : ℝ) := by linarith only [hlog84_ge1]
    have ht2 : ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ) ≤ (1 / 3 : ℝ) * 5 :=
      mul_le_mul hinv_le hlog84_le5 hch_nn (by norm_num)
    rw [hs₁_inv]
    linarith only [hlog_1, ht2]
  have hcond_μ : C_μ * ((s₁ : ℝ)⁻¹ *
      Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
      ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ)) ≤ μ ^ 2 := by
    rw [hμ_sq]; nlinarith only [hrate_le10, hCμ]
  -- Construct planted submatrix X ∈ submatrixClass s₁ s₂ d₁ d₂ μ and bound P_X(Δ = 1) ≤ 1 / 2
  obtain ⟨S₁, -, hS₁_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d₁)))
      (by simp [d₁, s₁] : s₁ ≤ (Finset.univ : Finset (Fin d₁)).card)
  obtain ⟨S₂, -, hS₂_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d₂)))
      (by simpa using hs₂_le_d₂ : s₂ ≤ (Finset.univ : Finset (Fin d₂)).card)
  let X := constSubmatrix S₁ S₂ μ
  have hX_mem : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ :=
    constSubmatrix_mem_submatrixClass hS₁_card hS₂_card μ
  let Δ := adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂
  let Δ_half := adaMaxTruncChiSqTest₁ (1 / 2) (1 / 20) d₁ d₂
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = max (Real.log (1 + 1 / 20 : ℝ))⁻¹ 2 := ⟨_, rfl⟩
  obtain ⟨hC_20, hC_21⟩ : 20 ≤ C ∧ C ≤ 21 := hC_eq ▸ c_inv_log_twenty_bounds
  let Grid := adaMaxOmegaGrid (1 / 20) d₁ d₂
  let BadPair : (ℕ × ℕ) → Set (Matrix (Fin d₁) (Fin d₂) ℝ) := fun p ↦
    ⋃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
      {E | uAdaMax₁ (1 / 10) C p.1 p.2 d₁ d₂ - uAdaMax₁ (1 / 2) C p.1 p.2 d₁ d₂ ≤
        (∑ j ∈ S₂, truncSqTerm (tauAdaMax₁ C p.1 p.2 d₁ d₂) (submatrixColMean J₁ j (E + X))) -
          ∑ j ∈ S₂, truncSqTerm (tauAdaMax₁ C p.1 p.2 d₁ d₂) (submatrixColMean J₁ j E)}
  have h_shift_inc : {E | Δ (E + X) = 1} ⊆ {E | Δ_half E = 1} ∪ ⋃ p ∈ Grid, BadPair p := by
    intro E hE
    by_cases h0 : Δ_half E = 1
    · exact Or.inl h0
    · right
      have h0_zero : Δ_half E = 0 := by
        rcases (isBinaryTest_iff.mp (isBinaryTest_adaMaxTruncChiSqTest₁ _ _ _ _)).2 E with hz | ho
        · exact hz
        · exact absurd ho h0
      rw [Set.mem_ofPred_eq, show Δ = adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂ from rfl,
        adaMaxTruncChiSqTest₁_def, ← hC_eq,
        finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _)] at hE
      obtain ⟨p, hp_mem, hp1⟩ := hE
      have hp_zero : maxTruncChiSqTest₁Ge p.1 (tauAdaMax₁ C p.1 p.2 d₁ d₂)
          (uAdaMax₁ (1 / 2) C p.1 p.2 d₁ d₂) E = 0 := by
        rw [show Δ_half = adaMaxTruncChiSqTest₁ (1 / 2) (1 / 20) d₁ d₂ from rfl,
          adaMaxTruncChiSqTest₁_def, ← hC_eq,
          finsetMaxTest_eq_zero_iff (fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _)] at h0_zero
        exact h0_zero p hp_mem
      have hp1_d : p.1 ≤ d₁ := le_of_mem_dyadicGrid (mem_adaMaxOmegaGrid_iff.mp hp_mem).1
      rw [maxTruncChiSqTest₁Ge_eq_one_iff, le_maxTruncChiSqStat₁_iff hp1_d] at hp1
      obtain ⟨J₁, hJ₁_mem, hJ₁_ge⟩ := hp1
      rw [maxTruncChiSqTest₁Ge_eq_zero_iff] at hp_zero
      have hJ₁_lt : (∑ j : Fin d₂, truncSqTerm (tauAdaMax₁ C p.1 p.2 d₁ d₂)
          (submatrixColMean J₁ j E)) < uAdaMax₁ (1 / 2) C p.1 p.2 d₁ d₂ :=
        (sum_truncSqTerm_le_maxTruncChiSqStat₁ (Finset.mem_powersetCard.mp hJ₁_mem).2 _ E).trans_lt
          hp_zero
      have h_decomp := sum_truncSqTerm_add_constSubmatrix J₁ S₁ S₂ μ
        (tauAdaMax₁ C p.1 p.2 d₁ d₂) E
      refine Set.mem_biUnion hp_mem (Set.mem_biUnion hJ₁_mem ?_)
      simp only [Set.mem_ofPred_eq]
      change _ ≤ (∑ j ∈ S₂, truncSqTerm _ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) - _
      linarith only [hJ₁_ge, hJ₁_lt, h_decomp]
  -- Bound each BadPair p by 126 * (9216 / 2 ^ m)
  let B : ℝ := (2 : ℝ) ^ m
  have hB_pos : 0 < B := by positivity
  have hs₂_B : (s₂ : ℝ) = B ^ 7 := by dsimp [s₂, B_nat, B]; push_cast; rfl
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le (by norm_num)
  have hlb2_eq : Real.logb 2 (d₂ : ℝ) = (14 * m + 2 : ℕ) := by
    rw [hd₂_eq_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂_ge8
  have h_pair_bd : ∀ p ∈ Grid, P₀.real (BadPair p) ≤ 126 * (9216 / B) := by
    intro p hp
    obtain ⟨hp1_dyad, hp2_dyad, hcp⟩ := mem_adaMaxOmegaGrid_iff.mp hp
    have hp1_1 : 1 ≤ p.1 := pos_of_mem_dyadicGrid (by norm_num) hp1_dyad
    have hp1_d : p.1 ≤ d₁ := le_of_mem_dyadicGrid hp1_dyad
    have hp2_1 : 1 ≤ p.2 := pos_of_mem_dyadicGrid (by omega) hp2_dyad
    have hp2p : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp2_1
    have hch1 : (1 : ℝ) ≤ d₁.choose p.1 := by exact_mod_cast Nat.choose_pos hp1_d
    let r : ℝ := (d₂ : ℝ) / (p.2 : ℝ) ^ 2
    have hr_100 : (1 / 100 : ℝ) ≤ r := by
      have hlog5 : Real.log (d₁.choose p.1 : ℝ) ≤ 5 := log_choose_nine_le_five hp1_d
      have hmul : r * Real.log (d₁.choose p.1 : ℝ) ≤ r * 5 :=
        mul_le_mul_of_nonneg_left hlog5 (by dsimp [r]; positivity)
      dsimp [r] at hmul ⊢; linarith only [hcp, hmul]
    let L : ℝ := Real.log ((d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
    have hL_ge : 100 * M₀ ≤ L := by
      have hm_prod : (m : ℝ) ≤ (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ := by
        rw [hlb2_eq]
        have hm_le : (m : ℝ) ≤ (14 * m + 2 : ℕ) := by exact_mod_cast (by omega : m ≤ 14 * m + 2)
        have h3 : (1 : ℝ) ≤ (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ := by nlinarith only [hch1, hlb1]
        calc (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
          _ ≤ ((d₁.choose p.1 : ℝ) * Real.logb 2 d₁) * (14 * m + 2 : ℕ) :=
              mul_le_mul h3 hm_le (Nat.cast_nonneg m) (by linarith only [h3])
      have hexp_le : Real.exp (100 * M₀) ≤
          (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ := hm_exp.trans hm_prod
      dsimp [L]; simpa using Real.log_le_log (Real.exp_pos _) hexp_le
    let D : ℝ := 1 + r * L
    have hD_M₀ : M₀ ≤ D := by
      have h1 : M₀ ≤ r * L := by
        calc M₀ = (1 / 100 : ℝ) * (100 * M₀) := by ring
          _ ≤ r * L := mul_le_mul hr_100 hL_ge (by positivity) (by linarith only [hr_100])
      dsimp [D]; linarith only [h1]
    have hD_300 : 300 ≤ D := hM₀_300.trans hD_M₀
    have hD_pos : 0 < D := by linarith only [hD_300]
    have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith only [hD_300])
    let τ : ℝ := tauAdaMax₁ C p.1 p.2 d₁ d₂
    have hτ1 : 1 ≤ τ :=
      one_le_tauAdaMax₁ (by norm_num) hp1_d (by norm_num) hd₂_ge8 hcp (hC_eq ▸ le_max_left _ _)
    have hτ_sq : τ ^ 2 = C * Real.log D := by
      dsimp [τ, D, r, L]
      rw [tauAdaMax₁_def, Real.sq_sqrt (mul_nonneg (by linarith only [hC_20]) hlogD_pos.le)]
    have hmτ : 16 * ((d₁ : ℝ) * μ) ≤ τ := by
      have hlogD_ge : (144 * μ) ^ 2 ≤ Real.log D := by
        simpa using Real.log_le_log (Real.exp_pos _) (hM₀_exp.trans hD_M₀)
      have hsq : (16 * ((d₁ : ℝ) * μ)) ^ 2 ≤ τ ^ 2 := by
        rw [hτ_sq]; dsimp [d₁]
        have h1 : (16 * (9 * μ)) ^ 2 = (144 * μ) ^ 2 := by ring
        nlinarith only [h1, hlogD_ge, hC_20, hlogD_pos]
      have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
      nlinarith only [hsq, hτ0, hμ_pos]
    have hexp_7_16 : Real.exp (-7 * τ ^ 2 / 16) ≤ (D ^ 8)⁻¹ := by
      have hle : -7 * τ ^ 2 / 16 ≤ Real.log ((D ^ 8)⁻¹) := by
        rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat, hτ_sq]
        nlinarith only [hC_20, hlogD_pos]
      exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by positivity))
    let g : ℝ := uAdaMax₁ (1 / 10) C p.1 p.2 d₁ d₂ - uAdaMax₁ (1 / 2) C p.1 p.2 d₁ d₂
    let w₁ := Real.log (2 / (1 / 10 : ℝ) * (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
    let w₂ := Real.log (2 / (1 / 2 : ℝ) * (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
    have hw₁_eq : w₁ = Real.log 20 + L := by
      dsimp [w₁, L]
      rw [show (2 / (1 / 10 : ℝ)) = 20 by norm_num, mul_assoc (20 : ℝ), mul_assoc (20 : ℝ),
        Real.log_mul (by norm_num) (by positivity)]
    have hw_diff : w₁ - w₂ = Real.log 5 := by
      dsimp [w₁, w₂]
      have hprod_pos : 0 < (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ := by positivity
      rw [show 2 / (1 / 10 : ℝ) * (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ =
          5 * (2 / (1 / 2 : ℝ) * (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      ring
    have hlog5_ge1 : 1 ≤ Real.log 5 := by
      have h : Real.exp 1 ≤ 5 := he_lt3.trans (by norm_num)
      simpa using Real.log_le_log (Real.exp_pos 1) h
    have hw₂_pos : 0 ≤ w₂ := by
      dsimp [w₂]
      have h12 : (3 : ℝ) ≤ (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ := by nlinarith only [hch1, hlb1]
      have h123 : (9 : ℝ) ≤ (d₁.choose p.1 : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ := by
        nlinarith only [h12, hlb2]
      refine Real.log_nonneg ?_
      rw [show (2 / (1 / 2 : ℝ)) = 4 by norm_num]
      linarith only [h123]
    have hw₂_le_w₁ : w₂ ≤ w₁ := by linarith only [hw_diff, hlog5_ge1]
    let A : ℝ := (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2)
    have hg_eq : g = 9 * (√(A * w₁) - √(A * w₂)) + 9 * (w₁ - w₂) := by
      dsimp [g, A, τ, w₁, w₂]; rw [uAdaMax₁_def, uAdaMax₁_def]; ring
    have hg_ge9 : 9 ≤ g := by
      have hsq_mono : √(A * w₂) ≤ √(A * w₁) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw₂_le_w₁ (by dsimp [A]; positivity))
      linarith only [hg_eq, hsq_mono, hw_diff, hlog5_ge1]
    have hg_pos : 0 < g := by linarith only [hg_ge9]
    have h_single_bd : 74 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2 ∧
        2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 ≤ 9216 / B := by
      rcases le_or_gt B D with hBD | hDB
      · have hs₂_exp : (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ D⁻¹ := by
          calc (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16)
              ≤ B ^ 7 * (D ^ 8)⁻¹ := by rw [hs₂_B]; gcongr
            _ ≤ D ^ 7 * (D ^ 8)⁻¹ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB_pos.le hBD 7) (by positivity)
            _ = D⁻¹ := by field_simp [hD_pos.ne']
        have hm_le : 74 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2 := by
          have h1 : 74 * D⁻¹ ≤ 9 / 2 := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hD_pos two_pos]
            linarith only [hD_300]
          linarith [mul_le_mul_of_nonneg_left hs₂_exp (by norm_num : (0 : ℝ) ≤ 74), h1, hg_ge9]
        have hv_le : 2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 ≤ 9216 / B := by
          have hD_inv_B : D⁻¹ ≤ B⁻¹ := inv_anti₀ hB_pos hBD
          have hg2 : (9 : ℝ) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by norm_num) hg_ge9 2
          calc 2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2
              ≤ 2304 * B⁻¹ / 9 ^ 2 := by
                refine div_le_div₀ (by positivity) ?_ (by norm_num) hg2
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs₂_exp.trans hD_inv_B)
                  (by norm_num)
            _ ≤ 9216 / B := by
                rw [show 2304 * B⁻¹ / (9 : ℝ) ^ 2 = (2304 / 81) / B by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hB_pos.le
        exact ⟨hm_le, hv_le⟩
      · have hexp_half : ((D ^ 6)⁻¹) ^ 2 ≤ Real.exp (-τ ^ 2 / 2) := by
          have hle : Real.log (((D ^ 6)⁻¹) ^ 2) ≤ -τ ^ 2 / 2 := by
            rw [Real.log_pow, Real.log_inv, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat, hτ_sq]
            nlinarith only [hC_21, hlogD_pos]
          exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hle)
        have hsqrtA : 2 * (s₂ : ℝ) / D ^ 6 ≤ √A := by
          have hd₂_eq : (d₂ : ℝ) = (2 * (s₂ : ℝ)) ^ 2 := by push_cast [d₂]; ring
          have hA_ge : (2 * (s₂ : ℝ) * (D ^ 6)⁻¹) ^ 2 ≤ A := by
            dsimp [A]; rw [hd₂_eq, mul_pow]
            exact mul_le_mul_of_nonneg_left hexp_half (sq_nonneg _)
          exact (div_eq_mul_inv (2 * (s₂ : ℝ)) (D ^ 6)).trans_le
            ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hA_ge))
        have hw₁_ub : w₁ ≤ (11 * D) ^ 2 := by
          have hlog20 : Real.log 20 ≤ 4 := by
            have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h20 : (20 : ℝ) ≤ Real.exp 4 :=
              (by norm_num : (20 : ℝ) ≤ (2.71 : ℝ) ^ 4).trans
                ((pow_le_pow_left₀ (by norm_num) he1.le 4).trans_eq
                  (by rw [← Real.exp_nat_mul]; norm_num))
            simpa using Real.log_le_log (by norm_num) h20
          have hL_100D : L ≤ 100 * D := by
            have hrL : r * L = D - 1 := by dsimp [D]; ring
            have h1 := mul_le_mul_of_nonneg_right hr_100 (by linarith only [hM₀_300, hL_ge] : 0 ≤ L)
            nlinarith only [h1, hrL, hD_300]
          rw [hw₁_eq]
          nlinarith only [hlog20, hL_100D, hD_300]
        have hsqrt_w₁ : √w₁ ≤ 11 * D :=
          (Real.sqrt_le_sqrt hw₁_ub).trans_eq (Real.sqrt_sq (by positivity))
        have hg_case2 : (1 / 2 : ℝ) * ((s₂ : ℝ) / D ^ 7) ≤ g := by
          have hsum_sq : √w₁ + √w₂ ≤ 22 * D := by
            have h2 : √w₂ ≤ √w₁ := Real.sqrt_le_sqrt hw₂_le_w₁
            linarith only [hsqrt_w₁, h2]
          have hprod_sq : (√w₁ - √w₂) * (√w₁ + √w₂) = w₁ - w₂ := by
            calc (√w₁ - √w₂) * (√w₁ + √w₂) = (√w₁) ^ 2 - (√w₂) ^ 2 := by ring
              _ = w₁ - w₂ := by
                  rw [Real.sq_sqrt (by linarith only [hw₂_pos, hw₂_le_w₁]), Real.sq_sqrt hw₂_pos]
          have hdiff_sq : (22 * D)⁻¹ ≤ √w₁ - √w₂ := by
            have hsub_nn : 0 ≤ √w₁ - √w₂ := sub_nonneg.mpr (Real.sqrt_le_sqrt hw₂_le_w₁)
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            calc (1 : ℝ) ≤ w₁ - w₂ := by linarith only [hw_diff, hlog5_ge1]
              _ = (√w₁ - √w₂) * (√w₁ + √w₂) := hprod_sq.symm
              _ ≤ (√w₁ - √w₂) * (22 * D) := mul_le_mul_of_nonneg_left hsum_sq hsub_nn
          have hA_nn : 0 ≤ A := by dsimp [A]; positivity
          have hsqrt_diff : √(A * w₁) - √(A * w₂) = √A * (√w₁ - √w₂) := by
            rw [Real.sqrt_mul hA_nn, Real.sqrt_mul hA_nn, mul_sub]
          have h9_pos : 0 ≤ 9 * (w₁ - w₂) := by linarith only [hw_diff, hlog5_ge1]
          have hmain_g : 9 * ((2 * (s₂ : ℝ) / D ^ 6) * (22 * D)⁻¹) ≤ 9 * (√A * (√w₁ - √w₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul hsqrtA hdiff_sq (by positivity)
              ((by positivity : 0 ≤ 2 * (s₂ : ℝ) / D ^ 6).trans hsqrtA)
          have hrat : (1 / 2 : ℝ) * ((s₂ : ℝ) / D ^ 7) ≤
              9 * ((2 * (s₂ : ℝ) / D ^ 6) * (22 * D)⁻¹) := by
            rw [show 9 * ((2 * (s₂ : ℝ) / D ^ 6) * (22 * D)⁻¹) =
                (9 / 11 : ℝ) * ((s₂ : ℝ) / D ^ 7) by field_simp [hD_pos.ne']; ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          rw [hg_eq, hsqrt_diff]
          linarith only [hrat, hmain_g, h9_pos]
        have hm_le : 74 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2 := by
          have h1 : 74 * (s₂ : ℝ) * (D ^ 8)⁻¹ ≤ (1 / 4 : ℝ) * ((s₂ : ℝ) / D ^ 7) := by
            rw [show 74 * (s₂ : ℝ) * (D ^ 8)⁻¹ = (74 / D) * ((s₂ : ℝ) / D ^ 7) by
              field_simp [hD_pos.ne']]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith only [hD_300]
          have h2 := mul_le_mul_of_nonneg_left hexp_7_16 (by positivity : 0 ≤ 74 * (s₂ : ℝ))
          linarith only [h1, h2, hg_case2]
        have hv_le : 2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 ≤ 9216 / B := by
          have hs₂p : (0 : ℝ) < s₂ := by positivity
          have hnum : 2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ 2304 * (s₂ : ℝ) / D ^ 8 :=
            (mul_le_mul_of_nonneg_left hexp_7_16 (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
          have hden : ((1 / 2 : ℝ) * ((s₂ : ℝ) / D ^ 7)) ^ 2 ≤ g ^ 2 :=
            pow_le_pow_left₀ (by positivity) hg_case2 2
          have hstep : (2304 * (s₂ : ℝ) / D ^ 8) / ((1 / 2 : ℝ) * ((s₂ : ℝ) / D ^ 7)) ^ 2 =
              9216 * D ^ 6 / (s₂ : ℝ) := by
            field_simp [hD_pos.ne', hs₂p.ne']; ring
          have hDB6 : D ^ 6 ≤ B ^ 6 := pow_le_pow_left₀ hD_pos.le hDB.le 6
          calc 2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2
              ≤ 9216 * D ^ 6 / (s₂ : ℝ) :=
                (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq hstep
            _ = 9216 * D ^ 6 / B ^ 7 := by rw [hs₂_B]
            _ ≤ 9216 * B ^ 6 / B ^ 7 := by gcongr
            _ = 9216 / B := by field_simp [hB_pos.ne']
        exact ⟨hm_le, hv_le⟩
    -- Union bound over J₁ ∈ powersetCard p.1
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hJ_term : ∀ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
        P₀.real {E | g ≤ (∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + X))) -
          ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)} ≤ 9216 / B := by
      intro J₁ hJ₁
      have hJ₁_ne : J₁.Nonempty :=
        Finset.card_pos.mp ((Finset.mem_powersetCard.mp hJ₁).2 ▸ hp1_1)
      have hch := prob_sub_sum_truncSqTerm_ge_le hJ₁_ne S₁ S₂ hμ_pos.le hτ1 hmτ hg_pos
        (by simpa only [hS₂_card] using h_single_bd.1)
      rw [hS₂_card] at hch
      exact hch.trans h_single_bd.2
    have hcard_p : (((Finset.univ : Finset (Fin d₁)).powersetCard p.1).card : ℝ) ≤ 126 := by
      rw [Finset.card_powersetCard, Finset.card_fin]
      exact_mod_cast choose_nine_le_126 hp1_d
    calc ∑ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
          P₀.real {E | g ≤ (∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + X))) -
            ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)}
        ≤ ∑ _J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1, (9216 / B) :=
          Finset.sum_le_sum hJ_term
      _ = (((Finset.univ : Finset (Fin d₁)).powersetCard p.1).card : ℝ) * (9216 / B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 126 * (9216 / B) := mul_le_mul_of_nonneg_right hcard_p (by positivity)
  -- Sum over Grid and combine with null bound on Δ_half
  have hcard_grid : (Grid.card : ℝ) ≤ 4 * (14 * (m : ℝ) + 3) := by
    have hsub_g : Grid ⊆ dyadicGrid d₁ ×ˢ dyadicGrid d₂ := fun p hp ↦
      Finset.mem_product.mpr ⟨(mem_adaMaxOmegaGrid_iff.mp hp).1,
        (mem_adaMaxOmegaGrid_iff.mp hp).2.1⟩
    have hc1 : (dyadicGrid d₁).card ≤ 4 :=
      (card_dyadicGrid_le d₁).trans (by dsimp [d₁]; decide)
    have hc2 : (dyadicGrid d₂).card ≤ 14 * m + 3 := by
      refine (card_dyadicGrid_le d₂).trans ?_
      rw [hd₂_eq_pow, Nat.log_pow one_lt_two]
    have hprod : Grid.card ≤ 4 * (14 * m + 3) :=
      (Finset.card_le_card hsub_g).trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul hc1 hc2))
    exact_mod_cast hprod
  have hsum_bad : P₀.real (⋃ p ∈ Grid, BadPair p) ≤ 1 / 6 := by
    refine (measureReal_biUnion_finset_le Grid BadPair).trans ?_
    calc ∑ p ∈ Grid, P₀.real (BadPair p)
        ≤ ∑ _p ∈ Grid, 126 * (9216 / B) := Finset.sum_le_sum h_pair_bd
      _ = (Grid.card : ℝ) * (126 * (9216 / B)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (14 * (m : ℝ) + 3)) * (126 * (9216 / B)) :=
          mul_le_mul_of_nonneg_right hcard_grid (by positivity)
      _ ≤ 1 / 6 := by
          rw [show (4 * (14 * (m : ℝ) + 3)) * (126 * (9216 / B)) =
              (4 * (14 * (m : ℝ) + 3) * 126 * 9216) / B by ring,
            div_le_div_iff₀ hB_pos (by norm_num)]
          have hpow : (600000000 * (m : ℝ)) ≤ B := by
            dsimp [B]; exact_mod_cast six_hundred_million_mul_le_two_pow hm_40
          have hm1 : (40 : ℝ) ≤ m := by exact_mod_cast hm_40
          linarith only [hpow, hm1]
  have hnull_half : P₀.real {E | Δ_half E = 1} ≤ 1 / 3 := by
    refine (prob_adaMaxTruncChiSqTest₁_null_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd₂_ge8).trans_eq (by norm_num)
  have hPX_one : (obsLaw X).real {Y | Δ Y = 1} ≤ 1 / 2 := by
    have hmeas : MeasurableSet {Y | Δ Y = (1 : ℝ)} :=
      (measurable_adaMaxTruncChiSqTest₁ _ _ _ _) (measurableSet_singleton 1)
    rw [obsLaw_real_eq_zero_add X hmeas]
    refine (measureReal_mono h_shift_inc).trans
      ((measureReal_union_le _ _).trans ?_)
    linarith only [hnull_half, hsum_bad]
  have hPX_zero : (1 / 2 : ℝ) ≤ (obsLaw X).real {Y | Δ Y = 0} := by
    have hbin := isBinaryTest_adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂
    rw [measureReal_eq_zero_of_isBinaryTest hbin (obsLaw X),
      ← measureReal_eq_one_of_isBinaryTest hbin (obsLaw X)]
    linarith only [hPX_one]
  have hrisk_ge : (1 / 2 : ℝ) ≤ testRisk s₁ s₂ d₁ d₂ μ Δ := by
    have hle := le_testRisk_of_mem (Δ := Δ) hX_mem
    have hnn : 0 ≤ P₀.real {Y | Δ Y = 1} := measureReal_nonneg
    linarith only [hle, hPX_zero, hnn]
  exact ⟨s₁, s₂, d₁, d₂, μ, by norm_num, hd₂_ge8, by norm_num, by norm_num, hs₂_ge3, hs₂_le_d₂,
    hμ_pos, hd₁_div_e, hd₂_div_e, h_omega, hshape12, hshape21, hcond_μ, hrisk_ge⟩

/-- Direct refutation of the literal quantified adaptive Bonferroni truncated $\chi^2$ upper bound
under the additive shape condition $1 \cdot \log \log d_2 \le s_2 + \log \log d_1$ at
$\alpha = 1 / 10$ and $c = 1 / 20$. -/
theorem not_lem_ub_ada_max_literal :
    ¬ ∃ C_μ > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      8 ≤ d₁ → 8 ≤ d₂ → 3 ≤ s₁ → s₁ ≤ d₁ → 3 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      Real.exp 1 ≤ (d₁ : ℝ) / s₁ → Real.exp 1 ≤ (d₂ : ℝ) / s₂ →
      (1 / 20 : ℝ) ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ) →
      (1 : ℝ) * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) →
      C_μ * ((s₁ : ℝ)⁻¹ *
          Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
        ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaMaxTruncChiSqTest₁ (1 / 10) (1 / 20) d₁ d₂) ≤ 1 / 10 := by
  rintro ⟨C_μ, hCμ, hclaim⟩
  obtain ⟨s₁, s₂, d₁, d₂, μ, hd₁, hd₂, hs₁, hs₁d, hs₂, hs₂d, hμ, he1, he2, hom, hsh12, _,
    hcond, hrisk⟩ := lem_ub_ada_max_shape_counterexample C_μ hCμ
  have hle := hclaim hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ he1 he2 hom hsh12 hcond
  linarith only [hrisk, hle]

/-- **Genuine-carrier counterexample to the literal $S_2 = \{s_2 : c s_2^2 \le d_2, s_2 \ge 3\}$
candidate filter**: even with $d_1 = d_2 = 16 \ge 8$, $s_1 = s_2 = 3 \ge 3$,
$d_1 / s_1 = d_2 / s_2 = 16 / 3 \ge e$, $\alpha = 1 / 2 \in (0, 1)$, and $c = 16 / 9 > 0$ so that
$d_2 / s_2^2 = 16 / 9 \ge c$, the literal dyadic grid `adaTruncChiSqGridLiteral (16 / 9) 16` is
empty and `adaTruncChiSqTest₁Literal (16 / 9) C_h 16 16` has testing risk $1 > 1 / 2$ for every
$C_h \in \mathbb{R}$ and $\mu > 0$. -/
theorem lem_ub_ada_linear_literal_S2_counterexample_three :
    (8 : ℕ) ≤ 16 ∧ (3 : ℕ) ≤ 3 ∧ (3 : ℕ) ≤ 16 ∧
      Real.exp 1 ≤ (16 : ℝ) / 3 ∧ (16 / 9 : ℝ) ≤ (16 : ℝ) / (3 : ℝ) ^ 2 ∧
      adaTruncChiSqGridLiteral (16 / 9) 16 = ∅ ∧
      (∀ (C_h μ : ℝ),
        testRisk 3 3 16 16 μ (adaTruncChiSqTest₁Literal (16 / 9) C_h 16 16) = 1) ∧
      ¬ (∃ C_h > (0 : ℝ), ∃ C_μ > (0 : ℝ), ∀ (μ : ℝ), 0 < μ →
        C_μ * ((16 : ℝ) / (3 : ℝ) ^ 2 * Real.log (1 + (16 : ℝ) / (3 : ℝ) ^ 2)) ≤ μ ^ 2 →
        testRisk 3 3 16 16 μ (adaTruncChiSqTest₁Literal (16 / 9) C_h 16 16) ≤ 1 / 2) := by
  have he_le : Real.exp 1 ≤ (16 : ℝ) / 3 :=
    (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hempty : adaTruncChiSqGridLiteral (16 / 9) 16 = ∅ := by
    ext s₂
    simp only [mem_adaTruncChiSqGridLiteral_iff, mem_dyadicGrid_iff, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨m, hm, rfl⟩ hcr h3
    have hlog16 : Nat.log 2 16 = 4 := by decide
    rw [hlog16] at hm
    interval_cases m <;> norm_num at *
  have hrisk : ∀ C_h μ : ℝ,
      testRisk 3 3 16 16 μ (adaTruncChiSqTest₁Literal (16 / 9) C_h 16 16) = 1 := fun C_h μ ↦ by
    rw [adaTruncChiSqTest₁Literal_def, hempty, finsetMaxTest_empty, testRisk_def]
    have h0 :
        {Y : Matrix (Fin 16) (Fin 16) ℝ | (0 : Matrix (Fin 16) (Fin 16) ℝ → ℝ) Y = 1} = ∅ := by
      ext Y; simp
    have h1 : ∀ X : Matrix (Fin 16) (Fin 16) ℝ,
        (obsLaw X).real {Y | (0 : Matrix (Fin 16) (Fin 16) ℝ → ℝ) Y = 0} = 1 := fun X ↦ by
      simp [probReal_univ]
    have : Nonempty (submatrixClass 3 3 16 16 μ) :=
      (submatrixClass_nonempty (by decide) (by decide) μ).to_subtype
    rw [h0, measureReal_empty, zero_add]
    simp_rw [h1, ciSup_const]
  refine ⟨by norm_num, by norm_num, by norm_num, he_le, by norm_num, hempty, hrisk, ?_⟩
  rintro ⟨C_h, -, C_μ, hCμ, hclaim⟩
  let R := C_μ * ((16 : ℝ) / (3 : ℝ) ^ 2 * Real.log (1 + (16 : ℝ) / (3 : ℝ) ^ 2))
  have hR : 0 ≤ R := mul_nonneg hCμ.le (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  let μ₀ := √R + 1
  have hμ₀_sq : R ≤ μ₀ ^ 2 := by
    calc R = (√R) ^ 2 := (Real.sq_sqrt hR).symm
      _ ≤ μ₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [μ₀]; linarith) 2
  have hle := hclaim μ₀ (by dsimp [μ₀]; positivity) hμ₀_sq
  rw [hrisk C_h μ₀] at hle; norm_num at hle

end Lemma17Counterexample

end Papers.arxiv_2605_09569
